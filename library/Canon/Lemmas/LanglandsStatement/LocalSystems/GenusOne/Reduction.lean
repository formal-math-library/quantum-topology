import Canon.Lemmas.LanglandsStatement.LocalSystems.GenusOne.InducedFamily

/-!
# Reductions of bundles with connection

A family of torsors with connection on two charts of a curve induces one along every homomorphism of
groups, and the reduction carries the connection of the induced family to the given one.

## Main results

* `LanglandsSpectral.FamilyAlong.exists_carries`: **induced connections**.
* `LanglandsSpectral.exists_familyAlong_carries`: induced families with connection.
* `LanglandsSpectral.FamilyAlong.Carries.trans`: reductions of reductions.
* `LanglandsSpectral.FamilyAlong.finrank_sections_eq`: sections of associated bundles.
-/

noncomputable section

open HopfAlgebra Module TensorProduct
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace LanglandsSpectral

variable {k H M A : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing M] [HopfAlgebra k M]
  [CommRing A] [HopfAlgebra k A] {π : H →ₐc[k] M} {ρ : M →ₐc[k] A} {C : TwoChartCurve k}
  {E : C.CoordinateFields} {R : Type u} [CommRing R] [Algebra k R] {T : TwoChartTorsor H C R}
  {U : TwoChartTorsor M C R} {V : TwoChartTorsor A C R}

/-- **A connection on a reduction induces one on the family.** -/
theorem FamilyAlong.exists_carries (r : FamilyAlong π T U) (D : U.Connection E) :
    ∃ D' : T.Connection E, r.Carries D' D :=
  r.familyOver.exists_carries D

/-- **Families with connection induce families with connection** along every homomorphism. -/
theorem exists_familyAlong_carries (π : H →ₐc[k] M) (D : U.Connection E) :
    ∃ (T : TwoChartTorsor H C R) (D' : T.Connection E) (r : FamilyAlong π T U), r.Carries D' D := by
  obtain ⟨T, ⟨r⟩⟩ := TwoChartTorsor.exists_familyOver (HomFamily.const π R) U
  obtain ⟨D', h⟩ := r.exists_carries D
  exact ⟨T, D', ⟨r.hom₀.homAlong, r.hom₁.homAlong, r.hom.homAlong, r.comm₀, r.comm₁⟩, h.1, h.2⟩

/-- Reductions of reductions. -/
def HomAlong.trans {B : Type u} [CommRing B] [Algebra k B] {P : AffineTorsor k H B}
    {Q : AffineTorsor k M B} {V : AffineTorsor k A B} (r : HomAlong π (AlgHom.id k B) P Q)
    (s : HomAlong ρ (AlgHom.id k B) Q V) : HomAlong (ρ.comp π) (AlgHom.id k B) P V where
  toAlgHom := s.toAlgHom.comp r.toAlgHom
  coact_apply a := by
    rw [AlgHom.comp_apply, s.coact_apply, r.coact_apply]
    induction P.coaction.coact a using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x h => simp
  map_algebraMap b := by
    rw [AlgHom.comp_apply, r.map_algebraMap, s.map_algebraMap]
    rfl

/-- Reductions of reductions of families. -/
def FamilyAlong.trans (r : FamilyAlong π T U) (s : FamilyAlong ρ U V) :
    FamilyAlong (ρ.comp π) T V where
  hom₀ := r.hom₀.trans s.hom₀
  hom₁ := r.hom₁.trans s.hom₁
  hom := r.hom.trans s.hom
  comm₀ := by
    change (s.hom.toAlgHom.comp r.hom.toAlgHom).comp _ = _
    rw [AlgHom.comp_assoc, r.comm₀, ← AlgHom.comp_assoc, s.comm₀, AlgHom.comp_assoc]
    rfl
  comm₁ := by
    change (s.hom.toAlgHom.comp r.hom.toAlgHom).comp _ = _
    rw [AlgHom.comp_assoc, r.comm₁, ← AlgHom.comp_assoc, s.comm₁, AlgHom.comp_assoc]
    rfl

theorem FamilyAlong.Carries.trans {r : FamilyAlong π T U} {s : FamilyAlong ρ U V}
    {D : T.Connection E} {D' : U.Connection E} {D'' : V.Connection E} (h : r.Carries D D')
    (h' : s.Carries D' D'') : (r.trans s).Carries D D'' where
  apply₀ a := (congrArg s.hom₀.toAlgHom (h.apply₀ a)).trans (h'.apply₀ _)
  apply₁ a := (congrArg s.hom₁.toAlgHom (h.apply₁ a)).trans (h'.apply₁ _)

attribute [local instance] AffineTorsor.rowsModule

/-- The bundles associated with a family and with its reductions have the same sections. -/
theorem FamilyAlong.finrank_sections_eq (r : FamilyAlong π T U) {n : ℕ} {c : Fin n → Fin n → H}
    (hc : FDComod.IsComatrix (k := k) c) : finrank R (LinearMap.ker (T.cechBase c 0)) =
      finrank R (LinearMap.ker (U.cechBase (fun i j ↦ π (c i j)) 0)) := by
  have := T.P₀.isScalarTower_rows (c := c)
  have := T.P₁.isScalarTower_rows (c := c)
  have := U.P₀.isScalarTower_rows (c := fun i j ↦ π (c i j))
  have := U.P₁.isScalarTower_rows (c := fun i j ↦ π (c i j))
  let e := LinearEquiv.ofBijective ((r.hom₀.mapRows (c := c)).restrictScalars R |>.prodMap
    ((r.hom₁.mapRows (c := c)).restrictScalars R)) (r.bijective_mapPair hc)
  refine (e.submoduleMap _).finrank_eq.trans (congrArg (fun N : Submodule R _ ↦ finrank R N) ?_)
  refine Submodule.ext fun x ↦ ?_
  obtain ⟨x, rfl⟩ := e.surjective x
  rw [Submodule.mem_map_equiv, e.symm_apply_apply, LinearMap.mem_ker, LinearMap.mem_ker,
    TwoChartTorsor.cechBase_apply, TwoChartTorsor.cechBase_apply]
  exact (map_eq_zero_iff _ (r.hom.bijective_mapRows hc).1).symm.trans
    (Eq.congr_left (r.cech_mapPair 0 x).symm)

end LanglandsSpectral
