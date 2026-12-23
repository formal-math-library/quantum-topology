/-
The Euler characteristic of an associated bundle of determinant one.
-/
import Canon.Lemmas.FurtherProofs.SemistableCriterion.RowCohomology

/-!
# The degree of an associated bundle

The volume of rows trivialises the determinant of the bundle that a comatrix of determinant one
associates with a torsor, so the bundle has degree zero.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.chi_lattice`.
-/

noncomputable section

open AlgebraicSet CurveField Function Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [Field F] [Algebra k F] {n : ℕ} {c : Fin n → Fin n → H} (hdet : (Matrix.of c).det = 1)
  (Q : AffineTorsor k H F)

/-- The volume of rows over a field as an alternating form. -/
def volumeMap : Q.rows c [⋀^Fin n]→ₗ[F] F where
  toFun := Q.volume hdet
  map_update_add' v i w w' := by
    convert Q.volume_update_add hdet v i w w'
  map_update_smul' v i b w := by
    rw [smul_eq_mul]
    convert Q.volume_update_smul hdet v i b w
  map_eq_zero_of_eq' v i j h hij := by
    apply Q.algebraMap_injective
    rw [map_zero, algebraMap_volume]
    exact Matrix.det_zero_of_row_eq hij (congrArg Subtype.val h)

variable {K : Type*} [Field K] [Algebra K F]

attribute [local instance] constantsModule

variable {Q} in
/-- The rows of a chart form a unimodular module. -/
theorem Hom.isUnimodular {φ : B →ₐ[k] F} {P : AffineTorsor k H B} (f : Hom φ P Q)
    (hc : FDComod.IsComatrix (k := k) c) {t : F}
    (hreg : ∀ z, z ∈ Set.range φ ↔ IsRegularAway K t z) {E : Submodule K (Q.rows c)}
    (hE : ∀ v, v ∈ E ↔ v ∈ Set.range (f.mapRows (c := c))) :
    IsUnimodular t (Q.volumeMap hdet) E := by
  have hvol (u : Fin n → P.rows c) :
      Q.volumeMap hdet (fun i ↦ f.mapRows (u i)) = φ (P.volume hdet u) := f.volume_mapRows hdet u
  refine ⟨fun z hz w hw ↦ ?_, fun v hv ↦ ?_, ?_⟩
  · obtain ⟨b, rfl⟩ := (hreg z).2 hz
    obtain ⟨w, rfl⟩ := (hE w).1 hw
    exact (hE _).2 ⟨b • w, f.mapRows_smul b w⟩
  · choose w hw using fun i ↦ (hE _).1 (hv i)
    obtain rfl : (fun i ↦ f.mapRows (w i)) = v := funext hw
    exact (hreg _).1 ⟨_, (hvol w).symm⟩
  · obtain ⟨m, b, u, hsum⟩ := P.exists_sum_volume hdet hc
    refine ⟨m, fun j ↦ φ (b j), fun j i ↦ f.mapRows (u j i), fun j ↦ (hreg _).1 ⟨_, rfl⟩,
      fun j i ↦ (hE _).2 ⟨_, rfl⟩, ?_⟩
    simp only [hvol, ← map_mul, ← map_sum, hsum, map_one]

end HopfAlgebra.AffineTorsor

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H K F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field K] [Algebra k K]
  [Field F] [Algebra k F] [Algebra K F] [IsScalarTower k K F] {C : TwoChartCurve k}
  (T : TwoChartTorsor H C K) {ψ : K ⊗[k] C.A →ₐ[K] F} {n : ℕ} {c : Fin n → Fin n → H}
  [IsAlgClosed k] [IsAlgClosed K] [IsDedekindDomain (K ⊗[k] C.A₀)]
  [IsDedekindDomain (K ⊗[k] C.A₁)]

/-- **The Euler characteristic of an associated bundle of determinant one.** -/
theorem chi_lattice (hψ : TwoChartCurve.IsFunctionField ψ) (hc : FDComod.IsComatrix (k := k) c)
    (hdet : (Matrix.of c).det = 1) : chi (T.lattice ψ c) = n * (1 - genus K F : ℤ) := by
  have := hψ.isCurveField
  have hn := T.finrank_fibre ψ hc
  have := T.finiteDimensional_fibre ψ hc
  let ω : T.Fibre ψ c [⋀^Fin n]→ₗ[F] F := (T.generic ψ).volumeMap hdet
  let t := ψ (C.coord K)
  let E₀ : Submodule K (T.Fibre ψ c) := ⨅ x ∈ {x : Place K F | t ∈ x.ring}, T.lattice ψ c x
  let E₁ : Submodule K (T.Fibre ψ c) := ⨅ x ∈ {x : Place K F | t⁻¹ ∈ x.ring}, T.lattice ψ c x
  have hE₀ (v : T.Fibre ψ c) : v ∈ E₀ ↔ v ∈ Set.range (T.toFibre₀ ψ c) := by
    rw [T.mem_range_toFibre₀_iff hψ hc]
    simp [E₀, t]
  have hE₁ (v : T.Fibre ψ c) : v ∈ E₁ ↔ v ∈ Set.range (T.toFibre₁ ψ c) := by
    rw [T.mem_range_toFibre₁_iff hψ hc]
    simp [E₁, t]
  have h₀ : IsUnimodular t ω E₀ := (T.genericHom₀ ψ).isUnimodular hdet hc hψ.mem_range_iff₀ hE₀
  have h₁ : IsUnimodular t⁻¹ ω E₁ := (T.genericHom₁ ψ).isUnimodular hdet hc hψ.mem_range_iff₁ hE₁
  have hch (x : Place K F) : ∃ b : Basis (Fin n) F (T.Fibre ψ c),
      T.lattice ψ c x = basisLattice b x ∧ ω b ≠ 0 ∧ ord x (ω b) = 0 := by
    rcases x.ring.mem_or_inv_mem t with hx | hx
    · obtain ⟨b, hb, h, h', h''⟩ := h₀.exists_basis hn x hx
      exact ⟨b, (T.lattice_eq₀ hx).trans (generatedLattice_eq b (fun i ↦ (hE₀ _).1 (hb i)) fun v ↦
        h₀.mem_basisLattice hb hx h h'' ((hE₀ _).2 ⟨v, rfl⟩)), h, ord_eq_zero_of_mem x h h' h''⟩
    · obtain ⟨b, hb, h, h', h''⟩ := h₁.exists_basis hn x hx
      exact ⟨b, (T.lattice_eq₁ hψ hc hx).trans (generatedLattice_eq b (fun i ↦ (hE₁ _).1 (hb i))
        fun v ↦ h₁.mem_basisLattice hb hx h h'' ((hE₁ _).2 ⟨v, rfl⟩)), h,
        ord_eq_zero_of_mem x h h' h''⟩
  choose bx hbx h0 hord using hch
  obtain ⟨x, -⟩ := exists_notMem_ring (k := K) hψ.transcendental
  have h := chi_eq_of_forall_ord_eq_zero (T.isLatticeFamily_lattice hψ hc) (bx x) ω
    (fun h ↦ h0 x (by rw [h]; rfl)) bx hbx hord
  rwa [Fintype.card_fin] at h

end ClassicalLanglands.BunG.TwoChartTorsor
