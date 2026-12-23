/-
The parabolic fixed points of a lattice and the subgroups that fix them.
-/
import Canon.Lemmas.Checks.Hyperbolic.ParabolicFixedPoint
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Bridge.CuspSubgroups
import Canon.Lemmas.Hyperbolic.FiniteVolumeQuotient
import Canon.Lemmas.Hyperbolic.OrientationSign
import Canon.Lemmas.Hyperbolic.VirtualProperties.Covers.Subcover
import Canon.Lemmas.Links3.Proofs.Hyperbolic.HalfSpaceBoundary
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Hyperbolic.Structure

/-!
# The parabolic fixed points of a lattice

A point at infinity is a parabolic fixed point of a torsion-free lattice when it is the only
boundary point that some element of the lattice fixes.  The group of a hyperbolic 3-manifold of
finite volume contains free abelian groups of rank two that fix its parabolic fixed points.

## Main results

* `Published3.Links.ParabolicPoint.isParabolicFixedPoint_iff`
* `Published3.Links.ParabolicPoint.exists_mulEquiv`
-/

open Hyperbolic Hyperbolic.HalfSpaceModel MeasureTheory Published3.HyperboloidModel
open Published3.Links.HalfSpaceBoundary

noncomputable section

namespace Published3.Links.ParabolicPoint

/-- A matrix acts on the Riemann sphere by its Möbius transformation. -/
theorem boundaryAction_moebius (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : OnePoint ℂ) :
    boundaryAction (moebius A) p = moebiusAtInfinity A p := by
  rw [← SphereAtInfinity.sphereMap_eq, sphereMap_moebius]

/-- The boundary points fixed by an isometry. -/
theorem toBoundary_mem_fixedBoundary
    {g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace} {p : OnePoint ℂ} :
    toBoundary p ∈ fixedBoundary (conjUpperHalfSpace g) ↔ boundaryAction g p = p := by
  rw [mem_fixedBoundary, boundaryMap_conjUpperHalfSpace, toBoundary.injective.eq_iff]

/-- An isometry fixes one boundary point only. -/
theorem fixedBoundary_eq_singleton_iff
    {g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace} {p : OnePoint ℂ} :
    fixedBoundary (conjUpperHalfSpace g) = {toBoundary p} ↔
      ∀ q, boundaryAction g q = q ↔ q = p := by
  simp only [Set.ext_iff, toBoundary.surjective.forall, toBoundary_mem_fixedBoundary,
    Set.mem_singleton_iff, toBoundary.injective.eq_iff]

/-- An isometry that fixes one boundary point only is not the identity. -/
theorem ne_one_of_forall {g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    {p : OnePoint ℂ} (h : ∀ q, boundaryAction g q = q ↔ q = p) : g ≠ 1 := by
  rintro rfl
  have h2 : ∀ q, q = p := fun q => (h q).1 <| by
    rw [map_one]
    rfl
  exact OnePoint.infty_ne_coe (0 : ℂ) ((h2 _).trans (h2 _).symm)

/-- **Parabolic fixed points** of a lattice: they are the boundary points that are the only ones
fixed by some element of the lattice. -/
theorem isParabolicFixedPoint_iff
    {Γ : Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)}
    (hΓ : IsTorsionFreeLattice (Γ.map conjUpperHalfSpace)) {p : OnePoint ℂ} :
    IsParabolicFixedPoint Γ p ↔
      ∃ g ∈ Γ, g ≠ 1 ∧ fixedBoundary (conjUpperHalfSpace g) = {toBoundary p} := by
  simp only [Checks.ParabolicFixedPoint.isParabolicFixedPoint_iff, ← boundaryAction_moebius,
    fixedBoundary_eq_singleton_iff]
  constructor
  · rintro ⟨A, hA, h⟩
    exact ⟨moebius A, hA, ne_one_of_forall h, h⟩
  · rintro ⟨g, hg, hg1, h⟩
    obtain ⟨A, hA⟩ := exists_moebius_eq_mul_self g
    refine ⟨A, hA ▸ mul_mem hg hg, hA ▸ fixedBoundary_eq_singleton_iff.1 ?_⟩
    have hgΓ : conjUpperHalfSpace g ∈ Γ.map conjUpperHalfSpace := ⟨g, hg, rfl⟩
    have hne : conjUpperHalfSpace g ≠ 1 := fun h1 =>
      hg1 (CompleteStructure.conjUpperHalfSpace_inj (h1.trans (map_one _).symm))
    have hp : boundaryAction g p = p := (h p).2 rfl
    rw [← fixedBoundary_eq_singleton_iff.2 h]
    refine fixedBoundary_eq_of_mem hΓ.free hΓ.finite_le ⟨_, mul_mem hg hg, rfl⟩ hgΓ ?_ hne
      (toBoundary_mem_fixedBoundary.2 ?_) (toBoundary_mem_fixedBoundary.2 hp)
    · rw [map_mul, ← pow_two]
      exact pow_ne_one hΓ.free hgΓ hne two_ne_zero
    · rw [map_mul, Homeomorph.mul_apply, hp, hp]

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X)

/-- The orientation cover of a manifold of finite volume has finite volume. -/
theorem volume_restrict_lt_top (hS : S.volume < ⊤) :
    (S.restrict (inf_le_left : S.Γ ⊓ orientationPreserving ≤ S.Γ)).volume < ⊤ := by
  obtain ⟨F, hF, hF1, -⟩ := S.exists_fundamentalDomain MeasurableSet.univ
    fun p => ⟨1, one_mem _, trivial⟩
  have hFS : volume F ≤ S.volume := by
    refine le_iSup₂_of_le F ⟨hF, fun g hg hg1 => Set.disjoint_left.2 ?_⟩ le_rfl
    rintro _ ⟨x, hx, rfl⟩ hgx
    exact hg1 (congrArg Subtype.val ((hF1 x).unique (y₁ := ⟨g, hg⟩) (y₂ := 1) hgx
      (by rwa [one_smul])))
  obtain ⟨g₀, hg₀, h₀⟩ : ∃ g₀ ∈ S.Γ, ∀ g ∈ S.Γ, g ∉ orientationPreserving →
      g₀ * g ∈ orientationPreserving := by
    by_cases h : ∃ g₀ ∈ S.Γ, g₀ ∉ orientationPreserving
    · obtain ⟨g₀, hg₀, h⟩ := h
      exact ⟨g₀, hg₀, fun g _ hg => mul_mem_orientationPreserving_iff.2 (by simp [h, hg])⟩
    · push Not at h
      exact ⟨1, one_mem _, fun g hg hg' => absurd (h g hg) hg'⟩
  refine ((S.restrict _).volume_le_of_forall_exists_mem (F := F ∪ g₀ '' F)
    (hF.union (g₀.toHomeomorph.measurableEmbedding.measurableSet_image.2 hF)) fun p => ?_).trans_lt
      ((measure_union_le _ _).trans_lt ?_)
  · obtain ⟨g, hg, -⟩ := hF1 p
    by_cases h : (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) ∈
        orientationPreserving
    · exact ⟨g, ⟨g.2, h⟩, Or.inl hg⟩
    · exact ⟨g₀ * g, ⟨mul_mem hg₀ g.2, h₀ g g.2 h⟩, Or.inr ⟨_, hg, rfl⟩⟩
  · rw [Hyperbolic.UpperHalfSpace.volume_image_isometryEquiv]
    exact ENNReal.add_lt_top.2 ⟨hFS.trans_lt hS, hFS.trans_lt hS⟩

/-- **The groups of the cusps.** A parabolic fixed point of the group of a manifold of finite volume
is fixed by a free abelian subgroup of rank two. -/
theorem exists_mulEquiv (hS : S.volume < ⊤) {p : OnePoint ℂ} (hp : IsParabolicFixedPoint S.Γ p) :
    ∃ H ≤ S.Γ, Nonempty (H ≃* Multiplicative (ℤ × ℤ)) ∧ ∀ g ∈ H, boundaryAction g p = p := by
  set Δ := S.Γ ⊓ orientationPreserving
  set S' := S.restrict (inf_le_left : Δ ≤ S.Γ)
  have hS' : S'.volume ≠ ⊤ := (volume_restrict_lt_top S hS).ne
  set r : Δ →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2) := conjUpperHalfSpace.comp Δ.subtype
  have hr : Function.Injective r := fun g h e =>
    Subtype.ext (CompleteStructure.conjUpperHalfSpace_inj e)
  have hrange : r.range = S'.Γ.map conjUpperHalfSpace := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
    rfl
  have hΓ : IsTorsionFreeLattice r.range := hrange ▸
    VolumeConjecture.Expansion.SmallKnots.isTorsionFreeLattice_map S' hS'
  obtain ⟨k, a, R, hc⟩ := hΓ.exists_cuspSystem two_ne_zero (mk' 0 1 one_pos)
  obtain ⟨A, hA, hfix⟩ := (Checks.ParabolicFixedPoint.isParabolicFixedPoint_iff _ _).1 hp
  simp only [← boundaryAction_moebius] at hfix
  have hF := fixedBoundary_eq_singleton_iff.2 hfix
  obtain ⟨i, _, ⟨h, rfl⟩, hh⟩ := hc.exists_cusp (r ⟨moebius A, hA, A, rfl⟩) ⟨_, rfl⟩
    (fun h1 => ne_one_of_forall hfix (congrArg Subtype.val (hr (h1.trans (map_one r).symm))))
    (hF ▸ Set.subsingleton_singleton)
  replace hh : boundaryMap (r h) (cuspPoint (a i)) = toBoundary p :=
    Set.mem_singleton_iff.1 (hF ▸ hh)
  obtain ⟨q, hq⟩ := toBoundary.surjective (cuspPoint (a i))
  rw [← hq] at hh
  have hq' : boundaryAction h q = p :=
    toBoundary.injective ((boundaryMap_conjUpperHalfSpace _ q).symm.trans hh)
  obtain ⟨e⟩ := LowDimensionalTopology.nonempty_mulEquiv_cuspGroup (fun b g hg =>
    LowDimensionalTopology.exists_translation_of_completeStructure S' hS' inf_le_right b (hrange ▸ hg)) hr hΓ
      hc i
  set f : Δ →* (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) :=
    (MulAut.conj h.1).toMonoidHom.comp Δ.subtype
  have hf : Function.Injective f := (MulAut.conj h.1).injective.comp Subtype.val_injective
  refine ⟨_, ?_, ⟨(Subgroup.equivMapOfInjective _ f hf).symm.trans e⟩, ?_⟩
  · rintro _ ⟨g, -, rfl⟩
    exact mul_mem (mul_mem h.2.1 g.2.1) (inv_mem h.2.1)
  · rintro _ ⟨g, hg, rfl⟩
    have hgq : boundaryAction g q = q := toBoundary_mem_fixedBoundary.1 (hq ▸ hg.2)
    change boundaryAction (h.1 * g.1 * h.1⁻¹) p = p
    rw [← hq', ← Homeomorph.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul,
      Homeomorph.mul_apply, hgq]

end Published3.Links.ParabolicPoint
