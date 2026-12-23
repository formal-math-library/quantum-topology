/-
Hypercoverings that are the same in every level.
-/
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.Hypercovering
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.PuncturedLine
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.RegularMap
import Canon.Lemmas.FurtherNotions.WeightFiltration.Point

/-!
# Constant hypercoverings

A smooth projective variety with a map to the one-point compactification of a variety that is
bijective over it is a hypercovering, the same in every level.  For example the projective line is
one of the punctured line.

## Main definitions

* `FurtherNotions.CompactifiedHypercovering.constant`
* `FurtherNotions.CompactifiedHypercovering.puncturedLine`

## Main results

* `FurtherNotions.isNormalCrossing_hyperplanes`: different coordinate hyperplanes of a projective space
  form a normal crossings divisor.
-/

namespace FurtherNotions

open ComplexVariety Module Module.Grassmannian Set Topology WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

/-- Different coordinate hyperplanes of a projective space form a normal crossings divisor. -/
theorem isNormalCrossing_hyperplanes {n s : ℕ} {e : Fin s → Fin n} (he : Function.Injective e) :
    IsNormalCrossing (hyperplanes e) := by
  intro A hA
  let g : (Fin 1 ⊕ Fin 0 → Fin n → ℂ) →L[ℂ] (Fin 0 → ℂ) × (Fin s → ℂ) :=
    .prod 0 (.pi fun j => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) (e j)).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ⊕ Fin 0 => Fin n → ℂ) (Sum.inl 0)))
  have hg (B) : g B = (0, fun j => B (Sum.inl 0) (e j)) := rfl
  refine ⟨{B | B (Sum.inl 0) ≠ 0}, 0, s, g, isOpen_ne_fun (by fun_prop) continuous_const,
    (mem_coframeSpace_points_iff A).1 hA, g.contDiff.contDiffOn, fun B hB => ?_, ?_, ?_⟩
  · rw [g.fderiv]
    refine fun y => ⟨fun _ => Function.extend e y.2 0, Prod.ext (Subsingleton.elim _ _) ?_⟩
    exact funext fun j => he.extend_apply _ _ j
  · ext B
    simp [mem_coframeSpace_points_iff, hg]
  · ext B
    simp [mem_coframeSpace_hyperplanes_iff, hg, and_comm]

/-- The empty set is a normal crossings divisor of a nonsingular variety. -/
theorem isNormalCrossing_empty {n a b : ℕ}
    {S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}
    (hS : IsNonsingularPair S) {D : Set S} (hD : ∀ x, x ∉ D) : IsNormalCrossing D := fun A hA => by
  obtain rfl := eq_empty_of_forall_notMem hD
  obtain ⟨U, r, g, hU, hAU, hg, hsurj, hSU⟩ := hS A hA
  refine ⟨U, r, 0, fun B => (g B, 0), hU, hAU, hg.prodMk contDiffOn_const, fun B hB => ?_, hSU.trans
    (by simp), ?_⟩
  · have hgB : DifferentiableAt ℂ g B :=
      (hg.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hB)
    have := (hgB.hasFDerivAt.prodMk (hasFDerivAt_const (0 : Fin 0 → ℂ) B)).fderiv
    rw [this]
    intro w
    obtain ⟨v, hv⟩ := hsurj B hB w.1
    exact ⟨v, Prod.ext hv (Subsingleton.elim _ _)⟩
  · simp [coframeSpace]

/-- A variety with a normal crossings divisor is nonsingular. -/
theorem IsNormalCrossing.isNonsingularPair {n a b : ℕ}
    {S : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)} {D : Set S}
    (hD : IsNormalCrossing D) : IsNonsingularPair S := by
  intro A hA
  obtain ⟨U, r, s, g, hU, hAU, hg, hd, hS, -⟩ := hD A hA
  refine ⟨U, r, fun B => (g B).1, hU, hAU, hg.fst, fun B hB => ?_, hS⟩
  have h := ((hg.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hB)).hasFDerivAt
  rw [h.fst.fderiv]
  exact Prod.fst_surjective.comp (hd B hB)

namespace CompactifiedHypercovering

/-- A smooth projective variety `S` with a map to the one-point compactification of `X` that is
bijective over `X` is a hypercovering of `X`, the same in each level. -/
noncomputable def constant {M : Type} [TopologicalSpace M] {X : ComplexVariety M}
    (S : SmoothProjectiveVariety) (ε : C(S.points, OnePoint M)) (hε : X.IsRegularOver ε)
    (hD : IsNormalCrossing (ε ⁻¹' {OnePoint.infty})) (hsurj : ∀ x : M, ∃ y, ε y = x)
    (hinj : ∀ y y', ε y = ε y' → ε y ≠ OnePoint.infty → y = y') (r : ℕ) :
    CompactifiedHypercovering X r where
  levels := overPoint S (r + 1)
  toBase _ := ε
  isRegularMap_toBase _ := (isRegularMap_ofPair_iff _).2 hε
  continuous_toBase _ := ε.continuous
  toBase_face _ _ _ _ := rfl
  isNormalCrossing _ := hD
  exists_toBase_eq := hsurj
  exists_face_zero_eq h y h01 h0 := ⟨y 0, fun i => by
    fin_cases i
    · rfl
    · exact hinj _ _ h01 h0⟩
  exists_face_succ_eq p h y hy h0 := ⟨y 0, fun i => by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · rfl
    · exact (hy 0 i (Fin.zero_le _)).symm⟩

/-- The projective line as a smooth projective variety. -/
def projectiveLine : SmoothProjectiveVariety where
  dim := 2
  codimFst := 1
  codimSnd := 0
  points := Points 2
  isZariskiClosed := isZariskiClosedPair_univ
  isNonsingular := (isNormalCrossing_hyperplanes Function.injective_id).isNonsingularPair

/-- The projective line with its ends as a hypercovering of the punctured line. -/
noncomputable def puncturedLine (r : ℕ) :
    CompactifiedHypercovering ComplexVariety.puncturedLine r :=
  constant projectiveLine collapse isRegularOver_collapse
    (collapse_preimage_infty ▸ isNormalCrossing_hyperplanes Function.injective_id)
    (fun x => ⟨inclusion x, collapse_inclusion x⟩)
    (fun y y' h h0 => by
      obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 h0
      rw [← collapse_eq_coe.1 hx.symm, ← collapse_eq_coe.1 (h.symm.trans hx.symm)]) r

end CompactifiedHypercovering

end FurtherNotions
