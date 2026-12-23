/-
The dual lines on a manifold which is filled by a solid torus.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.CurveLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.PairLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Neck

/-!
# Lines on a filling

Let a solid torus be removed from a three-manifold and another one be glued in.  Lines in `ℂ²` which
are dual to a curve off the first torus may be made constant on it.  Then they extend to the second
one by lines which are dual to a curve there.

## Main definition

* `FurtherProofs.InstantonKnot.filledLine`: the lines on the filling.

## Main results

* `FurtherProofs.InstantonKnot.IsLineOf.exists_forall_eq`: lines which are constant off the curve.
* `FurtherProofs.InstantonKnot.isLineOf_filledLine`: the curve of the filling.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Manifold Function

noncomputable section

namespace FurtherProofs.InstantonKnot

open Official

/-- The line of a pair whose second coordinate is zero. -/
theorem pairLine_of_snd_eq_zero {z : ℂ} (hz : z ≠ 0) : pairLine (z, 0) = !![1, 0; 0, 0] := by
  have h : (lengthSq (z, 0) : ℂ) = z * conj z := by
    rw [coe_lengthSq]
    simp [mul_comm]
  ext a b
  rw [pairLine_apply, h]
  fin_cases a <;> fin_cases b <;> simp [hz]

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [NormalSpace M] [SigmaCompactSpace M]

/-- **Dual lines may be made constant** on a closed set which does not meet the curve. -/
theorem IsLineOf.exists_forall_eq {w : Set M} {P : M → Matrix (Fin 2) (Fin 2) ℂ}
    (h : IsLineOf I w P) {C : Set M} (hC : IsClosed C) (hd : Disjoint C w) :
    ∃ Q, IsLineOf I w Q ∧ ∀ x ∈ C, Q x = !![1, 0; 0, 0] := by
  classical
  obtain ⟨χ, h0, h1, -⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed I (n := ⊤) hC h.isClosed hd
  let f (x : M) : ℂ := χ x * (P x 1 0 / P x 0 0)
  let Q (x : M) : Matrix (Fin 2) (Fin 2) ℂ := if x ∈ w then P x else pairLine (1, f x)
  have hf (x) : ((1, f x) : ℂ × ℂ) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  have h2 {x : M} (hx : x ∈ w) : Q =ᶠ[𝓝 x] P := by
    filter_upwards [eventually_nhdsSet_iff_forall.1 h1 x hx] with y hy
    by_cases hy' : y ∈ w
    · exact if_pos hy'
    · obtain ⟨u, hu⟩ := h.exists_projectsOnto y
      rw [eq_pairLine_slope hu fun h' => hy' ((h.eq_zero_iff y).1 h')]
      simp [Q, f, hy', hy]
  have h3 {x : M} (hx : x ∉ w) : ∀ᶠ y in 𝓝 x, Q y = pairLine (1, f y) := by
    filter_upwards [h.isClosed.isOpen_compl.mem_nhds hx] with y hy using if_neg hy
  refine ⟨Q, ⟨⟨fun a b x => ?_, fun x => ?_⟩, fun x => ?_, fun x hx => ?_⟩, fun x hx => ?_⟩
  · by_cases hx : x ∈ w
    · exact (h.contMDiff a b x).congr_of_eventuallyEq ((h2 hx).mono fun y hy => congrFun₂ hy a b)
    · refine ContMDiffAt.congr_of_eventuallyEq ?_ ((h3 hx).mono fun y hy => congrFun₂ hy a b)
      have h4 : P x 0 0 ≠ 0 := fun h' => hx ((h.eq_zero_iff x).1 h')
      have h5 : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ × ℂ => p.1 • (p.2.1 * p.2.2⁻¹))
          (χ x, P x 1 0, P x 0 0) :=
        contDiffAt_fst.smul (contDiffAt_snd.fst.mul (contDiffAt_snd.snd.inv h4))
      exact (contDiff_pairLine_right a b).contMDiff.contMDiffAt.comp x (h5.contMDiffAt.comp x
        (χ.contMDiff.contMDiffAt.prodMk_space ((h.contMDiff 1 0 x).prodMk_space
          (h.contMDiff 0 0 x))))
  · by_cases hx : x ∈ w
    · exact (h2 hx).self_of_nhds ▸ h.exists_projectsOnto x
    · exact ⟨_, (h3 hx).self_of_nhds ▸ projectsOnto_pairLine (hf x)⟩
  · by_cases hx : x ∈ w
    · rw [(h2 hx).self_of_nhds, h.eq_zero_iff]
    · simpa [(h3 hx).self_of_nhds, pairLine_apply, hx] using (lengthSq_pos (hf x)).ne'
  · have h4 : (fun y => Q y 0 1) =ᶠ[𝓝 x] fun y => P y 0 1 :=
      (h2 hx).mono fun y hy => congrFun₂ hy 0 1
    rw [h4.mfderiv_eq]
    exact h.surjective_mfderiv x hx
  · have h4 : χ x = 0 := h0.self_of_nhdsSet x hx
    rw [(h3 (disjoint_left.1 hd hx)).self_of_nhds]
    simp only [f, h4, Complex.ofReal_zero, zero_mul]
    exact pairLine_of_snd_eq_zero one_ne_zero

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- Submersions can be recognised after a change of coordinates. -/
theorem surjective_mfderiv_of_comp {f : M → ℂ} {i : N → M} {g : N → ℂ} {x : N}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f (i x)) (hi : MDifferentiableAt J I i x)
    (h : f ∘ i =ᶠ[𝓝 x] g) (hg : Surjective (mfderiv J 𝓘(ℝ, ℂ) g x)) :
    Surjective (mfderiv I 𝓘(ℝ, ℂ) f (i x)) := by
  rw [← h.mfderiv_eq, mfderiv_comp x hf hi] at hg
  exact Surjective.of_comp (g := mfderiv J I i x) hg

end

variable {q : Circle × ℂ} {Y Y' : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [TopologicalSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] {τ : Circle × ℂ → Y}
  {ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) Y Y' ∞} {τ' : Circle × ℂ → Y'} {k : ℕ}

theorem exists_iterate_turn_eq (k : ℕ) (hq : q.2 ≠ 0) :
    ∃ q' : Circle × ℂ, q'.2 ≠ 0 ∧ turn^[k] q' = q := by
  induction k with
  | zero => exact ⟨q, hq, rfl⟩
  | succ k ih =>
    obtain ⟨q', hq', rfl⟩ := ih
    refine ⟨turn (turn q'), turn_snd_ne_zero_iff.2 (turn_snd_ne_zero_iff.2 hq'), ?_⟩
    rw [Function.iterate_succ_apply, turn_turn_turn hq']

namespace IsFilling

variable (h : IsFilling k τ ψ τ')
include h

theorem tube_mem_target_iff : τ' q ∈ ψ.target ↔ q.2 ≠ 0 := by
  rw [h.target_eq, mem_compl_iff, not_iff_not]
  exact ⟨fun ⟨a, ha⟩ => (congrArg Prod.snd (h.right.injective ha)).symm, fun hq => ⟨q.1, by
    rw [← hq]⟩⟩

theorem symm_apply_mem_range (hτ : Injective τ) {y : Y'} (hy : y ∈ ψ.target) :
    ψ.symm y ∈ range τ ↔ y ∈ range τ' := by
  have h0 := ψ.map_target hy
  rw [h.source_eq] at h0
  constructor
  · rintro ⟨q, hq⟩
    have h1 : q.2 ≠ 0 := fun h1 => h0 ⟨q.1, by rw [← h1]; exact hq⟩
    exact ⟨_, (h.apply_tube q h1).symm.trans ((congrArg ψ hq).trans (ψ.right_inv hy))⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨q', hq', rfl⟩ := exists_iterate_turn_eq k (h.tube_mem_target_iff.1 hy)
    refine ⟨q', ?_⟩
    rw [← h.apply_tube q' hq']
    refine (ψ.left_inv ?_).symm
    rw [h.source_eq]
    rintro ⟨a, ha⟩
    exact hq' (congrArg Prod.snd (hτ ha)).symm

end IsFilling

/-- The lines on a filling: they are given on the solid torus and off it. -/
def filledLine (ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) Y Y' ∞) (τ' : Circle × ℂ → Y')
    (Q : Y → Matrix (Fin 2) (Fin 2) ℂ) (D : Circle × ℂ → Matrix (Fin 2) (Fin 2) ℂ) :
    Y' → Matrix (Fin 2) (Fin 2) ℂ :=
  extend τ' D fun y => Q (ψ.symm y)

section

variable (hτ : Injective τ) (h : IsFilling k τ ψ τ') {Q : Y → Matrix (Fin 2) (Fin 2) ℂ}
  {D : Circle × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
include h

theorem filledLine_tube (q : Circle × ℂ) : filledLine ψ τ' Q D (τ' q) = D q :=
  h.right.injective.extend_apply D _ q

variable (hQ : ∀ q, Q (τ q) = !![1, 0; 0, 0])
  (hD : ∀ q : Circle × ℂ, 1 ≤ ‖q.2‖ → D q = !![1, 0; 0, 0])
include hτ hQ hD

/-- Off the solid torus the lines are those of the exterior. -/
theorem filledLine_eq {y : Y'} (hy : ∀ q, τ' q = y → 1 ≤ ‖q.2‖) :
    filledLine ψ τ' Q D y = Q (ψ.symm y) := by
  by_cases hy' : y ∈ range τ'
  · obtain ⟨q, rfl⟩ := hy'
    have h1 := hy q rfl
    have h2 : q.2 ≠ 0 := norm_pos_iff.1 (one_pos.trans_le h1)
    obtain ⟨q', hq'⟩ := (h.symm_apply_mem_range hτ (h.tube_mem_target_iff.2 h2)).2 ⟨q, rfl⟩
    rw [filledLine_tube h, hD q h1, ← hq', hQ]
  · exact extend_apply' _ _ _ hy'

/-- **The lines on a filling** are dual to the curve in the exterior and to that in the solid
torus. -/
theorem isLineOf_filledLine [T2Space Y'] {w : Set Y} (hw : IsLineOf (𝓡 3) w Q)
    {z : Set (Circle × ℂ)} (hz : IsLineOf ((𝓡 1).prod 𝓘(ℝ, ℂ)) z D) :
    IsLineOf (𝓡 3) (ψ '' w ∪ τ' '' z) (filledLine ψ τ' Q D) := by
  have h1 : IsClosed (τ' '' (univ ×ˢ Metric.closedBall 0 1)) :=
    ((isCompact_univ.prod (isCompact_closedBall 0 1)).image
      h.right.isLocalDiffeomorph.contMDiff.continuous).isClosed
  have h2 {y : Y'} (hy : y ∉ range τ') : y ∈ ψ.target :=
    h.target_eq ▸ fun ⟨a, ha⟩ => hy ⟨_, ha⟩
  have h3 {y : Y'} (hy : y ∉ range τ') : filledLine ψ τ' Q D =ᶠ[𝓝 y] Q ∘ ψ.symm := by
    filter_upwards [h1.isOpen_compl.mem_nhds fun h => hy (image_subset_range _ _ h)] with y' hy'
    refine filledLine_eq hτ h hQ hD fun q hq => ?_
    by_contra h4
    exact hy' ⟨q, ⟨trivial, mem_closedBall_zero_iff.2 (not_le.1 h4).le⟩, hq⟩
  have h4 {y : Y} (hy : y ∈ w) : y ∉ range τ := by
    rintro ⟨q, rfl⟩
    have h5 := (hw.eq_zero_iff _).2 hy
    simp [hQ] at h5
  have h5 {y : Y} (hy : y ∈ w) : y ∈ ψ.source := h.source_eq ▸ fun ⟨a, ha⟩ => h4 hy ⟨_, ha⟩
  have h6 {y : Y} (hy : y ∈ w) : ψ y ∉ range τ' := fun h7 => by
    rw [← h.symm_apply_mem_range hτ (ψ.map_source (h5 hy))] at h7
    exact h4 hy (ψ.left_inv (h5 hy) ▸ h7)
  have h7 {y : Y'} (hy : y ∉ range τ') (a b : Fin 2) := (hw.contMDiff a b).contMDiffAt.comp y
    (ψ.contMDiffOn_invFun.contMDiffAt (ψ.open_target.mem_nhds (h2 hy)))
  have hP : IsLineField (𝓡 3) (filledLine ψ τ' Q D) := by
    refine ⟨fun a b y => ?_, fun y => ?_⟩ <;> by_cases hy : y ∈ range τ'
    · obtain ⟨q, rfl⟩ := hy
      exact (h.right.isLocalDiffeomorph q).contMDiffAt_comp_iff.1
        ((hz.contMDiff a b q).congr_of_eventuallyEq (.of_forall fun q =>
          congrFun₂ (filledLine_tube h q) a b))
    · exact (h7 hy a b).congr_of_eventuallyEq ((h3 hy).mono fun _ h => congrFun₂ h a b)
    · obtain ⟨q, rfl⟩ := hy
      exact filledLine_tube h q ▸ hz.exists_projectsOnto q
    · exact (h3 hy).self_of_nhds ▸ hw.exists_projectsOnto _
  refine ⟨hP, fun y => ?_, fun y hy => ?_⟩
  · by_cases hy : y ∈ range τ'
    · obtain ⟨q, rfl⟩ := hy
      rw [filledLine_tube h, hz.eq_zero_iff, mem_union, h.right.injective.mem_set_image]
      exact ⟨.inr, fun h => h.resolve_left fun ⟨y, hy, hy'⟩ => h6 hy ⟨q, hy'.symm⟩⟩
    · rw [(h3 hy).self_of_nhds, comp_apply, hw.eq_zero_iff]
      refine ⟨fun h => .inl ⟨_, h, ψ.right_inv (h2 hy)⟩, ?_⟩
      rintro (⟨y, hy', rfl⟩ | ⟨q, -, rfl⟩)
      · exact ((ψ.left_inv (h5 hy')).symm ▸ hy' : ψ.symm (ψ y) ∈ w)
      · exact (hy ⟨q, rfl⟩).elim
  · obtain ⟨y, hy, rfl⟩ | ⟨q, hq, rfl⟩ := hy
    · have h8 := ψ.contMDiffOn_toFun.contMDiffAt (ψ.open_source.mem_nhds (h5 hy))
      refine surjective_mfderiv_of_comp ((hP.contMDiff 0 1).mdifferentiableAt (by simp))
        (h8.mdifferentiableAt (by simp)) ?_ (hw.surjective_mfderiv y hy)
      filter_upwards [ψ.open_source.mem_nhds (h5 hy), h8.continuousAt.eventually (h3 (h6 hy))]
        with y' hy' h9
      exact (congrFun₂ h9 0 1).trans (congrArg (Q · 0 1) (ψ.left_inv hy'))
    · exact surjective_mfderiv_of_comp ((hP.contMDiff 0 1).mdifferentiableAt (by simp))
        ((h.right.isLocalDiffeomorph q).contMDiffAt.mdifferentiableAt (by simp))
        (.of_forall fun q => congrFun₂ (filledLine_tube h q) 0 1) (hz.surjective_mfderiv q hq)

end

end FurtherProofs.InstantonKnot
