/-
Values on the slices of a product end and their translations in time.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Majorant
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Pointwise
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductShift
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductTime
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.GluePerturbation

/-!
# Values on the slices of a product end

Values on the slices of a product end give a self-dual form in the frame of the manifold.  If they
only depend on the connection on the slice, the form at late times is that of a connection which is
translated in time.

## Main definitions

* `FurtherProofs.PropertyP.fromSlices`: values on the slices in the frame of the manifold.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.exists_neckHalf`: the translations in time.
* `FurtherProofs.PropertyP.IsProductEnd.fromSlices_toFun_eq_toHalf`,
  `FurtherProofs.PropertyP.IsProductEnd.fromSlices_deriv_eq_toHalf`: slice terms at late times.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal RealInnerProductSpace
open Set Filter Manifold MeasureTheory Function

noncomputable section

namespace FurtherProofs.PropertyP

/-- The rotation of the self-dual parts is orthogonal. -/
theorem selfDualTurn_mem_orthogonalGroup {R : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) :
    selfDualTurn R ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  ext k l
  set L : FormSpace →ₗᵢ[ℝ] FormSpace :=
    ⟨(formTurn (valueTurn R)).toLinearMap, norm_formTurn_valueTurn hR⟩
  set v : Fin 3 → FormSpace := fun k => WithLp.toLp 2 (Fin.cons 0 (Pi.single k 1))
  have h1 : ∀ k i, L (v k) i =
      (Fin.cons 0 fun i => selfDualTurn R i k • (1 : ℍ[ℝ]) : Fin 4 → ℍ[ℝ]) i := fun k i => by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact formTurn_valueTurn_zero R (v k)
    · refine (formTurn_valueTurn_succ R (v k) i).trans ?_
      simp [v, Pi.single_apply]
  have h2 := L.inner_map_map (v k) (v l)
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_succ fun i => ⟪L (v k) i, L (v l) i⟫,
    Fin.sum_univ_succ fun i => ⟪v k i, v l i⟫] at h2
  have h3 : ⟪(1 : ℍ[ℝ]), 1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_one, one_pow]
  simp only [h1, v, Fin.cons_zero, Fin.cons_succ, inner_zero_left, zero_add,
    real_inner_smul_left, real_inner_smul_right, h3, mul_one] at h2
  refine (Eq.trans ?_ h2).trans ?_
  · rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm (selfDualTurn R i k) (selfDualTurn R i l)
  · rw [Matrix.one_apply, Finset.sum_eq_single k (fun i _ hi => by simp [hi]) (by simp),
      Pi.single_eq_same, Pi.single_apply]
    split_ifs with h
    · exact h3
    · exact inner_zero_right _

/-- The rotation of the self-dual parts is injective. -/
theorem eq_zero_of_sum_selfDualTurn {R : Matrix (Fin 4) (Fin 4) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) {w : Fin 3 → ℍ[ℝ]}
    (h : ∀ i, ∑ k, selfDualTurn R i k • w k = 0) : w = 0 := by
  have h1 : ∀ k l, ∑ i, selfDualTurn R i k * selfDualTurn R i l = if k = l then 1 else 0 :=
    fun k l => by
      have h2 := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1
        (selfDualTurn_mem_orthogonalGroup hR)) k) l
      rwa [Matrix.mul_apply, Matrix.one_apply] at h2
  funext k
  have h2 : ∑ i, selfDualTurn R i k • ∑ l, selfDualTurn R i l • w l = w k := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, h1, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  rw [← h2]
  exact Finset.sum_eq_zero fun i _ => by rw [h, smul_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M]
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- The time backwards from `c`. -/
theorem IsNeckTimeFunction.const_sub (h : IsNeckTimeFunction G e τ) (c : ℝ) :
    IsNeckTimeFunction G e fun x => c - τ x where
  contMDiff := contMDiff_const.sub h.contMDiff
  smul g x := by rw [h.smul]
  abs_frameDeriv_le i x := by
    have h1 := frameDeriv_comp_real (e := e) (p := fun t => c - t) (x := x) (t := τ)
      ((differentiable_const c).sub differentiable_id).differentiableAt
      (h.contMDiff.mdifferentiableAt (by simp)) i
    rw [deriv_const_sub, deriv_id'', neg_one_mul] at h1
    rw [h1, abs_neg]
    exact h.abs_frameDeriv_le i x

/-- The translation by `n`, as the identification of a half of a neck. -/
theorem IsProductEnd.exists_neckHalf (h : IsProductEnd G f e τ R j) {n : ℝ} (hn : 0 ≤ n) :
    ∃ s : OpenPartialHomeomorph M M,
      IsNeckHalf G e e s (fun x => 4 - τ x) (fun x => 2 + n - τ x) 2 ∧
        ∀ (t : ℝ) (y : N), 0 < t → s (j (t, y)) = j (t + n, y) := by
  obtain ⟨s, hs, hs', hsj⟩ := h.exists_translation n
  have h1 : ∀ (t : ℝ) (y : N), 0 < t → s (j (t, y)) = j (t + n, y) := fun t y ht =>
    hsj (t, y) ht (by linarith [show (t, y).1 = t from rfl])
  have h2 : ∀ x, x ∈ s.source ↔ 0 < τ x := fun x => by
    rw [hs', and_iff_left_iff_imp]
    intro hx
    linarith
  refine ⟨s, ⟨hs, ?_, ?_, fun x hx => ?_, fun g x hx => ?_⟩, h1⟩
  · ext x
    rw [h2]
    show 0 < τ x ↔ 4 - τ x < 2 * 2
    constructor <;> intro hx <;> linarith
  · ext x
    show x ∈ s.target ↔ 2 + n - τ x < 2
    constructor
    · intro hx
      have h3 := (h2 _).1 (s.map_target hx)
      obtain ⟨y, hy⟩ := h.exists_eq h3
      have h4 := s.right_inv hx
      rw [← hy, h1 _ _ h3] at h4
      rw [← h4, h.height _ (by simp only; linarith)]
      linarith
    · intro hx
      have h3 : 0 < τ x - n := by linarith
      obtain ⟨y, hy⟩ := h.exists_eq (x := x) (by linarith)
      have h4 := s.map_source ((h2 (j (τ x - n, y))).2 (by rwa [h.height (τ x - n, y) h3]))
      rwa [h1 _ _ h3, sub_add_cancel, hy] at h4
  · have h3 : 0 < τ x := by linarith [show 4 - τ x < 2 * 2 from hx]
    obtain ⟨y, hy⟩ := h.exists_eq h3
    rw [← hy, h1 _ _ h3, h.height (τ x + n, y) (by simp only; linarith), h.height (τ x, y) h3]
    ring
  · have h3 : 0 < τ x := by linarith [show 4 - τ x < 2 * 2 from hx]
    obtain ⟨y, hy⟩ := h.exists_eq h3
    rw [← hy, ← h.smul g _ _ h3, h1 _ _ h3, h1 _ _ h3, h.smul g _ _ (by linarith)]

/-- Inverse matrices acting on families of quaternions. -/
private theorem sum_smul_sum_smul_eq {A B : Matrix (Fin 3) (Fin 3) ℝ} (h : A * B = 1)
    (w : Fin 3 → ℍ[ℝ]) (i : Fin 3) : ∑ k, A i k • ∑ l, B k l • w l = w i := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← Matrix.mul_apply, h, Matrix.one_apply, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- Values on the slices of a product end, multiplied by a function of the time, in the frame of the
manifold. -/
def fromSlices (τ : M → ℝ) (R : N → Matrix (Fin 4) (Fin 4) ℝ) (j : OpenPartialHomeomorph (ℝ × N) M)
    (ρ : ℝ → ℝ) (V : ℝ → Fin 3 → N → ℍ[ℝ]) (i : Fin 3) (x : M) : ℍ[ℝ] :=
  if 0 < τ x then ρ (τ x) • ∑ k, selfDualTurn (R (j.symm x).2) k i • V (τ x) k (j.symm x).2 else 0

section Slices

variable (h : IsProductEnd G f e τ R j) {ρ : ℝ → ℝ} {V : ℝ → Fin 3 → N → ℍ[ℝ]} {t : ℝ} (ht : 0 < t)
  (y : N)
include h ht

theorem IsProductEnd.fromSlices_apply (i : Fin 3) : fromSlices τ R j ρ V i (j (t, y)) =
    ρ t • ∑ k, selfDualTurn (R y) k i • V t k y := by
  have h1 := h.height (t, y) ht
  rw [fromSlices, h1, if_pos ht, j.left_inv (h.mem_source ht)]

theorem IsProductEnd.fromSlices_eq {w : Fin 3 → ℍ[ℝ]}
    (hw : ∀ i, ∑ k, selfDualTurn (R y) i k • w k = ρ t • V t i y) (i : Fin 3) :
    fromSlices τ R j ρ V i (j (t, y)) = w i := by
  rw [h.fromSlices_apply ht, Finset.smul_sum]
  simp only [smul_comm (ρ t), ← hw]
  exact sum_smul_sum_smul_eq ((Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1
    (selfDualTurn_mem_orthogonalGroup (h.turn_mem y))) w i

theorem IsProductEnd.sum_smul_fromSlices (i : Fin 3) :
    ∑ k, selfDualTurn (R y) i k • fromSlices τ R j ρ V k (j (t, y)) = ρ t • V t i y := by
  simp only [h.fromSlices_apply ht, smul_comm _ (ρ t), ← Finset.smul_sum]
  exact congrArg (ρ t • ·) (sum_smul_sum_smul_eq ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1
    (selfDualTurn_mem_orthogonalGroup (h.turn_mem y))) (fun k => V t k y) i)

end Slices

section Translate

variable {s : OpenPartialHomeomorph M M} {n : ℝ} (h : IsProductEnd G f e τ R j)
  (hsj : ∀ (t : ℝ) (y : N), 0 < t → s (j (t, y)) = j (t + n, y))
include h hsj

/-- The slices of a translated form. -/
theorem IsProductEnd.sliceForm_toHalf {A : Fin 4 → M → ℍ[ℝ]}
    {t : ℝ} (ht : 1 ≤ t) :
    sliceForm R j (fun k => toHalf s (fun x => 4 - τ x) 2 (A k)) t = sliceForm R j A (t + n) := by
  funext i y
  have h1 := h.height (t, y) (one_pos.trans_le ht)
  have h2 : ∀ k, toHalf s (fun x => 4 - τ x) 2 (A k) (j (t, y)) = A k (j (t + n, y)) := fun k =>
    (toHalf_eq (by simp only [h1]; linarith)).trans (congrArg (A k) (hsj t y (one_pos.trans_le ht)))
  simp only [sliceForm, productForm, h2]

/-- Points before the translation. -/
theorem IsProductEnd.exists_symm_eq
    (hs : IsNeckHalf G e e s (fun x => 4 - τ x) (fun x => 2 + n - τ x) 2) {x : M} (hn : 0 ≤ n)
    (hx : n < τ x) : ∃ y, j (τ x, y) = x ∧ s.symm x = j (τ x - n, y) := by
  obtain ⟨y, hy⟩ := h.exists_eq (hn.trans_lt hx)
  have h1 : 0 < τ x - n := sub_pos.2 hx
  refine ⟨y, hy, ?_⟩
  have h2 : j (τ x - n, y) ∈ s.source := by
    rw [hs.source_eq]
    show 4 - τ (j (τ x - n, y)) < 2 * 2
    rw [h.height (τ x - n, y) h1]
    linarith
  have h3 := s.left_inv h2
  rwa [hsj _ _ h1, sub_add_cancel, hy] at h3

end Translate

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N] {q : G → ℍ[ℝ]}
  {hf : IsLocalFrameOn J E' ∞ f univ} {S : SliceTerm hf q} {P : Perturbation (I := I) e q}
  {χ ρ : ℝ → ℝ} {A a : Fin 4 → M → ℍ[ℝ]} {x : M}

section Early

variable (h : IsProductEnd G f e τ R j) (hP : P.IsEndTerm S τ R j χ) (h0 : 0 < τ x)
  (hx : χ (τ x) = ρ (τ x)) (hA : IsConnection I q A)
include h hP h0 hx hA

/-- The term where the given perturbation has the right factor. -/
theorem IsProductEnd.fromSlices_toFun_eq (i : Fin 3) :
    fromSlices τ R j ρ (fun t => S.toFun (sliceForm R j A t)) i x = P.toFun A i x := by
  obtain ⟨y, hy⟩ := h.exists_eq h0
  rw [← hy]
  exact h.fromSlices_eq h0 y (w := fun k => P.toFun A k (j (τ x, y)))
    (fun i => (hP.toFun_eq i y hA h0).trans (by rw [hx])) i

theorem IsProductEnd.fromSlices_deriv_eq (ha : IsConnection I q a) (i : Fin 3) :
    fromSlices τ R j ρ (fun t => S.deriv (sliceForm R j A t) (sliceForm R j a t)) i x =
      P.deriv A a i x := by
  obtain ⟨y, hy⟩ := h.exists_eq h0
  rw [← hy]
  exact h.fromSlices_eq h0 y (w := fun k => P.deriv A a k (j (τ x, y)))
    (fun i => (hP.deriv_eq i y hA ha h0).trans (by rw [hx])) i

end Early

section Late

variable {s : OpenPartialHomeomorph M M} {n : ℝ} (h : IsProductEnd G f e τ R j)
  (hτ : IsNeckTimeFunction G e τ) (hn : 0 ≤ n)
  (hs : IsNeckHalf G e e s (fun x => 4 - τ x) (fun x => 2 + n - τ x) 2)
  (hsj : ∀ (t : ℝ) (y : N), 0 < t → s (j (t, y)) = j (t + n, y)) (hP : P.IsEndTerm S τ R j χ)
  (hx : n + 1 < τ x) (hx' : χ (τ x - n) = ρ (τ x)) (hA : IsConnection I q A)
include h hτ hn hs hsj hP hx hx' hA

/-- The term at late times is that of the translated form. -/
theorem IsProductEnd.fromSlices_toFun_eq_toHalf (i : Fin 3) :
    fromSlices τ R j ρ (fun t => S.toFun (sliceForm R j A t)) i x =
      P.toFun (fun k => toHalf s (fun x => 4 - τ x) 2 (A k)) i (s.symm x) := by
  obtain ⟨y, hy, hy'⟩ := h.exists_symm_eq hsj hs hn (by linarith)
  rw [hy', ← hy, h.height (τ x, y) (by simp only; linarith)]
  refine h.fromSlices_eq (by linarith) y
    (w := fun k => P.toFun (fun k => toHalf s (fun x => 4 - τ x) 2 (A k)) k (j (τ x - n, y)))
    (fun i => ?_) i
  rw [hP.toFun_eq i y (hs.isConnection_toHalf (hτ.const_sub 4) le_rfl hA) (by linarith), hx',
    h.sliceForm_toHalf hsj (by linarith), sub_add_cancel]

theorem IsProductEnd.fromSlices_deriv_eq_toHalf (ha : IsConnection I q a) (i : Fin 3) :
    fromSlices τ R j ρ (fun t => S.deriv (sliceForm R j A t) (sliceForm R j a t)) i x =
      P.deriv (fun k => toHalf s (fun x => 4 - τ x) 2 (A k))
        (fun k => toHalf s (fun x => 4 - τ x) 2 (a k)) i (s.symm x) := by
  obtain ⟨y, hy, hy'⟩ := h.exists_symm_eq hsj hs hn (by linarith)
  rw [hy', ← hy, h.height (τ x, y) (by simp only; linarith)]
  refine h.fromSlices_eq (by linarith) y
    (w := fun k => P.deriv (fun k => toHalf s (fun x => 4 - τ x) 2 (A k))
      (fun k => toHalf s (fun x => 4 - τ x) 2 (a k)) k (j (τ x - n, y))) (fun i => ?_) i
  have h1 := hτ.const_sub 4
  rw [hP.deriv_eq i y (hs.isConnection_toHalf h1 le_rfl hA) (hs.isConnection_toHalf h1 le_rfl ha)
    (by linarith), hx', h.sliceForm_toHalf hsj (by linarith), h.sliceForm_toHalf hsj (by linarith),
    sub_add_cancel]

end Late

end FurtherProofs.PropertyP
