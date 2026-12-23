/-
The sizes of the derivatives of a form in two frames.
-/
import Canon.Lemmas.Manifold.FrameComparison.Divergence
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Perturbation

/-!
# Sizes of derivatives in two frames

If the matrices of two frames in each other are bounded with all derivatives, then the sizes of the
derivatives of a form up to any order along one frame are bounded by those along the other one.

## Main definition

* `FurtherProofs.PropertyP.IsBoundedFunction e r`: the function `r` is bounded with all its
  derivatives along the frame.

## Main results

* `FurtherProofs.PropertyP.exists_orderSize_sum_smul_le`: linear combinations of forms.
* `FurtherProofs.PropertyP.exists_orderSize_le_of_frame`,
  `FurtherProofs.PropertyP.exists_orderSize_ge_of_frame`: two frames.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι κ κ' : Type*} {e f : ι → (x : M) → TangentSpace I x} {r : M → ℝ}

/-- The function is smooth and bounded with all its derivatives along the frame. -/
structure IsBoundedFunction (e : ι → (x : M) → TangentSpace I x) (r : M → ℝ) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ r
  exists_le (l : List ι) : ∃ C : ℝ≥0, ∀ x, ‖l.foldr (frameDeriv e) r x‖₊ ≤ C

/-- A form has the size of its components. -/
theorem orderSize_eq_sum [Fintype ι] [Fintype κ] (m : ℕ) (a : κ → M → ℍ[ℝ]) (x : M) :
    orderSize e m a x = ∑ k, orderSize e m (fun _ : Unit => a k) x := by
  induction m generalizing a with
  | zero => simp [orderSize, formSize]
  | succ m ih =>
    simp only [orderSize, Finset.sum_add_distrib]
    rw [ih, Finset.sum_comm]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => ih _)

variable [IsManifold I ∞ M]

namespace IsBoundedFunction

/-- Derivatives of bounded functions are bounded. -/
theorem frameDeriv (h : IsBoundedFunction e r) (he : IsLocalFrameOn I E ∞ e univ) (i : ι) :
    IsBoundedFunction e (frameDeriv e i r) where
  contMDiff := contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) h.contMDiff
  exists_le l := by
    obtain ⟨C, hC⟩ := h.exists_le (l ++ [i])
    exact ⟨C, fun x => by simpa using hC x⟩

/-- A smooth function which is constant outside of a compact set is bounded. -/
theorem of_isCompact [T2Space M] {K : Set M} (hK : IsCompact K) {c : ℝ}
    (hr : ContMDiff I 𝓘(ℝ) ∞ r) (he : IsLocalFrameOn I E ∞ e univ) (h : ∀ x ∉ K, r x = c) :
    IsBoundedFunction e r := by
  refine ⟨hr, fun l => ?_⟩
  induction l using List.reverseRecOn generalizing r c with
  | nil =>
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hr.continuous.continuousOn
    refine ⟨C.toNNReal + ‖c‖₊, fun x => ?_⟩
    by_cases hx : x ∈ K
    · have h1 : ‖r x‖₊ ≤ C.toNNReal := (hC x hx).trans (Real.le_coe_toNNReal C)
      exact h1.trans le_self_add
    · rw [List.foldr_nil, h x hx]
      exact le_add_self
  | append_singleton l i ih =>
    obtain ⟨C, hC⟩ := ih (c := 0)
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hr) fun x hx => by
        have h1 : r =ᶠ[𝓝 x] fun _ => c := by
          filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy using h y hy
        rw [Manifold.frameDeriv, h1.mfderiv_eq]
        exact frameDeriv_fun_const e i c x
    exact ⟨C, fun x => by simpa using hC x⟩

end IsBoundedFunction

variable [Fintype ι] [Fintype κ] [Fintype κ']

omit [IsManifold I ∞ M] in
private theorem orderSize_sumElim (m : ℕ) (a : κ → M → ℍ[ℝ]) (b : κ' → M → ℍ[ℝ]) (x : M) :
    orderSize e m (Sum.elim a b) x = orderSize e m a x + orderSize e m b x := by
  rw [orderSize_eq_sum, Fintype.sum_sum_type, orderSize_eq_sum m a, orderSize_eq_sum m b]
  rfl

/-- The size of a linear combination of functions. -/
private theorem exists_orderSize_single_le (he : IsLocalFrameOn I E ∞ e univ) (m : ℕ)
    {r : κ → M → ℝ} (hr : ∀ j, IsBoundedFunction e (r j)) :
    ∃ C : ℝ≥0, ∀ a : κ → M → ℍ[ℝ], (∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a j)) → ∀ x,
      orderSize e m (fun (_ : Unit) y => ∑ j, r j y • a j y) x ≤ C * orderSize e m a x := by
  induction m generalizing κ with
  | zero =>
    choose C hC using fun j => (hr j).exists_le []
    refine ⟨∑ j, C j, fun a _ x => ?_⟩
    simp only [orderSize, formSize, Finset.univ_unique, Finset.sum_singleton, Finset.mul_sum]
    refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [enorm_smul]
    refine mul_le_mul_left (ENNReal.coe_le_coe.2 ((hC j x).trans ?_)) _
    exact Finset.single_le_sum (f := C) (fun _ _ => zero_le) (Finset.mem_univ j)
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih hr
    choose D hD using fun i => ih (r := Sum.elim r fun j => frameDeriv e i (r j)) (by
      rintro (j | j)
      exacts [hr j, (hr j).frameDeriv he i])
    refine ⟨C + ∑ i, D i, fun a ha x => ?_⟩
    have hda : ∀ i j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (frameDeriv e i (a j)) := fun i j =>
      contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) (ha j)
    have h1 : ∀ i, frameDeriv e i (fun y => ∑ j, r j y • a j y) = fun y =>
        ∑ s, Sum.elim r (fun j => frameDeriv e i (r j)) s y •
          Sum.elim (fun j => frameDeriv e i (a j)) a s y := fun i => funext fun y => by
      refine (frameDeriv_finsetSum (f := fun j y => r j y • a j y) e i Finset.univ fun j _ =>
        ((hr j).contMDiff.mdifferentiableAt (by simp)).smul
          ((ha j).mdifferentiableAt (by simp))).trans ?_
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => frameDeriv_fun_smul e i
        ((hr j).contMDiff.mdifferentiableAt (by simp)) ((ha j).mdifferentiableAt (by simp))
    have h2 : ∀ i, orderSize e m (fun _ : Unit => frameDeriv e i fun y => ∑ j, r j y • a j y) x ≤
        D i * (orderSize e m (fun j => frameDeriv e i (a j)) x + orderSize e m a x) := fun i => by
      rw [h1, ← orderSize_sumElim]
      refine hD i _ ?_ x
      rintro (j | j)
      exacts [hda i j, ha j]
    refine (add_le_add (hC a ha x) (Finset.sum_le_sum fun i _ => h2 i)).trans ?_
    rw [ENNReal.coe_add, ENNReal.ofNNReal_finsetSum, add_mul, Finset.sum_mul]
    refine add_le_add (mul_le_mul_right le_self_add _) (Finset.sum_le_sum fun i _ =>
      mul_le_mul_right ?_ _)
    rw [add_comm]
    exact add_le_add le_rfl (Finset.single_le_sum
      (f := fun i => orderSize e m (fun j => frameDeriv e i (a j)) x) (fun _ _ => zero_le)
      (Finset.mem_univ i))

/-- **Linear combinations of forms** with bounded functions as coefficients. -/
theorem exists_orderSize_sum_smul_le (he : IsLocalFrameOn I E ∞ e univ) (m : ℕ)
    {r : κ' → κ → M → ℝ} (hr : ∀ i j, IsBoundedFunction e (r i j)) :
    ∃ C : ℝ≥0, ∀ a : κ → M → ℍ[ℝ], (∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a j)) → ∀ x,
      orderSize e m (fun i y => ∑ j, r i j y • a j y) x ≤ C * orderSize e m a x := by
  choose C hC using fun i => exists_orderSize_single_le he m (hr i)
  refine ⟨∑ i, C i, fun a ha x => ?_⟩
  rw [orderSize_eq_sum, ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => hC i a ha x

omit [IsManifold I ∞ M] in
/-- The derivatives along the frame are a part of the size. -/
private theorem orderSize_frameDeriv_single_le (m : ℕ) (u : M → ℍ[ℝ]) (x : M) :
    orderSize e m (fun i => frameDeriv e i u) x ≤ orderSize e (m + 1) (fun _ : Unit => u) x := by
  rw [orderSize_eq_sum]
  exact le_add_self

/-- **The size along a second frame** whose matrix in the first one is bounded. -/
theorem exists_orderSize_le_of_frame (he : IsLocalFrameOn I E ∞ e univ)
    (hf : IsLocalFrameOn I E ∞ f univ)
    (hR : ∀ i j, IsBoundedFunction e fun x => frameMatrix he f x i j) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ a : κ → M → ℍ[ℝ], (∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a j)) → ∀ x,
      orderSize f m a x ≤ C * orderSize e m a x := by
  suffices ∃ C : ℝ≥0, ∀ u : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u → ∀ x,
      orderSize f m (fun _ : Unit => u) x ≤ C * orderSize e m (fun _ : Unit => u) x by
    obtain ⟨C, hC⟩ := this
    refine ⟨C, fun a ha x => ?_⟩
    rw [orderSize_eq_sum, orderSize_eq_sum m a, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hC _ (ha j) x
  induction m with
  | zero => exact ⟨1, fun u _ x => by rw [ENNReal.coe_one, one_mul]; rfl⟩
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨D, hD⟩ := exists_orderSize_sum_smul_le he m hR
    refine ⟨C + C * D, fun u hu x => ?_⟩
    have h1 : (fun i => frameDeriv f i u) =
        fun i y => ∑ j, frameMatrix he f y i j • frameDeriv e j u y :=
      funext fun i => funext fun y => frameDeriv_eq_sum_frameMatrix_smul he f i u y
    have h2 : ∑ i, orderSize f m (fun _ : Unit => frameDeriv f i u) x ≤
        C * (D * orderSize e (m + 1) (fun _ : Unit => u) x) := by
      refine (Finset.sum_le_sum fun i _ => hC _ (contMDiff_frameDeriv
        (contMDiff_totalSpace_of_isLocalFrameOn hf i) hu) x).trans ?_
      rw [← Finset.mul_sum, ← orderSize_eq_sum m fun i => frameDeriv f i u, h1]
      exact mul_le_mul_right ((hD _ (fun j => contMDiff_frameDeriv
        (contMDiff_totalSpace_of_isLocalFrameOn he j) hu) x).trans
          (mul_le_mul_right (orderSize_frameDeriv_single_le m u x) _)) _
    have h3 : orderSize e m (fun _ : Unit => u) x ≤ orderSize e (m + 1) (fun _ : Unit => u) x :=
      le_self_add
    refine (add_le_add ((hC u hu x).trans (mul_le_mul_right h3 _)) h2).trans_eq ?_
    rw [ENNReal.coe_add, ENNReal.coe_mul, add_mul, mul_assoc]

/-- **The size along the first frame**, when its matrix in the second one is bounded. -/
theorem exists_orderSize_ge_of_frame (he : IsLocalFrameOn I E ∞ e univ)
    (hf : IsLocalFrameOn I E ∞ f univ)
    (hR : ∀ i j, IsBoundedFunction e fun x => frameMatrix hf e x i j) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ a : κ → M → ℍ[ℝ], (∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a j)) → ∀ x,
      orderSize e m a x ≤ C * orderSize f m a x := by
  suffices ∃ C : ℝ≥0, ∀ u : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ u → ∀ x,
      orderSize e m (fun _ : Unit => u) x ≤ C * orderSize f m (fun _ : Unit => u) x by
    obtain ⟨C, hC⟩ := this
    refine ⟨C, fun a ha x => ?_⟩
    rw [orderSize_eq_sum, orderSize_eq_sum m a, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hC _ (ha j) x
  induction m with
  | zero => exact ⟨1, fun u _ x => by rw [ENNReal.coe_one, one_mul]; rfl⟩
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨D, hD⟩ := exists_orderSize_sum_smul_le he m hR
    refine ⟨C + D * C, fun u hu x => ?_⟩
    have hdu : ∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (frameDeriv f j u) := fun j =>
      contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn hf j) hu
    have h1 : (fun i => frameDeriv e i u) =
        fun i y => ∑ j, frameMatrix hf e y i j • frameDeriv f j u y :=
      funext fun i => funext fun y => frameDeriv_eq_sum_frameMatrix_smul hf e i u y
    have h2 : ∑ i, orderSize e m (fun _ : Unit => frameDeriv e i u) x ≤
        D * (C * orderSize f (m + 1) (fun _ : Unit => u) x) := by
      rw [← orderSize_eq_sum m fun i => frameDeriv e i u, h1]
      refine (hD _ hdu x).trans (mul_le_mul_right ?_ _)
      rw [orderSize_eq_sum]
      refine (Finset.sum_le_sum fun j _ => hC _ (hdu j) x).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_right le_add_self _
    have h3 : orderSize f m (fun _ : Unit => u) x ≤ orderSize f (m + 1) (fun _ : Unit => u) x :=
      le_self_add
    refine (add_le_add ((hC u hu x).trans (mul_le_mul_right h3 _)) h2).trans_eq ?_
    rw [ENNReal.coe_add, ENNReal.coe_mul, add_mul, mul_assoc]

end FurtherProofs.PropertyP
