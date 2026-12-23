/-
The sign of a linear problem turned about a puncture.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedBent
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedCoefficients
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedRotation
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.ClosedViews
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.NeckExchange
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.OppositeNecks
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.TurnedCoefficients

/-!
# Problems turned about a puncture

A linear problem with punctures, closed by operators at all its ends, is a problem on the closed
disc.  In the coordinate `x₀ - 1 / z` it is the problem turned about the puncture `x₀`, closed at
its ends.  The two problems have the same unknowns but for the translation at the neck, which is
that at infinity for the one and that at the puncture for the other.

## Main results

* `KnotContact.DiscProblem.HasSign.turned`: the sign of the problem turned about.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

open LinkCoordinates (turnedPoint)

/-- Bent coordinates are near the given one in a bounded part. -/
private theorem eventually_bend (c A : ℝ) {η : ℝ} (hη : 0 < η) : ∀ᶠ s : ℝ in 𝓝 0, ∀ z : ℂ,
    ‖z‖ ≤ A → 1 + (c * s : ℝ) * z ≠ 0 ∧ ‖z / (1 + (c * s : ℝ) * z) - z‖ ≤ η := by
  have h1 : ∀ᶠ s : ℝ in 𝓝 0, |c * s| * |A| < 1 / 8 ∧ 2 * (|c * s| * |A|) * |A| < η :=
    .and ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_lt_const (by norm_num))
      ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_lt_const hη)
  filter_upwards [h1] with s ⟨hs, hs'⟩ z hz
  replace hz := hz.trans (le_abs_self A)
  obtain ⟨h2, h3, -⟩ := norm_bend hs.le (mul_le_mul_of_nonneg_left hz (abs_nonneg (c * s)))
  exact ⟨h2, h3.trans ((mul_le_mul_of_nonneg_left hz (by positivity)).trans hs'.le)⟩

private theorem add_mul_mem (a : ℝ) {b : ℝ} (hb : 0 ≤ b) {z : ℂ} (hz : z ∈ upperHalf) :
    a + b * z ∈ upperHalf := by
  simpa [upperHalf] using mul_nonneg hb hz

private theorem div_mem {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : z ∈ upperHalf) : z / b ∈ upperHalf := by
  rw [upperHalf, mem_ofPred_eq, Complex.div_ofReal_im]
  exact div_nonneg hz hb.le

/-- Closed coefficients are smooth at infinity. -/
private theorem mem_closedPotentials {C' : EndOperator} {r : Vec} (hC' : C'.IsCap r)
    {B : ℂ → Vec →L[ℝ] Vec} (hB : ContDiffOn ℝ ∞ B upperHalf) {s : ℝ} (hs : 0 < s)
    (h : ∀ z ∈ upperHalf, 1 ≤ s * ‖z‖ → B z = s • invertForm C'.potential (s * z)) :
    B ∈ closedPotentials := by
  classical
  refine ⟨hB, fun z => if z = 0 then s⁻¹ • C'.potential (z / s) else invertForm B z, fun z hz => ?_,
    fun z hz h0 => if_neg h0⟩
  rcases eq_or_ne z 0 with rfl | h0
  · refine (((hC'.isFramed.2.2.1.comp (contDiff_id.div_const (s : ℂ)).contDiffOn
      fun z hz => div_mem hs hz).const_smul s⁻¹) 0 hz).congr_of_eventuallyEq ?_ (if_pos rfl)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0 : ℂ) hs)] with w hw hw1
    split_ifs with hw0
    · rfl
    · rw [invertForm, h _ (invert_mem_upperHalf hw)]
      · exact EndOperator.invertForm_scaled C'.potential hs.ne' hw0
      · rw [norm_invert, ← div_eq_mul_inv, one_le_div (norm_pos_iff.2 hw0)]
        exact (mem_ball_zero_iff.1 hw1).le
  · refine (contDiffWithinAt_invertForm hB hz h0).congr_of_eventuallyEq ?_ (if_neg h0)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h0)] with w hw using if_neg hw

/-- The equations `q` read values in the set `A`. -/
private def ReadIn {n : ℕ} (q : Fin n → (ℂ → Vec) → ℝ) (A : Set ℂ) : Prop :=
  ∀ i, ∃ f : ℂ →₀ (Vec →L[ℝ] ℝ), (∀ z ∈ f.support, z ∈ A) ∧ ∀ ξ, q i ξ = f.sum fun z ℓ => ℓ (ξ z)

private theorem eventually_readIn {n k : ℕ} {q : Fin n → (ℂ → Vec) → ℝ} {y : Fin k → ℝ}
    (h : ∀ i, q i ∈ discForms y) {l : Filter ℝ} {p : ℝ → ℂ → Prop}
    (hp : ∀ z ∈ puncturedHalf y, ∀ᶠ t in l, p t z) :
    ∀ᶠ t in l, ReadIn q {z | z ∈ puncturedHalf y ∧ p t z} := by
  refine eventually_all.2 fun i => ?_
  obtain ⟨f, hf, hq⟩ := exists_finsupp_of_mem_discForms (h i)
  filter_upwards [(eventually_all_finset f.support).2 fun z hz => hp z (hf z hz)] with t ht
  exact ⟨f, fun z hz => ⟨hf z hz, ht z hz⟩, congrFun hq⟩

/-- The equations of the operator `C`, read along the map `g`. -/
private def readAt (C : EndOperator) (g : ℂ → ℂ) : List ((ℂ → Vec) → ℝ) :=
  List.ofFn fun i ξ => C.forms i fun z => ξ (g z)

section ReadAt

variable {C : EndOperator} {g g' h : ℂ → ℂ} {A : Set ℂ} (hA : ReadIn C.forms A)
include hA

private theorem map_readAt (hg : ∀ z ∈ A, h (g z) = g' z) :
    (readAt C g).map (fun q ξ => q fun z => ξ (h z)) = readAt C g' := by
  rw [readAt, List.map_ofFn]
  refine congrArg List.ofFn (funext₂ fun i ξ => ?_)
  obtain ⟨f, hf, hq⟩ := hA i
  change C.forms i _ = C.forms i _
  rw [hq, hq]
  exact Finset.sum_congr rfl fun z hz => congrArg (f z) (congrArg ξ (hg z (hf z hz)))

private theorem readAt_eq_zero {ξ : ℂ → Vec} (h : ∀ z ∈ A, ξ (g z) = 0) :
    ∀ q ∈ readAt C g, q ξ = 0 ∧ q 0 = 0 := by
  intro q hq'
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hq'
  obtain ⟨f, hf, hq⟩ := hA i
  dsimp only
  rw [hq, hq]
  exact ⟨Finset.sum_eq_zero fun z hz => (congrArg (f z) (h z (hf z hz))).trans (map_zero _),
    by simp [Finsupp.sum]⟩

private theorem readAt_mem (h : ∀ z ∈ A, g z ∈ upperHalf ∧ g z ≠ 0) :
    ∀ q ∈ readAt C g, q ∈ discForms fun _ : Fin 1 => (0 : ℝ) := by
  intro q hq'
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hq'
  obtain ⟨f, hf, hq⟩ := hA i
  exact EndOperator.comp_mem_discForms (fun z hz => mem_puncturedHalf_zero.2 (h z (hf z hz))) hq

end ReadAt

variable {m a n : ℕ} {k k' : ℤ} {x : Fin (m + 1) → ℝ} {F F' : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec}
  {B B' : ℂ → Vec →L[ℝ] Vec} {r : Vec} {v : Fin (m + 1) → Vec} {ψ ψ' : Fin a → ℂ → Vec}
  {top top' C' : EndOperator} {E : Fin (m + 1) → EndOperator} {Q Q' : Fin n → (ℂ → Vec) → ℝ}
  {σ σ' κ κ' : ℤˣ} {f : ℂ → Vec} {c : Fin a → ℝ} {c₀ c₁ R₀ : ℝ}

/-- The images of the added unknowns in the coordinate `x 0 - z⁻¹`. -/
private theorem map_images (hψ : ∀ j, ψ j ∈ discTargets x)
    (hψ' : ∀ j, ψ' j ∈ discTargets (turnedPoint x)) (h : ∀ j, ∀ z ∈ puncturedHalf (turnedPoint x),
      ψ' j z = ((starRingEnd ℂ) z ^ 2)⁻¹ • ψ j (x 0 - z⁻¹)) (φ : ℂ → Vec) :
    (List.ofFn ψ' ++ [φ]).map (fun φ z => invertForm φ (z - x 0)) =
      List.ofFn ψ ++ [fun z => invertForm φ (z - x 0)] := by
  rw [List.map_append, List.map_ofFn]
  refine congrArg (· ++ _) (congrArg List.ofFn (funext₂ fun j z => ?_))
  change invertForm (ψ' j) (z - x 0) = ψ j z
  have h3 : invert (z - x 0) = (x 0 - z)⁻¹ := by rw [invert, neg_div, ← div_neg, neg_sub, one_div]
  by_cases hz : z ∈ puncturedHalf x
  · have h4 := invertForm_invertForm (fun w => ψ j (x 0 + w)) (sub_ne_zero.2 (hz.2 0))
    rw [add_sub_cancel] at h4
    rw [← h4, invertForm, invertForm, invertForm, h3, invert, neg_div, one_div, ← sub_eq_add_neg]
    exact congrArg _ (h j _ ((isHalfPlaneMap_turnInv x).mapsTo hz))
  · rw [(hψ j).1 z hz, invertForm, h3]
    rcases eq_or_ne z (x 0) with rfl | h0
    · simp
    rw [(hψ' j).1 _ fun h4 => hz ?_, smul_zero]
    simpa using (isHalfPlaneMap_turn x).mapsTo h4

section Forms

variable {N s : ℝ} (hx : StrictMono x) (hs : 0 < s)
  (hE : ∀ i : Fin m, ReadIn (E i.succ).forms
    {z | z ∈ puncturedHalf (Fin.elim0 : Fin 0 → ℝ) ∧ ‖z‖ ≤ N})
  (hE₀ : ReadIn (E 0).forms {z | z ∈ puncturedHalf (fun _ : Fin 1 => (0 : ℝ)) ∧ ‖z‖ ≤ N})
  (hC' : ReadIn C'.forms {z | z ∈ puncturedHalf (fun _ : Fin 1 => (0 : ℝ)) ∧ ‖z‖ ≤ N})
  (hsq : ∀ (i : Fin m) (z : ℂ), ‖z‖ ≤ N → 1 + (-(x 0 - x i.succ)⁻¹ * s : ℝ) * z ≠ 0)
  (hsx : ∀ z : ℂ, ‖z‖ ≤ N → 1 + (x 0 * s : ℝ) * z ≠ 0)

/-- The equations of the operators at the punctures and at infinity of the problem turned about. -/
private def turnedForms (x : Fin (m + 1) → ℝ) (C' : EndOperator) (E : Fin (m + 1) → EndOperator)
    (s : ℝ) : List ((ℂ → Vec) → ℝ) :=
  (List.ofFn fun i : Fin (m + 1) => readAt
    (Fin.snoc (α := fun _ => EndOperator) (fun i => E i.succ) C' i) fun z => turnedPoint x i +
      (Fin.snoc (α := fun _ => ℝ) (fun i => (x 0 - x i.succ)⁻¹ ^ 2 * s) s i : ℝ) *
        Fin.snoc (α := fun _ => ℂ → ℂ) (fun i z => z / (1 + (-(x 0 - x i.succ)⁻¹ * s : ℝ) * z))
          (fun z => z / (1 + (x 0 * s : ℝ) * z)) i z).flatten ++
    readAt (E 0) fun z => invert z / s

/-- A point near a puncture of the problem turned about. -/
private theorem add_bend {p : ℂ} (hp : p ≠ 0) {z : ℂ} (h : 1 + -p⁻¹ * s * z ≠ 0) :
    p⁻¹ + p⁻¹ ^ 2 * s * (z / (1 + -p⁻¹ * s * z)) = (p * (1 + -p⁻¹ * s * z))⁻¹ := by
  generalize hD : 1 + -p⁻¹ * s * z = D at h ⊢
  field_simp
  rw [← hD]
  field_simp
  ring

include hx hs hE hE₀ hC' hsq hsx

private theorem map_turnedForms :
    (turnedForms x C' E s).map (fun q ξ => q fun z => ξ (x 0 + invert z)) =
      (List.ofFn fun i : Fin m => readAt (E i.succ) fun z => x i.succ + s * z).flatten ++
        readAt C' (fun z => invert z / s) ++ readAt (E 0) fun z => x 0 + s * z := by
  have h5 : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have e1 (i : Fin m) : (readAt (E i.succ) fun z => ((x 0 - x i.succ)⁻¹ : ℝ) +
      ((x 0 - x i.succ)⁻¹ ^ 2 * s : ℝ) * (z / (1 + (-(x 0 - x i.succ)⁻¹ * s : ℝ) * z))).map
        (fun q ξ => q fun z => ξ (x 0 + invert z)) =
      readAt (E i.succ) fun z => x i.succ + s * z := map_readAt (hE i) fun z hz => by
    have h3 := hsq i z hz.2
    have h4 : (x 0 - x i.succ : ℂ) ≠ 0 := by exact_mod_cast (sub_neg.2 (hx i.succ_pos)).ne
    push_cast at h3 ⊢
    rw [add_bend h4 h3, invert, neg_div, one_div, inv_inv, mul_add]
    field_simp
    ring
  have e2 : (readAt C' fun z => (0 : ℝ) + s * (z / (1 + (x 0 * s : ℝ) * z))).map
      (fun q ξ => q fun z => ξ (x 0 + invert z)) = readAt C' fun z => invert z / s :=
    map_readAt hC' fun z hz => by
      have h3 := hsx z hz.2
      have h4 : z ≠ 0 := by simpa using hz.1.2 0
      rw [invert, invert]
      push_cast at h3 ⊢
      field_simp
      ring
  have e3 : (readAt (E 0) fun z => invert z / s).map (fun q ξ => q fun z =>
      ξ (x 0 + invert z)) = readAt (E 0) fun z => x 0 + s * z := map_readAt hE₀ fun z hz => by
    have h4 : z ≠ 0 := by simpa using hz.1.2 0
    rw [invert, invert]
    field_simp
  rw [turnedForms, List.map_append, e3, List.map_flatten, List.map_ofFn, List.ofFn_succ',
    List.concat_eq_append, List.flatten_append, List.flatten_singleton]
  simp only [Function.comp_apply, Fin.snoc_castSucc, Fin.snoc_last, e1, e2]

private theorem turnedForms_mem :
    ∀ q ∈ turnedForms x C' E s, q ∈ discForms fun _ : Fin 1 => (0 : ℝ) := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  simp only [turnedForms, List.mem_append, List.mem_flatten, List.mem_ofFn]
  rintro q (⟨_, ⟨i, rfl⟩, hq⟩ | hq)
  · induction i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last] at hq
      refine readAt_mem hC' (fun z hz => ⟨add_mul_mem 0 hs.le (bend_mem hz.1.1 _), ?_⟩) q hq
      have h4 : z ≠ 0 := by simpa using hz.1.2 0
      simpa [h4, hs'] using hsx z hz.2
    | cast i =>
      simp only [Fin.snoc_castSucc] at hq
      have h4 : (x 0 - x i.succ : ℂ) ≠ 0 := by exact_mod_cast (sub_neg.2 (hx i.succ_pos)).ne
      refine readAt_mem (hE i) (fun z hz =>
        ⟨add_mul_mem _ (by positivity) (bend_mem hz.1.1 _), ?_⟩) q hq
      have h3 := hsq i z hz.2
      push_cast at h3 ⊢
      rw [add_bend h4 h3]
      exact inv_ne_zero (mul_ne_zero h4 h3)
  · refine readAt_mem hE₀ (fun z hz => ?_) q hq
    have h4 : z ≠ 0 := by simpa using hz.1.2 0
    exact ⟨div_mem hs (invert_mem_upperHalf hz.1.1), div_ne_zero (invert_ne_zero h4) hs'⟩

end Forms

/-- The unknown at the neck vanishes where the image of the cut-off translation does. -/
private theorem eq_zero_of_isNearNeck {C : EndOperator} {R η s : ℝ} {φ : ℂ → Vec} (hs : 0 < s)
    (h : C.IsNearNeck r R η fun z => s⁻¹ • φ (z / s)) {z : ℂ}
    (hz : invertForm (C.operator (neckVariation r R)) =ᶠ[𝓝 (s * z)] 0) : φ z = 0 := by
  have h1 : s⁻¹ • φ (s * z / s) = 0 := (h (s * z)).2 hz
  rwa [mul_div_cancel_left₀ _ (by exact_mod_cast hs.ne'),
    smul_eq_zero_iff_right (inv_ne_zero hs.ne')] at h1

/-- The unknowns at the two necks differ by the image of a section. -/
private theorem image_eq {φ₀ φ₁ S : ℂ → Vec} (hψ : ∀ j, ψ j ∈ discTargets x)
    (hφ₀ : φ₀ ∈ discTargets (Fin.elim0 : Fin 0 → ℝ))
    (hφ₁ : φ₁ ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) (h1 : φ₁ (x 0) = 0)
    (hS : ContDiffOn ℝ ∞ S upperHalf) (hS0 : S =ᶠ[𝓝 (x 0 : ℂ)] 0) (hc₀ : c₀ ≠ 0)
    (h : ∀ z ∈ upperHalf, z ≠ x 0 → dbarOperator (Fin.elim0 : Fin 0 → ℝ) B S z =
      c₀ • ((starRingEnd ℂ) (z - x 0) ^ 2)⁻¹ • φ₀ (-1 / (z - x 0)) + c₁ • φ₁ z +
        ∑ j, c j • ψ j z) :
    (fun z => invertForm φ₀ (z - x 0)) = ∑ j, -(c₀⁻¹ * c j) • ψ j + -(c₀⁻¹ * c₁) • φ₁ +
      dbarOperator (Fin.elim0 : Fin 0 → ℝ) B (c₀⁻¹ • S) := by
  rw [dbarOperator_smul (puncturedHalf_elim0 ▸ hS)]
  funext z
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
  by_cases hz : z ∈ upperHalf
  · rcases eq_or_ne z (x 0) with rfl | h0
    · have e2 : dbarOperator (Fin.elim0 : Fin 0 → ℝ) B S (x 0) = 0 :=
        (dbarOperator_congr hS0).trans (congrFun dbarOperator_zero _)
      have e3 (j) : ψ j (x 0) = 0 := (hψ j).1 _ fun h => h.2 0 rfl
      simp [h1, e2, e3, invertForm]
    · rw [h z hz h0, invertForm, invert, smul_add, smul_add, inv_smul_smul₀ hc₀, Finset.smul_sum]
      simp only [neg_smul, mul_smul, Finset.sum_neg_distrib]
      abel
  · have h1 : z - x 0 ≠ 0 := fun h => hz (by simp [sub_eq_zero.1 h, upperHalf])
    have e1 : φ₀ (invert (z - x 0)) = 0 := hφ₀.1 _ fun h => hz <| by
      simpa [invert_invert h1, upperHalf] using invert_mem_upperHalf h.1
    have e2 : dbarOperator (Fin.elim0 : Fin 0 → ℝ) B S z = 0 := if_neg fun h => hz h.1
    have e3 (j) : ψ j z = 0 := (hψ j).1 _ fun h => hz h.1
    simp [e1, e2, e3, invertForm, hφ₁.1 z fun h => hz h.1]

/-- **The sign of a linear problem turned about its first puncture.** -/
theorem DiscProblem.HasSign.turned (hx : StrictMono x)
    (hF' : ∀ s : ℝ, (∀ i, s ≠ turnedPoint x i) → F' s = F (x 0 - s⁻¹))
    (hB' : ∀ z ∈ puncturedHalf (turnedPoint x),
      B' z = ((starRingEnd ℂ) z ^ 2)⁻¹ • B (x 0 - z⁻¹))
    (hψ' : ∀ j, ∀ z ∈ puncturedHalf (turnedPoint x),
      ψ' j z = ((starRingEnd ℂ) z ^ 2)⁻¹ • ψ j (x 0 - z⁻¹))
    (hQ' : ∀ i ξ, Q' i ξ = Q i fun z => ξ ((x 0 - z)⁻¹)) (ha : Even a)
    (hP : DiscProblem.HasIndex ⟨m + 1, x, F, B, r, a, ψ⟩ k)
    (hP' : DiscProblem.HasIndex ⟨m + 1, turnedPoint x, F', B', v 0, a, ψ'⟩ k')
    (htop : top.IsCap r) (hC' : C'.IsCap r) (hE : ∀ i, (E i).IsCap (v i)) (htop' : top'.IsCap (v 0))
    (hends : DiscProblem.HasEnds ⟨m + 1, x, F, B, r, a, ψ⟩ top E)
    (hends' : DiscProblem.HasEnds ⟨m + 1, turnedPoint x, F', B', v 0, a, ψ'⟩ top'
      (Fin.snoc (fun i => E i.succ) C'))
    (hC : top.IsOpposite C' R₀)
    (hQ : DiscProblem.IsFramedBy ⟨m + 1, x, F, B, r, a, ψ⟩ Q)
    (hQ'' : DiscProblem.IsFramedBy ⟨m + 1, turnedPoint x, F', B', v 0, a, ψ'⟩ Q')
    (hσ : DiscProblem.HasSign ⟨m + 1, x, F, B, r, a, ψ⟩ top E Q σ)
    (hσ' : DiscProblem.HasSign ⟨m + 1, turnedPoint x, F', B', v 0, a, ψ'⟩ top'
      (Fin.snoc (fun i => E i.succ) C') Q' σ')
    (hκ : ∀ᶠ R in atTop, top.HasGluedSign C' r R κ)
    (hκ' : ∀ᶠ R in atTop, top'.HasGluedSign (E 0) (v 0) R κ')
    (hE0 : ∀ i, (E 0).forms i ∈ discForms fun _ : Fin 1 => (0 : ℝ))
    (hC0 : ∀ i, C'.forms i ∈ discForms fun _ : Fin 1 => (0 : ℝ))
    (hr : r ≠ 0) (hv : v 0 ≠ 0)
    (hf : ContDiffOn ℝ ∞ f (puncturedHalf x)) (hf0 : ∀ z ∉ puncturedHalf x, f z = 0)
    (hfF : ∀ s : ℝ, (∀ i, s ≠ x i) → f s ∈ (F s).range)
    (hBf : dbarOperator x B f = ∑ j, c j • ψ j)
    (hfx : ∀ i : Fin m, f =ᶠ[𝓝 (x i.succ : ℂ)] 0)
    (hf₀ : IsExpDecaying (-1) fun w => f (x 0 + Complex.exp w) - c₀ • v 0)
    (hf₁ : IsExpDecaying 1 fun w => f (Complex.exp w) - c₁ • r) (hc : 0 < c₀ * c₁)
    (hQf : ∀ i, Q i f = 0) :
    κ' * σ' = -((-1) ^ ((E 0).index * (∑ i : Fin m, (E i.succ).index + C'.index)) * (κ * σ)) := by
  have hψT (j) : ψ j ∈ discTargets x := hQ.1 j
  have hψT' (j) : ψ' j ∈ discTargets (turnedPoint x) := hQ''.1 j
  have hB : ContDiffOn ℝ ∞ B (puncturedHalf x) := by
    obtain ⟨-, -, Φ, A, b, hΦ, -⟩ := hP
    exact hΦ.contDiffOn_potential
  obtain ⟨R₁, hR₁, h7⟩ := hends.exists_closed hx.injective hB hE hC' hC
  obtain ⟨R₂, hR₂⟩ := (hE 0).exists_isStatic
  obtain ⟨R₃, hR₃⟩ := hC'.exists_isStatic
  have hN (z : ℂ) : ∀ᶠ N : ℝ in atTop, ‖z‖ ≤ N := eventually_ge_atTop _
  obtain ⟨N, ⟨hE₀N, hC'N⟩, hEN⟩ := (((eventually_readIn hE0 fun z _ => hN z).and
    (eventually_readIn hC0 fun z _ => hN z)).and (eventually_all.2 fun i : Fin m =>
      eventually_readIn (hE i.succ).isFramed.2.2.2.2.1 fun z _ => hN z)).exists
  obtain ⟨R, ⟨hκR, hκR'⟩, hRR⟩ := ((hκ.and hκ').and
    (eventually_ge_atTop (max (max N R₁) (max R₂ R₃)))).exists
  obtain ⟨⟨hNR, hR₁R⟩, hR₂R, hR₃R⟩ := (max_le_iff.1 hRR).imp max_le_iff.1 max_le_iff.1
  replace hR₂ := hR₂.mono hR₂R
  replace hR₃ := hR₃.mono hR₃R
  obtain ⟨A₁, η₁, hη₁, h1⟩ := DiscProblem.exists_hasClosedSign hP htop hE hends hQ hσ ha hκR
  obtain ⟨A₂, η₂, hη₂, h2⟩ := DiscProblem.exists_hasClosedSign
    (r := Fin.snoc (α := fun _ => Vec) (fun i => v i.succ) r) hP' htop'
    (Fin.lastCases (by simpa using hC') fun i => by simpa using hE i.succ) hends' hQ'' hσ' ha hκR'
  obtain ⟨b, hb, h10⟩ := exists_isClosedBy_turned (r := r) (r' := v 0) (ψ := ψ) (ψ' := ψ') hx hE hC'
    hF' hB'
  obtain ⟨η₃, hη₃, κ₀, hκ₀, h10⟩ := h10 η₂ hη₂
  obtain ⟨κ₁, hκ₁, t₁, ht₁, h7⟩ := h7 (min η₁ η₃) (lt_min hη₁ hη₃)
  have hκ₂ : 0 < min κ₁ κ₀ := lt_min hκ₁ hκ₀
  obtain ⟨t₂, ht₂, h10⟩ := h10 (min κ₁ κ₀) ⟨hκ₂, min_le_right _ _⟩ R₁ hR₁
  obtain ⟨t₃, ht₃, h1⟩ := h1 (min κ₁ κ₀) hκ₂ R₁
  obtain ⟨t₄, ht₄, h2⟩ := h2 (b * min κ₁ κ₀) (mul_pos hb hκ₂) (2 * R₁)
  have hc₀ := left_ne_zero_of_mul hc.ne'
  obtain ⟨ρ, hρ, h11⟩ := exists_exchange (hE 0) hR₂ hC' hR₃ hR₁R (lt_min hη₁ hη₂) hr hv hc₀
    (right_ne_zero_of_mul hc.ne') hends.image_eq_zero hf hf0 hfF hBf hfx hf₀ hf₁
  obtain ⟨η₄, hη₄, h12⟩ := hC'.exists_invertForm_eq_zero hR₃
  have hδ (z : ℂ) (hz : z ∈ puncturedHalf x) : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ≤ ‖z - x 0‖ ∧ δ * ‖z‖ ≤ 1 :=
    nhdsWithin_le_nhds ((eventually_le_nhds (norm_pos_iff.2 (sub_ne_zero.2 (hz.2 0)))).and
      ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_le_const one_pos))
  obtain ⟨δ, hQδ, hδ⟩ := ((eventually_readIn (q := Q) hQ.2.1 hδ).and self_mem_nhdsWithin).exists
  obtain ⟨t₅, ht₅, h11⟩ := h11 δ hδ
  let q (i : Fin m) : ℝ := (x 0 - x i.succ)⁻¹
  have hs : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s ∧ s < min (min t₁ t₂) (min t₃ (min t₄ t₅)) ∧
      (∀ i, q i ^ 2 * s < t₄ ∧ ∀ z : ℂ, ‖z‖ ≤ max N A₂ → 1 + (-q i * s : ℝ) * z ≠ 0 ∧
        ‖z / (1 + (-q i * s : ℝ) * z) - z‖ ≤ η₂) ∧ (s * N < ρ ∧ s * |x 0| < η₄) ∧
      ∀ z : ℂ, ‖z‖ ≤ max N A₂ → 1 + (x 0 * s : ℝ) * z ≠ 0 ∧
        ‖z / (1 + (x 0 * s : ℝ) * z) - z‖ ≤ η₂ := by
    have hlt (a : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ s : ℝ in 𝓝 0, a * s < b :=
      (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_lt_const hb
    have h0 : 0 < min (min t₁ t₂) (min t₃ (min t₄ t₅)) := by simp [*]
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((eventually_lt_nhds h0).and
      ((eventually_all.2 fun i => (hlt (q i ^ 2) ht₄).and
        (eventually_bend (-q i) (max N A₂) hη₂)).and (((hlt N hρ).and (hlt |x 0| hη₄)).and
          (eventually_bend (x 0) (max N A₂) hη₂))))] with s hs hs'
    exact ⟨hs, by simpa only [mul_comm s] using hs'⟩
  obtain ⟨s, hs0, hst, hsq, ⟨hsN, hsη⟩, hsx⟩ := hs.exists
  simp only [lt_min_iff] at hst
  obtain ⟨⟨hs1, hs2⟩, hs3, hs4, hs5⟩ := hst
  obtain ⟨T, hT1, hT2, hT3, hT4, hT5, hT6, hT7, hT8⟩ :=
    h7 (fun _ => s) s (fun _ => ⟨hs0, hs1⟩) ⟨hs0, hs1⟩
  have hT : DiscProblem.IsClosedBy ⟨m + 1, x, F, B, r, a, ψ⟩ E C' (fun _ => s) s R₁ (min κ₁ κ₀)
      (min η₁ η₃) T := DiscProblem.IsClosedBy.mono
    ⟨hT1, hT2, hT3, hT4, fun i => (hT5 i).2.2, hT6, hT7, hT8⟩ (min_le_left _ _)
      (lt_min hη₁ hη₃).le le_rfl
  obtain ⟨T', hT', hTF, hTB⟩ := h10 (fun _ => s) s T (fun _ => ⟨hs0, hs2⟩) ⟨hs0, hs2⟩
    (hT.mono le_rfl (lt_min hη₁ hη₃).le (min_le_right _ _)) (hT5 0).1 (hT5 0).2.1
  obtain ⟨φ₀, φ₁, S, hφ₀, hφ₀', hφ₁, hφ₁', hS, hS0, hSf, hSB⟩ :=
    h11 (fun _ => s) s _ _ T (fun _ => ⟨hs0, hs5⟩) ⟨hs0, hs5⟩ hT
  have key := h1 (fun _ => s) s T (fun _ z => z) φ₁ (fun _ => ⟨hs0, hs3⟩) ⟨hs0, hs3⟩
    (hT.mono le_rfl (lt_min hη₁ hη₃).le (min_le_left _ _))
    (fun i z hz _ => ⟨hz, by simpa using hη₁.le⟩) hφ₁ (hφ₁'.mono (min_le_left _ _))
  have key' := h2 (Fin.snoc (α := fun _ => ℝ) (fun i => q i ^ 2 * s) s) s T'
    (Fin.snoc (α := fun _ => ℂ → ℂ) (fun i z => z / (1 + (-q i * s : ℝ) * z))
      fun z => z / (1 + (x 0 * s : ℝ) * z)) φ₀ ?_ ⟨hs0, hs4⟩ hT' ?_ hφ₀
        (hφ₀'.mono (min_le_right _ _))
  rotate_left
  · refine Fin.lastCases (by simpa using ⟨hs0, hs4⟩) fun i => ?_
    have h3 : 0 < q i ^ 2 := sq_pos_of_ne_zero (inv_ne_zero (sub_neg.2 (hx i.succ_pos)).ne)
    simpa using ⟨mul_pos h3 hs0, (hsq i).1⟩
  · refine Fin.lastCases (fun z hz hzA => ?_) fun i z hz hzA => ?_
    · simp only [Fin.snoc_last]
      exact ⟨bend_mem hz (x 0 * s), (hsx z (hzA.trans (le_max_right _ _))).2⟩
    · simp only [Fin.snoc_castSucc]
      exact ⟨bend_mem hz (-q i * s), ((hsq i).2 z (hzA.trans (le_max_right _ _))).2⟩
  have hsq' (i : Fin m) (z : ℂ) (hz : ‖z‖ ≤ N) := ((hsq i).2 z (hz.trans (le_max_left _ A₂))).1
  have hsx' (z : ℂ) (hz : ‖z‖ ≤ N) := (hsx z (hz.trans (le_max_left _ A₂))).1
  have key₁ : (EndProblem.ofLists T'.1 T'.2 (List.ofFn ψ' ++ [φ₀])
      (List.ofFn Q' ++ turnedForms x C' E s)).HasClosedSign (κ' * σ') := by
    rw [turnedForms, ← List.append_assoc]
    exact key'
  replace key₁ := key₁.bent (x₀ := x 0) (F := T.1) (B := T.2) hT1 hT2 hT'.contDiff hT'.contDiffOn
    hTF hTB ?_ ?_
  · have hQQ : (List.ofFn Q').map (fun q ξ => q fun z => ξ (x 0 + invert z)) = List.ofFn Q := by
      rw [List.map_ofFn]
      refine congrArg List.ofFn (funext₂ fun i ξ => (hQ' i _).trans
        (congrArg _ (funext fun z => ?_)))
      simp [invert, div_eq_mul_inv]
    rw [map_images hψT hψT' hψ' φ₀, List.map_append, map_turnedForms hx hs0 hEN hE₀N hC'N hsq' hsx',
      hQQ, ← List.append_assoc] at key₁
    have key₂ : (EndProblem.ofLists T.1 T.2 (List.ofFn ψ ++ [φ₁]) (List.ofFn Q ++
        (readAt (E 0) fun z => x 0 + s * z) ++ ((List.ofFn fun i : Fin m => readAt (E i.succ)
          fun z => x i.succ + s * z).flatten ++ readAt C' fun z => invert z / s))).HasClosedSign
            (κ * σ) := by
      have e : (List.ofFn fun i : Fin (m + 1) => readAt (E i) fun z => x i + s * z).flatten =
          (readAt (E 0) fun z => x 0 + s * z) ++ (List.ofFn fun i : Fin m => readAt (E i.succ)
            fun z => x i.succ + s * z).flatten := by
        rw [List.ofFn_succ, List.flatten_cons]
      rw [List.append_assoc, ← List.append_assoc _ _ (readAt C' _), ← e, ← List.append_assoc]
      exact key
    replace key₂ := key₂.exchange (φ' := fun z => invertForm φ₀ (z - x 0)) (S := c₀⁻¹ • S)
      (d := fun j => -(c₀⁻¹ * c j)) (d₀ := -(c₀⁻¹ * c₁)) ?_ ?_ ?_ ?_ ?_
    · obtain ⟨Φ, hΦ⟩ := key₁.1
      refine (Units.ext ((key₁.2 Φ hΦ).unique (key₂.2 Φ hΦ))).trans ?_
      simp [readAt, Function.comp_def, List.sum_ofFn]
    · exact mem_closedPotentials hC' hT2 hs0 hT7
    · refine ⟨contDiffOn_const.smul hS.1, fun z hz => by simp [hS.2.1 z hz], ⟨(R * s)⁻¹,
        fun z hz hz' => ?_⟩, fun t => (T.1 t).range.smul_mem _ (hS.2.2 t)⟩
      rw [Pi.smul_apply, hS0 z hz (.inr (.inl ?_)), smul_zero]
      rwa [← mul_assoc, ← inv_le_iff_one_le_mul₀' (mul_pos hR₂.1 hs0)]
    · have h0 {z : ℂ} (hz : S z = 0) : (c₀⁻¹ • S) z = 0 := by rw [Pi.smul_apply, hz, smul_zero]
      have hsR {z : ℂ} (hz : ‖z‖ ≤ N) : ‖(s : ℂ) * z‖ ≤ N * s := by
        rw [norm_mul, Complex.norm_of_nonneg hs0.le, mul_comm]
        exact mul_le_mul_of_nonneg_right hz hs0.le
      simp only [List.mem_append, List.mem_flatten, List.mem_ofFn]
      rintro q ((⟨i, rfl⟩ | hq) | ⟨_, ⟨i, rfl⟩, hq⟩ | hq)
      · obtain ⟨g, hg, hQg⟩ := hQδ i
        refine ⟨(hQg _).trans ?_, (hQg _).trans (by simp [Finsupp.sum])⟩
        calc g.sum (fun z ℓ => ℓ ((c₀⁻¹ • S) z)) = c₀⁻¹ * g.sum fun z ℓ => ℓ (f z) := by
              rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun z hz => ?_
              rw [Pi.smul_apply, hSf z (hg z hz).1.1 (hg z hz).2.1 (hg z hz).2.2, map_smul,
                smul_eq_mul]
          _ = 0 := by rw [← hQg, hQf, mul_zero]
      · refine readAt_eq_zero hE₀N (fun z hz => h0 (hS0 _ (add_mul_mem _ hs0.le hz.1.1)
          (.inl ?_))) q hq
        rw [add_sub_cancel_left]
        exact (hsR hz.2).trans (mul_le_mul_of_nonneg_right hNR hs0.le)
      · refine readAt_eq_zero (hEN i) (fun z hz => h0 (hS0 _ (add_mul_mem _ hs0.le hz.1.1)
          (.inr (.inr ⟨i, ?_⟩)))) q hq
        rw [add_sub_cancel_left]
        exact (hsR hz.2).trans (mul_comm s N ▸ hsN.le)
      · refine readAt_eq_zero hC'N (fun z hz => h0 (hS0 _
          (div_mem hs0 (invert_mem_upperHalf hz.1.1)) (.inr (.inl ?_)))) q hq
        have h1 : z ≠ 0 := by simpa using hz.1.2 0
        rw [norm_div, Complex.norm_of_nonneg hs0.le, mul_div_cancel₀ _ hs0.ne', norm_invert,
          ← div_eq_mul_inv, one_le_div (norm_pos_iff.2 h1)]
        exact hz.2.trans hNR
    · rw [neg_lt_zero, ← div_eq_inv_mul]
      exact div_pos_iff.2 (mul_pos_iff.1 (mul_comm c₀ c₁ ▸ hc))
    · refine image_eq hψT hφ₀ hφ₁ (eq_zero_of_isNearNeck hs0 hφ₁' ?_) hS.1 ?_ hc₀ hSB
      · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
          (show ‖(s * x 0 : ℂ)‖ < η₄ by simpa [abs_of_pos hs0] using hsη)] with z hz
        exact h12 z (.inr hz.le)
      · filter_upwards [Metric.closedBall_mem_nhds (x 0 : ℂ) (mul_pos hR₂.1 hs0)] with z hz'
        by_cases hz : z ∈ upperHalf
        · exact hS0 z hz (.inl (mem_closedBall_iff_norm.1 hz'))
        · exact hS.2.1 z hz
  · rintro q hq
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hq
      obtain ⟨g, hg, hQg⟩ := hQδ i
      rw [funext (hQ' i)]
      exact EndOperator.comp_mem_discForms (fun z hz => mem_puncturedHalf_zero.2
        ⟨(isHalfPlaneMap_turnInv x).mapsTo_upperHalf (hg z hz).1.1,
          inv_ne_zero (sub_ne_zero.2 ((hg z hz).1.2 0).symm)⟩) hQg
    · exact turnedForms_mem hx hs0 hEN hE₀N hC'N hsq' hsx' q hq
  · rintro φ hφ
    rcases List.mem_append.1 hφ with hφ | hφ
    · obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hφ
      obtain ⟨η, hη, h0⟩ := hends'.image_eq_zero
      exact ⟨hends'.image_mem (hψT' j), η⁻¹, fun z hz =>
        h0 j z (.inl ((inv_le_iff_one_le_mul₀' hη).1 hz))⟩
    · rw [List.mem_singleton.1 hφ]
      obtain ⟨η, hη, h0⟩ := (hE 0).exists_invertForm_eq_zero hR₂
      refine ⟨hφ₀, 2 * (η * s)⁻¹, fun z hz => eq_zero_of_isNearNeck hs0 hφ₀' ?_⟩
      have h1 : 1 < η * ‖(s * z : ℂ)‖ := by
        rw [← div_eq_mul_inv, div_le_iff₀' (mul_pos hη hs0)] at hz
        rw [norm_mul, Complex.norm_of_nonneg hs0.le, ← mul_assoc]
        linarith
      filter_upwards [(isOpen_lt continuous_const (continuous_const.mul
        continuous_norm)).mem_nhds h1] with z hz
      exact h0 z (.inl hz.le)

end KnotContact

end
