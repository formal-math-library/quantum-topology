/-
Operators over a manifold with given limits at its ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Attached
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndClasses

/-!
# Operators with limits at the ends

Let a manifold have finitely many ends.  An operator over the manifold has the limit `K` at an end
if it splits into itself and `K` as the place of the cut moves away.  Operators with the same limits
which look the same off the ends differ by a limit of operators of finite rank.  If an operator over
the cylinder is attached to an end, the limit there changes.  So these operators have coherent
signs.

## Main definitions

* `FurtherProofs.InstantonKnot.AreEndCuts l P Y`: the ends are cut at places which move away.
* `FurtherProofs.InstantonKnot.HasCylinder l P Y K 𝒟₀`: the operators over the cylinder over an
  end.
* `FurtherProofs.InstantonKnot.endClass l P D K`: the operators with the limits `K`.

## Main results

* `FurtherProofs.InstantonKnot.sub_mem_of_mem_endClass`: operators with the same limits.
* `FurtherProofs.InstantonKnot.AreEndCuts.hasEnds`: the operators for all limits.
-/

open Filter Topology Function

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {ι κ : Type*} {l : Filter ι} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section Splitting

variable {X Y : ι → Type*} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)] {E' F' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] {P : ∀ i, Pieces (X i) (Y i) E' F'}
  {T T' : ∀ i, X i →L[ℝ] Y i} {S S' : E' →L[ℝ] F'}

theorem IsSplitting.add (h : IsSplitting l P T S) (h' : IsSplitting l P T' S') :
    IsSplitting l P (fun i => T i + T' i) (S + S') := fun ε hε => by
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with i h1 h2
  exact (h1.add h2).mono (add_halves ε).le

theorem IsSplitting.sub (h : IsSplitting l P T S) (h' : IsSplitting l P T' S') :
    IsSplitting l P (fun i => T i - T' i) (S - S') := by
  simp only [sub_eq_add_neg]
  exact h.add fun ε hε => (h' ε hε).mono fun _ h1 => h1.neg

end Splitting

section Tail

variable {E₀ F₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup F₀]
  [NormedSpace ℝ F₀] {P : ι → Pieces E F (E × E₀) (F × F₀)} {U : E →L[ℝ] F}

/-- An operator with the limit zero is small far out on the end. -/
theorem IsExhausting.tendsto_comp_tail (hP : IsExhausting l P)
    (hU : IsSplitting l P (fun _ => U) (U.prodMap 0)) :
    Tendsto (fun a => U ∘L (P a).tail) l (𝓝 0) := by
  obtain ⟨c, hc1, -, hc⟩ := hP.exists_one_le 1
  have hc0 : 0 < c := zero_lt_one.trans_le hc1
  refine squeeze_zero_norm' (a := fun a => ‖U ∘L (P a).tail‖) (.of_forall fun _ => le_rfl)
    (Metric.tendsto_nhds.2 fun ε hε => ?_)
  filter_upwards [hc, hU (ε / (2 * c)) (by positivity)] with a ha h
  rw [Real.dist_0_eq_abs, abs_norm]
  refine (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun u => ?_).trans_lt
    (half_lt_self hε)
  have h1 := h.comm_glue (0, ((P a).cut u).2)
  have h2 : (U.prodMap (0 : E₀ →L[ℝ] F₀)) (0, ((P a).cut u).2) = 0 := Prod.ext (map_zero U) rfl
  rw [h2, map_zero, sub_zero] at h1
  have h3 : ‖((0 : E), ((P a).cut u).2)‖ ≤ c * ‖u‖ :=
    norm_prod_le_iff.2 ⟨norm_zero.trans_le (by positivity), (norm_snd_le ((P a).cut u)).trans
      (ha.norm_cut u)⟩
  exact h1.trans ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by field_simp))

end Tail

variable {E₀ F₀ : κ → Type*} [∀ k, NormedAddCommGroup (E₀ k)] [∀ k, NormedSpace ℝ (E₀ k)]
  [∀ k, NormedAddCommGroup (F₀ k)] [∀ k, NormedSpace ℝ (F₀ k)]

/-- The ends of a manifold are cut at places which move away: the end `k` is cut by `P k`, and by
`Y k a` if it has been cut at the place `a`. -/
structure AreEndCuts (l : Filter ι) (P : ∀ k, ι → Pieces E F (E × E₀ k) (F × F₀ k))
    (Y : ∀ k, ι → ι → Pieces (E₀ k) (F₀ k) (E₀ k × E₀ k) (F₀ k × F₀ k)) : Prop where
  isExhausting (k : κ) : IsExhausting l (P k)
  exists_isBoundedBy (k : κ) : ∃ c, ∀ᶠ a in l, ∀ᶠ b in l, (Y k a b).IsBoundedBy c
  same (k : κ) : ∀ᶠ a in l, ∀ᶠ b in l, Pieces.IsTwoCuts (P k b) (P k a) (P k a) (Y k a b)
  different {j k : κ} : j ≠ k →
    ∀ᶠ a in l, ∀ᶠ b in l, Pieces.IsTwoCuts (P k b) (P j a).swap (P j a).swap (P k b)

/-- The operators in `𝒟₀ s t` over the cylinder over an end look like `K s` in one direction and
like `K t` in the other one. -/
structure HasCylinder {E₀ F₀ 𝓛 : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] (l : Filter ι)
    (P : ι → Pieces E F (E × E₀) (F × F₀)) (Y : ι → ι → Pieces E₀ F₀ (E₀ × E₀) (F₀ × F₀))
    (K : 𝓛 → E₀ →L[ℝ] F₀) (𝒟₀ : 𝓛 → 𝓛 → Set (E₀ →L[ℝ] F₀)) : Prop where
  mem (s : 𝓛) : K s ∈ 𝒟₀ s s
  isGlueing (r s t : 𝓛) : ∀ᶠ a in l, IsGlueing l (Y a) (𝒟₀ r t) (𝒟₀ r s) (𝒟₀ s t)
  agreeNear {s t : 𝓛} {T : E₀ →L[ℝ] F₀} : T ∈ 𝒟₀ s t → AgreeNear l P T (K s)
  eventually_norm_sub_le {s t : 𝓛} {T : E₀ →L[ℝ] F₀} : T ∈ 𝒟₀ s t → ∀ ε > 0, ∀ᶠ a in l, ∀ v,
    ‖(P a).cutF ((P a).glueF (0, (T - K s) v)) - (0, (T - K s) v)‖ ≤ ε * ‖v‖
  eventually_mem {s t : 𝓛} {T : E₀ →L[ℝ] F₀} : T ∈ 𝒟₀ s t → ∀ᶠ a in l, ∀ᶠ b in l,
    (T - K s) ∘L (.id ℝ E₀ - (Y a b).tail) ∈ approximable E₀ F₀
  isSplitting {s t : 𝓛} {T : E₀ →L[ℝ] F₀} : T ∈ 𝒟₀ s t →
    ∀ᶠ a in l, IsSplitting l (Y a) (fun _ => T) (T.prodMap (K t))

section Class

variable [Fintype κ]

/-- What is left of the elements if the ends are taken away. -/
noncomputable def core (P : ∀ k, ι → Pieces E F (E × E₀ k) (F × F₀ k)) (a : ι) : E →L[ℝ] E :=
  .id ℝ E - ∑ k, (P k a).tail

/-- The operators with the limits `K k` at the ends which look like `D` off the ends. -/
def endClass (l : Filter ι) (P : ∀ k, ι → Pieces E F (E × E₀ k) (F × F₀ k)) (D : E →L[ℝ] F)
    (K : ∀ k, E₀ k →L[ℝ] F₀ k) : Set (E →L[ℝ] F) :=
  {T | (∀ᶠ a in l, (T - D) ∘L core P a ∈ approximable E F) ∧
    ∀ k, IsSplitting l (P k) (fun _ => T) (T.prodMap (K k))}

variable {P : ∀ k, ι → Pieces E F (E × E₀ k) (F × F₀ k)} {D T T' : E →L[ℝ] F}
  {K : ∀ k, E₀ k →L[ℝ] F₀ k}

/-- **Operators with the same limits** differ by a limit of operators of finite rank. -/
theorem sub_mem_of_mem_endClass [l.NeBot] (hP : ∀ k, IsExhausting l (P k))
    (hT : T ∈ endClass l P D K) (hT' : T' ∈ endClass l P D K) : T' - T ∈ approximable E F := by
  have h1 (k : κ) : Tendsto (fun a => (T' - T) ∘L (P k a).tail) l (𝓝 0) := by
    refine (hP k).tendsto_comp_tail ?_
    have h2 := (hT'.2 k).sub (hT.2 k)
    have h3 : T'.prodMap (K k) - T.prodMap (K k) = (T' - T).prodMap 0 :=
      ContinuousLinearMap.ext fun x => Prod.ext rfl (sub_self _)
    rwa [h3] at h2
  have h2 : Tendsto (fun a => (T' - T) ∘L core P a) l (𝓝 (T' - T)) := by
    have h3 := (tendsto_const_nhds (x := T' - T)).sub (tendsto_finsetSum .univ fun k _ => h1 k)
    rw [Finset.sum_const_zero, sub_zero] at h3
    refine h3.congr fun a => ?_
    rw [core, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.comp_finsetSum]
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto h2 ?_
  filter_upwards [hT.1, hT'.1] with a h3 h4
  have h5 := sub_mem h4 h3
  rwa [← ContinuousLinearMap.sub_comp, sub_sub_sub_cancel_right] at h5

variable [DecidableEq κ] {Y : ∀ k, ι → ι → Pieces (E₀ k) (F₀ k) (E₀ k × E₀ k) (F₀ k × F₀ k)}
  {𝓛 : κ → Type*} {K : ∀ k, 𝓛 k → E₀ k →L[ℝ] F₀ k} {x : ∀ k, 𝓛 k} {k : κ} {t : 𝓛 k}
  {𝒟₀ : 𝓛 k → 𝓛 k → Set (E₀ k →L[ℝ] F₀ k)} {T₂ : E₀ k →L[ℝ] F₀ k}

namespace AreEndCuts

/-- Off the ends an attached operator is a limit of operators of finite rank. -/
private theorem eventually_attach_comp_core_mem (hP : AreEndCuts l P Y) {U : E₀ k →L[ℝ] F₀ k}
    (hU : ∀ᶠ a in l, ∀ᶠ b in l, U ∘L (.id ℝ (E₀ k) - (Y k a b).tail) ∈ approximable (E₀ k) (F₀ k)) :
    ∀ᶠ a in l, ∀ᶠ b in l, (P k a).attach U ∘L core P b ∈ approximable E F := by
  have h1 : ∀ᶠ a in l, ∀ j ≠ k, ∀ᶠ b in l,
      Pieces.IsTwoCuts (P j b) (P k a).swap (P k a).swap (P j b) :=
    eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hj => hP.different hj.symm
  filter_upwards [hU, hP.same k, h1] with a h2 h3 h4
  filter_upwards [h2, h3, eventually_all.2 fun j => eventually_imp_distrib_left.2 (h4 j)] with b
    h2 h3 h4
  have h5 : (P k a).attach U ∘L core P b = (P k a).glueF ∘L .inr ℝ F (F₀ k) ∘L
      (U ∘L (.id ℝ (E₀ k) - (Y k a b).tail)) ∘L .snd ℝ E (E₀ k) ∘L (P k a).cut := by
    refine ContinuousLinearMap.ext fun u => ?_
    have h6 : core P b u = u - (P k b).tail u - ∑ j ∈ Finset.univ.erase k, (P j b).tail u := by
      rw [core, sub_apply, sum_apply,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ k), sub_sub]
      rfl
    rw [ContinuousLinearMap.comp_apply, h6, map_sub, h3.attach_sub_tail, map_sum,
      Finset.sum_eq_zero fun j hj => (h4 j (Finset.ne_of_mem_erase hj)).attach_tail U u, sub_zero]
    rfl
  rw [h5]
  exact comp_mem_approximable _ (comp_mem_approximable _ (mem_approximable_comp h2 _))

omit [DecidableEq κ] in
/-- Far out on the ends an attached operator looks like the operator over the cylinder. -/
private theorem eventually_isSplitting_attach (hP : AreEndCuts l P Y) {U : E₀ k →L[ℝ] F₀ k}
    {C : E₀ k →L[ℝ] F₀ k} (hU : ∀ᶠ a in l, IsSplitting l (Y k a) (fun _ => U) (U.prodMap C)) :
    ∀ᶠ a in l, IsSplitting l (P k) (fun _ => (P k a).attach U) (((P k a).attach U).prodMap C) ∧
      ∀ j ≠ k, IsSplitting l (P j) (fun _ => (P k a).attach U) (((P k a).attach U).prodMap 0) := by
  have h1 : ∀ᶠ a in l, ∀ j ≠ k, ∀ᶠ b in l,
      Pieces.IsTwoCuts (P j b) (P k a).swap (P k a).swap (P j b) :=
    eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hj => hP.different hj.symm
  obtain ⟨c, hc1, -, hc⟩ := (hP.isExhausting k).exists_one_le 1
  filter_upwards [hU, hP.same k, h1, hc] with a h2 h3 h4 ha
  refine ⟨fun ε hε => ?_, fun j hj ε hε => (h4 j hj).mono fun b hb =>
    (hb.isSplit_attach_swap U).mono hε.le⟩
  have hc2 : 0 < c ^ 2 := by positivity
  filter_upwards [h2 (ε / c ^ 2) (by positivity), h3] with b h5 h6
  exact (h6.isSplit_attach ha ha hc1 (by positivity) h5).mono (mul_div_cancel₀ ε hc2.ne').le

/-- **An operator over the cylinder is attached to an end**: the limit at this end changes. -/
theorem eventually_add_attach_mem (hP : AreEndCuts l P Y)
    (h₀ : HasCylinder l (P k) (Y k) (K k) 𝒟₀) (hT : T ∈ endClass l P D fun i => K i (x i))
    (hT₂ : T₂ ∈ 𝒟₀ (x k) t) :
    ∀ᶠ a in l, T + (P k a).attach (T₂ - K k (x k)) ∈
      endClass l P D fun i => K i (update x k t i) := by
  have h1 : ∀ᶠ a in l, IsSplitting l (Y k a) (fun _ => T₂ - K k (x k))
      ((T₂ - K k (x k)).prodMap (K k t - K k (x k))) := by
    filter_upwards [h₀.isSplitting hT₂, h₀.isSplitting (h₀.mem (x k))] with a h1 h2
    exact h1.sub h2
  filter_upwards [hP.eventually_attach_comp_core_mem (h₀.eventually_mem hT₂),
    hP.eventually_isSplitting_attach h1] with a h2 ⟨h3, h4⟩
  refine ⟨?_, fun i => ?_⟩
  · filter_upwards [h2, hT.1] with b h5 h6
    rw [add_sub_right_comm, ContinuousLinearMap.add_comp]
    exact add_mem h6 h5
  · rcases eq_or_ne i k with rfl | hi
    · have h5 := (hT.2 i).add h3
      have h6 : T.prodMap (K i (x i)) + ((P i a).attach (T₂ - K i (x i))).prodMap
          (K i t - K i (x i)) = (T + (P i a).attach (T₂ - K i (x i))).prodMap (K i t) :=
        ContinuousLinearMap.ext fun v => Prod.ext rfl (add_sub_cancel _ _)
      dsimp only at h5 ⊢
      rwa [update_self, ← h6]
    · have h5 := (hT.2 i).add (h4 i hi)
      have h6 : T.prodMap (K i (x i)) + ((P k a).attach (T₂ - K k (x k))).prodMap 0 =
          (T + (P k a).attach (T₂ - K k (x k))).prodMap (K i (x i)) :=
        ContinuousLinearMap.ext fun v => Prod.ext rfl (add_zero _)
      dsimp only at h5 ⊢
      rwa [update_of_ne hi, ← h6]

/-- Operators are glued from operators with limits and operators over the cylinder. -/
private theorem eventually_isSplit (hP : AreEndCuts l P Y)
    (h₀ : HasCylinder l (P k) (Y k) (K k) 𝒟₀) (hT : T ∈ endClass l P D fun i => K i (x i))
    (hT₂ : T₂ ∈ 𝒟₀ (x k) t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in l, ∃ T' ∈ endClass l P D fun i => K i (update x k t i),
      (P k a).IsSplit T' (T.prodMap T₂) ε := by
  obtain ⟨c, hc1, -, hc⟩ := (hP.isExhausting k).exists_one_le 1
  have hc0 : 0 < c := zero_lt_one.trans_le hc1
  have hη : 0 < ε / (2 * (2 * c)) := by positivity
  filter_upwards [hP.eventually_add_attach_mem h₀ hT hT₂, hT.2 k _ (half_pos hε),
    h₀.agreeNear hT₂ _ hη, h₀.eventually_norm_sub_le hT₂ _ hη, hc] with a h1 h2 h3 h4 ha
  refine ⟨_, h1, ?_⟩
  have h5 := h2.add (ha.isSplit_attach hc0.le hη.le h3 h4)
  have h6 : T.prodMap (K k (x k)) + (0 : E →L[ℝ] F).prodMap (T₂ - K k (x k)) = T.prodMap T₂ :=
    ContinuousLinearMap.ext fun v => Prod.ext (add_zero _) (add_sub_cancel _ _)
  rw [h6] at h5
  refine h5.mono ?_
  have h7 : c * (ε / (2 * (2 * c))) = ε / 4 := by field_simp; norm_num
  linarith

variable [l.NeBot] {𝒟₀ : ∀ k, 𝓛 k → 𝓛 k → Set (E₀ k →L[ℝ] F₀ k)}

/-- One invertible operator with limits gives some for all limits. -/
private theorem isOperatorClass [CompleteSpace E] [CompleteSpace F] (hP : AreEndCuts l P Y)
    (h₀ : ∀ k, HasCylinder l (P k) (Y k) (K k) (𝒟₀ k)) {p q : ℕ}
    {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} (hS : corner S ∈ endClass l P D fun k => K k (x k))
    (hi : S.IsInvertible) (y : ∀ k, 𝓛 k) : IsOperatorClass (endClass l P D fun k => K k (y k)) where
  sub_mem := sub_mem_of_mem_endClass hP.isExhausting
  exists_isInvertible := by
    let f (y : ∀ k, 𝓛 k) : Prop := ∃ (p q : ℕ) (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)),
      corner S ∈ endClass l P D (fun k => K k (y k)) ∧ S.IsInvertible
    have h1 (y : ∀ k, 𝓛 k) (k : κ) (t : 𝓛 k) : f y → f (update y k t) := by
      rintro ⟨p₁, q₁, S₁, hS₁, i₁⟩
      obtain ⟨a, ha⟩ := ((h₀ k).isGlueing (y k) (y k) t).exists
      obtain ⟨p₂, q₂, S₂, hS₂, i₂⟩ := ha.second.exists_isInvertible
      obtain ⟨ε, hε, h1⟩ := (hP.isExhausting k).exists_isInvertible_glued
        (isInvertible_together i₁ i₂)
      rw [corner_together] at h1
      obtain ⟨b, h1, T, hT, h2⟩ := (h1.and (hP.eventually_isSplit (h₀ k) hS₁ hS₂ hε)).exists
      exact ⟨_, _, _, by rwa [Pieces.corner_glued], h1 T h2⟩
    refine (eq_of_update (f := f) (fun y k t => propext ⟨fun h => ?_, h1 y k t⟩) x y).mp
      ⟨p, q, S, hS, hi⟩
    have h2 := h1 _ k (y k) h
    rwa [update_idem, update_eq_self] at h2

/-- **The operators with limits** are glued from each other and from those over the cylinders. -/
theorem hasEnds [CompleteSpace E] [CompleteSpace F] (hP : AreEndCuts l P Y)
    (h₀ : ∀ k, HasCylinder l (P k) (Y k) (K k) (𝒟₀ k)) {p q : ℕ}
    {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} (hS : corner S ∈ endClass l P D fun k => K k (x k))
    (hi : S.IsInvertible) :
    HasEnds l P Y (fun y => endClass l P D fun k => K k (y k)) 𝒟₀ := by
  have hc := hP.isOperatorClass h₀ hS hi
  have hc₀ (k) (s t : 𝓛 k) : IsOperatorClass (𝒟₀ k s t) :=
    ((h₀ k).isGlueing s s t).exists.choose_spec.second
  have hg (y : ∀ k, 𝓛 k) (k : κ) (t : 𝓛 k) : IsGlueing l (P k)
      (endClass l P D fun i => K i (update y k t i)) (endClass l P D fun i => K i (y i))
        (𝒟₀ k (y k) t) :=
    ⟨hP.isExhausting k, hc _, hc _, hc₀ _ _ _, fun h h' => hP.eventually_isSplit (h₀ k) h h'⟩
  have hne (y : ∀ k, 𝓛 k) : ∃ T, T ∈ endClass l P D fun i => K i (y i) := by
    obtain ⟨_, _, S, hS, -⟩ := (hc y).exists_isInvertible
    exact ⟨_, hS⟩
  have hne₀ (k) (s t : 𝓛 k) : ∃ T, T ∈ 𝒟₀ k s t := by
    obtain ⟨_, _, S, hS, -⟩ := (hc₀ k s t).exists_isInvertible
    exact ⟨_, hS⟩
  refine ⟨hc, fun y k s t => ?_, fun y j k u t hjk => ?_⟩
  · obtain ⟨V, hV⟩ := hne₀ k (y k) t
    obtain ⟨T, hT⟩ := hne₀ k (y k) s
    have h1 := hg (update y k s) k t
    rw [update_idem, update_self] at h1
    refine ⟨h1, hg y k s, hg y k t, (h₀ k).isGlueing _ _ _, hP.exists_isBoundedBy k, hP.same k,
      V, hV, T, hT, V, K k t, ?_, fun ε hε => ((h₀ k).isSplitting hV).mono fun a ha => ha ε hε⟩
    refine ((h₀ k).agreeNear hT).trans fun ε hε => ((h₀ k).agreeNear hV ε hε).mono fun a ha v => ?_
    rw [norm_sub_rev]
    exact ha v
  · obtain ⟨T, hT⟩ := hne y
    obtain ⟨T₂, hT₂⟩ := hne₀ k (y k) t
    have h1 := hg (update y j u) k t
    rw [update_of_ne hjk.symm] at h1
    have h2 := hg (update y k t) j u
    rw [update_of_ne hjk, update_comm hjk.symm] at h2
    obtain ⟨c, hc⟩ := (hP.isExhausting k).exists_isBoundedBy
    obtain ⟨a, ha, h3⟩ := ((hP.eventually_add_attach_mem (h₀ k) hT hT₂).and
      (hP.different hjk.symm)).exists
    refine ⟨h1, (hg y j u).swap, h2.swap, .of_forall fun _ => hg y k t, ⟨c, .of_forall fun _ => hc⟩,
      hP.different hjk, _, ha, T, hT, T + (P k a).attach (T₂ - K k (y k)), K k t, fun ε hε => ?_,
      fun ε hε => .of_forall fun _ => ?_⟩
    · filter_upwards [h3] with b hb v
      rw [← neg_sub, norm_neg, ← sub_apply, add_sub_cancel_left, hb.attach_mixing_swap, norm_zero]
      positivity
    · have h4 := ha.2 k ε hε
      dsimp only at h4
      rwa [update_self] at h4

end AreEndCuts

end Class

end FurtherProofs.InstantonKnot
