import Canon.Lemmas.Lie.TwistedRMatrix.GradedStep
import Canon.Lemmas.Lie.TwistedRMatrix.LabelExtension

/-!
# The step of an isometry of labels

The operator of an isometry between two proper sets of labels of a principal grading, in the degrees
below the period, respects all brackets of positive degree. Its transpose respects those of negative
degree: in degree minus one the transpose inverts the isometry, and brackets with it intertwine.

## Main definitions

* `LieAlgebra.IsLabelStep`: the data.

## Main results

* `LieAlgebra.IsLabelStep.map_lie`: the operator on brackets of positive degrees.
* `LieAlgebra.IsLabelStep.map_lie_back`: the intertwining with the transpose.
* `LieAlgebra.IsLabelStep.back_lie`: the transpose on brackets of negative degrees.
* `LieAlgebra.IsLabelStep.isGradedStep`: the graded step.
-/

noncomputable section

open Module

namespace LieAlgebra

variable {K L ι κ : Type*} [Field K] [LieRing L] [LieAlgebra K L] {N : ℕ} {V : ℤ → Submodule K L}
  {h : LieSubalgebra K L} {γ : ι → L} {a b : κ → ι} {e : κ → L} {f x y z t : L} {i : κ} {l : ι}
  {m n : ℤ} {θ θ' : Module.End K L}

/-- The operator of an isometry between two proper sets of labels, with its transpose. -/
structure IsLabelStep (N : ℕ) (V : ℤ → Submodule K L) (h : LieSubalgebra K L) (γ : ι → L)
    (a b : κ → ι) (e : κ → L) (θ θ' : Module.End K L) : Prop where
  grading : IsPrincipalGrading N V h
  labelling : IsPrincipalLabelling V h γ
  extension : IsLabelExtension V h γ a b θ
  pair : IsLabelPair V h γ a b e fun i ↦ θ (e i)
  exists_notMem_left : ∃ l, l ∉ Set.range a
  exists_notMem_right : ∃ l, l ∉ Set.range b
  form_eq : ∀ x y, killingForm K L (θ' x) y = killingForm K L x (θ y)

namespace IsLabelStep

variable [FiniteDimensional K L] [IsSimple K L] [CharZero K] [IsAlgClosed K]
  (hs : IsLabelStep N V h γ a b e θ θ')
include hs

/-- The graph of the operator. -/
theorem mem_labelGraph (hx : x ∈ labelSpan V h γ (Set.range a)) :
    (x, θ x) ∈ labelGraph K e fun i ↦ θ (e i) := by
  obtain ⟨y, hy⟩ := hs.pair.exists_mem_labelGraph hs.grading hs.labelling hx
  rwa [hs.extension.eq_of_mem_labelGraph hs.pair hy]

/-- The values of the operator lie in the subalgebra of the second set of labels. -/
theorem map_mem_labelSpan (x : L) : θ x ∈ labelSpan V h γ (Set.range b) :=
  hs.grading.induction_loopWeight (p := fun x ↦ θ x ∈ labelSpan V h γ (Set.range b)) (by simp)
    (fun u v hu hv ↦ by rw [map_add]; exact add_mem hu hv) (fun t ht n x hx ↦ by
      by_cases hxa : x ∈ labelSpan V h γ (Set.range a)
      · exact (hs.pair.mem_labelSpan (hs.mem_labelGraph hxa)).2
      · rw [hs.extension.map_eq_zero t ht n x hx hxa]; exact zero_mem _) x

/-- The operator is zero on the weight vectors of degree one of the other labels. -/
theorem map_eq_zero_of_notMem (hl : l ∉ Set.range a) (hx : x ∈ loopWeight V h (γ l) 1) :
    θ x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact map_zero θ
  exact hs.extension.map_eq_zero _ (hs.labelling.isLoopWeight l).1 1 x hx fun h0 ↦
    hx0 (hs.grading.eq_zero_of_mem_labelSpan hs.labelling hl h0 hx)

variable [Finite ι]

/-- The operator is zero in degree zero. -/
theorem map_eq_zero (hx : x ∈ V 0) : θ x = 0 := by
  have := Fintype.ofFinite ι
  have hV := hs.grading
  obtain ⟨l, hl⟩ := hs.exists_notMem_left
  have hxh := hV.mem_of_zero x hx
  by_cases hxa : x ∈ labelSpan V h γ (Set.range a)
  · rw [hV.eq_zero_of_forall_killingForm hxh fun y hy ↦
      hV.killingForm_labelSpan hs.labelling hl hxa hy, map_zero]
  · exact hs.extension.map_eq_zero 0 (zero_mem h) 0 x (hV.mem_loopWeight_zero.2 hxh) hxa

/-- The operator on brackets of positive degrees. -/
theorem map_lie (hx : x ∈ V m) (hy : y ∈ V n) (hm : 0 < m) (hn : 0 < n) (hmn : m + n < N) :
    θ ⁅x, y⁆ = ⁅θ x, θ y⁆ := by
  have := Fintype.ofFinite ι
  have hV := hs.grading
  obtain ⟨l, hl⟩ := hs.exists_notMem_left
  refine hV.induction_degree (p := fun x ↦ θ ⁅x, y⁆ = ⁅θ x, θ y⁆) (by simp)
    (fun u v hu hv ↦ by rw [add_lie, map_add, map_add, add_lie, hu, hv]) (fun s hs' x hx ↦ ?_) hx
  refine hV.induction_degree (p := fun y ↦ θ ⁅x, y⁆ = ⁅θ x, θ y⁆) (by simp)
    (fun u v hu hv ↦ by rw [lie_add, map_add, map_add, lie_add, hu, hv]) (fun t ht y hy ↦ ?_) hy
  by_cases hxy : x ∈ labelSpan V h γ (Set.range a) ∧ y ∈ labelSpan V h γ (Set.range a)
  · exact hs.extension.map_lie x hxy.1 y hxy.2
  have h0 : ⁅θ x, θ y⁆ = 0 := by
    rcases not_and_or.1 hxy with h1 | h1
    · rw [hs.extension.map_eq_zero s hs' m x hx h1, zero_lie]
    · rw [hs.extension.map_eq_zero t ht n y hy h1, lie_zero]
  rw [h0]
  rcases eq_or_ne ⁅x, y⁆ 0 with h1 | h1
  · rw [h1, map_zero]
  · exact hs.extension.map_eq_zero (s + t) (add_mem hs' ht) (m + n) _ (hV.lie_mem_loopWeight hx hy)
      fun h2 ↦ hxy (hV.mem_labelSpan_of_lie hs.labelling hl hs' ht hx hy hm hn hmn h1 h2)

/-- The values of the operator commute when the degrees reach the period. -/
theorem lie_map_eq_zero (hx : x ∈ V m) (hy : y ∈ V n) (hm : 0 < m) (hn : 0 < n) (hmN : m < N)
    (hnN : n < N) (hmn : N ≤ m + n) : ⁅θ x, θ y⁆ = 0 := by
  have := Fintype.ofFinite ι
  have hV := hs.grading
  obtain ⟨l, hl⟩ := hs.exists_notMem_left
  refine hV.induction_degree (p := fun x ↦ ⁅θ x, θ y⁆ = 0) (by simp)
    (fun u v hu hv ↦ by rw [map_add, add_lie, hu, hv, add_zero]) (fun s hs' x hx ↦ ?_) hx
  refine hV.induction_degree (p := fun y ↦ ⁅θ x, θ y⁆ = 0) (by simp)
    (fun u v hu hv ↦ by rw [map_add, lie_add, hu, hv, add_zero]) (fun t ht y hy ↦ ?_) hy
  by_cases hxa : x ∈ labelSpan V h γ (Set.range a)
  · by_cases hya : y ∈ labelSpan V h γ (Set.range a)
    · rw [← hs.extension.map_lie x hxa y hya,
        hV.lie_eq_zero_of_le hs.labelling hl hs' ht hx hy hm hn hmN hnN hmn hxa hya, map_zero]
    · rw [hs.extension.map_eq_zero t ht n y hy hya, lie_zero]
  · rw [hs.extension.map_eq_zero s hs' m x hx hxa, zero_lie]

/-- The operator preserves the degrees. -/
theorem map_mem (hx : x ∈ V n) : θ x ∈ V n := by
  have hV := hs.grading
  have hN : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero hV.grading.ne_zero
  have key : ∀ k : ℕ, (k : ℤ) < N → ∀ x ∈ V k, θ x ∈ V k := fun k ↦ by
    induction k with
    | zero => exact fun _ x hx ↦ by rw [hs.map_eq_zero (by simpa using hx)]; exact zero_mem _
    | succ k ih =>
      intro hk x hx
      have h1 : ∀ e ∈ V 1, θ e ∈ V 1 := fun e he ↦
        hV.induction_one hs.labelling (p := fun e ↦ θ e ∈ V 1) (by simp)
          (fun u v hu hv ↦ by rw [map_add]; exact add_mem hu hv) (fun l v hv ↦ by
            by_cases hla : l ∈ Set.range a
            · obtain ⟨i, rfl⟩ := hla
              exact ((hs.extension.map_weight i).le ⟨v, hv, rfl⟩).1
            rw [hs.map_eq_zero_of_notMem hla hv]
            exact zero_mem _) he
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simpa using h1 x (by simpa using hx)
      refine Submodule.span_induction (p := fun x _ ↦ θ x ∈ V (k + 1 : ℕ)) ?_ (by simp)
        (fun u v _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
        (fun c u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ c hu) (hV.le_span_lie_one _ hx)
      rintro _ ⟨e, he, y, hy, rfl⟩
      have hy : y ∈ V k := by simpa using hy
      rw [hs.map_lie he hy one_pos (by omega) (by push_cast at hk; omega), Nat.cast_succ, add_comm]
      exact hV.grading.lie_mem (h1 e he) (ih (by omega) y hy)
  have h1 := Int.emod_nonneg n hN.ne'
  have h2 : V n = V (n % N).toNat := hV.grading.eq_of_dvd (by
    rw [Int.toNat_of_nonneg h1]; exact Int.dvd_self_sub_emod)
  rw [h2] at hx ⊢
  exact key _ (by rw [Int.toNat_of_nonneg h1]; exact Int.emod_lt_of_pos n hN) x hx

/-- The transpose inverts the isometry in degree minus one. -/
theorem back_mem (hf : f ∈ loopWeight V h (-γ (b i)) (-1)) :
    θ' f ∈ loopWeight V h (-γ (a i)) (-1) ∧
      killingForm K L (e i) (θ' f) = killingForm K L (θ (e i)) f := by
  have := Fintype.ofFinite ι
  have hV := hs.grading
  have hγ := hs.labelling
  have hp := hs.pair
  obtain ⟨l, hl⟩ := hs.exists_notMem_left
  obtain ⟨l', hl'⟩ := hs.exists_notMem_right
  have hai := (hγ.isLoopWeight (a i)).1
  have hbi := (hγ.isLoopWeight (b i)).1
  obtain ⟨f₀, hf₀, hff⟩ : ∃ f₀ ∈ loopWeight V h (-γ (a i)) (-1),
      killingForm K L (e i) f₀ = killingForm K L (θ (e i)) f := by
    obtain ⟨f₁, hf₁, hne⟩ := hV.exists_killingForm_ne_zero hai (hp.mem_left i) (hp.ne_zero_left i)
    exact ⟨(killingForm K L (θ (e i)) f / killingForm K L (e i) f₁) • f₁,
      Submodule.smul_mem _ _ hf₁, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne]⟩
  have hgraph : ∀ d ∈ labelGraph K e fun i ↦ θ (e i),
      killingForm K L d.1 f₀ = killingForm K L d.2 f := by
    intro d hd
    induction hd using LieSubalgebra.lieSpan_induction with
    | mem d hd =>
      obtain ⟨j, rfl⟩ := hd
      by_cases hij : j = i
      · subst hij
        exact hff
      · rw [hV.killingForm_eq_zero_of_add_ne_zero (hγ.isLoopWeight (a j)).1 (neg_mem hai)
          (hp.mem_left j) hf₀, hV.killingForm_eq_zero_of_add_ne_zero (hγ.isLoopWeight (b j)).1
          (neg_mem hbi) (hp.mem_right j) hf]
        · exact fun h0 ↦ hij (hp.injective_right (hγ.injective (add_neg_eq_zero.1 h0)))
        · exact fun h0 ↦ hij (hp.injective_left (hγ.injective (add_neg_eq_zero.1 h0)))
    | zero => simp
    | add c d _ _ hc hd =>
      rw [Prod.fst_add, Prod.snd_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
        hc, hd]
    | smul r d _ hd =>
      rw [Prod.smul_fst, Prod.smul_snd, map_smul, map_smul, LinearMap.smul_apply,
        LinearMap.smul_apply, hd]
    | lie c d hc hd _ _ =>
      obtain ⟨r, hr⟩ := hp.exists_lie_sub_mem hV hγ hf₀ hf hff hd
      have h1 := hV.killingForm_labelSpan_labelSpan hγ hl (hp.mem_labelSpan hc).1
        (hp.mem_labelSpan hr).1
      have h2 := hV.killingForm_labelSpan_labelSpan hγ hl' (hp.mem_labelSpan hc).2
        (hp.mem_labelSpan hr).2
      have h3 := hV.killingForm_labelSpan hγ hl (hp.mem_labelSpan hc).1 hai
      have h4 := hV.killingForm_labelSpan hγ hl' (hp.mem_labelSpan hc).2 hbi
      simp only [Prod.bracket_apply, Prod.fst_sub, Prod.snd_sub, Prod.smul_mk, map_sub, map_smul,
        h3, h4, smul_zero, sub_zero] at h1 h2
      rw [Prod.bracket_apply, LieModule.traceForm_apply_lie_apply,
        LieModule.traceForm_apply_lie_apply, ← lie_skew d.1, ← lie_skew d.2, map_neg, map_neg]
      exact (congrArg Neg.neg h1).trans (congrArg Neg.neg h2).symm
  have heq : θ' f = f₀ := by
    refine sub_eq_zero.1 ((IsKilling.killingForm_nondegenerate K L).1 _ fun x ↦ ?_)
    rw [map_sub, LinearMap.sub_apply, hs.form_eq, sub_eq_zero]
    refine hV.induction_loopWeight (p := fun x ↦ killingForm K L f (θ x) = killingForm K L f₀ x)
      (by simp) (fun u v hu hv ↦ by rw [map_add, map_add, map_add, hu, hv]) (fun t ht n x hx ↦ ?_) x
    by_cases hxa : x ∈ labelSpan V h γ (Set.range a)
    · rw [LieModule.traceForm_comm, ← hgraph _ (hs.mem_labelGraph hxa), LieModule.traceForm_comm]
    · rw [hs.extension.map_eq_zero t ht n x hx hxa, map_zero]
      by_contra h0
      refine hxa (mem_labelSpan (i := a i) ⟨i, rfl⟩ ?_)
      have h1 : t = γ (a i) := by
        by_contra hne
        refine h0 (hV.killingForm_eq_zero_of_add_ne_zero (neg_mem hai) ht hf₀ hx
          fun e ↦ hne ?_).symm
        exact (neg_add_eq_zero.1 e).symm
      have h2 : (N : ℤ) ∣ -1 + n := by
        by_contra hd
        exact h0 (hV.grading.form_eq_zero hd hf₀.1 hx.1).symm
      rwa [← h1, ← hV.loopWeight_eq_of_dvd (m := n) (by rwa [sub_eq_neg_add])]
  rw [heq]
  exact ⟨hf₀, hff⟩

omit [Finite ι] in
/-- The transpose is zero on the other weight vectors of degree minus one. -/
theorem back_eq_zero (hl : l ∉ Set.range b) (hf : f ∈ loopWeight V h (-γ l) (-1)) : θ' f = 0 :=
  (IsKilling.killingForm_nondegenerate K L).1 _ fun x ↦ by
    rw [hs.form_eq, hs.grading.killingForm_eq_zero_of_notMem hs.labelling hl hf
      (hs.map_mem_labelSpan x)]

/-- **The intertwining of the operator and its transpose.** -/
theorem map_lie_back (hf : f ∈ V (-1)) (hz : z ∈ V n) (hn : 1 < n) (hnN : n < N) :
    θ ⁅θ' f, z⁆ = ⁅f, θ z⁆ := by
  have := Fintype.ofFinite ι
  have hV := hs.grading
  have hγ := hs.labelling
  have hp := hs.pair
  obtain ⟨l, hl⟩ := hs.exists_notMem_left
  refine hV.induction_neg_one hγ (p := fun f ↦ θ ⁅θ' f, z⁆ = ⁅f, θ z⁆) (by simp)
    (fun u v hu hv ↦ by rw [map_add, add_lie, map_add, add_lie, hu, hv]) (fun l' f hf ↦ ?_) hf
  by_cases hl' : l' ∈ Set.range b
  swap
  · rw [hs.back_eq_zero hl' hf, zero_lie, map_zero,
      hV.lie_eq_zero_of_mem_labelSpan hγ hl' hf (hs.map_mem_labelSpan z)]
  obtain ⟨i, rfl⟩ := hl'
  have hai := (hγ.isLoopWeight (a i)).1
  obtain ⟨hf₀, hff⟩ := hs.back_mem hf
  refine hV.induction_degree (p := fun z ↦ θ ⁅θ' f, z⁆ = ⁅f, θ z⁆) (by simp)
    (fun u v hu hv ↦ by rw [lie_add, map_add, map_add, lie_add, hu, hv]) (fun t ht z hz ↦ ?_) hz
  by_cases hza : z ∈ labelSpan V h γ (Set.range a)
  · obtain ⟨r, hr⟩ := hp.exists_lie_sub_mem hV hγ hf₀ hf hff (hs.mem_labelGraph hza)
    have hr0 : r • γ (a i) = 0 := hV.eq_zero_of_forall_killingForm (h.smul_mem r hai) fun y hy ↦ by
      have h1 := hV.killingForm_labelSpan hγ hl (hp.mem_labelSpan hr).1 hy
      have h2 : killingForm K L ⁅θ' f, z⁆ y = 0 :=
        hV.grading.form_eq_zero (m := -1 + n) (n := 0) (fun hd ↦ by
          have := Int.le_of_dvd (by omega) hd
          omega) (hV.grading.lie_mem hf₀.1 hz.1) (hV.le_zero y hy)
      rw [Prod.bracket_apply, Prod.fst_sub, Prod.smul_fst, map_sub, LinearMap.sub_apply, h2,
        zero_sub, neg_eq_zero] at h1
      exact h1
    rw [(smul_eq_zero.1 hr0).resolve_right (hV.ne_zero_of_isLoopWeight_one (hγ.isLoopWeight _)),
      zero_smul, sub_zero] at hr
    exact hs.extension.eq_of_mem_labelGraph hp hr
  · rw [hs.extension.map_eq_zero t ht n z hz hza, lie_zero]
    rcases eq_or_ne ⁅θ' f, z⁆ 0 with h0 | h0
    · rw [h0, map_zero]
    · exact hs.extension.map_eq_zero _ (add_mem (neg_mem hai) ht) _ _ (hV.lie_mem_loopWeight hf₀ hz)
        fun h1 ↦ hza (hV.mem_labelSpan_of_lie_neg hγ hl ⟨i, rfl⟩ hf₀ ht hz hn hnN h0 h1)

/-- The operator vanishes on the brackets of degree zero with the values of its transpose in degree
minus one. -/
theorem map_lie_back_eq_zero (hf : f ∈ V (-1)) (hx : x ∈ V 0) : θ ⁅θ' f, x⁆ = 0 := by
  have := Fintype.ofFinite ι
  have hV := hs.grading
  have hγ := hs.labelling
  have hp := hs.pair
  obtain ⟨l, hl⟩ := hs.exists_notMem_left
  refine hV.induction_neg_one hγ (p := fun f ↦ θ ⁅θ' f, x⁆ = 0) (by simp)
    (fun u v hu hv ↦ by rw [map_add, add_lie, map_add, hu, hv, add_zero]) (fun l' f hf ↦ ?_) hf
  by_cases hl' : l' ∈ Set.range b
  swap
  · rw [hs.back_eq_zero hl' hf, zero_lie, map_zero]
  obtain ⟨i, rfl⟩ := hl'
  have hai := hγ.isLoopWeight (a i)
  obtain ⟨hf₀, -⟩ := hs.back_mem hf
  suffices θ (θ' f) = 0 by
    rw [← lie_skew, (mem_loopWeight.1 hf₀).2 x (hV.mem_of_zero x hx), map_neg, map_smul, this,
      smul_zero, neg_zero]
  rcases eq_or_ne (θ' f) 0 with h0 | h0
  · rw [h0, map_zero]
  refine hs.extension.map_eq_zero _ (neg_mem hai.1) _ _ hf₀ fun h1 ↦ ?_
  obtain ⟨w, hw, hne⟩ := hV.exists_killingForm_ne_zero (neg_mem hai.1) hf₀ h0
  rw [neg_neg, neg_neg] at hw
  exact hne (hV.killingForm_labelSpan_labelSpan hγ hl h1 (mem_labelSpan ⟨i, rfl⟩ hw))

/-- The transpose preserves the degrees. -/
theorem back_mem_degree (hx : x ∈ V n) : θ' x ∈ V n := by
  have hV := hs.grading.grading
  have hB := IsKilling.killingForm_nondegenerate K L
  suffices gradingProj N V n (θ' x) = θ' x by rw [← this]; exact gradingProj_mem N V n _
  refine sub_eq_zero.1 (hB.1 _ fun y ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, hV.form_gradingProj hB]
  refine LinearMap.congr_fun (hV.hom_ext (f := killingForm K L (θ' x) ∘ₗ gradingProj N V (-n))
    (f' := killingForm K L (θ' x)) fun m y hy ↦ ?_) y
  rw [LinearMap.comp_apply, hV.gradingProj_apply hB hy]
  split_ifs with hd
  · rfl
  · rw [map_zero, hs.form_eq, hV.form_eq_zero (fun h0 ↦ hd (by rwa [sub_neg_eq_add, add_comm])) hx
      (hs.map_mem hy)]

/-- The transpose on brackets with the degree minus one. -/
theorem back_lie_neg_one (hf : f ∈ V (-1)) (hy : y ∈ V n) (hn : n < 0) :
    (if -(N : ℤ) < -1 + n then θ' else 0) ⁅f, y⁆ =
      ⁅(if -(N : ℤ) < -1 then θ' else 0) f, (if -(N : ℤ) < n then θ' else 0) y⁆ := by
  have hV := hs.grading.grading
  have hB := IsKilling.killingForm_nondegenerate K L
  by_cases hnN : -(N : ℤ) < n
  swap
  · rw [if_neg (by omega), if_neg hnN]
    simp
  rw [if_pos hnN, if_pos (show -(N : ℤ) < -1 by omega)]
  have h1 : ⁅θ' f, θ' y⁆ ∈ V (-1 + n) :=
    hV.lie_mem (hs.back_mem_degree hf) (hs.back_mem_degree hy)
  have h2 : ∀ x, killingForm K L ⁅θ' f, θ' y⁆ x = -killingForm K L y (θ ⁅θ' f, x⁆) := fun x ↦ by
    rw [← hs.form_eq, ← lie_skew, map_neg, LinearMap.neg_apply, LieModule.traceForm_apply_lie_apply]
  split_ifs with hnN'
  · refine hV.eq_of_form hB (hs.back_mem_degree (hV.lie_mem hf hy)) h1 fun x hx ↦ ?_
    rw [h2, hs.map_lie_back hf hx (by omega) (by omega), hs.form_eq, ← lie_skew, map_neg,
      LinearMap.neg_apply, LieModule.traceForm_apply_lie_apply]
  · refine (hV.eq_zero_of_orthogonal hB h1 fun x hx ↦ ?_).symm
    rw [hV.eq_of_dvd (n := 0) (by rw [show -(-1 + n) - 0 = (N : ℤ) by omega])] at hx
    rw [h2, hs.map_lie_back_eq_zero hf hx, map_zero, neg_zero]

/-- The transpose on brackets of negative degrees. -/
theorem back_lie (hx : x ∈ V m) (hy : y ∈ V n) (hm : m < 0) (hn : n < 0) :
    (if -(N : ℤ) < m + n then θ' else 0) ⁅x, y⁆ =
      ⁅(if -(N : ℤ) < m then θ' else 0) x, (if -(N : ℤ) < n then θ' else 0) y⁆ := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k + 1 : ℤ) := ⟨(-m - 1).toNat, by omega⟩
  clear hm
  induction k generalizing x y n with
  | zero => simpa using hs.back_lie_neg_one (by simpa using hx) hy hn
  | succ k ih =>
    refine Submodule.span_induction (p := fun x _ ↦
      (if -(N : ℤ) < -((k + 1 : ℕ) + 1 : ℤ) + n then θ' else 0) ⁅x, y⁆ =
      ⁅(if -(N : ℤ) < -((k + 1 : ℕ) + 1 : ℤ) then θ' else 0) x,
        (if -(N : ℤ) < n then θ' else 0) y⁆) ?_ (by simp)
      (fun u v _ _ hu hv ↦ by rw [add_lie, map_add, map_add, add_lie, hu, hv])
      (fun c u _ hu ↦ by rw [smul_lie, map_smul, map_smul, smul_lie, hu])
      (hs.grading.le_span_lie_neg_one hs.labelling _ hx)
    rintro _ ⟨f, hf, x, hx, rfl⟩
    have hx : x ∈ V (-(k + 1 : ℤ)) := by convert hx using 2; push_cast; ring
    have h1 := hs.back_lie_neg_one hf hx (by omega)
    have h2 := hs.back_lie_neg_one hf (hs.grading.grading.lie_mem hx hy) (by omega)
    have h3 := ih (hs.grading.grading.lie_mem hf hy) (by omega) hx
    have h4 := ih hy hn hx
    have h5 := hs.back_lie_neg_one hf hy hn
    rw [show -((k + 1 : ℕ) + 1 : ℤ) + n = -1 + (-(k + 1 : ℤ) + n) by push_cast; ring,
      show -((k + 1 : ℕ) + 1 : ℤ) = -1 + -(k + 1 : ℤ) by push_cast; ring, h1, lie_lie, lie_lie,
      map_sub, h2, h4, ← h5, ← h3]
    congr 3
    ring_nf

omit [Finite ι] in
/-- To prove a linear statement for the positive degrees below the period it suffices to prove it in
degree one and for brackets with the degree one. -/
theorem induction_pos {p : ℤ → L → Prop} (h0 : ∀ n, p n 0)
    (hadd : ∀ n u v, p n u → p n v → p n (u + v)) (hsmul : ∀ n, ∀ c : K, ∀ u, p n u → p n (c • u))
    (hone : ∀ l, ∀ v ∈ loopWeight V h (γ l) 1, p 1 v)
    (hlie : ∀ n : ℤ, 0 < n → n + 1 < N → ∀ e ∈ V 1, ∀ y ∈ V n, p 1 e → p n y → p (n + 1) ⁅e, y⁆)
    (hn : 0 < n) (hnN : n < N) (hx : x ∈ V n) : p n x := by
  have hV := hs.grading
  have h1 : ∀ e ∈ V 1, p 1 e := fun e he ↦ hV.induction_one hs.labelling (p := p 1) (h0 1) (hadd 1)
    hone he
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨(n - 1).toNat, by omega⟩
  clear hn
  induction k generalizing x with
  | zero => simpa using h1 x (by simpa using hx)
  | succ k ih =>
    refine Submodule.span_induction (p := fun x _ ↦ p ((k + 1 : ℕ) + 1) x) ?_ (h0 _)
      (fun u v _ _ ↦ hadd _ u v) (fun c u _ ↦ hsmul _ c u) (hV.le_span_lie_one _ hx)
    rintro _ ⟨e, he, y, hy, rfl⟩
    have hy : y ∈ V (k + 1) := by simpa using hy
    have := hlie (k + 1) (by omega) (by push_cast at hnN; omega) e he y hy (h1 e he)
      (ih (by push_cast at hnN; omega) hy)
    simpa using this

/-- The operator is nilpotent when it is on the vectors of degree one. -/
theorem exists_pow_eq_zero [Finite κ] (hnil : ∀ i, ∃ k, (θ ^ k) (e i) = 0) :
    ∃ M, M ≠ 0 ∧ θ ^ M = 0 := by
  have := Fintype.ofFinite κ
  have hV := hs.grading
  choose k hk using hnil
  set M := Finset.univ.sup k + 1 with hM
  have hlie : ∀ j : ℕ, ∀ {n : ℤ} {e y : L}, 0 < n → n + 1 < N → e ∈ V 1 → y ∈ V n →
      (θ ^ j) ⁅e, y⁆ = ⁅(θ ^ j) e, (θ ^ j) y⁆ := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      intro n e y hn hnN he hy
      rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply,
        hs.map_lie he hy one_pos hn (by omega), ih hn hnN (hs.map_mem he) (hs.map_mem hy)]
  have hzero : ∀ x, θ x = 0 → (θ ^ M) x = 0 := fun x hx ↦ by
    rw [hM, pow_succ, Module.End.mul_apply, hx, map_zero]
  have hN : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero hV.grading.ne_zero
  refine ⟨M, by omega, hV.grading.hom_ext fun n x hx ↦ ?_⟩
  rw [LinearMap.zero_apply]
  have h2 : V n = V (n % N) := hV.grading.eq_of_dvd Int.dvd_self_sub_emod
  rw [h2] at hx
  rcases (Int.emod_nonneg n hN.ne').eq_or_lt with h0 | h0
  · exact hzero x (hs.map_eq_zero (by rwa [← h0] at hx))
  refine hs.induction_pos (p := fun _ x ↦ (θ ^ M) x = 0) (by simp)
    (fun _ u v hu hv ↦ by rw [map_add, hu, hv, add_zero])
    (fun _ c u hu ↦ by rw [map_smul, hu, smul_zero]) (fun l v hv ↦ ?_)
    (fun n hn hnN e he y hy h1 _ ↦ by rw [hlie M hn hnN he hy, h1, zero_lie]) h0
    (Int.emod_lt_of_pos n hN) hx
  by_cases hl : l ∈ Set.range a
  · obtain ⟨i, rfl⟩ := hl
    obtain ⟨c, rfl⟩ := hV.exists_eq_smul (hs.labelling.isLoopWeight _).1
      (hV.ne_zero_of_isLoopWeight_one (hs.labelling.isLoopWeight _)) (hs.pair.mem_left i)
      (hs.pair.ne_zero_left i) hv
    have hkM : k i ≤ M := (Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_succ _)
    rw [map_smul, Module.End.pow_map_zero_of_le hkM (hk i), smul_zero]
  · exact hzero v (hs.map_eq_zero_of_notMem hl hv)

open BelavinDrinfeld in
/-- **The graded step of an isometry of labels.** -/
theorem isGradedStep {M : ℕ} (hM0 : M ≠ 0) (hM : θ ^ M = 0) {F₀ : Module.End K L}
    (hF : ∀ x ∈ V 0, F₀ x ∈ V 0) (hF_form : ∀ x ∈ V 0, ∀ y ∈ V 0,
      killingForm K L (F₀ x) y + killingForm K L x (F₀ y) = killingForm K L x y)
    (hF_lie : ∀ i, ∀ x ∈ V 0,
      killingForm K L (γ (a i)) (F₀ x) = killingForm K L (γ (b i)) (F₀ x - x)) :
    IsGradedStep (killingForm K L) N V M (fun n ↦ if n < N then θ else 0)
      (fun n ↦ if -(N : ℤ) < n then θ' else 0) F₀ where
  grading := hs.grading.grading
  step_mem {n x} _ hx := by
    split_ifs
    · exact hs.map_mem hx
    · exact zero_mem _
  back_mem {n x} _ hx := by
    split_ifs
    · exact hs.back_mem_degree hx
    · exact zero_mem _
  middle_mem {x} hx := hF x hx
  form_step {n x y} _ _ _ := by
    split_ifs with h1 h2 h2
    · rw [LieModule.traceForm_comm, ← hs.form_eq, LieModule.traceForm_comm]
    · omega
    · omega
    · simp
  form_middle {x y} hx hy := hF_form x hx y hy
  step_lie {m n x y} hm hn hx hy := by
    by_cases hmN : m < N
    swap
    · rw [if_neg (by omega), if_neg hmN]; simp
    by_cases hnN : n < N
    swap
    · rw [if_neg (by omega), if_neg hnN]; simp
    rw [if_pos hmN, if_pos hnN]
    split_ifs with hmn
    · exact hs.map_lie hx hy hm hn hmn
    · rw [hs.lie_map_eq_zero hx hy hm hn hmN hnN (by omega), LinearMap.zero_apply]
  back_lie {m n x y} hm hn hx hy := hs.back_lie hx hy hm hn
  middle_lie {x y} hx hy := by
    have h0 : ∀ x ∈ V 0, ∀ y ∈ V 0, ⁅x, y⁆ = 0 := fun x hx y hy ↦
      hs.grading.lie_eq_zero x (hs.grading.mem_of_zero x hx) y (hs.grading.mem_of_zero y hy)
    rw [h0 _ (hF x hx) y hy, h0 x hx _ (hF y hy), h0 x hx y hy, h0 _ (hF x hx) _ (hF y hy)]
    simp
  step_middle_lie {n x y} hn hx hy := by
    have hV := hs.grading
    split_ifs with hnN
    swap
    · simp
    have hxh : F₀ x ∈ h := hV.mem_of_zero _ (hF x hx)
    refine hs.induction_pos (p := fun _ y ↦ θ ⁅F₀ x, y⁆ = ⁅F₀ x - x, θ y⁆) (by simp)
      (fun _ u v hu hv ↦ by rw [lie_add, map_add, map_add, lie_add, hu, hv])
      (fun _ c u hu ↦ by rw [lie_smul, map_smul, map_smul, lie_smul, hu]) (fun l v hv ↦ ?_)
      (fun n hn hnN e he y hy h1 h2 ↦ ?_) hn hnN hy
    · rw [(mem_loopWeight.1 hv).2 _ hxh, map_smul]
      by_cases hl : l ∈ Set.range a
      · obtain ⟨i, rfl⟩ := hl
        rw [(mem_loopWeight.1 ((hs.extension.map_weight i).le ⟨v, hv, rfl⟩)).2 _
          (sub_mem hxh (hV.mem_of_zero x hx)), hF_lie i x hx]
      · rw [hs.map_eq_zero_of_notMem hl hv, smul_zero, lie_zero]
    · have h3 : ∀ {m : ℤ} {y : L}, y ∈ V m → ⁅F₀ x, y⁆ ∈ V m := fun hy ↦ by
        simpa using hV.grading.lie_mem (hF x hx) hy
      rw [leibniz_lie, map_add, hs.map_lie (h3 he) hy one_pos hn (by omega),
        hs.map_lie he (h3 hy) one_pos hn (by omega), h1, h2,
        hs.map_lie he hy one_pos hn (by omega), ← leibniz_lie]
  step_pow {n x} hn _ := by
    split_ifs
    · rw [hM, LinearMap.zero_apply]
    · rw [zero_pow hM0, LinearMap.zero_apply]
  eventually := ⟨N, fun n x hn _ ↦ by rw [if_neg (by omega), LinearMap.zero_apply]⟩

end IsLabelStep

end LieAlgebra
