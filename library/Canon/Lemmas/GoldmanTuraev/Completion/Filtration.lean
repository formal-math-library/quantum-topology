/-
The filtration of the free loop classes by lengths of cyclic words.
-/
import Canon.Lemmas.GoldmanTuraev.ExpansionLeading

/-!
# The filtration is that of the lengths

When the loops `γᵢ` generate the group and every free class comes from a based loop, the map of
free classes induced by a group-like expansion identifies the `m`-th step of the filtration of
`K|π|`
with the combinations whose series has no cyclic word shorter than `m`, and every series is
approached by such images.

## Main definitions

* `GoldmanTuraev.augmentationStep K G m`: the left ideal spanned by `h (g₁ - 1) ⋯ (g_m - 1)`.
* `GoldmanTuraev.loopClass`: the projection `Kπ → K|π|`.

## Main results

* `GoldmanTuraev.IsGroupLikeExpansion.mem_loopFiltration_iff`
* `GoldmanTuraev.IsGroupLikeExpansion.exists_extendLoops_eq`
-/

open scoped TensorProduct

noncomputable section

set_option maxSynthPendingDepth 3

namespace GoldmanTuraev

open KV GradedCompletion

section Group

variable (K : Type*) [CommRing K] (G : Type*) [Group G]

/-- The left ideal of the group algebra spanned by the `h (g₁ - 1) ⋯ (g_m - 1)`. -/
def augmentationStep (m : ℕ) : Submodule K (MonoidAlgebra K G) :=
  Submodule.span K {x | ∃ (h : G) (g : Fin m → G), x = MonoidAlgebra.of K G h *
    (List.ofFn fun i => MonoidAlgebra.of K G (g i) - 1).prod}

variable {K G}

/-- The factors `gᵢ - 1` of a family, as a list. -/
theorem ofFn_sub_one {m : ℕ} (g : Fin m → G) :
    (List.ofFn fun i => MonoidAlgebra.of K G (g i) - 1) =
      (List.ofFn g).map fun a => MonoidAlgebra.of K G a - 1 :=
  (List.map_ofFn (f := g) (g := fun a => MonoidAlgebra.of K G a - 1)).symm

/-- A product of `m` factors `g - 1`, times a group element on the left, lies in the `m`-th
step. -/
theorem of_mul_prod_mem_augmentationStep (h : G) (l : List G) :
    MonoidAlgebra.of K G h * (l.map fun g => MonoidAlgebra.of K G g - 1).prod ∈
      augmentationStep K G l.length := by
  refine Submodule.subset_span ⟨h, fun i => l.get i, ?_⟩
  rw [ofFn_sub_one, List.ofFn_get]

/-- A product of `m` factors `g - 1` lies in the `m`-th step. -/
theorem prod_mem_augmentationStep (l : List G) :
    (l.map fun g => MonoidAlgebra.of K G g - 1).prod ∈ augmentationStep K G l.length := by
  have := of_mul_prod_mem_augmentationStep (K := K) 1 l
  rwa [map_one, one_mul] at this

/-- A factor `g - 1` on the left raises the step by one. -/
theorem sub_one_mul_mem_augmentationStep (a : G) {m : ℕ} {x : MonoidAlgebra K G}
    (hx : x ∈ augmentationStep K G m) :
    (MonoidAlgebra.of K G a - 1) * x ∈ augmentationStep K G (m + 1) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, g, rfl⟩ := hx
    refine Submodule.subset_span ⟨h, Fin.cons (h⁻¹ * a * h) g, ?_⟩
    rw [List.ofFn_succ, List.prod_cons, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [← mul_assoc, ← mul_assoc, mul_sub, sub_mul, mul_one, one_mul, ← map_mul, ← map_mul,
      show h * (h⁻¹ * a * h) = a * h by group]
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx

/-- A product of `k` factors `g - 1` on the right raises the step by `k`. -/
theorem mul_prod_mem_augmentationStep {m : ℕ} {x : MonoidAlgebra K G}
    (hx : x ∈ augmentationStep K G m) (l : List G) :
    x * (l.map fun g => MonoidAlgebra.of K G g - 1).prod ∈
      augmentationStep K G (m + l.length) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, g, rfl⟩ := hx
    rw [mul_assoc, ofFn_sub_one,
      ← List.prod_append, ← List.map_append]
    simpa using of_mul_prod_mem_augmentationStep (K := K) h (List.ofFn g ++ l)
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

variable {ι : Type*}

/-- Modulo the second step, `g - 1` is a combination of the `γᵢ - 1` for generators `γᵢ`. -/
theorem sub_one_mem_span_sup {γ : ι → G} (hγ : Function.Surjective (FreeGroup.lift γ)) (g : G) :
    MonoidAlgebra.of K G g - 1 ∈
      Submodule.span K (Set.range fun i => MonoidAlgebra.of K G (γ i) - 1) ⊔
        augmentationStep K G 2 := by
  have h2 : ∀ a b : G, (MonoidAlgebra.of K G a - 1) * (MonoidAlgebra.of K G b - 1) ∈
      augmentationStep K G 2 := fun a b => by
    simpa using prod_mem_augmentationStep (K := K) [a, b]
  obtain ⟨w, rfl⟩ := hγ g
  induction w using FreeGroup.induction_on with
  | C1 => rw [map_one, map_one, sub_self]; exact Submodule.zero_mem _
  | of i =>
    rw [FreeGroup.lift_apply_of]
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)
  | inv_of i hi =>
    rw [map_inv]
    rw [FreeGroup.lift_apply_of] at hi ⊢
    have e : MonoidAlgebra.of K G (γ i)⁻¹ - 1 =
        -((MonoidAlgebra.of K G (γ i)⁻¹ - 1) * (MonoidAlgebra.of K G (γ i) - 1)) -
          (MonoidAlgebra.of K G (γ i) - 1) := by
      rw [mul_sub, sub_mul, sub_mul, ← map_mul, inv_mul_cancel, map_one]
      simp only [one_mul, mul_one]
      abel
    rw [e]
    exact Submodule.sub_mem _ (Submodule.neg_mem _ (Submodule.mem_sup_right (h2 _ _))) hi
  | mul a b ha hb =>
    rw [map_mul]
    have e : ∀ a b : G, MonoidAlgebra.of K G (a * b) - 1 =
        (MonoidAlgebra.of K G a - 1) + (MonoidAlgebra.of K G b - 1) +
          (MonoidAlgebra.of K G a - 1) * (MonoidAlgebra.of K G b - 1) := fun a b => by
      rw [map_mul]
      noncomm_ring
    rw [e]
    exact Submodule.add_mem _ (Submodule.add_mem _ ha hb) (Submodule.mem_sup_right (h2 _ _))

/-- Modulo the next step, a product of `m` factors `g - 1` is a combination of the products
along words of length `m` in the generators. -/
theorem prod_mem_span_sup {γ : ι → G} (hγ : Function.Surjective (FreeGroup.lift γ))
    (l : List G) :
    (l.map fun g => MonoidAlgebra.of K G g - 1).prod ∈
      Submodule.span K ((fun w : List ι => (w.map fun i => MonoidAlgebra.of K G (γ i) - 1).prod) ''
          {w | w.length = l.length}) ⊔ augmentationStep K G (l.length + 1) := by
  induction l with
  | nil => exact Submodule.mem_sup_left (Submodule.subset_span ⟨[], rfl, by simp⟩)
  | cons g l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons]
    obtain ⟨s, hs, r, hr, hsr⟩ := Submodule.mem_sup.1 ih
    rw [← hsr, mul_add]
    refine Submodule.add_mem _ ?_ (Submodule.mem_sup_right (sub_one_mul_mem_augmentationStep g hr))
    clear hsr
    induction hs using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨w, hw, rfl⟩ := hs
      obtain ⟨t, ht, r', hr', htr⟩ := Submodule.mem_sup.1 (sub_one_mem_span_sup (K := K) hγ g)
      rw [← htr, add_mul]
      refine Submodule.add_mem _ ?_ (Submodule.mem_sup_right ?_)
      · refine Submodule.mem_sup_left ?_
        clear htr
        induction ht using Submodule.span_induction with
        | mem t ht =>
          obtain ⟨i, rfl⟩ := ht
          exact Submodule.subset_span ⟨i :: w, by simpa using hw, by simp⟩
        | zero => simp
        | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
        | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
      · have := mul_prod_mem_augmentationStep hr' (w.map γ)
        rwa [List.map_map, List.length_map, show w.length = l.length from hw,
          show 2 + l.length = l.length + 1 + 1 by omega] at this
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

end Group

section Surface

variable {K : Type*} [Field K] {n : ℕ} {P : PlanarSurface n}

variable (K P) in
/-- The projection of the group algebra onto the span of the free classes. -/
def loopClass : MonoidAlgebra K P.Pi →ₗ[K] LoopModule K P where
  toFun a := Finsupp.mapDomain P.classOf a.coeff
  map_add' a b := by rw [MonoidAlgebra.coeff_add, Finsupp.mapDomain_add]
  map_smul' r a := by rw [MonoidAlgebra.coeff_smul, Finsupp.mapDomain_smul, RingHom.id_apply]

/-- The filtration of `K|π|` is the image of the steps of the group algebra. -/
theorem loopFiltration_eq_map (m : ℕ) :
    loopFiltration K P m = (augmentationStep K P.Pi m).map (loopClass K P) := by
  rw [augmentationStep, Submodule.map_span, loopFiltration]
  congr 1
  ext x
  constructor
  · rintro ⟨h, g, rfl⟩
    exact ⟨_, ⟨h, g, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨h, g, rfl⟩, rfl⟩
    exact ⟨h, g, rfl⟩

/-- The zeroth step is everything. -/
theorem loopFiltration_zero (hc : Function.Surjective P.classOf) :
    loopFiltration K P 0 = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨a, rfl⟩ := Finsupp.mapDomain_surjective hc x
  rw [loopFiltration_eq_map]
  refine ⟨MonoidAlgebra.ofCoeff a, ?_, rfl⟩
  induction MonoidAlgebra.ofCoeff a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => exact Submodule.add_mem _ hp hq
  | single g r =>
    rw [← MonoidAlgebra.smul_of]
    refine Submodule.smul_mem _ _ ?_
    simpa using of_mul_prod_mem_augmentationStep (K := K) g []

/-- The lift of a cyclic word lies in the step of its length. -/
theorem wordLift_mem_loopFiltration (γ : Fin n → P.Pi) (u : Cycle (Fin n)) :
    wordLift γ u ∈ loopFiltration K P u.length := by
  rw [loopFiltration_eq_map]
  refine ⟨_, ?_, rfl⟩
  have := prod_mem_augmentationStep (K := K) ((cycleWord u).map γ)
  rwa [List.length_map, length_cycleWord, List.map_map] at this

/-- The `m`-th step is spanned by the lifts of the cyclic words of length `m` and the next
step. -/
theorem loopFiltration_le_span_sup {γ : Fin n → P.Pi}
    (hγ : Function.Surjective (FreeGroup.lift γ)) (m : ℕ) :
    loopFiltration K P m ≤
      Submodule.span K (wordLift γ '' {u | u.length = m}) ⊔ loopFiltration K P (m + 1) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨h, g, rfl⟩
  show loopClass K P _ ∈ _
  rw [ofFn_sub_one]
  set e := ((List.ofFn g).map fun g => MonoidAlgebra.of K P.Pi g - 1).prod with he
  rw [show MonoidAlgebra.of K P.Pi h * e = (MonoidAlgebra.of K P.Pi h - 1) * e + e by noncomm_ring,
    map_add]
  have hmem : e ∈ augmentationStep K P.Pi m := by
    have := prod_mem_augmentationStep (K := K) (List.ofFn g)
    rwa [List.length_ofFn] at this
  refine Submodule.add_mem _ (Submodule.mem_sup_right ?_) ?_
  · rw [loopFiltration_eq_map]
    exact ⟨_, sub_one_mul_mem_augmentationStep h hmem, rfl⟩
  · have := Submodule.mem_map_of_mem (f := loopClass K P)
      (prod_mem_span_sup (K := K) hγ (List.ofFn g))
    rw [Submodule.map_sup, Submodule.map_span, ← Set.image_comp, ← loopFiltration_eq_map,
      List.length_ofFn] at this
    refine (sup_le (le_sup_of_le_left (Submodule.span_mono ?_)) le_sup_right :
      (_ : Submodule K (LoopModule K P)) ≤ _) this
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨↑w, by simpa using hw, wordLift_coe γ w⟩

variable [CharZero K]

/-- A combination of classes in the `m`-th step differs from the lifts of its cyclic words of
length `m` by the next step. -/
theorem IsGroupLikeExpansion.sub_sum_wordLift_mem {γ : Fin n → P.Pi} {θ : P.Pi →* Ass K (Fin n)}
    {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)}
    (h : IsGroupLikeExpansion γ θ) (hf : IsInducedMap θ f)
    (hγ : Function.Surjective (FreeGroup.lift γ)) {m : ℕ} {x : LoopModule K P}
    (hx : x ∈ loopFiltration K P m) :
    x - ∑ u ∈ cyclicWords n m, extendLoops f x u • wordLift γ u ∈
      loopFiltration K P (m + 1) := by
  let R : LoopModule K P →ₗ[K] LoopModule K P :=
    LinearMap.id - ∑ u ∈ cyclicWords n m,
      (LinearMap.proj u ∘ₗ extendLoops f).smulRight (wordLift γ u)
  have hR : ∀ y, R y = y - ∑ u ∈ cyclicWords n m, extendLoops f y u • wordLift γ u := fun y => by
    simp [R, LinearMap.sum_apply]
  rw [← hR]
  refine (loopFiltration_le_span_sup hγ m |>.trans (sup_le ?_ ?_) :
    loopFiltration K P m ≤ (loopFiltration K P (m + 1)).comap R) hx
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨w, rfl⟩ : ∃ w : List (Fin n), (↑w : Cycle (Fin n)) = v := ⟨_, coe_cycleWord v⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, hR]
    have hlen : w.length = m := by simpa using hv
    rw [Finset.sum_eq_single (↑w : Cycle (Fin n)),
      h.extendLoops_wordLift hf w (by simp), if_pos rfl, one_smul, sub_self]
    · exact Submodule.zero_mem _
    · intro u hu hne
      rw [h.extendLoops_wordLift hf w (by rw [mem_cyclicWords.1 hu, hlen]), if_neg (Ne.symm hne),
        zero_smul]
    · intro hn
      exact absurd (mem_cyclicWords.2 (by simp [hlen])) hn
  · intro y hy
    rw [Submodule.mem_comap, hR, Finset.sum_eq_zero fun u hu => ?_, sub_zero]
    · exact hy
    · rw [h.extendLoops_eq_zero_of_mem hf hy (by rw [mem_cyclicWords.1 hu]; omega), zero_smul]

/-- The `m`-th step consists of the combinations of classes without cyclic words shorter than
`m`. -/
theorem IsGroupLikeExpansion.mem_loopFiltration_iff {γ : Fin n → P.Pi}
    {θ : P.Pi →* Ass K (Fin n)} {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)}
    (h : IsGroupLikeExpansion γ θ) (hf : IsInducedMap θ f)
    (hγ : Function.Surjective (FreeGroup.lift γ)) (hc : Function.Surjective P.classOf)
    {m : ℕ} {x : LoopModule K P} :
    x ∈ loopFiltration K P m ↔ ∀ c : Cycle (Fin n), c.length < m → extendLoops f x c = 0 := by
  refine ⟨fun hx c hc' => h.extendLoops_eq_zero_of_mem hf hx hc', fun hx => ?_⟩
  induction m with
  | zero => rw [loopFiltration_zero hc]; trivial
  | succ m ih =>
    have := h.sub_sum_wordLift_mem hf hγ (ih fun c hcm => hx c (by omega))
    rwa [Finset.sum_eq_zero fun u hu => by
        rw [hx u (by rw [mem_cyclicWords.1 hu]; omega), zero_smul],
      sub_zero] at this

/-- Every series of cyclic words agrees below any length with the image of a combination of
classes. -/
theorem IsGroupLikeExpansion.exists_extendLoops_eq {γ : Fin n → P.Pi}
    {θ : P.Pi →* Ass K (Fin n)} {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)}
    (h : IsGroupLikeExpansion γ θ) (hf : IsInducedMap θ f) (d : CyclicSeries K (Fin n)) (m : ℕ) :
    ∃ x : LoopModule K P, ∀ c : Cycle (Fin n), c.length < m → extendLoops f x c = d c := by
  induction m with
  | zero => exact ⟨0, fun c hc => absurd hc (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨x, hx⟩ := ih
    refine ⟨x + ∑ u ∈ cyclicWords n m, (d u - extendLoops f x u) • wordLift γ u, fun c hc => ?_⟩
    have hlift : ∀ u ∈ cyclicWords n m, extendLoops f (wordLift γ u) c =
        if u = c then 1 else 0 := fun u hu => by
      obtain ⟨w, rfl⟩ : ∃ w : List (Fin n), (↑w : Cycle (Fin n)) = u := ⟨_, coe_cycleWord u⟩
      exact h.extendLoops_wordLift hf w (by
        have := mem_cyclicWords.1 hu
        rw [Cycle.length_coe] at this
        omega)
    rw [map_add, map_sum, Pi.add_apply, Finset.sum_apply,
      Finset.sum_congr rfl fun u hu => by
        rw [map_smul, Pi.smul_apply, hlift u hu, smul_eq_mul, mul_ite, mul_one, mul_zero],
      Finset.sum_ite_eq']
    by_cases hcm : c ∈ cyclicWords n m
    · rw [if_pos hcm]
      ring
    · rw [if_neg hcm, add_zero]
      exact hx c (lt_of_le_of_ne (by omega) fun e => hcm (mem_cyclicWords.2 e))

end Surface

end GoldmanTuraev

end
