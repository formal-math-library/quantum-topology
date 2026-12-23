/-
The bridge number of a connected sum is at most the sum of the bridge numbers of the summands,
minus one: the count of maxima on a sum position.
-/
import Canon.Lemmas.Knot.BridgeNumberInvariance
import Canon.Lemmas.Knot.ConnectedSumUnique

/-!
# Maxima on a sum position, and the bridge number of a connected sum

Two knots of `ℝ³` in sum position share the unit circle of the plane `z = 0`; the first contains
its right half and lies otherwise in `x < 0`, the second contains its left half and lies otherwise
in `x > 0`, and their sum is made of the two remaining parts.  Take the first coordinate `x` as
the height.  On the first knot the point `(1, 0, 0)` of the circle is a maximum of `x`, and on the
second knot the circle carries no maximum of `x`.  So the maxima of `x` on the sum are those of the
second knot together with those of the first knot other than `(1, 0, 0)`.

* `Knot.isLocalMax_cos_iff`: the local maxima of the cosine.
* `Knot.encard_isLocalMax_ite_cos`: the count for plain real functions glued along the cosine.
* `Knot.Link.encard_setOf_isLocalMax_swapSides`: the half turn that carries a right-capped knot to
  a left-capped one keeps the number of maxima of `x`.
* `Knot.bridgeNumber_add_one_le_of_isRightCapped`: if the summands of a connected sum have
  right-capped representatives on which `x` has only non-degenerate critical points and `n₁`, `n₂`
  maxima, then the bridge number of the sum is at most `n₁ + n₂ - 1`.
-/

open scoped Manifold ContDiff Topology

namespace Knot

/-! ### Functions glued along the cosine -/

/-- The cosine has a local maximum exactly at the points where its value is `1`. -/
theorem isLocalMax_cos_iff (t : ℝ) : IsLocalMax (fun s => Real.cos s) t ↔ Real.cos t = 1 := by
  constructor
  · intro h
    have h1 : IsLocalMax (fun s => Real.cos s) (t + Real.pi / 2 - Real.pi / 2) := by
      rwa [add_sub_cancel_right]
    have h2 := h1.comp_continuous (g := fun s : ℝ => s - Real.pi / 2)
      (continuous_sub_right _).continuousAt
    have e : ((fun s => Real.cos s) ∘ fun s : ℝ => s - Real.pi / 2) = fun s => Real.sin s := by
      funext s
      simp [Real.cos_sub_pi_div_two]
    rw [e] at h2
    have h3 := (isLocalMax_sin_iff _).1 h2
    rwa [Real.sin_add_pi_div_two] at h3
  · intro h
    refine Filter.Eventually.of_forall fun s => ?_
    show Real.cos s ≤ Real.cos t
    rw [h]
    exact Real.cos_le_one s

/-- Let `f` follow `f₁` where `cos t ≤ 0` and `f₂` where `cos t > 0`, the function `f₁` being the
cosine where `cos t > c₁` with `c₁ < 0`, and `f₂` being the cosine where `cos t < c₂`.  Then `f`
agrees with `f₁` near every `t` with `cos t < c₂`. -/
theorem eventuallyEq_left_of_ite_cos {f f₁ f₂ : ℝ → ℝ} {c₁ c₂ : ℝ} (hc₁ : c₁ < 0)
    (h1 : ∀ t, c₁ < Real.cos t → f₁ t = Real.cos t)
    (h2 : ∀ t, Real.cos t < c₂ → f₂ t = Real.cos t)
    (hf : ∀ t, f t = if Real.cos t ≤ 0 then f₁ t else f₂ t) {t : ℝ} (ht : Real.cos t < c₂) :
    f =ᶠ[𝓝 t] f₁ := by
  have hopen : IsOpen {s : ℝ | Real.cos s < c₂} := isOpen_lt Real.continuous_cos continuous_const
  filter_upwards [hopen.mem_nhds ht] with s hs
  rw [hf s]
  split_ifs with h0
  · rfl
  · rw [h2 s hs, h1 s (by linarith [not_le.1 h0])]

/-- Let `f` follow `f₁` where `cos t ≤ 0` and `f₂` where `cos t > 0`, the function `f₁` being the
cosine where `cos t > c₁`, and `f₂` being the cosine where `cos t < c₂` with `c₂ > 0`.  Then `f`
agrees with `f₂` near every `t` with `cos t > c₁`. -/
theorem eventuallyEq_right_of_ite_cos {f f₁ f₂ : ℝ → ℝ} {c₁ c₂ : ℝ} (hc₂ : 0 < c₂)
    (h1 : ∀ t, c₁ < Real.cos t → f₁ t = Real.cos t)
    (h2 : ∀ t, Real.cos t < c₂ → f₂ t = Real.cos t)
    (hf : ∀ t, f t = if Real.cos t ≤ 0 then f₁ t else f₂ t) {t : ℝ} (ht : c₁ < Real.cos t) :
    f =ᶠ[𝓝 t] f₂ := by
  have hopen : IsOpen {s : ℝ | c₁ < Real.cos s} := isOpen_lt continuous_const Real.continuous_cos
  filter_upwards [hopen.mem_nhds ht] with s hs
  rw [hf s]
  split_ifs with h0
  · rw [h1 s hs, h2 s (by linarith)]
  · rfl

/-- Gluing along the cosine keeps the critical points non-degenerate: if the critical points of
`f₁` and of `f₂` are non-degenerate, so are those of the glued function `f`. -/
theorem nondegenerate_of_ite_cos {f f₁ f₂ : ℝ → ℝ} {c₁ c₂ : ℝ} (hc₁ : c₁ < 0) (hc₂ : 0 < c₂)
    (h1 : ∀ t, c₁ < Real.cos t → f₁ t = Real.cos t)
    (h2 : ∀ t, Real.cos t < c₂ → f₂ t = Real.cos t)
    (hf : ∀ t, f t = if Real.cos t ≤ 0 then f₁ t else f₂ t)
    (hm₁ : ∀ t, deriv f₁ t = 0 → deriv (deriv f₁) t ≠ 0)
    (hm₂ : ∀ t, deriv f₂ t = 0 → deriv (deriv f₂) t ≠ 0) (t : ℝ) (ht : deriv f t = 0) :
    deriv (deriv f) t ≠ 0 := by
  rcases lt_or_ge (Real.cos t) c₂ with h | h
  · have he := eventuallyEq_left_of_ite_cos hc₁ h1 h2 hf h
    rw [he.deriv_eq] at ht
    rw [he.deriv.deriv_eq]
    exact hm₁ t ht
  · have he := eventuallyEq_right_of_ite_cos hc₂ h1 h2 hf (show c₁ < Real.cos t by linarith)
    rw [he.deriv_eq] at ht
    rw [he.deriv.deriv_eq]
    exact hm₂ t ht

/-- **The count of maxima of a glued function.**  Let `f` follow `f₁` where `cos t ≤ 0` and `f₂`
where `cos t > 0`, the function `f₁` being the cosine where `cos t > c₁` with `c₁ < 0`, and `f₂`
being the cosine where `cos t < c₂` with `0 < c₂ ≤ 1`.  In a period, the local maxima of `f` are
those of `f₂` together with those of `f₁` other than `t = 0`, which is a local maximum of `f₁`:
one more than the number of local maxima of `f` is the sum of the numbers for `f₁` and `f₂`. -/
theorem encard_isLocalMax_ite_cos {f f₁ f₂ : ℝ → ℝ} {c₁ c₂ : ℝ} (hc₁ : c₁ < 0) (hc₂ : 0 < c₂)
    (hc₂' : c₂ ≤ 1) (h1 : ∀ t, c₁ < Real.cos t → f₁ t = Real.cos t)
    (h2 : ∀ t, Real.cos t < c₂ → f₂ t = Real.cos t)
    (hf : ∀ t, f t = if Real.cos t ≤ 0 then f₁ t else f₂ t) :
    {t | t ∈ Set.Ico 0 (2 * Real.pi) ∧ IsLocalMax f t}.encard + 1 =
      {t | t ∈ Set.Ico 0 (2 * Real.pi) ∧ IsLocalMax f₁ t}.encard +
        {t | t ∈ Set.Ico 0 (2 * Real.pi) ∧ IsLocalMax f₂ t}.encard := by
  have hL : ∀ t, Real.cos t < c₂ → (IsLocalMax f t ↔ IsLocalMax f₁ t) := fun t ht =>
    (eventuallyEq_left_of_ite_cos hc₁ h1 h2 hf ht).isLocalMax_iff
  have hR : ∀ t, c₁ < Real.cos t → (IsLocalMax f t ↔ IsLocalMax f₂ t) := fun t ht =>
    (eventuallyEq_right_of_ite_cos hc₂ h1 h2 hf ht).isLocalMax_iff
  have he1 : ∀ t, c₁ < Real.cos t → f₁ =ᶠ[𝓝 t] fun s => Real.cos s := by
    intro t ht
    have hopen : IsOpen {s : ℝ | c₁ < Real.cos s} :=
      isOpen_lt continuous_const Real.continuous_cos
    filter_upwards [hopen.mem_nhds ht] with s hs using h1 s hs
  have hcos1 : ∀ t, c₁ < Real.cos t → IsLocalMax f₁ t → Real.cos t = 1 := fun t ht hm =>
    (isLocalMax_cos_iff t).1 (hm.congr (he1 t ht))
  have hcos2 : ∀ t, IsLocalMax f₂ t → c₂ ≤ Real.cos t := by
    intro t hm
    by_contra hc
    have ht : Real.cos t < c₂ := not_le.1 hc
    have hopen : IsOpen {s : ℝ | Real.cos s < c₂} :=
      isOpen_lt Real.continuous_cos continuous_const
    have he : f₂ =ᶠ[𝓝 t] fun s => Real.cos s := by
      filter_upwards [hopen.mem_nhds ht] with s hs using h2 s hs
    have := (isLocalMax_cos_iff t).1 (hm.congr he)
    linarith
  have hle1 : ∀ t ∈ Set.Ico 0 (2 * Real.pi), IsLocalMax f₁ t → t ≠ 0 → Real.cos t ≤ c₁ := by
    intro t hI hm hne
    by_contra hc
    have h1' := hcos1 t (not_le.1 hc) hm
    exact hne ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hI.1, Real.pi_pos]) hI.2).1 h1')
  have h0 : (0 : ℝ) ∈ {t | t ∈ Set.Ico 0 (2 * Real.pi) ∧ IsLocalMax f₁ t} := by
    refine ⟨⟨le_refl 0, Real.two_pi_pos⟩, ?_⟩
    have hc0 : c₁ < Real.cos 0 := by rw [Real.cos_zero]; linarith
    exact ((isLocalMax_cos_iff 0).2 Real.cos_zero).congr (he1 0 hc0).symm
  have hM : {t | t ∈ Set.Ico 0 (2 * Real.pi) ∧ IsLocalMax f t} =
      ({t | t ∈ Set.Ico 0 (2 * Real.pi) ∧ IsLocalMax f₁ t} \ {0}) ∪
        {t | t ∈ Set.Ico 0 (2 * Real.pi) ∧ IsLocalMax f₂ t} := by
    ext t
    constructor
    · rintro ⟨hI, hm⟩
      rcases lt_or_ge c₁ (Real.cos t) with h | h
      · exact Or.inr ⟨hI, (hR t h).1 hm⟩
      · refine Or.inl ⟨⟨hI, (hL t (by linarith)).1 hm⟩, fun h0' => ?_⟩
        rw [Set.mem_singleton_iff.1 h0', Real.cos_zero] at h
        linarith
    · rintro (⟨⟨hI, hm⟩, hne⟩ | ⟨hI, hm⟩)
      · have hc := hle1 t hI hm fun h0' => hne (Set.mem_singleton_iff.2 h0')
        exact ⟨hI, (hL t (by linarith)).2 hm⟩
      · have hc := hcos2 t hm
        exact ⟨hI, (hR t (by linarith)).2 hm⟩
  have hdisj : Disjoint ({t | t ∈ Set.Ico 0 (2 * Real.pi) ∧ IsLocalMax f₁ t} \ {0})
      {t | t ∈ Set.Ico 0 (2 * Real.pi) ∧ IsLocalMax f₂ t} := by
    rw [Set.disjoint_left]
    rintro t ⟨⟨hI, hm⟩, hne⟩ ⟨-, hm₂⟩
    have hc := hle1 t hI hm fun h0' => hne (Set.mem_singleton_iff.2 h0')
    have hc' := hcos2 t hm₂
    linarith
  rw [hM, Set.encard_union_eq hdisj, add_right_comm, Set.encard_sdiff_singleton_add_one h0]

/-! ### The half turn -/

namespace Link

/-- The first coordinate of a link after the half turn about the `z`-axis and the shift of the
parameters by `π`. -/
theorem swapSides_apply_zero
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ) :
    K.swapSides 0 t 0 = -(K 0 (t + Real.pi) 0) := by
  rw [swapSides_apply, rotZ_pi_apply_zero]

/-- If the critical points of the first coordinate along a knot are non-degenerate, so are they
along the knot after the half turn about the `z`-axis and the shift of the parameter by `π`. -/
theorem swapSides_nondegenerate
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hM : ∀ t, deriv (fun s => K 0 s 0) t = 0 → deriv (deriv fun s => K 0 s 0) t ≠ 0) (t : ℝ)
    (ht : deriv (fun s => K.swapSides 0 s 0) t = 0) :
    deriv (deriv fun s => K.swapSides 0 s 0) t ≠ 0 := by
  have e0 : (fun s => K.swapSides 0 s 0) = fun s => -(fun u => K 0 u 0) (s + Real.pi) := by
    funext s
    exact K.swapSides_apply_zero s
  have e1 : deriv (fun s => K.swapSides 0 s 0) =
      fun s => -(deriv fun u => K 0 u 0) (s + Real.pi) := by
    funext s
    rw [e0, deriv.fun_neg]
    exact congrArg Neg.neg (deriv_comp_add_const (fun u => K 0 u 0) Real.pi s)
  have e2 : deriv (deriv fun s => K.swapSides 0 s 0) t =
      -(deriv (deriv fun u => K 0 u 0)) (t + Real.pi) := by
    rw [e1, deriv.fun_neg]
    exact congrArg Neg.neg (deriv_comp_add_const (deriv fun u => K 0 u 0) Real.pi t)
  rw [e1] at ht
  rw [e2]
  exact neg_ne_zero.2 (hM _ (neg_eq_zero.1 ht))

/-- The first coordinate along a knot after the half turn and the shift of the parameter by `π`
has a local maximum at `t` exactly when the first coordinate along the knot has a local minimum
at `t + π`. -/
theorem isLocalMax_swapSides_iff
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (t : ℝ) :
    IsLocalMax (fun s => K.swapSides 0 s 0) t ↔ IsLocalMin (fun s => K 0 s 0) (t + Real.pi) := by
  have e0 : (fun s => K.swapSides 0 s 0) = fun s => -(fun u => K 0 u 0) (s + Real.pi) := by
    funext s
    exact K.swapSides_apply_zero s
  rw [e0]
  constructor
  · intro h
    have h1 : IsLocalMin (fun s => (fun u => K 0 u 0) (s + Real.pi)) (t + Real.pi - Real.pi) := by
      rw [add_sub_cancel_right]
      simpa using h.neg
    have h2 := h1.comp_continuous (g := fun s : ℝ => s - Real.pi)
      (continuous_sub_right _).continuousAt
    have e : ((fun s => (fun u => K 0 u 0) (s + Real.pi)) ∘ fun s : ℝ => s - Real.pi) =
        fun s => K 0 s 0 := by
      funext s
      simp
    rwa [e] at h2
  · intro h
    have h2 := h.comp_continuous (g := fun s : ℝ => s + Real.pi)
      (continuous_add_const _).continuousAt
    exact h2.neg

/-- The half turn about the `z`-axis with the shift of the parameter by `π`, which carries a
right-capped knot to a left-capped one, keeps the number of maxima of the first coordinate,
provided its critical points are non-degenerate: the maxima of the turned knot are the images of
the minima of the knot. -/
theorem encard_setOf_isLocalMax_swapSides
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hM : ∀ t, deriv (fun s => K 0 s 0) t = 0 → deriv (deriv fun s => K 0 s 0) t ≠ 0) :
    {p | ∃ t, K.swapSides 0 t = p ∧ IsLocalMax (fun s => K.swapSides 0 s 0) t}.encard =
      {p | ∃ t, K 0 t = p ∧ IsLocalMax (fun s => K 0 s 0) t}.encard := by
  have himage : {p | ∃ t, K.swapSides 0 t = p ∧ IsLocalMax (fun s => K.swapSides 0 s 0) t} =
      Knot.rotZ Real.pi '' {p | ∃ t, K 0 t = p ∧ IsLocalMin (fun s => K 0 s 0) t} := by
    ext p
    constructor
    · rintro ⟨t, rfl, ht⟩
      exact ⟨K 0 (t + Real.pi), ⟨t + Real.pi, rfl, (K.isLocalMax_swapSides_iff t).1 ht⟩, rfl⟩
    · rintro ⟨q, ⟨s, rfl, hs⟩, rfl⟩
      refine ⟨s - Real.pi, ?_, (K.isLocalMax_swapSides_iff _).2 ?_⟩
      · rw [swapSides_apply, sub_add_cancel]
      · rwa [sub_add_cancel]
  rw [himage, (rotZ_injective Real.pi).injOn.encard_image,
    K.encard_setOf_isLocalMin_coord_eq 0 0 hM]

end Link

/-! ### The bridge number of a connected sum -/

/-- The inner product with the first vector of the standard basis of `ℝ³` is the first
coordinate. -/
theorem inner_single_zero_one (p : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) p = p 0 := by
  simp [EuclideanSpace.inner_single_left]

/-- **The bridge number of a connected sum, from capped representatives.**  Let `K` be a
connected sum of `K₁` and `K₂`, and let `k₁`, `k₂` be right-capped knots isotopic to `K₁`, `K₂` on
which the first coordinate has only non-degenerate critical points, with `n₁` and `n₂` local
maxima.  Then the bridge number of `K` is at most `n₁ + n₂ - 1`.  Indeed, after a half turn of
`k₂` the two knots are the summands of a sum position; on the sum the first coordinate is again
non-degenerate, its maxima are those of the turned `k₂` and those of `k₁` other than the point
`(1, 0, 0)` of the shared circle, and the sum is isotopic to `K` because connected sums are
unique up to isotopy. -/
theorem bridgeNumber_add_one_le_of_isRightCapped
    {K₁ K₂ K k₁ k₂ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsConnectedSum K₁ K₂ K)
    (i₁ : k₁.IsotopicB K₁) (hc₁ : IsRightCapped (k₁ 0))
    (hm₁ : ∀ t, deriv (fun s => k₁ 0 s 0) t = 0 → deriv (deriv fun s => k₁ 0 s 0) t ≠ 0)
    {n₁ : ℕ} (e₁ : {p | ∃ t, k₁ 0 t = p ∧ IsLocalMax (fun s => k₁ 0 s 0) t}.encard = n₁)
    (i₂ : k₂.IsotopicB K₂) (hc₂ : IsRightCapped (k₂ 0))
    (hm₂ : ∀ t, deriv (fun s => k₂ 0 s 0) t = 0 → deriv (deriv fun s => k₂ 0 s 0) t ≠ 0)
    {n₂ : ℕ} (e₂ : {p | ∃ t, k₂ 0 t = p ∧ IsLocalMax (fun s => k₂ 0 s 0) t}.encard = n₂) :
    bridgeNumber K + 1 ≤ n₁ + n₂ := by
  have hc₂' : IsLeftCapped (k₂.swapSides 0) := hc₂.swap
  obtain ⟨k, hk, hs⟩ := exists_isSumPosition_of_capped k₁ k₂.swapSides hc₁ hc₂'
  obtain ⟨c₁, hc₁neg, hcap₁, -⟩ := hc₁
  obtain ⟨c₂, hc₂pos, hcap₂, -⟩ := hc₂'
  have h1 : ∀ t, c₁ < Real.cos t → (fun s => k₁ 0 s 0) t = Real.cos t := by
    intro t ht
    show k₁ 0 t 0 = Real.cos t
    rw [hcap₁ t ht]
    simp
  have h2 : ∀ t, Real.cos t < min c₂ 1 → (fun s => k₂.swapSides 0 s 0) t = Real.cos t := by
    intro t ht
    show k₂.swapSides 0 t 0 = Real.cos t
    rw [hcap₂ t (lt_of_lt_of_le ht (min_le_left _ _))]
    simp
  have hf : ∀ t, (fun s => k 0 s 0) t =
      if Real.cos t ≤ 0 then (fun s => k₁ 0 s 0) t else (fun s => k₂.swapSides 0 s 0) t := by
    intro t
    show k 0 t 0 = _
    rw [hk t]
    split_ifs <;> rfl
  have hpos : 0 < min c₂ 1 := lt_min hc₂pos one_pos
  have hmorse := nondegenerate_of_ite_cos hc₁neg hpos h1 h2 hf hm₁ (k₂.swapSides_nondegenerate hm₂)
  have hcount := encard_isLocalMax_ite_cos hc₁neg hpos (min_le_right _ _) h1 h2 hf
  rw [← k.encard_setOf_isLocalMax_coord 0 0, ← k₁.encard_setOf_isLocalMax_coord 0 0,
    ← k₂.swapSides.encard_setOf_isLocalMax_coord 0 0, e₁,
    k₂.encard_setOf_isLocalMax_swapSides hm₂, e₂] at hcount
  have hK : K.IsotopicB k :=
    h.isotopic ((IsConnectedSum.of_isSumPosition hs).congr i₁
      (k₂.isotopic_swapSides.trans i₂) (Link.IsotopicB.refl k))
  have hne : {p | ∃ t, k 0 t = p ∧ IsLocalMax (fun s => k 0 s 0) t}.encard ≠ ⊤ := by
    intro htop
    rw [htop, top_add] at hcount
    exact ENat.natCast_ne_top (n₁ + n₂) (by rw [Nat.cast_add]; exact hcount.symm)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hne
  rw [← hm] at hcount
  have hle : bridgeNumber K ≤ m := by
    rw [bridgeNumber_eq_sInf_direction K (EuclideanSpace.single 0 1) (by simp)]
    refine Nat.sInf_le ⟨k, hK, ?_, ?_⟩
    · simpa only [inner_single_zero_one] using hmorse
    · simpa only [inner_single_zero_one] using hm.symm
  have hnat : m + 1 = n₁ + n₂ := by exact_mod_cast hcount
  omega

end Knot
