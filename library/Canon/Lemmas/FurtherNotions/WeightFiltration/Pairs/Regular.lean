/-
Regular maps of closed sets of pairs of subspaces, through coframes with polynomial entries.
-/
import Canon.Lemmas.FurtherTheory.Grassmannian.RegularMap

/-!
# Polynomial coframes

A map from a set of pairs of subspaces to a Grassmannian is regular when near every point some
linear forms whose values are polynomials in the Plücker coordinates are a coframe of the image.
In this form regular maps are easy to combine: they can be composed, and taken together they give
maps to products.

## Main definitions

* `FurtherNotions.WeightFiltration.IsRegularMap π`: the map `π` to a Grassmannian is regular.

## Main results

* `FurtherNotions.WeightFiltration.isRegularPairMap_iff`: a map to a set of pairs is regular when its
  two components are.
* `FurtherNotions.WeightFiltration.isRegularPairMap_comp`: composites of regular maps are regular.
* `FurtherNotions.WeightFiltration.isZariskiClosedPair_eqLocus`: two regular maps agree on a closed set.
* `FurtherNotions.WeightFiltration.isZariskiClosedPair_preimage`: the inverse image of a closed set is
  closed.
-/

open Module MvPolynomial Module.Grassmannian Set

namespace FurtherNotions.WeightFiltration

section Plucker

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {c : ℕ}

/-- The Plücker coordinates of forms that vanish on a point are proportional to those of its
coframes. -/
theorem pluckerCoord_mul_eq {W : Grassmannian K V c} {φ χ : Fin c → Dual K V}
    (hφ : W.IsCoframe φ) (hχ : ∀ i, ∀ v ∈ W.toSubmodule, χ i v = 0) (v w : Fin c → V) :
    pluckerCoord φ v * pluckerCoord χ w = pluckerCoord φ w * pluckerCoord χ v := by
  by_cases h : ∃ u, pluckerCoord χ u ≠ 0
  · obtain ⟨u, hu⟩ := h
    obtain ⟨k, hk⟩ := hφ.pluckerCoord_proportional (isCoframe_of_pluckerCoord_ne_zero hχ hu)
    rw [hk, hk]
    ring
  · push Not at h
    rw [h, h, mul_zero, mul_zero]

/-- Points with proportional Plücker coordinates contain each other. -/
theorem mem_of_pluckerCoord_mul_eq {W W' : Grassmannian K V c} {φ χ : Fin c → Dual K V}
    (hφ : W.IsCoframe φ) (hχ : W'.IsCoframe χ)
    (h : ∀ v w, pluckerCoord φ v * pluckerCoord χ w = pluckerCoord φ w * pluckerCoord χ v)
    {x : V} (hx : x ∈ W.toSubmodule) : x ∈ W'.toSubmodule := by
  obtain ⟨u, hu⟩ := hφ.exists_pluckerCoord_ne_zero
  obtain ⟨w, hw⟩ := hχ.exists_dual
  have hone : (Matrix.of fun i j => χ i (w j)) = 1 :=
    Matrix.ext fun i j => by rw [Matrix.of_apply, hw, Matrix.one_apply]
  have hw1 : pluckerCoord χ w = 1 := by rw [pluckerCoord, hone, Matrix.det_one]
  have hφw : pluckerCoord φ w ≠ 0 := fun h0 => hu (by
    have := h u w
    rwa [h0, zero_mul, hw1, mul_one] at this)
  refine hχ.mem_iff.2 fun i => ?_
  have h0 : pluckerCoord φ (Function.update w i x) = 0 := by
    rw [pluckerCoord_update, show LinearMap.pi φ x = 0 from funext (hφ.mem_iff.1 hx), map_zero,
      Pi.zero_apply]
  have h1 := h w (Function.update w i x)
  rw [h0, zero_mul, mul_eq_zero, or_iff_right hφw, pluckerCoord_update, hone,
    Matrix.cramer_one] at h1
  exact h1

/-- Points with proportional Plücker coordinates are equal. -/
theorem eq_of_pluckerCoord_mul_eq {W W' : Grassmannian K V c} {φ χ : Fin c → Dual K V}
    (hφ : W.IsCoframe φ) (hχ : W'.IsCoframe χ)
    (h : ∀ v w, pluckerCoord φ v * pluckerCoord χ w = pluckerCoord φ w * pluckerCoord χ v) :
    W = W' :=
  Grassmannian.ext (le_antisymm (fun _ => mem_of_pluckerCoord_mul_eq hφ hχ h) fun _ =>
    mem_of_pluckerCoord_mul_eq hχ hφ fun v w => by rw [mul_comm, h w v, mul_comm])

/-- The linear form that gives the Plücker coordinate when the `i`-th vector of `w` is replaced. -/
noncomputable def cramerForm (φ : Fin c → Dual K V) (w : Fin c → V) (i : Fin c) : Dual K V :=
  LinearMap.proj i ∘ₗ (Matrix.of fun i k => φ i (w k)).cramer ∘ₗ LinearMap.pi φ

/-- The value of the linear form at `u` is the Plücker coordinate with `u` as the `i`-th vector. -/
theorem cramerForm_apply (φ : Fin c → Dual K V) (w : Fin c → V) (i : Fin c) (u : V) :
    cramerForm φ w i u = pluckerCoord φ (Function.update w i u) :=
  (pluckerCoord_update φ w i u).symm

/-- The Plücker coordinates near one that does not vanish are a coframe. -/
theorem isCoframe_cramerForm {W : Grassmannian K V c} {φ : Fin c → Dual K V} (hφ : W.IsCoframe φ)
    {w : Fin c → V} (hw : pluckerCoord φ w ≠ 0) : W.IsCoframe (cramerForm φ w) := by
  refine isCoframe_of_pluckerCoord_ne_zero (v := w) (fun i u hu => ?_) ?_
  · rw [cramerForm_apply, pluckerCoord_update, show LinearMap.pi φ u = 0 from
      funext (hφ.mem_iff.1 hu), map_zero, Pi.zero_apply]
  · rw [pluckerCoord, show (Matrix.of fun i j => cramerForm φ w i (w j)) =
      pluckerCoord φ w • (1 : Matrix (Fin c) (Fin c) K) from ?_, Matrix.det_smul, Matrix.det_one,
      mul_one]
    · exact pow_ne_zero _ hw
    ext i j
    rw [Matrix.of_apply, cramerForm_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      rw [Function.update_eq_self, if_pos rfl, mul_one]
    · rw [if_neg hij, mul_zero, pluckerCoord, Matrix.det_zero_of_column_eq hij fun k => by
        simp [Function.update_of_ne (Ne.symm hij)]]

/-- Multiplying the forms by constants multiplies their Plücker coordinates by the product. -/
theorem exists_pluckerCoord_eq_mul {φ χ : Fin c → Dual K V}
    (h : ∀ i, ∃ k : K, k ≠ 0 ∧ χ i = k • φ i) :
    ∃ k : K, k ≠ 0 ∧ ∀ w, pluckerCoord χ w = k * pluckerCoord φ w := by
  choose k hk hχ using h
  refine ⟨∏ i, k i, Finset.prod_ne_zero_iff.2 fun i _ => hk i, fun w => ?_⟩
  rw [pluckerCoord, pluckerCoord, ← Matrix.det_mul_column]
  exact congrArg Matrix.det (Matrix.ext fun i j => by simp [hχ])

/-- The Plücker coordinates of forms with polynomial values are polynomials. -/
theorem eval_det_eq_pluckerCoord {σ : Type*} {e : σ → K} {Φ : Fin c → V → MvPolynomial σ K}
    {χ : Fin c → Dual K V} (h : ∀ i v, χ i v = eval e (Φ i v)) (w : Fin c → V) :
    eval e (Matrix.of fun i j => Φ i (w j)).det = pluckerCoord χ w := by
  rw [RingHom.map_det, pluckerCoord]
  exact congrArg Matrix.det (Matrix.ext fun i j => (h i (w j)).symm)

end Plucker

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {a b : ℕ}
  {V' : Type*} [AddCommGroup V'] [Module K V'] {a' b' c : ℕ}
  {S : Set (Grassmannian K V a × Grassmannian K V b)}
  {T : Set (Grassmannian K V' a' × Grassmannian K V' b')}

/-- The whole product of two Grassmannians is closed. -/
theorem isZariskiClosedPair_univ :
    IsZariskiClosedPair (univ : Set (Grassmannian K V a × Grassmannian K V b)) :=
  ⟨∅, fun _ _ _ _ _ => by simp⟩

/-- An intersection of closed sets is closed. -/
theorem isZariskiClosedPair_iInter {κ : Sort*}
    {S : κ → Set (Grassmannian K V a × Grassmannian K V b)} (hS : ∀ k, IsZariskiClosedPair (S k)) :
    IsZariskiClosedPair (⋂ k, S k) := by
  choose P hP using hS
  refine ⟨⋃ k, P k, fun W φ ψ hφ hψ => ?_⟩
  simp only [mem_iInter, hP _ W φ ψ hφ hψ, mem_iUnion, forall_exists_index]
  exact forall_comm

/-- An intersection of two closed sets is closed. -/
theorem isZariskiClosedPair_inter {S' : Set (Grassmannian K V a × Grassmannian K V b)}
    (hS : IsZariskiClosedPair S) (hS' : IsZariskiClosedPair S') : IsZariskiClosedPair (S ∩ S') := by
  rw [inter_eq_iInter]
  exact isZariskiClosedPair_iInter fun k => by cases k <;> assumption

/-- A union of two closed sets is closed. -/
theorem isZariskiClosedPair_union {S' : Set (Grassmannian K V a × Grassmannian K V b)}
    (hS : IsZariskiClosedPair S) (hS' : IsZariskiClosedPair S') : IsZariskiClosedPair (S ∪ S') := by
  obtain ⟨P, hP⟩ := hS
  obtain ⟨Q, hQ⟩ := hS'
  refine ⟨image2 (· * ·) P Q, fun W φ ψ hφ hψ => ?_⟩
  rw [mem_union, hP W φ ψ hφ hψ, hQ W φ ψ hφ hψ, forall_mem_image2]
  simp only [map_mul, mul_eq_zero]
  refine ⟨fun h p hp q hq => h.imp (fun h => h p hp) fun h => h q hq, fun h => ?_⟩
  by_contra! ⟨⟨p, hp, hp0⟩, q, hq, hq0⟩
  exact (h p hp q hq).elim hp0 hq0

/-- The linear forms on `V'` with the values `Φ i v` vanish on the image `π y` of each point `y`,
and for `y = x` they are multiples of the forms `χ₀ i`. -/
def IsPolynomialCoframe (π : S → Grassmannian K V' c) (x : S) (χ₀ : Fin c → Dual K V')
    (Φ : Fin c → V' → MvPolynomial ((Fin a → V) ⊕ (Fin b → V)) K) : Prop :=
  ∀ (y : S) (φ : Fin a → Dual K V) (ψ : Fin b → Dual K V), y.1.1.IsCoframe φ → y.1.2.IsCoframe ψ →
    ∃ χ : Fin c → Dual K V', (∀ i v, χ i v = eval (pairCoord φ ψ) (Φ i v)) ∧
      (∀ i, ∀ v ∈ (π y).toSubmodule, χ i v = 0) ∧ (y = x → ∀ i, ∃ k : K, k ≠ 0 ∧ χ i = k • χ₀ i)

/-- A map from a set of pairs of subspaces to a Grassmannian is **regular** when near each point
the images have coframes whose values are polynomials in the Plücker coordinates. -/
def IsRegularMap (π : S → Grassmannian K V' c) : Prop :=
  ∀ x, ∃ χ₀ Φ, (π x).IsCoframe χ₀ ∧ IsPolynomialCoframe π x χ₀ Φ

/-- A map is regular when near every point its Plücker coordinates are proportional to
polynomials. -/
theorem isRegularMap_of_pluckerCoord {π : S → Grassmannian K V' c}
    (h : ∀ x : S, ∃ F : (Fin c → V') → MvPolynomial ((Fin a → V) ⊕ (Fin b → V)) K,
      (∀ φ ψ, x.1.1.IsCoframe φ → x.1.2.IsCoframe ψ → ∃ v, eval (pairCoord φ ψ) (F v) ≠ 0) ∧
      ∀ (y : S) φ ψ, y.1.1.IsCoframe φ → y.1.2.IsCoframe ψ → ∃ χ, (π y).IsCoframe χ ∧ ∀ v w,
        pluckerCoord χ v * eval (pairCoord φ ψ) (F w) =
          pluckerCoord χ w * eval (pairCoord φ ψ) (F v)) : IsRegularMap π := by
  intro x
  obtain ⟨F, hne, h⟩ := h x
  obtain ⟨χ₀, hχ₀⟩ := exists_isCoframe (π x)
  obtain ⟨w, hw⟩ := hχ₀.exists_pluckerCoord_ne_zero
  refine ⟨cramerForm χ₀ w, fun i u => F (Function.update w i u), isCoframe_cramerForm hχ₀ hw,
    fun y φ ψ hφ hψ => ?_⟩
  obtain ⟨χ, hχ, h⟩ := h y φ ψ hφ hψ
  obtain ⟨v, hv⟩ := hχ.exists_pluckerCoord_ne_zero
  -- the polynomials are `k` times the Plücker coordinates at `y`
  obtain ⟨k, hk⟩ : ∃ k, ∀ u, eval (pairCoord φ ψ) (F u) = k * pluckerCoord χ u :=
    ⟨eval (pairCoord φ ψ) (F v) / pluckerCoord χ v, fun u => by
      rw [div_mul_eq_mul_div, eq_div_iff hv, mul_comm, h v u, mul_comm]⟩
  refine ⟨fun i => k • cramerForm χ w i, fun i u => ?_, fun i u hu => ?_, ?_⟩
  · rw [hk, ← cramerForm_apply]
    rfl
  · rw [LinearMap.smul_apply, cramerForm_apply, pluckerCoord_update,
      show LinearMap.pi χ u = 0 from funext (hχ.mem_iff.1 hu), map_zero, Pi.zero_apply, smul_zero]
  · rintro rfl i
    obtain ⟨u, hu⟩ := hne φ ψ hφ hψ
    obtain ⟨d, hd⟩ := hχ₀.pluckerCoord_proportional hχ
    obtain ⟨u', hu'⟩ := hχ.exists_pluckerCoord_ne_zero
    refine ⟨k * d, mul_ne_zero (left_ne_zero_of_mul (hk u ▸ hu))
      (left_ne_zero_of_mul (hd u' ▸ hu')), LinearMap.ext fun x => ?_⟩
    rw [LinearMap.smul_apply, LinearMap.smul_apply, cramerForm_apply, cramerForm_apply, hd,
      smul_eq_mul, smul_eq_mul, mul_assoc]

/-- A map to a set of pairs of subspaces is regular when its two components are. -/
theorem isRegularPairMap_iff {g : S → T} : IsRegularPairMap S T g ↔
    IsRegularMap (fun y => (g y).1.1) ∧ IsRegularMap fun y => (g y).1.2 := by
  constructor
  · refine fun hg => ⟨isRegularMap_of_pluckerCoord fun x => ?_,
      isRegularMap_of_pluckerCoord fun x => ?_⟩
    · obtain ⟨F, G, hne, hprop⟩ := hg x
      refine ⟨F, fun φ ψ hφ hψ => (hne φ ψ hφ hψ).1, fun y φ ψ hφ hψ => ?_⟩
      obtain ⟨χ, hχ⟩ := exists_isCoframe (g y).1.1
      obtain ⟨χ', hχ'⟩ := exists_isCoframe (g y).1.2
      exact ⟨χ, hχ, (hprop y φ ψ χ χ' hφ hψ hχ hχ').1⟩
    · obtain ⟨F, G, hne, hprop⟩ := hg x
      refine ⟨G, fun φ ψ hφ hψ => (hne φ ψ hφ hψ).2, fun y φ ψ hφ hψ => ?_⟩
      obtain ⟨χ, hχ⟩ := exists_isCoframe (g y).1.1
      obtain ⟨χ', hχ'⟩ := exists_isCoframe (g y).1.2
      exact ⟨χ', hχ', (hprop y φ ψ χ χ' hφ hψ hχ hχ').2⟩
  · rintro ⟨h₁, h₂⟩ x
    obtain ⟨χ₀, Φ, hχ₀, hΦ⟩ := h₁ x
    obtain ⟨ξ₀, Ψ, hξ₀, hΨ⟩ := h₂ x
    refine ⟨fun v => (Matrix.of fun i j => Φ i (v j)).det,
      fun w => (Matrix.of fun i j => Ψ i (w j)).det, fun φ ψ hφ hψ => ?_,
      fun y φ ψ φ' ψ' hφ hψ hφ' hψ' => ?_⟩
    · obtain ⟨χ, hχ, -, hχx⟩ := hΦ x φ ψ hφ hψ
      obtain ⟨ξ, hξ, -, hξx⟩ := hΨ x φ ψ hφ hψ
      obtain ⟨k, hk, hχ'⟩ := exists_pluckerCoord_eq_mul (hχx rfl)
      obtain ⟨l, hl, hξ'⟩ := exists_pluckerCoord_eq_mul (hξx rfl)
      obtain ⟨v, hv⟩ := hχ₀.exists_pluckerCoord_ne_zero
      obtain ⟨w, hw⟩ := hξ₀.exists_pluckerCoord_ne_zero
      simp only [eval_det_eq_pluckerCoord hχ, eval_det_eq_pluckerCoord hξ, hχ', hξ']
      exact ⟨⟨v, mul_ne_zero hk hv⟩, w, mul_ne_zero hl hw⟩
    · obtain ⟨χ, hχ, hχ0, -⟩ := hΦ y φ ψ hφ hψ
      obtain ⟨ξ, hξ, hξ0, -⟩ := hΨ y φ ψ hφ hψ
      simp only [eval_det_eq_pluckerCoord hχ, eval_det_eq_pluckerCoord hξ]
      exact ⟨pluckerCoord_mul_eq hφ' hχ0, pluckerCoord_mul_eq hψ' hξ0⟩

/-- The first component of a pair is a regular map. -/
theorem isRegularMap_fst : IsRegularMap fun y : S => y.1.1 :=
  isRegularMap_of_pluckerCoord fun _ => ⟨fun v => X (Sum.inl v), fun φ ψ hφ _ => by
    simpa [pairCoord] using hφ.exists_pluckerCoord_ne_zero, fun _ φ ψ hφ _ => ⟨φ, hφ, fun v w => by
      simp [pairCoord, mul_comm]⟩⟩

/-- The second component of a pair is a regular map. -/
theorem isRegularMap_snd : IsRegularMap fun y : S => y.1.2 :=
  isRegularMap_of_pluckerCoord fun _ => ⟨fun w => X (Sum.inr w), fun φ ψ _ hψ => by
    simpa [pairCoord] using hψ.exists_pluckerCoord_ne_zero, fun _ φ ψ _ hψ => ⟨ψ, hψ, fun v w => by
      simp [pairCoord, mul_comm]⟩⟩

/-- Substituting the values of forms with polynomial values evaluates at their Plücker
coordinates. -/
theorem eval_bind₁_det {σ : Type*} {e : σ → K} {Φ : Fin a' → V' → MvPolynomial σ K}
    {Ψ : Fin b' → V' → MvPolynomial σ K} {χ : Fin a' → Dual K V'} {ξ : Fin b' → Dual K V'}
    (hχ : ∀ i v, χ i v = eval e (Φ i v))
    (hξ : ∀ i v, ξ i v = eval e (Ψ i v)) (p : MvPolynomial ((Fin a' → V') ⊕ (Fin b' → V')) K) :
    eval e (bind₁ (Sum.elim (fun v => (Matrix.of fun i j => Φ i (v j)).det)
      fun w => (Matrix.of fun i j => Ψ i (w j)).det) p) = eval (pairCoord χ ξ) p := by
  refine (eval₂Hom_bind₁ _ _ _ p).trans (congrArg (fun f => eval f p) (funext fun s => ?_))
  rcases s with v | w
  · exact eval_det_eq_pluckerCoord hχ v
  · exact eval_det_eq_pluckerCoord hξ w

/-- A composite of regular maps is regular. -/
theorem IsRegularMap.comp {V'' : Type*} [AddCommGroup V''] [Module K V'']
    {π : T → Grassmannian K V'' c} (hπ : IsRegularMap π) {g : S → T}
    (hg : IsRegularPairMap S T g) : IsRegularMap fun y => π (g y) := by
  obtain ⟨h₁, h₂⟩ := isRegularPairMap_iff.1 hg
  intro x
  obtain ⟨χ₀, Φ, hχ₀, hΦ⟩ := h₁ x
  obtain ⟨ξ₀, Ψ, hξ₀, hΨ⟩ := h₂ x
  obtain ⟨θ₀, Θ, hθ₀, hΘ⟩ := hπ (g x)
  obtain ⟨v, hv⟩ := hχ₀.exists_pluckerCoord_ne_zero
  obtain ⟨w, hw⟩ := hξ₀.exists_pluckerCoord_ne_zero
  refine ⟨θ₀, fun i u =>
    (Matrix.of fun i j => Φ i (v j)).det * (Matrix.of fun i j => Ψ i (w j)).det *
      bind₁ (Sum.elim (fun v => (Matrix.of fun i j => Φ i (v j)).det)
        fun w => (Matrix.of fun i j => Ψ i (w j)).det) (Θ i u), hθ₀, fun y φ ψ hφ hψ => ?_⟩
  obtain ⟨χ, hχ, hχ0, hχx⟩ := hΦ y φ ψ hφ hψ
  obtain ⟨ξ, hξ, hξ0, hξx⟩ := hΨ y φ ψ hφ hψ
  simp only [map_mul, eval_bind₁_det hχ hξ, eval_det_eq_pluckerCoord hχ,
    eval_det_eq_pluckerCoord hξ]
  by_cases h0 : pluckerCoord χ v * pluckerCoord ξ w = 0
  · refine ⟨0, fun i u => by rw [h0, zero_mul]; rfl, fun _ _ _ => rfl, ?_⟩
    rintro rfl
    obtain ⟨k, hk, hχ'⟩ := exists_pluckerCoord_eq_mul (hχx rfl)
    obtain ⟨l, hl, hξ'⟩ := exists_pluckerCoord_eq_mul (hξx rfl)
    rw [hχ', hξ'] at h0
    exact absurd h0 (mul_ne_zero (mul_ne_zero hk hv) (mul_ne_zero hl hw))
  · obtain ⟨θ, hθ, hθ0, hθx⟩ := hΘ (g y) χ ξ
      (isCoframe_of_pluckerCoord_ne_zero hχ0 (left_ne_zero_of_mul h0))
      (isCoframe_of_pluckerCoord_ne_zero hξ0 (right_ne_zero_of_mul h0))
    refine ⟨fun i => (pluckerCoord χ v * pluckerCoord ξ w) • θ i, fun i u => ?_, fun i u hu => ?_,
      fun hyx i => ?_⟩
    · rw [← hθ]
      rfl
    · rw [LinearMap.smul_apply, hθ0 i u hu, smul_zero]
    · obtain ⟨k, hk, h⟩ := hθx (congrArg g hyx) i
      exact ⟨_, mul_ne_zero h0 hk, (congrArg (_ • ·) h).trans (smul_smul _ _ _)⟩

/-- The inclusion of a set of pairs in a larger one is regular. -/
theorem isRegularPairMap_inclusion {S' : Set (Grassmannian K V a × Grassmannian K V b)}
    (h : S' ⊆ S) : IsRegularPairMap S' S (inclusion h) :=
  isRegularPairMap_iff.2 ⟨isRegularMap_fst, isRegularMap_snd⟩

/-- A composite of regular maps is regular. -/
theorem isRegularPairMap_comp {V'' : Type*} [AddCommGroup V''] [Module K V''] {a'' b'' : ℕ}
    {U : Set (Grassmannian K V'' a'' × Grassmannian K V'' b'')} {h : T → U} {g : S → T}
    (hh : IsRegularPairMap T U h) (hg : IsRegularPairMap S T g) :
    IsRegularPairMap S U fun y => h (g y) :=
  isRegularPairMap_iff.2
    ⟨(isRegularPairMap_iff.1 hh).1.comp hg, (isRegularPairMap_iff.1 hh).2.comp hg⟩

/-- Two regular maps to a Grassmannian agree on a closed set. -/
theorem isZariskiClosedPair_setOf_eq (hS : IsZariskiClosedPair S)
    {π π' : S → Grassmannian K V' c} (hπ : IsRegularMap π) (hπ' : IsRegularMap π') :
    IsZariskiClosedPair {W | ∃ h : W ∈ S, π ⟨W, h⟩ = π' ⟨W, h⟩} := by
  obtain ⟨P, hP⟩ := hS
  choose χ₀ Φ hχ₀ hΦ using hπ
  choose ξ₀ Ψ hξ₀ hΨ using hπ'
  refine ⟨P ∪ {p | ∃ (x : S) (v w : Fin c → V'), p =
    (Matrix.of fun i j => Φ x i (v j)).det * (Matrix.of fun i j => Ψ x i (w j)).det -
      (Matrix.of fun i j => Φ x i (w j)).det * (Matrix.of fun i j => Ψ x i (v j)).det},
    fun W φ ψ hφ hψ => ⟨?_, fun H => ?_⟩⟩
  · rintro ⟨hW, hWW⟩ p (hp | ⟨x, v, w, rfl⟩)
    · exact (hP W φ ψ hφ hψ).1 hW p hp
    obtain ⟨χ, hχ, hχ0, -⟩ := hΦ x ⟨W, hW⟩ φ ψ hφ hψ
    obtain ⟨ξ, hξ, hξ0, -⟩ := hΨ x ⟨W, hW⟩ φ ψ hφ hψ
    rw [← hWW] at hξ0
    simp only [map_sub, map_mul, eval_det_eq_pluckerCoord hχ, eval_det_eq_pluckerCoord hξ]
    rw [sub_eq_zero]
    by_cases h : ∃ u, pluckerCoord χ u ≠ 0
    · obtain ⟨u, hu⟩ := h
      exact pluckerCoord_mul_eq (isCoframe_of_pluckerCoord_ne_zero hχ0 hu) hξ0 v w
    · push Not at h
      rw [h, h, zero_mul, zero_mul]
  · have hW : W ∈ S := (hP W φ ψ hφ hψ).2 fun p hp => H p (Or.inl hp)
    refine ⟨hW, ?_⟩
    obtain ⟨χ, hχ, hχ0, hχx⟩ := hΦ ⟨W, hW⟩ ⟨W, hW⟩ φ ψ hφ hψ
    obtain ⟨ξ, hξ, hξ0, hξx⟩ := hΨ ⟨W, hW⟩ ⟨W, hW⟩ φ ψ hφ hψ
    obtain ⟨k, hk, hχ'⟩ := exists_pluckerCoord_eq_mul (hχx rfl)
    obtain ⟨l, hl, hξ'⟩ := exists_pluckerCoord_eq_mul (hξx rfl)
    obtain ⟨v, hv⟩ := (hχ₀ ⟨W, hW⟩).exists_pluckerCoord_ne_zero
    obtain ⟨w, hw⟩ := (hξ₀ ⟨W, hW⟩).exists_pluckerCoord_ne_zero
    refine eq_of_pluckerCoord_mul_eq
      (isCoframe_of_pluckerCoord_ne_zero hχ0 (v := v) (hχ' v ▸ mul_ne_zero hk hv))
      (isCoframe_of_pluckerCoord_ne_zero hξ0 (v := w) (hξ' w ▸ mul_ne_zero hl hw)) fun v w => ?_
    have := H _ (Or.inr ⟨⟨W, hW⟩, v, w, rfl⟩)
    simp only [map_sub, map_mul, eval_det_eq_pluckerCoord hχ, eval_det_eq_pluckerCoord hξ] at this
    exact sub_eq_zero.1 this

/-- Two regular maps agree on a closed set. -/
theorem isZariskiClosedPair_eqLocus (hS : IsZariskiClosedPair S) {g h : S → T}
    (hg : IsRegularPairMap S T g) (hh : IsRegularPairMap S T h) :
    IsZariskiClosedPair {W | ∃ hW : W ∈ S, g ⟨W, hW⟩ = h ⟨W, hW⟩} := by
  obtain ⟨hg₁, hg₂⟩ := isRegularPairMap_iff.1 hg
  obtain ⟨hh₁, hh₂⟩ := isRegularPairMap_iff.1 hh
  convert isZariskiClosedPair_inter (isZariskiClosedPair_setOf_eq hS hg₁ hh₁)
    (isZariskiClosedPair_setOf_eq hS hg₂ hh₂) using 1
  ext W
  exact ⟨fun ⟨hW, h⟩ => ⟨⟨hW, congrArg (fun y => y.1.1) h⟩, hW, congrArg (fun y => y.1.2) h⟩,
    fun ⟨⟨hW, h₁⟩, _, h₂⟩ => ⟨hW, Subtype.ext (Prod.ext h₁ h₂)⟩⟩

/-- The inverse image of a closed set under a regular map is closed. -/
theorem isZariskiClosedPair_preimage {g : S → T} (hg : IsRegularPairMap S T g)
    (hS : IsZariskiClosedPair S) {Z : Set (Grassmannian K V' a' × Grassmannian K V' b')}
    (hZ : IsZariskiClosedPair Z) : IsZariskiClosedPair {W | ∃ h : W ∈ S, (g ⟨W, h⟩).1 ∈ Z} := by
  obtain ⟨P, hP⟩ := hS
  obtain ⟨Q, hQ⟩ := hZ
  obtain ⟨h₁, h₂⟩ := isRegularPairMap_iff.1 hg
  choose χ₀ Φ hχ₀ hΦ using h₁
  choose ξ₀ Ψ hξ₀ hΨ using h₂
  refine ⟨P ∪ {p | ∃ x : S, ∃ q ∈ Q, ∃ (v : Fin a' → V') (w : Fin b' → V'), p =
    (Matrix.of fun i j => Φ x i (v j)).det * (Matrix.of fun i j => Ψ x i (w j)).det *
      bind₁ (Sum.elim (fun v => (Matrix.of fun i j => Φ x i (v j)).det)
        fun w => (Matrix.of fun i j => Ψ x i (w j)).det) q}, fun W φ ψ hφ hψ => ⟨?_, fun H => ?_⟩⟩
  · rintro ⟨hW, hgW⟩ p (hp | ⟨x, q, hq, v, w, rfl⟩)
    · exact (hP W φ ψ hφ hψ).1 hW p hp
    obtain ⟨χ, hχ, hχ0, -⟩ := hΦ x ⟨W, hW⟩ φ ψ hφ hψ
    obtain ⟨ξ, hξ, hξ0, -⟩ := hΨ x ⟨W, hW⟩ φ ψ hφ hψ
    simp only [map_mul, eval_bind₁_det hχ hξ, eval_det_eq_pluckerCoord hχ,
      eval_det_eq_pluckerCoord hξ]
    by_cases h0 : pluckerCoord χ v * pluckerCoord ξ w = 0
    · rw [h0, zero_mul]
    · rw [(hQ _ χ ξ (isCoframe_of_pluckerCoord_ne_zero hχ0 (left_ne_zero_of_mul h0))
        (isCoframe_of_pluckerCoord_ne_zero hξ0 (right_ne_zero_of_mul h0))).1 hgW q hq, mul_zero]
  · have hW : W ∈ S := (hP W φ ψ hφ hψ).2 fun p hp => H p (Or.inl hp)
    obtain ⟨χ, hχ, hχ0, hχx⟩ := hΦ ⟨W, hW⟩ ⟨W, hW⟩ φ ψ hφ hψ
    obtain ⟨ξ, hξ, hξ0, hξx⟩ := hΨ ⟨W, hW⟩ ⟨W, hW⟩ φ ψ hφ hψ
    obtain ⟨k, hk, hχ'⟩ := exists_pluckerCoord_eq_mul (hχx rfl)
    obtain ⟨l, hl, hξ'⟩ := exists_pluckerCoord_eq_mul (hξx rfl)
    obtain ⟨v, hv⟩ := (hχ₀ ⟨W, hW⟩).exists_pluckerCoord_ne_zero
    obtain ⟨w, hw⟩ := (hξ₀ ⟨W, hW⟩).exists_pluckerCoord_ne_zero
    have hv' : pluckerCoord χ v ≠ 0 := hχ' v ▸ mul_ne_zero hk hv
    have hw' : pluckerCoord ξ w ≠ 0 := hξ' w ▸ mul_ne_zero hl hw
    refine ⟨hW, (hQ _ χ ξ (isCoframe_of_pluckerCoord_ne_zero hχ0 hv')
      (isCoframe_of_pluckerCoord_ne_zero hξ0 hw')).2 fun q hq => ?_⟩
    have := H _ (Or.inr ⟨⟨W, hW⟩, q, hq, v, w, rfl⟩)
    simp only [map_mul, eval_bind₁_det hχ hξ, eval_det_eq_pluckerCoord hχ,
      eval_det_eq_pluckerCoord hξ] at this
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hv' hw')

end FurtherNotions.WeightFiltration
