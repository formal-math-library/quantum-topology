/-
Signed counts of solutions whose signs are those of the linearised equations with one condition.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.Charts

/-!
# Signed counts on the levels of a function

The classes of solutions of an equation form a curve if the linearised equations are onto with
kernels of dimension one.  A condition, a functional which does not vanish on the kernel, makes the
linearised equation invertible.  A rule which gives a sign to each of these operators orients the
curve.  So the solutions on two levels of a function have the same signed number, if the sign of a
solution is that of the linearised equation with the derivative of the function.

An equation may be differentiable only on vectors which are smoother than those on which the signs
are defined.  Then its derivative is a part of the linearised equation.

## Main definitions

* `FurtherProofs.InstantonKnot.IsSignRule L s`: the signs `s l` of the operators `L` with the
  condition `l`.
* `FurtherProofs.InstantonKnot.levelOperator L l`: the operator with the value of the function as
  one more unknown.
* `FurtherProofs.InstantonKnot.IsPart i q L₁ L`: the operator `L₁` is the part of `L` on smoother
  vectors.

## Main results

* `FurtherProofs.InstantonKnot.IsSignRule.exists_sign_eq`: the orientation of the kernel.
* `FurtherProofs.InstantonKnot.sum_sign_level_eq`: the signed numbers on two levels agree.
-/

open Set Filter Topology Module
open scoped NNReal ENNReal RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP PropertyP.Invariance

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {L : X →L[ℝ] F} {l m : X →L[ℝ] ℝ} {s : (X →L[ℝ] ℝ) → ℤ} {k : X}

/-- The numbers `s l` are signs of the operators which consist of `L` and of the condition `l`. -/
structure IsSignRule (L : X →L[ℝ] F) (s : (X →L[ℝ] ℝ) → ℤ) : Prop where
  eq_one_or {l : X →L[ℝ] ℝ} : (L.prod l).IsInvertible → s l = 1 ∨ s l = -1
  eq_mul_relSign {l m : X →L[ℝ] ℝ} : (L.prod l).IsInvertible → (L.prod m).IsInvertible →
    s m = s l * relSign (L.prod l) (L.prod m)

/-- The functional does not vanish on the kernel if it makes the operator invertible. -/
theorem apply_ne_zero_of_isInvertible (h : (L.prod l).IsInvertible) (hk : L k = 0) (hk0 : k ≠ 0) :
    l k ≠ 0 := fun h0 => hk0 (h.injective (by
  rw [map_zero]
  exact Prod.ext hk h0))

variable [CompleteSpace X] [CompleteSpace F]

/-- **The orientation of the kernel**: the sign of a condition is its sign on a vector. -/
theorem IsSignRule.exists_sign_eq (hs : IsSignRule L s) (h : IsRegular L) :
    ∃ k, L k = 0 ∧ k ≠ 0 ∧ ∀ l, (L.prod l).IsInvertible → s l = SignType.sign (l k) := by
  obtain ⟨⟨v, hv⟩, hv0, -⟩ := finrank_eq_one_iff'.1 h.2
  have hv : L v = 0 := hv
  have hv0 : v ≠ 0 := fun h0 => hv0 (Subtype.ext h0)
  obtain ⟨m, hm⟩ := SeparatingDual.exists_eq_one (R := ℝ) hv0
  have hmi := h.isInvertible (l := m) hv (by rw [hm]; exact one_ne_zero)
  have h4 : (L.prod m).inverse (0, 1) = v := by
    refine hmi.injective ?_
    rw [hmi.self_apply_inverse]
    exact (Prod.ext hv hm).symm
  have h5 {l : X →L[ℝ] ℝ} (hl : (L.prod l).IsInvertible) : s l = s m * SignType.sign (l v) := by
    have h6 := prod_eq_add L m l
    rw [hs.eq_mul_relSign hmi hl, h6, relSign_add_smulRight hmi (h6 ▸ hl), h4]
    simp [hm]
  rcases hs.eq_one_or hmi with h1 | h1
  · exact ⟨v, hv, hv0, fun l hl => by rw [h5 hl, h1, one_mul]⟩
  · refine ⟨-v, by rw [map_neg, hv, neg_zero], neg_ne_zero.2 hv0, fun l hl => ?_⟩
    rw [h5 hl, h1, map_neg, Left.sign_neg]
    simp

/-- The operator `L` together with the difference of the functional `l` and of a further unknown. -/
def levelOperator (L : X →L[ℝ] F) (l : X →L[ℝ] ℝ) : ℝ × X →L[ℝ] F × ℝ :=
  (L ∘L .snd ℝ ℝ X).prod (l ∘L .snd ℝ ℝ X - .fst ℝ ℝ X)

omit [CompleteSpace X] [CompleteSpace F] in
theorem levelOperator_apply (L : X →L[ℝ] F) (l : X →L[ℝ] ℝ) (x : ℝ × X) :
    levelOperator L l x = (L x.2, l x.2 - x.1) := rfl

omit [CompleteSpace X] [CompleteSpace F] in
theorem isRegular_levelOperator (h : IsRegular L) (l : X →L[ℝ] ℝ) :
    IsRegular (levelOperator L l) := by
  refine ⟨fun y => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := h.1 y.1
    exact ⟨(l x - y.2, x), Prod.ext hx (sub_sub_cancel _ _)⟩
  · obtain ⟨⟨v, hv⟩, hv0, hv'⟩ := finrank_eq_one_iff'.1 h.2
    have hv1 : L v = 0 := hv
    refine finrank_eq_one_iff'.2 ⟨⟨(l v, v), Prod.ext hv1 (sub_self _)⟩, fun h0 => hv0
      (Subtype.ext (congrArg (fun x : (levelOperator L l).ker => (x : ℝ × X).2) h0)), ?_⟩
    rintro ⟨⟨t, x⟩, hx⟩
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 (show (L x, l x - t) = 0 from hx)
    obtain ⟨c, hc⟩ := hv' ⟨x, h1⟩
    have hc : c • v = x := congrArg Subtype.val hc
    refine ⟨c, Subtype.ext (Prod.ext ?_ hc)⟩
    show c • l v = t
    rw [← map_smul, hc, sub_eq_zero.1 h2]

variable {X₁ F₁ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] {i : X₁ →L[ℝ] X} {q : F₁ →L[ℝ] F} {L₁ : X₁ →L[ℝ] F₁}

/-- **The part of an operator on smoother vectors.**  The vectors with values in `F₁` are those
of `X₁`. -/
structure IsPart (i : X₁ →L[ℝ] X) (q : F₁ →L[ℝ] F) (L₁ : X₁ →L[ℝ] F₁) (L : X →L[ℝ] F) : Prop where
  injective : Function.Injective i
  injective_value : Function.Injective q
  apply_eq (x : X₁) : q (L₁ x) = L (i x)
  exists_eq {x : X} {y : F₁} : L x = q y → ∃ x₁, i x₁ = x

namespace IsPart

omit [CompleteSpace X] [CompleteSpace F]

theorem id (L : X →L[ℝ] F) : IsPart (.id ℝ X) (.id ℝ F) L L where
  injective := Function.injective_id
  injective_value := Function.injective_id
  apply_eq _ := rfl
  exists_eq _ := ⟨_, rfl⟩

variable (h : IsPart i q L₁ L)
include h

theorem exists_apply_eq {x : X} {y : F₁} (hx : L x = q y) : ∃ x₁, i x₁ = x ∧ L₁ x₁ = y := by
  obtain ⟨x₁, rfl⟩ := h.exists_eq hx
  exact ⟨x₁, rfl, h.injective_value ((h.apply_eq x₁).trans hx)⟩

theorem exists_apply_eq_zero (hk : L k = 0) : ∃ k₁, i k₁ = k ∧ L₁ k₁ = 0 :=
  h.exists_apply_eq (hk.trans (map_zero q).symm)

/-- The part of a regular operator is regular. -/
theorem isRegular (hL : IsRegular L) : IsRegular L₁ := by
  refine ⟨fun y => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hL.1 (q y)
    exact (h.exists_apply_eq hx).imp fun _ => And.right
  · obtain ⟨⟨v, hv⟩, hv0, hv'⟩ := finrank_eq_one_iff'.1 hL.2
    obtain ⟨v₁, rfl, hv₁⟩ := h.exists_apply_eq_zero hv
    refine finrank_eq_one_iff'.2 ⟨⟨v₁, hv₁⟩, fun h0 => hv0 (Subtype.ext ?_), fun ⟨x, hx⟩ => ?_⟩
    · show i v₁ = 0
      rw [show v₁ = 0 from congrArg Subtype.val h0, map_zero]
    · obtain ⟨c, hc⟩ := hv' ⟨i x, (h.apply_eq x).symm.trans ((congrArg q hx).trans (map_zero q))⟩
      refine ⟨c, Subtype.ext (h.injective ?_)⟩
      show i (c • v₁) = i x
      rw [map_smul]
      exact congrArg Subtype.val hc

/-- The part of an isomorphism with one condition. -/
theorem isInvertible [CompleteSpace X₁] [CompleteSpace F₁] (hL : IsRegular L)
    (hl : (L.prod l).IsInvertible) : (L₁.prod (l ∘L i)).IsInvertible := by
  obtain ⟨⟨v, hv⟩, hv0, -⟩ := finrank_eq_one_iff'.1 hL.2
  have hv0 : v ≠ 0 := fun h0 => hv0 (Subtype.ext h0)
  obtain ⟨v₁, rfl, hv₁⟩ := h.exists_apply_eq_zero hv
  have h1 : l (i v₁) ≠ 0 := apply_ne_zero_of_isInvertible hl hv hv0
  exact (h.isRegular hL).isInvertible hv₁ h1

end IsPart

variable {H G S : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Group G] [MulAction G S]
  [PseudoEMetricSpace S] {σ : S → S → ℝ≥0∞} {j : S → X →L[ℝ] H} {D : S → S → ℝ × H}
  {L : S → X →L[ℝ] F} {l : S → X →L[ℝ] ℝ} {s : S → (X →L[ℝ] ℝ) → ℤ} [CompleteSpace X₁]
  [CompleteSpace F₁]

/-- **The signed numbers of solutions on two levels of a function agree.**  Near each solution the
classes have a chart by zeros; the linearised equations `L z` are onto with kernels of dimension
one, and their signs `s z` are constant for short; the group acts by isomorphisms; to first order
the pairing with a vector of the kernel is constant on orbits; and the solutions over `[a, b]` are
compact modulo the group.  The map `j z` embeds the vectors in a Hilbert space. -/
theorem sum_sign_level_eq [IsIsometricSMul G S] (hj : ∀ z, Function.Injective (j z))
    (hreg : ∀ z, IsRegular (L z)) (hs : ∀ z, IsSignRule (L z) (s z))
    (hσ : ∀ (g : G) (y y' : S), σ (g • y) (g • y') = σ y y')
    (hchart : ∀ z, ∃ (U : Set (ℝ × X₁)) (Ψ : ℝ × X₁ → F₁ × ℝ) (χ : ℝ × X₁ → S) (L₁ : X₁ →L[ℝ] F₁),
      IsZeroChart G σ (j z ∘L i) D z U Ψ χ ∧ IsPart i q L₁ (L z) ∧
        fderiv ℝ Ψ 0 = levelOperator L₁ (l z ∘L i) ∧
        Tendsto (L ∘ χ) (𝓝[{x | Ψ x = 0}] 0) (𝓝 (L z)) ∧
        Tendsto (l ∘ χ) (𝓝[{x | Ψ x = 0}] 0) (𝓝 (l z)) ∧
        Tendsto (j ∘ χ) (𝓝[{x | Ψ x = 0}] 0) (𝓝 (j z)) ∧
        ∀ m, ((L z).prod m).IsInvertible → ∀ᶠ x in 𝓝[{x | Ψ x = 0}] 0, s (χ x) m = s z m)
    (hG : ∀ (g : G) (y : S), ∃ (A : X →L[ℝ] X) (B : F →L[ℝ] F) (R : H →ₗᵢ[ℝ] H), A.IsInvertible ∧
      (∀ w, L (g • y) (A w) = B (L y w)) ∧ (∀ w, l (g • y) (A w) = l y w) ∧
        (∀ m, ((L y).prod (m ∘L A)).IsInvertible → s (g • y) m = s y (m ∘L A)) ∧
        (∀ w, j (g • y) (A w) = R (j y w)) ∧
        ∀ y', D (g • y) (g • y') = ((D y y').1, R (D y y').2))
    (hfirst : ∀ z k, L z k = 0 → ∀ c : ℝ≥0, 0 < c → ∀ᶠ p in 𝓝 (z, z), (∃ g : G, g • p.1 = p.2) →
      ENNReal.ofReal |⟪j z k, (D z p.1).2 - (D z p.2).2⟫| ≤ c * (σ p.1 z + σ p.2 z))
    {τ : S → ℝ} (hτc : Continuous τ) (hτ : ∀ (g : G) (y : S), τ (g • y) = τ y)
    (hτD : ∀ z y, (D z y).1 = τ y - τ z) {a b : ℝ} (hab : a < b)
    (hcompact : ∀ y : ℕ → S, (∀ n, τ (y n) ∈ Icc a b) → ∃ (z : S) (φ : ℕ → ℕ) (g : ℕ → G),
      StrictMono φ ∧ Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z))
    (hend : ∀ z, τ z = a ∨ τ z = b → ((L z).prod (l z)).IsInvertible)
    {Ra Rb : Finset S} (hRa : ∀ r ∈ Ra, τ r = a) (hRb : ∀ r ∈ Rb, τ r = b)
    (hRa' : ∀ y, τ y = a → ∃! r, r ∈ Ra ∧ ∃ g : G, g • y = r)
    (hRb' : ∀ y, τ y = b → ∃! r, r ∈ Rb ∧ ∃ g : G, g • y = r) :
    ∑ r ∈ Ra, s r (l r) = ∑ r ∈ Rb, s r (l r) := by
  choose k hk hk0 hks using fun z => (hs z).exists_sign_eq (hreg z)
  -- vectors with the same signs
  have hpos {y : S} {v : X} (hv : L y v = 0) (hv0 : v ≠ 0) {m : X →L[ℝ] ℝ} (hm : 0 < m v)
      (hms : s y m = 1) : ∃ c : ℝ, 0 < c ∧ k y = c • v := by
    obtain ⟨c, hc⟩ := (hreg y).exists_smul_eq hv hv0 (hk y)
    have h1 := hks y m ((hreg y).isInvertible hv hm.ne')
    rw [hms, hc, map_smul, smul_eq_mul, sign_mul, sign_pos hm, mul_one] at h1
    refine ⟨c, not_le.1 fun h0 => ?_, hc⟩
    rcases h0.lt_or_eq with h0 | rfl
    · simp [sign_neg h0] at h1
    · simp at h1
  have hsign (r : S) (hr : τ r = a ∨ τ r = b) : s r (l r) = SignType.sign (l r (k r)) :=
    hks r _ (hend r hr)
  rw [Finset.sum_congr rfl fun r hr => hsign r (.inl (hRa r hr)),
    Finset.sum_congr rfl fun r hr => hsign r (.inr (hRb r hr))]
  have hκ (y : S) : (l y (k y), j y (k y)) ≠ 0 := fun h0 =>
    hk0 y (hj y ((Prod.mk_eq_zero.1 h0).2.trans (map_zero _).symm))
  refine sum_sign_direction_eq (E := X₁) (F := F₁ × ℝ) (κ := fun y => (l y (k y), j y (k y))) hκ hσ
    (fun z => ?_) (fun g y => ?_) (fun z => hfirst z (k z) (hk z)) hτc hτ hτD hab hcompact
    (fun z hz => apply_ne_zero_of_isInvertible (hend z hz) (hk z) (hk0 z)) hRa hRb hRa' hRb'
  · obtain ⟨U, Ψ, χ, L₁, h, hL₁, hΨ, hL, hl, hjχ, hsχ⟩ := hchart z
    obtain ⟨k₁, hk₁, hk₁0⟩ := hL₁.exists_apply_eq_zero (hk z)
    refine ⟨j z ∘L i, U, Ψ, χ, (l z (k z), k₁), (hj z).comp hL₁.injective, h,
      hΨ ▸ isRegular_levelOperator (hL₁.isRegular (hreg z)) _, ?_, ?_, ?_⟩
    · rw [hΨ, levelOperator_apply, hk₁0, ContinuousLinearMap.comp_apply, hk₁, sub_self]
      rfl
    · rw [ContinuousLinearMap.comp_apply, hk₁]
    · obtain ⟨m, hm⟩ := SeparatingDual.exists_eq_one (R := ℝ) (hk0 z)
      have hm0 : m (k z) ≠ 0 := by rw [hm]; exact one_ne_zero
      have hmi := (hreg z).isInvertible (hk z) hm0
      obtain ⟨v, hvc, hvz, hv⟩ := (hreg z).exists_continuousAt (hk z) hm0
      have h1 : Tendsto (fun x => v (L (χ x))) (𝓝[{x | Ψ x = 0}] 0) (𝓝 (k z)) := by
        have h2 := hvc.tendsto.comp hL
        rwa [hvz] at h2
      have h2 : Tendsto (fun x => (l (χ x) (v (L (χ x))), j (χ x) (v (L (χ x)))))
          (𝓝[{x | Ψ x = 0}] 0) (𝓝 (l z (k z), j z (k z))) :=
        ((isBoundedBilinearMap_apply.continuous.tendsto _).comp (hl.prodMk_nhds h1)).prodMk_nhds
          ((isBoundedBilinearMap_apply.continuous.tendsto _).comp (hjχ.prodMk_nhds h1))
      refine ((continuousAt_unitVector (j := .id ℝ H) Function.injective_id (hκ z)).tendsto.comp
        h2).congr' ?_
      filter_upwards [hL.eventually hv, hsχ m hmi] with x hx hxs
      obtain ⟨hx, hx'⟩ : L (χ x) (v (L (χ x))) = 0 ∧ m (v (L (χ x))) = m (k z) := hx
      rw [hm] at hx'
      obtain ⟨c, hc, hck⟩ := hpos (m := m) hx (fun h0 => by
        rw [h0, map_zero] at hx'
        exact zero_ne_one hx') (by rw [hx']; exact one_pos)
        (by rw [hxs, hks z m hmi, hm, sign_one]; rfl)
      rw [hck, map_smul, map_smul, ← Prod.smul_mk, unitVector_smul _ hc]
      rfl
  · obtain ⟨A, B, R, hA, hAB, hl, hsA, hjA, hD⟩ := hG g y
    refine ⟨R, ?_, hD⟩
    have h1 : A (k y) ≠ 0 := fun h0 => hk0 y (hA.injective (h0.trans (map_zero A).symm))
    obtain ⟨m, hm⟩ := SeparatingDual.exists_eq_one (R := ℝ) h1
    have h2 : ((L y).prod (m ∘L A)).IsInvertible := (hreg y).isInvertible (hk y) (by
      rw [ContinuousLinearMap.comp_apply, hm]
      exact one_ne_zero)
    obtain ⟨c, hc, hck⟩ := hpos (y := g • y) (m := m) (by rw [hAB, hk, map_zero]) h1
      (by rw [hm]; exact one_pos) (by
        rw [hsA m h2, hks y _ h2, ContinuousLinearMap.comp_apply, hm, sign_one]
        rfl)
    exact ⟨c, hc, by rw [hck, map_smul, map_smul, hl, hjA, Prod.smul_mk]⟩

end FurtherProofs.InstantonKnot
