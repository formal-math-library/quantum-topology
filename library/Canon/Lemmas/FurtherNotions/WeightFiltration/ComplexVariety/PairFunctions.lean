/-
The functions that are regular at a point of a projective variety.
-/
import Canon.AlgebraicGeometry.Grassmannian.WeightFiltration.RegularFunctions
import Canon.Lemmas.FurtherNotions.WeightFiltration.CompactSupport.Scaling
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Pairs

/-!
# The functions that are regular at a point of a projective variety

## Main results

* `FurtherNotions.IsRegularAt.exists_eq_div`: around a point where it is regular a function is a
  quotient of two polynomials whose denominator is nowhere zero.
* `FurtherNotions.isGerms_pairFunctions`: the Zariski topology and the regular functions of a closed set
  of pairs of subspaces are given by the functions that are regular at a point.
-/

open Module MvPolynomial Module.Grassmannian Topology TopologicalSpace FurtherTheory

namespace FurtherNotions

variable {V : Type} [AddCommGroup V] [Module ℂ V] {a b : ℕ}
  {Z : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)}

/-- A Zariski open set of pairs of subspaces contains around each of its points the set where some
polynomial is not zero. -/
theorem exists_eval_ne_zero {T : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)}
    (hT : IsOpen[zariskiPairTopology V a b] T)
    {x : Grassmannian ℂ V a × Grassmannian ℂ V b} (hx : x ∈ T) :
    ∃ P : MvPolynomial ((Fin a → V) ⊕ (Fin b → V)) ℂ,
      (∀ φ ψ, x.1.IsCoframe φ → x.2.IsCoframe ψ → eval (pairCoord φ ψ) P ≠ 0) ∧
      ∀ y ∉ T, ∀ φ ψ, y.1.IsCoframe φ → y.2.IsCoframe ψ → eval (pairCoord φ ψ) P = 0 := by
  obtain ⟨q, -, -, -, hq, hq'⟩ := exists_bihomogeneous_separating (C := Tᶜ) hT fun h => h hx
  exact ⟨q, hq, hq'⟩

/-- Around a point where it is regular a function is a quotient of two polynomials.  At each point
the denominator vanishes for all coframes or for none. -/
theorem IsRegularAt.exists_eq_div {z : Z → ℂ} {x : Z} (h : FurtherNotions.IsRegularAt z x) :
    ∃ P Q : MvPolynomial ((Fin a → V) ⊕ (Fin b → V)) ℂ,
      (∀ φ ψ, x.1.1.IsCoframe φ → x.1.2.IsCoframe ψ → eval (pairCoord φ ψ) Q ≠ 0) ∧
      ∀ y : Z, (∀ φ ψ, y.1.1.IsCoframe φ → y.1.2.IsCoframe ψ → eval (pairCoord φ ψ) Q = 0) ∨
        ∀ φ ψ, y.1.1.IsCoframe φ → y.1.2.IsCoframe ψ →
          eval (pairCoord φ ψ) Q ≠ 0 ∧ z y = eval (pairCoord φ ψ) P / eval (pairCoord φ ψ) Q := by
  obtain ⟨P, Q, hQ, hP⟩ := h
  obtain ⟨φ₀, hφ₀⟩ := exists_isCoframe x.1.1
  obtain ⟨ψ₀, hψ₀⟩ := exists_isCoframe x.1.2
  obtain ⟨v, hv⟩ := hφ₀.exists_pluckerCoord_ne_zero
  obtain ⟨w, hw⟩ := hψ₀.exists_pluckerCoord_ne_zero
  obtain ⟨p, N, M, hp, hp1, -⟩ := exists_isBihomogeneous v w P
  obtain ⟨q, N', M', hq, hq1, hq0⟩ := exists_isBihomogeneous v w Q
  let m (N M : ℕ) : MvPolynomial ((Fin a → V) ⊕ (Fin b → V)) ℂ := X (.inl v) ^ N * X (.inr w) ^ M
  have hm (φ ψ N M) : eval (pairCoord φ ψ) (m N M) = pluckerCoord φ v ^ N * pluckerCoord ψ w ^ M :=
    by simp [m, pairCoord]
  -- the values at coframes with coordinates `1` determine all others
  have key (y : Z) (φ ψ) (hφ : y.1.1.IsCoframe φ) (hψ : y.1.2.IsCoframe ψ)
      (hv : pluckerCoord φ v ≠ 0) (hw : pluckerCoord ψ w ≠ 0) :
      ∃ φ' ψ', y.1.1.IsCoframe φ' ∧ y.1.2.IsCoframe ψ' ∧
        eval (pairCoord φ ψ) p = eval (pairCoord φ ψ) (m N M) * eval (pairCoord φ' ψ') P ∧
        eval (pairCoord φ ψ) q = eval (pairCoord φ ψ) (m N' M') * eval (pairCoord φ' ψ') Q := by
    obtain ⟨φ', hφ', hv', h⟩ := exists_isCoframe_pluckerCoord_eq_one hφ hv
    obtain ⟨ψ', hψ', hw', h'⟩ := exists_isCoframe_pluckerCoord_eq_one hψ hw
    have he : pairCoord φ ψ = biscale (pluckerCoord φ v) (pluckerCoord ψ w) (pairCoord φ' ψ') :=
      funext (Sum.rec h h')
    refine ⟨φ', ψ', hφ', hψ', ?_, ?_⟩
    · rw [hm, ← hp1 _ hv' hw', he, hp]
    · rw [hm, ← hq1 _ hv' hw', he, hq]
  have hQ' : IsBihomogeneous (m N M * q) _ _ :=
    (((isBihomogeneous_X_inl v).pow N).mul ((isBihomogeneous_X_inr w).pow M)).mul hq
  refine ⟨m N' M' * p, m N M * q, fun φ ψ hφ hψ => ?_, fun y => ?_⟩
  · obtain ⟨c, d, hc, hd, h⟩ := exists_pairCoord_eq_biscale hφ₀ hψ₀ hφ hψ
    have hv : pluckerCoord φ v ≠ 0 := (congrFun h (.inl v)).trans_ne (mul_ne_zero hc hv)
    have hw : pluckerCoord ψ w ≠ 0 := (congrFun h (.inr w)).trans_ne (mul_ne_zero hd hw)
    obtain ⟨φ', ψ', hφ', hψ', -, h⟩ := key x φ ψ hφ hψ hv hw
    rw [map_mul, h, hm, hm]
    have := hQ φ' ψ' hφ' hψ'
    positivity
  · obtain ⟨φ₁, hφ₁⟩ := exists_isCoframe y.1.1
    obtain ⟨ψ₁, hψ₁⟩ := exists_isCoframe y.1.2
    refine (em (eval (pairCoord φ₁ ψ₁) (m N M * q) = 0)).imp (fun h0 φ ψ hφ hψ => ?_)
      fun h0 φ ψ hφ hψ => ?_
    · obtain ⟨c, d, -, -, h⟩ := exists_pairCoord_eq_biscale hφ₁ hψ₁ hφ hψ
      rw [h, hQ', h0, mul_zero]
    · obtain ⟨c, d, hc, hd, h⟩ := exists_pairCoord_eq_biscale hφ₁ hψ₁ hφ hψ
      have h0 : eval (pairCoord φ ψ) (m N M * q) ≠ 0 := by
        rw [h, hQ']
        positivity
      refine ⟨h0, ?_⟩
      rw [map_mul] at h0
      have hv : pluckerCoord φ v ≠ 0 := fun hv => right_ne_zero_of_mul h0 (hq0 _ (.inl hv))
      have hw : pluckerCoord ψ w ≠ 0 := fun hw => right_ne_zero_of_mul h0 (hq0 _ (.inr hw))
      obtain ⟨φ', ψ', hφ', hψ', h, h'⟩ := key y φ ψ hφ hψ hv hw
      rw [eq_div_iff (by rwa [map_mul]), map_mul _ (m N M), map_mul _ (m N' M'), h, h',
        ← hP y φ' ψ' hφ' hψ']
      ring

/-- The functions that are regular at a point of a Zariski closed set of pairs of subspaces. -/
theorem isGerms_pairFunctions (hZ : IsZariskiClosedPair Z) :
    IsGerms (pairFunctions Z).1 (pairFunctions Z).2 FurtherNotions.IsRegularAt := by
  have hopen {T : Set Z} (hT : IsOpen[(pairFunctions Z).1] T) {x : Z} (hx : x ∈ T) :
      FurtherNotions.IsRegularAt (T.indicator 1) x := by
    obtain ⟨T', hT', rfl⟩ := hT
    obtain ⟨q, hq, hq'⟩ := exists_eval_ne_zero hT' hx
    refine ⟨q, q, hq, fun y φ ψ hφ hψ => ?_⟩
    by_cases hy : y.1 ∈ T'
    · rw [Set.indicator_of_mem (show y ∈ Subtype.val ⁻¹' T' from hy), Pi.one_apply, mul_one]
    · rw [hq' _ hy φ ψ hφ hψ, zero_mul]
  refine ⟨fun T => ⟨fun hT x => hopen hT, fun h => ?_⟩,
    fun T z => ⟨fun h x hx => ?_, fun h x => ?_⟩⟩
  · refine ⟨(Subtype.val '' Tᶜ)ᶜ, ?_, by ext; simp⟩
    show IsZariskiClosedPair (Subtype.val '' Tᶜ)ᶜᶜ
    rw [compl_compl]
    refine WeightFiltration.isZariskiClosedPair_of_separating fun W hW => ?_
    by_cases hWZ : W ∈ Z
    · have hWT : (⟨W, hWZ⟩ : Z) ∈ T := by_contra fun h => hW ⟨_, h, rfl⟩
      obtain ⟨P, Q, hQ, hP⟩ := h _ hWT
      refine ⟨P, fun φ ψ hφ hψ => ?_, ?_⟩
      · rw [← hP ⟨W, hWZ⟩ φ ψ hφ hψ, Set.indicator_of_mem hWT, Pi.one_apply, mul_one]
        exact hQ φ ψ hφ hψ
      · rintro _ ⟨y, hy, rfl⟩ φ ψ hφ hψ
        rw [← hP y φ ψ hφ hψ, Set.indicator_of_notMem hy, mul_zero]
    · obtain ⟨q, -, -, -, hq, hq'⟩ := exists_bihomogeneous_separating hZ hWZ
      exact ⟨q, hq, fun U hU => hq' U (Subtype.coe_image_subset Z _ hU)⟩
  · obtain ⟨T', hxT', i, P, Q, hP⟩ := h ⟨x, hx⟩
    obtain ⟨U, hU, hUT'⟩ := @Opens.isOpen Z (pairFunctions Z).1 T'
    obtain ⟨q, hq, hq'⟩ := exists_eval_ne_zero hU (hUT'.ge hxT')
    refine ⟨q * P, q * Q, fun φ ψ hφ hψ => ?_, fun y φ ψ hφ hψ => ?_⟩
    · rw [map_mul]
      exact mul_ne_zero (hq φ ψ hφ hψ) (hP ⟨x, hxT'⟩ φ ψ hφ hψ).1
    · rw [map_mul, map_mul]
      by_cases hy : y.1 ∈ U
      · obtain ⟨hQ, hz⟩ := hP ⟨y, hUT'.le hy⟩ φ ψ hφ hψ
        have hz : z y = _ := hz
        rw [hz, mul_assoc, mul_div_cancel₀ _ hQ]
      · rw [hq' _ hy φ ψ hφ hψ, zero_mul, zero_mul, zero_mul]
  · obtain ⟨P, Q, hQ, hP⟩ := (h x x.2).exists_eq_div
    let D : Set (Grassmannian ℂ V a × Grassmannian ℂ V b) :=
      {W | ∀ φ ψ, W.1.IsCoframe φ → W.2.IsCoframe ψ → eval (pairCoord φ ψ) Q = 0}
    have hD : IsOpen[zariskiPairTopology V a b] Dᶜ := by
      show IsZariskiClosedPair Dᶜᶜ
      rw [compl_compl]
      exact WeightFiltration.isZariskiClosedPair_forall_eval_eq_zero Q
    let D' : @Opens Z (pairFunctions Z).1 := @Opens.mk Z (pairFunctions Z).1 _ ⟨_, hD, rfl⟩
    refine ⟨T ⊓ D', ⟨x.2, fun h0 => ?_⟩, CategoryTheory.homOfLE inf_le_left, P, Q,
      fun y => (hP y).resolve_left y.2.2⟩
    obtain ⟨φ, hφ⟩ := exists_isCoframe x.1.1.1
    obtain ⟨ψ, hψ⟩ := exists_isCoframe x.1.1.2
    exact hQ φ ψ hφ hψ (h0 φ ψ hφ hψ)

end FurtherNotions
