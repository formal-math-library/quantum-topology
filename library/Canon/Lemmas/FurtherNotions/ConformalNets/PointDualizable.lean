/-
Dualizable bimodules and sectors of functions.
-/
import Canon.ConformalNet.Adjunction
import Canon.Lemmas.FurtherNotions.ConformalNets.PointFusion
import Canon.Lemmas.VonNeumann.AdjunctionTriangle

/-!
# Dualizable sectors of functions

Let two algebras of functions, on the sets `S` and `T`, act on `ℓ²(W)` through maps from `W` to `S`
and to `T`. When the fibres of both maps are bounded, the bimodule is dualizable, and the same space
with the two actions exchanged is its adjoint. The unit and the counit are given by the functions on
the diagonals of the fibre products that are constant on fibres.

## Main results

* `FurtherNotions.ConformalNets.nonempty_adjunction`: the adjunction of bimodules.
* `FurtherNotions.ConformalNets.isDualizable_pointSector`: dualizable sectors of functions.
-/

open VonNeumannAlgebra VonNeumannAlgebra.EllTwo GroupVonNeumann ConformalNet CategoryTheory
open ConformalNet.BiInterval (standard isUpper_standard isLower_standard_reverse)
open scoped InnerProductSpace

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- Functions can be pulled back and multiplied by weights that are square summable on every fibre,
with a common bound. -/
theorem exists_weighted {R W : Type} (q : R → W) (c : R → ℂ) {C : ℝ} (h0 : 0 ≤ C)
    (hC : ∀ (s : Finset R) (w : W), (∀ r ∈ s, q r = w) → ∑ r ∈ s, ‖c r‖ ^ 2 ≤ C) :
    ∃ T : GroupL2 W →L[ℂ] GroupL2 R, ∀ f r, T f r = c r * f (q r) := by
  classical
  have hsum : ∀ (f : GroupL2 W) (s : Finset R), ∑ r ∈ s, ‖c r * f (q r)‖ ^ (2 : ENNReal).toReal ≤
      (√C * ‖f‖) ^ (2 : ENNReal).toReal := fun f s => by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, mul_pow, Real.sq_sqrt h0]
    rw [← Finset.sum_fiberwise_of_maps_to (t := s.image q) fun r hr => Finset.mem_image_of_mem q hr]
    refine (Finset.sum_le_sum (g := fun w => C * ‖f w‖ ^ 2) fun w _ => ?_).trans ?_
    · rw [Finset.sum_congr rfl fun r hr => by rw [(Finset.mem_filter.1 hr).2], ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hC _ w fun r hr => (Finset.mem_filter.1 hr).2) (sq_nonneg _)
    · rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ h0
      simpa using lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) f (s.image q)
  exact ⟨LinearMap.mkContinuous
    { toFun := fun f => ⟨fun r => c r * f (q r), memℓp_gen' (hsum f)⟩
      map_add' := fun f g => lp.ext (funext fun r => mul_add _ _ _)
      map_smul' := fun a f => lp.ext (funext fun r => mul_left_comm _ _ _) } (√C)
    fun f => lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) (hsum f), fun _ _ => rfl⟩

section Bimodules

variable {M N : VonNeumannAlgCat.{0}} {S T W : Type} {χ : S → (M.Elements →⋆ₐ[ℂ] ℂ)}
  (hχ : IsCoordinates χ) {ψ : T → (N.Elements →⋆ₐ[ℂ] ℂ)} (hψ : IsCoordinates ψ)
  {X : Bimodule M.alg N.alg} {Y : Bimodule N.alg M.alg} (c : BimoduleCoordinates X W)
  (c' : BimoduleCoordinates Y W) {j : W → S} {k : W → T} (hj : ∀ w, c.left w = χ (j w))
  (hk : ∀ w, c.right w = ψ (k w)) (hk' : ∀ w, c'.left w = ψ (k w))
  (hj' : ∀ w, c'.right w = χ (j w))

/-- The relative tensor product with the reversed set. -/
abbrev pairProduct : RelativeTensorProduct hψ.standard X Y :=
  fibreProduct hψ c c' hk hk' (isFibreProduct_subtype k k)

include hk hk' in
open Classical in
/-- The functions on the diagonal that are constant on fibres. -/
theorem exists_diagonalHom {n : ℕ}
    (hn : ∀ (s : Finset W) (x : T), (∀ w ∈ s, k w = x) → s.card ≤ n) :
    ∃ (s : hψ.standard.toBimodule ⟶ (pairProduct hχ c' c hj' hj).toBimodule)
      (D : GroupL2 T →L[ℂ] GroupL2 {r : W × W // j r.1 = j r.2}), s.toCLM = D ∧
        ∀ f r, D f r = if r.1.1 = r.1.2 then f (k r.1.1) else 0 := by
  obtain ⟨D, hD⟩ := exists_weighted (fun r : {r : W × W // j r.1 = j r.2} => k r.1.1)
    (fun r => if r.1.1 = r.1.2 then 1 else 0) (Nat.cast_nonneg (α := ℝ) n) fun s x hs => by
      simp only [apply_ite norm, norm_one, norm_zero, ite_pow, one_pow, Finset.sum_ite]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
        add_zero, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
      rw [← Finset.card_image_of_injOn (f := fun r => r.1.1) fun r hr r' hr' h => ?_]
      · refine hn _ x fun w hw => ?_
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hw
        exact hs r (Finset.mem_filter.1 hr).1
      · have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hr)).2
        have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hr')).2
        exact Subtype.ext (Prod.ext h (h1.symm.trans (h.trans h2)))
  have hD' : ∀ f r, D f r = if r.1.1 = r.1.2 then f (k r.1.1) else 0 := fun f r => by
    rw [hD, ite_mul, one_mul, zero_mul]
  refine ⟨⟨D, fun y => ContinuousLinearMap.ext fun f : GroupL2 T => lp.ext (funext fun r => ?_),
    fun y => ContinuousLinearMap.ext fun f : GroupL2 T => lp.ext (funext fun r => ?_)⟩, D, rfl, hD'⟩
  · show D (multiply ψ y f) r = multiply (fun r => c'.left _) y (D f) r
    rw [multiply_apply, hD', hD', multiply_apply, hk']
    split_ifs <;> simp
  · show D (multiply ψ y f) r = multiply (fun r => c.right _) y (D f) r
    rw [multiply_apply, hD', hD', multiply_apply, hk]
    split_ifs with h
    · rw [h]
    · simp

include hk in
/-- A bounded vector multiplies with its coefficients. -/
theorem unitary_apply_eq (ξ : hψ.standard.boundedVectors X) (f : GroupL2 T) (w : W) :
    c.unitary (ξ.1 f) w = coefficient hψ c k ξ w * f (k w) := by
  obtain ⟨x, hx⟩ := hψ.exists_point (k w)
  have h1 : ψ (k w) x = 1 := by
    have h := congrArg (fun v : GroupL2 T => v (k w)) (hx (delta (k w)))
    change multiply ψ x (delta (k w)) (k w) = delta (k w) (k w) * delta (k w) (k w) at h
    rwa [multiply_apply, delta_apply_self, mul_one, mul_one] at h
  have h2 : ξ.1 (f (k w) • delta (k w) : GroupL2 T) = (X.right x).unop (ξ.1 f) :=
    (congrArg ξ.1 (hx f)).symm.trans
      (congrArg (fun A : GroupL2 T →L[ℂ] X.space => A f) (ξ.2 x))
  have h3 := congrArg (fun v => c.unitary v w) h2
  change c.unitary (ξ.1 (f (k w) • delta (k w) : GroupL2 T)) w =
    c.unitary ((X.right x).unop (ξ.1 f)) w at h3
  rw [c.right_apply, multiply_apply, hk, h1, one_mul] at h3
  rw [← h3]
  refine (congrArg (fun v => c.unitary v w) (ξ.1.map_smul (f (k w)) (delta (k w)))).trans ?_
  rw [map_smul]
  exact mul_comm _ _

/-- The coefficients of a bounded vector are bounded. -/
theorem norm_coefficient_le (ξ : hψ.standard.boundedVectors X) (w : W) :
    ‖coefficient hψ c k ξ w‖ ≤ ‖ξ.1‖ := by
  refine (lp.norm_apply_le_norm two_ne_zero _ w).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact (ξ.1.le_opNorm _).trans_eq ((congrArg (‖ξ.1‖ * ·) (norm_delta (k w))).trans (mul_one _))

open Classical in
/-- Functions on pairs are summed over the first element, with the coefficients of a bounded
vector. -/
theorem exists_fibreSum {n : ℕ} (hn : ∀ (s : Finset W) (x : S), (∀ w ∈ s, j w = x) → s.card ≤ n)
    (ξ : hψ.standard.boundedVectors X) :
    ∃ Z : GroupL2 {r : W × W // j r.1 = j r.2} →L[ℂ] GroupL2 W, ∀ g w',
      HasSum (fun w : {w // j w = j w'} => coefficient hψ c k ξ w * g ⟨(w, w'), w.2⟩) (Z g w') := by
  obtain ⟨A, hA⟩ := exists_weighted (fun r : {r : W × W // j r.1 = j r.2} => r.1.2)
    (fun r => star (coefficient hψ c k ξ r.1.1)) (C := n * ‖ξ.1‖ ^ 2) (by positivity)
    fun s x hs => by
      refine (Finset.sum_le_card_nsmul s _ (‖ξ.1‖ ^ 2) fun r _ => ?_).trans ?_
      · rw [norm_star]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_coefficient_le hψ c ξ _) 2
      · rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (sq_nonneg _)
        rw [← Finset.card_image_of_injOn (f := fun r => r.1.1) fun r hr r' hr' h =>
          Subtype.ext (Prod.ext h ((hs r hr).trans (hs r' hr').symm))]
        refine hn _ (j x) fun w hw => ?_
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hw
        exact r.2.trans (congrArg j (hs r hr))
  refine ⟨ContinuousLinearMap.adjoint A, fun g w' => ?_⟩
  rw [← inner_delta_left, ContinuousLinearMap.adjoint_inner_right]
  have h := lp.hasSum_inner (𝕜 := ℂ) (A (delta w')) g
  rw [← Function.Injective.hasSum_iff (g := fun w : {w // j w = j w'} => ⟨(w.1, w'), w.2⟩)
    (fun w u h => Subtype.ext (congrArg (fun r => r.1.1) h)) fun r hr => ?_] at h
  · refine h.congr_fun fun w => ?_
    rw [Function.comp_apply, hA, delta_apply_self, mul_one, RCLike.inner_apply', starRingEnd_apply,
      star_star]
  · have hne : r.1.2 ≠ w' := fun h => hr ⟨⟨r.1.1, h ▸ r.2⟩, Subtype.ext (Prod.ext rfl h.symm)⟩
    rw [hA, delta_apply_ne hne, mul_zero, inner_zero_left]

include hk hk' hj hj' in
open Classical in
/-- The triangle identity for the functions on the diagonals. -/
theorem isTriangle_pairProduct {n : ℕ}
    (hn : ∀ (s : Finset W) (x : S), (∀ w ∈ s, j w = x) → s.card ≤ n)
    {r : (pairProduct hψ c c' hk hk').toBimodule ⟶ hχ.standard.toBimodule}
    {s : hψ.standard.toBimodule ⟶ (pairProduct hχ c' c hj' hj).toBimodule}
    {D : GroupL2 T →L[ℂ] GroupL2 {r : W × W // j r.1 = j r.2}} (hs : s.toCLM = D)
    (hD : ∀ f r, D f r = if r.1.1 = r.1.2 then f (k r.1.1) else 0)
    {E : GroupL2 S →L[ℂ] GroupL2 {r : W × W // k r.1 = k r.2}}
    (hr : ContinuousLinearMap.adjoint r.toCLM = E)
    (hE : ∀ f r, E f r = if r.1.1 = r.1.2 then f (j r.1.1) else 0) :
    Bimodule.IsTriangle (pairProduct hψ c c' hk hk') (pairProduct hχ c' c hj' hj) r s := by
  intro ξ
  obtain ⟨Z, hZ⟩ := exists_fibreSum hψ c (k := k) hn ξ
  refine ⟨(c.unitary.symm.toContinuousLinearEquiv : GroupL2 W →L[ℂ] X.space) ∘L Z,
    fun η m x hm => c.unitary.injective (lp.ext (funext fun w' => ?_)),
    fun f : GroupL2 T => c.unitary.injective (lp.ext (funext fun w' => ?_))⟩
  · show c.unitary (c.unitary.symm (Z _)) w' = _
    rw [LinearIsometryEquiv.apply_symm_apply, c.left_apply, multiply_apply, hj]
    have h2 : HasSum (fun w : {w // j w = j w'} =>
        coefficient hψ c k ξ w * coefficient hχ c' j η w) (χ (j w') m) := by
      let v := productVector hψ c hk (isFibreProduct_subtype k k) ξ
        (c'.unitary (η.1 (delta (j w') : GroupL2 S)))
      have h3 := lp.hasSum_inner (𝕜 := ℂ) (E (delta (j w'))) v
      have h4 : ⟪E (delta (j w')), v⟫_ℂ = χ (j w') m := by
        have h5 : multiply χ m (delta (j w')) (j w') = χ (j w') m := by
          rw [multiply_apply, delta_apply_self, mul_one]
        rw [← h5, ← inner_delta_left]
        refine (congrArg (fun u : GroupL2 _ => ⟪u, v⟫_ℂ)
          (congrArg (fun A : GroupL2 S →L[ℂ] GroupL2 {r : W × W // k r.1 = k r.2} =>
            A (delta (j w'))) hr.symm)).trans ?_
        refine (ContinuousLinearMap.adjoint_inner_left r.toCLM v _).trans ?_
        exact congrArg (fun u : GroupL2 S => ⟪delta (j w'), u⟫_ℂ) (hm _).symm
      rw [h4, ← Function.Injective.hasSum_iff (g := fun w : {w // j w = j w'} =>
        (⟨(w.1, w.1), rfl⟩ : {r : W × W // k r.1 = k r.2}))
        (fun w u h => Subtype.ext (congrArg (fun r => r.1.1) h)) fun r hr => ?_] at h3
      · refine h3.congr_fun fun w => ?_
        rw [Function.comp_apply, hE, if_pos rfl, w.2, delta_apply_self, RCLike.inner_apply',
          map_one, one_mul]
        exact congrArg (fun y => coefficient hψ c k ξ w * c'.unitary (η.1 (delta y : GroupL2 S)) w)
          w.2
      · rw [hE]
        split_ifs with h
        · rw [delta_apply_ne fun h' => hr ⟨⟨r.1.1, h'⟩, Subtype.ext (Prod.ext rfl h)⟩,
            inner_zero_left]
        · rw [inner_zero_left]
    exact (hZ _ w').unique ((h2.mul_right (c.unitary x w')).congr_fun fun w =>
      (mul_assoc _ _ _).symm)
  · refine (congrArg (fun v : GroupL2 W => v w') (LinearIsometryEquiv.apply_symm_apply c.unitary
      (Z (s.toCLM f)))).trans ?_
    have h3 := hasSum_single (f := fun w : {w // j w = j w'} => coefficient hψ c k ξ w *
      D f ⟨(w, w'), w.2⟩) ⟨w', rfl⟩ fun w hw => by
        rw [hD, if_neg fun h => hw (Subtype.ext h), mul_zero]
    rw [hs]
    exact ((hZ _ w').unique h3).trans ((congrArg (coefficient hψ c k ξ w' * ·)
      ((hD f _).trans (if_pos rfl))).trans (unitary_apply_eq hψ c hk ξ f w').symm)

include hk hk' hj hj' in
/-- **A bimodule of functions with bounded fibres has the reversed one as an adjoint.** -/
theorem nonempty_adjunction {n n' : ℕ}
    (hn : ∀ (s : Finset W) (x : S), (∀ w ∈ s, j w = x) → s.card ≤ n)
    (hn' : ∀ (s : Finset W) (x : T), (∀ w ∈ s, k w = x) → s.card ≤ n') :
    Nonempty (Bimodule.Adjunction hχ.standard hψ.standard X Y) := by
  obtain ⟨s, D, hs, hD⟩ := exists_diagonalHom hχ hψ c c' hj hk hk' hj' hn'
  obtain ⟨t, E, ht, hE⟩ := exists_diagonalHom hψ hχ c' c hk' hj' hj hk hn
  exact ⟨.ofTriangle (pairProduct hψ c c' hk hk') (pairProduct hχ c' c hj' hj) s
    (Bimodule.Hom.adjoint t)
    (isTriangle_pairProduct hχ hψ c c' hj hk hk' hj' hn hs hD
      ((ContinuousLinearMap.adjoint_adjoint _).trans ht) hE)
    (isTriangle_pairProduct hψ hχ c' c hk' hj' hj hk hn'
      ((ContinuousLinearMap.adjoint_adjoint _).trans ht) hE
      ((ContinuousLinearMap.adjoint_adjoint _).trans hs) hD)⟩

end Bimodules

section Sectors

variable {A B : Net} {D E : BicolouredNet A B} {S T W : Type} {s : S → DefectPoint D}
  (hs : IsPointDefect s) {t : T → DefectPoint E} (ht : IsPointDefect t) {j : W → S} {k : W → T}

/-- A bound for the fibres bounds finite sets. -/
theorem card_le_of_encard_le {V : Type} {f : W → V} {n : ℕ} (hf : ∀ x, (f ⁻¹' {x}).encard ≤ n)
    (s : Finset W) (x : V) (hs : ∀ w ∈ s, f w = x) : s.card ≤ n :=
  Nat.cast_le.1 ((Set.encard_coe_eq_coe_finsetCard s).symm.le.trans
    ((Set.encard_le_encard fun w hw => hs w hw).trans (hf x)))

include hs ht in
/-- **A sector of functions with bounded fibres is dualizable.** -/
theorem isDualizable_pointSector (hw : ∀ w, (s (j w)).white = (t (k w)).white)
    (hb : ∀ w, (s (j w)).black = (t (k w)).black) {n n' : ℕ}
    (hj : ∀ x, (j ⁻¹' {x}).encard ≤ n) (hk : ∀ x, (k ⁻¹' {x}).encard ≤ n') :
    (pointSector (fun w => s (j w)) (fun w => t (k w)) hw hb).IsDualizable :=
  ⟨pointSector (fun w => t (k w)) (fun w => s (j w)) (fun w => (hw w).symm)
    fun w => (hb w).symm, _, _, nonempty_adjunction (hs.coordinates standard)
      (ht.coordinates standard) (pointCoordinates _ _ _ _) (pointCoordinates _ _ _ _)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (card_le_of_encard_le hj)
      (card_le_of_encard_le hk)⟩

end Sectors

end FurtherNotions.ConformalNets
