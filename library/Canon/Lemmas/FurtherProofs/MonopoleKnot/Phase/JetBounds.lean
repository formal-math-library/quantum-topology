/-
The covariant derivatives of a pair of a form and a spinor are polynomials in its derivatives.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Product
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.Charged

/-!
# The derivatives of a pair for the connection which it gives

The derivatives of a pair for the connection which it gives differ from those for the fixed
connection by a polynomial in the pair and its first derivative.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.norm_covariantJet_sub_le_of_le`: a bound for the
  difference of the derivatives of two pairs.
* `FurtherProofs.MonopoleKnot.SpincBundle.norm_gradient_sub_le`: a bound for the derivatives of
  the difference of two pairs.
-/

open scoped Manifold ContDiff NNReal
open Set Manifold WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Algebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The product of the form of a pair with the image of a vector. -/
private def formProduct (L : V →ₗ[ℝ] V) : V →ₗ[ℝ] PairSpace →ₗ[ℝ] PiLp 2 fun _ : Fin 4 => V :=
  (mapForm 4 ∘ₗ (LinearMap.lsmul ℝ V).flip ∘ₗ L).compl₂ (fstₗ 2 ℝ _ _)

private theorem norm_formProduct_le {L : V →ₗ[ℝ] V} (hL : ∀ p, ‖L p‖ ≤ ‖p‖) (p : V)
    (q : PairSpace) : ‖formProduct L p q‖ ≤ ‖p‖ * ‖q‖ := by
  refine (MetricBundle.norm_mapForm_le_mul (L := (LinearMap.lsmul ℝ V).flip (L p)) (norm_nonneg p)
    (fun r => ?_) q.fst).trans (mul_le_mul_of_nonneg_left (norm_fst_le _ q) (norm_nonneg p))
  exact (norm_smul r (L p)).trans_le ((mul_comm _ _).trans_le
    (mul_le_mul_of_nonneg_right (hL p) (norm_nonneg r)))

private theorem norm_formProduct_unitPair_le (p q : PairSpace) :
    ‖formProduct unitPair p q‖ ≤ ‖p‖ * ‖q‖ := norm_formProduct_le norm_unitPair_le p q

private theorem norm_mapForm_unitPair_le (P : PiLp 2 fun _ : Fin 4 => PairSpace) :
    ‖mapForm 4 unitPair P‖ ≤ ‖P‖ :=
  (MetricBundle.norm_mapForm_le_mul zero_le_one
    (fun p => (norm_unitPair_le p).trans_eq (one_mul _).symm) P).trans_eq (one_mul _)

private theorem norm_formProduct_mapForm_le (P : PiLp 2 fun _ : Fin 4 => PairSpace)
    (q : PairSpace) : ‖formProduct (mapForm 4 unitPair) P q‖ ≤ ‖P‖ * ‖q‖ :=
  norm_formProduct_le norm_mapForm_unitPair_le P q

/-- The bilinear part of the second derivatives of a pair. -/
private def jetProduct : PairSpace →ₗ[ℝ] (PiLp 2 fun _ : Fin 4 => PairSpace) →ₗ[ℝ]
    PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => PairSpace :=
  mapForm 4 ∘ₗ formProduct unitPair + mapForm 4 ∘ₗ (formProduct unitPair).flip +
    (formProduct (mapForm 4 unitPair)).flip

private theorem jetProduct_apply (p : PairSpace) (P : PiLp 2 fun _ : Fin 4 => PairSpace) :
    jetProduct p P = mapForm 4 (formProduct unitPair p) P +
      mapForm 4 ((formProduct unitPair).flip p) P + formProduct (mapForm 4 unitPair) P p := rfl

private theorem norm_jetProduct_le (p : PairSpace) (P : PiLp 2 fun _ : Fin 4 => PairSpace) :
    ‖jetProduct p P‖ ≤ 3 * (‖p‖ * ‖P‖) := by
  have h1 := MetricBundle.norm_mapForm_le_mul (norm_nonneg p) (norm_formProduct_unitPair_le p) P
  have h2 := MetricBundle.norm_mapForm_le_mul (L := (formProduct unitPair).flip p) (norm_nonneg p)
    (fun q => (norm_formProduct_unitPair_le q p).trans_eq (mul_comm _ _)) P
  have h3 := norm_formProduct_mapForm_le P p
  rw [jetProduct_apply]
  refine norm_add₃_le.trans ?_
  linarith

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {u v : M → PairSpace}

section Charged

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The covariant derivative for the connection given by a pair. -/
private theorem chargedGradient_eq (F : MetricBundle T V) (L : V →ₗ[ℝ] V) (u : M → PairSpace)
    (f : M → V) (x : M) : chargedGradient F L (fun y => (u y).fst) f x =
      F.gradient f x + formProduct L (f x) (u x) := rfl

/-- The covariant derivatives of two sections for the connections given by two pairs. -/
private theorem chargedGradient_sub [FiniteDimensional ℝ V] {F : MetricBundle T V}
    (L : V →ₗ[ℝ] V) {f g : M → V} {x : M} (hf : F.IsDiffAt f x) (hg : F.IsDiffAt g x) :
    chargedGradient F L (fun y => (u y).fst) (fun y => f y - g y) x =
      chargedGradient F L (fun y => (u y).fst) f x - chargedGradient F L (fun y => (v y).fst) g x -
        formProduct L (g x) (u x - v x) := by
  have h : F.gradient (fun y => f y - g y) x = F.gradient f x - F.gradient g x :=
    PiLp.ext fun i => MetricBundle.deriv_sub hf hg
  rw [chargedGradient_eq, chargedGradient_eq, chargedGradient_eq, h, map_sub, map_sub,
    LinearMap.sub_apply]
  abel

end Charged

namespace SpincBundle

variable [FiniteDimensional ℝ E] {S : SpincBundle T}

private theorem isParallelPairing_formProduct :
    IsParallelPairing S.pairs S.pairs S.pairs.forms (formProduct unitPair) :=
  have h := (S.pairs.isParallelPairing_smul.flip.comp S.isParallel_unitPair).forms
  ⟨fun hk p q => h.turn hk p q.fst, fun hk i p q => h.form hk i p q.fst⟩

/-- The first derivatives of a pair for the connection which it gives. -/
private theorem covariantJet_snd_fst (u : M → PairSpace) (x : M) : (S.covariantJet u x).snd.fst =
    chargedGradient S.pairs unitPair (fun y => (u y).fst) u x := rfl

theorem isSmooth_covariantJet_snd_fst (hu : S.pairs.IsSmooth u) :
    S.pairs.forms.IsSmooth fun x => (S.covariantJet u x).snd.fst :=
  isSmooth_chargedGradient (MetricBundle.isSmooth_prod.1 hu).1 hu

/-- The second derivatives of a pair for the connection which it gives. -/
private theorem covariantJet_snd_snd (u : M → PairSpace) (x : M) : (S.covariantJet u x).snd.snd =
    chargedGradient S.pairs.forms (mapForm 4 unitPair) (fun y => (u y).fst)
      (fun y => (S.covariantJet u y).snd.fst) x := rfl

/-- The second derivatives of a pair as a polynomial. -/
private theorem covariantJet_snd_snd_eq (hu : S.pairs.IsSmooth u) (x : M) :
    (S.covariantJet u x).snd.snd = S.pairs.forms.gradient (S.pairs.gradient u) x +
      jetProduct (u x) (S.pairs.gradient u x) +
        formProduct (mapForm 4 unitPair) (formProduct unitPair (u x) (u x)) (u x) := by
  have hB := S.isParallelPairing_formProduct
  have h1 := MetricBundle.gradient_add ((MetricBundle.isSmooth_gradient hu).isDiffAt x)
    (hB.isDiffAt (hu.isDiffAt x) (hu.isDiffAt x))
  simp only [covariantJet_snd_snd, covariantJet_snd_fst, chargedGradient_eq]
  rw [h1, hB.gradient (hu.isDiffAt x) (hu.isDiffAt x), jetProduct_apply, map_add,
    LinearMap.add_apply]
  abel

theorem norm_fst_sub_le (u v : M → PairSpace) (x : M) :
    ‖u x - v x‖ ≤ ‖S.covariantJet u x - S.covariantJet v x‖ :=
  norm_fst_le _ (S.covariantJet u x - S.covariantJet v x)

theorem norm_snd_fst_sub_le (u v : M → PairSpace) (x : M) :
    ‖(S.covariantJet u x).snd.fst - (S.covariantJet v x).snd.fst‖ ≤
      ‖S.covariantJet u x - S.covariantJet v x‖ :=
  (norm_fst_le _ (S.covariantJet u x - S.covariantJet v x).snd).trans
    (norm_snd_le _ (S.covariantJet u x - S.covariantJet v x))

theorem norm_snd_snd_sub_le (u v : M → PairSpace) (x : M) :
    ‖(S.covariantJet u x).snd.snd - (S.covariantJet v x).snd.snd‖ ≤
      ‖S.covariantJet u x - S.covariantJet v x‖ :=
  (norm_snd_le _ (S.covariantJet u x - S.covariantJet v x).snd).trans
    (norm_snd_le _ (S.covariantJet u x - S.covariantJet v x))

theorem norm_covariantJet_snd_fst_le (S : SpincBundle T) (u : M → PairSpace) (x : M) :
    ‖(S.covariantJet u x).snd.fst‖ ≤ ‖S.pairs.gradient u x‖ + ‖u x‖ * ‖u x‖ :=
  norm_add_le_of_le le_rfl (norm_formProduct_unitPair_le (u x) (u x))

/-- A bound for a bounded pair and its first derivatives for both connections. -/
theorem exists_norm_covariantJet_le (hu : S.pairs.IsBounded u) : ∃ L : ℝ≥0, 1 ≤ L ∧ ∀ x,
    ‖u x‖ ≤ L ∧ ‖S.pairs.gradient u x‖ ≤ L ∧ ‖(S.covariantJet u x).snd.fst‖ ≤ L := by
  obtain ⟨B, hB⟩ := hu.exists_bound
  refine ⟨1 + (B.toNNReal + B.toNNReal * B.toNNReal), le_self_add, fun x => ?_⟩
  have h1 := (hB x).1.trans B.le_coe_toNNReal
  have h2 := (hB x).2.trans B.le_coe_toNNReal
  have h3 := norm_covariantJet_snd_fst_le S u x
  have h4 := mul_le_mul h1 h1 (norm_nonneg _) B.toNNReal.coe_nonneg
  have h5 := mul_self_nonneg (B.toNNReal : ℝ)
  push_cast
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The first derivatives of two pairs. -/
theorem norm_covariantJet_sub_le (hu : S.pairs.IsSmooth u) (hv : S.pairs.IsSmooth v) (x : M) :
    ‖(S.covariantJet u x).snd.fst - (S.covariantJet v x).snd.fst -
        S.pairs.gradient (fun y => u y - v y) x‖ ≤ (‖u x‖ + ‖v x‖) * ‖u x - v x‖ := by
  have h : S.pairs.gradient (fun y => u y - v y) x = S.pairs.gradient u x - S.pairs.gradient v x :=
    PiLp.ext fun i => MetricBundle.deriv_sub (hu.isDiffAt x) (hv.isDiffAt x)
  have h1 : S.pairs.gradient u x + formProduct unitPair (u x) (u x) -
      (S.pairs.gradient v x + formProduct unitPair (v x) (v x)) -
        (S.pairs.gradient u x - S.pairs.gradient v x) =
      formProduct unitPair (u x - v x) (u x) + formProduct unitPair (v x) (u x - v x) := by
    rw [map_sub, map_sub, LinearMap.sub_apply]
    abel
  rw [covariantJet_snd_fst, covariantJet_snd_fst, chargedGradient_eq, chargedGradient_eq, h, h1]
  refine (norm_add_le_of_le (norm_formProduct_unitPair_le _ _)
    (norm_formProduct_unitPair_le _ _)).trans_eq ?_
  ring

/-- The second derivatives of two pairs. -/
theorem norm_covariantJet_sub_le' (hu : S.pairs.IsSmooth u) (hv : S.pairs.IsSmooth v) (x : M) :
    ‖(S.covariantJet u x).snd.snd - (S.covariantJet v x).snd.snd -
        S.pairs.forms.gradient (S.pairs.gradient fun y => u y - v y) x‖ ≤
      3 * (‖u x‖ * ‖S.pairs.gradient (fun y => u y - v y) x‖ +
        ‖u x - v x‖ * ‖S.pairs.gradient v x‖) + (‖u x‖ + ‖v x‖) ^ 2 * ‖u x - v x‖ := by
  have h : S.pairs.gradient (fun y => u y - v y) =
      fun y => S.pairs.gradient u y - S.pairs.gradient v y :=
    funext fun y => PiLp.ext fun i => MetricBundle.deriv_sub (hu.isDiffAt y) (hv.isDiffAt y)
  have h' : S.pairs.forms.gradient (fun y => S.pairs.gradient u y - S.pairs.gradient v y) x =
      S.pairs.forms.gradient (S.pairs.gradient u) x -
        S.pairs.forms.gradient (S.pairs.gradient v) x :=
    PiLp.ext fun i => MetricBundle.deriv_sub ((MetricBundle.isSmooth_gradient hu).isDiffAt x)
      ((MetricBundle.isSmooth_gradient hv).isDiffAt x)
  rw [covariantJet_snd_snd_eq hu, covariantJet_snd_snd_eq hv, h, h']
  beta_reduce
  generalize S.pairs.forms.gradient (S.pairs.gradient u) x = U
  generalize S.pairs.forms.gradient (S.pairs.gradient v) x = U'
  generalize S.pairs.gradient u x = P
  generalize S.pairs.gradient v x = Q
  generalize u x = p
  generalize v x = q
  have h2 : U + jetProduct p P + formProduct (mapForm 4 unitPair) (formProduct unitPair p p) p -
      (U' + jetProduct q Q + formProduct (mapForm 4 unitPair) (formProduct unitPair q q) q) -
        (U - U') = jetProduct p (P - Q) + jetProduct (p - q) Q +
          (formProduct (mapForm 4 unitPair) (formProduct unitPair (p - q) p) p +
            formProduct (mapForm 4 unitPair) (formProduct unitPair q (p - q)) p +
              formProduct (mapForm 4 unitPair) (formProduct unitPair q q) (p - q)) := by
    simp only [map_sub, LinearMap.sub_apply]
    abel
  rw [h2]
  have h3 (a b c : PairSpace) : ‖formProduct (mapForm 4 unitPair) (formProduct unitPair a b) c‖ ≤
      ‖a‖ * ‖b‖ * ‖c‖ := (norm_formProduct_mapForm_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_formProduct_unitPair_le _ _) (norm_nonneg _))
  refine (norm_add_le_of_le (norm_add_le_of_le (norm_jetProduct_le _ _) (norm_jetProduct_le _ _))
    (norm_add₃_le.trans (add_le_add_three (h3 _ _ _) (h3 _ _ _) (h3 _ _ _)))).trans ?_
  nlinarith [mul_nonneg (mul_nonneg (norm_nonneg p) (norm_nonneg q)) (norm_nonneg (p - q))]

private theorem polynomial_le {L p r q s t : ℝ} (hL : 1 ≤ L) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hq : q ≤ r + (2 * L + p) * p)
    (ht : t ≤ s + (3 * ((L + p) * q + p * L) + (2 * L + p) ^ 2 * p)) :
    q ≤ r + 36 * L ^ 2 * (r + p + (p + p ^ 2) * (r + p)) ∧
      t ≤ s + 36 * L ^ 2 * (r + p + (p + p ^ 2) * (r + p)) := by
  set G := r + p + (p + p ^ 2) * (r + p) with hG
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hG' : G = r + p + (p * r + p ^ 2 + p ^ 2 * r + p ^ 3) := by rw [hG]; ring
  have h1 : 0 ≤ p * r := mul_nonneg hp hr
  have h2 : 0 ≤ p ^ 2 := by positivity
  have h3 : 0 ≤ p ^ 2 * r := by positivity
  have h4 : 0 ≤ p ^ 3 := by positivity
  have hG0 : 0 ≤ G := by linarith
  have h (a b : ℝ) (ha : 0 ≤ a) (haG : a ≤ G) (hb : 0 ≤ b) (hbL : b ≤ L ^ 2) : b * a ≤ L ^ 2 * G :=
    mul_le_mul hbL haG ha (sq_nonneg L)
  have hL1 : L ≤ L ^ 2 := by nlinarith
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have i1 := h r L hr (by linarith) hL0 hL1
  have i2 := h p L hp (by linarith) hL0 hL1
  have i3 := h p (L ^ 2) hp (by linarith) (by positivity) le_rfl
  have i4 := h (p ^ 2) L h2 (by linarith) hL0 hL1
  have i5 := h (p * r) 1 h1 (by linarith) zero_le_one hL2
  have i6 := h (p ^ 3) 1 h4 (by linarith) zero_le_one hL2
  have i7 := h (p ^ 2) 1 h2 (by linarith) zero_le_one hL2
  have h0 : 0 ≤ L ^ 2 * G := by positivity
  constructor
  · nlinarith
  · have hq' := mul_le_mul_of_nonneg_left hq (add_nonneg hL0 hp)
    nlinarith

/-- **The derivatives of the difference of two pairs.** -/
theorem norm_gradient_sub_le {L : ℝ} (hL : 1 ≤ L) (hu : S.pairs.IsSmooth u)
    (hv : S.pairs.IsSmooth v) {x : M} (h1 : ‖v x‖ ≤ L) (h2 : ‖S.pairs.gradient v x‖ ≤ L) :
    let r := ‖(S.covariantJet u x).snd.fst - (S.covariantJet v x).snd.fst‖
    let p := ‖u x - v x‖
    ‖S.pairs.gradient (fun y => u y - v y) x‖ ≤
        r + 36 * L ^ 2 * (r + p + (p + p ^ 2) * (r + p)) ∧
      ‖S.pairs.forms.gradient (S.pairs.gradient fun y => u y - v y) x‖ ≤
        ‖(S.covariantJet u x).snd.snd - (S.covariantJet v x).snd.snd‖ +
          36 * L ^ 2 * (r + p + (p + p ^ 2) * (r + p)) := by
  intro r p
  have h3 : ‖u x‖ ≤ L + p := (norm_le_norm_add_norm_sub' _ _).trans (add_le_add h1 le_rfl)
  have hp : 0 ≤ p := norm_nonneg _
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have h4 : ‖u x‖ + ‖v x‖ ≤ 2 * L + p := by linarith
  refine polynomial_le hL hp (norm_nonneg _) ?_ ?_
  · exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add le_rfl
      ((norm_covariantJet_sub_le hu hv x).trans (mul_le_mul_of_nonneg_right h4 hp)))
  · refine (norm_le_norm_add_norm_sub _ _).trans (add_le_add le_rfl
      ((norm_covariantJet_sub_le' hu hv x).trans ?_))
    gcongr

private theorem polynomial_le' {L a b c p q : ℝ} (hL : 1 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    p + (q + (L + a + (L + b)) * p) +
        (3 * ((L + a) * q + p * (L + c)) + (L + a + (L + b)) ^ 2 * p) ≤
      18 * L ^ 2 * (p + q + (a + b + c + a ^ 2 + b ^ 2) * (p + q)) := by
  have h0 : 0 ≤ a + b + c + a ^ 2 + b ^ 2 := by positivity
  have h1 : L ≤ L ^ 2 := by nlinarith
  have h2 : a + b + c + a ^ 2 + b ^ 2 ≤ L ^ 2 * (a + b + c + a ^ 2 + b ^ 2) :=
    le_mul_of_one_le_left h0 (hL.trans h1)
  have h3 : (L + a + (L + b)) ^ 2 ≤ 3 * (4 * L ^ 2 + a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (2 * L - a), sq_nonneg (2 * L - b), sq_nonneg (a - b)]
  have h4 : 1 + (L + a + (L + b)) + 3 * (L + c) + (L + a + (L + b)) ^ 2 ≤
      18 * L ^ 2 * (1 + (a + b + c + a ^ 2 + b ^ 2)) := by
    nlinarith [sq_nonneg a, sq_nonneg b]
  have h5 : 1 + 3 * (L + a) ≤ 18 * L ^ 2 * (1 + (a + b + c + a ^ 2 + b ^ 2)) := by
    nlinarith [sq_nonneg a, sq_nonneg b]
  nlinarith [mul_le_mul_of_nonneg_right h4 hp, mul_le_mul_of_nonneg_right h5 hq]

/-- **The difference of the derivatives of two pairs** for the connections which they give. -/
theorem norm_covariantJet_sub_le_of_le {L a b c : ℝ} (hL : 1 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hu : S.pairs.IsSmooth u) (hv : S.pairs.IsSmooth v) {x : M} (h1 : ‖u x‖ ≤ L + a)
    (h2 : ‖v x‖ ≤ L + b) (h3 : ‖S.pairs.gradient v x‖ ≤ L + c) :
    let g := ‖u x - v x‖ + ‖S.pairs.gradient (fun y => u y - v y) x‖
    ‖S.covariantJet u x - S.covariantJet v x‖ ≤
      ‖S.pairs.forms.gradient (S.pairs.gradient fun y => u y - v y) x‖ +
        18 * L ^ 2 * (g + (a + b + c + a ^ 2 + b ^ 2) * g) := by
  intro g
  have h4 := norm_covariantJet_sub_le hu hv x
  have h5 := norm_covariantJet_sub_le' hu hv x
  have h6 := norm_le_norm_fst_add_norm_snd (S.covariantJet u x - S.covariantJet v x)
  have h7 := norm_le_norm_fst_add_norm_snd (S.covariantJet u x - S.covariantJet v x).snd
  have h8 : ‖(S.covariantJet u x - S.covariantJet v x).snd.fst‖ ≤
      ‖S.pairs.gradient (fun y => u y - v y) x‖ + (L + a + (L + b)) * ‖u x - v x‖ :=
    (norm_le_norm_add_norm_sub' _ _).trans (add_le_add le_rfl (h4.trans
      (mul_le_mul_of_nonneg_right (add_le_add h1 h2) (norm_nonneg _))))
  have h9 : ‖(S.covariantJet u x - S.covariantJet v x).snd.snd‖ ≤
      ‖S.pairs.forms.gradient (S.pairs.gradient fun y => u y - v y) x‖ +
        (3 * ((L + a) * ‖S.pairs.gradient (fun y => u y - v y) x‖ + ‖u x - v x‖ * (L + c)) +
          (L + a + (L + b)) ^ 2 * ‖u x - v x‖) := by
    refine (norm_le_norm_add_norm_sub' _ _).trans (add_le_add le_rfl (h5.trans ?_))
    gcongr
  have h10 := polynomial_le' hL ha hb hc (norm_nonneg (u x - v x))
    (norm_nonneg (S.pairs.gradient (fun y => u y - v y) x))
  have h11 : ‖(S.covariantJet u x - S.covariantJet v x).fst‖ = ‖u x - v x‖ := rfl
  linarith

/-- The derivative of the difference of two pairs for the connection of the first. -/
theorem norm_gradient_charged_le (hu : S.pairs.IsSmooth u) (hv : S.pairs.IsSmooth v) (x : M) :
    ‖(S.charged (MetricBundle.isSmooth_prod.1 hu).1).gradient (fun y => u y - v y) x‖ ≤
      ‖(S.covariantJet u x).snd.fst - (S.covariantJet v x).snd.fst‖ + ‖v x‖ * ‖u x - v x‖ := by
  rw [gradient_charged, chargedGradient_sub (v := v) _ (hu.isDiffAt x) (hv.isDiffAt x),
    covariantJet_snd_fst, covariantJet_snd_fst]
  exact norm_sub_le_of_le le_rfl (norm_formProduct_unitPair_le _ _)

/-- The derivative of the difference of two first derivatives for the connection of the first
pair. -/
theorem norm_forms_gradient_charged_le (hu : S.pairs.IsSmooth u) (hv : S.pairs.IsSmooth v) (x : M) :
    ‖(S.charged (MetricBundle.isSmooth_prod.1 hu).1).forms.gradient
        (fun y => (S.covariantJet u y).snd.fst - (S.covariantJet v y).snd.fst) x‖ ≤
      ‖(S.covariantJet u x).snd.snd - (S.covariantJet v x).snd.snd‖ +
        ‖(S.covariantJet v x).snd.fst‖ * ‖u x - v x‖ := by
  have h := chargedGradient_sub (u := u) (v := v) (mapForm 4 unitPair)
    ((isSmooth_covariantJet_snd_fst hu).isDiffAt x) ((isSmooth_covariantJet_snd_fst hv).isDiffAt x)
  rw [← covariantJet_snd_snd, ← covariantJet_snd_snd] at h
  have h' : (S.charged (MetricBundle.isSmooth_prod.1 hu).1).forms.gradient
      (fun y => (S.covariantJet u y).snd.fst - (S.covariantJet v y).snd.fst) x = _ :=
    (congrFun (forms_gradient_charged S _ _) x).trans h
  rw [h']
  exact norm_sub_le_of_le le_rfl (norm_formProduct_mapForm_le _ _)

end SpincBundle

end FurtherProofs.MonopoleKnot
