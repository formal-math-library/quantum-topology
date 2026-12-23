/-
A tube between two holes: insertions at the copies of a fibre.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckNumber
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.TubeCut
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.TubeCylinder
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.TubeNecks

/-!
# Numbers of a tube

The cylinder over a cut three-manifold with three holes is contained in a twisted space.  If the
numbers with insertions at copies of the fibre grow as fast as possible, so do they in a twisted
space in which a tube joins the first and the last hole, by the law for necks around surfaces.  This
space contains the cylinder over the closed three-manifold with one hole.

## Main results

* `FurtherProofs.PropertyP.IsSpectrum.exists_rate`: growth and the rates of largest value.
* `FurtherProofs.PropertyP.IsSpectrum.exists_growth`: the numbers after the tube is attached.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate Polynomial
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- The linear form of a sequence of sums is a product. -/
theorem sequenceForm_add (u : ℕ → ℂ) (p q : ℂ[X]) :
    sequenceForm (fun i => sequenceForm (fun j => u (i + j)) q) p = sequenceForm u (p * q) := by
  have h1 : ∀ (u : ℕ → ℂ) (i : ℕ) (z : ℂ), sequenceForm u (Polynomial.monomial i z) = z * u i :=
    fun u i z => by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul', map_smul, sequenceForm_X_pow,
        smul_eq_mul]
  induction p using Polynomial.induction_on' with
  | add p p' hp hp' => rw [map_add, add_mul, map_add, hp, hp']
  | monomial i z =>
    rw [h1]
    induction q using Polynomial.induction_on' with
    | add q q' hq hq' => rw [map_add, mul_add, mul_add, map_add, hq, hq']
    | monomial j w => rw [h1, Polynomial.monomial_mul_monomial, h1, mul_assoc]

/-- The contribution of an eigenvalue does not change if it is taken twice. -/
theorem map_basis_mul_basis {S : Finset ℂ} (φ : ℂ[X] →ₗ[ℂ] ℂ)
    (hφ : ∀ p, φ ((∏ r ∈ S, (Polynomial.X - Polynomial.C r)) * p) = 0) {l : ℂ} (hl : l ∈ S) :
    φ (Lagrange.basis S id l * Lagrange.basis S id l) = φ (Lagrange.basis S id l) := by
  rw [map_eq_sum φ hφ, Finset.sum_eq_single l]
  · have h1 := Lagrange.eval_basis_self (s := S) (v := (id : ℂ → ℂ))
      (Function.injective_id.injOn) hl
    rw [id_eq] at h1
    rw [Polynomial.eval_mul, h1, one_mul, one_mul]
  · intro b hb hbl
    have h1 := Lagrange.eval_basis_of_ne (s := S) (v := (id : ℂ → ℂ)) hbl.symm hb
    rw [id_eq] at h1
    rw [Polynomial.eval_mul, h1, zero_mul, zero_mul]
  · exact fun h => absurd hl h

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {a b E : N → ℂ} {r δ : ℝ}
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {v : N → ℍ[ℝ]}
  (H : IsStack a b [(0, E)])
  {e : Fin 4 → (p : Circle × N) → TangentSpace ((𝓡 1).prod (𝓡 3)) p}
  (he : IsLocalFrameOn ((𝓡 1).prod (𝓡 3)) (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3))
    ∞ e univ)
  {K : SurfaceNeck} {J : K × ℝ → N} (hJ : IsCollar E J r) (hr : r ≤ Real.pi)
  (hδ : δ ∈ Ioo 0 1) (hδr : 3 * δ < r)
  {c : K.piece → (isLabelling_tube H δ).piece finrank_tube he} (hc : Piece.IsPart c)
  (hcb : ∀ x, (isLabelling_tube H δ).base finrank_tube he (c x) =
    (Circle.exp (Complex.arg (-K.plane x)),
      J ((K.base x).2, -(2 * δ + δ / 4 * Real.log ‖K.plane x‖))))
  (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
  {m : (H.cylinder hf).piece → (isLabelling_tube H δ).piece finrank_tube he}
  (hm : Piece.IsPart m) (hmb : ∀ x, δ / 2 ≤ ‖timeAngle E ((H.cylinder hf).base x)‖ →
    (isLabelling_tube H δ).base finrank_tube he (m x) =
      (Circle.exp ((H.cylinder hf).base x).1, ((H.cylinder hf).base x).2))

include hJ hr hδ hδr hcb hmb

include hc in
/-- The neck in the middle of the tube contains the fibres at the time zero. -/
theorem exists_neck_eq {x' : (H.cylinder hf).piece} (hx' : ((H.cylinder hf).base x').1 = 0)
    (hx : |Complex.arg (E ((H.cylinder hf).base x').2 * Complex.exp (2 * δ * Complex.I))| < δ / 4) :
    ∃ x, |Complex.arg (-K.plane x)| < 1 ∧ c x = m x' := by
  have hE := H.isCircleMap
  obtain ⟨⟨t, y⟩, hp⟩ : ∃ p : ℝ × N, (H.cylinder hf).base x' = p := ⟨_, rfl⟩
  rw [hp] at hx' hx
  obtain rfl : t = 0 := hx'
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = Complex.arg (shiftAngle E δ y) := ⟨_, rfl⟩
  have h1 : |θ| < δ / 4 := hθ ▸ hx
  have h2 := abs_lt.1 h1
  obtain ⟨s, hs⟩ := (hJ.shift hE hr hδ.1 (by linarith [hδ.1])).exists_eq y (by
    rw [← hθ]
    linarith [hδ.1])
  rw [← hθ] at hs
  have hs' : J (s, θ - 2 * δ) = y := hs
  have hd : θ / (δ / 4) ∈ Ioo (-1) 1 := by
    have := hδ.1
    constructor
    · rw [lt_div_iff₀ (by linarith)]
      linarith
    · rw [div_lt_iff₀ (by linarith)]
      linarith
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = -(Real.exp (-(θ / (δ / 4))) : ℝ) := ⟨_, rfl⟩
  have h3 : ‖z‖ = Real.exp (-(θ / (δ / 4))) := by
    rw [hz, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h4 : Complex.arg (-z) = 0 := by
    rw [hz, neg_neg, Complex.arg_ofReal_of_nonneg (Real.exp_pos _).le]
  obtain ⟨x, hx⟩ := SurfaceNeck.range_base.symm.subset (show ((z, s) : ℂ × K) ∈ K.region from
    ⟨h3 ▸ Real.exp_lt_exp.2 (by linarith [hd.2]), h3 ▸ Real.exp_lt_exp.2 (by linarith [hd.1])⟩)
  have hxz : K.plane x = z := by rw [SurfaceNeck.plane, hx]
  have h5 : Complex.arg (E y) = θ - 2 * δ := by
    rw [← hs']
    exact hJ.arg_apply hr s ⟨by linarith [hδ.1], by linarith [hδ.1]⟩
  have h6 : (isLabelling_tube H δ).base finrank_tube he (c x) =
      (isLabelling_tube H δ).base finrank_tube he (m x') := by
    rw [hcb, hxz, h4, h3, Real.log_exp, hx, hmb, hp]
    · refine Prod.ext rfl (Eq.trans (congrArg (fun t => J (s, t)) ?_) hs')
      have := hδ.1.ne'
      field_simp
      ring
    · rw [hp]
      refine le_trans ?_ (Complex.abs_im_le_norm _)
      refine le_of_le_of_eq ?_ (congrArg abs (timeAngle_im (E := E) (0, y)).symm)
      show δ / 2 ≤ |Complex.arg (E y)|
      rw [h5, abs_of_neg (by linarith [hδ.1])]
      linarith [hδ.1]
  obtain ⟨g, hg⟩ := IsLabelling.base_eq_iff.1 h6
  refine ⟨g • x, ?_, (hc.map_smul g x).trans hg⟩
  rw [SurfaceNeck.plane, SurfaceNeck.base_smul, hx, h4, abs_zero]
  exact one_pos

include hm in
/-- The cylinder contains the part of the neck in the middle of the tube at the times of the
cylinder. -/
theorem exists_cylinder_eq {x : K.piece} (hx : |Complex.arg (-K.plane x)| < 1) :
    ∃ x', m x' = c x ∧ ((H.cylinder hf).base x').1 = Complex.arg (-K.plane x) ∧
      E ((H.cylinder hf).base x').2 =
        Complex.exp (-(2 * δ + δ / 4 * Real.log ‖K.plane x‖) * Complex.I) := by
  have hE := H.isCircleMap
  obtain ⟨t, ht⟩ : ∃ t, t = -(2 * δ + δ / 4 * Real.log ‖K.plane x‖) := ⟨_, rfl⟩
  have h1 : Real.log ‖K.plane x‖ ∈ Ioo (-1) 1 := by
    have h1 := SurfaceNeck.base_mem x
    have h2 := norm_pos_iff.2 (SurfaceNeck.plane_ne_zero x)
    exact ⟨(Real.lt_log_iff_exp_lt h2).2 h1.1, (Real.log_lt_iff_lt_exp h2).2 h1.2⟩
  have h2 : t ∈ Ioo (-(9 * δ / 4)) (-(7 * δ / 4)) := by
    rw [ht]
    exact ⟨by nlinarith [h1.2, hδ.1], by nlinarith [h1.1, hδ.1]⟩
  have h3 : E (J ((K.base x).2, t)) = Complex.exp (t * Complex.I) :=
    hJ.apply_eq _ _ ⟨by linarith [h2.1, hδ.1], by linarith [h2.2, hδ.1, hJ.pos]⟩
  obtain ⟨x', hx'⟩ := HoledCylinder.range_base.symm.subset
    (show ((Complex.arg (-K.plane x), J ((K.base x).2, t)) : ℝ × N) ∈ (H.cylinder hf).part from by
      refine ⟨⟨abs_lt.1 hx, trivial⟩, fun h4 => ?_⟩
      have h5 := congrArg Complex.im ((stackHole_singleton (E := E) _).symm.trans h4)
      have h6 := Real.sin_neg_of_neg_of_neg_pi_lt (x := t) (by linarith [h2.2, hδ.1])
        (by linarith [h2.1, hδ.1])
      rw [h3, im_holeFunction_exp, Complex.zero_im] at h5
      nlinarith [(abs_lt.1 hx).1])
  have h4 : (isLabelling_tube H δ).base finrank_tube he (m x') =
      (isLabelling_tube H δ).base finrank_tube he (c x) := by
    rw [hmb, hx', hcb, ht]
    · rfl
    · rw [hx']
      refine le_trans ?_ (Complex.abs_im_le_norm _)
      refine le_of_le_of_eq ?_ (congrArg abs (timeAngle_im (E := E) (_, J ((K.base x).2, t))).symm)
      show δ / 2 ≤ |Complex.arg (E (J ((K.base x).2, t)))|
      rw [hJ.arg_apply hr _ ⟨by linarith [h2.1, hδ.1], by linarith [h2.2, hδ.1, hJ.pos]⟩,
        abs_of_neg (by linarith [h2.2, hδ.1])]
      linarith [h2.2, hδ.1]
  obtain ⟨g, hg⟩ := IsLabelling.base_eq_iff.1 h4
  refine ⟨g • x', (hm.map_smul g x').trans hg, ?_, ?_⟩
  · rw [HoledCylinder.base_smul, hx']
  · rw [HoledCylinder.base_smul, hx']
    refine h3.trans ?_
    rw [ht]
    push_cast
    rfl

omit hJ hr hδ hδr hcb hmb

variable {n : Counting} {α : ℝ} {σ : ℤ → Finset ℂ}

/-- **An exponential of the largest rate** contributes if the numbers grow. -/
theorem IsSpectrum.exists_rate (hσ : IsSpectrum n α σ) (hα : 0 < α) {K : SurfaceNeck}
    (hK : 0 < K.complexity) {X : TwistedSpace} {k : K.piece → X.toPiece} (hk : K.IsIn X k)
    (hX : X.IsConnected) {l : List (Place X.toPiece)} (hl : IsSeparated l)
    (hlk : ∀ p ∈ l, Disjoint p.zeros (range k)) {u : ℕ → ℂ}
    (hu : ∀ m, u m = n X (K.places hk.isPart m ++ l)) :
    HasGrowth (α * K.complexity / 2) u ↔ ∃ r ∈ σ K.complexity, ‖r‖ = α * K.complexity / 2 ∧
      sequenceForm u (Lagrange.basis (σ K.complexity) id r) ≠ 0 := by
  obtain rfl : u = fun m => (n X (K.places hk.isPart m ++ l) : ℂ) := funext hu
  have h1 := hasGrowth_iff (sequenceForm fun m => (n X (K.places hk.isPart m ++ l) : ℂ))
    (hσ.bound hk.isPart K.isStableFrame.contMDiff_normalField K.isStableFrame.normal_mul_self
      hk.carriesField hX hl hlk) (r := α * K.complexity / 2) (by positivity)
  simp only [sequenceForm_X_pow] at h1
  rw [h1]
  exact exists_congr fun r => and_congr_right fun hr => and_congr_left fun _ =>
    ⟨fun h => le_antisymm (hσ.norm_le _ r hr) h, fun h => h.ge⟩

/-- **The tube**: if the numbers of the cut cylinder grow, those of the cylinder with one hole do
so. -/
theorem IsSpectrum.exists_growth (hn : IsInvariant n) (hσ : IsSpectrum n α σ) (hα : 0 < α)
    (H : IsStack a b [(0, E)]) (hN : IsPreconnected {y | shiftAngle E δ y ≠ 1}) {K : SurfaceNeck}
    {J : K × ℝ → N} (hJ : IsCollar E J r)
    (hr : r ≤ Real.pi) (h : IsProductCollar J r K.normal K.tangent f v a b)
    (ha : ∀ s, a (J (s, 0)) = K.left s) (hb : ∀ s, b (J (s, 0)) = K.right s)
    (hK : 0 < K.complexity) (hδ : δ ∈ Ioo 0 1) (hδr : 3 * δ < r) (hδ' : δ ∈ Ioo 0 Real.pi)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    (hvs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v) (hv : ∀ y, v y * v y = -1) {X : TwistedSpace}
    (hX : X.IsConnected) {j : (H.cutCylinder hf δ).piece → X.toPiece}
    (hj : (H.cutCylinder hf δ).IsIn (fun p => v p.proj) X j) {l : List (Place X.toPiece)}
    (hl : IsSeparated l) (hlj : ∀ p ∈ l, Disjoint p.zeros (range j))
    (hg : HasGrowth (α * K.complexity / 2) fun k => n X ((List.range k).map (fun i =>
      (H.cutPlace hf δ (t := slotTime i - 1) ⟨by linarith [(slotTime_mem i).1],
        by linarith [(slotTime_mem i).2]⟩ hδ').map hj.isPart) ++ l)) :
    ∃ (Y : TwistedSpace) (j' : (H.cylinder hf).piece → Y.toPiece)
      (hj' : (H.cylinder hf).IsIn v Y j') (l' : List (Place Y.toPiece)), Y.IsConnected ∧
        IsSeparated l' ∧ (∀ p ∈ l', Disjoint p.zeros (range j')) ∧
          HasGrowth (α * K.complexity / 2) fun k =>
            H.number hf n hj' l' (List.replicate k ⟨E, (H.hole _ List.mem_cons_self).2⟩) := by
  have hE := H.isCircleMap
  obtain ⟨e, he, hev⟩ := exists_circleFrame hf hvs hv
  obtain ⟨c, hcb, hc, hcv⟩ := exists_outerNeck H he hev hJ h ha hb hδ hδr
  obtain ⟨c', hcb', hc', hcv'⟩ := exists_innerNeck H he hev hJ h ha hb hδ hδr
  obtain ⟨i, hib, hia, hi, hiv⟩ := exists_cylinderMap H he hev hJ hr h hδ hδr hf hvs hv
  obtain ⟨k, k', m, ⟨hk, hkv⟩, ⟨hk', hkv'⟩, ⟨hm, hmv⟩, hkp, hkp', hks, hks', hmk, hkm⟩ :=
    exists_crossing H he hJ hr hδ hδr hc hcb h ha hb hf hvs hv hev hcv
  have hjk : K.IsIn X (j ∘ k) := ⟨hj.isPart.comp hk, hj.carriesField.comp hkv hj.isPart hk⟩
  have hjk' : K.IsIn X (j ∘ k') := ⟨hj.isPart.comp hk', hj.carriesField.comp hkv' hj.isPart hk'⟩
  have hjm : Piece.IsPart (j ∘ m) := hj.isPart.comp hm
  -- the numbers with copies in the two necks
  obtain ⟨u, hu⟩ : ∃ u : ℕ → ℂ, u = fun k => (n X ((List.range k).map (fun i =>
      (H.cutPlace hf δ (t := slotTime i - 1) ⟨by linarith [(slotTime_mem i).1],
        by linarith [(slotTime_mem i).2]⟩ hδ').map hj.isPart) ++ l) : ℂ) := ⟨_, rfl⟩
  have hnum : ∀ p q, (n X (K.places hjk.isPart p ++ (K.places hjk'.isPart q ++ l)) : ℂ) =
      u (p + q) := fun p q => by
    rw [hu, H.number_necks hf hn hδ' hX hj.isPart hl hlj (r := δ / 32) (by linarith [hδ.1])
      (by nlinarith [Real.exp_one_lt_d9, hδ.1]) hjk.isPart hjk'.isPart hkp hkp' hks hks' p q]
  have hlk : ∀ p ∈ l, Disjoint p.zeros (range (j ∘ k)) := fun p hp =>
    (hlj p hp).mono_right (range_comp_subset_range _ _)
  have hu0 : ∀ m, u m = n X (K.places hjk.isPart m ++ l) := fun m => by
    simpa [SurfaceNeck.places, Slab.places] using (hnum m 0).symm
  obtain ⟨ρ, hρ, hρn, hρu⟩ := (hσ.exists_rate hα hK hjk hX hl hlk hu0).1 (hu ▸ hg)
  have hbnd : ∀ p, sequenceForm u ((∏ r ∈ σ K.complexity, (Polynomial.X - Polynomial.C r)) * p) =
      0 := fun p => (funext hu0 : u = _) ▸ hσ.bound hjk.isPart K.isStableFrame.contMDiff_normalField
    K.isStableFrame.normal_mul_self hjk.carriesField hX hl hlk p
  have hW : (K.cut hc).IsConnected := by
    let s : K := Classical.arbitrary K
    have h1 := (hJ.shift hE hr hδ.1 (by linarith [hδ.1])).arg_apply (by linarith [hδ.1]) s (t := δ)
      ⟨by linarith [hδ.1], by linarith [hδ.1]⟩
    have h2 := hJ.arg_apply hr s (t := δ - 2 * δ) ⟨by linarith [hδ.1], by linarith [hδ.1]⟩
    refine IsLabelling.isConnected_restrict (isPreconnected_tubeSides hE hδ hN
      ⟨J (s, δ - 2 * δ), fun h => ?_, fun h => ?_⟩) (K.outside hc) (K.smul_mem_outside hc)
        inf_le_left fun x => (mem_outside_iff H he hJ hr hδ hδr hc hcb x).trans
          ⟨fun h => ⟨IsLabelling.base_mem x, h⟩, And.right⟩
    · rw [shiftCollar, h, Complex.arg_one] at h1
      exact hδ.1.ne h1
    · rw [h, Complex.arg_one] at h2
      linarith [hδ.1]
  have hcc : Disjoint (range c) (range c') := by
    rw [disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have h1 := congrArg (fun p => Complex.arg (E p.2))
      ((hcb' y).symm.trans ((congrArg _ hy).trans (hcb x)))
    have h2 := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt (SurfaceNeck.norm_plane_mem y).2)
    obtain ⟨h3, h3'⟩ := SurfaceNeck.log_norm_plane_mem x
    have h4 := hδ.1
    rw [hJ.arg_apply hr _ ⟨by nlinarith, by nlinarith⟩,
      hJ.arg_apply hr _ ⟨by nlinarith, by nlinarith⟩] at h1
    nlinarith
  have hkk : Disjoint (range (j ∘ k)) (range (j ∘ k')) := by
    rw [disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    have h1 := congrArg (H.cutPlane hf δ) (hj.isPart.injective hy)
    rw [hkp, hkp'] at h1
    have h2 := abs_le.1 (Complex.abs_re_le_norm ((δ / 32 : ℝ) / conj (K.plane x)))
    have h3 := abs_le.1 (Complex.abs_re_le_norm ((δ / 32 : ℝ) * conj (K.plane y)))
    have h4 := hδ.1
    have h5 := SurfaceNeck.norm_plane_mem x
    have h6 := SurfaceNeck.norm_plane_mem y
    rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h2
    rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h3
    have h7 : δ / 32 / ‖K.plane x‖ < 1 := by
      rw [div_lt_one (by linarith [h5.1])]
      linarith [h5.1, hδ.2]
    have h8 : δ / 32 * ‖K.plane y‖ < 1 := by nlinarith [h6.2, hδ.2]
    have h9 := congrArg Complex.re h1
    rw [Complex.add_re, Complex.sub_re (-(2 * δ) : ℂ), show (2 * Real.pi - 2 * δ : ℂ).re =
      2 * Real.pi - 2 * δ by simp, show (-(2 * δ) : ℂ).re = -(2 * δ) by simp] at h9
    linarith [Real.two_le_pi]
  obtain ⟨Y, s, k₁, hk₁, l₁, hY, hl₁, hls, hs, hsv, hks₁, hρ₁⟩ := hσ.cross hjk hjk' (l := l)
    (r := ρ) (w := fun x => v ((isLabelling_tube H δ).base finrank_tube he x).2) hc hc'
    (m := j ∘ m) hX hW hl hK hρ hρn (by
      simp only [hnum, sequenceForm_add]
      rwa [map_basis_mul_basis _ hbnd hρ]) hkk (fun p hp => (hlj p hp).mono_right
        (union_subset (union_subset (range_comp_subset_range _ _) (range_comp_subset_range _ _))
          (range_comp_subset_range _ _))) hcc hjm (hj.carriesField.comp hmv hj.isPart hm) hcv hcv'
    (fun x hx => ⟨fun h1 => congrArg j ((hmk x hx).1 h1), fun h1 => congrArg j ((hmk x hx).2 h1)⟩)
    fun x => ⟨fun h1 ⟨y, hy⟩ => (hkm x).1 h1 ⟨y, hj.isPart.injective hy⟩, fun h1 ⟨y, hy⟩ =>
      (hkm x).2 h1 ⟨y, hj.isPart.injective hy⟩⟩
  have hic : ∀ x, i x ∈ K.outside hc' := by
    rintro x ⟨y, hy, hyx⟩
    have h1 := hia x
    rw [← hyx, hcb'] at h1
    have h2 := SurfaceNeck.norm_plane_mem y
    have h3 := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt h2.2)
    have h4 := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h2.2)
    have h5 : timeAngle E (Complex.arg (Circle.exp (δ / 8 * (K.plane y).re)),
        J ((K.base y).2, δ / 8 * (K.plane y).im)) = (δ / 8 : ℝ) * K.plane y := by
      refine Complex.ext ?_ ?_
      · rw [timeAngle_re, Complex.re_ofReal_mul]
        exact Circle.arg_exp (by nlinarith [hδ.1, hδ.2, Real.two_le_pi])
          (by nlinarith [hδ.1, hδ.2, Real.two_le_pi])
      · rw [timeAngle_im, Complex.im_ofReal_mul]
        exact hJ.arg_apply hr _ ⟨by nlinarith [hδ.1], by nlinarith [hδ.1]⟩
    rw [h5, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hδ.1]),
      show ‖K.plane y‖ = 1 from hy, mul_one] at h1
    exact h1.false
  obtain ⟨hi', hiv'⟩ := hi.codRestrict hiv (K.outside hc') (K.smul_mem_outside hc') hic
  have hj' : (H.cylinder hf).IsIn v Y (s ∘ fun x => (⟨i x, hic x⟩ : K.outside hc')) :=
    ⟨hs.comp hi', hsv.comp hiv' hs hi'⟩
  have hlj' : ∀ p ∈ l₁, Disjoint p.zeros (range (s ∘ fun x => (⟨i x, hic x⟩ : K.outside hc'))) :=
    fun p hp => (hls p hp).mono_right (range_comp_subset_range _ _)
  have hco : ∀ x, c x ∈ K.outside hc' := fun x ⟨y, _, hyx⟩ =>
    disjoint_left.1 hcc ⟨x, rfl⟩ ⟨y, hyx⟩
  have hmove := H.number_replicate_eq hn hf hY hj' hl₁ hlj' hk₁.isPart (δ := δ) (d := δ / 4)
    (by linarith [hδ.1]) (by linarith [hδ.1]) (by linarith) (fun x hx => ?_) (fun x' hx' hx => ?_)
  · refine ⟨Y, _, hj', l₁, hY, hl₁, hlj', (hσ.exists_rate hα hK hk₁ hY hl₁ (fun p hp =>
      (hls p hp).mono_right ?_) fun m => ?_).2 ⟨ρ, hρ, hρn, ?_⟩⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, (hks₁ x (hco x)).symm⟩
    · rw [hmove]
    · simpa only [hmove] using hρ₁
  · obtain ⟨x', h1, h2, h3⟩ := exists_cylinder_eq H he hJ hr hδ hδr hcb hf hi hib hx
    refine ⟨x', ?_, h2, ?_⟩
    · rw [hks₁ x (hco x)]
      exact congrArg s (Subtype.ext h1)
    · rw [h3]
      push_cast
      rfl
  · obtain ⟨x, h1, h2⟩ := exists_neck_eq H he hJ hr hδ hδr hc hcb hf hib hx' hx
    refine ⟨x, h1, ?_⟩
    rw [hks₁ x (hco x)]
    exact congrArg s (Subtype.ext h2)

end FurtherProofs.PropertyP
