/-
A map to the circle is fibred if the angle of the double of the complement of its fibre is.
-/
import Canon.Bridge.Proofs.Export.Skein.ClosedSurfaceType
import Canon.Lemmas.CircleFibration.NormLowerBound
import Canon.Lemmas.CircleFibration.WindingClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Fibred.Proofs.DoubleBand
import Canon.Lemmas.FurtherProofs.PropertyP.Double.Connected
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.LoopClasses
import Canon.Manifold3.ThurstonNorm.Proofs.BandBundle

/-!
# From a fibred double back to the manifold

The double of the complement of a fibre carries an angle.  If it is fibred, then half of the double
is a product from one seam to the other.  Folded onto the manifold this is a product structure of
the complement of a collar of the fibre, so the manifold fibres over the circle with this fibre.

## Main results

* `Topology.CircleBundle.chiMinusOfType_le_thurstonNormOfHom`
* `FurtherProofs.PropertyP.IsCollar.exists_homeomorph_prod`
* `FurtherProofs.PropertyP.IsFold.exists_band_prod`
* `FurtherProofs.InstantonKnot.isFibredMap_of_double`
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff ComplexConjugate

/-- The norm of the class of a bundle with a connected fibre is at least the complexity of the
fibre. -/
theorem Topology.CircleBundle.chiMinusOfType_le_thurstonNormOfHom {M : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {x₀ : M}
    {φ : FundamentalGroup M x₀ →* Multiplicative ℤ} {f : C(M, Circle)}
    (hf : ∀ b : Circle, ∃ e : Bundle.Trivialization (f ⁻¹' {b}) f, b ∈ e.baseSet)
    (hφ : ∀ γ, Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ) {g n : ℕ}
    (h : Surface.IsOfType ↥(f ⁻¹' {f x₀}) g n 0) :
    (Surface.chiMinusOfType g n : ℕ∞) ≤ Manifold3.thurstonNormOfHom φ := by
  have := h.connectedSpace
  have huniv : ∀ y : ↥(f ⁻¹' {f x₀}), connectedComponent y = univ := fun y =>
    PreconnectedSpace.connectedComponent_eq_univ y
  refine le_iInf fun S => le_iInf fun c => le_iInf fun hS => le_iInf fun hc => ?_
  have h1 := mul_chiMinusOfType_le_of_isDualSurface x₀ φ f hf hφ (d := 1) (g := g) (n := n)
    (Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨ConnectedComponents.mk ⟨x₀, rfl⟩⟩⟩)
    (fun y => huniv y ▸ isOpen_univ) (fun y z => ⟨.refl _, huniv z ▸ mem_univ _⟩)
    (by rwa [(isConnected_iff_connectedSpace.2 this).isPreconnected.connectedComponentIn rfl]) hS hc
  rw [one_mul] at h1
  exact_mod_cast h1

/-- The fibres of a map that is a product over a set. -/
private def fibreHomeomorph {X B S : Type*} [TopologicalSpace X] [TopologicalSpace B]
    [TopologicalSpace S] {p : X → B} {U : Set B} (e : ↥(p ⁻¹' U) ≃ₜ ↥U × S)
    (he : ∀ x, ((e x).1 : B) = p x) {z : B} (hz : z ∈ U) : S ≃ₜ ↥(p ⁻¹' {z}) where
  toFun s := ⟨e.symm (⟨z, hz⟩, s), (he _).symm.trans (by rw [e.apply_symm_apply])⟩
  invFun x := (e ⟨x, preimage_mono (singleton_subset_iff.2 hz) x.2⟩).2
  left_inv s := by simp
  right_inv x := Subtype.ext <| by
    let y : ↥(p ⁻¹' U) := ⟨x, preimage_mono (singleton_subset_iff.2 hz) x.2⟩
    have h : ((⟨z, hz⟩, (e y).2) : ↥U × S) = e y :=
      Prod.ext (Subtype.ext ((show p x = z from x.2).symm.trans (he y).symm)) rfl
    exact (congrArg Subtype.val ((congrArg e.symm h).trans (e.symm_apply_apply y)) :)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {E : N → ℂ} {J : S × ℝ → N} {ρ r : ℝ}

/-- A collar makes a map a product over an arc. -/
theorem IsCollar.exists_homeomorph_prod [Nonempty S] (hJ : IsCollar E J ρ) (hρ : ρ < Real.pi)
    (hE : IsCircleMap E) :
    ∃ h : ↥(hE.inCircle ⁻¹' {z | |arg (z : ℂ)| < ρ}) ≃ₜ ↥{z : Circle | |arg (z : ℂ)| < ρ} × S,
      ∀ x, ((h x).1 : Circle) = hE.inCircle x := by
  let Φ := Manifold.OverHalfSpace.diffeomorph 3 N ∞
  obtain ⟨q, hqJ, hq⟩ := hJ.exists_projection hρ.le
  have hmem : ∀ p : ↥{z : Circle | |arg (z : ℂ)| < ρ} × S,
      E (J (p.2, arg (p.1 : ℂ))) = ((p.1 : Circle) : ℂ) := fun p => by
    rw [hJ.apply_eq _ _ (abs_lt.1 p.1.2)]
    have h := norm_mul_exp_arg_mul_I ((p.1 : Circle) : ℂ)
    rwa [Circle.norm_coe, ofReal_one, one_mul] at h
  refine ⟨{ toFun := fun x => (⟨hE.inCircle x, x.2⟩, q (Φ.symm x))
            invFun := fun p => ⟨Φ (J (p.2, arg (p.1 : ℂ))), ?_⟩
            left_inv := fun x => Subtype.ext ?_
            right_inv := fun p => ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun _ => rfl⟩
  · show |arg (hE.inCircle (Φ (J (p.2, arg (p.1 : ℂ)))) : ℂ)| < ρ
    rw [hE.coe_inCircle_apply, hmem]
    exact p.1.2
  · exact (congrArg Φ (hq (Φ.symm x) x.2).1).trans (Φ.apply_symm_apply x.1)
  · refine Prod.ext (Subtype.ext (Circle.ext ((hE.coe_inCircle_apply _).trans (hmem p)))) ?_
    exact (congrArg q (Φ.symm_apply_apply _)).trans (hqJ _ _ (abs_lt.1 p.1.2))
  · refine ((hE.inCircle.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_iff_continuousAt.2 fun x => ?_)
    exact ContinuousAt.comp (g := q) (f := fun x : ↥(hE.inCircle ⁻¹' _) => Φ.symm x)
      (hq (Φ.symm x) x.2).2.continuousAt (by fun_prop)
  · refine (Φ.continuous.comp (hJ.contMDiff.continuous.comp (continuous_snd.prodMk
      (continuous_iff_continuousAt.2 fun p => ?_)))).subtype_mk _
    refine (continuousAt_arg (mem_slitPlane_iff_arg.2 ⟨fun h => ?_, Circle.coe_ne_zero _⟩)).comp
      (f := fun p : ↥{z : Circle | |arg (z : ℂ)| < ρ} × S => ((p.1 : Circle) : ℂ)) (by fun_prop)
    have h1 : |arg ((p.1 : Circle) : ℂ)| < ρ := p.1.2
    rw [h, abs_of_pos Real.pi_pos] at h1
    exact h1.not_gt hρ

/-- **The complement of a fibre is a product if half of its double is.** -/
theorem IsFold.exists_band_prod [T2Space N] [CompactSpace N] (H : IsFold 3 E r)
    (hE : IsCircleMap E) {P : C({y : H.Double | H.angle y = -I} × unitInterval, H.Double)}
    (hP : Injective P) (hPr : range P = {y | 0 ≤ H.height y}) (hP0 : ∀ y, P (y, 0) = y)
    (hP1 : range (fun y => P (y, 1)) = {y | H.angle y = I}) {a b : ℝ}
    (ha : Real.pi * (1 - 2 * a) = r) (hb : Real.pi * (2 * b - 1) = r) :
    ∃ Q : C(↥(hE.inCircle ⁻¹' {Circle.exp (2 * Real.pi * a)}) × unitInterval,
        Manifold.OverHalfSpace 3 N), Injective Q ∧
      range Q = hE.inCircle ⁻¹' ((fun t : ℝ => Circle.exp (2 * Real.pi * t)) '' Icc a b) ∧
      (∀ x, Q (x, 0) = x) ∧
      range (fun x => Q (x, 1)) = hE.inCircle ⁻¹' {Circle.exp (2 * Real.pi * b)} := by
  have hπ := Real.pi_pos
  have hr := H.mem_Ioo
  let Φ := Manifold.OverHalfSpace.diffeomorph 3 N ∞
  have hab : a + b = 1 := mul_left_cancel₀ hπ.ne' (by linarith)
  have hab' : Real.pi * (b - a) = r := by linarith
  -- the ends of the arc
  have hexp : ∀ t : ℝ, ((Circle.exp (Real.pi + t) : Circle) : ℂ) = -exp (t * I) := fun t => by
    rw [Circle.coe_exp, ofReal_add, add_mul, exp_add, exp_pi_mul_I, neg_one_mul]
  have ha' : ((Circle.exp (2 * Real.pi * a) : Circle) : ℂ) = -exp ((-r : ℝ) * I) := by
    rw [← hexp, show Real.pi + -r = 2 * Real.pi * a by linarith]
  have hb' : ((Circle.exp (2 * Real.pi * b) : Circle) : ℂ) = -exp (r * I) := by
    rw [← hexp, show Real.pi + r = 2 * Real.pi * b by linarith]
  have harc : ∀ x, hE.inCircle (Φ x) ∈ (fun t : ℝ => Circle.exp (2 * Real.pi * t)) '' Icc a b ↔
      |arg (-E x)| ≤ r := fun x => by
    rw [Circle.mem_image_exp_Icc_iff (by nlinarith [hr.2]), hab, hab', mul_one, Circle.coe_div,
      hE.coe_inCircle_apply, Circle.coe_exp, exp_pi_mul_I, div_neg, div_one]
  -- the seams lie over the ends
  have hang : ∀ σ : ℝ, σ ^ 2 = 1 → ∀ y, H.angle y = σ * I ↔
      E (H.proj y) = -exp ((σ * r : ℝ) * I) := fun σ hσ y => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [H.apply_proj, h]
      simp [mul_comm]
    · have h1 : |σ * r| < Real.pi := by
        rw [abs_mul, (abs_eq zero_le_one).2 (sq_eq_one_iff.1 hσ), one_mul, abs_of_pos hr.1]
        exact hr.2
      have h2 : (H.angle y).im = σ := by
        refine (congrArg (· / r) ?_).trans (mul_div_cancel_right₀ σ hr.1.ne')
        rw [h, IsFold.arg_neg_neg_exp h1]
      have h3 : (H.angle y).re ^ 2 + σ ^ 2 = 1 := by
        rw [← h2, ← one_pow (M := ℝ) 2, ← H.norm_angle y, ← normSq_eq_norm_sq, normSq_apply]
        ring
      refine Complex.ext ?_ ?_
      · simpa using (pow_eq_zero_iff two_ne_zero).1 (show (H.angle y).re ^ 2 = 0 by linarith)
      · simpa using h2
  have hpt : ∀ x, |arg (-E x)| ≤ r → ∃ y, 0 ≤ H.height y ∧ H.proj y = x := fun x hx =>
    ⟨H.pointOf x (√(r ^ 2 - arg (-E x) ^ 2)) (by
      rw [Real.sq_sqrt (sub_nonneg.2 (sq_le_sq' (abs_le.1 hx).1 (abs_le.1 hx).2)), sub_add_cancel]),
      Real.sqrt_nonneg _, rfl⟩
  have hlow : ∀ y, H.angle y = -I ↔ hE.inCircle (Φ (H.proj y)) = Circle.exp (2 * Real.pi * a) :=
    fun y => by
    rw [Circle.ext_iff, hE.coe_inCircle_apply, ha']
    simpa using hang (-1) (by norm_num) y
  have hup : ∀ y, H.angle y = I ↔ hE.inCircle (Φ (H.proj y)) = Circle.exp (2 * Real.pi * b) :=
    fun y => by
    rw [Circle.ext_iff, hE.coe_inCircle_apply, hb']
    simpa using hang 1 (by norm_num) y
  -- the lower seam is the lower end
  let κ : {y : H.Double | H.angle y = -I} → ↥(hE.inCircle ⁻¹' {Circle.exp (2 * Real.pi * a)}) :=
    fun y => ⟨Φ (H.proj y), (hlow y).1 y.2⟩
  have hext : ∀ {y y'}, 0 ≤ H.height y → 0 ≤ H.height y' → H.proj y = H.proj y' → y = y' :=
    fun {y y'} h h' hp => H.regularZero.ext_double hp
      ((sq_eq_sq₀ h h').1 (by rw [H.height_sq, H.height_sq, hp]))
  have hseam : ∀ {y}, H.angle y = -I → 0 ≤ H.height y := fun {y} h => by
    have h1 : H.height y / r = 0 := (congrArg re h).trans (by simp)
    exact ((div_eq_zero_iff.1 h1).resolve_right hr.1.ne').ge
  have : CompactSpace {y : H.Double | H.angle y = -I} := isCompact_iff_compactSpace.1
    (isClosed_eq H.contMDiff_angle.continuous continuous_const).isCompact
  have hproj : Continuous fun y => Φ (H.proj y) :=
    Φ.continuous.comp H.regularZero.contMDiff_proj.continuous
  have hκ : Continuous κ := (hproj.comp continuous_subtype_val).subtype_mk _
  have hle : a ≤ b := by nlinarith [hr.1]
  have hpt' : ∀ x, hE.inCircle x ∈ (fun t : ℝ => Circle.exp (2 * Real.pi * t)) '' Icc a b →
      ∃ y, 0 ≤ H.height y ∧ Φ (H.proj y) = x := fun x hx => by
    rw [← Φ.apply_symm_apply x, harc] at hx
    obtain ⟨y, hy, hyx⟩ := hpt _ hx
    exact ⟨y, hy, (congrArg Φ hyx).trans (Φ.apply_symm_apply x)⟩
  let κ' := hκ.homeoOfEquivCompactToT2 (f := Equiv.ofBijective κ ⟨fun y y' h => Subtype.ext
    (hext (hseam y.2) (hseam y'.2) (Φ.injective (congrArg Subtype.val h))), fun x => by
      obtain ⟨y, -, hyx⟩ := hpt' x ⟨a, ⟨le_rfl, hle⟩, x.2.symm⟩
      exact ⟨⟨y, (hlow y).2 (hyx ▸ x.2)⟩, Subtype.ext hyx⟩⟩)
  refine ⟨⟨fun p => Φ (H.proj (P (κ'.symm p.1, p.2))), hproj.comp (by fun_prop)⟩, fun p q h => ?_,
    ?_, fun x => ?_, ?_⟩
  · have h1 := Prod.ext_iff.1 (hP (hext (hPr.subset ⟨_, rfl⟩) (hPr.subset ⟨_, rfl⟩)
      (Φ.injective h)))
    exact Prod.ext (κ'.symm.injective h1.1) h1.2
  · refine Subset.antisymm (range_subset_iff.2 fun p => (harc _).2 (H.abs_arg_le _)) fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := hpt' x hx
    obtain ⟨⟨s, t⟩, rfl⟩ := hPr.superset hy
    exact ⟨(κ' s, t), by simp⟩
  · show Φ (H.proj (P (κ'.symm x, 0))) = x
    rw [hP0]
    exact congrArg Subtype.val (κ'.apply_symm_apply x)
  · refine Subset.antisymm (range_subset_iff.2 fun x => (hup _).1 (hP1.subset ⟨_, rfl⟩))
      fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := hpt' x ⟨b, ⟨hle, le_rfl⟩, hx.symm⟩
    obtain ⟨s, rfl⟩ := hP1.superset ((hup y).2 hx)
    exact ⟨κ' s, by simp⟩

end FurtherProofs.PropertyP

namespace FurtherProofs.InstantonKnot

open PropertyP

/-- **From a fibred double to the manifold.**  If the angle of the double of the complement of a
fibre is fibred, then so is the map. -/
theorem isFibredMap_of_double {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    [ConnectedSpace N] (o : Manifold.Orientation (𝓡 3) N) {E : N → ℂ} (hE : IsConnectedFibre E)
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S] {J : S × ℝ → N} {ρ : ℝ}
    (hJ : IsCollar E J ρ) {r : ℝ} (H : IsFold 3 E r) (hr : Real.pi - ρ < r)
    (hD : ConnectedSpace H.Double) (h : IsFibredMap fun y : H.Double => -I * H.angle y) :
    IsFibredMap E := by
  have hπ := Real.pi_pos
  have hr0 := H.mem_Ioo
  have hEc : IsCircleMap E := hE.toIsCircleMap
  -- a smaller collar
  obtain ⟨ρ', hρ', hr', hJ'⟩ : ∃ ρ' < Real.pi, Real.pi - ρ' < r ∧ IsCollar E J ρ' :=
    ⟨min ρ (Real.pi - r / 2), (min_le_right _ _).trans_lt (by linarith [hr0.1]),
      by rw [sub_lt_comm]; exact lt_min (by linarith) (by linarith [hr0.1]),
      hJ.mono (lt_min hJ.pos (by linarith [hr0.2])) (min_le_left _ _)⟩
  -- the genus of the fibre
  obtain ⟨oS⟩ := hJ'.nonempty_orientation hρ'.le hE.contMDiff o
  obtain ⟨g, hS⟩ := Export.exists_isOfType_of_compactSpace oS
  have hg : 2 ≤ g := two_le_genus hS (hJ'.hasDualCurves hρ'.le hE.hasDualCurves)
  have hcomp : complexity E = 2 * g - 2 := by
    rw [hJ'.complexity_eq, hS.eulerCharacteristic_eq_of_compact.2]
    push_cast
    ring
  -- the complement of the collar is a product
  obtain ⟨P, hP, hPr, hP0, hP1⟩ := hJ'.exists_band_prod_double o hρ' H hr' hS hg h
  obtain ⟨q, hq⟩ : ∃ q, 2 * Real.pi * q = r := ⟨r / (2 * Real.pi), by field_simp⟩
  obtain ⟨Q, hQ, hQr, hQ0, hQ1⟩ := H.exists_band_prod hEc hP hPr hP0 hP1 (a := 1 / 2 - q)
    (b := 1 / 2 + q) (by linarith) (by linarith)
  -- the rest of the manifold is in the collar
  obtain ⟨e, he⟩ := hJ'.exists_homeomorph_prod hρ' hEc
  have hU : MapsTo (fun t : ℝ => Circle.exp (2 * Real.pi * t)) (Icc (1 / 2 + q) (1 / 2 - q + 1))
      {z | |arg (z : ℂ)| < ρ'} := fun t ht => by
    have h1 := mul_le_mul_of_nonneg_left ht.1 Real.two_pi_pos.le
    have h2 := mul_le_mul_of_nonneg_left ht.2 Real.two_pi_pos.le
    show |arg ((Circle.exp (2 * Real.pi * t) : Circle) : ℂ)| < ρ'
    rw [← Circle.exp_sub_two_pi, Circle.arg_exp (by linarith [hr0.1]) (by linarith [hr0.1]), abs_lt]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨F, hhom, hF, hfib⟩ := Circle.exists_homotopic_locallyTrivial_of_band hEc.inCircle
    (by nlinarith [hr0.1]) (by nlinarith [hr0.2]) e he hU Q hQ hQr hQ0 hQ1
  have hz : |arg ((Circle.exp (2 * Real.pi * (1 / 2 - q)) : Circle) : ℂ)| < ρ' := by
    rw [← Circle.exp_add_two_pi, show 2 * Real.pi * (1 / 2 - q) + 2 * Real.pi =
      2 * Real.pi * (1 / 2 - q + 1) by ring]
    exact hU ⟨by nlinarith [hr0.2], le_rfl⟩
  have htype : ∀ z, Surface.IsOfType ↥(F ⁻¹' {z}) g 0 0 := fun z =>
    hS.of_homeomorph ((fibreHomeomorph e he hz).trans (hfib z).some)
  obtain ⟨x₀⟩ : Nonempty (Manifold.OverHalfSpace 3 N) := inferInstance
  have hcl : ∀ γ, Circle.windingNumber (F x₀) (FundamentalGroup.map F x₀ γ) = hEc.toClass x₀ γ :=
    Circle.windingNumber_eq_of_homotopic_maps hhom
  refine hEc.isFibredMap_of_fibersOverCircle o (x₀ := x₀) ⟨F, hF, fun z => ⟨1, fun _ => univ,
    fun _ => isOpen_univ, fun i j hij => absurd (Subsingleton.elim i j) hij, iUnion_const _,
    fun _ => ⟨g, 0, (htype z).of_homeomorph (Homeomorph.Set.univ _).symm⟩⟩, hcl⟩ (by omega) ?_
  refine le_trans ?_ (Topology.CircleBundle.chiMinusOfType_le_thurstonNormOfHom hF hcl (htype _))
  rw [hcomp, Surface.chiMinusOfType, Nat.cast_le]
  omega

end FurtherProofs.InstantonKnot

end
