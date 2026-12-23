/-
Ribbon annuli carried into shells of cobordisms of plane records.
-/
import Canon.Lemmas.Lasagna.RibbonAnnulus.Moves
import Canon.Lemmas.Lasagna.Twist.Base.Rescale
import Canon.Lemmas.Lasagna.Twist.Shells.OfCollars
import Canon.Lemmas.Lasagna.Twist.Shells.Straighten
import Canon.Lemmas.Lasagna.Twist.ToRecord

/-!
# Ribbon annuli carried into shells

A rotation takes the pole off the directions of a ribbon annulus, compactly supported families of
space move its two links to vertical mirrors of plane records, and changes of the radius make the
radius of its ball `1/2`.  The carried diagram is the shell of a reversed ribbon concordance, and
if it is onto, so is the annulus.

## Main results

* `Lasagna.IsRadialChange.exists_smul_eq`, `Lasagna.IsRadialChange.deriv_pos_of_pos`.
* `Lasagna.Diagram.IsRibbonAnnulus.exists_shell`: the shell.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Filter Metric Function

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A point off the origin is its norm times a point of the sphere. -/
theorem exists_smul_sphere_eq {x : EuclideanSpace ℝ (Fin 4)} (hx : x ≠ 0) :
    ∃ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      x = ‖x‖ • (p : EuclideanSpace ℝ (Fin 4)) :=
  ⟨⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) hx)⟩,
    (smul_inv_smul₀ (norm_ne_zero_iff.2 hx) x).symm⟩

namespace IsRadialChange

variable {a b : ℝ} {Θ : ℝ → E4 → E4} {κ : ℝ → ℝ}

/-- Radii in `(0, 1]` grow, also inside the radius `a`. -/
theorem deriv_pos_of_pos (h : IsRadialChange a b Θ κ) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b)
    (hb1 : b < 1) {ρ : ℝ} (hρ : ρ ∈ Ioc 0 1) : 0 < deriv κ ρ := by
  rcases lt_or_ge ρ a with h' | h'
  · have he : κ =ᶠ[𝓝 ρ] fun t => b / a * t := by
      filter_upwards [Ioo_mem_nhds hρ.1 h'] with t ht
      exact h.eq_mul_of_le ht.1.le ht.2.le
    rw [he.deriv_eq, deriv_const_mul_field, deriv_id'', mul_one]
    exact div_pos hb ha
  · exact h.deriv_pos ha ha1 hb1 ρ ⟨h', hρ.2⟩

/-- Radii from `r ≤ a` on go to radii from the image of `r` on. -/
theorem mem_Icc_of_mem (h : IsRadialChange a b Θ κ) (ha : 0 < a) (hb : 0 < b) (hb1 : b ≤ 1)
    {r ρ : ℝ} (hr : 0 ≤ r) (hra : r ≤ a) (hρ : ρ ∈ Icc r 1) : κ ρ ∈ Icc (b / a * r) 1 := by
  have hq : 0 ≤ b / a := (div_pos hb ha).le
  rcases le_total ρ a with h' | h'
  · rw [h.eq_mul_of_le (hr.trans hρ.1) h']
    exact ⟨mul_le_mul_of_nonneg_left hρ.1 hq,
      ((mul_le_mul_of_nonneg_left h' hq).trans_eq (div_mul_cancel₀ _ ha.ne')).trans hb1⟩
  · exact ⟨((mul_le_mul_of_nonneg_left hra hq).trans_eq (div_mul_cancel₀ _ ha.ne')).trans
      (h.mapsTo ⟨h', hρ.2⟩).1, (h.mapsTo ⟨h', hρ.2⟩).2⟩

end IsRadialChange

/-- **A ribbon annulus is carried into the shell of a reversed ribbon concordance** between
vertical mirrors of plane records, and it is onto if the shell is. -/
theorem Diagram.IsRibbonAnnulus.exists_shell {K M : SphereLink}
    {E : Diagram (fun _ : Unit => K) M} (hE : E.IsRibbonAnnulus) :
    ∃ (D D' : BarNatan.OrientedTangleDiagram []) (F : Knot.Frame D.toCode)
      (F' : Knot.Frame D'.toCode) (K' M' : SphereLink) (S : Knot.LinkCobordism F.link F'.link)
      (E' : Diagram (fun _ : Unit => K') M'),
      D.IsPlaneRecord F ∧ D'.IsPlaneRecord F' ∧ IsVerticalMirror K' F.link ∧
      IsVerticalMirror M' F'.link ∧ E'.IsShellOf S ∧ S.reverse.IsRibbonConcordance ∧
      ∀ {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N),
        (∀ (p : ℤ × ℤ) (u : A.space M' p), ∃ v : A.space K' p,
          DirectSum.of (fun q => A.space M' q) (E'.surface.degree N fun _ => p)
            (A.evaluate E' (fun _ => p) fun _ => v) = DirectSum.of (fun q => A.space M' q) p u) →
        ∀ (p : ℤ × ℤ) (u : A.space M p), ∃ v : A.space K p,
          DirectSum.of (fun q => A.space M q) (E.surface.degree N fun _ => p)
            (A.evaluate E (fun _ => p) fun _ => v) = DirectSum.of (fun q => A.space M q) p u := by
  obtain ⟨r, ⟨hr0, hr1⟩, hb, ⟨δ, hδ, hcol⟩, a, b, Γ, ha, hab, hcar, hinj, hout, hin, hΓ⟩ := hE
  set C := E.surface.carrier
  set P := {w : ℂ | ‖w‖ ∈ Icc a b}
  have hnorm : ∀ x ∈ C, ‖x‖ ∈ Icc r 1 := fun x hx =>
    ⟨Diagram.le_norm_of_mem_carrier E hr0 hb hx,
      mem_closedBall_zero_iff.1 (E.carrier_subset' hx)⟩
  have hΓn : ∀ w ∈ P, ‖Γ w‖ ∈ Icc r 1 := fun w hw =>
    hnorm _ (hcar ▸ mem_image_of_mem Γ hw)
  -- a rotation takes the pole off the directions of the annulus
  obtain ⟨q, hq, hqΓ⟩ := exists_direction_notMem fun w hw => (hΓ w hw).1
  have hqC : ∀ t : ℝ, ∀ x ∈ C, t • x ≠ (q : E4) := fun t x hx => by
    obtain ⟨w, hw, rfl⟩ := hcar.subset hx
    exact hqΓ w hw t
  set g := Pole.sphereTurn q
  have hg : Manifold.IsSmoothlyIsotopicRefl g := isSmoothlyIsotopicRefl_sphereTurn hq
  have hgq : ∀ p, g p = Knot.spherePole → p = q := fun p h =>
    (Pole.sphereTurn_eq_pole_iff q p).1 (spherePole_eq_pole ▸ h)
  obtain ⟨K₁, hK₁⟩ := K.exists_isMappedTo g
  obtain ⟨M₁, hM₁⟩ := M.exists_isMappedTo g
  have hKp : Knot.spherePole ∉ K₁.carrier := fun h => by
    rw [OrientedFramedLink.carrier_eq_image hK₁] at h
    obtain ⟨y, hy, e⟩ := h
    refine hqC r⁻¹ _ (((hcol y).1 r ⟨le_rfl, by linarith⟩).2 hy) ?_
    rw [inv_smul_smul₀ hr0.ne', hgq y e]
  have hMp : Knot.spherePole ∉ M₁.carrier := fun h => by
    rw [OrientedFramedLink.carrier_eq_image hM₁] at h
    obtain ⟨y, hy, e⟩ := h
    refine hqC 1 _ (((hcol y).2 1 ⟨by linarith, le_rfl⟩).2 hy) ?_
    rw [one_smul, one_smul, hgq y e]
  obtain ⟨D, F, K₂, Θ, hD, hK₂, hΘ, hmapK⟩ := exists_planeRecord_of_notMem hKp
  obtain ⟨D', F', M₂, Θ', hD', hM₂, hΘ', hmapM⟩ := exists_planeRecord_of_notMem hMp
  -- the inner collar below the radius `1/4`
  obtain ⟨a₁, hra, ha₁, hδa⟩ : ∃ a₁, r < a₁ ∧ a₁ < 1 ∧ a₁ ≤ r + δ :=
    ⟨r + min δ ((1 - r) / 2), by linarith [lt_min hδ (show 0 < (1 - r) / 2 by linarith)],
      by linarith [min_le_right δ ((1 - r) / 2)], by linarith [min_le_left δ ((1 - r) / 2)]⟩
  have ha₁0 : 0 < a₁ := hr0.trans hra
  obtain ⟨Θ₁, -, κ₁, -, h₁, -, -, -, -⟩ :=
    exists_isRadialChange (a := a₁) (b := 1 / 4) ⟨ha₁0, ha₁⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨E₁, Φ₁, hΦ₁, hb₁, hΦ₁o, hΦ₁b, hΦ₁s, hc₁⟩ :=
    E.exists_carried_radialChange h₁ ⟨hr0.le, hra.le⟩ hb
  set r₁ := 1 / 4 / a₁ * r
  have hr₁ : 0 < r₁ := by positivity
  have hr₁4 : r₁ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left hra.le (by positivity)).trans_eq (div_mul_cancel₀ _ ha₁0.ne')
  have hκ₁ : ∀ t ∈ Icc r 1, κ₁ t ∈ Icc r₁ 1 := fun t ht =>
    h₁.mem_Icc_of_mem ha₁0 (by norm_num) (by norm_num) hr0.le hra.le ht
  -- the two links moved to the mirrors
  obtain ⟨Φ, Ξ, Ξ', hΞ, hΞ', hΞΘ, hΞΘ', hΦo, hΦn, hΦ⟩ :=
    exists_shellExtension_of_ends hg hΘ hΘ' hr₁
  have hK : K.IsMappedTo (g.trans Ξ) K₂ := isMappedTo_trans hK₁ (hmapK Ξ hΞΘ)
  have hM : M.IsMappedTo (g.trans Ξ') M₂ := isMappedTo_trans hM₁ (hmapM Ξ' hΞΘ')
  have hΦr : ∀ p : S3, Φ (r₁ • (p : E4)) = r₁ • ((g.trans Ξ) p : E4) := fun p =>
    (hΦ p r₁ le_rfl).1 hr₁4
  have hΦ1 : ∀ p : S3, Φ p = (g.trans Ξ') p := fun p => by
    simpa using (hΦ p 1 (by linarith)).2.1 (by norm_num)
  obtain ⟨E₂, hball₂, hΦb, hc₂⟩ := E₁.exists_carried_of_norm_eq (Φ := Φ) hr₁ hΦn hΦr hΦ1
    (preserves_of_isotopicRefl (hg.trans hΞ)) hK hM hb₁
  -- the ball brought to the radius `1/2`
  obtain ⟨Θ₃, -, κ₃, -, h₃, -, -, -, -⟩ :=
    exists_isRadialChange (a := r₁) (b := 1 / 2) ⟨hr₁, by linarith⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨E₃, Φ₃, hΦ₃, hb₃, hΦ₃o, hΦ₃b, hΦ₃s, hc₃⟩ :=
    E₂.exists_carried_radialChange h₃ ⟨hr₁.le, le_rfl⟩ (hball₂.symm ▸ hb₁)
  have hb₃' : ∀ p ∈ closedBall (0 : E4) 1, (E₃.ball ()).toFun p = (1 / 2 : ℝ) • p := fun p hp => by
    rw [hb₃ p hp, div_mul_cancel₀ _ hr₁.ne']
  set f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4 := (Φ₁.trans Φ).trans Φ₃
  have hC₃ : E₃.surface.carrier = f '' C := by
    rw [← hc₃.1, ← hc₂.1, ← hc₁.1, image_image, image_image]
    rfl
  -- how it acts on the rays
  set κ := κ₃ ∘ κ₁
  have hfray : ∀ t ∈ Icc r 1, ∀ p p' : S3, Φ (κ₁ t • (p : E4)) = κ₁ t • (p' : E4) →
      f (t • (p : E4)) = κ t • (p' : E4) := fun t ht p p' e => by
    show Φ₃ (Φ (Φ₁ (t • (p : E4)))) = _
    rw [hΦ₁, h₁.apply_smul t (hr0.le.trans ht.1) _ (norm_eq_of_mem_sphere p), e, hΦ₃,
      h₃.apply_smul _ (hr₁.le.trans (hκ₁ t ht).1) _ (norm_eq_of_mem_sphere p')]
    rfl
  have hf : ∀ t ∈ Icc r 1, ∀ p : S3, ∃ p' : S3, f (t • (p : E4)) = κ t • (p' : E4) ∧
      (p' = Knot.spherePole → p = q) := fun t ht p => by
    obtain ⟨p', hp', hpole⟩ := (hΦ p _ (hκ₁ t ht).1).2.2
    exact ⟨p', hfray t ht p p' hp', fun e => hgq p (hpole e)⟩
  have hκs : ContDiff ℝ ∞ κ := h₃.contDiff_radius.comp h₁.contDiff_radius
  have hκd : ∀ t ∈ Icc r 1, 0 < deriv κ t := fun t ht => by
    rw [deriv_comp t (h₃.contDiff_radius.differentiable (by simp) _)
      (h₁.contDiff_radius.differentiable (by simp) _)]
    exact mul_pos (h₃.deriv_pos hr₁ (by linarith) (by norm_num) _ (hκ₁ t ht))
      (h₁.deriv_pos_of_pos ha₁0 ha₁ (by norm_num) (by norm_num) ⟨hr0.trans_le ht.1, ht.2⟩)
  have hκmono : StrictMonoOn κ (Icc r 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc r 1) hκs.continuous.continuousOn fun t ht =>
      hκd t (interior_subset ht)
  have hκr : κ r = 1 / 2 := by
    show κ₃ (κ₁ r) = _
    rw [h₁.eq_mul_of_le hr0.le hra.le]
    exact h₃.map_radius
  have hκ1 : κ 1 = 1 := by
    show κ₃ (κ₁ 1) = 1
    rw [h₁.map_one, h₃.map_one]
  have hκpos : ∀ t ∈ Icc r 1, 0 < κ t := fun t ht => by
    linarith [hκmono.monotoneOn (left_mem_Icc.2 hr1.le) ht ht.1]
  -- the outer collar above the radius `1/2`
  obtain ⟨δ₂, hδ₂, hδ₂', hδ₂r, hδ₂κ⟩ : ∃ δ₂, 0 < δ₂ ∧ δ₂ ≤ δ ∧ r ≤ 1 - δ₂ ∧
      ∀ t ∈ Icc (1 - δ₂) 1, 1 / 2 ≤ κ₁ t := by
    obtain ⟨ε, hε, hεκ⟩ := Metric.eventually_nhds_iff.1
      (h₁.contDiff_radius.continuous.continuousAt.eventually_const_le
        (show (1 / 2 : ℝ) < κ₁ 1 by rw [h₁.map_one]; norm_num))
    refine ⟨min (min δ (1 - r)) (ε / 2), lt_min (lt_min hδ (by linarith)) (half_pos hε),
      (min_le_left _ _).trans (min_le_left _ _), ?_, fun t ht => hεκ ?_⟩
    · linarith [(min_le_left (min δ (1 - r)) (ε / 2)).trans (min_le_right δ (1 - r))]
    · rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2, min_le_right (min δ (1 - r)) (ε / 2)]
  set δ₃ := min (κ a₁ - 1 / 2) (1 - κ (1 - δ₂))
  have hδ₃ : 0 < δ₃ := lt_min
    (sub_pos.2 (hκr ▸ hκmono (left_mem_Icc.2 hr1.le) ⟨hra.le, ha₁.le⟩ hra))
    (sub_pos.2 ((hκmono ⟨hδ₂r, by linarith⟩ (right_mem_Icc.2 hr1.le) (by linarith)).trans_eq hκ1))
  have hin₃ : ∀ p : S3, ∀ t ∈ Icc (1 / 2 : ℝ) (1 / 2 + δ₃),
      t • (p : E4) ∈ E₃.surface.carrier ↔ p ∈ K₂.carrier := fun p t ht => by
    rw [hC₃]
    refine smul_mem_image_iff_of_radial hr0 hnorm hκs.continuous.continuousOn hκmono
      (hκr ▸ one_half_pos) (fun s hs x => (hf s hs x).imp fun _ h => h.1) le_rfl hra.le ha₁.le
      (g := g.trans Ξ) (fun s hs x => ?_) hK (fun x s hs => (hcol x).1 s ⟨hs.1, hs.2.trans hδa⟩) p
      ⟨hκr ▸ ht.1, by linarith [ht.2, min_le_left (κ a₁ - 1 / 2) (1 - κ (1 - δ₂))]⟩
    have hsI : s ∈ Icc r 1 := ⟨hs.1, hs.2.trans ha₁.le⟩
    refine hfray s hsI x _ ((hΦ x _ (hκ₁ s hsI).1).1 ?_)
    rw [h₁.eq_mul_of_le (hr0.le.trans hs.1) hs.2]
    exact (mul_le_mul_of_nonneg_left hs.2 (by positivity)).trans_eq (div_mul_cancel₀ _ ha₁0.ne')
  have hout₃ : ∀ p : S3, ∀ t ∈ Icc (1 - δ₃) 1,
      t • (p : E4) ∈ E₃.surface.carrier ↔ p ∈ M₂.carrier := fun p t ht => by
    rw [hC₃]
    refine smul_mem_image_iff_of_radial hr0 hnorm hκs.continuous.continuousOn hκmono
      (hκr ▸ one_half_pos) (fun s hs x => (hf s hs x).imp fun _ h => h.1) hδ₂r (by linarith) le_rfl
      (g := g.trans Ξ') (fun s hs x => ?_) hM
      (fun x s hs => (hcol x).2 s ⟨by linarith [hs.1], hs.2⟩) p
      ⟨by linarith [ht.1, min_le_right (κ a₁ - 1 / 2) (1 - κ (1 - δ₂))], hκ1.symm ▸ ht.2⟩
    have hsI : s ∈ Icc r 1 := ⟨hδ₂r.trans hs.1, hs.2⟩
    exact hfray s hsI x _ ((hΦ x _ (hκ₁ s hsI).1).2.1 (hδ₂κ s hs))
  -- the annulus after the move
  have hfs : ContDiff ℝ ∞ f := contMDiff_iff_contDiff.1 f.contMDiff
  have hfi : ∀ x, Injective (fderiv ℝ f x) := fun x => by
    rw [← mfderiv_eq_fderiv]
    exact (f.mfderivToContinuousLinearEquiv (by simp) x).injective
  have hfn : ∀ w ∈ P, ∀ᶠ x in 𝓝 (Γ w), ‖f x‖ ^ 2 = κ ‖x‖ ^ 2 := fun w hw => by
    filter_upwards [continuous_norm.continuousAt.eventually_const_lt
        (hr0.trans_le (hΓn w hw).1),
      (h₁.contDiff_radius.continuous.comp continuous_norm).continuousAt.eventually_const_lt
        (hr₁.trans_le (hκ₁ _ (hΓn w hw)).1)] with x hx hx'
    replace hx' : 0 < κ₁ ‖x‖ := hx'
    obtain ⟨p, hp⟩ := exists_smul_sphere_eq (norm_ne_zero_iff.1 hx.ne')
    have h1 : Φ₁ x = κ₁ ‖x‖ • (p : E4) := by
      conv_lhs => rw [hp]
      rw [hΦ₁, h₁.apply_smul _ hx.le _ (norm_eq_of_mem_sphere p)]
    have h2 : ‖Φ (Φ₁ x)‖ = κ₁ ‖x‖ := by
      rw [hΦn, h1, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hx'.le]
    obtain ⟨p', hp'⟩ := exists_smul_sphere_eq (norm_ne_zero_iff.1 (h2.trans_ne hx'.ne'))
    show ‖Φ₃ (Φ (Φ₁ x))‖ ^ 2 = _
    rw [hp', h2, hΦ₃, h₃.apply_smul _ hx'.le _ (norm_eq_of_mem_sphere p'), norm_smul,
      norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, sq_abs]
    rfl
  have hfnorm : ∀ w ∈ P, ‖f (Γ w)‖ = κ ‖Γ w‖ := fun w hw =>
    (sq_eq_sq₀ (norm_nonneg _) (hκpos _ (hΓn w hw)).le).1 (hfn w hw).self_of_nhds
  have hE₃ : E₃.IsRibbonAnnulus := by
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hb₃', ⟨δ₃, hδ₃, fun p => ⟨hin₃ p, hout₃ p⟩⟩, a, b,
      f ∘ Γ, ha, hab, ?_, f.injective.injOn.comp hinj (mapsTo_univ _ _), fun w hw => ?_,
      fun w hw => ?_, fun w hw => ?_⟩
    · rw [hC₃, hcar, image_comp]
    · rw [comp_apply, hfnorm w (show _ ∈ Icc a b by rw [hw]; exact ⟨le_rfl, hab.le⟩), hout w hw,
        hκ1]
    · rw [comp_apply, hfnorm w (show _ ∈ Icc a b by rw [hw]; exact ⟨hab.le, le_rfl⟩), hin w hw,
        hκr]
    · have h0 : Γ w ≠ 0 := norm_ne_zero_iff.1 (hr0.trans_le (hΓn w hw).1).ne'
      exact morse_comp_of_norm_sq hfs hκs h0 (hfi _) (hfn w hw) (hκpos _ (hΓn w hw))
        (hκd _ (hΓn w hw)) (hΓ w hw).1 (hΓ w hw).2.1 (hΓ w hw).2.2
  have hpole : ∀ y ∈ E₃.surface.carrier, y 3 ≠ ‖y‖ := by
    rw [hC₃]
    rintro _ ⟨x, hx, rfl⟩ h
    obtain ⟨p, hp⟩ := exists_smul_sphere_eq (norm_ne_zero_iff.1 (hr0.trans_le (hnorm x hx).1).ne')
    obtain ⟨p', hp', hpq⟩ := hf _ (hnorm x hx) p
    rw [← hp] at hp'
    rw [hp', norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg (hκpos _ (hnorm x hx)).le, PiLp.smul_apply, smul_eq_mul] at h
    have h3 : (p' : E4) 3 = 1 :=
      mul_left_cancel₀ (hκpos _ (hnorm x hx)).ne' (h.trans (mul_one _).symm)
    refine hqC ‖x‖⁻¹ x hx ?_
    rw [← hpq ((Knot.eq_spherePole_iff p').2 h3)]
    conv_lhs => arg 2; rw [hp]
    rw [inv_smul_smul₀ (hr0.trans_le (hnorm x hx).1).ne']
  obtain ⟨S, hS⟩ :=
    Diagram.IsShellOf.exists_of_collars hK₂ hM₂ E₃ hb₃' hpole hδ₃ hin₃ hout₃
  refine ⟨D, D', F, F', K₂, M₂, S, E₃, hD, hD', hK₂, hM₂, hS,
    hS.isRibbonConcordance_reverse hE₃, fun A hA => ?_⟩
  have hid : ∀ L : SphereLink,
      L.IsMappedTo (Diffeomorph.refl (𝓡 3) (sphere (0 : E4) 1) ∞) L := fun L => by
    simp [OrientedFramedLink.IsMappedTo, Diffeomorph.coe_refl, tangentMap_id]
  exact A.exists_evaluate_eq_of_isCarriedTo hc₁ hΦ₁o hΦ₁b hΦ₁s
    (Manifold.Orientation.preserves_diffeomorph_refl _) (hid M)
    (A.exists_evaluate_eq_of_isCarriedTo hc₂ hΦo hΦb hΦ1
      (preserves_of_isotopicRefl (hg.trans hΞ')) hM
      (A.exists_evaluate_eq_of_isCarriedTo hc₃ hΦ₃o hΦ₃b hΦ₃s
        (Manifold.Orientation.preserves_diffeomorph_refl _) (hid M₂) hA))

end Lasagna

end
