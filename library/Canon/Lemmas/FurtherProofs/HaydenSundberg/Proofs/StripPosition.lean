/-
A band inside the strip of a saddle is moved to the straight band.
-/
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.BandPosition

/-!
# Bands inside a strip

One homeomorphism of the sphere carries the strip of a saddle to a straight band.  A smaller band
inside the strip, with its ends on the two sides, becomes the whole straight band after an isotopy
that keeps the knot.

## Main results

* `FurtherProofs.HaydenSundberg.exists_sphere_strip_position`.
-/

open Metric Set Function Topology Diagram Knot Knot.HaydenSundberg

noncomputable section

namespace FurtherProofs.HaydenSundberg

open DiscPair

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The knot meets the straight band in its two ends. -/
private theorem mem_carrier_iff {F₀ : Frame knotCode} (hF₀ : HasSquareFace F₀) {i : Fin 2} {y : E3}
    (hy : y ∈ straightBand i) : y ∈ F₀.link.carrier ↔ |squareChart i (vertProj y) 0| = 1 := by
  have h1 : |squareChart i (vertProj y) 1| < 1 := hy.2.2.trans_lt (by norm_num)
  constructor
  · intro h
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 h
    by_contra hn
    refine hF₀.notMem j t ((mem_openSquare_iff i _).2 ?_)
    rw [diagram_eq_vertProj]
    exact ⟨lt_of_le_of_ne hy.2.1 hn, h1⟩
  · intro h
    obtain ⟨j, t, hjt⟩ := hF₀.exists_eq i h h1
    refine mem_iUnion.2 ⟨j, t, eq_of_vertProj_eq_of_height_eq ?_ ?_⟩
    · rw [← diagram_eq_vertProj, hjt]
    · rw [hF₀.height_eq i j t (hjt ▸ h) (hjt ▸ h1), hy.1]

/-- The point `q` of the end `c` of the straight band. -/
private def endPoint (i : Fin 2) (c q : ℝ) : E3 :=
  overPoint ((squareChart i).symm (planePoint c q)) (bandHeight i)

private theorem eq_endPoint {i : Fin 2} {y : E3} (hy : y ∈ straightBand i) :
    y = endPoint i (squareChart i (vertProj y) 0) (squareChart i (vertProj y) 1) := by
  refine eq_of_vertProj_eq_of_height_eq ?_ ?_
  · rw [endPoint, vertProj_overPoint, planePoint_eta, Homeomorph.symm_apply_apply]
  · rw [endPoint, overPoint_two, hy.1]

private theorem endPoint_mem {i : Fin 2} {c q : ℝ} (hc : |c| = 1) (hq : |q| ≤ 1 / 2) :
    endPoint i c q ∈ straightBand i := by
  refine ⟨overPoint_two _ _, ?_⟩
  rw [endPoint, vertProj_overPoint, Homeomorph.apply_symm_apply]
  exact ⟨hc.le, hq⟩

private abbrev sq : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1

variable {F F₀ : Frame knotCode} {i : Fin 2} {β : OnePoint E3 ≃ₜ OnePoint E3} {W : Set E3}
  {b : ℝ × ℝ → E3} {u : E3 → ℝ}

/-- Points of the knot in the same end of the strip are on the same side. -/
private theorem mul_pos_of_end (hF₀ : HasSquareFace F₀)
    (hβ : β '' (OnePoint.some '' F.link.carrier) = OnePoint.some '' F₀.link.carrier)
    (hW : β '' (OnePoint.some '' W) = OnePoint.some '' straightBand i)
    (hu : ContinuousOn u (F.link.carrier ∩ W)) (hu0 : ∀ x ∈ F.link.carrier ∩ W, u x ≠ 0)
    {x x' y y' : E3} (hx : x ∈ F.link.carrier ∩ W) (hx' : x' ∈ F.link.carrier ∩ W)
    (hy : β x = y) (hy' : β x' = y')
    (h : squareChart i (vertProj y) 0 = squareChart i (vertProj y') 0) : 0 < u x * u x' := by
  have hF : ∀ {x y : E3}, β x = y → (x ∈ F.link.carrier ↔ y ∈ F₀.link.carrier) := fun {x y} h => by
    rw [← OnePoint.coe_injective.mem_set_image, ← β.injective.mem_set_image, hβ, h,
      OnePoint.coe_injective.mem_set_image]
  have hW' : ∀ {x y : E3}, β x = y → (x ∈ W ↔ y ∈ straightBand i) := fun {x y} h => by
    rw [← OnePoint.coe_injective.mem_set_image, ← β.injective.mem_set_image, hW, h,
      OnePoint.coe_injective.mem_set_image]
  have hyW := (hW' hy).1 hx.2
  have hyW' := (hW' hy').1 hx'.2
  set c := squareChart i (vertProj y) 0
  have hc : |c| = 1 := (mem_carrier_iff hF₀ hyW).1 ((hF hy).1 hx.1)
  -- the end of the strip as a path
  have hfin : ∀ q ∈ Icc (-1 / 2 : ℝ) (1 / 2), ∃ x : E3, β x = endPoint i c q := fun q hq => by
    obtain ⟨_, ⟨x, -, rfl⟩, h⟩ := hW.superset (mem_image_of_mem _
      (endPoint_mem (i := i) hc (abs_le.2 ⟨by linarith [hq.1], hq.2⟩)))
    exact ⟨x, h⟩
  let w : ℝ → E3 := fun q => finitePart (β.symm (endPoint i c q))
  have hw : ∀ q ∈ Icc (-1 / 2 : ℝ) (1 / 2), β (w q) = endPoint i c q := fun q hq => by
    obtain ⟨x, h⟩ := hfin q hq
    show β (finitePart (β.symm (endPoint i c q)) : E3) = _
    rw [← h, β.symm_apply_apply, finitePart_coe]
  have hwF : ∀ q ∈ Icc (-1 / 2 : ℝ) (1 / 2), w q ∈ F.link.carrier ∩ W := fun q hq => by
    have h1 := endPoint_mem (i := i) hc (abs_le.2 ⟨by linarith [hq.1], hq.2⟩ : |q| ≤ 1 / 2)
    refine ⟨(hF (hw q hq)).2 ((mem_carrier_iff hF₀ h1).2 ?_), (hW' (hw q hq)).2 h1⟩
    rw [endPoint, vertProj_overPoint, Homeomorph.apply_symm_apply]
    exact hc
  have hwc : ContinuousOn w (Icc (-1 / 2 : ℝ) (1 / 2)) := fun q hq => by
    obtain ⟨x, h⟩ := hfin q hq
    have h1 : Continuous fun q => β.symm (endPoint i c q) :=
      β.symm.continuous.comp (OnePoint.continuous_coe.comp (continuous_overPoint
        ((squareChart i).symm.continuous.comp (continuous_planePoint.comp
          (continuous_const.prodMk continuous_id))) continuous_const))
    refine (ContinuousAt.comp (g := finitePart) (continuousAt_finitePart ?_)
      h1.continuousAt).continuousWithinAt
    rw [← h, β.symm_apply_apply]
    exact OnePoint.coe_ne_infty x
  have hq : ∀ {x y : E3}, β x = y → y ∈ straightBand i → squareChart i (vertProj y) 0 = c →
      ∃ q ∈ Icc (-1 / 2 : ℝ) (1 / 2), w q = x := fun {x y} h hy hyc => by
    refine ⟨squareChart i (vertProj y) 1, ⟨by linarith [(abs_le.1 hy.2.2).1], (abs_le.1 hy.2.2).2⟩, ?_⟩
    show finitePart (β.symm (endPoint i c _)) = x
    rw [← hyc, ← eq_endPoint hy, ← h, β.symm_apply_apply, finitePart_coe]
  obtain ⟨q, hq1, rfl⟩ := hq hy hyW rfl
  obtain ⟨q', hq1', rfl⟩ := hq hy' hyW' h.symm
  have h0 : ∀ a ∈ Icc (-1 / 2 : ℝ) (1 / 2), ∀ b ∈ Icc (-1 / 2 : ℝ) (1 / 2), ¬ (u (w a) ≤ 0 ∧
      0 ≤ u (w b)) := fun a ha b hb hab => by
    obtain ⟨q, hq, h⟩ := isPreconnected_Icc.intermediate_value ha hb (hu.comp hwc hwF) hab
    exact hu0 _ (hwF q hq) h
  by_contra hn
  rcases mul_nonpos_iff.1 (not_lt.1 hn) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  exacts [h0 _ hq1' _ hq1 ⟨h2, h1⟩, h0 _ hq1 _ hq1' ⟨h1, h2⟩]

/-- **Bands inside the strip.**  A band inside the strip, with its ends on the two sides, is moved to
the straight band by homeomorphisms that keep the knot. -/
private theorem exists_straightening_of_subset (hF₀ : HasSquareFace F₀)
    (hβ : β '' (OnePoint.some '' F.link.carrier) = OnePoint.some '' F₀.link.carrier)
    (hW : β '' (OnePoint.some '' W) = OnePoint.some '' straightBand i)
    (hb : ContinuousOn b sq) (hbi : InjOn b sq) (hbW : ∀ p ∈ sq, b p ∈ W)
    (hbF : ∀ p ∈ sq, b p ∈ F.link.carrier ↔ |p.1| = 1)
    (hu : ContinuousOn u (F.link.carrier ∩ W)) (hu0 : ∀ x ∈ F.link.carrier ∩ W, u x ≠ 0)
    (hub : ∀ p ∈ sq, |p.1| = 1 → 0 < p.1 * u (b p)) :
    ∃ (X : ℝ → E3 ≃ₜ E3) (C : ℝ), Continuous (fun p : ℝ × E3 => X p.1 p.2) ∧ (∀ x, X 0 x = x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, dist (X t x) x ≤ C) ∧
      (∀ t, X t '' F₀.link.carrier = F₀.link.carrier) ∧
      (X 1).onePointCongr '' (β '' (OnePoint.some '' (b '' sq))) =
        OnePoint.some '' straightBand i := by
  have hy : ∀ p ∈ sq, ∃ y ∈ straightBand i, β (b p) = (y : OnePoint E3) := fun p hp => by
    obtain ⟨y, hy, h⟩ := hW.subset (mem_image_of_mem β (mem_image_of_mem OnePoint.some (hbW p hp)))
    exact ⟨y, hy, h.symm⟩
  have hyF : ∀ p ∈ sq, ∀ y ∈ straightBand i, β (b p) = (y : OnePoint E3) →
      (|squareChart i (vertProj y) 0| = 1 ↔ |p.1| = 1) := fun p hp y hy h => by
    rw [← mem_carrier_iff hF₀ hy, ← hbF p hp, ← OnePoint.coe_injective.mem_set_image, ← hβ, ← h,
      β.injective.mem_set_image, OnePoint.coe_injective.mem_set_image]
  have h10 : ∀ c : ℝ, |c| = 1 → (c, (0 : ℝ)) ∈ sq := fun c hc =>
    ⟨abs_le.1 hc.le, by constructor <;> norm_num⟩
  have h11 : |(1 : ℝ)| = 1 := abs_one
  -- the two ends of the band are on different sides
  obtain ⟨y₀, hy₀, hby₀⟩ := hy _ (h10 1 h11)
  set ε := squareChart i (vertProj y₀) 0 with hε
  have hε1 : |ε| = 1 := (hyF _ (h10 1 h11) y₀ hy₀ hby₀).2 h11
  have hside : ∀ p ∈ sq, |p.1| = 1 → ∀ y ∈ straightBand i, β (b p) = (y : OnePoint E3) →
      squareChart i (vertProj y) 0 = ε * p.1 := by
    have key : ∀ p ∈ sq, |p.1| = 1 → ∀ p' ∈ sq, |p'.1| = 1 → ∀ y ∈ straightBand i,
        β (b p) = (y : OnePoint E3) → ∀ y' ∈ straightBand i, β (b p') = (y' : OnePoint E3) →
        squareChart i (vertProj y) 0 = squareChart i (vertProj y') 0 → p.1 = p'.1 := by
      intro p hp hp1 p' hp' hp1' y hy hby y' hy' hby' h
      have h1 := mul_pos_of_end hF₀ hβ hW hu hu0 ⟨(hbF p hp).2 hp1, hbW p hp⟩
        ⟨(hbF p' hp').2 hp1', hbW p' hp'⟩ hby hby' h
      have h2 := mul_pos (hub p hp hp1) (hub p' hp' hp1')
      refine (abs_eq_abs.1 (hp1.trans hp1'.symm)).resolve_right fun h3 => ?_
      rw [h3] at h2
      nlinarith [mul_nonneg (sq_nonneg p'.1) h1.le]
    intro p hp hp1 y hy' hby
    obtain ⟨y₁, hy₁, hby₁⟩ := hy _ (h10 (-1) (by norm_num))
    have h1 := (hyF p hp y hy' hby).2 hp1
    have h2 := (hyF _ (h10 (-1) (by norm_num)) y₁ hy₁ hby₁).2 (by norm_num)
    have h3 : squareChart i (vertProj y₁) 0 = -ε :=
      (abs_eq_abs.1 (h2.trans hε1.symm)).resolve_left fun h => by
        have := key _ (h10 (-1) (by norm_num)) (by norm_num) _ (h10 1 h11) h11 _ hy₁ hby₁ _ hy₀ hby₀ h
        norm_num at this
    rcases abs_eq_abs.1 (h1.trans hε1.symm) with h | h
    · rw [key p hp hp1 _ (h10 1 h11) h11 _ hy' hby _ hy₀ hby₀ h, mul_one, h]
    · rw [key p hp hp1 _ (h10 (-1) (by norm_num)) (by norm_num) _ hy' hby _ hy₁ hby₁ (h.trans h3.symm),
        mul_neg_one, h]
  have hεε : ε * ε = 1 := by rw [← abs_mul_abs_self, hε1, one_mul]
  -- the coordinates in which the ends have the right signs
  let φ : E2 → ℝ × ℝ := fun z => (ε * z 0, z 1)
  have hφ : Continuous φ := by fun_prop
  have hε : ∀ z : E2, |(φ z).1| = |z 0| := fun z => by rw [abs_mul, hε1, one_mul]
  have hφsq : ∀ z ∈ unitSquare, φ z ∈ sq := fun z hz =>
    ⟨abs_le.1 ((hε z).trans_le hz.1), abs_le.1 hz.2⟩
  have himg : (fun z => b (φ z)) '' unitSquare = b '' sq := by
    rw [← image_image b φ]
    refine congrArg (b '' ·) (Subset.antisymm (image_subset_iff.2 hφsq) fun p hp => ?_)
    refine ⟨planePoint (ε * p.1) p.2, ⟨?_, abs_le.2 hp.2⟩, Prod.ext ?_ rfl⟩
    · show |ε * p.1| ≤ 1
      rw [abs_mul, hε1, one_mul]
      exact abs_le.2 hp.1
    · show ε * (ε * p.1) = p.1
      rw [← mul_assoc, hεε, one_mul]
  have hbc : ContinuousOn (fun z => b (φ z)) unitSquare := hb.comp hφ.continuousOn hφsq
  choose! y hyS hby using hy
  have hfin : ∀ z ∈ unitSquare, finitePart (β (b (φ z))) = y (φ z) := fun z hz => by
    rw [hby _ (hφsq z hz), finitePart_coe]
  have hyc : ContinuousOn (fun z => finitePart (β (b (φ z)))) unitSquare := fun z hz =>
    ContinuousAt.comp_continuousWithinAt (g := finitePart)
      (continuousAt_finitePart (hby _ (hφsq z hz) ▸ OnePoint.coe_ne_infty _))
      (β.continuous.comp_continuousOn (OnePoint.continuous_coe.comp_continuousOn hbc) z hz)
  obtain ⟨X, C, hX, hX0, hC, hXF, hX1⟩ := exists_strip_position hF₀ hβ (i := i)
    (b := fun z => b (φ z)) (ρ := fun z => vertProj (finitePart (β (b (φ z)))))
    hbc (continuous_vertProj.comp_continuousOn hyc)
    (fun z hz w hw h => by
      simp only [hfin z hz, hfin w hw] at h
      have h1 : y (φ z) = y (φ w) := eq_of_vertProj_eq_of_height_eq h
        ((hyS _ (hφsq z hz)).1.trans (hyS _ (hφsq w hw)).1.symm)
      have h2 : φ z = φ w := hbi (hφsq z hz) (hφsq w hw) (OnePoint.coe_injective (β.injective
        ((hby _ (hφsq z hz)).trans ((congrArg _ h1).trans (hby _ (hφsq w hw)).symm))))
      have h3 : ε ≠ 0 := left_ne_zero_of_mul_eq_one hεε
      ext k
      fin_cases k
      exacts [mul_left_cancel₀ h3 (Prod.ext_iff.1 h2).1, (Prod.ext_iff.1 h2).2])
    (fun z hz => ⟨_, hby _ (hφsq z hz), by simp only [hfin z hz]⟩)
    (fun z hz h0 => by
      have h1 := hyS _ (hφsq z hz)
      simp only [hfin z hz]
      refine (mem_openSquare_iff i _).2 ⟨lt_of_le_of_ne h1.2.1 fun h => ?_,
        h1.2.2.trans_lt (by norm_num)⟩
      exact h0.ne ((hε z).symm.trans ((hyF _ (hφsq z hz) _ h1 (hby _ (hφsq z hz))).1 h)))
    (fun z hz h0 => by
      have h1 := hyS _ (hφsq z hz)
      simp only [hfin z hz]
      refine ⟨?_, h1.2.2.trans_lt (by norm_num)⟩
      rw [hside _ (hφsq z hz) ((hε z).trans h0) _ h1 (hby _ (hφsq z hz))]
      show ε * (ε * z 0) = z 0
      rw [← mul_assoc, hεε, one_mul])
    (fun z hz h0 => (hbF _ (hφsq z hz)).2 ((hε z).trans h0))
  exact ⟨X, C, hX, hX0, hC, hXF, himg ▸ hX1⟩

/-- **The position of bands inside the strips of saddles.**  One homeomorphism `β` of the unit sphere
of `ℝ⁴` serves for all planar isotopies from the frame `F` of `J` that are followed by a saddle of
either band: it is the first of homeomorphisms that carry the links of the isotopy to the link of the
frame `F₀`, the last of which carries a given band inside the strip of the saddle to the straight
band. -/
theorem exists_sphere_strip_position (hF₀ : HasSquareFace F₀) (F : Frame knotCode) :
    ∃ β : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      β '' (stereoInv '' F.link.carrier) = stereoInv '' F₀.link.carrier ∧
      ∀ (i : Fin 2) (F' : Frame knotCode) (I : LinkCobordism F.link F'.link)
        (G : Frame (bandCode i)) (E : LinkCobordism F'.link G.link) (e : E2 ≃ᵃ[ℝ] E2) (h τ : ℝ)
        (γ : ℝ → ℝ → ℝ) (b : ℝ × ℝ → E3) (u : E2 → ℝ),
        IsPlanarIsotopy F F' I → IsSaddleAt F' G E (bandStep i) e h τ γ →
        ContinuousOn b (Icc (-1) 1 ×ˢ Icc (-1) 1) → InjOn b (Icc (-1) 1 ×ˢ Icc (-1) 1) →
        (∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
          b p 2 = h ∧ vertProj (b p) ∈ e '' stripShape fun q => γ q 0) →
        (∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, b p ∈ F'.link.carrier ↔ |p.1| = 1) →
        Continuous u → (∀ x ∈ F'.link.carrier, vertProj x ∈ e '' unitSquare → u (vertProj x) ≠ 0) →
        (∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, |p.1| = 1 → 0 < p.1 * u (vertProj (b p))) →
        ∃ Θ : unitInterval →
            (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
          IsFamily Θ ∧ Θ 0 = β ∧
          (∀ t, Θ t '' (stereoInv '' {x | (x, (t : ℝ)) ∈ I.carrier}) =
            stereoInv '' F₀.link.carrier) ∧
          Θ 1 '' (stereoInv '' (b '' Icc (-1) 1 ×ˢ Icc (-1) 1)) = stereoInv '' straightBand i := by
  obtain ⟨β, hβ, h⟩ := exists_band_position hF₀ F
  set c := onePointHomeomorphSphere
  have himg : ∀ {f : OnePoint E3 ≃ₜ OnePoint E3} {A B : Set E3},
      f '' (OnePoint.some '' A) = OnePoint.some '' B →
      c.symm.trans (f.trans c) '' (stereoInv '' A) = stereoInv '' B := by
    intro f A B hf
    have hc : ∀ A : Set E3, stereoInv '' A = c '' (OnePoint.some '' A) := fun A => by
      rw [image_image]
      rfl
    rw [hc, hc, ← hf]
    simp only [image_image]
    refine image_congr fun x _ => ?_
    change c (f (c.symm (c x))) = _
    rw [c.symm_apply_apply]
  refine ⟨c.symm.trans (β.trans c), himg hβ, ?_⟩
  intro i F' I G E e h' τ γ b u hI hE hb hbi hbW hbF hu hu0 hub
  obtain ⟨Θ, hΘ, hΘ0, hΘt, hΘ1⟩ := h i F' I G E e h' τ γ hI hE
  have hF' : {x | (x, ((1 : unitInterval) : ℝ)) ∈ I.carrier} = F'.link.carrier := by
    obtain ⟨ε, hε, ht⟩ := I.top'
    exact Set.ext fun x => (ht 1 (by linarith)).1 x
  obtain ⟨X, C, hX, hX0, hC, hXF, hX1⟩ := exists_straightening_of_subset hF₀ (hF' ▸ hΘt 1) hΘ1 hb hbi
    hbW hbF (u := fun x => u (vertProj x)) (hu.comp continuous_vertProj).continuousOn
    (fun x hx => hu0 x hx.1 (image_mono (fun z hz => hz.1) hx.2.2)) hub
  have h1 := (isFamily_const c.symm).trans ((hΘ.trans
    (isFamily_onePointCongr hX.continuousOn hC)).trans (isFamily_const c))
  refine ⟨_, h1, Homeomorph.ext fun x => ?_, fun t => himg ?_, himg ?_⟩
  · change c ((X 0).onePointCongr (Θ 0 (c.symm x))) = c (β (c.symm x))
    rw [onePointCongr_apply_eq hX0, hΘ0]
  · change (fun x => (X t).onePointCongr (Θ t x)) '' _ = _
    rw [← image_image (X t).onePointCongr (Θ t), hΘt, onePointCongr_image, hXF]
  · change (fun x => (X 1).onePointCongr (Θ 1 x)) '' _ = _
    rw [← image_image (X 1).onePointCongr (Θ 1), hX1]

end FurtherProofs.HaydenSundberg
