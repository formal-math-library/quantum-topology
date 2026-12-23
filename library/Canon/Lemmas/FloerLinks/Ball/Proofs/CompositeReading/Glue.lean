/-
Product coordinates of a composite of morphisms of linked balls.
-/
import Canon.Lemmas.FloerLinks.Ball.CompositeExists
import Canon.Lemmas.FloerLinks.Ball.CompositeReading.Collars
import Canon.Lemmas.FloerLinks.Ball.Coordinate

/-!
# Coordinates of a composite

Matched product coordinates of two morphisms, the first carried into the outer ball, glue to
product coordinates of a composite, in which the middle sphere has the height one half.  In each
half the surface of the composite is that of the morphism.

## Main definitions and results

* `FloerLinks.Ball.gluedCoordinates`: two coordinates, each at double speed.
* `FloerLinks.Ball.mem_composite_lower`, `FloerLinks.Ball.mem_composite_upper`: the surface
  in the two halves.
* `FloerLinks.Ball.isAnnulusChart_gluedCoordinates`: they are coordinates of the composite.
* `FloerLinks.Ball.exists_isComposite_gluedCoordinates`: some composite has such coordinates.
-/

open FoamCat Knot Set Filter Metric Module Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerLinks.Ball

open LinkedBall

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The first coordinates below the height one half and the second above it, each at double
speed. -/
def gluedCoordinates {A W : Type*} (Φ Φ' : A × ℝ → W) (q : A × ℝ) : W :=
  if q.2 ≤ 1 / 2 then Φ (q.1, 2 * q.2) else Φ' (q.1, 2 * q.2 - 1)

/-- The lower half of glued coordinates. -/
theorem gluedCoordinates_lower {A W : Type*} (Φ Φ' : A × ℝ → W) {q : A × ℝ} (h : q.2 ≤ 1 / 2) :
    gluedCoordinates Φ Φ' q = Φ (q.1, 2 * q.2) := if_pos h

/-- The upper half of glued coordinates that agree in the middle. -/
theorem gluedCoordinates_upper {A W : Type*} {Φ Φ' : A × ℝ → W}
    (h : ∀ p, Φ (p, 1) = Φ' (p, 0)) {q : A × ℝ} (hq : 1 / 2 ≤ q.2) :
    gluedCoordinates Φ Φ' q = Φ' (q.1, 2 * q.2 - 1) := by
  rcases hq.lt_or_eq with hlt | heq
  · exact if_neg hlt.not_ge
  · rw [gluedCoordinates, if_pos heq.ge, ← heq]
    norm_num [h]

variable {X Y Z : BallLink} {f : BallCobordism X Y} {g : BallCobordism Y Z}
  {h : BallCobordism X Z} {φ : Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space}
  {Θ : sphere (0 : E4) 1 × ℝ → Y.space} {Θ' : sphere (0 : E4) 1 × ℝ → Z.space}

/-- A point carried in by the inner morphism lies outside the middle ball only on its sphere. -/
theorem mem_boundary_of_carried (hbd : ∀ y ∈ (𝓡∂ 4).boundary Y.space, φ y = y) {y : Y.space}
    (hy : g.embedding (φ y) ∈ (g.embedding '' (𝓡∂ 4).interior Y.space)ᶜ) :
    y ∈ (𝓡∂ 4).boundary Y.space := by
  have hb : φ y ∈ (𝓡∂ 4).boundary Y.space := by
    rw [← ModelWithCorners.compl_interior]
    exact fun hi => hy (mem_image_of_mem _ hi)
  exact φ.injective (hbd _ hb) ▸ hb

/-- The inner half of the surface of a composite. -/
theorem mem_composite_lower (hbd : ∀ y ∈ (𝓡∂ 4).boundary Y.space, φ y = y)
    (hcar : h.surface.carrier =
      g.surface.carrier ∪ (fun y => g.embedding (φ y)) '' f.surface.carrier) (y : Y.space) :
    g.embedding (φ y) ∈ h.surface.carrier ↔ y ∈ f.surface.carrier := by
  rw [hcar]
  refine ⟨?_, fun hy => Or.inr ⟨y, hy, rfl⟩⟩
  rintro (hy | ⟨z, hz, hze⟩)
  · have hb := mem_boundary_of_carried hbd (g.surface_subset' hy)
    rw [hbd y hb] at hy
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 ((carrier_inter_of_collared g.collar_inner' (fun i t =>
      mem_image_of_mem _ (Y.link_subset_boundary' (mem_iUnion.2 ⟨i, t, rfl⟩)))).le
        ⟨hy, mem_image_of_mem _ hb⟩)
    rw [← g.injective_embedding' ht]
    exact ((carrier_inter_of_collared f.collar_outer' (fun i t =>
      Y.link_subset_boundary' (mem_iUnion.2 ⟨i, t, rfl⟩))).ge (mem_iUnion.2 ⟨i, t, rfl⟩)).1
  · exact φ.injective (g.injective_embedding' hze) ▸ hz

/-- The outer half of the surface of a composite. -/
theorem mem_composite_upper (hbd : ∀ y ∈ (𝓡∂ 4).boundary Y.space, φ y = y)
    (hcar : h.surface.carrier =
      g.surface.carrier ∪ (fun y => g.embedding (φ y)) '' f.surface.carrier) {z : Z.space}
    (hz : z ∈ (g.embedding '' (𝓡∂ 4).interior Y.space)ᶜ) :
    z ∈ h.surface.carrier ↔ z ∈ g.surface.carrier := by
  rw [hcar]
  refine ⟨?_, Or.inl⟩
  rintro (hz' | ⟨y, hy, rfl⟩)
  · exact hz'
  · have hb := mem_boundary_of_carried hbd hz
    simp only [hbd y hb]
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 ((carrier_inter_of_collared f.collar_outer' (fun i t =>
      Y.link_subset_boundary' (mem_iUnion.2 ⟨i, t, rfl⟩))).le ⟨hy, hb⟩)
    rw [← ht]
    exact ((carrier_inter_of_collared g.collar_inner' (fun i t =>
      mem_image_of_mem _ (Y.link_subset_boundary' (mem_iUnion.2 ⟨i, t, rfl⟩)))).ge
        (mem_iUnion.2 ⟨i, t, rfl⟩)).1

/-- **Coordinates of a composite.**  Matched coordinates of two morphisms that form one smooth
collar of the middle sphere glue to coordinates of their composite. -/
theorem isAnnulusChart_gluedCoordinates (hΘ : f.IsAnnulusChart Θ) (hΘ' : g.IsAnnulusChart Θ')
    (hmatch : ∀ p, g.embedding (Θ (p, 1)) = Θ' (p, 0))
    (hemb : ∀ x, h.embedding x = g.embedding (f.embedding x))
    (hcar : h.surface.carrier =
      g.surface.carrier ∪ (fun y => g.embedding (φ y)) '' f.surface.carrier)
    (hbd : ∀ y ∈ (𝓡∂ 4).boundary Y.space, φ y = y)
    (hfix : ∀ x, φ (f.embedding x) = f.embedding x) {δ : ℝ} (hδ : 0 < δ)
    {H : sphere (0 : E4) 1 × ℝ → Z.space}
    (hH : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ H (univ ×ˢ Ioo (-δ) δ))
    (hHv : ∀ p, ∀ τ ∈ Ico 0 δ,
      H (p, -τ) = g.embedding (φ (Θ (p, -1 * τ + 1))) ∧ H (p, τ) = Θ' (p, τ)) :
    h.IsAnnulusChart (gluedCoordinates (fun q => g.embedding (φ (Θ q))) Θ') := by
  set ψ : Y.space → Z.space := fun y => g.embedding (φ y) with hψ
  set G := gluedCoordinates (fun q => g.embedding (φ (Θ q))) Θ' with hG
  obtain ⟨hs, hinj, hd, himg, htop, hbot, εf, hεf, hprod⟩ := hΘ
  obtain ⟨hs', hinj', hd', himg', htop', hbot', εg, hεg, hprod'⟩ := hΘ'
  have hΘb : ∀ p, Θ (p, 1) ∈ (𝓡∂ 4).boundary Y.space := fun p => htop.2.2.1 ▸ mem_range_self p
  have hagree : ∀ p, g.embedding (φ (Θ (p, 1))) = Θ' (p, 0) := fun p => by
    rw [hbd _ (hΘb p), hmatch]
  have hlo : ∀ {q : sphere (0 : E4) 1 × ℝ}, q.2 ≤ 1 / 2 → G q = ψ (Θ (q.1, 2 * q.2)) :=
    fun hq => gluedCoordinates_lower _ _ hq
  have hup : ∀ {q : sphere (0 : E4) 1 × ℝ}, 1 / 2 ≤ q.2 → G q = Θ' (q.1, 2 * q.2 - 1) :=
    fun hq => gluedCoordinates_upper hagree hq
  have hψs : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ ψ := g.contMDiff_embedding'.comp φ.contMDiff
  have hψi : Injective ψ := g.injective_embedding'.comp φ.injective
  have hψd : ∀ y, Bijective (mfderiv (𝓡∂ 4) (𝓡∂ 4) ψ y) := fun y => by
    rw [show ψ = g.embedding ∘ φ from rfl, mfderiv_comp y
      ((g.contMDiff_embedding' _).mdifferentiableAt (by simp))
      ((φ.contMDiff y).mdifferentiableAt (by simp))]
    exact (bijective_mfderiv_embedding g _).comp
      (φ.mfderivToContinuousLinearEquiv (by simp) y).bijective
  have hmlo : MapsTo (fun t => 2 * t + 0) (Icc (0 : ℝ) (1 / 2)) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmup : MapsTo (fun t => 2 * t + -1) (Icc (1 / 2 : ℝ) 1) (Icc 0 1) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hloD : ∀ (p : sphere (0 : E4) 1) (t : ℝ), 0 ≤ t → t ≤ 1 / 2 →
      (p, 2 * t) ∈ (univ : Set (sphere (0 : E4) 1)) ×ˢ Icc (0 : ℝ) 1 := fun p t h0 h1 =>
    ⟨mem_univ _, by linarith, by linarith⟩
  have hupD : ∀ (p : sphere (0 : E4) 1) (t : ℝ), 1 / 2 ≤ t → t ≤ 1 →
      (p, 2 * t - 1) ∈ (univ : Set (sphere (0 : E4) 1)) ×ˢ Icc (0 : ℝ) 1 := fun p t h0 h1 =>
    ⟨mem_univ _, by linarith, by linarith⟩
  -- a lower point outside the middle ball is at the height one half
  have hkey : ∀ (p : sphere (0 : E4) 1) (t : ℝ), 0 ≤ t → t ≤ 1 / 2 →
      ψ (Θ (p, 2 * t)) ∈ (g.embedding '' (𝓡∂ 4).interior Y.space)ᶜ → t = 1 / 2 := by
    intro p t h0 h1 hm
    obtain ⟨p', hp'⟩ := htop.2.2.1.ge (mem_boundary_of_carried hbd hm)
    have h2 := congrArg Prod.snd (hinj (hloD p t h0 h1)
      ⟨mem_univ p', zero_le_one, le_rfl⟩ hp'.symm)
    simp only at h2
    linarith
  have hsmooth : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞ G (univ ×ˢ Icc 0 1) := by
    rintro ⟨p, t⟩ ⟨-, ht0, ht1⟩
    rcases lt_trichotomy t (1 / 2) with ht | rfl | ht
    · have hc : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞
          (fun q : sphere (0 : E4) 1 × ℝ => ψ (Θ (q.1, 2 * q.2))) (univ ×ˢ Icc 0 (1 / 2)) := by
        have h1 := hs.comp (contMDiff_heightChange 2 0).contMDiffOn
          fun q (hq : q ∈ (univ : Set (sphere (0 : E4) 1)) ×ˢ Icc (0 : ℝ) (1 / 2)) =>
            ⟨mem_univ _, hmlo hq.2⟩
        simp only [add_zero] at h1
        exact hψs.comp_contMDiffOn h1
      refine ((hc.congr fun q hq => hlo hq.2.2)
          (p, t) ⟨mem_univ _, ht0, ht.le⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.2 ⟨univ ×ˢ Iio (1 / 2), isOpen_univ.prod isOpen_Iio, ⟨mem_univ _, ht⟩,
          fun q hq => ⟨mem_univ _, hq.2.2.1, hq.1.2.le⟩⟩)
    · have h1 : ContMDiffAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞
          (fun q : sphere (0 : E4) 1 × ℝ => H (q.1, 2 * q.2 + -1)) (p, 1 / 2) :=
        (hH.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
          ⟨mem_univ _, by norm_num [hδ], by norm_num [hδ]⟩)).comp (p, (1 / 2 : ℝ))
          (contMDiff_heightChange 2 (-1) _)
      refine (h1.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [(isOpen_univ.prod
          (isOpen_Ioo (a := 1 / 2 - δ / 2) (b := 1 / 2 + δ / 2))).mem_nhds
        (show (p, (1 / 2 : ℝ)) ∈ univ ×ˢ Ioo (1 / 2 - δ / 2) (1 / 2 + δ / 2) from
          ⟨mem_univ _, by linarith, by linarith⟩)] with q hq
      rcases le_total q.2 (1 / 2) with h2 | h2
      · rw [hlo h2]
        have h3 := (hHv q.1 (1 - 2 * q.2) ⟨by linarith, by linarith [hq.2.1]⟩).1
        rw [show -(1 - 2 * q.2) = 2 * q.2 + -1 by ring,
          show -1 * (1 - 2 * q.2) + 1 = 2 * q.2 by ring] at h3
        exact h3.symm
      · rw [hup h2, ← (hHv q.1 (2 * q.2 - 1) ⟨by linarith, by linarith [hq.2.2]⟩).2, sub_eq_add_neg]
    · have hc : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) ∞
          (fun q : sphere (0 : E4) 1 × ℝ => Θ' (q.1, 2 * q.2 + -1)) (univ ×ˢ Icc (1 / 2) 1) :=
        hs'.comp (contMDiff_heightChange 2 (-1)).contMDiffOn fun q hq => ⟨mem_univ _, hmup hq.2⟩
      refine ((hc.congr fun q hq => (hup hq.2.1).trans (by rw [sub_eq_add_neg])) (p, t)
        ⟨mem_univ _, ht.le, ht1⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.2 ⟨univ ×ˢ Ioi (1 / 2), isOpen_univ.prod isOpen_Ioi, ⟨mem_univ _, ht⟩,
          fun q hq => ⟨mem_univ _, hq.1.2.le, hq.2.2.2⟩⟩)
  -- the differential within a half is that of the coordinates
  have hhalf : ∀ {a b : ℝ} {F : sphere (0 : E4) 1 × ℝ → Z.space}, a < b → 0 ≤ a → b ≤ 1 →
      (∀ q ∈ (univ : Set (sphere (0 : E4) 1)) ×ˢ Icc a b, G q = F q) →
      ∀ q ∈ (univ : Set (sphere (0 : E4) 1)) ×ˢ Icc a b,
        mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) G (univ ×ˢ Icc 0 1) q =
          mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) F (univ ×ˢ Icc a b) q := by
    intro a b F hab ha hb heq q hq
    rw [← mfderivWithin_congr heq (heq q hq)]
    exact (mfderivWithin_subset (prod_mono subset_rfl (Icc_subset_Icc ha hb))
      ((uniqueMDiffWithinAt_univ _).prod
        (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc hab _ hq.2)))
      ((hsmooth q ⟨mem_univ _, Icc_subset_Icc ha hb hq.2⟩).mdifferentiableWithinAt (by simp))).symm
  have hbij : ∀ q ∈ (univ : Set (sphere (0 : E4) 1)) ×ˢ Icc (0 : ℝ) 1,
      Bijective (mfderivWithin ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) G (univ ×ˢ Icc 0 1) q) := by
    intro q hq
    rcases le_total q.2 (1 / 2) with h2 | h2
    · have hq' : q ∈ (univ : Set (sphere (0 : E4) 1)) ×ˢ Icc (0 : ℝ) (1 / 2) :=
        ⟨mem_univ _, hq.2.1, h2⟩
      have hu := (uniqueMDiffWithinAt_univ (𝓡 3) (x := q.1)).prod
        (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
          (uniqueDiffOn_Icc (show (0 : ℝ) < 1 / 2 by norm_num) _ hq'.2))
      have hr := hasMFDerivWithinAt_rescale (a := 2) (b := 0) hs hmlo hq'.2
      have hb1 := bijective_mfderivWithin_rescale (a := 2) (b := 0) hs hd two_ne_zero hmlo
        (uniqueDiffOn_Icc (by norm_num)) hq'.2
      rw [hr.mfderivWithin hu] at hb1
      rw [hhalf (F := ψ ∘ fun r : sphere (0 : E4) 1 × ℝ => Θ (r.1, 2 * r.2 + 0)) (by norm_num)
        le_rfl (by norm_num) (fun r hr' => by rw [hlo hr'.2.2, comp_apply, add_zero]) q hq',
        (((hψs _).mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt q
          hr).mfderivWithin hu]
      exact (hψd _).comp hb1
    · have hq' : q ∈ (univ : Set (sphere (0 : E4) 1)) ×ˢ Icc (1 / 2 : ℝ) 1 :=
        ⟨mem_univ _, h2, hq.2.2⟩
      rw [hhalf (F := fun r : sphere (0 : E4) 1 × ℝ => Θ' (r.1, 2 * r.2 + -1)) (by norm_num)
        (by norm_num) le_rfl (fun r hr => (hup hr.2.1).trans (by rw [sub_eq_add_neg])) q hq']
      exact bijective_mfderivWithin_rescale hs' hd' two_ne_zero hmup
        (uniqueDiffOn_Icc (by norm_num)) hq'.2
  have hΘ0 : ∀ p, ∃ x ∈ (𝓡∂ 4).boundary X.space, f.embedding x = Θ (p, 0) := fun p =>
    hbot.le (mem_image_of_mem Θ (show (p, (0 : ℝ)) ∈ univ ×ˢ {0} from ⟨mem_univ _, rfl⟩))
  have hG0 : ∀ p, G (p, 0) = g.embedding (Θ (p, 0)) := fun p => by
    obtain ⟨x, -, hx⟩ := hΘ0 p
    rw [hlo (by norm_num)]
    simp only [hψ, mul_zero]
    rw [← hx, hfix]
  have hG1 : ∀ p, G (p, 1) = Θ' (p, 1) := fun p => by rw [hup (by norm_num)]; norm_num
  refine ⟨hsmooth, ?_, hbij, ?_, ?_, ?_, min (min εf εg / 2) (1 / 4), by positivity,
    fun p t ht => ⟨fun hlt => ?_, fun hgt => ?_⟩⟩
  · -- injective
    have hmid : ∀ q ∈ (univ : Set (sphere (0 : E4) 1)) ×ˢ Icc (0 : ℝ) 1, q.2 ≤ 1 / 2 →
        ∀ q' ∈ (univ : Set (sphere (0 : E4) 1)) ×ˢ Icc (0 : ℝ) 1, 1 / 2 ≤ q'.2 →
          G q = G q' → q.2 = 1 / 2 := fun q hq h1 q' hq' h2 he => by
      refine hkey q.1 q.2 hq.2.1 h1 ?_
      rw [← hlo h1, he, hup h2]
      exact himg'.le (mem_image_of_mem _ (hupD _ _ h2 hq'.2.2))
    have hcase : ∀ q ∈ (univ : Set (sphere (0 : E4) 1)) ×ˢ Icc (0 : ℝ) 1, 1 / 2 ≤ q.2 →
        ∀ q' ∈ (univ : Set (sphere (0 : E4) 1)) ×ˢ Icc (0 : ℝ) 1, 1 / 2 ≤ q'.2 →
          G q = G q' → q = q' := fun q hq h1 q' hq' h2 he => by
      rw [hup h1, hup h2] at he
      have h := hinj' (hupD _ _ h1 hq.2.2) (hupD _ _ h2 hq'.2.2) he
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (by linarith [h.2])
    intro q hq q' hq' he
    rcases le_or_gt q.2 (1 / 2) with h1 | h1 <;> rcases le_or_gt q'.2 (1 / 2) with h2 | h2
    · rw [hlo h1, hlo h2] at he
      have h := hinj (hloD _ _ hq.2.1 h1) (hloD _ _ hq'.2.1 h2) (hψi he)
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (by linarith [h.2])
    · exact hcase q hq (hmid q hq h1 q' hq' h2.le he).ge q' hq' h2.le he
    · exact hcase q hq h1.le q' hq' (hmid q' hq' h2 q hq h1.le he.symm).ge he
    · exact hcase q hq h1.le q' hq' h2.le he
  · -- the image
    refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩ ⟨x, hx, hxe⟩
      rw [hemb] at hxe
      rcases le_total t (1 / 2) with h1 | h1
      · rw [hlo h1] at hxe
        exact himg.le (mem_image_of_mem Θ (hloD p t ht.1 h1))
          ⟨x, hx, φ.injective ((hfix x).trans (g.injective_embedding' hxe))⟩
      · rw [hup h1] at hxe
        exact himg'.le (mem_image_of_mem Θ' (hupD p t h1 ht.2))
          ⟨f.embedding x, f.range_subset_interior' (mem_range_self x), hxe⟩
    · by_cases hz' : z ∈ g.embedding '' (𝓡∂ 4).interior Y.space
      · obtain ⟨y, -, rfl⟩ := hz'
        obtain ⟨⟨p, t⟩, ⟨-, ht⟩, hpt⟩ : φ.symm y ∈ Θ '' (univ ×ˢ Icc 0 1) := by
          rw [himg]
          rintro ⟨x, hx, hxe⟩
          refine hz ⟨x, hx, ?_⟩
          rw [hemb, ← hfix, hxe, φ.apply_symm_apply]
        refine ⟨(p, t / 2), ⟨mem_univ _, by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
        rw [hlo (by linarith [ht.2] : t / 2 ≤ 1 / 2)]
        simp only [hψ]
        rw [show 2 * (t / 2) = t by ring, hpt, φ.apply_symm_apply]
      · obtain ⟨⟨p, t⟩, ⟨-, ht⟩, hpt⟩ := himg'.ge hz'
        refine ⟨(p, (t + 1) / 2), ⟨mem_univ _, by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
        rw [hup (by linarith [ht.1] : 1 / 2 ≤ (t + 1) / 2)]
        simp only
        rw [show 2 * ((t + 1) / 2) - 1 = t by ring, hpt]
  · rwa [show (fun p => G (p, 1)) = fun p => Θ' (p, 1) from funext hG1]
  · -- the bottom
    have he : ∀ A : Set X.space, h.embedding '' A = g.embedding '' (f.embedding '' A) := fun A => by
      rw [image_image]
      exact image_congr fun x _ => hemb x
    rw [he, ← hbot, image_image]
    exact image_congr fun q hq => by
      obtain ⟨p, t⟩ := q
      obtain rfl : t = 0 := hq.2
      exact hG0 p
  · -- near the inner sphere
    have hl : t < min εf εg / 2 := hlt.trans_le (min_le_left _ _)
    rw [hlo (by linarith [hlt.trans_le (min_le_right _ _)] : t ≤ 1 / 2),
      mem_composite_lower hbd hcar, (hprod p _ ⟨by linarith [ht.1],
        by linarith [hlt.trans_le (min_le_right _ _)]⟩).1 (by linarith [min_le_left εf εg]), hG0]
    constructor
    · rintro ⟨x, hx, hxe⟩
      exact ⟨x, hx, (hemb x).trans (congrArg g.embedding hxe)⟩
    · rintro ⟨x, hx, hxe⟩
      exact ⟨x, hx, g.injective_embedding' ((hemb x).symm.trans hxe)⟩
  · -- near the outer sphere
    have h1 : 1 / 2 ≤ t := by linarith [min_le_right (min εf εg / 2) (1 / 4 : ℝ)]
    rw [hup h1, mem_composite_upper hbd hcar (himg'.le (mem_image_of_mem _ (hupD p t h1 ht.2))),
      hG1]
    exact (hprod' p _ (hupD p t h1 ht.2).2).2
      (by linarith [min_le_left (min εf εg / 2) (1 / 4 : ℝ), min_le_right εf εg])

/-- **Some composite has glued coordinates.**  Two matched coordinates are the two halves of those
of a composite, after a change of the middle ball that fixes its sphere and the inner ball. -/
theorem exists_isComposite_gluedCoordinates (hΘ : f.IsAnnulusChart Θ) (hΘ' : g.IsAnnulusChart Θ')
    (hmatch : ∀ p, g.embedding (Θ (p, 1)) = Θ' (p, 0)) :
    ∃ (h : BallCobordism X Z) (φ : Y.space ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ Y.space),
      BallCobordism.IsComposite h f g ∧ (∀ x, h.embedding x = g.embedding (f.embedding x)) ∧
      h.surface.carrier = g.surface.carrier ∪ (fun y => g.embedding (φ y)) '' f.surface.carrier ∧
      h.surface.frames = g.surface.frames ∪
        Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) fun y => g.embedding (φ y))
          (tangentMap (𝓡∂ 4) (𝓡∂ 4) fun y => g.embedding (φ y)) '' f.surface.frames ∧
      (∀ y ∈ (𝓡∂ 4).boundary Y.space, φ y = y) ∧ (∀ x, φ (f.embedding x) = f.embedding x) ∧
      (∀ p, g.embedding (φ (Θ (p, 1))) = Θ' (p, 0)) ∧
      h.IsAnnulusChart (gluedCoordinates (fun q => g.embedding (φ (Θ q))) Θ') := by
  obtain ⟨εf, hεf, -, f1, f2, f3, f4, f7, f8⟩ := exists_top_collar hΘ
  obtain ⟨εg, hεg, -, g1, g2, g3, g4, g5, g7, g8⟩ := exists_bottom_collar hΘ'
  obtain ⟨h, φ, hcomp, hemb, hcar, hfr, hbd, hfix, hcollar⟩ :=
    exists_isComposite_of_collars (X := X) f g hεf f1 f2 f3 f4 f7 f8 hεg g1 g2 g3 g4 g5 g7 g8
  obtain ⟨δ, hδ, H, hH, hHv⟩ := hcollar fun p => by
    simp only [mul_zero, zero_add]
    exact hmatch p
  refine ⟨h, φ, hcomp, hemb, hcar, hfr, hbd, hfix, fun p => ?_,
    isAnnulusChart_gluedCoordinates hΘ hΘ' hmatch hemb hcar hbd hfix hδ hH hHv⟩
  rw [hbd _ (hΘ.2.2.2.2.1.2.2.1 ▸ mem_range_self p), hmatch]

end FloerLinks.Ball

end
