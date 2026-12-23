/-
Births and deaths of circles with a tube between them.
-/
import Canon.Lemmas.Manifold.PolarLocalDiffeomorph
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Nested
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.SmallCircle
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.StillTubes
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.StrandCircle

/-!
# Tubes between births and deaths

A circle is born in the plane, a tube from a point of it acts, and the circle dies.  The composite
of the maps is the identity up to sign, and the map of the tube passes through the group of the link
without the circle.

A small circle beside the marked point gives the same maps, as nested discs have inverse maps.  In a
chart in which the small circle and the strand over it lie in one plane, the tube is a saddle and
its inverse, and the saddles cancel with the birth and the death of the circle.

## Main results

* `FurtherProofs.SingularCube.IsColumn.exists_death_tube_birth`: a small circle.
* `FurtherProofs.SingularCube.PlaneTubes.exists_death_tube_birth`: all circles.
-/

open Set Filter Function Manifold Jordan
open Real (smoothTransition)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

/-! ### Small circles -/

section Column

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {U K : Set Y}
  {κ l : ℂ × ℝ → Y} {V S : Set ℂ} {e : ℂ → ℂ}

/-- The plane of one chart in the plane of another one. -/
theorem IsChartOff.isLocalDiffeomorph_of_eq (hκ : IsChartOff U κ) (hl : IsChartOff U l)
    (he : ∀ z, l (z, 0) = κ (e z, 0)) : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e := by
  have h0 (z : ℂ) : ∃ h : ℂ × ℝ → ℂ × ℝ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ h (z, 0) ∧
      ∀ᶠ w in 𝓝 z, h (w, 0) = (e w, 0) := by
    have hz := hκ.isLocalDiffeomorph (e z, 0)
    refine ⟨hz.localInverse ∘ l, .comp _ _ (hl.isLocalDiffeomorph _)
      (he z ▸ hz.localInverse_isLocalDiffeomorphAt), ?_⟩
    have h1 : ∀ᶠ q in 𝓝 (z, (0 : ℝ)), l q ∈ hz.localInverse.source :=
      hl.isLocalDiffeomorph.contMDiff.continuous.continuousAt.eventually
        (hz.localInverse_open_source.mem_nhds (he z ▸ hz.localInverse_mem_source))
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually h1] with w hw
    exact hκ.injective ((hz.localInverse_right_inv hw).trans (he w))
  have hc : ContDiff ℝ ∞ e := contDiff_iff_contDiffAt.2 fun z => by
    obtain ⟨h, hh, h1⟩ := h0 z
    refine ((contDiffAt_fst.comp (z, (0 : ℝ)) hh.contMDiffAt.contDiffAt).comp z
      (contDiff_prodMk_left (0 : ℝ)).contDiffAt).congr_of_eventuallyEq ?_
    exact h1.mono fun w hw => (congrArg Prod.fst hw).symm
  intro z
  obtain ⟨h, hh, h1⟩ := h0 z
  have hd := (hc.differentiable (by simp) z).hasFDerivAt
  refine isLocalDiffeomorphAt_of_hasFDerivAt_bijective (.of_forall fun _ => hc.contDiffAt) hd ?_
  have h2 : Injective (fderiv ℝ e z) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h3 := HasFDerivAt.comp (f := fun w : ℂ => (w, (0 : ℝ))) z
      (hh.contMDiffAt.contDiffAt.differentiableAt (by simp)).hasFDerivAt
      (hasFDerivAt_prodMk_left z (0 : ℝ))
    have h4 := (h3.congr_of_eventuallyEq (h1.mono fun w hw => hw.symm)).unique
      (hd.prodMk (hasFDerivAt_const (0 : ℝ) z))
    have h5 : fderiv ℝ h (z, 0) (v, 0) = (fderiv ℝ e z v, 0) :=
      congrArg (fun L : ℂ →L[ℝ] ℂ × ℝ => L v) h4
    have h6 : Injective (fderiv ℝ h (z, 0)) := by
      rw [← mfderiv_eq_fderiv]
      exact (hh.mfderivToContinuousLinearEquiv (by simp)).injective
    exact congrArg Prod.fst (h6 (h5.trans (by rw [hv, map_zero]; rfl)) : ((v, 0) : ℂ × ℝ) = 0)
  exact ⟨h2, LinearMap.surjective_of_injective (f := (fderiv ℝ e z : ℂ →ₗ[ℝ] ℂ)) h2⟩

/-- **The sides of a column** can be exchanged. -/
theorem IsColumn.exists_reflection (h : IsColumn U K κ V S l) :
    ∃ l', IsColumn U K κ V S l' ∧ (∀ z, columnBand l' (z, 0) = columnBand l (z, 0)) ∧
      ∀ z : ℂ, l' (z, 0) = l (⟨-z.re, z.im⟩, 0) := by
  let g (p : ℂ × ℝ) : ℂ × ℝ := (⟨2 * p.2 - p.1.re, p.1.im⟩, p.2)
  have hg : Involutive g := fun p => by simp [g]
  have hgs : ContDiff ℝ ∞ g := (Complex.equivRealProdCLM.symm.contDiff.comp
    (((contDiff_const.mul contDiff_snd).sub (Complex.reCLM.contDiff.comp contDiff_fst)).prodMk
      (Complex.imCLM.contDiff.comp contDiff_fst))).prodMk contDiff_snd
  let e : (ℂ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℂ × ℝ)⟯ (ℂ × ℝ) :=
    { toFun := g, invFun := g, left_inv := hg, right_inv := hg, contMDiff_toFun := hgs.contMDiff
      contMDiff_invFun := hgs.contMDiff }
  have hl (z : ℂ) : (l ∘ g) (z, 0) = l (⟨-z.re, z.im⟩, 0) := by simp [g]
  refine ⟨l ∘ g, ⟨h.toIsChartOff.comp e.isLocalDiffeomorph e.injective, fun p => ?_, ?_,
    fun {p _} hp => h.eq_zero (p := g p) hp⟩, fun z => ?_, hl⟩
  · rw [comp_apply, h.mem_iff]
    refine and_congr_left fun hp => ?_
    simp only [g, show p.2 = 1 from hp]
    constructor <;> intro h <;> linarith
  · obtain ⟨e, rfl, rfl, he⟩ := h.exists_eq
    have hr : Involutive fun z : ℂ => (⟨-z.re, z.im⟩ : ℂ) := fun z => by simp
    refine ⟨e ∘ fun z => ⟨-z.re, z.im⟩, hr.surjective.range_comp e, ?_,
      fun z => (hl z).trans (he _)⟩
    rw [image_comp, hr.image_eq_preimage_symm]
    simp
  · simp only [columnBand, comp_apply, g]
    congr 3
    ring

variable [T2Space Y] {L₀ : Set Y} {T : LinkGroups U L₀}

/-- **A circle is born beside a strand**, a tube joins them, and the circle dies. -/
theorem IsColumn.exists_death_tube_birth (hl : IsColumn U K κ V S l) (hκ : IsChartOff U κ)
    (hK : Disjoint K (range κ)) (he : ∀ z, l (z, 0) = κ (e z, 0)) {f p : ℂ → ℝ}
    (hp : IsBandDisc (e ∘ bandMap) f p) (hfe : ∀ z, f (e z) < 0)
    {b : T.Group (planeLink κ K (f ⁻¹' {0})) →+ T.Group (planeLink κ K (f ⁻¹' {0} ∪ p ⁻¹' {1}))}
    {d : T.Group (planeLink κ K (f ⁻¹' {0} ∪ p ⁻¹' {1})) →+ T.Group (planeLink κ K (f ⁻¹' {0}))}
    (hb : T.IsGrowth κ _ _ b) (hd : T.IsGrowth κ _ _ d) {θ}
    (hθ : T.IsMap (tubeSurface (columnBand l) (planeLink κ K (f ⁻¹' {0} ∪ p ⁻¹' {1})))
      (-3) 3 _ _ θ) :
    (∃ s : ℤˣ, ∀ x, d (θ (b x)) = s • x) ∧ ∃ s : ℤˣ, ∀ x, θ x = s • θ (b (d (θ x))) := by
  obtain ⟨p₀, hp₀⟩ := exists_isBandDisc (φ := id) (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph
    injective_id contDiff_bandStrand (fun w _ => fderiv_bandStrand_ne_zero w)
    fun w hw => sub_neg_of_lt (lt_of_lt_of_le hw (Real.sqrt_nonneg _))
  have hg := hl.tubeChart
  have hL₁ (q) : tubeChart l q ∈ planeLink κ K (f ⁻¹' {0}) ↔ bandStrand q.1 = 0 ∧ q.2 = 0 := by
    have h1 : (bandMap q.1).re = 1 ↔ bandStrand q.1 = 0 := by
      have h2 : √(1 + q.1.im ^ 2) ≠ 0 := by positivity
      rw [bandStrand, ← bandMap_re q.1, sub_eq_zero, mul_eq_right₀ h2]
      constructor <;> intro h <;> linarith
    rw [← h1]
    constructor
    · rintro (h2 | ⟨z, hz, h2⟩)
      · obtain ⟨h3, h4⟩ := (hl.mem_iff _).1 h2
        refine ⟨h3, ?_⟩
        dsimp only at h3 h4
        rw [h3, smoothTransition.one] at h4
        linarith
      · have h3 := hl.eq_zero h2.symm
        rw [tubeChart, show smoothTransition (bandMap q.1).re + q.2 = 0 from h3, he] at h2
        obtain rfl : z = e (bandMap q.1) := congrArg Prod.fst (hκ.injective h2)
        exact ((hfe _).ne hz).elim
    · rintro ⟨h2, h3⟩
      exact .inl ((hl.mem_iff _).2 ⟨h2, by simp [h2, h3]⟩)
  have hL' (y) : y ∈ planeLink κ K (f ⁻¹' {0} ∪ p ⁻¹' {1}) ↔
      y ∈ planeLink κ K (f ⁻¹' {0}) ∨ ∃ z, κ (z, 0) = y ∧ p z = 1 := by
    simp only [planeLink, image_union, mem_union, or_assoc, mem_image, mem_preimage,
      mem_singleton_iff, and_comm]
  -- the same disc in both charts
  have hpp (r) (hr : r ≥ 1) (y) :
      (∃ z, κ (z, 0) = y ∧ p z = r) ↔ ∃ w, tubeChart l (w, 0) = y ∧ p₀ w = r := by
    have h1 (w : ℂ) (hw : w.re < 0 ∧ Real.exp (bandSaddle 0 w) = r) :
        tubeChart l (w, 0) = κ (e (bandMap w), 0) := by
      rw [tubeChart, smoothTransition.zero_of_nonpos
        (bandMap_re_nonpos hw.1 (Real.one_le_exp_iff.1 (hr.le.trans hw.2.ge))), add_zero, he]
    simp only [hp.eq_iff hr, hp₀.eq_iff hr]
    constructor
    · rintro ⟨_, rfl, w, hw, rfl⟩
      exact ⟨w, h1 w hw, w, hw, rfl⟩
    · rintro ⟨_, rfl, w, hw, rfl⟩
      exact ⟨_, (h1 w hw).symm, w, hw, rfl⟩
  obtain ⟨hb', hd'⟩ := T.exists_isGrowth_of_isDisc hκ hg hp.toIsDisc hp₀.toIsDisc
    (fun q => mem_planeLink_iff hκ.injective hK) hL₁ hL' hpp
  obtain ⟨β, hβ, s, hs⟩ := hb' b hb
  obtain ⟨δ, hδ, t, ht⟩ := hd' d hd
  have hL (q) : tubeChart l q ∈ planeLink κ K (f ⁻¹' {0} ∪ p ⁻¹' {1}) ↔
      bandSaddle 0 q.1 = 0 ∧ q.2 = 0 := by
    have h1 : (∃ w, tubeChart l (w, 0) = tubeChart l q ∧ p₀ w = 1) ↔ p₀ q.1 = 1 ∧ q.2 = 0 := by
      constructor
      · rintro ⟨w, hw, hw'⟩
        obtain rfl := hg.injective hw
        exact ⟨hw', rfl⟩
      · exact fun h => ⟨q.1, congrArg _ (Prod.ext rfl h.2.symm), h.1⟩
    rw [hL', hpp 1 le_rfl, hL₁, h1, ← or_and_right, hp₀.eq_iff le_rfl, bandStrand_eq_zero_iff]
    refine and_congr_left' ⟨?_, fun h => ?_⟩
    · rintro (h | ⟨w, h, rfl⟩)
      exacts [h.2, (Real.exp_eq_one_iff _).1 h.2]
    · rcases le_or_gt 0 q.1.re with h2 | h2
      exacts [.inl ⟨h2, h⟩, .inr ⟨q.1, ⟨h2, (Real.exp_eq_one_iff _).2 h⟩, rfl⟩]
  obtain ⟨⟨u, hu⟩, v, hv⟩ := LinkGroups.exists_death_tube_birth_of_strand hl.toIsChartOff hL₁ hL
    (fun y hy => ((hL' y).trans (or_iff_left fun h1 => by
      obtain ⟨w, hw, -⟩ := (hpp 1 le_rfl y).1 h1
      exact hy ⟨_, hw⟩)).symm) hβ hδ hθ
  refine ⟨⟨t * s * u, fun x => ?_⟩, t * s * v, fun x => ?_⟩
  · rw [ht, hs, map_units_smul, map_units_smul, hu, smul_smul, smul_smul]
  · have h1 : θ (b (d (θ x))) = (s * t) • θ (β (δ (θ x))) := by
      rw [ht, hs, map_units_smul, map_units_smul, map_units_smul, smul_smul]
    rw [h1, smul_smul]
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
      simpa using hv x

end Column

/-! ### All circles -/

/-- A tube on a small circle and the same tube on a large one. -/
private theorem exists_eq_smul_of_small {G G₀ H : Type*} [AddCommGroup G] [AddCommGroup G₀]
    [AddCommGroup H] {b : G →+ H} {d : H →+ G} {b₀ : G →+ G₀} {d₀ : G₀ →+ G} {u : G₀ →+ H}
    {v : H →+ G₀} {θ₀ : G₀ →+ G₀} {θ : H →+ H} (hb : ∃ s : ℤˣ, ∀ x, u (b₀ x) = s • b x)
    (hd : ∃ s : ℤˣ, ∀ x, d₀ (v x) = s • d x)
    (huv : (∃ s : ℤˣ, ∀ x, v (u x) = s • x) ∧ ∃ s : ℤˣ, ∀ x, u (v x) = s • x)
    (hθ : ∃ s : ℤˣ, ∀ x, θ (u x) = s • u (θ₀ x))
    (h : (∃ s : ℤˣ, ∀ x, d₀ (θ₀ (b₀ x)) = s • x) ∧ ∃ s : ℤˣ, ∀ x, θ₀ x = s • θ₀ (b₀ (d₀ (θ₀ x)))) :
    (∃ s : ℤˣ, ∀ x, d (θ (b x)) = s • x) ∧
      ∃ (m : H →+ G) (m' : G →+ H), ∀ x, θ x = m' (m x) := by
  obtain ⟨s₁, hb⟩ := hb
  obtain ⟨s₂, hd⟩ := hd
  obtain ⟨⟨s₃, hvu⟩, s₄, huv⟩ := huv
  obtain ⟨s₅, hθ⟩ := hθ
  obtain ⟨⟨s₆, h₁⟩, s₇, h₂⟩ := h
  have hb' (x) : b x = s₁ • u (b₀ x) := by rw [hb, smul_smul, Int.units_mul_self, one_smul]
  have hd' (x) : d x = s₂ • d₀ (v x) := by rw [hd, smul_smul, Int.units_mul_self, one_smul]
  have huv' (x) : x = s₄ • u (v x) := by rw [huv, smul_smul, Int.units_mul_self, one_smul]
  refine ⟨⟨s₂ * (s₁ * (s₅ * (s₃ * s₆))), fun x => ?_⟩, (d₀.comp θ₀).comp v,
    (s₄ * s₅ * s₇) • (u.comp (θ₀.comp b₀)), fun x => ?_⟩
  · simp only [hd', hb', map_units_smul, hθ, hvu, h₁, smul_smul, mul_assoc]
  · conv_lhs => rw [huv' x, map_units_smul, hθ, h₂, map_units_smul, smul_smul, smul_smul]
    rfl

/-- The surface of a tube only depends on the plane of the band. -/
theorem tubeSurface_congr {Y : Type*} {β β' : ℂ × ℝ → Y} (h : ∀ z, β (z, 0) = β' (z, 0))
    (L : Set Y) : tubeSurface β L = tubeSurface β' L := by
  have h1 : β '' (bandRegion ×ˢ {0}) = β' '' (bandRegion ×ˢ {0}) := image_congr (by
    rintro ⟨z, _⟩ ⟨-, rfl⟩
    exact h z)
  simp only [tubeSurface, h, h1]

namespace PlaneTubes

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {U L₀ K : Set Y} {T : LinkGroups U L₀} {κ : ℂ × ℝ → Y} {o : ℂ → ℝ}
  {part : ∀ L, ZMod 4 → AddSubgroup (T.Group L)} {X : Type*} {V S : X → Set ℂ}
  (𝒯 : PlaneTubes T part K κ V S) {Z C : Set ℂ} {x : X}

include 𝒯

/-- A column whose side inside a circle is known. -/
private theorem exists_column {F : ℂ → ℝ} (hF : IsPicture o F) (hx : F ⁻¹' {0} ∩ V x = S x) :
    ∃ l, IsColumn U K κ (V x) (S x) l ∧
      (∀ z, columnBand l (z, 0) = columnBand (𝒯.column x) (z, 0)) ∧
      (∀ z, κ (z, 0) ∈ 𝒯.place x → ∃ w ∈ Ioo (-1) 1 ×ℂ Ioo (-5) 5, l (w, 0) = κ (z, 0)) ∧
      ∀ z w, l (w, 0) = κ (z, 0) → (F z = 0 ↔ w.re = 0) ∧ (0 < F z ↔ w.re < 0) := by
  have hκ := 𝒯.isChartOff
  have hl := 𝒯.isColumn x
  obtain ⟨e, hec, hei, heo, heV, heS, he⟩ := hl.exists_continuous hκ
  have hF0 (z) : F (e z) = 0 ↔ z.re = 0 := by
    have h1 : e z ∈ F ⁻¹' {0} ∩ V x ↔ F (e z) = 0 := and_iff_left (heV ▸ mem_range_self z)
    rw [← h1, hx, ← heS]
    exact hei.mem_set_image
  have he' {z w} (h : 𝒯.column x (w, 0) = κ (z, 0)) : z = e w :=
    congrArg Prod.fst (hκ.injective (h.symm.trans (he w)))
  rcases pos_iff_re_neg_or hF.contDiff.continuous (hF.fderiv_ne_zero ((hF0 0).2 rfl)) hec heo hF0
    with h | h
  · exact ⟨_, hl, fun _ => rfl, fun z hz => (𝒯.mem_place hz le_rfl).2,
      fun z w hzw => he' hzw ▸ ⟨hF0 w, h w⟩⟩
  · obtain ⟨l, hl', hlb, hl0⟩ := hl.exists_reflection
    refine ⟨l, hl', hlb, fun z hz => ?_, fun z w hzw => ?_⟩
    · obtain ⟨-, w, hw, hwz⟩ := 𝒯.mem_place hz le_rfl
      obtain ⟨⟨h1, h2⟩, h3⟩ := Complex.mem_reProdIm.1 hw
      exact ⟨⟨-w.re, w.im⟩, Complex.mem_reProdIm.2 ⟨⟨neg_lt_neg h2, neg_lt.1 h1⟩, h3⟩,
        (hl0 _).trans (by simpa using hwz)⟩
    · rw [hl0] at hzw
      have := hF0 ⟨-w.re, w.im⟩
      have := h ⟨-w.re, w.im⟩
      rw [he' hzw]
      simp_all

/-- **A circle is born, a tube acts, and the circle dies.** -/
theorem exists_death_tube_birth [T2Space Y] (ho : ∀ᶠ z in cocompact ℂ, o z ≠ 0)
    (hC : IsJordanCurve C) (hCZ : Disjoint (cell C) Z) (h : AreInOrder o Z Z (Z ∪ C))
    {b : T.Group (planeLink κ K Z) →+ T.Group (planeLink κ K (Z ∪ C))}
    {d : T.Group (planeLink κ K (Z ∪ C)) →+ T.Group (planeLink κ K Z)} (hb : T.IsGrowth κ _ _ b)
    (hd : T.IsGrowth κ _ _ d) (hx : S x ⊆ C) (hxV : (Z ∪ C) ∩ V x = S x) :
    (∃ s : ℤˣ, ∀ a, d (𝒯.tube x _ (b a)) = s • a) ∧
      ∃ (m : T.Group (planeLink κ K (Z ∪ C)) →+ T.Group (planeLink κ K Z))
        (m' : T.Group (planeLink κ K Z) →+ T.Group (planeLink κ K (Z ∪ C))),
          ∀ a, 𝒯.tube x _ a = m' (m a) := by
  obtain ⟨f₁, -, F, hf₁, -, hF, hf₁Z, -, hFZ, -⟩ := h
  have hZ : IsClosed Z := hf₁Z ▸ hf₁.isClosed
  clear hf₁ hf₁Z f₁
  wlog hi : ∀ z ∈ inside C, 0 < F z generalizing o F
  · refine this (o := -o) (by simpa using ho) (-F) hF.neg ((preimage_neg_zero F).trans hFZ)
      fun z hz => neg_pos.2 ?_
    refine (forall_pos_or_forall_neg hF.contDiff.continuous hC.isConnected_inside.isPreconnected
      ?_).resolve_left hi z hz
    rw [hFZ]
    exact disjoint_union_right.2 ⟨hCZ.mono_left (inside_subset_cell C), disjoint_inside C⟩
  have hκ := 𝒯.isChartOff
  have hK := 𝒯.disjoint
  obtain ⟨φ, hf, hfZ, -, hφ⟩ := hF.exists_remove_of_eq hC hZ hCZ hFZ
  replace hφ : φ ≤ 0 := by
    refine (hφ.resolve_right fun h => ?_).1
    obtain ⟨z, hz⟩ := hC.isConnected_inside.nonempty
    exact (hi z hz).not_gt (h.2 z hz)
  obtain ⟨l, hl, hlb, hlp, hlF⟩ := 𝒯.exists_column hF (hFZ ▸ hxV)
  obtain ⟨e, hec, hei, heo, heV, heS, he⟩ := hl.exists_continuous hκ
  have hF0 (z) : F (e z) = 0 ↔ z.re = 0 := (hlF _ _ (he z)).1
  set f := F + φ
  subst hfZ
  obtain ⟨hfe, p, g, q, k, hp, hpC, hg, hq, hk, hg0, hq0, hk0, hgq, hqk, hqke⟩ :=
    exists_small_circle hf hF (add_le_of_nonpos_right hφ) hC hCZ hFZ hi
      (hκ.isLocalDiffeomorph_of_eq hl.toIsChartOff he) hei hF0
      (fun z hz => hx (heS ▸ mem_image_of_mem e hz)) fun z => (hlF _ _ (he z)).2
  obtain ⟨hJ, -⟩ := hp.isJordanCurve (hec.comp contDiff_bandMap.continuous)
  have hgq' := areInOrder_of_le hg hq (.inl hgq)
  have hqk' := areInOrder_of_le hq hk (.inl hqk)
  have hc₁ := isChange_planeLink hκ.injective hK hg hq
  have hc₂ := isChange_planeLink hκ.injective hK hq hk
  rw [hg0, hq0] at hgq' hc₁
  rw [hq0, hk0] at hqk' hc₂
  obtain ⟨b₀, hb₀⟩ := 𝒯.exists_isGrowth ho hgq'
  obtain ⟨d₀, hd₀⟩ := 𝒯.exists_isGrowth ho hgq'.reverse
  obtain ⟨u, hu⟩ := 𝒯.exists_isGrowth ho hqk'
  obtain ⟨v, hv⟩ := 𝒯.exists_isGrowth ho hqk'.reverse
  have hL := 𝒯.isLink_planeLink ho hq
  rw [hq0] at hL
  have hp0 (z) (hz : κ (z, 0) ∈ 𝒯.place x) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      q z + s * (k z - q z) = 0 ↔ z ∈ S x := by
    obtain ⟨w, hw, hwz⟩ := hlp z hz
    obtain rfl : e w = z := congrArg Prod.fst (hκ.injective ((he w).symm.trans hwz))
    rw [hqke w hw s hs, ← heS]
    exact (hei.mem_set_image (s := {z | z.re = 0})).symm
  have hθu {m} := 𝒯.map_tube_of_mem_place ho hq hk (.inl hqk) (m := m) (x := x)
  rw [hq0, hk0] at hθu
  obtain ⟨θ, hθ, s, hs⟩ := (𝒯.isTubeAction x).exists_isMap hL fun y => 𝒯.mem_iff_of_mem_place
    (fun z hz => by
      have h1 := hp0 z hz 0 (left_mem_Icc.2 zero_le_one)
      rw [zero_mul, add_zero] at h1
      exact (Set.ext_iff.1 hq0 z).symm.trans h1)
    (fun _ => mem_planeLink_iff hκ.injective hK) fun _ => mem_planeLink_iff_of_notMem
  refine exists_eq_smul_of_small (θ₀ := θ) (hb₀.exists_apply_eq hκ hc₁ hc₂ (.inl ⟨hgq, hqk⟩) hu hb)
    (hv.exists_apply_eq hκ hc₂.symm hc₁.symm (.inr ⟨hgq, hqk⟩) hd₀ hd)
    (LinkGroups.exists_eq_smul_of_nested hκ 𝒯.isLink hK ho hJ hC hpC hf.isClosed hCZ hqk' hu hv)
    ⟨s, fun a => ?_⟩ (hl.exists_death_tube_birth hκ hK he hp hfe hb₀ hd₀ ?_)
  · rw [← hθu hu hp0, hs, map_units_smul]
  · rwa [tubeSurface_congr hlb]

end PlaneTubes

end FurtherProofs.SingularCube
