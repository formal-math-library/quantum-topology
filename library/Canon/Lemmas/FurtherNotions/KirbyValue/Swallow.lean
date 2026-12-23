/-
A coupon of a picture and the contents of a shell round it.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.FootStack
import Canon.Lemmas.FurtherNotions.KirbyValue.InsideShrunk
import Canon.Lemmas.FurtherNotions.KirbyValue.OutsideCone
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.SpaceCube

/-!
# A coupon swallows the contents of a shell

The picture of a framed link that runs over 1-handles depends on the spheres along which the front
boundary is cut.  When the sphere round one foot becomes larger, the part of the link in the shell
between both spheres disappears from the picture, and it is taken up by the colour of the coupon.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsShellStep.presentedVal_eq_of_cube`: two pictures
  with the same contents in the cube of the foot.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsShellStep.presentedVal_eq_of_top`,
  `FurtherNotions.RelativeHandlebody.OneHandlebody.IsShellStep.presentedVal_eq_of_bottom`: the values
  of both pictures are equal.
-/

open CategoryTheory MonoidalCategory Set Function Metric RibbonGraphB
open scoped ContDiff Topology

universe v₀ u₀

noncomputable section

namespace FurtherNotions.RelativeHandlebody.OneHandlebody

variable {s t : ℕ} {V : OneHandlebody s t} {n : ℕ} {g : Fin n → ℝ × ℝ → V.region.Front}
  {ρ ρ' : AttachingMap → Bool → ℝ} {φ : AttachingMap} {e top : Bool} {a b r₀ : ℝ} {k l : ℝ → ℝ}

/-- The cube of a foot lies in the ball of this foot. -/
theorem _root_.FurtherNotions.RelativeHandlebody.IsUprightFoot.footCube_subset {H c : ℝ}
    (hup : IsUprightFoot φ e r₀) (hH : 0 < H) (hf : IsFootProfile top c a b k l) (hb : b ≤ 2) :
    footCube H (φ e 0) r₀ k l '' Icc 0 1 ⊆ toCube H '' (φ e '' closedBall 0 b) := by
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨v, h1, hv, -⟩ := (hup.toCube_mem_footCube_iff hH hf hb
    (p := φ e 0 + r₀ • coneChart k l q)).1 (mem_image_of_mem _ hq)
  exact ⟨_, mem_image_of_mem _ (mem_closedBall_zero_iff.2 hv), congrArg _ h1⟩

/-- The cube of a foot contains the centre of the coupon. -/
theorem _root_.FurtherNotions.RelativeHandlebody.IsUprightFoot.centre_mem_footCube {H c : ℝ}
    (hup : IsUprightFoot φ e r₀) (hH : 0 < H) (hf : IsFootProfile top c a b k l) (hb : b ≤ 2)
    (hc : 0 ≤ c) : toCube H (φ e (couponSquare c e (1 / 2, 1 / 2))) ∈
      footCube H (φ e 0) r₀ k l '' Icc 0 1 := by
  have h1 : couponSquare c e (1 / 2, 1 / 2) = 0 := by
    ext i
    cases e <;> fin_cases i <;> simp [couponSquare, mirror]
  have h2 : mirror e 0 = EuclideanSpace.single 2 (outward (!top) * 0) := by
    ext i
    cases e <;> fin_cases i <;> simp [mirror]
  have h3 := hf.le 0 (left_mem_Icc.2 zero_le_one)
  rw [h1]
  refine (hup.toCube_mem_footCube_iff hH hf hb).2 ⟨0, rfl, by simpa using (abs_nonneg _).trans h3.2,
    ?_⟩
  rw [h2]
  exact (hf.single_mem_image_iff le_rfl).2 (hc.trans hf.mem.1.le)

/-- The cores between the first sphere and the shell are drawn in the cube of the foot. -/
theorem IsShellStep.toCube_mem_of_isFrame (h : V.IsShellStep g ρ ρ' φ e top a b)
    (hup : IsUprightFoot φ e r₀) (hf : IsFootProfile top (ρ φ e) a b k l) {v τ ν : Space}
    (hv : ‖v‖ ∈ Icc (ρ φ e) b) (hg : V.region.IsFrame (φ e) g v τ ν) :
    toCube V.height (φ e v) ∈ footCube V.height (φ e 0) r₀ k l '' Icc 0 1 := by
  have h1 := h.lt_cone v τ ν ⟨hv.1, hv.2.trans h.snd_lt.le⟩ hg
  rcases le_total ‖v‖ a with h2 | h2
  · obtain ⟨⟨h3, h4, -⟩, -⟩ := h.isRadialZone_fst v τ ν ⟨hv.1, h2⟩ hg
    exact h.toCube_mem_footCube hup hf h3 h4 (by linarith [norm_nonneg v]) hv
  · refine (hup.toCube_mem_footCube_iff V.height_pos hf (h.snd_lt.trans h.lt_two).le).2
      ⟨v, rfl, hv.2, hf.mem_image_of_mem_shell (h.pos.trans h.lt_fst) h.lt ?_ ?_ ?_⟩
    · exact ((PiLp.norm_apply_le (mirror e v) 0).trans (norm_mirror e v).le).trans h1.le
    · exact ((PiLp.norm_apply_le (mirror e v) 1).trans (norm_mirror e v).le).trans h1.le
    · rw [norm_mirror]
      exact ⟨h2, hv.2⟩

section

variable {C : Type*} {X : C} {P : Boundary C}

/-- The places of a boundary are its points. -/
theorem endPlaces_eq {S : Set (ℝ × Bool)}
    (hP : P.pts = (fun x => ((1 / 2, x.1), (1, 0), X, x.2)) '' S) : endPlaces X P = S := by
  ext x
  rw [endPlaces, mem_ofPred_eq, hP]
  constructor
  · rintro ⟨y, hy, h⟩
    obtain rfl : y = x := by simpa [Prod.ext_iff] using h
    exact hy
  · exact fun hx => ⟨x, hx, rfl⟩

/-- The places of radial cores lie in the middle half of the square. -/
theorem IsRadialZone.mem_Ioo_of_mem_pts {J : Set ℝ} {r : ℝ} (h : V.IsRadialZone g φ e J)
    (hr : r ∈ J) (hr0 : 0 < r)
    (hP : P.pts = (fun x => ((1 / 2, x.1), (1, 0), X, x.2)) '' V.legPlaces g φ e top r) :
    ∀ x ∈ P.pts, x.2.2.1 = X ∧ x.1.2 ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
  rw [hP]
  rintro _ ⟨x, ⟨k, -, ν, hf⟩, rfl⟩
  obtain ⟨⟨-, h1, -⟩, -⟩ := h _ _ _ (by
    rwa [norm_mirror, norm_smul, norm_boxDirection, mul_one, Real.norm_of_nonneg hr0.le]) hf
  have h2 : |mirror e (r • boxDirection top (1 / 2, x.1)) 2| =
      |r * (√((4 * x.1 - 2) ^ 2 + (2 - 4 * (1 / 2)) ^ 2 + 1))⁻¹ * outward top| :=
    congrArg abs (mul_assoc _ _ _).symm
  have h3 : |(r • boxDirection top (1 / 2, x.1)) 0| =
      |r * (√((4 * x.1 - 2) ^ 2 + (2 - 4 * (1 / 2)) ^ 2 + 1))⁻¹ * (4 * x.1 - 2)| :=
    congrArg abs (mul_assoc _ _ _).symm
  have h4 : |outward top| = 1 := by cases top <;> simp [outward]
  rw [abs_mirror_zero, h2, h3, abs_mul, abs_mul _ (outward top), h4] at h1
  have h5 := abs_lt.1 (lt_of_mul_lt_mul_left h1 (abs_nonneg _))
  exact ⟨rfl, by linarith [h5.1], by linarith [h5.2]⟩

variable (V φ e X) in
/-- The outer leg is attached in the middle of the coupon. -/
theorem isCentred_outerBoundary : (V.outerBoundary φ e X).IsCentred := by
  rintro _ ⟨_, -, rfl⟩
  exact ⟨rfl, rfl⟩

/-- The outer leg has the colour `X` and ends over the middle of the coupon. -/
theorem of_mem_outerBoundary : ∀ x ∈ (V.outerBoundary φ e X).pts,
    x.2.2.1 = X ∧ x.1.2 = 1 / 2 := by
  rintro _ ⟨_, ⟨rfl, -⟩, rfl⟩
  exact ⟨rfl, rfl⟩

end

variable {C : Type u₀} [Category.{v₀} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {X : C}
  {u u' : AttachingMap → Bool → Arrow C}
  {D M : Diagram (footBoundary X s) (footBoundary X t)} {P Q : Boundary C}

/-- **Pictures with the same contents of the cube of a foot.** -/
theorem IsShellStep.presentedVal_eq_of_cube (h : V.IsShellStep g ρ ρ' φ e top a b)
    (hρ : V.IsCut ρ) (hρ' : V.IsStraight ρ' g) (hup : IsUpright φ) (hr₀ : IsUprightFoot φ e r₀)
    (hf : IsFootProfile top (ρ φ e) a b k l)
    (hout : ∀ x : OuterLeg s t, ((V.legFoot x).1.1, (V.legFoot x).2) = (φ, e) → x.1.1 = !top)
    (hθ : TensorCat.IsRibbon θ) (hP : P.IsCentred) (hQ : Q.IsCentred)
    (huu' : ∀ ψ d, (ψ, d) ≠ (φ, e) → u' ψ d = u ψ d) (hD : V.IsDrawn ρ g X u D)
    (hM : V.IsDrawn ρ' g X u' M) (E : Fin 2 → Diagram P Q)
    (h₀ : (E 0).figure.map (footCube V.height (φ e 0) r₀ k l) =
      (frameFigure V.height X fun p τ ν => (∃ d, IsRadialLeg φ e d (V.footPlaces g φ e top a d)
        (Icc (ρ φ e) (if d = top then a else outward (!top) * l (level !top))) p τ ν) ∨
          V.region.IsFrame id g p τ ν ∧ p ∈ footShell φ e top a b '' Icc 0 1,
      {(unitSquare.domRestrict fun q => toCube V.height (φ e (couponSquare (ρ φ e) e q)), u φ e)}))
    (h₁ : (E 1).figure.map (footCube V.height (φ e 0) r₀ k l) =
      (frameFigure V.height X fun p τ ν => ∃ d, IsRadialLeg φ e d (V.footPlaces g φ e top b d)
        (Icc (ρ φ e) (if d = top then b else outward (!top) * l (level !top))) p τ ν,
      {(unitSquare.domRestrict fun q => toCube V.height (φ e (couponSquare (ρ φ e) e q)),
        u' φ e)}))
    (hE : (E 0).presentedVal hθ hP hQ = (E 1).presentedVal hθ hP hQ) :
    D.presentedVal hθ (isCentred_footBoundary X s) (isCentred_footBoundary X t) =
      M.presentedVal hθ (isCentred_footBoundary X s) (isCentred_footBoundary X t) := by
  obtain ⟨M', hMM', hM'⟩ := hM.exists_shrunk (ρ' := ρ) hρ' h.mem hup h.pos
    (h.lt_fst.trans (h.lt.trans h.snd_lt)).le fun ψ hψ d hd => (h.eq ψ hψ d hd).symm
  rw [hMM'.presentedVal_eq]
  have hb2 : b < 2 := h.snd_lt.trans h.lt_two
  obtain ⟨c, d, hkl, -⟩ := hf.exists_isCouponProfile
  have hK := hr₀.footCube_subset V.height_pos hf hb2.le
  have hq₀ : ((1 / 2, 1 / 2) : ℝ × ℝ) ∈ unitSquare := by
    constructor <;> norm_num
  have h0 := hr₀.centre_mem_footCube V.height_pos hf hb2.le h.pos.le
  let K : Set Space := {p | toCube V.height p ∈ footCube V.height (φ e 0) r₀ k l '' Icc 0 1}
  refine Diagram.presentedVal_eq_of_spaceCube hθ (hkl.contDiff_footCube V.height (φ e 0) r₀)
    (hkl.injective_footCube V.height_pos _ hr₀.1.ne').injOn (fun q hq => ?_)
    (fun q _ => hkl.det_pos V.height_pos _ hr₀.1 q) (isCentred_footBoundary X s)
    (isCentred_footBoundary X t) hP hQ ![D, M'] E (Fin.forall_fin_two.2 ⟨⟨?_, ?_⟩, ?_, ?_⟩)
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun z hz _ => hz, fun z hz hzK => ?_⟩,
      Fin.forall_fin_two.2 ⟨fun z hz hzK => ?_, fun z hz _ => hz⟩⟩)
    (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun w hw _ => hw, fun w hw hwK => ?_⟩,
      Fin.forall_fin_two.2 ⟨fun w hw hwK => ?_, fun w hw _ => hw⟩⟩) hE
  · obtain ⟨_, ⟨v, hv, rfl⟩, hvq⟩ := hK (mem_image_of_mem _ hq)
    have h1 := toCube_mem_openCube_of_mem_feet h.mem e (closedBall_subset_closedBall hb2.le hv)
    rw [← hvq]
    exact ⟨h1.1, Ioo_subset_Icc_self h1.2⟩
  · rw [h₀]
    show {z | z ∈ D.figure.1 ∧ _} = _
    rw [hD]
    exact h.frameFigure_inside hρ hr₀ hf hout
  · rw [h₀]
    show {w | w ∈ D.figure.2 ∧ _} = _
    rw [hD]
    exact coupons_inter_nonempty hρ h.mem hb2.le hK hq₀ h0
  · rw [h₁]
    show {z | z ∈ M'.figure.1 ∧ _} = _
    rw [hM']
    exact h.frameFigure_shrunk_inside hρ'.isCut hr₀ hf hout
  · rw [h₁]
    show {w | w ∈ M'.figure.2 ∧ _} = _
    rw [hM']
    exact coupons_inter_nonempty (g := g) (X := X) hρ h.mem hb2.le hK hq₀ h0
  · have hz : z ∈ D.figure.1 := hz
    show z ∈ M'.figure.1
    rw [hM']
    rw [hD] at hz
    exact mem_frameFigure (S := V.IsPicturePoint ρ g) hz fun p τ ν hp hpz =>
      h.exists_isShrunkPoint hr₀ (Q := K) (fun v τ ν hv hf' =>
        h.toCube_mem_of_isFrame hr₀ hf hv hf') hp fun hp' : toCube V.height p ∈ _ =>
          hzK (hpz ▸ hp')
  · have hz : z ∈ M'.figure.1 := hz
    show z ∈ D.figure.1
    rw [hD]
    rw [hM'] at hz
    refine mem_frameFigure (S := V.IsShrunkPoint ρ' ρ g) hz fun p τ ν hp hpz =>
      h.exists_isPicturePoint hr₀ hρ (Q := K) (fun v τ ν hv hf' x hx hxv => ?_) hp
        fun hp' : toCube V.height p ∈ _ => hzK (hpz ▸ hp')
    obtain ⟨⟨h1, h2, -⟩, -⟩ := h.isRadialZone_snd v τ ν hv hf'
    have h3 := h.lt_cone v τ ν ⟨(h.lt_fst.trans h.lt).le.trans hv.1, hv.2⟩ hf'
    refine h.toCube_mem_footCube hr₀ hf ?_ ?_ ?_ hxv
    · rw [PiLp.smul_apply, h1, smul_zero]
    · rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul]
      exact mul_lt_mul_of_pos_left h2 (abs_pos.2 hx.ne')
    · rw [PiLp.smul_apply, smul_eq_mul, mul_left_comm]
      exact mul_pos hx (by linarith [norm_nonneg v])
  · have hw : w ∈ D.figure.2 := hw
    show w ∈ M'.figure.2
    rw [hM']
    rw [hD] at hw
    exact mem_coupons_of_disjoint hw hwK hq₀ h0 huu'
  · have hw : w ∈ M'.figure.2 := hw
    show w ∈ D.figure.2
    rw [hD]
    rw [hM'] at hw
    exact mem_coupons_of_disjoint (g := g) (X := X) hw hwK hq₀ h0 fun ψ d hd => (huu' ψ d hd).symm

/-- **A coupon swallows the contents of a shell** when its legs run upwards. -/
theorem IsShellStep.presentedVal_eq_of_top (h : V.IsShellStep g ρ ρ' φ e true a b)
    (hρ : V.IsCut ρ) (hρ' : V.IsStraight ρ' g) (hup : IsUpright φ) (ha : a < 2 * ρ φ e)
    (hout : ∀ x : OuterLeg s t, ((V.legFoot x).1.1, (V.legFoot x).2) = (φ, e) → x.1.1 = false)
    (hθ : TensorCat.IsRibbon θ) {T : Diagram P Q}
    (hP : P.pts = (fun x => ((1 / 2, x.1), (1, 0), X, x.2)) '' V.legPlaces g φ e true a)
    (hQ : Q.pts = (fun x => ((1 / 2, x.1), (1, 0), X, x.2)) '' V.legPlaces g φ e true b)
    (hPc : P.IsCentred) (hQc : Q.IsCentred)
    (hT : T.figure.map (toCube V.height ∘ footShell φ e true a b) =
      (frameFigure V.height X fun p τ ν =>
        V.region.IsFrame id g p τ ν ∧ p ∈ footShell φ e true a b '' Icc 0 1, ∅))
    (f : (V.outerBoundary φ e X).evalObj ⟶ P.evalObj) (hu : u φ e = Arrow.mk f)
    (hu' : u' φ e = Arrow.mk (f ≫ T.presentedVal hθ hPc hQc))
    (huu' : ∀ ψ d, (ψ, d) ≠ (φ, e) → u' ψ d = u ψ d) (hD : V.IsDrawn ρ g X u D)
    (hM : V.IsDrawn ρ' g X u' M) :
    D.presentedVal hθ (isCentred_footBoundary X s) (isCentred_footBoundary X t) =
      M.presentedVal hθ (isCentred_footBoundary X s) (isCentred_footBoundary X t) := by
  obtain ⟨r₀, hr₀⟩ := hup.exists_isUprightFoot e
  obtain ⟨k, l, hf⟩ := exists_isFootProfile true h.pos h.lt_fst h.lt ha
  have hb2 : b < 2 := h.snd_lt.trans h.lt_two
  have hA := V.isCentred_outerBoundary φ e X
  have hXA := of_mem_outerBoundary (V := V) (φ := φ) (e := e) (X := X)
  have hXP := h.isRadialZone_fst.mem_Ioo_of_mem_pts ⟨h.lt_fst.le, le_rfl⟩ (h.pos.trans h.lt_fst) hP
  have hXQ := h.isRadialZone_snd.mem_Ioo_of_mem_pts ⟨le_rfl, h.snd_lt.le⟩
    (h.pos.trans (h.lt_fst.trans h.lt)) hQ
  obtain ⟨E, hE, hE'⟩ := hf.exists_stackDiagram_top hb2 hr₀ hθ hA hQc hPc hXA hXP f V.height T hT
  obtain ⟨F, hF, hF'⟩ := hf.exists_wholeDiagram hb2.le hr₀ hθ hA hQc (fun d x hx => by
    cases d
    · exact ⟨(hXA x hx).1, by rw [(hXA x hx).2]; norm_num, fun _ => (hXA x hx).2⟩
    · exact ⟨(hXQ x hx).1, (hXQ x hx).2, fun h => by simp at h⟩)
    (f ≫ T.presentedVal hθ hPc hQc) V.height
  have e1 : ∀ d, endPlaces X (if d then P else V.outerBoundary φ e X) =
      V.footPlaces g φ e true a d := fun d => by
    cases d
    · exact endPlaces_eq rfl
    · exact endPlaces_eq hP
  have e2 : ∀ d, endPlaces X (if d then Q else V.outerBoundary φ e X) =
      V.footPlaces g φ e true b d := fun d => by
    cases d
    · exact endPlaces_eq rfl
    · exact endPlaces_eq hQ
  refine h.presentedVal_eq_of_cube hρ hρ' hup hr₀ hf hout hθ hA hQc huu' hD hM ![E, F] ?_ ?_
    (hE.trans hF.symm)
  · rw [hu]
    simp only [← e1]
    exact hE'
  · rw [hu']
    simp only [← e2]
    exact hF'

/-- **A coupon swallows the contents of a shell** when its legs run downwards. -/
theorem IsShellStep.presentedVal_eq_of_bottom (h : V.IsShellStep g ρ ρ' φ e false a b)
    (hρ : V.IsCut ρ) (hρ' : V.IsStraight ρ' g) (hup : IsUpright φ) (ha : a < 2 * ρ φ e)
    (hout : ∀ x : OuterLeg s t, ((V.legFoot x).1.1, (V.legFoot x).2) = (φ, e) → x.1.1 = true)
    (hθ : TensorCat.IsRibbon θ) {T : Diagram Q P}
    (hP : P.pts = (fun x => ((1 / 2, x.1), (1, 0), X, x.2)) '' V.legPlaces g φ e false a)
    (hQ : Q.pts = (fun x => ((1 / 2, x.1), (1, 0), X, x.2)) '' V.legPlaces g φ e false b)
    (hPc : P.IsCentred) (hQc : Q.IsCentred)
    (hT : T.figure.map (toCube V.height ∘ footShell φ e false a b) =
      (frameFigure V.height X fun p τ ν =>
        V.region.IsFrame id g p τ ν ∧ p ∈ footShell φ e false a b '' Icc 0 1, ∅))
    (f : P.evalObj ⟶ (V.outerBoundary φ e X).evalObj) (hu : u φ e = Arrow.mk f)
    (hu' : u' φ e = Arrow.mk (T.presentedVal hθ hQc hPc ≫ f))
    (huu' : ∀ ψ d, (ψ, d) ≠ (φ, e) → u' ψ d = u ψ d) (hD : V.IsDrawn ρ g X u D)
    (hM : V.IsDrawn ρ' g X u' M) :
    D.presentedVal hθ (isCentred_footBoundary X s) (isCentred_footBoundary X t) =
      M.presentedVal hθ (isCentred_footBoundary X s) (isCentred_footBoundary X t) := by
  obtain ⟨r₀, hr₀⟩ := hup.exists_isUprightFoot e
  obtain ⟨k, l, hf⟩ := exists_isFootProfile false h.pos h.lt_fst h.lt ha
  have hb2 : b < 2 := h.snd_lt.trans h.lt_two
  have hA := V.isCentred_outerBoundary φ e X
  have hXA := of_mem_outerBoundary (V := V) (φ := φ) (e := e) (X := X)
  have hXP := h.isRadialZone_fst.mem_Ioo_of_mem_pts ⟨h.lt_fst.le, le_rfl⟩ (h.pos.trans h.lt_fst) hP
  have hXQ := h.isRadialZone_snd.mem_Ioo_of_mem_pts ⟨le_rfl, h.snd_lt.le⟩
    (h.pos.trans (h.lt_fst.trans h.lt)) hQ
  obtain ⟨E, hE, hE'⟩ := hf.exists_stackDiagram_bottom hb2 hr₀ hθ hQc hA hPc hXA hXP f V.height T hT
  obtain ⟨F, hF, hF'⟩ := hf.exists_wholeDiagram hb2.le hr₀ hθ hQc hA (fun d x hx => by
    cases d
    · exact ⟨(hXQ x hx).1, (hXQ x hx).2, fun h => by simp at h⟩
    · exact ⟨(hXA x hx).1, by rw [(hXA x hx).2]; norm_num, fun _ => (hXA x hx).2⟩)
    (T.presentedVal hθ hQc hPc ≫ f) V.height
  have e1 : ∀ d, endPlaces X (if d then V.outerBoundary φ e X else P) =
      V.footPlaces g φ e false a d := fun d => by
    cases d
    · exact endPlaces_eq hP
    · exact endPlaces_eq rfl
  have e2 : ∀ d, endPlaces X (if d then V.outerBoundary φ e X else Q) =
      V.footPlaces g φ e false b d := fun d => by
    cases d
    · exact endPlaces_eq hQ
    · exact endPlaces_eq rfl
  refine h.presentedVal_eq_of_cube hρ hρ' hup hr₀ hf hout hθ hQc hA huu' hD hM ![E, F] ?_ ?_
    (hE.trans hF.symm)
  · rw [hu]
    simp only [← e1]
    exact hE'
  · rw [hu']
    simp only [← e2]
    exact hF'

end FurtherNotions.RelativeHandlebody.OneHandlebody

end
