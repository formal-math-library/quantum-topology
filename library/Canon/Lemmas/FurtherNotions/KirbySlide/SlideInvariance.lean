/-
Handle slides do not change the value of a relative 2-handlebody.
-/
import Canon.Lemmas.FurtherNotions.KirbyCable.CabledValue
import Canon.Lemmas.FurtherNotions.KirbyRoute.SlideValue
import Canon.Lemmas.FurtherNotions.KirbySlide.BoxShown
import Canon.Lemmas.FurtherNotions.KirbySlide.SlidStraight
import Canon.Lemmas.FurtherNotions.KirbySlide.SlideLinks
import Canon.Lemmas.FurtherNotions.KirbySlide.SlidePicture
import Canon.Lemmas.FurtherNotions.KirbyValue.Invariance

/-!
# The value is an invariant of handle slides

A handle slide is brought into straight position.  In the pictures of the two framed links a coupon
takes the place of the contents of the box.  After the slide the second component and its parallel
are read as one component of the colour of two strands.  Then the two pictures have the same value.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.IsSlide.hasVal`: handle slides do not change the value.
-/

open CategoryTheory MonoidalCategory Set Skein FurtherNotions.KirbyPlug FurtherNotions.KirbyRoute
  FurtherNotions.KirbySlide
open RibbonGraphB hiding strands
open scoped Manifold

noncomputable section

namespace FurtherNotions.RelativeHandlebody

attribute [local instance] KirbyValue.rightRigidCategory

variable {s t N : ℕ} {V : OneHandlebody s t}

namespace OneHandlebody.StraightSlide

variable (S : V.StraightSlide)

/-- **The two links of a handle slide have a common value.** -/
theorem exists_hasValue (hup : ∀ φ ∈ V.handles, IsUpright φ) : ∃ a,
    V.HasValue (cutRadius fun _ => S.radius) (slideBands S slideCurves) a ∧
      V.HasValue (cutRadius fun _ => S.radius) (slideBands S slidCurves) a := by
  obtain ⟨N, ι, hi, hr⟩ := V.exists_numbering
  obtain ⟨u, hu⟩ := exists_plugColours (cutRadius fun _ => S.radius) (slideBands S slideCurves) hi
    hr
  obtain ⟨u', hu'⟩ := exists_plugColours (cutRadius fun _ => S.radius) (slideBands S slidCurves) hi
    hr
  have hg := S.isStraightUp_slide.1
  have hg' := S.isStraightUp_slid.1
  obtain ⟨D, hD⟩ := hg.exists_isDrawn hup rfl hu.isColouring
  obtain ⟨D', hD'⟩ := hg'.exists_isDrawn hup rfl hu'.isColouring
  have hD : D.figure = _ := hD
  have hD' : D'.figure = _ := hD'
  have hcut := fun q (hq : q ∈ Icc (0 : ℝ × ℝ × ℝ) 1) => slidePoint_mem_cut S hq
  have hΦ : IsUprightBox (toCube V.height ∘ slidePoint S.centre S.scale) :=
    isUprightBox_slidePoint S.scale_pos V.height_pos fun q hq => by
      have h := V.mem_region_carrier.1 (OneHandlebody.mem_cut.1 (hcut q hq)).1
      exact (toCube_mem_openCube_iff V.height_pos).2 ⟨by linarith [h.1], by linarith [h.2]⟩
  have hT := showsCurves_slideCurves S hg.isBandGerm (strands 1) u
  obtain ⟨D₁, h₁, e₁⟩ := (hD ▸ hT : ShowsCurves _ false (strands 1) D.figure).exists_boxed hΦ
  obtain ⟨D₂, h₂, e₂⟩ := (hD' ▸ showsCurves_slidCurves S hg'.isBandGerm (strands 1) u' :
    ShowsCurves _ true (strands 1) D'.figure).exists_boxed hΦ
  rw [hD] at h₁
  rw [hD'] at h₂
  obtain ⟨D₃, h₃, h₄, h₅, e₃⟩ := S.exists_cabled (u := u) hup hu' h₂
  have hplug : ∀ {g : Fin (S.count + 2) → ℝ × ℝ → V.region.Front}
      {u : AttachingMap → Bool → Arrow (KirbyFeet N)},
      V.IsPlugged (cutRadius fun _ => S.radius) g ι u →
        (V.picture (cutRadius fun _ => S.radius) g (strands 1) u).2 ⊆
          V.plugSquares (fun _ => S.radius) ι id := by
    rintro g u hu _ ⟨φ, hφ, e, rfl⟩
    obtain ⟨j, rfl⟩ := hr.ge hφ
    exact ⟨j, e, _, _, Prod.ext rfl (hu.colour_eq j e)⟩
  have hline : ∀ x ∈ Icc (0 : ℝ) 1, ∀ r ∈ Icc (0 : ℝ) 1,
      ((1 / 2 : ℝ), x, r) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := fun x hx r hr =>
    ⟨⟨by norm_num, hx.1, hr.1⟩, by norm_num, hx.2, hr.2⟩
  have hcol : ∀ z ∈ D₁.figure.1, z.2.2.2 = strands 1 := by
    rw [h₁]
    rintro _ (⟨⟨_, _, _, _, _, _, _, _, _, rfl⟩, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩) <;> rfl
  have hbox : V.ShowsBox (cutRadius fun _ => S.radius) (slideBands S slideCurves)
      (Fin.natAdd S.count 1) (boxPlaque (toCube V.height ∘ slidePoint S.centre S.scale)) D₁ :=
    showsBox_of_figure_eq S.scale_pos hg.isBandGerm hcut (i := Fin.natAdd S.count 0) (by simp)
      (fun r hr => ⟨_, ((followsAt_slideStrand hr 0).runsAt (c := slideCurves) (i := 0) S
        (by fun_prop) (hline _ (by norm_num) r hr) fun _ => rfl).mem_trace⟩)
      (fun r hr => ⟨_, ((followsAt_slideTube hr 0).runsAt (c := slideCurves) (i := 1) S
        (by fun_prop) (hline _ (by norm_num) r hr) fun _ => rfl).mem_trace⟩) hT h₁
  refine ⟨closedVal D, ⟨N, ι, u, D, hu, hD, rfl⟩, N, ι, u', D', hu', hD', ?_⟩
  rw [← e₁, ← e₂, ← e₃]
  exact (hbox.closedVal_eq hg (V.isUpright_of_mem_feet hup) (h₁ ▸ h₃.symm) hi
    (fun j => hr.le ⟨j, rfl⟩) hcol h₄ (hplug hu) (hplug hu')
    (congrArg Prod.snd h₁) (h₅.trans (congrArg Prod.snd h₂))).symm

end OneHandlebody.StraightSlide

/-- **Handle slides do not change the value.** -/
theorem Handlebody.IsSlide.hasVal {W W' : Handlebody s t} (h : W.IsSlide W')
    {a : Combination s t} (ha : W.HasVal a) : W'.HasVal a := by
  obtain ⟨L, hL, rfl⟩ := h
  obtain ⟨V, F, hup, hF, hc⟩ := W.toOneHandlebody.exists_isUpright
  have hE := hc.isEmbedding hF
  have hL' : IsLinkSlide (hE.mapLink W.link) (hE.mapLink L) :=
    hL.image_union hE.contMDiff_map hE.injective_map hE.injective_mfderiv_map
      (C := (∅ : FramedLink (𝓡 3) V.region.Front)) (disjoint_empty _) (union_empty _).symm
      (union_empty _).symm
  obtain ⟨S, L₀, L₀', h₀, h₀', e, e'⟩ := OneHandlebody.exists_straightSlide hL'
  obtain ⟨b, hb, hb'⟩ := S.exists_hasValue hup
  have key : ∀ (L₁ : FramedLink (𝓡 3) W.region.Front) (L₂ : FramedLink (𝓡 3) V.region.Front)
      (c : Fin 2 → ℝ → ℂ), IsLoopFamily slideRegion c → (hE.mapLink L₁).IsotopicB L₂ →
      (L₂ : Set V.region.Front) = bandSet (slideBands S c) →
      V.IsStraightUp (slideBands S c) S.radius →
      V.HasValue (cutRadius fun _ => S.radius) (slideBands S c) b → (W.withLink L₁).HasVal b := by
    intro L₁ L₂ c hc' h1 h2 h3 h4
    have h5 : Handlebody.IsSweptBy ⟨V, L₂⟩ (slideBands S c) := ⟨S.isBandFamily_append hc', h2⟩
    have h6 : Handlebody.HasVal ⟨V, L₂⟩ b :=
      ⟨_, _, h5, h5.position, S.radius, .refl _, ⟨S.radius_mem, hup, h3⟩, h4⟩
    exact h6.of_eqvGen (.symm _ _ (.trans _ ((W.withLink L₁).carryTo V hF hc) _
      (.rel _ _ ((W.withLink L₁).isIsotopic_carryTo V hF hc)) (.rel _ _ (Or.inr ⟨L₂, h1, rfl⟩))))
  rw [W.existsUnique_hasVal.unique ha
    (key W.link L₀ _ isLoopFamily_slideCurves h₀ e S.isStraightUp_slide hb)]
  exact key L L₀' _ isLoopFamily_slidCurves h₀' e' S.isStraightUp_slid hb'

end FurtherNotions.RelativeHandlebody

end
