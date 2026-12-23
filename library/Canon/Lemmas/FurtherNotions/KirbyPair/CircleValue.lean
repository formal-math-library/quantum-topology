/-
A new 1-handle with a small circle through it in the picture of a family of bands.
-/
import Canon.Lemmas.FurtherNotions.KirbyPair.Picture
import Canon.Lemmas.FurtherNotions.KirbyValue.ErasedValue
import Canon.Lemmas.FurtherNotions.KirbyValue.Exists
import Canon.Lemmas.FurtherNotions.KirbyValue.NewHandle

/-!
# A small circle through the new handle of a cancelling pair

A handlebody has one 1-handle more, through which no band of a family runs.  The picture of the
family has two more coupons without legs.  When the new handle is put in at one of them, with a
small circle through it, the value of the picture stays the same.

## Main definitions

* `FurtherNotions.RelativeHandlebody.circleColours`: the colours of the coupons.

## Main results

* `FurtherNotions.RelativeHandlebody.IsPairPosition.exists_isDrawn_circle`: the value of the picture.
-/

open CategoryTheory MonoidalCategory FurtherNotions.KirbyPlug
open RibbonGraphB hiding strands

noncomputable section

namespace FurtherNotions.RelativeHandlebody

attribute [local instance] KirbyValue.rightRigidCategory

variable {N s t n : ℕ} {V V' : OneHandlebody s t} {φ : AttachingMap} {c : ℝ}
  {g : Fin n → ℝ × ℝ → V.region.Front} {g' : Fin n → ℝ × ℝ → V'.region.Front}
  {k : ℝ × ℝ → V'.region.Front}

open Classical in
/-- The colours of the coupons, when the new handle `φ` is put in at its foot `b` with a small
circle through it. -/
def circleColours (φ : AttachingMap) (b : Bool) (u : AttachingMap → Bool → Arrow (KirbyFeet N))
    (ψ : AttachingMap) (e : Bool) : Arrow (KirbyFeet (N + 1)) :=
  if ψ = φ then if e = b then Arrow.mk (used (X := 𝟙_ (KirbyFeet (N + 1))) (Y := 𝟙_ _)
    {Fin.last N} (𝟙 (𝟙_ Kirby.KirbyTangleCat))) else Arrow.mk (𝟙 (𝟙_ _))
  else (addHandle N).mapArrow.obj (u ψ e)

namespace IsPairPosition

variable (h : IsPairPosition V V' φ c g g' k)
include h

/-- The picture without the pair, with two coupons of trivial colour in the new handle. -/
theorem exists_isDrawn_trivial {ι : Fin N → AttachingMap}
    {u : AttachingMap → Bool → Arrow (KirbyFeet N)} (hu : V.IsPlugged (cutRadius fun _ => c) g ι u)
    {D : FeetDiagram N s t} (hD : V.IsDrawn (cutRadius fun _ => c) g (strands 1) u D)
    {u' : AttachingMap → Bool → Arrow (KirbyFeet N)} (hφ : ∀ e, u' φ e = Arrow.mk (𝟙 (𝟙_ _)))
    (hu' : ∀ ψ ∈ V.region.feet, u' ψ = u ψ) :
    ∃ E : FeetDiagram N s t, V'.IsDrawn (cutRadius fun _ => c) g' (strands 1) u' E ∧
      closedVal E = closedVal D := by
  have hf := h.isAttached.feet_eq
  have hcol : V'.IsColouring (cutRadius fun _ => c) g' (strands 1) u' := by
    constructor
    all_goals
      intro ψ hψ e
      obtain rfl | hψ := hf.le hψ
      · rw [h.legCount_eq_zero, hφ]
        rfl
      · rw [h.legCount_eq, hu' ψ hψ]
        first
          | exact hu.isColouring.left_eq ψ hψ e
          | exact hu.isColouring.right_eq ψ hψ e
  obtain ⟨E, hE⟩ := h.isStraight_right.exists_isDrawn h.isUpright rfl hcol
  have hh : V'.height = V.height := h.isAttached.height_eq
  have hfig : KirbyValue.erasedFigure E.figure = KirbyValue.erasedFigure D.figure := by
    rw [hE, hD]
    refine Prod.ext ?_ (Set.ext fun w => ⟨?_, ?_⟩)
    · simp only [KirbyValue.erasedFigure, OneHandlebody.picture, h.isPicturePoint_iff, hh]
    · rintro ⟨⟨ψ, hψ, e, rfl⟩, hw⟩
      obtain rfl | hψ := hf.le hψ
      · exact absurd (hφ e) hw
      · refine ⟨⟨ψ, hψ, e, ?_⟩, hw⟩
        rw [hh, hu' ψ hψ]
    · rintro ⟨⟨ψ, hψ, e, rfl⟩, hw⟩
      refine ⟨⟨ψ, hf.ge (Or.inr hψ), e, ?_⟩, hw⟩
      rw [hh, hu' ψ hψ]
  refine ⟨E, hE, ?_⟩
  rw [closedVal, KirbyValue.presentedVal_eq_of_erasedFigure_eq _ _ _ hfig, closedVal]

/-- **A small circle through the new handle.**  The picture without the pair has the same value when
the new handle is put in at its foot `b`. -/
theorem exists_isDrawn_circle {ι : Fin N → AttachingMap}
    {u : AttachingMap → Bool → Arrow (KirbyFeet N)} (hu : V.IsPlugged (cutRadius fun _ => c) g ι u)
    {D : FeetDiagram N s t} (hD : V.IsDrawn (cutRadius fun _ => c) g (strands 1) u D) (b : Bool) :
    ∃ E : FeetDiagram (N + 1) s t, V'.IsDrawn (cutRadius fun _ => c) g' (strands 1)
      (circleColours φ b u) E ∧ closedVal E = closedVal D := by
  classical
  have hf := h.isAttached.feet_eq
  let u' : AttachingMap → Bool → Arrow (KirbyFeet N) := fun ψ e =>
    if ψ = φ then Arrow.mk (𝟙 (𝟙_ _)) else u ψ e
  obtain ⟨D', hD', h₁⟩ := h.exists_isDrawn_trivial hu hD (u' := u') (fun e => if_pos rfl)
    fun ψ hψ => funext fun e => if_neg (ne_of_mem_of_not_mem hψ h.isAttached.notMem_feet)
  let w : AttachingMap → Bool → unitSquare → ℝ × ℝ × ℝ := fun ψ e =>
    unitSquare.domRestrict (V'.footSquare (cutRadius fun _ => c) ψ e)
  let K : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow (KirbyFeet N)) :=
    {z | ∃ ψ ∈ V'.region.feet, ∃ e, (ψ, e) ≠ (φ, b) ∧ z = (w ψ e, u' ψ e)}
  have hK : ∀ z ∈ K, z.1 ≠ w φ b := by
    rintro _ ⟨ψ, hψ, e, h1, rfl⟩ h2
    have hq := Diagram.mem_unitSquare_level (x := 1 / 2) ⟨by norm_num, by norm_num⟩ true
    have hr : ∀ ψ e, couponSquare (cutRadius (fun _ => c) ψ e) e (1 / 2, level true) ∈
        Metric.closedBall (0 : Space) 2 := fun ψ e => by
      have h3 := cutRadius_mem (c := fun _ => c) (φ := ψ) h.mem_Ioo e
      exact mem_closedBall_zero_iff.2
        ((norm_couponSquare_le (by linarith [h3.1]) e hq).trans h3.2.le)
    obtain ⟨rfl, rfl, -⟩ := V'.region.isFeet.injective ψ hψ φ h.isAttached.mem_feet e b _ (hr ψ e) _
      (hr φ b) (V'.injective_toCube (congrFun h2 ⟨_, hq⟩))
    exact h1 rfl
  have h₂ : D'.figure.2 = insert (w φ b, Arrow.mk (Enlargement.incl (𝟙 (𝟙_ Kirby.KirbyTangleCat)) :
      (⟨𝟙_ Kirby.KirbyTangleCat⟩ : KirbyFeet N) ⟶ ⟨𝟙_ Kirby.KirbyTangleCat⟩)) K := by
    have h3 : u' φ b = Arrow.mk (Enlargement.incl (𝟙 (𝟙_ Kirby.KirbyTangleCat)) :
        (⟨𝟙_ Kirby.KirbyTangleCat⟩ : KirbyFeet N) ⟶ ⟨𝟙_ Kirby.KirbyTangleCat⟩) :=
      (if_pos rfl).trans (congrArg Arrow.mk (Enlargement.incl_id _).symm)
    rw [hD', ← h3]
    ext z
    constructor
    · rintro ⟨ψ, hψ, e, rfl⟩
      by_cases h4 : (ψ, e) = (φ, b)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
        exact Or.inl rfl
      · exact Or.inr ⟨ψ, hψ, e, h4, rfl⟩
    · rintro (rfl | ⟨ψ, hψ, e, -, rfl⟩)
      exacts [⟨φ, h.isAttached.mem_feet, b, rfl⟩, ⟨ψ, hψ, e, rfl⟩]
  have h₃ : ∀ ψ e, (ψ, e) ≠ (φ, b) →
      circleColours φ b u ψ e = (addHandle N).mapArrow.obj (u' ψ e) := by
    intro ψ e h3
    by_cases h4 : ψ = φ
    · have h5 : e ≠ b := fun h5 => h3 (Prod.ext h4 h5)
      simp only [circleColours, if_pos h4, if_neg h5, u']
      exact (congrArg Arrow.mk ((addHandle N).map_id _)).symm
    · simp only [circleColours, if_neg h4, u']
  obtain ⟨E', hE'⟩ := exists_figure_eq_map D'
  obtain ⟨E, hE⟩ := exists_figure_eq ((congrArg Prod.snd hE').trans (figure_snd_map h₂)) (by
    rintro _ ⟨z, hz, rfl⟩
    exact hK z hz) (used {Fin.last N} (𝟙 (𝟙_ Kirby.KirbyTangleCat)))
  rw [hE'] at hE
  refine ⟨E, ?_, (closedVal_eq_of_used h₂ hK (congrArg (·.1) hE) (congrArg (·.2) hE)).trans h₁⟩
  rw [OneHandlebody.IsDrawn, hE, hD']
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun z => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨p, τ, ν, hp, a, ha, d, hd, l, rfl⟩, rfl⟩
    exact ⟨p, τ, ν, hp, a, ha, d, hd, l, rfl⟩
  · rintro ⟨p, τ, ν, hp, a, ha, d, hd, l, rfl⟩
    exact ⟨_, ⟨p, τ, ν, hp, a, ha, d, hd, l, rfl⟩, rfl⟩
  · rintro (rfl | ⟨_, ⟨ψ, hψ, e, h3, rfl⟩, rfl⟩)
    · exact ⟨φ, h.isAttached.mem_feet, b, Prod.ext rfl (by simp [circleColours])⟩
    · exact ⟨ψ, hψ, e, Prod.ext rfl (h₃ ψ e h3).symm⟩
  · rintro ⟨ψ, hψ, e, rfl⟩
    by_cases h3 : (ψ, e) = (φ, b)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
      exact Or.inl (Prod.ext rfl (by simp [circleColours]))
    · exact Or.inr ⟨_, ⟨ψ, hψ, e, h3, rfl⟩, Prod.ext rfl (h₃ ψ e h3).symm⟩

end IsPairPosition

end FurtherNotions.RelativeHandlebody

end
