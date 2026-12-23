/-
The pictures of a handle slide outside the cubes of the coupons.
-/
import Canon.Lemmas.FurtherNotions.KirbyCable.CabledFigure
import Canon.Lemmas.FurtherNotions.KirbyCable.CouponContents
import Canon.Lemmas.FurtherNotions.KirbyCable.FootPicture
import Canon.Lemmas.FurtherNotions.KirbySlide.SlidStraight

/-!
# The pictures of a handle slide outside the cubes of the coupons

Outside the cubes of the coupons the picture after a handle slide is the picture before the slide,
apart from the component over which the other one slides: this component and its parallel run
through the middle of the long boxes.

## Main results

* `FurtherNotions.KirbyCable.IsLongBoxes.exists_mem_couponCube`: the ends of the long boxes lie in the
  cubes of the coupons.
* `FurtherNotions.KirbyCable.exists_outside_eq`: the comparison of the pictures.
-/

open CategoryTheory Set Metric RibbonGraphB
open FurtherNotions.KirbyPlug FurtherNotions.CubeReplace FurtherNotions.RelativeHandlebody
open FurtherNotions.KirbySlide hiding squeeze

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- A ribbon does not depend on the speed of its frames. -/
theorem mem_frameFigure_smul {C : Type*} {h : ℝ} {F : Space → Space → Space → Prop}
    {p τ ν : Space} {m α β : ℝ} (hm : 0 < m) (hα : 0 < α) (hβ : 0 < β) (γ : ℝ) (X : C)
    (hF : F p (m • τ) ν) : (toCube h p, α • fderiv ℝ (toCube h) p τ,
      β • fderiv ℝ (toCube h) p ν + γ • fderiv ℝ (toCube h) p τ, X) ∈ frameFigure h X F :=
  ⟨p, _, ν, hF, α / m, div_pos hα hm, β, hβ, γ / m, by
    simp only [map_smul, smul_smul, div_mul_cancel₀ _ hm.ne']⟩

namespace OneHandlebody

variable {s t : ℕ} {V : OneHandlebody s t} {p τ ν : Space}

/-- The outer legs of a picture lie outside the slab. -/
theorem outerPoint_notMem_slab {ρ : AttachingMap → Bool → ℝ} (hρ : V.IsCut ρ) (x : OuterLeg s t)
    {z : ℝ} (hz : outward x.1.1 * z ∈ Icc (ρ (V.legFoot x).1 (V.legFoot x).2 / 8) 1) :
    V.outerPoint x z ∉ slab V.height := by
  rintro ⟨h1, h2⟩
  have h3 := (hρ.mem _ (V.legFoot x).1.2 (V.legFoot x).2).1
  obtain ⟨⟨top, i, e⟩, hi⟩ := x
  cases top <;> simp [outerPoint, legFoot, outward, standardFoot_zero_two] at h1 h2 h3 hz <;>
    linarith [hz.1]

/-- The cores of straight bands outside the cubes of the feet lie outside larger spheres. -/
theorem IsStraightUp.exists_apply_ne {n : ℕ} {g : Fin n → ℝ × ℝ → V.region.Front} {c : ℝ}
    (hg : V.IsStraightUp g c) : ∃ δ > 0, ∀ φ ∈ V.region.feet, ∀ e r₀, IsUprightFoot φ e r₀ →
      ∀ a b, a < b → b < cutRadius (fun _ => c) φ e + δ → ∀ k l,
        IsFootProfile (V.legSide φ) (cutRadius (fun _ => c) φ e) a b k l → b < 2 ∧ ∀ p τ ν,
          V.region.IsFrame id g p τ ν → p ∉ φ e '' ball 0 (cutRadius (fun _ => c) φ e) →
            toCube V.height p ∉ footCube V.height (φ e 0) r₀ k l '' Icc 0 1 →
              ∀ v, ‖v‖ ≤ b → φ e v ≠ p := by
  obtain ⟨δ, hδ, h⟩ := hg.exists_isShellStep
  refine ⟨δ, hδ, fun φ hφ e r₀ hup a b hab hb k l hf => ?_⟩
  obtain ⟨-, ρ', hs⟩ := h φ hφ e a b (hf.mem.1.trans hf.mem.2) hab hb
  refine ⟨hs.snd_lt.trans hs.lt_two, fun p τ ν hp hpb hpK v hv => ?_⟩
  rintro rfl
  obtain ⟨τ', ν', hp', -⟩ := (Region.isFrame_apply_iff hφ (mem_closedBall_zero_iff.2
    (hv.trans (hs.snd_lt.trans hs.lt_two).le))).1 hp
  exact hpK (hs.toCube_mem_of_isFrame hup hf
    ⟨not_lt.1 fun h => hpb ⟨v, mem_ball_zero_iff.2 h, rfl⟩, hv⟩ hp')

namespace StraightSlide

variable {S : V.StraightSlide}

/-- A point outside the spheres that is not drawn in the box is not in the box. -/
theorem notMem_trace_boxPoints
    (hp : ∀ φ ∈ V.region.feet, ∀ e, p ∉ φ e '' ball 0 (S.radii φ e))
    (hb : toCube V.height p ∉ S.box '' Icc 0 1) : p ∉ V.region.trace S.boxPoints := by
  rintro ⟨hpo, q, hq, e⟩
  have hy : (slidePlane q, q.1 - 1 / 2) ∈ slideBox := by
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := hq
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h1 h2 h3 h4 h5 h6
    refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;>
      simp only [slidePlane] <;> linarith
  obtain ⟨h1, h2⟩ := S.mem_trace _ hy
  obtain h3 | ⟨φ, hφ, d, v, hv, h3, rfl⟩ :=
    Region.toFront_eq_toFront_iff.1 ((mem_singleton_iff.1 h2).trans e)
  · exact hb ⟨q, hq, congrArg (toCube V.height) h3⟩
  · exact hp φ hφ (!d) ⟨_, mem_ball_zero_iff.2 (norm_invert_lt (isCut_cutRadius fun _ _ =>
      S.radius_mem) hφ ((OneHandlebody.mem_cut.1 (S.mem_cut _ hy)).2 φ hφ d v h3.symm)), rfl⟩

/-- The cores beside the tube are not drawn on the core of the tube. -/
theorem toCube_notMem_coreSet (h : V.region.IsFrame id S.beside p τ ν) :
    toCube V.height p ∉ V.coreSet S.before (Fin.natAdd S.count 1) := by
  obtain ⟨i, x, κ, -, hκ, rfl, -⟩ := h
  intro h
  obtain ⟨y, h1⟩ := toCube_mem_coreSet_iff.1 h
  obtain ⟨j, hj, hij⟩ : ∃ j ≠ Fin.natAdd S.count 1, S.beside i = S.before j := by
    induction i using Fin.addCases with
    | left i => exact ⟨Fin.castAdd 2 i, by simp [Fin.ext_iff]; lia, by simp [beside, before]⟩
    | right i => exact ⟨Fin.natAdd S.count 0, by simp [Fin.ext_iff], by
        simp [beside, before, slideCurves]⟩
  rw [hij] at hκ
  exact hj (S.isStraightUp_slide.1.isBandGerm.2.2.2.1 _ _ _ _
    ((mem_singleton_iff.1 hκ.self_of_nhds.2).symm.trans (mem_singleton_iff.1 h1.2))).1

end StraightSlide

end OneHandlebody

end FurtherNotions.RelativeHandlebody

namespace FurtherNotions.KirbyCable

attribute [local instance] KirbyValue.rightRigidCategory

/-- The ribbons at the coupon in a box lie in the box. -/
theorem mem_image_of_mem_boxLegs {C : Type*} [Category* C] {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {slid : Bool}
    {X : C} {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ boxLegs Φ slid X) :
    z.1 ∈ Φ '' Icc 0 1 := by
  obtain ⟨top, x, hx, h, hh, -, -, -, -, -, rfl⟩ := hz
  have h1 : x.1 ∈ Icc (0 : ℝ) 1 := by
    cases slid
    · rcases hx with rfl | rfl <;> norm_num
    · rcases hx with rfl | rfl | rfl <;> norm_num
  have h2 : h ∈ Icc (0 : ℝ) 1 := by
    cases top <;> simp only [if_true, Bool.false_eq_true, if_false] at hh <;>
      constructor <;> linarith [hh.1, hh.2]
  exact ⟨_, ⟨⟨by norm_num, h1.1, h2.1⟩, by norm_num, h1.2, h2.2⟩, rfl⟩

variable {s t N : ℕ} {V : OneHandlebody s t} {S : V.StraightSlide} {r a b : AttachingMap → Bool → ℝ}
  {k l : AttachingMap → Bool → ℝ → ℝ} {κ : Type} {side : κ × Bool → CouponSide}
  {y η : κ × Bool → ℝ} {ε : CouponSide → ℝ} {Ψ : κ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

namespace IsLongBoxes

variable (h : IsLongBoxes S r a b side y η ε Ψ)
include h

/-- The ends of the long boxes lie in the cubes of the coupons. -/
theorem exists_mem_couponCube (hf : ∀ φ ∈ V.region.feet, ∀ e,
      IsFootProfile (V.legSide φ) (S.radii φ e) (a φ e) (b φ e) (k φ e) (l φ e))
    {x : κ × Bool} {q : ℝ × ℝ × ℝ} (hq : q ∈ endPart x.2) :
    ∃ i, Ψ x.1 q ∈ couponCube S r k l i '' Icc 0 1 := by
  have h1 : Ψ x.1 q = sideChart S r a b (side x)
    (endMap x.2 (sideUp V (side x)) (y x) (η x) (ε (side x)) q) := (h.eq_end x q hq).self_of_nhds
  have h2 := fun hy => endMap_mem (h.width_pos x).le
    (Ioc_subset_Icc_self (h.thickness_mem (side x))) (up := sideUp V (side x)) (y := y x) hy hq
  rw [h1]
  generalize endMap x.2 (sideUp V (side x)) (y x) (η x) (ε (side x)) q = z at h2
  rcases hx : side x with ⟨φ, e⟩ | top <;> rw [hx] at h2
  · have hφ := h.mem_feet x φ e hx
    obtain ⟨δ, hδ, h3⟩ := (hf φ hφ e).exists_eq_shellBox
    obtain ⟨⟨h4, h5, h6⟩, h7, h8, h9⟩ := h2 ((h.range_subset x φ e hx).trans
      fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    simp only [Prod.snd_zero, Prod.snd_one] at h6 h9
    refine ⟨some ⟨(φ, e), hφ⟩, squeeze (V.legSide φ) z, ⟨⟨h4, h5, ?_⟩, h7, h8, ?_⟩,
      congrArg (fun v => toCube V.height (φ e 0 + r φ e • v))
        (h3 z ⟨by linarith, by linarith⟩)⟩ <;>
      cases V.legSide φ <;> simp [squeeze, level] <;> linarith
  · obtain ⟨rfl, hy, hη⟩ := h.eq_not x top hx
    obtain ⟨⟨h4, h5, h6⟩, h7, h8, h9⟩ := h2 (by
      have h3 : xor x.2 (!x.2) = true := by cases x.2 <;> rfl
      rw [hy, hη, sideUp, h3]
      exact Icc_subset_Icc (by norm_num) (by norm_num))
    simp only [Prod.snd_zero, Prod.snd_one] at h6 h9
    refine ⟨none, (z.1, z.2.1, (z.2.2 + 2 * level (!x.2)) / 3), ⟨⟨h4, h5, ?_⟩, h7, h8, ?_⟩,
      rfl⟩ <;> cases x.2 <;> simp [level] <;> linarith

/-- The middle of the long boxes lies outside the cubes of the coupons. -/
theorem notMem_couponCube {δ : ℝ} (hs : IsSmallShells S r a b k l δ)
    (hb : ∀ φ ∈ V.region.feet, ∀ e, b φ e < 2) {j : κ} {q : ℝ × ℝ × ℝ} (hq : q ∈ Icc 0 1)
    (hqe : ∀ d, q ∉ endPart d) : Ψ j q ∉ ⋃ i, couponCube S r k l i '' Icc 0 1 := by
  intro h1
  obtain ⟨_ | ⟨⟨φ, e⟩, hφ⟩, h2⟩ := mem_iUnion.1 h1
  · obtain ⟨d, hd, -⟩ := h.exists_box j q hq h2
    exact hqe d hd
  · obtain ⟨p, hp, hpq⟩ := h.mem_cut j q hq
    rw [← hpq] at h2
    obtain ⟨v, rfl, hvb, -⟩ := ((hs.isUprightFoot φ hφ e).toCube_mem_footCube_iff V.height_pos
      (hs.isFootProfile φ hφ e) (hb φ hφ e).le).1 h2
    obtain ⟨d, hd, -⟩ := h.exists_foot j q hq φ hφ e v hvb hpq
    exact hqe d hd

/-- The component `K` and its parallel in the long boxes. -/
theorem frameFigure_eq (j : κ) (i : Fin 2) : {z | z ∈ frameFigure V.height () (V.region.IsFrame id
      ((![S.parallel (1 / 2) (-1), S.parallel 0 1] :
        Fin 2 → Fin 1 → ℝ × ℝ → V.region.Front) i)) ∧ z.1 ∈ Ψ j '' Icc 0 1} =
    {z | ∃ x ∈ Icc (0 : ℝ) 1, ∃ α > (0 : ℝ), ∃ β > (0 : ℝ), ∃ γ : ℝ,
      z = (Ψ j (1 / 2, (![1 / 4, 3 / 4] : Fin 2 → ℝ) i, x),
        fderiv ℝ (Ψ j) (1 / 2, (![1 / 4, 3 / 4] : Fin 2 → ℝ) i, x)
          (0, 0, α * outward (![false, true] i)),
        fderiv ℝ (Ψ j) (1 / 2, (![1 / 4, 3 / 4] : Fin 2 → ℝ) i, x) (β, 0, γ), ())} := by
  fin_cases i
  · simpa [outward] using h.parallel_eq j
  · simpa [outward] using h.core_eq j

end IsLongBoxes

variable (S) in
/-- **The two pictures outside the cubes of the coupons.** -/
theorem exists_outside_eq : ∃ δ > 0, ∀ r a b k l, IsSmallShells S r a b k l δ →
      ∀ {κ : Type} {side : κ × Bool → CouponSide} {y η : κ × Bool → ℝ} {ε : CouponSide → ℝ}
        {Ψ : κ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}, IsLongBoxes S r a b side y η ε Ψ →
      ∀ (u : AttachingMap → Bool → Arrow (KirbyFeet N)) (w : Arrow (KirbyFeet N)),
        outside (⋃ i, couponCube S r k l i '' Icc 0 1) (slidFigure S u w) =
          outside ((⋃ i, couponCube S r k l i '' Icc 0 1) ∪ ⋃ k, Ψ k '' Icc 0 1)
            (cabledFigure S u w) ⊔ ⨆ k, (armMiddle N).map (Ψ k) := by
  have hρ : V.IsCut S.radii := OneHandlebody.isCut_cutRadius fun _ _ => S.radius_mem
  obtain ⟨δ₁, hδ₁, h₁⟩ := S.isStraightUp_slide.exists_apply_ne
  obtain ⟨δ₂, hδ₂, h₂⟩ := S.isStraightUp_slid.exists_apply_ne
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r a b k l hs κ side y η ε Ψ h u w => ?_⟩
  replace h₁ := fun φ hφ e => h₁ φ hφ e _ (hs.isUprightFoot φ hφ e) _ _ (hs.lt φ hφ e)
    ((hs.lt_add φ hφ e).trans_le (add_le_add_right (min_le_left _ _) _)) _ _
    (hs.isFootProfile φ hφ e)
  replace h₂ := fun φ hφ e => h₂ φ hφ e _ (hs.isUprightFoot φ hφ e) _ _ (hs.lt φ hφ e)
    ((hs.lt_add φ hφ e).trans_le (add_le_add_right (min_le_right _ _) _)) _ _
    (hs.isFootProfile φ hφ e)
  set K := ⋃ i, couponCube S r k l i '' Icc 0 1 with hK
  have hbox : ∀ {z}, z ∉ K → z ∉ S.box '' Icc 0 1 := fun hz h => hz (mem_iUnion.2 ⟨none, h⟩)
  have hfoot : ∀ {z}, z ∉ K → ∀ φ ∈ V.region.feet, ∀ e,
      z ∉ footCube V.height (φ e 0) (r φ e) (k φ e) (l φ e) '' Icc 0 1 := fun hz φ hφ e h =>
    hz (mem_iUnion.2 ⟨some ⟨(φ, e), hφ⟩, h⟩)
  have harm : ∀ z, z ∈ (⨆ k, (armMiddle N).map (Ψ k)).1 ↔ ∃ j i, z ∈ ((lineFigure
      ((![1 / 4, 3 / 4] : Fin 2 → ℝ) i) (KirbyPlug.strands 1 : KirbyFeet N) (![false, true] i)
      (Ioo (1 / 3) (2 / 3))).map (Ψ j)).1 := fun z => by
    simp [armMiddle, Figure.map_iSup, Prod.fst_iSup]
  have hq : ∀ (i : Fin 2), ∀ x ∈ Icc (0 : ℝ) 1,
      ((1 / 2 : ℝ), (![1 / 4, 3 / 4] : Fin 2 → ℝ) i, x) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := fun i x hx => by
    have h1 : (![1 / 4, 3 / 4] : Fin 2 → ℝ) i ∈ Icc (0 : ℝ) 1 := by fin_cases i <;> norm_num
    exact ⟨⟨by norm_num, h1.1, hx.1⟩, by norm_num, h1.2, hx.2⟩
  -- the outer legs
  have hleg : ∀ {p}, p ∉ slab V.height →
      toCube V.height p ∉ V.coreSet S.before (Fin.natAdd S.count 1) ∧
        toCube V.height p ∉ ⋃ j, Ψ j '' Icc 0 1 := fun {p} hp => by
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · obtain ⟨_, h1, -⟩ := OneHandlebody.toCube_mem_coreSet_iff.1 h'
      exact hp (OneHandlebody.mem_outside.1 h1).1
    · obtain ⟨j, q, hq, h1⟩ := mem_iUnion.1 h'
      obtain ⟨p', h2, h3⟩ := h.mem_cut j q hq
      obtain rfl := V.injective_toCube (h3.trans h1)
      exact hp (OneHandlebody.mem_cut.1 h2).1
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) ?_
  · rintro ⟨⟨⟨p, τ, ν, hp, α, hα, β, hβ, γ, rfl⟩, -⟩ | hz, hzK⟩
    · obtain ⟨hf, hpb⟩ | ⟨x, z, hz, rfl, rfl, rfl⟩ := OneHandlebody.isPicturePoint_iff.1 hp
      · obtain ⟨m, hm, hf' | hf'⟩ := OneHandlebody.StraightSlide.exists_isFrame_of_slid
          (f := id) (OneHandlebody.StraightSlide.notMem_trace_boxPoints hpb (hbox hzK)) hf
        · refine Or.inl ⟨⟨_, Or.inl ⟨mem_frameFigure_smul hm hα hβ γ (KirbyPlug.strands 1) (.outside
            (OneHandlebody.StraightSlide.isFrame_iff.2 (.inl hf')) hpb), hbox hzK⟩, ?_⟩, ?_⟩
          · simp only [if_neg (OneHandlebody.StraightSlide.toCube_notMem_coreSet hf')]
          · refine not_or.2 ⟨hzK, fun h' => ?_⟩
            obtain ⟨j, hj⟩ := mem_iUnion.1 h'
            exact h.beside_notMem j _ _ _ hf' hj
        · obtain ⟨j, hj⟩ := h.exists_mem p _ _ hf' (fun φ hφ e => (h₂ φ hφ e).2 p τ ν hf
            (hpb φ hφ e) (hfoot hzK φ hφ e)) (hbox hzK)
          obtain ⟨i, hi⟩ : ∃ i, V.region.IsFrame id ((![S.parallel (1 / 2) (-1), S.parallel 0 1] :
              Fin 2 → Fin 1 → ℝ × ℝ → V.region.Front) i) p (m • τ) ν :=
            hf'.elim (fun h => ⟨1, h⟩) fun h => ⟨0, h⟩
          obtain ⟨x, hx, α', hα', β', hβ', γ', e⟩ :=
            (h.frameFigure_eq j i).subset ⟨mem_frameFigure_smul hm hα hβ γ () hi, hj⟩
          simp only [Prod.mk.injEq, and_true] at e
          obtain ⟨e1, e2, e3⟩ := e
          have hx' : x ∈ Ioo (1 / 3 : ℝ) (2 / 3) := by
            by_contra hx'
            obtain ⟨d, hd⟩ : ∃ d,
                ((1 / 2 : ℝ), (![1 / 4, 3 / 4] : Fin 2 → ℝ) i, x) ∈ endPart d := by
              rcases le_or_gt x (1 / 3) with h3 | h3
              · exact ⟨false, hq i x hx, by simpa [outward, level] using h3⟩
              · refine ⟨true, hq i x hx, ?_⟩
                have := not_lt.1 fun h4 => hx' ⟨h3, h4⟩
                simp only [outward, level, Bool.not_true, Bool.false_eq_true, if_false, if_true]
                linarith
            exact hzK (e1 ▸ mem_iUnion.2
              (h.exists_mem_couponCube (x := (j, d)) hs.isFootProfile hd))
          exact Or.inr ((harm _).2 ⟨j, i, _,
            mem_lineFigure_iff.2 ⟨x, hx', α', hα', β', hβ', γ', rfl⟩, by rw [e1, e2, e3]⟩)
      · obtain ⟨h3, h4⟩ := hleg (OneHandlebody.outerPoint_notMem_slab hρ x hz)
        exact Or.inl ⟨⟨_, Or.inl ⟨⟨_, _, _, V.isPicturePoint_outerPoint S.radii S.before x hz,
          α, hα, β, hβ, γ, rfl⟩, hbox hzK⟩, by simp only [if_neg h3]⟩, not_or.2 ⟨hzK, h4⟩⟩
    · exact absurd (mem_image_of_mem_boxLegs hz) (hbox hzK)
  · rintro (⟨⟨z, ⟨⟨p, τ, ν, hp, α, hα, β, hβ, γ, rfl⟩, -⟩ | hz, rfl⟩, hzK⟩ | hz)
    · obtain ⟨hpK, hpΨ⟩ := not_or.1 hzK
      replace hpK : toCube V.height p ∉ K := hpK
      obtain ⟨hf, hpb⟩ | ⟨x, z, hz, rfl, rfl, rfl⟩ := OneHandlebody.isPicturePoint_iff.1 hp
      · obtain hf' | hf' := OneHandlebody.StraightSlide.isFrame_iff.1 hf
        · obtain ⟨m, hm, h3⟩ := OneHandlebody.StraightSlide.exists_isFrame_slid (f := id)
            (OneHandlebody.StraightSlide.notMem_trace_boxPoints hpb (hbox hpK)) (.inl hf')
          simp only [if_neg (OneHandlebody.StraightSlide.toCube_notMem_coreSet hf')]
          exact ⟨Or.inl ⟨mem_frameFigure_smul hm hα hβ γ _ (.outside h3 hpb), hbox hpK⟩, hpK⟩
        · exact absurd (mem_iUnion.2 (h.exists_mem p _ _ (.inl hf') (fun φ hφ e => (h₁ φ hφ e).2
            p τ ν hf (hpb φ hφ e) (hfoot hpK φ hφ e)) (hbox hpK))) hpΨ
      · simp only [if_neg (hleg (OneHandlebody.outerPoint_notMem_slab hρ x hz)).1]
        exact ⟨Or.inl ⟨⟨_, _, _, V.isPicturePoint_outerPoint S.radii S.after x hz, α, hα, β,
          hβ, γ, rfl⟩, hbox hpK⟩, hpK⟩
    · exact absurd (mem_image_of_mem_boxLegs hz) (hbox (not_or.1 hzK).1)
    · obtain ⟨j, i, _, hz', rfl⟩ := (harm z).1 hz
      obtain ⟨x, hx, α, hα, β, hβ, γ, rfl⟩ := mem_lineFigure_iff.1 hz'
      have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      obtain ⟨⟨p, τ, ν, hf, α', hα', β', hβ', γ', e⟩, -⟩ :=
        (h.frameFigure_eq j i).superset ⟨x, hx', α, hα, β, hβ, γ, rfl⟩
      simp only [Prod.mk.injEq, and_true] at e
      obtain ⟨e1, e2, e3⟩ := e
      have hqe : ∀ d, ((1 / 2 : ℝ), (![1 / 4, 3 / 4] : Fin 2 → ℝ) i, x) ∉ endPart d := by
        rintro d ⟨-, h3⟩
        cases d <;> simp [outward, level] at h3 <;> linarith [hx.1, hx.2]
      have hpK := h.notMem_couponCube hs (fun φ hφ e => (h₁ φ hφ e).1) (j := j) (hq i x hx') hqe
      have hpb : ∀ φ ∈ V.region.feet, ∀ e, p ∉ φ e '' ball 0 (S.radii φ e) := by
        rintro φ hφ e ⟨v, hv, rfl⟩
        have hf := hs.isFootProfile φ hφ e
        obtain ⟨d, hd, -⟩ := h.exists_foot j _ (hq i x hx') φ hφ e v ((mem_ball_zero_iff.1 hv).trans
          (hf.mem.1.trans (hf.mem.2.trans (hs.lt φ hφ e)))).le e1.symm
        exact hqe d hd
      rw [e1] at hpK
      obtain ⟨m, hm, h3⟩ := OneHandlebody.StraightSlide.exists_isFrame_slid (S := S) (f := id)
        (p := p) (τ := τ) (ν := ν)
        (OneHandlebody.StraightSlide.notMem_trace_boxPoints hpb (hbox hpK)) (.inr (by
          fin_cases i
          exacts [.inr hf, .inl hf]))
      change (Ψ j _, fderiv ℝ (Ψ j) _ _, fderiv ℝ (Ψ j) _ _, _) ∈ _
      rw [e1, e2, e3]
      exact ⟨Or.inl ⟨mem_frameFigure_smul hm hα' hβ' γ' _ (.outside h3 hpb), hbox hpK⟩, hpK⟩
  · have hsnd : ∀ {n} (g : Fin n → ℝ × ℝ → V.region.Front) (slid : Bool), ∀ w' ∈ (boxed S.box slid
        (KirbyPlug.strands 1) w (V.picture S.radii g (KirbyPlug.strands 1) u)).2,
        ¬ Disjoint (range w'.1) K := by
      have h3 : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ unitSquare := ⟨⟨by norm_num, by norm_num⟩, by norm_num,
        by norm_num⟩
      rintro n g slid w' (rfl | ⟨φ, hφ, e, rfl⟩) <;>
        refine not_disjoint_iff.2 ⟨_, ⟨⟨_, h3⟩, rfl⟩, ?_⟩
      · exact mem_iUnion.2 ⟨none, _, ⟨⟨by norm_num, by norm_num, by norm_num⟩, by norm_num,
          by norm_num, by norm_num⟩, rfl⟩
      · exact mem_iUnion.2 ⟨some ⟨(φ, e), hφ⟩, (hs.isUprightFoot φ hφ e).centre_mem_footCube
          V.height_pos (hs.isFootProfile φ hφ e) (h₁ φ hφ e).1.le (by linarith [(hρ.mem φ hφ e).1])⟩
    have h3 : (outside K (slidFigure S u w)).2 = ∅ :=
      eq_empty_iff_forall_notMem.2 fun w' hw => hsnd _ true w' hw.1 hw.2
    have h4 : (outside (K ∪ ⋃ k, Ψ k '' Icc 0 1) (cabledFigure S u w)).2 = ∅ :=
      eq_empty_iff_forall_notMem.2 fun w' hw => hsnd _ false w' hw.1 (disjoint_union_right.1 hw.2).1
    rw [Prod.snd_sup, h3, h4]
    simp [armMiddle, lineFigure, curveFigureOn, Figure.map, Prod.snd_iSup]

end FurtherNotions.KirbyCable

end
