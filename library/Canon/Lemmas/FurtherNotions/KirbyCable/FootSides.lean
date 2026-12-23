/-
The legs at the feet in the pictures of a handle slide.
-/
import Canon.Lemmas.FurtherNotions.KirbyCable.BoxedLines
import Canon.Lemmas.FurtherNotions.KirbyCable.CutDistance
import Canon.Lemmas.FurtherNotions.KirbyCable.OutsideCubes
import Canon.Lemmas.FurtherNotions.KirbyValue.OneRadius

/-!
# The legs at the feet in the pictures of a handle slide

In the cube of a foot the pictures before and after a handle slide consist of the coupon with radial
legs.  The legs after the slide are the ones before the slide and one more leg beside every leg of
the component over which the other one slides.

## Main results

* `FurtherNotions.RelativeHandlebody.footFigure_recolour`: a coupon with legs of other colours.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.legPlaces_before`,
  `FurtherNotions.RelativeHandlebody.OneHandlebody.StraightSlide.legPlaces_after`: the places of the
  legs.
* `FurtherNotions.KirbyCable.exists_isSide_foot`: the two pictures in the cube of a foot.
-/

open CategoryTheory Set Metric RibbonGraphB
open FurtherNotions.KirbyPlug FurtherNotions.CubeReplace FurtherNotions.RelativeHandlebody
open FurtherNotions.KirbySlide hiding squeeze

noncomputable section

namespace FurtherNotions.RelativeHandlebody

section

variable {C : Type*} [Category* C] {A B A' B' : Boundary C} {H r c : ℝ} {p : Space} {b : Bool → ℝ}
  {a : Arrow C}

/-- The legs of a coupon. -/
theorem mem_footFigure_fst_iff {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ (footFigure H p r c b A B a).1 ↔ ∃ d : Bool, ∃ x ∈ (if d then B else A).pts,
      z ∈ (rayFigure H p r (boxDirection d (1 / 2, x.1.2)) (Icc c (b d))
        (outward d * outward x.2.2.2) x.2.2.1).1 := by
  simp only [footFigure, Prod.fst_sup, Prod.fst_iSup, Set.sup_eq_union, Set.iSup_eq_iUnion,
    union_empty, mem_iUnion]
  refine exists_congr fun d => ⟨fun ⟨j, hj⟩ => ⟨_, Boundary.get_pointList_mem _ j, hj⟩, ?_⟩
  rintro ⟨x, hx, hz⟩
  obtain ⟨j, rfl⟩ := List.get_of_mem (Boundary.mem_pointList _ |>.2 hx)
  exact ⟨j, hz⟩

/-- **The colours of the legs of a coupon.** -/
theorem footFigure_recolour (f : ℝ × ℝ × ℝ → C) (χ : Bool → ℝ → C)
    (h : ∀ d : Bool, (if d then B' else A').pts =
      (fun x => (x.1, x.2.1, χ d x.1.2, x.2.2.2)) '' (if d then B else A).pts)
    (hf : ∀ d : Bool, ∀ x ∈ (if d then B else A).pts, ∀ R ∈ Icc c (b d),
      f (toCube H (p + (r * R) • boxDirection d (1 / 2, x.1.2))) = χ d x.1.2) :
    ({z | ∃ z' ∈ (footFigure H p r c b A B a).1, z = (z'.1, z'.2.1, z'.2.2.1, f z'.1)},
      (footFigure H p r c b A B a).2) = footFigure H p r c b A' B' a := by
  refine Prod.ext (Set.ext fun z => ?_) (by simp [footFigure, rayFigure, Prod.snd_iSup])
  rw [mem_footFigure_fst_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨d, x, hx, R, hR, α, hα, β, hβ, k, rfl⟩ := mem_footFigure_fst_iff.1 hz
    exact ⟨d, _, (h d).ge ⟨x, hx, rfl⟩, R, hR, α, hα, β, hβ, k, by rw [hf d x hx R hR]⟩
  · rintro ⟨d, x, hx, R, hR, α, hα, β, hβ, k, rfl⟩
    obtain ⟨x', hx', rfl⟩ := (h d).le hx
    exact ⟨_, mem_footFigure_fst_iff.2 ⟨d, x', hx', R, hR, α, hα, β, hβ, k, rfl⟩, by
      rw [hf d x' hx' R hR]⟩

end

namespace OneHandlebody

variable {s t : ℕ} {V : OneHandlebody s t} {φ : AttachingMap} {e top : Bool} {R : ℝ}

/-- The legs of radial bands form a boundary. -/
theorem IsShellStep.exists_boundary {n : ℕ} {g : Fin n → ℝ × ℝ → V.region.Front}
    {ρ ρ' : AttachingMap → Bool → ℝ} {a b : ℝ} (h : V.IsShellStep g ρ ρ' φ e (V.legSide φ) a b)
    (hg : V.IsStraight ρ g) (N : ℕ) : ∃ P : Boundary (KirbyFeet N),
      P.pts = (fun x => ((1 / 2, x.1), (1, 0), KirbyPlug.strands 1, x.2)) ''
        V.legPlaces g φ e (V.legSide φ) b := by
  obtain ⟨a', ha, ha'⟩ := exists_between h.lt_fst
  obtain ⟨b', hb, hb'⟩ := exists_between h.snd_lt
  obtain ⟨P, Q, -, hP, hQ, -⟩ := h.exists_tangle (N := N) rfl hg.isBandGerm
    (hg.isCut.mem φ h.mem e).1 ha ha' hb hb'
  have h0 : 0 < b := h.pos.trans (h.lt_fst.trans h.lt)
  have h1 : V.legPlaces g φ e (V.legSide φ) b' = V.legPlaces g φ e (V.legSide φ) b :=
    (h.isRadialZone_snd.legPlaces_subset ⟨hb.le, hb'.le⟩ ⟨le_rfl, h.snd_lt.le⟩ (h0.trans hb)
      h0).antisymm (h.isRadialZone_snd.legPlaces_subset ⟨le_rfl, h.snd_lt.le⟩ ⟨hb.le, hb'.le⟩ h0
        (h0.trans hb))
  rw [← h1]
  cases h2 : V.legSide φ <;> rw [h2] at hP hQ
  exacts [⟨P, hP⟩, ⟨Q, hQ⟩]

/-- On the side of its outer leg a coupon lies outside the slab. -/
theorem add_smul_boxDirection_notMem_slab
    (h : ∃ x : OuterLeg s t, ((V.legFoot x).1.1, (V.legFoot x).2) = (φ, e)) {r : ℝ} (hr : 0 < r)
    (q : ℝ × ℝ) : φ e 0 + r • boxDirection (!V.legSide φ) q ∉ slab V.height := by
  have h1 := mul_pos hr (inv_pos.2 (sqrt_box_pos q))
  rintro ⟨h2, h3⟩
  have h4 : (φ e 0 + r • boxDirection (!V.legSide φ) q) 2 = φ e 0 2 +
      r * (√((4 * q.2 - 2) ^ 2 + (2 - 4 * q.1) ^ 2 + 1))⁻¹ * outward (!V.legSide φ) := by
    simp [boxDirection, boxVector_two, mul_assoc]
  have h5 := exists_legFoot_iff.1 h
  rw [mem_ofPred_eq, h4] at h2 h3
  cases h6 : !V.legSide φ <;> rw [h6] at h2 h3 h5
  · obtain ⟨i, -, rfl⟩ := h5
    simp only [standardFoot_zero_two, outward, Bool.false_eq_true, if_false] at h2
    linarith
  · obtain ⟨i, -, rfl⟩ := h5
    simp only [standardFoot_zero_two, outward, if_true] at h3
    linarith

namespace StraightSlide

variable {S : V.StraightSlide}

/-- The legs before a handle slide. -/
theorem legPlaces_before : V.legPlaces S.before φ e top R =
    V.legPlaces S.beside φ e top R ∪ V.legPlaces (S.parallel 0 1) φ e top R := by
  ext x
  constructor
  · rintro ⟨k, hk, ν, hf⟩
    exact (isFrame_iff.1 hf).imp (fun h => ⟨k, hk, ν, h⟩) fun h => ⟨k, hk, ν, h⟩
  · rintro (⟨k, hk, ν, hf⟩ | ⟨k, hk, ν, hf⟩)
    exacts [⟨k, hk, ν, isFrame_iff.2 (Or.inl hf)⟩, ⟨k, hk, ν, isFrame_iff.2 (Or.inr hf)⟩]

/-- The legs after a handle slide. -/
theorem legPlaces_after (hR : 0 ≤ R) (hp : ∀ v, ‖v‖ = R → φ e v ∉ V.region.trace S.boxPoints) :
    V.legPlaces S.after φ e top R =
      V.legPlaces S.beside φ e top R ∪ (V.legPlaces (S.parallel 0 1) φ e top R ∪
        V.legPlaces (S.parallel (1 / 2) (-1)) φ e top R) := by
  have hn : ∀ y, ‖mirror e (R • boxDirection top (1 / 2, y))‖ = R := fun y => by
    rw [norm_mirror, norm_smul, norm_boxDirection, mul_one, Real.norm_of_nonneg hR]
  have hm : ∀ (m k σ : ℝ) (u : Space), m • mirror e ((k * σ) • u) = mirror e ((m * k * σ) • u) :=
    fun m k σ u => by rw [← mirror_smul, smul_smul, mul_assoc]
  ext x
  constructor
  · rintro ⟨k, hk, ν, hf⟩
    obtain ⟨m, hm0, h⟩ := exists_isFrame_of_slid (hp _ (hn x.1)) hf
    simp only [hm] at h
    exact h.imp (fun h => ⟨_, mul_pos hm0 hk, ν, h⟩) fun h =>
      h.imp (fun h => ⟨_, mul_pos hm0 hk, ν, h⟩) fun h => ⟨_, mul_pos hm0 hk, ν, h⟩
  · have key : ∀ {k ν}, 0 < k → (∃ m > (0 : ℝ), V.region.IsFrame (φ e) S.after
        (mirror e (R • boxDirection top (1 / 2, x.1)))
        (m • mirror e ((k * (outward x.2 * outward top)) • boxDirection top (1 / 2, x.1))) ν) →
        x ∈ V.legPlaces S.after φ e top R := fun hk ⟨m, hm0, h⟩ =>
      ⟨_, mul_pos hm0 hk, _, by rwa [hm] at h⟩
    rintro (⟨k, hk, ν, h⟩ | ⟨k, hk, ν, h⟩ | ⟨k, hk, ν, h⟩)
    exacts [key hk (exists_isFrame_slid (hp _ (hn x.1)) (.inl h)),
      key hk (exists_isFrame_slid (hp _ (hn x.1)) (.inr (.inl h))),
      key hk (exists_isFrame_slid (hp _ (hn x.1)) (.inr (.inr h)))]

end StraightSlide

end OneHandlebody

end FurtherNotions.RelativeHandlebody

namespace FurtherNotions.KirbyCable

section

variable {C : Type*} [Category* C] {K : Set (ℝ × ℝ × ℝ)} {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- A coupon in a box is not seen outside the box. -/
theorem inside_boxed (h : Disjoint K (Φ '' Icc 0 1)) (slid : Bool) (X : C) (a : Arrow C)
    (T : Figure C) : inside K (boxed Φ slid X a T) = inside K T := by
  refine Prod.ext (Set.ext fun z => ⟨?_, fun ⟨hz, hK⟩ =>
    ⟨Or.inl ⟨hz, h.notMem_of_mem_left hK⟩, hK⟩⟩) (Set.ext fun w => ⟨?_, fun ⟨hw, hK⟩ =>
      ⟨Or.inr hw, hK⟩⟩)
  · rintro ⟨⟨hz, -⟩ | hz, hK⟩
    exacts [⟨hz, hK⟩, absurd (mem_image_of_mem_boxLegs hz) (h.notMem_of_mem_left hK)]
  · rintro ⟨rfl | hw, _, ⟨q, rfl⟩, hK⟩
    · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := q.2
      refine (h.notMem_of_mem_left hK ⟨_, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, rfl⟩).elim
      all_goals simp; try linarith
    · exact ⟨hw, _, ⟨q, rfl⟩, hK⟩

end

attribute [local instance] KirbyValue.rightRigidCategory

variable {s t N : ℕ} {V : OneHandlebody s t} {S : V.StraightSlide} {r a b : AttachingMap → Bool → ℝ}
  {κ : Type} {side : κ × Bool → CouponSide} {y η : κ × Bool → ℝ} {ε : CouponSide → ℝ}
  {Ψ : κ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

namespace IsLongBoxes

variable (h : IsLongBoxes S r a b side y η ε Ψ)
include h

/-- The ends of the long boxes are disjoint. -/
theorem eq_of_eq {x x' : κ × Bool} {q q' : ℝ × ℝ × ℝ} (hq : q ∈ endPart x.2)
    (hq' : q' ∈ endPart x'.2) (e : Ψ x.1 q = Ψ x'.1 q') : x = x' := by
  obtain ⟨k, d⟩ := x
  obtain ⟨k', d'⟩ := x'
  obtain rfl : k = k' := by
    by_contra hk
    exact (h.isCubes.disjoint hk).ne_of_mem (mem_image_of_mem _ hq.1) (mem_image_of_mem _ hq'.1) e
  obtain rfl := h.isCubes.injOn k hq.1 hq'.1 e
  have h1 := hq.2
  have h2 := hq'.2
  cases d <;> cases d' <;> simp only [outward, level, Bool.not_true, Bool.not_false, if_true,
    if_false, Bool.false_eq_true] at h1 h2 ⊢ <;> linarith

/-- The ends of the long boxes at a foot reach the sphere. -/
theorem exists_eq_leg {φ : AttachingMap} {e : Bool} (hb : 0 < b φ e) {x : κ × Bool}
    (hx : side x = .inl (φ, e)) {z : ℝ}
    (hz : z ∈ endRange (xor x.2 (V.legSide φ)) (y x) (η x)) : ∃ q ∈ endPart x.2, Ψ x.1 q =
      toCube V.height (φ e 0 + (r φ e * b φ e) • boxDirection (V.legSide φ) (1 / 2, z)) := by
  obtain ⟨q, hq, h1⟩ := (mem_image_endPart_iff (e := x.2) (up := V.legSide φ) (ε := ε (side x))
    (h.width_pos x) (h := level (V.legSide φ))).2 ⟨hz, by
      cases V.legSide φ <;> norm_num [rise, outward, level]⟩
  refine ⟨q, hq, (h.eq_end x q hq).self_of_nhds.trans ?_⟩
  rw [hx] at h1 ⊢
  show toCube V.height (φ e 0 + r φ e • shellBox (V.legSide φ) (a φ e) (b φ e)
    (endMap x.2 (V.legSide φ) (y x) (η x) (ε (.inl (φ, e))) q)) = _
  rw [h1, mul_smul]
  congr 3
  cases V.legSide φ <;> simp [shellBox, level, boxRadius_zero, boxRadius_one, hb]

end IsLongBoxes

variable (S) in
/-- **The two pictures in the cube of a foot.** -/
theorem exists_isSide_foot : ∃ δ > 0, ∀ r a b k l, IsSmallShells S r a b k l δ →
      ∀ {κ : Type} {side : κ × Bool → CouponSide} {y η : κ × Bool → ℝ} {ε : CouponSide → ℝ}
        {Ψ : κ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}, IsLongBoxes S r a b side y η ε Ψ →
      ∀ φ ∈ V.region.feet, ∀ e, ∃ P Q : Boundary (KirbyFeet N), P.IsCentred ∧ Q.IsCentred ∧
        V.IsRadialZone S.after φ e (Icc (S.radii φ e) (b φ e)) ∧
        Q.pts = (fun x => ((1 / 2, x.1), (1, 0), KirbyPlug.strands 1, x.2)) ''
          V.legPlaces S.after φ e (V.legSide φ) (b φ e) ∧
        IsSide (ι := {x // side x = .inl (φ, e)}) (V.legSide φ) (fun x => x.1.2) (fun x => y x)
          (fun x => η x) P Q ∧
        ∀ (u : AttachingMap → Bool → Arrow (KirbyFeet N)) (w : Arrow (KirbyFeet N)) (slid : Bool),
          inside (footCube V.height (φ e 0) (r φ e) (k φ e) (l φ e) '' Icc 0 1)
              (if slid then slidFigure S u w else cabledFigure S u w) =
            footFigure V.height (φ e 0) (r φ e) (S.radii φ e)
              (fun d => if d = V.legSide φ then b φ e else
                outward (!V.legSide φ) * l φ e (level !V.legSide φ))
              (if V.legSide φ then V.outerBoundary φ e (KirbyPlug.strands 1) else
                if slid then Q else P)
              (if V.legSide φ then if slid then Q else P else
                V.outerBoundary φ e (KirbyPlug.strands 1)) (u φ e) := by
  have hρ : V.IsCut S.radii := OneHandlebody.isCut_cutRadius fun _ _ => S.radius_mem
  obtain ⟨δ₁, hδ₁, h₁⟩ := S.isStraightUp_slide.exists_inside_picture (C := KirbyFeet N)
  obtain ⟨δ₂, hδ₂, h₂⟩ := S.isStraightUp_slid.exists_inside_picture (C := KirbyFeet N)
  obtain ⟨δ₃, hδ₃, h₃⟩ := S.isStraightUp_slide.exists_isShellStep
  obtain ⟨δ₄, hδ₄, h₄⟩ := S.isStraightUp_slid.exists_isShellStep
  obtain ⟨δ₅, hδ₅, h₅⟩ := OneHandlebody.exists_add_lt_norm hρ
    (isCompact_Icc.image (contDiff_slidePoint S.centre S.scale).continuous) (by
      rintro _ ⟨q, hq, rfl⟩
      exact slidePoint_mem_cut S hq)
  refine ⟨min δ₁ (min δ₂ (min δ₃ (min δ₄ δ₅))), by positivity,
    fun r a b k l hs κ side y η ε Ψ h φ hφ e => ?_⟩
  have hb : ∀ {δ}, min δ₁ (min δ₂ (min δ₃ (min δ₄ δ₅))) ≤ δ → b φ e < S.radii φ e + δ := fun hδ =>
    (hs.lt_add φ hφ e).trans_le (add_le_add_right hδ _)
  have hf := hs.isFootProfile φ hφ e
  have hup := hs.isUprightFoot φ hφ e
  have ha : S.radii φ e < a φ e := hf.mem.1.trans hf.mem.2
  have hab := hs.lt φ hφ e
  obtain ⟨hz₁, ρ₁, hs₁⟩ := h₃ φ hφ e _ _ ha hab (hb (by simp))
  obtain ⟨hz₂, ρ₂, hs₂⟩ := h₄ φ hφ e _ _ ha hab (hb (by simp))
  obtain ⟨P₁, hP₁⟩ := hs₁.exists_boundary S.isStraightUp_slide.1 N
  obtain ⟨Q, hQ⟩ := hs₂.exists_boundary S.isStraightUp_slid.1 N
  have hρb : S.radii φ e ≤ b φ e := (ha.trans hab).le
  have hb0 : 0 < b φ e := hs₁.pos.trans (ha.trans hab)
  have hb2 : b φ e < 2 := hs₁.snd_lt.trans hs₁.lt_two
  have hR0 : ∀ {R}, R ∈ Icc (S.radii φ e) (b φ e) → R ∈ Icc (0 : ℝ) 2 := fun hR =>
    ⟨hs₁.pos.le.trans hR.1, hR.2.trans hb2.le⟩
  have hn : ∀ d z R, R ∈ Icc (0 : ℝ) 2 → ‖mirror e (R • boxDirection d (1 / 2, z))‖ = R :=
    fun d z R hR => by
      rw [norm_mirror, norm_smul, norm_boxDirection, mul_one, Real.norm_of_nonneg hR.1]
  have hframe : ∀ {n} {g : Fin n → ℝ × ℝ → V.region.Front} {x : ℝ × Bool} {R},
      R ∈ Icc (S.radii φ e) (b φ e) → x ∈ V.legPlaces g φ e (V.legSide φ) R → ∃ τ ν,
        V.region.IsFrame id g (φ e 0 + (r φ e * R) • boxDirection (V.legSide φ) (1 / 2, x.1)) τ
          ν := by
    rintro n g x R hR ⟨k, -, ν, h6⟩
    have h7 := mem_closedBall_zero_iff.2 ((hn (V.legSide φ) x.1 R (hR0 hR)).trans_le (hR0 hR).2)
    have h8 := (Region.isFrame_apply_iff hφ h7).2 ⟨_, _, h6, rfl, rfl⟩
    rw [hup.2 _ h7, mirror_mirror, smul_smul] at h8
    exact ⟨_, _, h8⟩
  -- the places of the legs
  have hcore := h.legPlaces_core φ hφ e
  have hpar := h.legPlaces_parallel φ hφ e _ ⟨hρb, le_rfl⟩
  have hbeside : ∀ x ∈ V.legPlaces S.beside φ e (V.legSide φ) (b φ e), ∀ i, side i = .inl (φ, e) →
      x.1 ∉ endRange (xor i.2 (V.legSide φ)) (y i) (η i) := fun x hx i hi hxi => by
    obtain ⟨q, hq, h6⟩ := h.exists_eq_leg hb0 hi hxi
    obtain ⟨τ, ν, h7⟩ := hframe ⟨hρb, le_rfl⟩ hx
    exact h.beside_notMem i.1 _ _ _ h7 ⟨q, hq.1, h6⟩
  have hy : ∀ i, y i ∈ endRange (xor i.2 (V.legSide φ)) (y i) (η i) := fun i =>
    endStrip_subset (h.width_pos i) (mem_endStrip (h.width_pos i)).1
  have hbox : ∀ v, ‖v‖ = b φ e → φ e v ∉ V.region.trace S.boxPoints := fun v hv => by
    refine OneHandlebody.StraightSlide.notMem_trace_boxPoints (OneHandlebody.apply_notMem_balls hρ
      hφ (mem_closedBall_zero_iff.2 (hv.trans_le hb2.le)) (hv ▸ hρb)) ?_
    rintro ⟨q, hq, h6⟩
    have h7 := h₅ φ hφ e v ⟨q, hq, V.injective_toCube h6⟩
    linarith [hb (δ := δ₅) (by simp)]
  -- the colours
  classical
  let Y : Set ℝ := {z | ∃ i, side i = .inl (φ, e) ∧ z = y i}
  let χ : Bool → ℝ → KirbyFeet N := fun d z =>
    KirbyPlug.strands (if d = V.legSide φ ∧ z ∈ Y then 2 else 1)
  let P : Boundary (KirbyFeet N) :=
    { pts := (fun x => (x.1, x.2.1, χ (V.legSide φ) x.1.2, x.2.2.2)) '' P₁.pts
      finite := P₁.finite.image _
      mem_openSquare := by
        rintro _ ⟨x, hx, rfl⟩
        exact P₁.mem_openSquare x hx
      framing_ne_zero := by
        rintro _ ⟨x, hx, rfl⟩
        exact P₁.framing_ne_zero x hx
      position_injective := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩ h6
        rw [P₁.position_injective x hx z hz h6] }
  have hP : P.pts = (fun x => ((1 / 2, x.1), (1, 0), χ (V.legSide φ) x.1, x.2)) ''
      V.legPlaces S.before φ e (V.legSide φ) (b φ e) := by
    show _ '' P₁.pts = _
    rw [hP₁, image_image]
  have hχ : ∀ x ∈ V.legPlaces S.beside φ e (V.legSide φ) (b φ e),
      χ (V.legSide φ) x.1 = KirbyPlug.strands 1 := fun x hx => by
    have h6 : x.1 ∉ Y := fun ⟨i, hi, h6⟩ => hbeside x hx i hi (h6 ▸ hy i)
    simp [χ, h6]
  have hχ' : ∀ i, side i = .inl (φ, e) → χ (V.legSide φ) (y i) = KirbyPlug.strands 2 := by
    intro i hi
    have h6 : y i ∈ Y := ⟨i, hi, rfl⟩
    simp [χ, h6]
  refine ⟨P, Q, ?_, ?_, hz₂, hQ, ⟨fun i => h.width_pos i, fun i => (h.range_subset i φ e i.2).trans
    (Ioo_subset_Ioo (by norm_num) (by norm_num)), fun i j hij => disjoint_left.2 fun z hz hz' => ?_,
    (fun x => ((1 / 2, x.1), (1, 0), KirbyPlug.strands 1, x.2)) ''
      V.legPlaces S.beside φ e (V.legSide φ) (b φ e), ?_, ?_, ?_⟩, fun u w slid => ?_⟩
  · intro x hx
    obtain ⟨x, -, rfl⟩ := hP.le hx
    exact ⟨rfl, rfl⟩
  · intro x hx
    obtain ⟨x, -, rfl⟩ := hQ.le hx
    exact ⟨rfl, rfl⟩
  · obtain ⟨q, hq, h6⟩ := h.exists_eq_leg hb0 i.2 hz
    obtain ⟨q', hq', h7⟩ := h.exists_eq_leg hb0 j.2 hz'
    exact hij (Subtype.ext (h.eq_of_eq hq hq' (h6.trans h7.symm)))
  · rintro _ ⟨x, hx, rfl⟩ i
    exact hbeside x hx i i.2
  · rw [hP, OneHandlebody.StraightSlide.legPlaces_before, image_union, hcore _ ⟨hρb, le_rfl⟩]
    refine congrArg₂ (· ∪ ·) (image_congr fun x hx => by rw [hχ x hx])
      (Set.ext fun z => ⟨?_, fun hz => ?_⟩)
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact mem_iUnion.2 ⟨⟨i, hi⟩, by simp [hχ' i hi]⟩
    · obtain ⟨i, rfl⟩ := mem_iUnion.1 hz
      exact ⟨_, ⟨i, i.2, rfl⟩, by simp [hχ' i i.2]⟩
  · rw [hQ, OneHandlebody.StraightSlide.legPlaces_after hb0.le hbox, image_union, image_union, hpar,
      hcore _ ⟨hρb, le_rfl⟩]
    refine congrArg _ (Set.ext fun z => ⟨?_, fun hz => ?_⟩)
    · rintro (⟨_, ⟨i, hi, rfl⟩, rfl⟩ | ⟨_, ⟨i, hi, rfl⟩, rfl⟩)
      exacts [mem_iUnion.2 ⟨⟨i, hi⟩, Or.inl rfl⟩, mem_iUnion.2 ⟨⟨i, hi⟩, Or.inr rfl⟩]
    · obtain ⟨i, rfl | rfl⟩ := mem_iUnion.1 hz
      exacts [Or.inl ⟨_, ⟨i, i.2, rfl⟩, rfl⟩, Or.inr ⟨_, ⟨i, i.2, rfl⟩, rfl⟩]
  -- the picture
  have hdis : Disjoint (footCube V.height (φ e 0) (r φ e) (k φ e) (l φ e) '' Icc 0 1)
      (S.box '' Icc 0 1) := by
    refine disjoint_left.2 ?_
    rintro _ hp ⟨q, hq, rfl⟩
    obtain ⟨_, ⟨v, hv, rfl⟩, h6⟩ := hup.footCube_subset V.height_pos hf hb2.le hp
    have h7 := h₅ φ hφ e v ⟨q, hq, (V.injective_toCube h6).symm⟩
    linarith [mem_closedBall_zero_iff.1 hv, hb (δ := δ₅) (by simp)]
  cases slid
  · simp only [Bool.false_eq_true, if_false]
    have h6 := (inside_boxed hdis false (KirbyPlug.strands 1) w _).trans
      (h₁ φ hφ e _ hup _ _ ha hab (hb (by simp)) _ _ hf (KirbyPlug.strands 1) u P₁ hP₁)
    let f : ℝ × ℝ × ℝ → KirbyFeet N := fun z =>
      KirbyPlug.strands (if z ∈ V.coreSet S.before (Fin.natAdd S.count 1) then 2 else 1)
    have h7 : ∀ K, inside K (cabledFigure S u w) =
        ({z | ∃ z' ∈ (inside K (boxed S.box false (KirbyPlug.strands 1) w
          (V.picture S.radii S.before (KirbyPlug.strands 1) u))).1,
            z = (z'.1, z'.2.1, z'.2.2.1, f z'.1)},
          (inside K (boxed S.box false (KirbyPlug.strands 1) w
            (V.picture S.radii S.before (KirbyPlug.strands 1) u))).2) := fun K => by
      refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
      · rintro ⟨⟨z', hz', rfl⟩, hK⟩
        exact ⟨z', ⟨hz', hK⟩, rfl⟩
      · rintro ⟨z', ⟨hz', hK⟩, rfl⟩
        exact ⟨⟨z', hz', rfl⟩, hK⟩
    have h8 : ∀ (X Y : Boundary (KirbyFeet N)) (d : Bool), (if d then (if V.legSide φ then X else Y)
        else if V.legSide φ then Y else X) = if d = V.legSide φ then X else Y := fun X Y d => by
      cases d <;> cases V.legSide φ <;> rfl
    have h9 : ∀ {d z}, d ≠ V.legSide φ → χ d z = KirbyPlug.strands 1 := fun hd => by simp [χ, hd]
    rw [h7, h6]
    refine footFigure_recolour f χ (fun d => ?_) fun d x hx R hR => ?_
    · rw [h8, h8]
      by_cases hd : d = V.legSide φ
      · rw [if_pos hd, if_pos hd, hd]
      · rw [if_neg hd, if_neg hd]
        refine ((image_congr fun x hx => ?_).trans (image_id _)).symm
        rw [h9 hd, ← (OneHandlebody.of_mem_outerBoundary x hx).1]
        rfl
    rw [h8] at hx
    by_cases hd : d = V.legSide φ
    · subst hd
      rw [if_pos rfl] at hx hR
      obtain ⟨x, h10, rfl⟩ := hP₁.le hx
      have h11 := hz₁.legPlaces_subset ⟨hρb, le_rfl⟩ hR hb0 (hs₁.pos.trans_le hR.1) h10
      rw [OneHandlebody.StraightSlide.legPlaces_before] at h10 h11
      rw [hcore _ ⟨hρb, le_rfl⟩, ← hcore R hR] at h10
      by_cases h12 : x ∈ V.legPlaces (S.parallel 0 1) φ e (V.legSide φ) R
      · obtain ⟨τ, ν, h13⟩ := hframe hR h12
        obtain ⟨i, hi, rfl⟩ := (hcore R hR).le h12
        rw [hχ' i hi]
        simp only [f, if_pos (toCube_mem_coreSet h13)]
      · obtain ⟨τ, ν, h13⟩ := hframe hR (h11.resolve_right h12)
        rw [hχ x (h10.resolve_right h12)]
        simp only [f, if_neg (OneHandlebody.StraightSlide.toCube_notMem_coreSet h13)]
    · rw [if_neg hd] at hx
      obtain ⟨_, ⟨rfl, h10⟩, rfl⟩ := hx
      have h11 : toCube V.height (φ e 0 + (r φ e * R) • boxDirection d (1 / 2, 1 / 2)) ∉
          V.coreSet S.before (Fin.natAdd S.count 1) := fun h11 => by
        obtain ⟨_, h12, -⟩ := OneHandlebody.toCube_mem_coreSet_iff.1 h11
        obtain rfl := Bool.eq_not_of_ne hd
        exact OneHandlebody.add_smul_boxDirection_notMem_slab h10
          (mul_pos hup.1 (hs₁.pos.trans_le hR.1)) _ (OneHandlebody.mem_outside.1 h12).1
      rw [h9 hd]
      simp only [f, if_neg h11]
  · exact (inside_boxed hdis true (KirbyPlug.strands 1) w _).trans
      (h₂ φ hφ e _ hup _ _ ha hab (hb (by simp)) _ _ hf (KirbyPlug.strands 1) u Q hQ)

end FurtherNotions.KirbyCable

end
