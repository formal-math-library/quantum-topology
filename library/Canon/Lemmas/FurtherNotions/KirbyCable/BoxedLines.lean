/-
The component of colour two in the long boxes.
-/
import Canon.Lemmas.FurtherNotions.KirbyCable.CabledFigure

/-!
# The component in the long boxes

The component over which another one slides runs through the long boxes along it.  Every long box
contains one vertical ribbon of the colour of two strands, and nothing else of the picture before
the slide.

## Main results

* `FurtherNotions.KirbyCable.IsLongBoxes.exists_eventuallyEq_box`: the long boxes in the box of the
  slide.
* `FurtherNotions.KirbyCable.IsLongBoxes.meetsIn`: the picture in a long box.
-/

open CategoryTheory Set RibbonGraphB Skein
open FurtherNotions.KirbyPlug FurtherNotions.CubeReplace FurtherNotions.RelativeHandlebody FurtherNotions.KirbySlide
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.KirbyCable

variable {s t N : ℕ} {V : OneHandlebody s t} {S : V.StraightSlide} {κ : Type}
  {side : κ × Bool → CouponSide} {y η : κ × Bool → ℝ} {ε : CouponSide → ℝ}
  {Ψ : κ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {r a b : AttachingMap → Bool → ℝ} {k : κ}

/-- Where a long box meets the box of the slide, it is an affine part of this box above or below the
coupon. -/
theorem IsLongBoxes.exists_eventuallyEq_box (h : IsLongBoxes S r a b side y η ε Ψ)
    {q : ℝ × ℝ × ℝ} (hq : q ∈ Icc 0 1) (hk : Ψ k q ∈ S.box '' Icc 0 1) :
    ∃ (top : Bool), ∃ x > (0 : ℝ), ∃ c : ℝ,
      c + 5 / 6 * q.2.2 ∈ Icc (if top then 13 / 18 else 0) (if top then 1 else 5 / 18 : ℝ) ∧
        Ψ k =ᶠ[𝓝 q] fun q => S.box (1 / 2 + x * (q.1 - 1 / 2), 3 / 8 + 1 / 2 * q.2.1,
          c + 5 / 6 * q.2.2) := by
  obtain ⟨d, ⟨-, hd⟩, hs⟩ := h.exists_box k q hq hk
  have h1 := h.eq_end (k, d) q ⟨hq, hd⟩
  have h2 : 0 ≤ q.2.2 := hq.1.2.2
  have h3 : q.2.2 ≤ 1 := hq.2.2.2
  obtain ⟨-, h4, h5⟩ := h.eq_not (k, d) _ hs
  refine ⟨!d, ε (.inr (!d)), (h.thickness_mem _).1, if d then -(5 / 9) else 13 / 18, ?_, ?_⟩
  · cases d <;> simp [outward, level] at hd ⊢ <;> constructor <;> linarith
  · refine h1.trans (.of_forall fun q => ?_)
    rw [hs, h4, h5]
    refine congrArg S.box (Prod.ext rfl (Prod.ext ?_ ?_)) <;> cases d <;>
      simp [endMap, sideUp, outward, level] <;> ring

variable (S) in
/-- The coordinates of the box of the slide are injective. -/
theorem injective_box : Function.Injective S.box :=
  V.injective_toCube.comp (slidePoint_injective S.scale_pos)

variable (S) in
/-- The derivative of the affine parts of the box. -/
theorem fderiv_box_affine (x c : ℝ) (q v : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ × ℝ => S.box (1 / 2 + x * (q.1 - 1 / 2), 3 / 8 + 1 / 2 * q.2.1,
      c + 5 / 6 * q.2.2)) q v = fderiv ℝ S.box (1 / 2 + x * (q.1 - 1 / 2), 3 / 8 + 1 / 2 * q.2.1,
        c + 5 / 6 * q.2.2) (x * v.1, 1 / 2 * v.2.1, 5 / 6 * v.2.2) := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => (1 / 2 + x * (q.1 - 1 / 2), 3 / 8 + 1 / 2 * q.2.1,
      c + 5 / 6 * q.2.2)) ((x • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        (((1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ _)).prod
          ((5 / 6 : ℝ) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ _)))) q := by
    refine HasFDerivAt.prodMk ?_ (HasFDerivAt.prodMk ?_ ?_)
    · exact ((hasFDerivAt_fst.sub_const _).const_smul x).const_add _
    · exact ((hasFDerivAt_fst.comp q hasFDerivAt_snd).const_smul (1 / 2 : ℝ)).const_add _
    · exact ((hasFDerivAt_snd.comp q hasFDerivAt_snd).const_smul (5 / 6 : ℝ)).const_add _
  have h2 : Differentiable ℝ S.box :=
    ((contDiff_toCube V.height).comp (contDiff_slidePoint _ _)).differentiable (by simp)
  exact congrArg (fun L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ => L v) ((h2 _).hasFDerivAt.comp q h1).fderiv

/-- The core of the tube is the last core before the slide. -/
theorem toCube_mem_coreSet {p τ ν : Space} (h : V.region.IsFrame id (S.parallel 0 1) p τ ν) :
    toCube V.height p ∈ V.coreSet S.before (Fin.natAdd S.count 1) := by
  obtain ⟨i, x, k, -, hk, rfl, -⟩ := h
  have h1 := hk.self_of_nhds
  refine OneHandlebody.toCube_mem_coreSet_iff.2 ⟨x, ?_⟩
  have h2 : S.before (Fin.natAdd S.count 1) (x, 0) = S.parallel 0 1 i (x, 0) := by
    refine (congrFun (Fin.append_right _ _ _) _).trans ?_
    rw [uprightBand, widthClamp_of_abs_le one_pos (by norm_num)]
    simp [OneHandlebody.StraightSlide.parallel, OneHandlebody.StraightSlide.bandOver, slideCurves]
  rwa [h2]

/-- In the box of the slide the ribbon of a long box is the leg of the coupon. -/
theorem IsLongBoxes.mem_boxLegs_iff {C : Type*} [Category* C] (h : IsLongBoxes S r a b side y η ε Ψ)
    {X : C} {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z.1 ∈ Ψ k '' Icc 0 1)
    (hz' : z.1 ∈ S.box '' Icc 0 1) :
    z ∈ boxLegs S.box false X ↔ z ∈ ((lineFigure (3 / 4) X true (Icc 0 1)).map (Ψ k)).1 := by
  obtain ⟨q, hq, hqz⟩ := hz
  obtain ⟨top, x, hx, c, hc, he⟩ := h.exists_eventuallyEq_box hq (hqz ▸ hz')
  have hd := fun v => congrArg (fun L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ => L v) he.fderiv_eq
  simp only [fderiv_box_affine] at hd
  have he := he.self_of_nhds
  obtain ⟨q₁, q₂, q₃⟩ := q
  have e : (1 / 2 + x * (1 / 2 - 1 / 2), 3 / 8 + 1 / 2 * (3 / 4), c + 5 / 6 * q₃) =
      ((1 / 2 : ℝ), (3 / 4 : ℝ), c + 5 / 6 * q₃) := by norm_num
  constructor
  · rintro ⟨top', p, hp, l, hl, α, hα, β, hβ, γ, rfl⟩
    obtain ⟨h1, h2, h3⟩ := (Prod.ext_iff.trans (and_congr_right' Prod.ext_iff)).1
      (injective_box S (he.symm.trans hqz))
    replace h1 : 1 / 2 + x * (q₁ - 1 / 2) = 1 / 2 := h1
    replace h2 : 3 / 8 + 1 / 2 * q₂ = p.1 := h2
    obtain rfl : c + 5 / 6 * q₃ = l := h3
    obtain rfl : q₁ = 1 / 2 := by
      have := (mul_eq_zero_iff_left hx.ne').1 (add_eq_left.1 h1)
      linarith
    obtain rfl | rfl := hp
    · linarith [show 0 ≤ q₂ from hq.1.2.1]
    obtain rfl : q₂ = 3 / 4 := by linarith
    refine ⟨_, mem_lineFigure_iff.2 ⟨q₃, ⟨hq.1.2.2, hq.2.2.2⟩, 6 / 5 * α, by positivity, β / x,
      by positivity, 6 / 5 * γ, rfl⟩, ?_⟩
    simp only [hd, he, e, mul_zero, mul_div_cancel₀ _ hx.ne']
    rw [show 5 / 6 * (6 / 5 * α * outward true) = α * outward true by ring,
      show 5 / 6 * (6 / 5 * γ) = γ by ring]
  · rintro ⟨z', hl', rfl⟩
    obtain ⟨l, hl, α, hα, β, hβ, γ, rfl⟩ := mem_lineFigure_iff.1 hl'
    obtain ⟨rfl, rfl, rfl⟩ : q₁ = 1 / 2 ∧ q₂ = 3 / 4 ∧ q₃ = l := by
      have := h.isCubes.injOn k hq ⟨⟨by norm_num, by norm_num, hl.1⟩, by norm_num, by norm_num,
        hl.2⟩ hqz
      simpa using this
    refine ⟨top, (3 / 4, true), by simp [boxPlaces], c + 5 / 6 * q₃, ?_, 5 / 6 * α, by positivity,
      x * β, by positivity, 5 / 6 * γ, ?_⟩
    · cases top <;> simp at hc ⊢ <;> constructor <;> linarith
    · simp only [hd, he, e, mul_zero, mul_assoc]

/-- The ribbon of the component in a long box. -/
theorem IsLongBoxes.mem_map_lineFigure_iff {C : Type*} [Category* C]
    (h : IsLongBoxes S r a b side y η ε Ψ) {X : C}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} :
    z ∈ ((lineFigure (3 / 4) X true (Icc 0 1)).map (Ψ k)).1 ↔
      ((z.1, z.2.1, z.2.2.1, ()) ∈ frameFigure V.height () (V.region.IsFrame id (S.parallel 0 1)) ∧
        z.1 ∈ Ψ k '' Icc 0 1) ∧ z.2.2.2 = X := by
  refine Iff.trans ?_ (and_congr_left' (Set.ext_iff.1 (h.core_eq k) (z.1, z.2.1, z.2.2.1, ()))).symm
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, α, hα, β, hβ, γ, rfl⟩ := mem_lineFigure_iff.1 hz
    exact ⟨⟨x, hx, α, hα, β, hβ, γ, by simp [outward]⟩, rfl⟩
  · obtain ⟨z₁, z₂, z₃, X'⟩ := z
    rintro ⟨⟨x, hx, α, hα, β, hβ, γ, e⟩, rfl⟩
    refine ⟨_, mem_lineFigure_iff.2 ⟨x, hx, α, hα, β, hβ, γ, rfl⟩, ?_⟩
    simp only [Prod.mk.injEq, and_true] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    simp [outward]

variable (S) in
/-- **The component in the long boxes**: every long box contains one vertical ribbon of the colour
of two strands. -/
theorem IsLongBoxes.meetsIn (u : AttachingMap → Bool → Arrow (KirbyFeet N))
    (w : Arrow (KirbyFeet N)) (h : IsLongBoxes S r a b side y η ε Ψ) (k : κ) :
    MeetsIn (cabledFigure S u w) (Ψ k)
      (lineFigure (3 / 4) (KirbyPlug.strands 2 : KirbyFeet N) true (Icc 0 1)) := by
  have hρ : V.IsCut S.radii := OneHandlebody.isCut_cutRadius fun _ _ => S.radius_mem
  have hcut : ∀ p, toCube V.height p ∈ Ψ k '' Icc 0 1 → p ∈ V.cut S.radii := by
    rintro p ⟨q, hq, hqp⟩
    obtain ⟨p', hp', e⟩ := h.mem_cut k q hq
    rwa [← V.injective_toCube (e.trans hqp)]
  have hcol : ∀ {z : ℝ × ℝ × ℝ} {v v'},
      (z, v, v', ()) ∈ frameFigure V.height () (V.region.IsFrame id (S.parallel 0 1)) →
        z ∈ V.coreSet S.before (Fin.natAdd S.count 1) := by
    rintro _ _ _ ⟨p, τ, ν, hp, α, -, β, -, γ, e⟩
    rw [(Prod.mk.inj e).1]
    exact toCube_mem_coreSet hp
  refine ⟨Set.ext fun z => ?_, ?_⟩
  · rw [h.mem_map_lineFigure_iff]
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hk⟩
      have hz' : (z.1, z.2.1, z.2.2.1, ()) ∈
          frameFigure V.height () (V.region.IsFrame id (S.parallel 0 1)) := by
        obtain ⟨⟨p, τ, ν, hp, α, hα, β, hβ, γ, rfl⟩, -⟩ | hz := hz
        · have hf := (hp.isFrame hρ (OneHandlebody.mem_cut.1 (hcut p hk)).1).1
          obtain hf | hf := OneHandlebody.StraightSlide.isFrame_iff.1 hf
          · exact (h.beside_notMem k p τ ν hf hk).elim
          · exact ⟨p, τ, ν, hf, α, hα, β, hβ, γ, rfl⟩
        · refine (h.mem_map_lineFigure_iff.1 ((h.mem_boxLegs_iff (z := z) hk ?_).1 hz)).1.1
          obtain ⟨top, x, hx, l, hl, -, -, -, -, -, rfl⟩ := hz
          have hx : x.1 ∈ Icc (0 : ℝ) 1 := by
            obtain rfl | rfl := hx <;> norm_num
          have hl : l ∈ Icc (0 : ℝ) 1 := by
            cases top <;> simp at hl ⊢ <;> constructor <;> linarith
          exact mem_image_of_mem _ ⟨⟨by norm_num, hx.1, hl.1⟩, by norm_num, hx.2, hl.2⟩
      exact ⟨⟨hz', hk⟩, congrArg KirbyPlug.strands (if_pos (hcol hz'))⟩
    · obtain ⟨z₁, z₂, z₃, X⟩ := z
      rintro ⟨⟨hz, hk⟩, hX⟩
      obtain rfl : X = KirbyPlug.strands 2 := hX
      refine ⟨⟨(z₁, z₂, z₃, KirbyPlug.strands 1), ?_, ?_⟩, hk⟩
      · by_cases hb : z₁ ∈ S.box '' Icc 0 1
        · exact Or.inr ((h.mem_boxLegs_iff (z := (z₁, z₂, z₃, KirbyPlug.strands 1)) hk hb).2
            (h.mem_map_lineFigure_iff.2 ⟨⟨hz, hk⟩, rfl⟩))
        · obtain ⟨p, τ, ν, hp, α, hα, β, hβ, γ, e⟩ := hz
          simp only [Prod.mk.injEq, and_true] at e
          obtain ⟨rfl, rfl, rfl⟩ := e
          have hp' := OneHandlebody.StraightSlide.isFrame_iff.2 (Or.inr hp)
          refine Or.inl ⟨⟨p, τ, ν, .outside hp' ?_, α, hα, β, hβ, γ, rfl⟩, hb⟩
          rintro φ hφ e ⟨v, hv, hvp⟩
          exact ((OneHandlebody.mem_cut.1 (hcut p hk)).2 φ hφ e v hvp).not_gt
            (mem_ball_zero_iff.1 hv)
      · rw [if_pos (hcol hz)]
  · refine (eq_empty_of_forall_notMem ?_).trans (image_empty _).symm
    rintro _ ⟨rfl | ⟨φ, hφ, e, rfl⟩, _, ⟨p, rfl⟩, hk⟩
    · obtain ⟨q, hq, hk⟩ := hk
      obtain ⟨⟨p₁, p₂⟩, ⟨h1, h2⟩, h3, h4⟩ := p
      have hk : Ψ k q = S.box (1 / 2, 1 / 8 + p₁ * (7 / 8 - 1 / 8), 1 / 3 + p₂ * (2 / 3 - 1 / 3)) :=
        hk
      obtain ⟨top, x, -, c, hc, he⟩ := h.exists_eventuallyEq_box (k := k) hq ⟨_, ⟨⟨by norm_num,
        by norm_num; linarith, by norm_num; linarith⟩, by norm_num, by norm_num; linarith,
          by norm_num; linarith⟩, hk.symm⟩
      have h5 : c + 5 / 6 * q.2.2 = 1 / 3 + p₂ * (2 / 3 - 1 / 3) :=
        congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (injective_box S (he.self_of_nhds.symm.trans hk))
      cases top <;> simp at hc <;> linarith
    · exact ((OneHandlebody.mem_cut.1 (hcut _ hk)).2 φ hφ e _ rfl).not_ge
        (norm_couponSquare_le (by linarith [(hρ.mem φ hφ e).1]) e p.2)

end FurtherNotions.KirbyCable

end
