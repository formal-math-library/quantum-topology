/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedPoint
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Colouring
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Refinement

/-!
# Tracks of a refinement

A track of an arc of a refinement and a track of the arc on which it runs differ by an element of
the group, and so do the tracks of a coupon in both graphs.  These elements are compatible with
those by which the tracks of a coupon and of its arcs differ.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightGraph.Refinement.arcElem`, `couponElem`: the elements.

## Main results

* `FurtherTheorems.GraphHQFT.UprightGraph.Refinement.elem_mul_arcElem`: at a coupon of both graphs.
* `FurtherTheorems.GraphHQFT.UprightGraph.Refinement.elem_mul_arcElem_inserted`: at a new coupon.
-/

open Set RibbonGraphB FurtherTheory.GraphHQFT
open scoped unitInterval

universe w' v'

noncomputable section

namespace FurtherTheorems.GraphHQFT.UprightGraph.Refinement

open FurtherTheory.GraphHQFT.RibbonGraph (meridian_mem_box)
open FieldTheoryResults.SurgeryHQFT (box portPlace meridianLoop)

variable {V W : HQFT.Cobordism.{0} 2} {Γ' : UprightGraph W} {Γ : UprightGraph V} {j : V.W → W.W}
  (F : Γ'.Refinement Γ j) {X : Type v'} [TopologicalSpace X] {x : X}
  {g' : C(↥Γ'.supportᶜ, X)} {g : C(↥Γ.supportᶜ, X)}

/-- The maps on the complements agree. -/
def Agree (j : V.W → W.W) (g' : C(↥Γ'.supportᶜ, X)) (g : C(↥Γ.supportᶜ, X)) : Prop :=
  ∀ (w' : ↥Γ'.supportᶜ) (w : ↥Γ.supportᶜ), (w' : W.W) = j w → g' w' = g w

variable (hg : Agree j g' g)

theorem couponFront_eq (c : Γ.Coupon) (p : I × I) :
    (Γ'.couponFront (F.coupon c) p : W.W) = j (Γ.couponFront c p) :=
  F.coupon_eq c ⟨p.1.2, p.2.2, by norm_num⟩

theorem port_eq (c : Γ.Coupon) (i) :
    Γ'.port ⟨F.coupon c, i⟩ = Γ.port ⟨c, i.cast (F.size_eq c)⟩ :=
  Subtype.ext (by simp [port, F.size_eq])

/-- The end of an arc at a coupon of both graphs is kept. -/
theorem height_leg (top : Bool) (c : Γ.Coupon) (i) :
    F.height (Γ'.leg top ⟨F.coupon c, i⟩) (unitLevel !top) = unitLevel !top := by
  have h := F.front_eq (Γ'.leg top ⟨F.coupon c, i⟩) (unitLevel !top)
  have h' : Γ.couponFront c _ = _ := Γ.couponFront_port top ⟨c, i.cast (F.size_eq c)⟩
  rw [← Γ'.couponFront_port, F.couponFront_eq, F.port_eq, h', ← F.arc_leg] at h
  have := F.injOn_comp_arc _ ⟨by norm_num, (F.height _ _).2, by norm_num⟩
    ⟨by norm_num, (unitLevel !top).2, by norm_num⟩ h.symm
  exact Subtype.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) this)

section Classes

variable {r' : Γ'.Arc} {r : Γ.Arc} (hr : F.arc r' = r)

include hg hr in
theorem map_front_eq (t : I) : g (Γ.front r (F.height r' t)) = g' (Γ'.front r' t) := by
  subst hr
  exact (hg _ _ (F.front_eq r' t)).symm

/-- The class of paths, along the parallel copy, from the start of an arc of the refinement to that
of the arc on which it runs. -/
def arcClass : Path.Homotopic.Quotient (g' (Γ'.front r' 1)) (g (Γ.front r 1)) :=
  along (g.comp (Γ.front r)) (s := F.height r' 1) (t := 1) (F.map_front_eq hg hr 1) rfl

include hg in
theorem map_couponFront_eq (c : Γ.Coupon) (p : I × I) :
    g (Γ.couponFront c p) = g' (Γ'.couponFront (F.coupon c) p) :=
  (hg _ _ (F.couponFront_eq c p)).symm

/-- The class of constant paths at the middle of the copy of a coupon of both graphs. -/
def couponClass (c : Γ.Coupon) :
    Path.Homotopic.Quotient (g' (Γ'.couponFront (F.coupon c) (unitHalf, unitHalf)))
      (g (Γ.couponFront c (unitHalf, unitHalf))) :=
  along (g.comp (Γ.couponFront c)) (s := (unitHalf, unitHalf)) (t := (unitHalf, unitHalf))
    (F.map_couponFront_eq hg c _) rfl

theorem legClass_trans_arcClass (top : Bool) (c : Γ.Coupon) (i) :
    (Γ'.legClass g' top ⟨F.coupon c, i⟩).trans (F.arcClass hg (F.arc_leg top c i)) =
      (F.couponClass hg c).trans (Γ.legClass g top ⟨c, i.cast (F.size_eq c)⟩) := by
  have h₁ := along_comp (κ := g.comp (Γ.couponFront c))
    (κ' := g'.comp (Γ'.couponFront (F.coupon c))) (.id _)
    (fun p => (F.map_couponFront_eq hg c p).symm) (s := (unitHalf, unitHalf))
    (t := (Γ'.port ⟨F.coupon c, i⟩, unitLevel top)) rfl
    (congrArg g' (Γ'.couponFront_port top ⟨F.coupon c, i⟩))
  have h₂ := along_comp (κ := g.comp (Γ.front (Γ.leg top ⟨c, i.cast (F.size_eq c)⟩)))
    (κ' := g'.comp (Γ'.front (Γ'.leg top ⟨F.coupon c, i⟩))) (F.height _)
    (fun t => (F.map_front_eq hg (F.arc_leg top c i) t).symm) (s := unitLevel !top) (t := 1)
    rfl rfl
  rw [legClass, h₁, h₂, Path.Homotopic.Quotient.trans_assoc, arcClass, along_trans,
    along_congr (F.height_leg top c i) rfl, legClass, ← Path.Homotopic.Quotient.trans_assoc,
    couponClass]
  refine Eq.trans ?_ (congrArg (fun q => Path.Homotopic.Quotient.trans q _)
    (along_trans (κ := g.comp (Γ.couponFront c)) (t := (unitHalf, unitHalf)) _ _ _).symm)
  exact along_trans_congr (g.comp (Γ.couponFront c)) (g.comp (Γ.front _))
    (congrArg (·, unitLevel top) (F.port_eq c i)) _ _ _ _ _ _

variable {c : Γ'.Coupon} (hc : c ∉ range F.coupon)

include F hc in
theorem port_inserted (i) : Γ'.port ⟨c, i⟩ = unitHalf := by
  have h : ∀ {n : ℕ} (i : Fin n), n = 1 → portPlace n i (1 / 2) = 1 / 2 := by
    rintro _ i rfl
    rw [Subsingleton.elim i 0]
    norm_num [portPlace]
  exact Subtype.ext (h i (F.size_inserted c hc))

include hc in
/-- The middle line of a new coupon lies on an arc. -/
theorem exists_middle (i) : ∃ θ : C(I, I), ∀ t, (Γ'.couponFront c (unitHalf, t) : W.W) =
    j (Γ.front (F.arc (Γ'.leg false ⟨c, i⟩)) (θ t)) := by
  refine exists_continuous_height (F.continuousOn_comp_arc _) (F.injOn_comp_arc _)
    (fun _ => by norm_num) (fun _ => by norm_num) (continuous_subtype_val.comp
      ((Γ'.couponFront c).continuous.comp (by fun_prop))) fun t => ?_
  obtain ⟨t', ht', h⟩ := F.coupon_inserted c hc i (1 / 2) (by norm_num) t t.2 1 (by norm_num)
  refine ⟨t', ht', Eq.trans ?_ h⟩
  exact congrArg (fun s => Γ'.coupon c (s, (t : ℝ), 1)) (by norm_num [portPlace, unitHalf])

include hc in
theorem height_middle {θ : C(I, I)}
    (hθ : ∀ t, (Γ'.couponFront c (unitHalf, t) : W.W) = j (Γ.front r (θ t))) (top : Bool) (i)
    (hr : F.arc (Γ'.leg top ⟨c, i⟩) = r) :
    F.height (Γ'.leg top ⟨c, i⟩) (unitLevel !top) = θ (unitLevel top) := by
  subst hr
  have h := F.front_eq (Γ'.leg top ⟨c, i⟩) (unitLevel !top)
  rw [← Γ'.couponFront_port, F.port_inserted hc, hθ] at h
  have := F.injOn_comp_arc _ ⟨by norm_num, (F.height _ _).2, by norm_num⟩
    ⟨by norm_num, (θ _).2, by norm_num⟩ h.symm
  exact Subtype.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) this)

include hc in
theorem legClass_trans_arcClass_inserted {θ : C(I, I)}
    (hθ : ∀ t, (Γ'.couponFront c (unitHalf, t) : W.W) = j (Γ.front r (θ t))) (top : Bool) (i)
    (hr : F.arc (Γ'.leg top ⟨c, i⟩) = r) :
    (Γ'.legClass g' top ⟨c, i⟩).trans (F.arcClass hg hr) =
      along (g.comp (Γ.front r)) (s := θ unitHalf) (t := 1) (hg _ _ (hθ unitHalf)).symm rfl := by
  let γ : C(I, I × I) := ⟨fun t => (unitHalf, t), by fun_prop⟩
  have hl : Γ'.couponFront c (γ (unitLevel top)) =
      Γ'.front (Γ'.leg top ⟨c, i⟩) (unitLevel !top) := by
    rw [← Γ'.couponFront_port, F.port_inserted hc]
    rfl
  have h₁ := along_comp (κ := g'.comp (Γ'.couponFront c))
    (κ' := (g'.comp (Γ'.couponFront c)).comp γ) γ (fun _ => rfl) (s := unitHalf)
    (t := unitLevel top) rfl (congrArg g' hl)
  have h₂ := along_comp (κ := g.comp (Γ.front r))
    (κ' := (g'.comp (Γ'.couponFront c)).comp γ) θ (fun t => hg _ _ (hθ t)) (s := unitHalf)
    (t := unitLevel top) rfl (congrArg g' hl)
  have h₃ := along_comp (κ := g.comp (Γ.front r)) (κ' := g'.comp (Γ'.front (Γ'.leg top ⟨c, i⟩)))
    (F.height _) (fun t => (F.map_front_eq hg hr t).symm) (s := unitLevel !top) (t := 1) rfl rfl
  rw [legClass, along_congr (t' := (unitHalf, unitLevel top)) rfl
    (congrArg (·, unitLevel top) (F.port_inserted hc i)), h₃, Path.Homotopic.Quotient.trans_assoc,
    arcClass, along_trans, along_congr (F.height_middle hc hθ top i hr) rfl]
  exact (congrArg (fun q => Path.Homotopic.Quotient.trans q _) (h₁.symm.trans h₂)).trans
    (along_trans _ _ _)

/-- The meridian of an arc of the refinement is moved to that of the arc on which it runs. -/
theorem meridian_trans :
    ((Path.Homotopic.Quotient.mk (Γ'.meridian r')).map g').trans
        (along (g.comp (Γ.front r)) (s := F.height r' unitHalf) (t := unitHalf)
          (F.map_front_eq hg hr _) rfl) =
      (along (g.comp (Γ.front r)) (s := F.height r' unitHalf) (t := unitHalf)
          (F.map_front_eq hg hr _) rfl).trans
        ((Path.Homotopic.Quotient.mk (Γ.meridian r)).map g) := by
  subst hr
  obtain ⟨θ, hθ⟩ := exists_continuous_height (F.continuousOn_comp_arc (F.arc r'))
    (F.injOn_comp_arc (F.arc r')) (fun s : I => (meridian_mem_box s).1)
    (fun s : I => (meridian_mem_box s).2.2)
    (continuous_subtype_val.comp (Γ'.meridian r').continuous)
    fun s => F.arc_eq r' (meridianLoop s) (meridian_mem_box s)
  have hθ₀ : ∀ s : I, s = 0 ∨ s = 1 → θ s = F.height r' unitHalf := by
    intro s hs
    have hm : Γ'.meridian r' s = Γ'.front r' unitHalf := by
      rcases hs with rfl | rfl
      exacts [(Γ'.meridian r').source, (Γ'.meridian r').target]
    have hs' : ((meridianLoop s).1, (θ s : ℝ), (meridianLoop s).2.2) ∈ box :=
      ⟨(meridian_mem_box s).1, (θ s).2, (meridian_mem_box s).2.2⟩
    have := F.injOn_comp_arc _ hs' (show (1 / 2, (F.height r' unitHalf : ℝ), (1 : ℝ)) ∈ box from
      ⟨by norm_num, (F.height r' unitHalf).2, by norm_num⟩)
      ((hθ s).symm.trans ((congrArg Subtype.val hm).trans (F.front_eq r' unitHalf)))
    exact Subtype.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) this)
  -- the heights are moved to the middle
  let f : I × I → ℝ × ℝ × ℝ := fun p => ((meridianLoop p.2).1,
    AffineMap.lineMap (θ p.2 : ℝ) (1 / 2) (p.1 : ℝ), (meridianLoop p.2).2.2)
  have hI : ∀ p : I × I, AffineMap.lineMap (θ p.2 : ℝ) (1 / 2) (p.1 : ℝ) ∈ Ioo (0 : ℝ) 1 := fun p =>
    (convex_Ioo (0 : ℝ) 1).lineMap_mem (F.mem_Ioo (meridian_mem_box p.2) (by norm_num) (θ p.2).2
      (hθ p.2)) (by norm_num) p.1.2
  have hf : ∀ p, f p ∈ box := fun p =>
    ⟨(meridian_mem_box p.2).1, Ioo_subset_Icc_self (hI p), (meridian_mem_box p.2).2.2⟩
  have hΓ : ∀ p, Γ.arc (F.arc r') (f p) ∈ Γ.supportᶜ := fun p => by
    refine Γ.arc_notMem_of_ne _ (hf p) (hI p) fun h => ?_
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    have h₁ : Real.sin (2 * Real.pi * p.2) = 0 := by simpa [f, meridianLoop] using h₁
    have h₂ : Real.cos (2 * Real.pi * p.2) = 0 := h₂
    simpa [h₁, h₂] using Real.sin_sq_add_cos_sq (2 * Real.pi * p.2)
  let H : C(I × I, X) := g.comp ⟨fun p => ⟨Γ.arc (F.arc r') (f p), hΓ p⟩,
    ((Γ.continuousOn_arc _).comp_continuous (f := f) (by
      simp only [f, AffineMap.lineMap_apply, meridianLoop]; fun_prop) hf).subtype_mk _⟩
  let c : Path (F.height r' unitHalf) unitHalf :=
    { toFun u := ⟨AffineMap.lineMap (F.height r' unitHalf : ℝ) (1 / 2) (u : ℝ), by
        have := hI (u, 0)
        rw [hθ₀ 0 (.inl rfl)] at this
        exact Ioo_subset_Icc_self this⟩
      continuous_toFun := by
        simp only [AffineMap.lineMap_apply]
        fun_prop
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp [unitHalf]) }
  let q : Path (g' (Γ'.front r' unitHalf)) (g (Γ.front (F.arc r') unitHalf)) :=
    (c.map (g.comp (Γ.front (F.arc r'))).continuous).cast (F.map_front_eq hg rfl _).symm rfl
  have hq := mk_eq_along (κ := g.comp (Γ.front (F.arc r'))) (F.map_front_eq hg rfl unitHalf)
    rfl q c fun _ => rfl
  rw [← hq]
  have hH : ∀ t s : I, s = 0 ∨ s = 1 → H (t, s) = q t := fun t s hs => by
    refine congrArg g (Subtype.ext (congrArg (Γ.arc (F.arc r')) ?_))
    rcases hs with rfl | rfl <;> simp [f, c, hθ₀, meridianLoop]
  refine Path.Homotopic.Quotient.eq.2 (homotopic_trans_of_square
    (p := (Γ'.meridian r').map g'.continuous) (p' := (Γ.meridian (F.arc r')).map g.continuous)
    (q := q) (q' := q) H
    (fun s => (hg _ _ ((hθ s).trans (congrArg (j ∘ Γ.arc (F.arc r')) ?_))).symm)
    (fun s => congrArg g (Subtype.ext (congrArg (Γ.arc (F.arc r')) ?_)))
    (fun t => hH t 0 (.inl rfl)) fun t => hH t 1 (.inr rfl))
  · simp [f, meridianLoop]
  · simp [f, meridianLoop]

end Classes

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- The element by which a track of an arc of the refinement differs from a track of the arc on
which it runs. -/
def arcElem {r' : Γ'.Arc} {r : Γ.Arc} (hr : F.arc r' = r)
    (ρ' : Path.Homotopic.Quotient x (g' (Γ'.front r' 1)))
    (ρ : Path.Homotopic.Quotient x (g (Γ.front r 1))) : G :=
  between φ ρ' (F.arcClass hg hr) ρ

/-- The element by which the tracks of a coupon in both graphs differ. -/
def couponElem {c : Γ.Coupon}
    (τ' : Path.Homotopic.Quotient x (g' (Γ'.couponFront (F.coupon c) (unitHalf, unitHalf))))
    (τ : Path.Homotopic.Quotient x (g (Γ.couponFront c (unitHalf, unitHalf)))) : G :=
  between φ τ' (F.couponClass hg c) τ

/-- The elements at a coupon of both graphs. -/
theorem elem_mul_arcElem (top : Bool) (c : Γ.Coupon) (i)
    (τ' : Path.Homotopic.Quotient x (g' (Γ'.couponFront (F.coupon c) (unitHalf, unitHalf))))
    (τ : Path.Homotopic.Quotient x (g (Γ.couponFront c (unitHalf, unitHalf))))
    (ρ' : Path.Homotopic.Quotient x (g' (Γ'.front (Γ'.leg top ⟨F.coupon c, i⟩) 1)))
    (ρ : Path.Homotopic.Quotient x (g (Γ.front (Γ.leg top ⟨c, i.cast (F.size_eq c)⟩) 1))) :
    elem φ (a := ⟨F.coupon c, i⟩) τ' ρ' * F.arcElem hg φ (F.arc_leg top c i) ρ' ρ =
      F.couponElem hg φ τ' τ * elem φ (a := ⟨c, i.cast (F.size_eq c)⟩) τ ρ := by
  rw [elem, arcElem, between_mul, couponElem, elem, between_mul, F.legClass_trans_arcClass]

/-- The elements at a new coupon. -/
theorem elem_mul_arcElem_inserted {c : Γ'.Coupon} (hc : c ∉ range F.coupon) {r : Γ.Arc} (i i')
    (h₁ : F.arc (Γ'.leg true ⟨c, i⟩) = r) (h₀ : F.arc (Γ'.leg false ⟨c, i'⟩) = r)
    (τ' : Path.Homotopic.Quotient x (g' (Γ'.couponFront c (unitHalf, unitHalf))))
    (ρ₁ : Path.Homotopic.Quotient x (g' (Γ'.front (Γ'.leg true ⟨c, i⟩) 1)))
    (ρ₀ : Path.Homotopic.Quotient x (g' (Γ'.front (Γ'.leg false ⟨c, i'⟩) 1)))
    (ρ : Path.Homotopic.Quotient x (g (Γ.front r 1))) :
    elem φ (a := ⟨c, i⟩) τ' ρ₁ * F.arcElem hg φ h₁ ρ₁ ρ =
      elem φ (a := ⟨c, i'⟩) τ' ρ₀ * F.arcElem hg φ h₀ ρ₀ ρ := by
  subst h₀
  obtain ⟨θ, hθ⟩ := F.exists_middle hc i'
  rw [elem, arcElem, between_mul, F.legClass_trans_arcClass_inserted hg hc hθ, elem, arcElem,
    between_mul, F.legClass_trans_arcClass_inserted hg hc hθ]

/-- The degrees of an arc of the refinement and of the arc on which it runs are conjugate. -/
theorem degree_eq {r' : Γ'.Arc} {r : Γ.Arc} (hr : F.arc r' = r)
    (ρ' : Path.Homotopic.Quotient x (g' (Γ'.front r' 1)))
    (ρ : Path.Homotopic.Quotient x (g (Γ.front r 1))) :
    degree φ ρ' = F.arcElem hg φ hr ρ' ρ * degree φ ρ * (F.arcElem hg φ hr ρ' ρ)⁻¹ := by
  have h (s t) := along_comp (κ := g.comp (Γ.front r)) (κ' := g'.comp (Γ'.front r')) (F.height r')
    (fun t => (F.map_front_eq hg hr t).symm) (s := s) (t := t) rfl rfl
  have h₁ := along_trans (κ := g.comp (Γ.front r)) (t := unitHalf) (r := 1)
    (F.map_front_eq hg hr unitHalf) rfl rfl
  rw [eq_mul_inv_iff_mul_eq, degree, arcElem, between_mul, degree, between_mul, h, h, arcClass]
  simp only [Path.Homotopic.Quotient.trans_assoc, along_trans]
  rw [← h₁, ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.map _ _),
    F.meridian_trans hg hr]
  simp only [← Path.Homotopic.Quotient.trans_assoc, along_trans]

end FurtherTheorems.GraphHQFT.UprightGraph.Refinement

end
