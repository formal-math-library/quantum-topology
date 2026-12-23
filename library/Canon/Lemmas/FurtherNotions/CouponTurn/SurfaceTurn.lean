/-
Ribbon diagrams over a surface with other parameters on their coupons.
-/
import Canon.Lemmas.FurtherNotions.CouponTurn.Charts
import Canon.Lemmas.FurtherNotions.CouponTurn.Turn
import Canon.Lemmas.RibbonGraph.Surface.SpaceMap

/-!
# A ribbon diagram over a surface with other parameters on its coupons

Two ribbon diagrams over a surface with the same ribbons and the same coupons have the same coloured
graph up to numbering, and one is the other with new parameters on its coupons.

## Main definitions

* `FurtherNotions.SurfaceDeformation.IsTurn`: changes of parameters of the coupons of a diagram.
* `FurtherNotions.SurfaceDeformation.turn`: the diagram with the new parameters.

## Main results

* `FurtherNotions.CouponTurn.forgetParameters_eq_iff_isSameCoupon`: two figures differ by the parameters
  of their coupons only when these are the same coupons.
* `FurtherNotions.SurfaceDeformation.exists_turn`: two diagrams whose figures differ by the parameters
  of their coupons only.
* `FurtherNotions.SurfaceDeformation.eq_of_isotopicB`: what depends on the coloured graph of a diagram
  and is kept by maps of space is invariant under isotopy.
-/

open CategoryTheory MonoidalCategory Set Function TopologicalSpace RibbonGraphB
open FurtherNotions.CouponTurn (IsSquareMap forgetParameters forgetParameters_eq_iff)
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace FurtherNotions.CouponTurn

/-- A smooth change of parameters of the square gives a change of parameters of a coupon. -/
theorem IsSquareMap.exists_keepsBases {ρ : ℝ × ℝ → ℝ × ℝ} (H : IsSquareMap ρ) :
    ∃ σ : unitSquare ≃ₜ unitSquare, KeepsBases σ ∧ ∀ q, (σ q : ℝ × ℝ) = ρ q := by
  obtain ⟨g, G, hg⟩ := H.exists_inverse
  refine ⟨⟨⟨fun q => ⟨ρ q, H.bijOn.mapsTo q.2⟩, fun q => ⟨g q, G.bijOn.mapsTo q.2⟩,
    fun q => Subtype.ext (hg q q.2).1, fun q => Subtype.ext (hg q q.2).2⟩,
    (H.smooth.continuous.comp continuous_subtype_val).subtype_mk _,
    (G.smooth.continuous.comp continuous_subtype_val).subtype_mk _⟩,
    ⟨fun q top => ?_, fun q q' top hq hq' hle => ?_⟩, fun _ => rfl⟩
  · cases top
    exacts [(H.snd_iff q q.2).1, (H.snd_iff q q.2).2]
  · have hd := H.smooth.differentiable (by simp)
    have h1 : ∀ x, HasDerivAt (fun s => (ρ (s, level top)).1)
        (fderiv ℝ ρ (x, level top) (1, 0)).1 x := fun x =>
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x
        (hasDerivAt_fst (q := (x, level top)) (hd _)) :)
    have h2 : MonotoneOn (fun s => (ρ (s, level top)).1) (Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun x _ => (h1 x).continuousAt.continuousWithinAt)
        (fun x _ => (h1 x).differentiableAt.differentiableWithinAt) fun x hx => by
          rw [interior_Icc] at hx
          have hl : level top = 0 ∨ level top = 1 := by cases top <;> simp [level]
          rw [(h1 x).deriv]
          exact (H.base (q := (x, level top)) ⟨⟨hx.1.le, hx.2.le⟩, by
            rcases hl with e | e <;> rw [e] <;> simp⟩ hl).2.1.le
    have e : ∀ {q : unitSquare}, (q : ℝ × ℝ).2 = level top → ρ q = ρ ((q : ℝ × ℝ).1, level top) :=
      fun h => congrArg ρ (Prod.ext rfl h)
    show (ρ q).1 ≤ (ρ q').1
    rw [e hq, e hq']
    exact h2 q.2.1 q'.2.1 hle

/-- **Two figures differ by the parameters of their coupons only** when they have the same ribbons
and the same coupons with the same colours. -/
theorem forgetParameters_eq_iff_isSameCoupon {P X Y : Type*}
    {T T' : Set P × Set ((unitSquare → X) × Y)} : forgetParameters T = forgetParameters T' ↔
      T.1 = T'.1 ∧ (∀ w ∈ T.2, ∃ w' ∈ T'.2, w.2 = w'.2 ∧ IsSameCoupon w.1 w'.1) ∧
        ∀ w' ∈ T'.2, ∃ w ∈ T.2, w.2 = w'.2 ∧ IsSameCoupon w.1 w'.1 := by
  have key : ∀ (T : Set P × Set ((unitSquare → X) × Y)) (w : (unitSquare → X) × Y),
      (∃ ρ, KeepsBases ρ ∧ (w.1 ∘ ρ, w.2) ∈ T.2) ↔ ∃ w' ∈ T.2, w.2 = w'.2 ∧
        IsSameCoupon w.1 w'.1 := fun T w => by
    refine ⟨fun ⟨ρ, hρ, hw⟩ => ⟨_, hw, rfl, isSameCoupon_iff.2 ⟨ρ, hρ, rfl⟩⟩, ?_⟩
    rintro ⟨w', hw', e, hs⟩
    obtain ⟨ρ, hρ, e'⟩ := isSameCoupon_iff.1 hs
    exact ⟨ρ, hρ, (Prod.ext e' e : (w.1 ∘ ρ, w.2) = w') ▸ hw'⟩
  simp only [forgetParameters_eq_iff, key]
  refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun w _ => ?_
  exact exists_congr fun w' => and_congr_right fun _ =>
    and_congr eq_comm ⟨IsSameCoupon.symm, IsSameCoupon.symm⟩

end FurtherNotions.CouponTurn

namespace FurtherNotions.SurfaceDeformation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- The differential of a square in new parameters. -/
theorem spaceDeriv_plaque (S : SurfaceDiagram U A B) (c : Fin S.graph.coupons)
    {ρ : ℝ × ℝ → ℝ × ℝ} (hρ : ContDiff ℝ ∞ ρ) (q v : ℝ × ℝ) :
    spaceDeriv (fun p => S.plaque c (ρ p)) q v = spaceDeriv (S.plaque c) (ρ q) (fderiv ℝ ρ q v) :=
  spaceDeriv_comp ((S.contMDiff_plaque c).mdifferentiableAt (by simp))
    (hρ.differentiable (by simp) q).hasFDerivAt v

/-- Changes of parameters, one for each coupon of a diagram, after which the coupons still climb. -/
structure IsTurn (S : SurfaceDiagram U A B) (ρ : Fin S.graph.coupons → ℝ × ℝ → ℝ × ℝ) : Prop where
  isSquareMap (c : Fin S.graph.coupons) : IsSquareMap (ρ c)
  upward (c : Fin S.graph.coupons) (q : ℝ × ℝ) (hq : q ∈ unitSquare) :
    0 < fderiv ℝ (fun p => (S.plaque c (ρ c p)).2) q (0, 1)

/-- Changes of parameters of the coupons of a diagram are the end of a smooth path of such changes
that begins with the given parameters. -/
theorem IsTurn.exists_path {S : SurfaceDiagram U A B} {ρ : Fin S.graph.coupons → ℝ × ℝ → ℝ × ℝ}
    (H : IsTurn S ρ) : ∃ R : Fin S.graph.coupons → ℝ × ℝ × ℝ → ℝ × ℝ, (∀ c, ContDiff ℝ ∞ (R c)) ∧
      (∀ c, ∀ q ∈ unitSquare, R c (0, q) = q ∧ R c (1, q) = ρ c q) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, IsTurn S fun c q => R c (t, q) := by
  choose R hR hR' K _ using fun c => (H.isSquareMap c).exists_path (S.plaque_contMDiff c).2
    (S.plaque_upward c) (H.upward c)
  exact ⟨R, hR, hR', fun t ht => ⟨fun c => (K c t ht).1, fun c => (K c t ht).2⟩⟩

variable (S : SurfaceDiagram U A B) {ρ ρ' : Fin S.graph.coupons → ℝ × ℝ → ℝ × ℝ}

/-- A ribbon diagram over a surface with new parameters on its coupons. -/
def turn (H : IsTurn S ρ) : SurfaceDiagram U A B where
  __ := S
  plaque c q := S.plaque c (ρ c q)
  plaque_upward := H.upward
  plaque_contMDiff c := ⟨(S.plaque_contMDiff c).1.comp (H.isSquareMap c).smooth.contMDiff,
    (S.plaque_contMDiff c).2.comp (H.isSquareMap c).smooth⟩
  plaque_immersion c q hq := by
    have hd := (H.isSquareMap c).smooth.differentiable (by simp) q
    have h1 : spaceDeriv (fun p => S.plaque c (ρ c p)) q =
        spaceDeriv (S.plaque c) (ρ c q) ∘ fderiv ℝ (ρ c) q :=
      funext fun v => spaceDeriv_plaque S c (H.isSquareMap c).smooth q v
    exact h1 ▸ (S.plaque_immersion c _ ((H.isSquareMap c).bijOn.mapsTo hq)).comp
      ((CouponTurn.injective_fderiv_pair_iff hd.fst hd.snd).2 ((H.isSquareMap c).jac_pos q hq).ne')
  plaque_injective c c' q q' hq hq' h := by
    obtain ⟨rfl, e⟩ := S.plaque_injective c c' _ _ ((H.isSquareMap c).bijOn.mapsTo hq)
      ((H.isSquareMap c').bijOn.mapsTo hq') h
    exact ⟨rfl, (H.isSquareMap c).bijOn.injOn hq hq' e⟩
  strand_plaque r c s q hs hq h := by
    obtain ⟨e, top, hl, hse, hp⟩ :=
      S.strand_plaque r c s _ hs ((H.isSquareMap c).bijOn.mapsTo hq) h
    have h1 := (H.isSquareMap c).snd_iff q hq
    exact ⟨e, top, hl, hse, by cases top; exacts [h1.1.1 hp, h1.2.1 hp]⟩
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := S.legs_attached c top
    refine (H.isSquareMap c).exists_positions (top := top) (fun b x y hy hxy h => ?_) h1 h2 h3
    have hl : level top = 0 ∨ level top = 1 := by cases top <;> simp [level]
    obtain ⟨e1, e2, e3⟩ := (H.isSquareMap c).base (q := (y, level top))
      ⟨hy, by rcases hl with e | e <;> rw [e] <;> simp⟩ hl
    refine ⟨h.1.trans (congrArg (S.plaque c) hxy).symm, ?_⟩
    rw [spaceDeriv_plaque S c (H.isSquareMap c).smooth, spaceDeriv_plaque S c
      (H.isSquareMap c).smooth, spaceDeriv_apply_eq_add, spaceDeriv_apply_eq_add _ _
      (fderiv ℝ (ρ c) (y, level top) (0, 1)), hxy, e1, zero_smul, add_zero]
    exact CouponTurn.exists_combination e2 e3 h.2
  plaque_mem c q hq := S.plaque_mem c _ ((H.isSquareMap c).bijOn.mapsTo hq)

/-- The figure of a diagram depends on the parameters of its coupons on the unit square only. -/
theorem figure_turn_eq (H : IsTurn S ρ) (H' : IsTurn S ρ') (h : ∀ c, EqOn (ρ c) (ρ' c) unitSquare) :
    (turn S H).figure = (turn S H').figure :=
  Prod.ext rfl (congrArg range (funext fun c =>
    Prod.ext (funext fun q => congrArg (S.plaque c) (h c q.2)) rfl))

/-- A diagram with new parameters on its coupons differs by these only. -/
theorem forgetParameters_figure_turn (H : IsTurn S ρ) :
    forgetParameters (turn S H).figure = forgetParameters S.figure := by
  choose σ hσ hσρ using fun c => (H.isSquareMap c).exists_keepsBases
  refine forgetParameters_eq_iff.2 ⟨rfl, ?_, ?_⟩
  · have h1 : ∀ c q, ρ c ((σ c).symm q) = q := fun c q => by rw [← hσρ, (σ c).apply_symm_apply]
    rintro _ ⟨c, rfl⟩
    exact ⟨(σ c).symm, (hσ c).symm, c,
      Prod.ext (funext fun q => congrArg (S.plaque c) (h1 c q).symm) rfl⟩
  · rintro _ ⟨c, rfl⟩
    exact ⟨σ c, hσ c, c, Prod.ext (funext fun q => congrArg (S.plaque c) (hσρ c q).symm) rfl⟩

/-- **Two ribbon diagrams over a surface whose figures differ by the parameters of their coupons
only**: the second is the first with new parameters on its coupons, up to the numbering and the
parameters of its ribbons. -/
theorem exists_turn {S S' : SurfaceDiagram U A B}
    (h : forgetParameters S.figure = forgetParameters S'.figure) :
    ∃ ρ, ∃ H : IsTurn S ρ, (turn S H).figure = S'.figure := by
  obtain ⟨h1, h2, h3⟩ := CouponTurn.forgetParameters_eq_iff_isSameCoupon.1 h
  have h4 : ∀ c, ∃ c', Arrow.mk (S.colouring.coupon c) = Arrow.mk (S'.colouring.coupon c') ∧
      IsSameCoupon (unitSquare.domRestrict (S.plaque c))
        (unitSquare.domRestrict (S'.plaque c')) := fun c => by
    obtain ⟨_, ⟨c', rfl⟩, h⟩ := h2 _ ⟨c, rfl⟩
    exact ⟨c', h⟩
  choose f hf hfs using h4
  have hd : ∀ (E : SurfaceDiagram U A B) c, ∀ q ∈ unitSquare,
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (E.plaque c) q) :=
    fun E c q hq v w hvw => by
      have h1 := spaceDeriv_eq_mfderiv ((E.contMDiff_plaque c).mdifferentiableAt (x := q) (by simp))
      exact E.plaque_immersion c q hq ((h1 v).trans ((congrArg _ hvw).trans (h1 w).symm))
  choose ρ hρ hρS using fun c => CouponTurn.exists_isSquareMap (S.contMDiff_plaque c) (hd S c)
    (S'.contMDiff_plaque (f c)) (hd S' (f c)) (hfs c)
  have H : IsTurn S ρ := ⟨hρ, fun c q hq => by
    have e : fderiv ℝ (fun p => (S'.plaque (f c) p).2) q =
        fderiv ℝ (fun p => (S.plaque c (ρ c p)).2) q :=
      CouponTurn.fderiv_eq_of_eqOn ((S'.plaque_contMDiff (f c)).2.differentiable (by simp) q)
        (((S.plaque_contMDiff c).2.comp (hρ c).smooth).differentiable (by simp) q)
        (fun p hp => congrArg Prod.snd (hρS c p hp)) hq
    exact e ▸ S'.plaque_upward (f c) q hq⟩
  have hfig : ∀ c, unitSquare.domRestrict ((turn S H).plaque c) =
      unitSquare.domRestrict (S'.plaque (f c)) := fun c => funext fun q => (hρS c q q.2).symm
  refine ⟨ρ, H, Prod.ext h1 (Subset.antisymm ?_ ?_)⟩
  · rintro _ ⟨c, rfl⟩
    exact ⟨f c, Prod.ext (hfig c).symm (hf c).symm⟩
  · rintro _ ⟨c', rfl⟩
    obtain ⟨_, ⟨c, rfl⟩, -, h⟩ := h3 _ ⟨c', rfl⟩
    obtain ⟨σ, hσ, -⟩ := (hfs c).symm.trans h
    obtain ⟨rfl, -⟩ := S'.plaque_injective c' (f c) _ _ (Subtype.prop _) (Subtype.prop _)
      (hσ ⟨(0, 0), by simp [unitSquare]⟩)
    exact ⟨c, Prod.ext (hfig c) (hf c)⟩

/-- **What depends on the coloured graph of a diagram over a surface and is kept by maps of space is
invariant under isotopy.** -/
theorem eq_of_isotopicB {α : Sort*} {f : SurfaceDiagram U A B → α}
    (hf : ∀ {H : ℝ → M × ℝ → M × ℝ} {S S' : SurfaceDiagram U A B}, S.IsIsotopy H S' →
      S'.figure = S.figure.mapSpace (H 1) → f S = f S')
    (hf' : ∀ {S S' : SurfaceDiagram U A B}, S.figure = S'.figure → f S = f S')
    (hf'' : ∀ (S : SurfaceDiagram U A B) {ρ} (T : IsTurn S ρ), f (turn S T) = f S)
    {S S' : SurfaceDiagram U A B} (h : S.IsotopicB S') : f S = f S' := by
  obtain ⟨H, h⟩ := h
  obtain ⟨E, hE, hEf, h⟩ := CouponTurn.exists_figure_eq_mapSpace_of_isIsotopy h
  obtain ⟨ρ, T, hT⟩ := exists_turn h
  exact (hf hE hEf).trans ((hf'' E T).symm.trans (hf' hT))

end FurtherNotions.SurfaceDeformation

end
