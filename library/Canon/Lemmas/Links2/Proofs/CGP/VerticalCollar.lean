/-
Ribbon graphs that are vertical in a collar up to a given height, in the proofs and officially.
-/
import Canon.Bridge.Proofs.CGP.Exists.Lift
import Canon.Lemmas.Links2.Proofs.CGP.GraphFigure
import Canon.Lemmas.Manifold.HalfSpaceModelMap

/-!
# Vertical strands in a collar

Near the boundary a ribbon graph is officially vertical when the part of its figure below some
height of the collar consists of one segment over each marked point. For a ribbon graph of the
proofs this says that below this height it has no coupons, fills the lines over the marked points,
and that its strands run vertically, in the directions and with the colours of the points, framed
by positive multiples of minus their pushed vectors, as in `CGP.verticalFigure`, up to multiples
of the velocity.

## Main definitions

* `Published2.Links.CGP.IsVerticalTo`: the official condition at the heights below a given one.
* `Published2.Links.CGP.IsVerticalBelow`: the condition on the strands of a graph of the proofs.

## Main results

* `Published2.Links.CGP.IsVerticalBelow.isVerticalTo`: the condition of the proofs gives the
  official one.
* `Published2.Links.CGP.IsVerticalTo.exists_isVerticalAt`: the official one gives back that the
  strands are vertical at the interior points of the collar.
-/

open CategoryTheory Set Function CGP Manifold QuantumGroup.UnrolledSl2
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.CGP

/-- The height in the collar at the time `t` of the vertical segment that runs upwards below the
height `ε`. -/
def lowHeight (ε : ℝ) (out : Bool) (t : ℝ) : ℝ := ε * if out then 1 - t else t

/-- The derivative of the height along a vertical segment that runs upwards. -/
def upRate (out : Bool) : ℝ := if out then -1 else 1

/-- The rate is a sign. -/
theorem upRate_mul_self (out : Bool) : upRate out * upRate out = 1 := by
  cases out <;> simp [upRate]

/-- The derivative of the height of a vertical segment. -/
theorem hasDerivAt_lowHeight (ε : ℝ) (out : Bool) (t : ℝ) :
    HasDerivAt (lowHeight ε out) (ε * upRate out) t := by
  unfold lowHeight upRate
  cases out
  · exact (hasDerivAt_id t).const_mul ε
  · exact ((hasDerivAt_id t).const_sub 1).const_mul ε

/-- The interior times of a vertical segment are those of the heights between `0` and `ε`. -/
theorem lowHeight_mem {ε : ℝ} (hε : 0 < ε) {out : Bool} {t : ℝ} :
    lowHeight ε out t ∈ Ioo 0 ε ↔ t ∈ Ioo (0 : ℝ) 1 := by
  unfold lowHeight
  cases out <;> simp only [mem_Ioo, mul_pos_iff_of_pos_left hε, mul_lt_iff_lt_one_right hε] <;>
    simp [and_comm]

/-- Every height between `0` and `ε` is that of a time. -/
theorem exists_lowHeight_eq {ε : ℝ} (hε : 0 < ε) (out : Bool) {h : ℝ} (hh : h ∈ Ioo 0 ε) :
    ∃ t ∈ Ioo (0 : ℝ) 1, lowHeight ε out t = h := by
  suffices ∃ t, lowHeight ε out t = h from
    this.imp fun t ht => ⟨(lowHeight_mem hε).1 (ht ▸ hh), ht⟩
  unfold lowHeight
  cases out
  · exact ⟨h / ε, mul_div_cancel₀ h hε.ne'⟩
  · exact ⟨1 - h / ε, by simp [mul_div_cancel₀ h hε.ne']⟩

section Points

variable {r : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  {x y : X} {u u' v v' : EuclideanSpace ℝ (Fin (2 + 1))} {V V' : WeightModuleB r}

/-- Two points of a figure are equal when their positions, vectors and colours are. -/
theorem figurePoint_ext (h : x = y) (hu : u = u') (hv : v = v') (hV : V = V') :
    (⟨x, (u, v, V)⟩ :
      Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r) =
      ⟨y, (u', v', V')⟩ := by
  subst h hu hv hV
  rfl

/-- Equal points of a figure have equal positions, vectors and colours. -/
theorem figurePoint_inj (h : (⟨x, (u, v, V)⟩ :
      Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r) =
      ⟨y, (u', v', V')⟩) : x = y ∧ u = u' ∧ v = v' ∧ V = V' := by
  cases h
  exact ⟨rfl, rfl, rfl, rfl⟩

end Points

section Derivatives

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
  {M : Type} [TopologicalSpace M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) M]
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  {J : M → X} {c : N × EuclideanHalfSpace 1 → M}

/-- The image of a vector under the derivative of a map into an official manifold. -/
def push (J : M → X) (m : M) (v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin (2 + 1)) :=
  mfderiv (Canon.collarModel 2) (𝓡∂ (2 + 1)) J m v

/-- Pushing vectors is additive. -/
theorem push_add (m : M) (v w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    push J m (v + w) = push J m v + push J m w :=
  (mfderiv (Canon.collarModel 2) (𝓡∂ (2 + 1)) J m).map_add _ _

/-- Pushing vectors commutes with multiples. -/
theorem push_smul (m : M) (a : ℝ) (v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    push J m (a • v) = a • push J m v :=
  (mfderiv (Canon.collarModel 2) (𝓡∂ (2 + 1)) J m).map_smul _ _

/-- The image of a vector under the derivative of a collar: `v` is its part along the surface and
`w` the vertical one. -/
def collarVector (c : N × EuclideanHalfSpace 1 → M) (q : N × EuclideanHalfSpace 1)
    (v : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
  Canon.differential (Canon.collarModel 2) (Canon.collarModel 2) c q (v, w)

/-- A multiple of a vector of the collar. -/
theorem smul_collarVector (a : ℝ) (q : N × EuclideanHalfSpace 1) (v : EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℝ (Fin 1)) : a • collarVector c q v w = collarVector c q (a • v) (a • w) :=
  (map_smul (Canon.differential (Canon.collarModel 2) (Canon.collarModel 2) c q) a (v, w)).symm

/-- The velocity of the vertical segment that runs upwards below the height `ε`, at a time `s`
strictly between `0` and `1`. At the height `0` it is `0`, since heights are cut off there; it is
not used at such a time. -/
def lineVelocity (J : M → X) (c : N × EuclideanHalfSpace 1 → M) (ε : ℝ) (out : Bool) (x : N)
    (s : ℝ) : EuclideanSpace ℝ (Fin (2 + 1)) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => J (c (x, halfLineMk (lowHeight ε out s)))) s 1

/-- The vector of a point of the surface carried to a height of the collar. -/
def carriedVector (J : M → X) (c : N × EuclideanHalfSpace 1 → M) (ε : ℝ) (out : Bool) (x : N)
    (s : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin (2 + 1)) :=
  mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => J (c (y, halfLineMk (lowHeight ε out s)))) x v

variable (hJ : MDifferentiable (Canon.collarModel 2) (𝓡∂ (2 + 1)) J)
  (hc : IsLocalDiffeomorph (Canon.collarModel 2) (Canon.collarModel 2) ∞ c)
include hc

/-- The points of a collar at positive heights are the interior ones. -/
theorem isInteriorPoint_collar (x : N) (z : EuclideanHalfSpace 1) :
    (Canon.collarModel 2).IsInteriorPoint (c (x, z)) ↔ 0 < halfLineCoord z := by
  rw [← (hc (x, z)).isInteriorPoint_iff (by simp)]
  show (x, z) ∈ (Canon.collarModel 2).interior (N × EuclideanHalfSpace 1) ↔ _
  rw [Canon.collarModel, ModelWithCorners.interior_prod, mem_prod,
    ModelWithCorners.interior_eq_univ, HalfSpace.mem_interior_iff]
  exact and_iff_right trivial

include hJ

/-- The velocity of a vertical segment is pushed from the collar. -/
theorem lineVelocity_eq {ε : ℝ} (hε : 0 < ε) (out : Bool) (x : N) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    lineVelocity J c ε out x s = push J (c (x, halfLineMk (lowHeight ε out s)))
      (collarVector c (x, halfLineMk (lowHeight ε out s)) 0
        ((ε * upRate out) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) := by
  have h1 := (hasMFDerivAt_halfLineMk ((lowHeight_mem hε).2 hs).1).comp s
    (hasDerivAt_lowHeight ε out s).hasFDerivAt.hasMFDerivAt
  have h2 := (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2) x s).prodMk h1
  have h3 := (hc.mdifferentiable (by simp) (x, halfLineMk (lowHeight ε out s))).hasMFDerivAt.comp
    s h2
  have h4 := (hJ (c (x, halfLineMk (lowHeight ε out s)))).hasMFDerivAt.comp s h3
  have hv : (PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm ((1 : ℝ) • (ε * upRate out)) =
      (ε * upRate out) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext i
    simp [Subsingleton.elim i 0]
  refine Eq.trans (congrArg (fun L => L (1 : ℝ)) h4.mfderiv) ?_
  rw [← hv]
  rfl

/-- A vector of the surface carried to a height is pushed from the collar. -/
theorem carriedVector_eq (ε : ℝ) (out : Bool) (x : N) (s : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    carriedVector J c ε out x s v = push J (c (x, halfLineMk (lowHeight ε out s)))
      (collarVector c (x, halfLineMk (lowHeight ε out s)) v 0) := by
  have h2 := (hasMFDerivAt_id (I := 𝓡 2) x).prodMk
    (hasMFDerivAt_const (I := 𝓡 2) (I' := 𝓡∂ 1) (halfLineMk (lowHeight ε out s)) x)
  have h3 := (hc.mdifferentiable (by simp) (x, halfLineMk (lowHeight ε out s))).hasMFDerivAt.comp
    x h2
  have h4 := (hJ (c (x, halfLineMk (lowHeight ε out s)))).hasMFDerivAt.comp x h3
  exact congrArg (fun L => L v) h4.mfderiv

end Derivatives

section Graph

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] (S : DecoratedSurface r)
  {M : Type} [TopologicalSpace M]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) M]
  [IsManifold (Canon.collarModel 2) ∞ M]
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]

/-- The official condition that a ribbon graph is vertical in the collar `c`, at the heights below
`ε`. -/
def IsVerticalTo (c : EuclideanHalfSpace 1 × S.surface.carrier → X) (out : Bool)
    (T : ManifoldFigure r X) (ε : ℝ) : Prop :=
  T.part (c '' {q | halfLineCoord q.1 < ε}) =
    verticalFigure S fun t x => c (halfLineMk (lowHeight ε out t), x)

/-- The framing vector of a strand of the proofs. -/
def strandFraming (G : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
      (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2) M)
    (e : G.Strand) (t : ℝ) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) :=
  (G.band e t).2

variable (c : S.surface.carrier × EuclideanHalfSpace 1 → M) (out : Bool)
  (G : Canon.EmbeddedRibbonGraph (Canon.UnrolledWeightModule r)
    (Canon.CouponColour (Canon.UnrolledWeightModule r)) (Canon.collarModel 2) M)

/-- At the point `q` of the collar `c` the strand `e` of the graph `G` of the proofs, at the time
`t`, is a **vertical strand** over the marked point `p`: it has the colour of the point, runs
vertically in the direction of the sign of the point, and is framed by a positive multiple of the
image of minus the vector of the point, as in `CGP.verticalFigure`, up to a multiple of the
velocity. -/
def IsVerticalAt (e : G.Strand) (t : ℝ) (p : MarkedPoint r S.surface)
    (q : S.surface.carrier × EuclideanHalfSpace 1) : Prop :=
  G.strandColour e = Bridge.toOtherObj p.colour ∧
    (∃ w : EuclideanSpace ℝ (Fin 1), G.velocity e t = collarVector c q 0 w ∧
      0 < (if p.positive then (1 : ℝ) else -1) * (upRate out * w 0)) ∧
    ∃ b > (0 : ℝ), ∃ d : ℝ,
      strandFraming G e t = b • collarVector c q (-p.vec) 0 + d • G.velocity e t

/-- Below the height `ε` of the collar `c` the ribbon graph `G` of the proofs consists of
**vertical lines** over the marked points of the surface. -/
structure IsVerticalBelow (ε : ℝ) : Prop where
  /-- The lines belong to the graph. -/
  line_mem : ∀ p ∈ S.marks, ∀ z, halfLineCoord z < ε → c (p.pt, z) ∈ G.image
  /-- There are no coupons. -/
  coupon_ne : ∀ k, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ∀ q : S.surface.carrier × EuclideanHalfSpace 1,
    halfLineCoord q.2 < ε → G.coupon k p ≠ c q
  /-- The strands are vertical. -/
  strand : ∀ e, ∀ t ∈ G.domain e, ∀ q : S.surface.carrier × EuclideanHalfSpace 1,
    halfLineCoord q.2 < ε → G.curve e t = c q →
      ∃ p ∈ S.marks, p.pt = q.1 ∧ IsVerticalAt S c out G e t p q

variable {S c out G} {J : M → X} (hJ : MDifferentiable (Canon.collarModel 2) (𝓡∂ (2 + 1)) J)
  (hc : IsLocalDiffeomorph (Canon.collarModel 2) (Canon.collarModel 2) ∞ c) {ε : ℝ} (hε : 0 < ε)
include hJ hc hε

omit [NeZero r] in
/-- The official vectors of a vertical strand. -/
theorem IsVerticalAt.push_eq {e : G.Strand} {t : ℝ} {p : MarkedPoint r S.surface} {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hq : G.curve e t = c (p.pt, halfLineMk (lowHeight ε out s)))
    (h : IsVerticalAt S c out G e t p (p.pt, halfLineMk (lowHeight ε out s))) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ d : ℝ,
      push J (G.curve e t) (G.velocity e t) =
        (a * if p.positive then 1 else -1) • lineVelocity J c ε out p.pt s ∧
      push J (G.curve e t) (strandFraming G e t) = b • carriedVector J c ε out p.pt s (-p.vec) +
        d • push J (G.curve e t) (G.velocity e t) := by
  obtain ⟨-, ⟨w, hw, hpos⟩, b, hb, d, hband⟩ := h
  refine ⟨(if p.positive then (1 : ℝ) else -1) * (upRate out * w 0) / ε, div_pos hpos hε, b, hb, d,
    ?_, ?_⟩
  · rw [lineVelocity_eq hJ hc hε _ _ hs, hw, hq, ← push_smul, smul_collarVector, smul_zero]
    refine congrArg (fun w => push J _ (collarVector c _ 0 w)) (PiLp.ext fun i => ?_)
    obtain rfl := Subsingleton.elim i 0
    have h := upRate_mul_self out
    simp only [PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul]
    split_ifs <;> field_simp <;> linear_combination (-w 0) * h
  · rw [hband, push_add, push_smul, push_smul, hq]
    exact congrArg (b • · + _) (carriedVector_eq hJ hc ε out _ s _).symm

/-- A graph of the proofs that consists of vertical lines below a height officially does so. -/
theorem IsVerticalBelow.isVerticalTo (hJi : Injective J) (h : IsVerticalBelow S c out G ε) :
    IsVerticalTo S (fun q => J (c (q.2, q.1))) out (graphFigure J G) ε := by
  have hK : ∀ m : M, J m ∈ (fun q : EuclideanHalfSpace 1 × S.surface.carrier =>
      J (c (q.2, q.1))) '' {q | halfLineCoord q.1 < ε} →
      ∃ x z, m = c (x, z) ∧ halfLineCoord z < ε := by
    rintro m ⟨q, hq, h⟩
    exact ⟨q.2, q.1, (hJi h).symm, hq⟩
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, fun h => h.elim⟩)
  · rintro ⟨⟨e, t, ht, hi, a, ha, b, hb, d, rfl⟩, hz⟩
    obtain ⟨x, z, hm, h1⟩ := hK _ hz
    obtain ⟨p, hp, rfl, hv⟩ := h.strand e t ht (x, z) h1 hm
    have h0 : 0 < halfLineCoord z := (isInteriorPoint_collar hc _ _).1 (hm ▸ hi)
    obtain ⟨s, hs, hsz⟩ := exists_lowHeight_eq hε out ⟨h0, h1⟩
    obtain rfl : halfLineMk (lowHeight ε out s) = z := by rw [hsz, halfLineMk_coord]
    obtain ⟨a', ha', b', hb', d', k1, k2⟩ := hv.push_eq hJ hc hε hs hm
    refine ⟨p, hp, s, hs, a * a', mul_pos ha ha', b * b', mul_pos hb hb',
      (b * d' + d) * (a' * if p.positive then 1 else -1),
      figurePoint_ext (congrArg J hm) ?_ ?_ ?_⟩
    · exact (congrArg (a • ·) k1).trans ((smul_smul _ _ _).trans
        (congrArg (fun l : ℝ => l • _) (mul_assoc _ _ _).symm))
    · show b • push J (G.curve e t) (strandFraming G e t) +
        d • push J (G.curve e t) (G.velocity e t) =
          (b * b') • carriedVector J c ε out p.pt s (-p.vec) +
            ((b * d' + d) * (a' * if p.positive then 1 else -1)) • lineVelocity J c ε out p.pt s
      rw [k2, k1]
      module
    · exact (congrArg Bridge.ofOtherObj hv.1).trans (Bridge.ofOtherObj_toOtherObj _)
  · rintro ⟨p, hp, s, hs, a, ha, b, hb, d, rfl⟩
    have h3 := (lowHeight_mem (out := out) hε).2 hs
    have h4 : halfLineCoord (halfLineMk (lowHeight ε out s)) = lowHeight ε out s :=
      halfLineCoord_mk_of_nonneg h3.1.le
    obtain ⟨e, t, ht, hm⟩ : ∃ e, ∃ t ∈ G.domain e,
        G.curve e t = c (p.pt, halfLineMk (lowHeight ε out s)) := by
      rcases h.line_mem p hp (halfLineMk (lowHeight ε out s)) (h4.trans_lt h3.2) with h' | h'
      · obtain ⟨e, t, ht, h'⟩ := mem_iUnion.1 h'
        exact ⟨e, t, ht, h'⟩
      · obtain ⟨k, x, hx, h'⟩ := mem_iUnion.1 h'
        exact (h.coupon_ne k x hx _ (h4.trans_lt h3.2) h').elim
    obtain ⟨p', hp', hpp, hv⟩ := h.strand e t ht _ (h4.trans_lt h3.2) hm
    obtain rfl : p' = p := S.injOn_pt hp' hp hpp
    obtain ⟨a', ha', b', hb', d', k1, k2⟩ := hv.push_eq hJ hc hε hs hm
    refine ⟨⟨e, t, ht, ?_, a * a'⁻¹, mul_pos ha (inv_pos.2 ha'), b * b'⁻¹,
      mul_pos hb (inv_pos.2 hb'), d * (a'⁻¹ * if p'.positive then 1 else -1) - b * b'⁻¹ * d',
      figurePoint_ext (congrArg J hm.symm) ?_ ?_ ?_⟩,
      ⟨(halfLineMk (lowHeight ε out s), p'.pt), h4.trans_lt h3.2, rfl⟩⟩
    · rw [hm]
      exact (isInteriorPoint_collar hc _ _).2 (h4.symm ▸ h3.1)
    · show (a * if p'.positive then 1 else -1) • lineVelocity J c ε out p'.pt s =
        (a * a'⁻¹) • push J (G.curve e t) (G.velocity e t)
      rw [k1, smul_smul]
      congr 1
      field_simp
    · show b • carriedVector J c ε out p'.pt s (-p'.vec) + d • lineVelocity J c ε out p'.pt s =
        (b * b'⁻¹) • push J (G.curve e t) (strandFraming G e t) +
          (d * (a'⁻¹ * if p'.positive then 1 else -1) - b * b'⁻¹ * d') •
            push J (G.curve e t) (G.velocity e t)
      rw [k2, k1, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, add_assoc, ← add_smul]
      congr 2
      · field_simp
      · split_ifs <;> field_simp <;> ring
    · exact (Bridge.ofOtherObj_toOtherObj _).symm.trans (congrArg Bridge.ofOtherObj hv.1.symm)
  · rintro ⟨⟨k, hk, -⟩, x, ⟨q, rfl⟩, hx⟩
    rw [hk] at hx
    obtain ⟨y, z, hm, hz⟩ := hK _ hx
    exact h.coupon_ne k q.1 ⟨⟨q.2.1.1, q.2.2.1⟩, q.2.1.2, q.2.2.2⟩ (y, z) hz hm

/-- Where a graph of the proofs officially consists of vertical lines, its strands are vertical. -/
theorem IsVerticalTo.exists_isVerticalAt (hJi : Injective J) (hJd : ∀ m, Injective (push J m))
    (hci : Injective c)
    (h : IsVerticalTo S (fun q => J (c (q.2, q.1))) out (graphFigure J G) ε)
    {e : G.Strand} {t : ℝ} (ht : t ∈ G.domain e) {q : S.surface.carrier × EuclideanHalfSpace 1}
    (h0 : 0 < halfLineCoord q.2) (hq : halfLineCoord q.2 < ε) (hm : G.curve e t = c q) :
    ∃ p ∈ S.marks, p.pt = q.1 ∧ IsVerticalAt S c out G e t p q := by
  have hi : (Canon.collarModel 2).IsInteriorPoint (G.curve e t) :=
    hm ▸ (isInteriorPoint_collar hc q.1 q.2).2 h0
  obtain ⟨p, hp, s, hs, a, ha, b, hb, d, heq⟩ := (Set.ext_iff.1 (congrArg Prod.fst h) _).1
    ⟨⟨e, t, ht, hi, 1, one_pos, 1, one_pos, 0, rfl⟩, ⟨(q.2, q.1), hq, congrArg J hm.symm⟩⟩
  obtain ⟨h1, h2, h3, h4⟩ := figurePoint_inj heq
  obtain rfl : q = (p.pt, halfLineMk (lowHeight ε out s)) := hci (hm.symm.trans (hJi h1))
  have k1 : push J (G.curve e t) (G.velocity e t) =
      (a * if p.positive then 1 else -1) • lineVelocity J c ε out p.pt s :=
    (one_smul ℝ _).symm.trans h2
  have k2 : push J (G.curve e t) (strandFraming G e t) =
      b • carriedVector J c ε out p.pt s (-p.vec) + d • lineVelocity J c ε out p.pt s := by
    refine Eq.trans ?_ h3
    show _ = (1 : ℝ) • push J (G.curve e t) (strandFraming G e t) +
      (0 : ℝ) • push J (G.curve e t) (G.velocity e t)
    module
  have hvel : G.velocity e t = collarVector c (p.pt, halfLineMk (lowHeight ε out s)) 0
      (((a * if p.positive then 1 else -1) * (ε * upRate out)) •
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
    refine hJd (G.curve e t) (k1.trans ?_)
    rw [lineVelocity_eq hJ hc hε _ _ hs, ← hm, ← push_smul, smul_collarVector, smul_zero,
      smul_smul]
  refine ⟨p, hp, rfl, ?_, ⟨_, hvel, ?_⟩, b, hb, d * (a * if p.positive then 1 else -1)⁻¹, ?_⟩
  · exact (Bridge.toOtherObj_ofOtherObj _).symm.trans (congrArg Bridge.toOtherObj h4)
  · have h := upRate_mul_self out
    have : (if p.positive then (1 : ℝ) else -1) * (upRate out *
        (((a * if p.positive then 1 else -1) * (ε * upRate out)) •
          EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) = a * ε := by
      simp only [PiLp.smul_apply, PiLp.single_apply, if_true, smul_eq_mul]
      split_ifs <;> linear_combination (a * ε) * h
    rw [this]
    positivity
  · refine hJd (G.curve e t) (k2.trans ?_)
    rw [push_add, push_smul, push_smul, k1, smul_smul]
    refine congrArg₂ _ (congrArg (b • ·) ?_) (congrArg (· • _) ?_)
    · rw [hm]
      exact carriedVector_eq hJ hc ε _ _ s _
    · split_ifs <;> field_simp

end Graph

attribute [local instance] Bridge.weightRibbon in
/-- Every label of a coupon of the proofs is that of an official morphism. -/
theorem exists_boxLabel_eq {r : ℕ} [NeZero r] [r.AtLeastTwo]
    (a : Canon.CouponLabel (Canon.UnrolledWeightModule r)
      (Canon.CouponColour (Canon.UnrolledWeightModule r))) :
    ∃ (f : CategoryTheory.Arrow (WeightModuleB r)) (s t : List (Canon.TangleEnd (WeightModuleB r)))
      (hX : f.left = RibbonGraphB.tensorList (s.map (Canon.endObject id)))
      (hY : f.right = RibbonGraphB.tensorList (t.map (Canon.endObject id))),
      a = (Bridge.transfer r).boxLabel s t hX hY f.hom := by
  have hobj : Function.Bijective (Bridge.toOtherModule r).obj := (Bridge.moduleEquiv r).bijective
  obtain ⟨s', t', g'⟩ := a
  obtain ⟨s, rfl⟩ := (Bridge.RibbonTransfer.bijective_map_ends hobj).2 s'
  obtain ⟨t, rfl⟩ := (Bridge.RibbonTransfer.bijective_map_ends hobj).2 t'
  obtain ⟨g, rfl⟩ := (Bridge.transfer r).translateCoupon_surjective g'
  refine ⟨CategoryTheory.Arrow.mk ((RibbonGraphB.endsTensorIso s).hom ≫ g ≫
    (RibbonGraphB.endsTensorIso t).inv), s, t, rfl, rfl, ?_⟩
  simp [Bridge.RibbonTransfer.boxLabel]

end Published2.Links.CGP

end
