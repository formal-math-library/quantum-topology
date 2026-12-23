/-
The exterior of a twisted knot is a Dehn filling.
-/
import Canon.Lemmas.Knot.CompanionTube
import Canon.Lemmas.Manifold3.DehnFillingBoundary
import Canon.Lemmas.Manifold3.LinkTubeExterior
import Canon.Lemmas.FurtherProofs.HaydenSundberg.RimTube
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Twist
import Mathlib.Topology.TietzeExtension

/-!
# Exteriors of twisted knots

Let a knot avoid the circles of sites in a closed 3-manifold.  The manifold less tubes about the
knot and the circles is the exterior of the link that they form.  The exterior of the knot with
`n i` full turns put into the cylinder of the `i`-th site is a Dehn filling of it: the tori about
the circles are filled along the curves that run once about the circle and `n i` times along it.

## Main definitions

* `FurtherProofs.HaydenSundberg.IsTwistTubes`: disjoint tubes about the knot and the circles.

## Main results

* `FurtherProofs.HaydenSundberg.IsTwistTubes.isDehnFilling`
-/

noncomputable section

open Set Metric Topology Filter Function
open scoped Manifold ContDiff

namespace FurtherProofs.HaydenSundberg

variable {N : Type*} {r : ℕ}

/-- Tubes about a knot and about the circles of sites: the tube `μ` of the knot comes first. -/
def twistTubes (κ : Fin r → ℂ × ℝ → N) (μ : Circle × ℂ → N) (s : ℝ)
    (p : Fin (r + 1) × (Circle × ℂ)) : N :=
  Fin.cases (μ p.2) (fun i => κ i (rimTube s p.2)) p.1

/-- The exterior of a knot and the circles of the sites. -/
def twistExterior (κ : Fin r → ℂ × ℝ → N) (μ : Circle × ℂ → N) (s : ℝ) : Set N :=
  (twistTubes κ μ s '' {p | ‖p.2.2‖ < 1})ᶜ

/-- The exterior of the twisted knot. -/
def twistedExterior (κ : Fin r → ℂ × ℝ → N) (μ : Circle × ℂ → N) (n : Fin r → ℤ) : Set N :=
  ((fun p : Fin 1 × (Circle × ℂ) => twist κ n (μ p.2)) '' {p | ‖p.2.2‖ < 1})ᶜ

/-- The exterior avoids the circles. -/
theorem notMem_twistCircles_of_mem_twistExterior {κ : Fin r → ℂ × ℝ → N}
    {μ : Circle × ℂ → N} {s : ℝ} {x : N} (hx : x ∈ twistExterior κ μ s) : x ∉ twistCircles κ := by
  rintro hc
  obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hc
  obtain ⟨q, hq, rfl⟩ := image_rimTube_core (s := s) |>.symm.subset hp
  exact hx ⟨(i.succ, q), by simp [show q.2 = 0 from hq], rfl⟩

variable [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The tubes about a knot and about the circles of the sites are disjoint, and the tube of a circle
does not meet the cylinders of the other sites. -/
structure IsTwistTubes (κ : Fin r → ℂ × ℝ → N) (μ : Circle × ℂ → N) (s : ℝ) : Prop where
  /-- The sites. -/
  isTwistSites : IsTwistSites (𝓡 3) κ
  /-- The parameter of the tubes about the circles. -/
  nonneg : 0 ≤ s
  /-- The tube of the knot is continuous. -/
  continuous : Continuous μ
  /-- The tubes are embedded and disjoint. -/
  injective : Injective (twistTubes κ μ s)
  /-- The tube of a circle avoids the other cylinders. -/
  notMem (i j : Fin r) (h : j ≠ i) (q : Circle × ℂ) : κ i (rimTube s q) ∉ κ j '' twistCylinder

namespace IsTwistTubes

variable {κ : Fin r → ℂ × ℝ → N} {μ : Circle × ℂ → N} {s : ℝ} (h : IsTwistTubes κ μ s)
include h

/-- The tubes form an open embedding. -/
theorem isOpenEmbedding : IsOpenEmbedding (twistTubes κ μ s) := by
  have hc : ∀ i, Continuous fun q => twistTubes κ μ s (i, q) := Fin.cases h.continuous fun i =>
    (h.isTwistSites.isLocalDiffeomorph i).contMDiff.continuous.comp (continuous_rimTube h.nonneg)
  have ho : ∀ i, IsOpenEmbedding fun q => twistTubes κ μ s (i, q) := fun i =>
    Knot.isOpenEmbedding_of_injective_circleProdComplex (hc i)
      (h.injective.comp (Prod.mk_right_injective i))
  refine .of_continuous_injective_isOpenMap (continuous_prod_of_discrete_left.2 hc) h.injective
    fun U hU => ?_
  have : twistTubes κ μ s '' U = ⋃ i, (fun q => twistTubes κ μ s (i, q)) '' (Prod.mk i ⁻¹' U) := by
    ext x
    simp only [mem_image, mem_iUnion, Prod.exists, mem_preimage]
  rw [this]
  exact isOpen_iUnion fun i => (ho i).isOpenMap _ (hU.preimage (by fun_prop))

/-- The twist on the tubes of the circles. -/
theorem twist_rimTube (n : Fin r → ℤ) (i : Fin r) (a : Circle) (w : ℂ) :
    twist κ n (κ i (rimTube s (a, w))) = κ i (rimTube s (a * rimTurn s w ^ n i, w)) := by
  rw [h.isTwistSites.twist_apply_of_notMem n fun j hj => h.notMem i j hj _, discTwist_rimTube]

/-- The boundary tori of the exterior, with the coordinates about and along the tubes. -/
def torus (i : Fin (r + 1)) (p : Circle × Circle) : twistExterior κ μ s :=
  ⟨twistTubes κ μ s (i, (p.2, p.1)), fun ⟨q, hq, e⟩ => by
    obtain rfl := h.injective e
    exact (show ‖(p.1 : ℂ)‖ < 1 from hq).ne p.1.norm_coe⟩

/-- The twist carries the exterior of the knot and the circles into that of the twisted knot. -/
theorem twist_mem_twistedExterior (n : Fin r → ℤ) {x : N} (hx : x ∈ twistExterior κ μ s) :
    twist κ n x ∈ twistedExterior κ μ n := fun ⟨q, hq, e⟩ =>
  hx ⟨(0, q.2), hq, h.isTwistSites.injective_twist n e⟩

/-- The twist between the exteriors. -/
def twistMap (n : Fin r → ℤ) (x : twistExterior κ μ s) : twistedExterior κ μ n :=
  ⟨twist κ n x, h.twist_mem_twistedExterior n x.2⟩

/-- The tubes about the circles lie in the exterior of the twisted knot. -/
theorem rimTube_mem_twistedExterior (n : Fin r → ℤ) (i : Fin r) (q : Circle × ℂ) :
    κ i (rimTube s q) ∈ twistedExterior κ μ n := fun ⟨p, _, e⟩ => by
  have e' : twistTubes κ μ s (0, p.2) =
      twistTubes κ μ s (i.succ, (q.1 * rimTurn s q.2 ^ (-n) i, q.2)) := by
    rw [show twistTubes κ μ s (0, p.2) = twist κ (-n) (twist κ n (μ p.2)) from
      (h.isTwistSites.twist_neg_twist n _).symm, show twist κ n (μ p.2) = _ from e]
    exact h.twist_rimTube (-n) i q.1 q.2
  exact (Fin.succ_ne_zero i).symm (congrArg Prod.fst (h.injective e'))

variable [T2Space N]

/-- The exterior of the knot and the circles is a 3-manifold with boundary. -/
theorem isTopologicalManifold [SecondCountableTopology N] :
    TopManifold.IsTopologicalManifold 3 (twistExterior κ μ s) :=
  Manifold3.LinkTube.isTopologicalManifold_compl_tubes h.isOpenEmbedding

/-- The tori of the exterior make up its boundary. -/
theorem iUnion_range_torus :
    ⋃ i, range (h.torus i) = TopManifold.boundary 3 (twistExterior κ μ s) := by
  refine Eq.trans ?_ (Manifold3.LinkTube.boundary_compl_tubes h.isOpenEmbedding).symm
  ext x
  simp only [mem_iUnion, mem_range]
  constructor
  · rintro ⟨i, u, rfl⟩
    exact ⟨(i, (u.2, (u.1 : ℂ))), u.1.norm_coe, rfl⟩
  · rintro ⟨⟨i, a, w⟩, hw, e⟩
    exact ⟨i, (⟨w, mem_sphere_zero_iff_norm.2 hw⟩, a), Subtype.ext e⟩

variable [CompactSpace N]

/-- The tubes about the circles, with coordinates that straighten the slopes, fill the exterior. -/
theorem isDehnFillingGluing (n : Fin r → ℤ) :
    ∃ g : Fin r → closedBall (0 : ℂ) 1 × Circle → twistedExterior κ μ n,
      Manifold3.IsDehnFillingGluing (h.twistMap n) g (fun i => range (h.torus i.succ))
        fun i u => h.torus i.succ (u, u ^ n i) := by
  have hclosed : IsClosed (twistExterior κ μ s) :=
    (h.isOpenEmbedding.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).isClosed_compl
  have : CompactSpace (twistExterior κ μ s) := isCompact_iff_compactSpace.1 hclosed.isCompact
  obtain ⟨l, hl⟩ := exists_exp_eq_mul_rimTurn h.nonneg
  have hcd : IsClosedEmbedding SolidTorusExtension.circleToDisc :=
    Continuous.isClosedEmbedding (X := Circle) (continuous_subtype_val.subtype_mk _) fun u v e =>
      Circle.ext (congrArg (fun z : closedBall (0 : ℂ) 1 => (z : ℂ)) e)
  obtain ⟨L, hL⟩ := l.exists_extension' hcd
  have hinj : ∀ {i k q q'}, κ i (rimTube s q) = κ k (rimTube s q') → i = k ∧ q = q' :=
    fun {i k q q'} e => by
      have := h.injective (show twistTubes κ μ s (i.succ, q) = twistTubes κ μ s (k.succ, q') from e)
      simpa using this
  let g : Fin r → closedBall (0 : ℂ) 1 × Circle → twistedExterior κ μ n := fun i x =>
    ⟨κ i (rimTube s (x.2 * Circle.exp (n i * L x.1), x.1)), h.rimTube_mem_twistedExterior n i _⟩
  -- the solid tori are the closed tubes about the circles
  have hg : ∀ i a (z : closedBall (0 : ℂ) 1),
      (g i (z, a * (Circle.exp (n i * L z))⁻¹) : N) = κ i (rimTube s (a, z)) := fun i a z => by
    simp only [g, inv_mul_cancel_right]
  have ht : ∀ i u, (h.twistMap n (h.torus i.succ u) : N) =
      κ i (rimTube s (u.2 * rimTurn s u.1 ^ n i, u.1)) := fun i u => h.twist_rimTube n i u.2 u.1
  have himg : ∀ i, h.twistMap n '' range (h.torus i.succ) =
      {y : twistedExterior κ μ n | ∃ b u : Circle, κ i (rimTube s (b, u)) = y} := fun i => by
    ext y
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨_, _, (ht i u).symm⟩
    · rintro ⟨b, u, e⟩
      refine ⟨_, ⟨(u, b * (rimTurn s u ^ n i)⁻¹), rfl⟩, Subtype.ext ((ht i _).trans ?_)⟩
      simpa using e
  refine ⟨g, ?_, fun i => ?_, fun i k hik => ?_, ?_, fun i => ?_, fun i => ?_, fun i u => ?_⟩
  · refine Continuous.isClosedEmbedding (Continuous.subtype_mk ?_ _) fun x y e =>
      Subtype.ext (h.isTwistSites.injective_twist n (congrArg Subtype.val e))
    refine continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (g := twist κ n)
      (f := Subtype.val) ?_ continuous_subtype_val.continuousAt
    exact (h.isTwistSites.contMDiffAt_twist n
      (notMem_twistCircles_of_mem_twistExterior x.2)).continuousAt
  · refine Continuous.isClosedEmbedding (Continuous.subtype_mk ?_ _) fun x y e => ?_
    · exact (h.isTwistSites.isLocalDiffeomorph i).contMDiff.continuous.comp
        ((continuous_rimTube h.nonneg).comp (by fun_prop))
    · have e' := (hinj (congrArg Subtype.val e)).2
      have h1 : x.1 = y.1 := Subtype.ext (congrArg Prod.snd e')
      refine Prod.ext h1 ?_
      have h2 := congrArg Prod.fst e'
      simpa [h1] using h2
  · refine disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, e⟩
    exact hik (hinj (congrArg Subtype.val e)).1.symm
  · refine eq_univ_of_forall fun x => ?_
    by_cases hx : ∃ i, ∃ q : Circle × ℂ, ‖q.2‖ ≤ 1 ∧ κ i (rimTube s q) = x
    · obtain ⟨i, q, hq, e⟩ := hx
      exact .inr (mem_iUnion.2 ⟨i, _,
        Subtype.ext ((hg i q.1 ⟨q.2, mem_closedBall_zero_iff.2 hq⟩).trans e)⟩)
    · have hb : twist κ n (twist κ (-n) x) = x := by
        simpa using h.isTwistSites.twist_neg_twist (-n) x
      refine .inl ⟨⟨twist κ (-n) x, ?_⟩, Subtype.ext hb⟩
      rintro ⟨⟨i, q⟩, hq, e⟩
      revert e
      refine Fin.cases (fun e => x.2 ⟨(0, q), hq, ?_⟩) (fun i e =>
        hx ⟨i, (q.1 * rimTurn s q.2 ^ n i, q.2), le_of_lt hq, ?_⟩) i
      · exact (congrArg (twist κ n) e).trans hb
      · exact (h.twist_rimTube n i q.1 q.2).symm.trans ((congrArg (twist κ n) e).trans hb)
  · rw [himg]
    ext y
    constructor
    · rintro ⟨⟨x, rfl⟩, ⟨⟨z, v⟩, e⟩⟩
      have e' : κ i (rimTube s (v * Circle.exp (n i * L z), z)) = twist κ n x :=
        congrArg Subtype.val e
      have hx : twistTubes κ μ s (i.succ, (_, (z : ℂ))) = x :=
        (h.twist_rimTube (-n) i _ _).symm.trans
          ((congrArg (twist κ (-n)) e').trans (h.isTwistSites.twist_neg_twist n x))
      have hz : ‖(z : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 z.2)
        (not_lt.1 fun hz => x.2 ⟨_, hz, hx⟩)
      exact ⟨_, ⟨z, mem_sphere_zero_iff_norm.2 hz⟩, e'⟩
    · rintro ⟨b, u, e⟩
      refine ⟨?_, ⟨_, Subtype.ext ((hg i b (SolidTorusExtension.circleToDisc u)).trans e)⟩⟩
      exact image_subset_range _ _ ((himg i).symm.subset ⟨b, u, e⟩)
  · rw [himg]
    ext y
    constructor
    · rintro ⟨⟨z, v⟩, hz, rfl⟩
      exact ⟨_, ⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩
    · rintro ⟨b, u, e⟩
      exact ⟨_, u.norm_coe, Subtype.ext ((hg i b (SolidTorusExtension.circleToDisc u)).trans e)⟩
  · refine Subtype.ext (Eq.trans ?_ (ht i (u, u ^ n i)).symm)
    have hLu : L (SolidTorusExtension.circleToDisc u) = l u := congrFun hL u
    show κ i (rimTube s (1 * Circle.exp (n i * L (SolidTorusExtension.circleToDisc u)), u)) = _
    rw [hLu, one_mul, Circle.exp_intCast_mul, hl, mul_zpow]

/-- **The exterior of a twisted knot is a Dehn filling** of the exterior of the knot and the circles
of the sites: the torus about the `i`-th circle is filled along the curve that runs once about the
circle and `n i` times along it. -/
theorem isDehnFilling [SecondCountableTopology N] (n : Fin r → ℤ) :
    Manifold3.IsDehnFilling (twistExterior κ μ s) (fun i : Fin r => range (h.torus i.succ))
      (fun i u => h.torus i.succ (u, u ^ n i)) (twistedExterior κ μ n) := by
  obtain ⟨g, hg⟩ := h.isDehnFillingGluing n
  exact hg.isDehnFilling_of_subset_boundary h.isTopologicalManifold fun i =>
    (subset_iUnion (fun i => range (h.torus i)) i.succ).trans h.iUnion_range_torus.subset

end IsTwistTubes

end FurtherProofs.HaydenSundberg

end
