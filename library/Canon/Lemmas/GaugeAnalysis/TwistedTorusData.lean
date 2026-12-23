/-
Flat twisted data on the three-torus: the dual of a torus identifies two generators.
-/
import Canon.Lemmas.GaugeAnalysis.TwistedTorusLink
import Canon.Lemmas.GaugeAnalysis.TwistedTorusDual
import Canon.Lemmas.GaugeAnalysis.TwistedUntwisted
import Canon.Lemmas.GaugeAnalysis.TwistedOrientedPoint.Free
import Canon.Lemmas.GaugeAnalysis.TwistedAtlas

/-!
# The twisted chains of the flat three-torus

For flat data without perturbation on the twisted three-torus, assumed good and free, the two
marked flat connections are one generator up to sign for the dual of the torus across the third
circle, and independent for the trivial group.  So if these connections are all and no trajectory
has index one, the twisted homology is cyclic and the untwisted one is not.

## Main results

* `GaugeAnalysis.TwistedTorus.chain_twistedTorus`: the identification of the two generators.
* `GaugeAnalysis.TwistedTorus.homology_twistedTorus`: the homologies.
-/

open scoped Manifold ContDiff Topology
open Set
open InstantonWeb InstantonWeb.FlatModel
open SingularInstanton (Border relSign)
open FarTopology.Excision
open InstantonFloer.Admissible.TorusModel (Torus atlas metric)

noncomputable section

namespace GaugeAnalysis.TwistedTorus

/-- The unit field along the circle. -/
def axisUp : OrbifoldField metric where
  toFun _ _ := EuclideanSpace.single 2 1
  contDiffOn_toFun _ := contDiffOn_const
  unit _ x _ := by simp [metric, Matrix.one_apply]
  fderiv_lift i j U ψ hl r hr := by
    have h := InstantonFloer.Admissible.TorusModel.jacobian_lift hl hr
    ext a
    simpa [jacobian, Matrix.one_apply, eq_comm] using congrFun (congrFun h a) 2

variable {φ : AddSubgroup (signClasses Torus)}

/-- The flat data of the twisted three-torus, given that they are good and free. -/
abbrev torusTwisted (hgood : IsGoodUpTo metric ([] : Perturbation atlas univ dualCircle) 2)
    (hfree : ActsFreely φ metric ([] : Perturbation atlas univ dualCircle)) :
    TwistedFloerData twistedTorusLink φ where
  bifold := ⟨atlas, fun i x _ => frameSign_chart i x,
    GaugeAnalysis.isOriented_of_isPositiveAtlas fun i x _ => frameSign_chart i x⟩
  isConvex _ := convex_ball _ _
  metric := metric
  invariantPerturbation := ⟨[], fun _ _ _ _ => by simp [Perturbation.eval]⟩
  isGood := hgood
  actsFreely := hfree
  field := axisUp

/-- Freeness of a larger group gives that of the trivial one. -/
theorem actsFreely_bot (h : ActsFreely φ metric ([] : Perturbation atlas univ dualCircle)) :
    ActsFreely (⊥ : AddSubgroup (signClasses Torus)) metric
      ([] : Perturbation atlas univ dualCircle) := fun c τ hc hτ =>
  h c τ hc (GaugeAnalysis.isTwistedIso_of_le (X := twistedTorusLink) bot_le hτ)

/-- The same data for the trivial group. -/
abbrev torusUntwisted (hgood : IsGoodUpTo metric ([] : Perturbation atlas univ dualCircle) 2)
    (hfree : ActsFreely φ metric ([] : Perturbation atlas univ dualCircle)) :
    TwistedFloerData twistedTorusLink ⊥ :=
  torusTwisted hgood (actsFreely_bot hfree)

variable {hgood : IsGoodUpTo metric ([] : Perturbation atlas univ dualCircle) 2}

/-- On the twisted three-torus the dual of a torus makes the two flat connections one generator up
to sign, and without it they are two: neither generator is a multiple of the other. -/
theorem chain_twistedTorus
    (hfree : ActsFreely (dualClasses thirdTorus) metric ([] : Perturbation atlas univ dualCircle)) :
    (∀ p q : (torusTwisted hgood hfree).OrientedPoint, p.connection = circleConnection →
      q.connection = flippedConnection →
        ∃ ε : ℤ, IsUnit ε ∧ SignedQuotient.point TwistedFloerData.SamePoint p =
          ε • SignedQuotient.point TwistedFloerData.SamePoint q) ∧
      ∀ p q : (torusUntwisted hgood hfree).OrientedPoint, p.connection = circleConnection →
        q.connection = flippedConnection → ∀ k : ℤ,
          SignedQuotient.point TwistedFloerData.SamePoint p ≠
            k • SignedQuotient.point TwistedFloerData.SamePoint q := by
  refine ⟨fun p q hp hq => ?_, fun p q hp hq k h => ?_⟩
  · have hτ : IsTwistedIso (dualClasses thirdTorus) p.connection q.connection fun _ _ => 1 := by
      rw [hp, hq]; exact GaugeAnalysis.TwistedTorus.isTwistedIso_flipped
    have hu := (GaugeAnalysis.TwistedOrientation.isUnit_relSign_transport_nil axisUp hτ p.isFraming
      p.isFraming q.isFraming q.isFraming).1
    exact ⟨_, hu, SignedQuotient.point_eq_zsmul (R := TwistedFloerData.SamePoint)
      ⟨_, hτ, rfl⟩ hu⟩
  · obtain ⟨τ, hτ⟩ := GaugeAnalysis.exists_isIso_of_zsmul h
    rw [hp, hq] at hτ
    exact GaugeAnalysis.TwistedTorus.flippedConnection_not_isIso τ hτ

/-- For the trivial group a chain of identifications is an isomorphism. -/
theorem eqvGen_isIso
    {hfree₀ : ActsFreely (⊥ : AddSubgroup (signClasses Torus)) metric
      ([] : Perturbation atlas univ dualCircle)}
    {c c' : (torusTwisted hgood hfree₀).CriticalPoint}
    (h : Relation.EqvGen (fun c c' : (torusTwisted hgood hfree₀).CriticalPoint =>
      ∃ τ, IsTwistedIso ⊥ c.1 c'.1 τ) c c') : ∃ τ, c.1.IsIso c'.1 τ := by
  induction h with
  | rel x y hxy =>
    obtain ⟨τ, h1, h2, s, hs, h3⟩ := hxy
    rw [AddSubgroup.mem_bot] at hs
    subst hs
    have hR : IsOpen ((univ : Set Torus) \ (∅ ∪ dualCircle)) := by
      rw [empty_union]; exact isOpen_univ.sdiff isClosed_dualCircle
    exact ⟨τ, h1, h2, (h3 _ hR subset_rfl).2 fun _ _ _ => rfl⟩
  | refl x => exact ⟨_, GaugeAnalysis.BifoldConnection.isIso_refl x.1⟩
  | symm x y _ ih =>
    obtain ⟨τ, hτ⟩ := ih
    exact ⟨_, GaugeAnalysis.BifoldConnection.isIso_symm hτ⟩
  | trans x y z _ _ ih ih' =>
    obtain ⟨τ, hτ⟩ := ih
    obtain ⟨τ', hτ'⟩ := ih'
    exact ⟨_, GaugeAnalysis.BifoldConnection.isIso_trans hτ hτ'⟩

/-- With no trajectory of index one and one class of connections the twisted torus has a cyclic
non-zero homology for the dual of a torus, and for the trivial group a homology that is not
cyclic. -/
theorem homology_twistedTorus
    (hfree : ActsFreely (dualClasses thirdTorus) metric ([] : Perturbation atlas univ dualCircle))
    (hone : ∀ c : (torusTwisted hgood hfree).CriticalPoint,
      ∃ τ, IsTwistedIso (dualClasses thirdTorus) c.1 circleConnection τ)
    (p : (torusTwisted hgood hfree).OrientedPoint) (hp : p.connection = circleConnection)
    (p₀ q₀ : (torusUntwisted hgood hfree).OrientedPoint)
    (hp₀ : p₀.connection = circleConnection)
    (hq₀ : q₀.connection = flippedConnection)
    (hnone : ∀ r O s σ, ¬ TwistedFloerData.IsIncidence (a := torusTwisted hgood hfree) r O s σ)
    (hnone₀ : ∀ r O s σ,
      ¬ TwistedFloerData.IsIncidence (a := torusTwisted hgood (actsFreely_bot hfree)) r O s σ) :
    (IsAddCyclic (torusTwisted hgood hfree).homology ∧
      Nontrivial (torusTwisted hgood hfree).homology) ∧
      ¬ IsAddCyclic (torusUntwisted hgood hfree).homology := by
  obtain ⟨e⟩ := GaugeAnalysis.nonempty_twistedHomology_equiv_chain _ hnone
  obtain ⟨e₀⟩ := GaugeAnalysis.nonempty_twistedHomology_equiv_chain _ hnone₀
  refine ⟨?_, fun hc => ?_⟩
  · have hgen : ∀ z : (torusTwisted hgood hfree).Chain,
        z ∈ AddSubgroup.zmultiples (SignedQuotient.point TwistedFloerData.SamePoint p) :=
      GaugeAnalysis.mem_of_forall_point_mem fun r => by
        obtain ⟨τ, hτ⟩ := hone r.point
        rw [← hp] at hτ
        have hu := (GaugeAnalysis.TwistedOrientation.isUnit_relSign_transport_nil axisUp hτ r.isFraming
          r.isFraming p.isFraming p.isFraming).1
        exact ⟨_, (SignedQuotient.point_eq_zsmul (R := TwistedFloerData.SamePoint)
          ⟨τ, hτ, rfl⟩ hu).symm⟩
    have hne := (GaugeAnalysis.point_ne_zero_and_zsmul p).1
    have : IsAddCyclic (torusTwisted hgood hfree).Chain := ⟨⟨_, hgen⟩⟩
    have : Nontrivial (torusTwisted hgood hfree).Chain := ⟨⟨_, 0, hne⟩⟩
    exact ⟨isAddCyclic_of_surjective e.symm e.symm.surjective, e.toEquiv.nontrivial⟩
  · have : IsAddCyclic (torusUntwisted hgood hfree).Chain :=
      isAddCyclic_of_surjective e₀ e₀.surjective
    obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := (torusUntwisted hgood hfree).Chain)
    obtain ⟨m, hm⟩ := hg (SignedQuotient.point TwistedFloerData.SamePoint p₀)
    obtain ⟨n, hn⟩ := hg (SignedQuotient.point TwistedFloerData.SamePoint q₀)
    obtain ⟨r, hr⟩ := GaugeAnalysis.exists_hom_chain_classes (torusUntwisted hgood hfree)
    have hne : Quotient.mk (GaugeAnalysis.classSetoid (torusUntwisted hgood hfree)) p₀.point ≠
        Quotient.mk _ q₀.point := fun h => by
      have h' := (Quotient.exact h : Relation.EqvGen
        (fun c c' : (torusUntwisted hgood hfree).CriticalPoint =>
          ∃ τ, IsTwistedIso ⊥ c.1 c'.1 τ) p₀.point q₀.point)
      obtain ⟨τ, hτ⟩ := eqvGen_isIso h'
      rw [show p₀.point.1 = circleConnection from hp₀,
        show q₀.point.1 = flippedConnection from hq₀] at hτ
      exact GaugeAnalysis.TwistedTorus.flippedConnection_not_isIso τ hτ
    simp only at hm hn
    have h1 := congrArg (fun z => r z) hm
    have h2 := congrArg (fun z => r z) hn
    simp only [map_zsmul, hr] at h1 h2
    have a1 := DFunLike.congr_fun h1 (Quotient.mk _ p₀.point)
    have a2 := DFunLike.congr_fun h1 (Quotient.mk _ q₀.point)
    have b2 := DFunLike.congr_fun h2 (Quotient.mk _ q₀.point)
    rw [Finsupp.single_eq_same, Finsupp.smul_apply] at a1 b2
    rw [Finsupp.single_eq_of_ne (Ne.symm hne), Finsupp.smul_apply] at a2
    rw [zsmul_eq_mul] at a1 a2 b2
    rcases mul_eq_zero.1 a2 with h0 | h0
    · rw [h0, zero_mul] at a1
      exact zero_ne_one a1
    · rw [h0, mul_zero] at b2
      exact zero_ne_one b2

end GaugeAnalysis.TwistedTorus

end
