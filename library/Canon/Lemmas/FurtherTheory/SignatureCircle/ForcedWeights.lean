/-
The axioms force the signature weights of the cells of a balanced pseudomonoid bounded by balls.
-/
import Canon.Lemmas.BordismPresentation.Signature.Model.BallTrees
import Canon.Lemmas.BordismPresentation.Signature.Model.BallSplit
import Canon.Lemmas.BordismPresentation.Signature.Model.IdempotentWeight
import Canon.Lemmas.BordismPresentation.Signature.ShiftExact.Congruence
import Canon.Lemmas.FurtherTheory.SignatureCircle.TotalSignature

/-!
# Forced weights

A balanced pseudomonoid of a componentwise-signature bordism bicategory whose object is bounded by
a disc and whose multiplication and unit are bounded by balls has no choice of signature weights:
the laws force that of its associator, its braiding and its twist to be zero, and the two unitors
to have one signature, which an automorphism of the unit changes.

## Main results

* `FurtherTheory.SignatureCircle.preconnectedSpace_bounding`: connected bounding 4-manifolds.
* `FurtherTheory.SignatureCircle.hasZeroSignature_of_isBallBounded`: the forced weights.
-/

open Set TopologicalSpace CategoryTheory Bicategory Bordism BordismB BordismB.CSig
open BordismPresentation.Signature
open Bordism.ComponentwiseSignatureBordismBicategory.IsCirclePseudomonoid
open scoped CategoryTheory.Prod Manifold

noncomputable section

namespace FurtherTheory.SignatureCircle

/-- The bounding 4-manifold of a representative between connected ends whose bordism is reached is
connected. -/
theorem preconnectedSpace_bounding {A B : CSig.Obj} {f g : CSig.Hom A B}
    [PreconnectedSpace f.bounding.carrier] [PreconnectedSpace g.bounding.carrier]
    [Nonempty A.bounding.carrier] (x : TwoHom f g) (hr : IsReached x.bordism) :
    PreconnectedSpace x.bounding.carrier := by
  obtain ⟨hsrc, htgt, -, -⟩ := x.incl_faces
  obtain ⟨⟨cS, cIn, cX, -, cT⟩, -⟩ := x.continuous_incl_and_cover
  obtain ⟨a⟩ := ‹Nonempty A.bounding.carrier›
  set w₀ := x.inclSource (f.boundaryIncl (f.inclIn a))
  have hS : ∀ w, x.inclSource w ∈ connectedComponent w₀ := fun w =>
    (isPreconnected_range cS).subset_connectedComponent (mem_range_self _) (mem_range_self _)
  have hT : ∀ w, x.inclTarget w ∈ connectedComponent w₀ := fun w => by
    have hl : IsPreconnected (range fun u : Icc (0 : ℝ) 1 => x.inclIn (u, a)) :=
      isPreconnected_range (cIn.comp (Continuous.prodMk_left _))
    exact mem_connectedComponent_trans
      ((isPreconnected_range cT).subset_connectedComponent
        (mem_range_self (g.boundaryIncl (g.inclIn a))) (mem_range_self w))
      (hl.subset_connectedComponent ⟨_, (x.isClosedUp.faces.1.1 a).symm⟩
        ⟨_, (x.isClosedUp.faces.2.1.1 a).symm⟩)
  have hX : ∀ p, x.inclBordism p ∈ connectedComponent w₀ := fun p => by
    obtain ⟨q, hq, hqp⟩ := (TwoBordism.isReached_iff _).1 hr p
    have h : x.inclBordism q ∈ connectedComponent w₀ := by
      rcases hq with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · exact (hsrc s).symm ▸ hS _
      · exact (htgt s).symm ▸ hT _
    have h' : x.inclBordism q ∈ connectedComponent (x.inclBordism p) :=
      cX.image_connectedComponent_subset p ⟨q, hqp, rfl⟩
    rw [connectedComponent_eq h, ← connectedComponent_eq h']
    exact mem_connectedComponent
  refine ⟨isPreconnected_of_forall (x.boundaryIncl w₀) fun w _ =>
    ⟨connectedComponent w, subset_univ _, ?_, mem_connectedComponent,
      isPreconnected_connectedComponent⟩⟩
  obtain ⟨p, hp⟩ := x.exists_boundaryIncl_inclBordism_mem w
  have h : x.boundaryIncl (x.inclBordism p) ∈ connectedComponent (x.boundaryIncl w₀) :=
    mem_connectedComponent_map
      (x.bounding.isLocalDiffeomorph_collar.contMDiff.continuous.comp (by fun_prop)) (hX p)
  rw [connectedComponent_eq hp, ← connectedComponent_eq h]
  exact mem_connectedComponent

variable {B : ComponentwiseSignatureBordismBicategory} {a b : B.toSymMonBicat.carrier}

/-- An invertible 2-cell of signature zero between connected ends has signature weight zero. -/
theorem HasTotalSignature.hasZeroSignature {f g : a ⟶ b} {e : f ≅ g}
    [PreconnectedSpace (B.hom f).bounding.carrier] [PreconnectedSpace (B.hom g).bounding.carrier]
    [Nonempty (B.obj a).bounding.carrier] (h : HasTotalSignature (B := B) e.hom 0) :
    (B.hom₂ e.hom).HasZeroSignature := by
  obtain ⟨-, x, hx, hs⟩ := h
  have := preconnectedSpace_bounding x (isReached_of_isIso e.hom x.bordism (by rw [← hx]; rfl))
  refine ⟨x, hx, fun U hU => ?_⟩
  rcases isClopen_iff.1 (⟨hU, U.2⟩ : IsClopen (U : Set x.bounding.carrier)) with h | h
  · obtain rfl : U = ⊥ := Opens.ext h
    obtain ⟨t, ht⟩ := x.bounding.exists_isSignature_restrictOpens finrank_closedModel ⊥ hU
    have h2 := x.bounding.isSignature_add hU hU (by simp) (T := ⊥) (by simp) ht ht
    have h3 : t + t = t := x.bounding.isSignature_restrictOpens_unique ⊥ hU h2 ht
    obtain rfl : t = 0 := by omega
    exact ht
  · obtain rfl : U = ⊤ := Opens.ext h
    exact hs

variable {P : BalancedPseudomonoid B.toSymMonBicat}

/-- **The weights are forced.**  In a balanced pseudomonoid on a disc, with a multiplication and a
unit bounded by balls, the associator, the braiding and the twist have signature weight zero, and
the two unitors have it together. -/
theorem hasZeroSignature_of_isBallBounded (hd : IsDiscBounded (B.obj P.carrier))
    (hm : IsBallBounded (B.hom P.mul)) (hu : IsBallBounded (B.hom P.one)) :
    (B.hom₂ P.assoc.hom).HasZeroSignature ∧ (B.hom₂ P.braid.hom).HasZeroSignature ∧
      (B.hom₂ P.twist.hom).HasZeroSignature ∧
      ((B.hom₂ P.leftUnit.hom).HasZeroSignature ↔ (B.hom₂ P.rightUnit.hom).HasZeroSignature) := by
  have := tietzeExtension_of_isDiscBounded hd
  have := tietzeExtension_of_isBallBounded hm
  have := tietzeExtension_of_isBallBounded hu
  have := tietzeExtension_hom_id hd
  have := tietzeExtension_hom_tensor_comp P.mul (𝟙 P.carrier) P.mul
  have := tietzeExtension_hom_tensor_comp (𝟙 P.carrier) P.mul P.mul
  have := tietzeExtension_hom_tensor_comp P.one (𝟙 P.carrier) P.mul
  have := tietzeExtension_hom_tensor_comp (𝟙 P.carrier) P.one P.mul
  have := tietzeExtension_hom_assocApp_comp
    (B.toSymMonBicat.monoidal.tensorHom (𝟙 P.carrier) P.mul ≫ P.mul)
  have := tietzeExtension_hom_bApp_comp (a := P.carrier) (b := P.carrier) P.mul
  have := tietzeExtension_hom_lApp (M := B) (a := P.carrier)
  have := tietzeExtension_hom_rApp (M := B) (a := P.carrier)
  have key : ∀ {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b} (e : f ≅ g)
      [TietzeExtension.{0, 0} (B.hom g).bounding.carrier],
      ∃ n, HasTotalSignature (B := B) e.hom n := fun e => by
    obtain ⟨x, hx⟩ := Quot.exists_rep (B.hom₂ e.hom)
    obtain ⟨n, hn⟩ :=
      x.bounding.exists_isSignature_restrictOpens finrank_closedModel ⊤ isClosed_univ
    exact ⟨n, isTargetGoodCell_of_tietzeExtension e.hom, x, hx, hn⟩
  obtain ⟨a, ha⟩ := key P.assoc
  obtain ⟨l, hl⟩ := key P.leftUnit
  obtain ⟨r, hr⟩ := key P.rightUnit
  obtain ⟨b, hb⟩ := key P.braid
  obtain ⟨t, ht⟩ := key P.twist
  obtain ⟨rfl, rfl, rfl, rfl⟩ := (isWeighting B).eq_zero P ha hl hr hb ht
  have hA := nonempty_of_tietzeExtension (B.obj P.carrier).bounding.carrier
  have hl' : ∀ {x y : B.toSymMonBicat.carrier} [Nonempty (B.obj x).bounding.carrier],
      Nonempty (B.obj (B.toSymMonBicat.monoidal.tensorObj x y)).bounding.carrier :=
    fun {x y} _ => ‹Nonempty (B.obj x).bounding.carrier›.map (B.boundSumInl x y)
  have hr' : ∀ {x y : B.toSymMonBicat.carrier} [Nonempty (B.obj y).bounding.carrier],
      Nonempty (B.obj (B.toSymMonBicat.monoidal.tensorObj x y)).bounding.carrier :=
    fun {x y} _ => ‹Nonempty (B.obj y).bounding.carrier›.map (B.boundSumInr x y)
  have zero : ∀ {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b} (e : f ≅ g)
      [TietzeExtension.{0, 0} (B.hom f).bounding.carrier]
      [TietzeExtension.{0, 0} (B.hom g).bounding.carrier] [Nonempty (B.obj a).bounding.carrier],
      HasTotalSignature (B := B) e.hom 0 → (B.hom₂ e.hom).HasZeroSignature :=
    fun {_ _ f g} e _ _ _ h =>
    have := preconnectedSpace_of_tietzeExtension (B.hom f).bounding.carrier
    have := preconnectedSpace_of_tietzeExtension (B.hom g).bounding.carrier
    h.hasZeroSignature
  have hAA : Nonempty (B.obj (B.toSymMonBicat.monoidal.tensorObj P.carrier
    P.carrier)).bounding.carrier := hl'
  have : Nonempty (B.obj (B.toSymMonBicat.monoidal.tensorObj (B.toSymMonBicat.monoidal.tensorObj
    P.carrier P.carrier) P.carrier)).bounding.carrier := hl'
  have : Nonempty (B.obj (B.toSymMonBicat.monoidal.tensorObj
    B.toSymMonBicat.monoidal.tensorUnit.unit P.carrier)).bounding.carrier := hr'
  have : Nonempty (B.obj (B.toSymMonBicat.monoidal.tensorObj P.carrier
    B.toSymMonBicat.monoidal.tensorUnit.unit)).bounding.carrier := hl'
  refine ⟨zero _ ha, zero _ hb, zero _ ht, fun h => ?_, fun h => ?_⟩
  · exact zero _ (hl.unique (.of_hasZeroSignature h hl.1) ▸ hr)
  · exact zero _ (hr.unique (.of_hasZeroSignature h hr.1) ▸ hl)

end FurtherTheory.SignatureCircle
