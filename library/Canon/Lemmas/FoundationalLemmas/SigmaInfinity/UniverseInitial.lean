import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.UniverseExtension
import Canon.Lemmas.InfinityCat.DiagramPointsUnion
import Canon.Lemmas.SSet.UliftUniverse
import Canon.InfinityCat.StronglyInitial

/-!
# Strongly initial diagrams of members

Over the universe of left families, the diagrams of shape `K` in members of families form a left
fibration.  For the shape of a space, the diagram of its own members is a strongly initial vertex
of it: this is what makes the space a colimit of its points.

## Main definitions and results

* `FoundationalLemmas.SigmaInfinity.universalPowers`: the diagrams of members.
* `FoundationalLemmas.SigmaInfinity.isStronglyInitial_pointOfFamily`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat InfinityCat.LeftStraighten Family

noncomputable section

namespace FoundationalLemmas.SigmaInfinity

/-- The tautological family over the universe of left families. -/
abbrev spaceFamily : Family.{u + 1} leftUniverse.{u} :=
  universalFamily.{u} IsLeft.property

/-- The diagrams of shape `K` in members of families, over the universe of left families. -/
abbrev universalPowers (K : SSet.{u + 1}) : Over leftUniverse.{u} :=
  diagramPoints (snd K leftUniverse.{u}) (Over.mk spaceFamily.proj)

variable (E₀ : Family (Δ[0] : SSet.{u})) (hE₀ : E₀.IsLeft)

/-- A left family over the point, as a map into the universe. -/
def familyVertex : (Δ[0] : SSet.{u + 1}) ⟶ leftUniverse.{u} :=
  (uliftStdSimplexIso ⦋0⦌).inv ≫
    classify IsLeft.property E₀ ((onSimplices_isLeft_iff E₀).2 hE₀)

/-- The diagram of its own members of a left family over the point. -/
def pointOfFamily :
    (Δ[0] : SSet.{u + 1}) ⟶
      (universalPowers (SSet.uliftFunctor.{u + 1, u}.obj E₀.total)).left :=
  diagramPointsLift (fst _ _ ≫ familyToUniversal IsLeft.property E₀
      ((onSimplices_isLeft_iff E₀).2 hE₀))
    (familyVertex E₀ hE₀)
    (NatTrans.ext <| funext fun d => ConcreteCategory.hom_ext _ _ fun z => by
      have : Subsingleton ((Δ[0] : SSet.{u}).obj d) := stdSimplex.objEquiv.injective.subsingleton
      refine (familyToUniversal_app E₀
        ((onSimplices_isLeft_iff E₀).2 hE₀) z.1.down).1.trans ?_
      exact congrArg (fun o => (classify IsLeft.property E₀
        ((onSimplices_isLeft_iff E₀).2 hE₀)).app d ⟨o⟩) (Subsingleton.elim _ _))

variable {E₀ hE₀}

/-- The diagrams of the members of a family over the point. -/
theorem diagramPointsEval_pointOfFamily :
    diagramPointsEval (pointOfFamily E₀ hE₀) = fst _ _ ≫
      familyToUniversal IsLeft.property E₀ ((onSimplices_isLeft_iff E₀).2 hE₀) :=
  diagramPointsEval_lift _ _ _

variable (E₀ hE₀) in
/-- **The diagram of the members of a space is strongly initial.** -/
theorem isStronglyInitial_pointOfFamily :
    IsStronglyInitial (SSet.yonedaEquiv (pointOfFamily E₀ hE₀)) := by
  intro m σ hσ
  have hX : SSet.leftFibrations (stdSimplex.isTerminalObj₀.from E₀.total) := by
    have e : E₀.proj = stdSimplex.isTerminalObj₀.from E₀.total :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← e]
    exact hE₀
  let X := E₀.total
  let c : (Δ[0] : SSet.{u + 1}) ⟶ (∂Δ[m + 1] : SSet.{u + 1}) :=
    SSet.yonedaEquiv.symm (boundaryVertex m 0)
  have hc : c ≫ σ = pointOfFamily E₀ hE₀ :=
    SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      ((congrArg (σ.app _) (SSet.yonedaEquiv.apply_symm_apply _)).trans hσ))
  let b : (∂Δ[m + 1] : SSet.{u + 1}) ⟶ leftUniverse.{u} := σ ≫ (universalPowers _).hom
  let U : SSet.uliftFunctor.{u + 1, u}.obj X ⊗ (∂Δ[m + 1] : SSet.{u + 1}) ⟶
      spaceFamily.total :=
    diagramPointsEval σ
  have hU : ∀ {d} (z : (SSet.uliftFunctor.{u + 1, u}.obj X ⊗ (∂Δ[m + 1] :
      SSet.{u + 1})).obj d),
      (U.app d z).1 = b.app d z.2 := fun {d} z =>
    congrArg (fun φ : _ ⟶ leftUniverse.{u} => φ.app d z) (diagramPointsEval_comp σ)
  have hU₀ : (_ ◁ c) ≫ U = fst _ _ ≫
      familyToUniversal IsLeft.property E₀ ((onSimplices_isLeft_iff E₀).2 hE₀) := by
    rw [diagramPointsEval_naturality, hc, diagramPointsEval_pointOfFamily]
  have hb₀ : c ≫ b = familyVertex E₀ hE₀ := by
    rw [← Category.assoc, hc]
    exact diagramPointsLift_hom _ _ _
  let F : SSet.uliftFunctor.{u + 1, u}.obj (∂Δ[m + 1] : SSet.{u}) ⟶ leftUniverse.{u} :=
    (uliftBoundaryIso (m + 1)).hom ≫ b
  let l : SSet.uliftFunctor.{u + 1, u}.obj (X ⊗ (∂Δ[m + 1] : SSet.{u})) ⟶
      spaceFamily.total :=
    (Ulift.tensorIso X _).hom ≫ (_ ◁ (uliftBoundaryIso (m + 1)).hom) ≫ U
  obtain ⟨s, hs, hsl⟩ := exists_lift_classified (F := F) (snd X _) l
    (NatTrans.ext <| funext fun d => ConcreteCategory.hom_ext _ _ fun z => hU _)
  have hsl' : ∀ {d} (z : (X ⊗ (∂Δ[m + 1] : SSet.{u})).obj d),
      (toUniversal F).app d ⟨s.app d z⟩ = l.app d ⟨z⟩ := fun {d} z =>
    congrArg (fun φ : SSet.uliftFunctor.{u + 1, u}.obj (X ⊗ (∂Δ[m + 1] : SSet.{u})) ⟶
      spaceFamily.total => φ.app d ⟨z⟩) hsl
  have hE : (classified F).IsLeft := (isLeft_iff_forall_simplex _).2 (classified_property F)
  obtain ⟨E₁, hE₁, hE₁F, ζ, hζ, hζs⟩ :=
    exists_family_extension hX (classified F) hE s hs
    fun {d} t ht => by
    have : Subsingleton ((Δ[0] : SSet.{u}).obj d) := stdSimplex.objEquiv.injective.subsingleton
    let o : (Δ[0] : SSet.{u + 1}).obj d := stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
    have hco : (uliftBoundaryIso (m + 1)).hom.app d ⟨t.1⟩ = c.app d o :=
      Subtype.ext (out.stdSimplex_ext fun j => by
        have h := congrArg (fun y : (Δ[m + 1] : SSet.{u}).obj d => stdSimplex.asOrderHom y j) ht
        exact h)
    let k : (Δ[0] : SSet.{u}).obj d := ((uliftStdSimplexIso ⦋0⦌).inv.app d o).down
    have hv : ((toUniversal F).app d ⟨t⟩).1 = (classify IsLeft.property E₀
        ((onSimplices_isLeft_iff E₀).2 hE₀)).app d ⟨k⟩ :=
      (congrArg (b.app d) hco).trans
        (congrArg (fun φ : _ ⟶ leftUniverse.{u} => φ.app d o) hb₀)
    obtain ⟨x, hx, hu⟩ := existsUnique_familyToUniversal E₀
      ((onSimplices_isLeft_iff E₀).2 hE₀) k _ hv
    have hsx : ∀ (x : X.obj d) h, (toUniversal F).app d
        ⟨s.app d (x, ⟨stdSimplex.const (m + 1) 0 d, h⟩)⟩ =
          (familyToUniversal IsLeft.property E₀
            ((onSimplices_isLeft_iff E₀).2 hE₀)).app d ⟨x⟩ := fun x h => by
      refine (hsl' _).trans ?_
      refine (congrArg (U.app d) (Prod.ext rfl ?_)).trans
        (congrArg (fun φ : _ ⟶ spaceFamily.total => φ.app d (⟨x⟩, o)) hU₀)
      exact Subtype.ext (out.stdSimplex_ext fun j => rfl)
    refine ⟨⟨k, x⟩, fun h => ?_, fun x' hx' => ?_⟩
    · refine Sigma.ext ?_ (universalFamily_total_eq_iff.1 ((hsx _ h).trans hx)).2
      refine (congrArg (fun φ : _ ⟶ (∂Δ[m + 1] : SSet.{u}) =>
        φ.app d ((⟨k, x⟩ : X.obj d), ⟨_, h⟩)) hs).trans ?_
      exact Subtype.ext ht.symm
    · obtain ⟨k', x''⟩ := x'
      obtain rfl : k' = k := Subsingleton.elim _ _
      refine congrArg (Sigma.mk _) (hu x'' ?_)
      refine (hsx _ (ht ▸ t.1.2)).symm.trans ?_
      exact congrArg (fun t => (toUniversal F).app d ⟨t⟩) (hx' _)
  let G : (Δ[m + 1] : SSet.{u + 1}) ⟶ leftUniverse.{u} :=
    (uliftStdSimplexIso ⦋m + 1⦌).inv ≫
      classify IsLeft.property E₁ ((onSimplices_isLeft_iff E₁).2 hE₁)
  have hG : (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u + 1}).Subcomplex).ι ≫ G = b := by
    rw [← cancel_epi (uliftBoundaryIso (m + 1)).hom]
    refine (congrArg (fun φ => φ ≫ classify IsLeft.property E₁
      ((onSimplices_isLeft_iff E₁).2 hE₁)) (rfl :
      _ = SSet.uliftFunctor.{u + 1, u}.map
        (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).ι)).trans
        ((classify_pull _ _ _).trans (classify_eq _ hE₁F))
  let U₁ : SSet.uliftFunctor.{u + 1, u}.obj X ⊗ (Δ[m + 1] : SSet.{u + 1}) ⟶
      spaceFamily.total :=
    (_ ◁ (uliftStdSimplexIso ⦋m + 1⦌).inv) ≫ (Ulift.tensorIso X _).inv ≫
      SSet.uliftFunctor.{u + 1, u}.map ζ ≫ familyToUniversal IsLeft.property E₁
        ((onSimplices_isLeft_iff E₁).2 hE₁)
  have hU₁ : U₁ ≫ spaceFamily.proj = (_ ◁ G) ≫ snd _ _ := by
    refine NatTrans.ext <| funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
    refine (familyToUniversal_app E₁
      ((onSimplices_isLeft_iff E₁).2 hE₁) _).1.trans ?_
    exact congrArg (fun y => (classify IsLeft.property E₁
      ((onSimplices_isLeft_iff E₁).2 hE₁)).app d ⟨y⟩)
      (congrArg (fun φ : X ⊗ Δ[m + 1] ⟶ Δ[m + 1] =>
        φ.app d (z.1.down, ((uliftStdSimplexIso ⦋m + 1⦌).inv.app d z.2).down)) hζ)
  refine ⟨diagramPointsLift U₁ G hU₁, diagramPoints_hom_ext ?_ ?_⟩
  · rw [← diagramPointsEval_naturality, diagramPointsEval_lift]
    refine NatTrans.ext <| funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨x⟩, y⟩ => ?_
    let y₀ := ((uliftBoundaryIso (m + 1)).inv.app d y).down
    refine universalFamily_total_eq_iff.2 ⟨?_, ?_⟩
    · exact ((congrArg (fun φ : _ ⟶ leftUniverse.{u} => φ.app d (⟨x⟩, y.1)) hU₁).trans
        (congrArg (fun φ : _ ⟶ leftUniverse.{u} => φ.app d y) hG)).trans (hU (⟨x⟩, y)).symm
    · refine ((familyToUniversal_app E₁
      ((onSimplices_isLeft_iff E₁).2 hE₁) _).2.trans (hζs (x, y₀))).trans ?_
      exact (universalFamily_total_eq_iff.1 (hsl' (x, y₀))).2
  · rw [Category.assoc, diagramPointsLift_hom]
    exact hG

end FoundationalLemmas.SigmaInfinity
