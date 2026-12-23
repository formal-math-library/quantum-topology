import Canon.Lemmas.InfinityCat.FibreTransportsSurjective
import Canon.Lemmas.InfinityCat.Filtered.DiagramPointsColimit
import Canon.Lemmas.InfinityCat.ObjectPieces

/-!
# Colimits at the end of a family of squares, from edges

Let `ψ : L ⊗ B ⟶ S` be a family of squares, `W` a left fibration over `S` local along them and
`h` a filtered cocone in `B` that `W` takes to colimits at the apex and at the feet.  If every
point over an end is the end of edges over the two edges into it, `W` takes `h` to a colimit at
the end.

## Main result

* `SSet.Eventual.isWeakEquivalence_start_end_of_edges`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace SSet.Eventual

variable {S B K L : SSet.{u}} {ψ : L ⊗ B ⟶ S} {W : Over S} {h : K ⊗ Δ[1] ⟶ B}
  {D : nerve (AsSmall.{u, 0, 0} WalkingCospan) ⟶ L} {t : L _⦋0⦌} {x : B _⦋0⦌}

/-- Over a leg a diagram extends from the end when an edge over its edge ends there. -/
theorem exists_leg_extension [Quasicategory S] (hW : leftFibrations W.hom)
    {P : Set WalkingCospan} {z : WalkingCospan} (hz : z ∈ P) (hone : WalkingCospan.one ∈ P)
    (ha : ∀ q ∈ P, Nonempty (z ⟶ q)) (f : z ⟶ WalkingCospan.one) (b : B _⦋0⦌)
    (y : W.left _⦋0⦌) (p : (objectSubcomplex.{u} P : SSet.{u}) _⦋0⦌)
    (hp : p.1 = ComposableArrows.mk₀ (AsSmall.up.obj WalkingCospan.one))
    {y' : W.left _⦋0⦌} (δ : Edge y' y)
    (hδ : W.hom.app _ δ.edge =
      ψ.app _ (D.app _ (nerve.edgeMk (AsSmall.up.map f)).edge, B.σ 0 b)) :
    ∃ τ : (objectSubcomplex.{u} P : SSet.{u}) ⟶ W.left,
      τ ≫ W.hom = (objectSubcomplex P).ι ≫ D ≫ lift (𝟙 L) (SSet.const b) ≫ ψ ∧
        τ.app _ p = y := by
  obtain rfl : p = objectVertex hone := Subtype.ext hp
  have hw : leftAnodyne (SSet.const (objectVertex.{u} hz) :
      (Δ[0] : SSet.{u}) ⟶ (objectSubcomplex.{u} P : SSet.{u})) := by
    rw [← SSet.yonedaEquiv_symm_zero]
    exact leftAnodyne_objectSubcomplex hz ha
  refine hW.exists_extension_of_edge hw (objectEdge f hz hone) δ ?_
  rw [hδ]
  refine congrArg (fun c => ψ.app (op ⦋1⦌) (D.app _ (nerve.edgeMk (AsSmall.up.map f)).edge, c)) ?_
  exact congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => B.map g.op b) (Subsingleton.elim _ _)

variable [Quasicategory K] [Quasicategory S] [Mono D]

/-- **Colimits at the end of a family of squares**, from edges ending at every point there. -/
theorem isWeakEquivalence_start_end_of_edges (hW : leftFibrations W.hom)
    (ht : leftAnodyne (SSet.const t : (Δ[0] : SSet.{u}) ⟶ L))
    (hloc : ∀ b, Restricts (diagramAt ψ D b) W) (hx : ι₁ ≫ h = SSet.const x)
    (hK : ∀ (A : SSet.{u}) [A.Finite] (s : A ⟶ K), ∃ (v : K _⦋0⦌) (H : A ⊗ Δ[1] ⟶ K),
      ι₀ ≫ H = s ∧ ι₁ ≫ H = SSet.const v)
    (hedge : ∀ {z : WalkingCospan} (f : z ⟶ WalkingCospan.one) (b : B _⦋0⦌) (y : W.left _⦋0⦌),
      z ≠ WalkingCospan.one →
      W.hom.app _ y = ψ.app _ (D.app _ (cospanVertex WalkingCospan.one), b) →
      ∃ (y' : W.left _⦋0⦌) (δ : Edge y' y), W.hom.app _ δ.edge =
        ψ.app _ (D.app _ (nerve.edgeMk (AsSmall.up.map f)).edge, B.σ 0 b))
    (hapex :
      HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd W.hom
        (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h ≫ lift (SSet.const t) (𝟙 B) ≫ ψ)) ι₀))
    (hl :
      HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd W.hom
        (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h ≫
          lift (SSet.const (D.app _ (cospanVertex WalkingCospan.left))) (𝟙 B) ≫ ψ)) ι₀))
    (hr :
      HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd W.hom
        (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h ≫
          lift (SSet.const (D.app _ (cospanVertex WalkingCospan.right))) (𝟙 B) ≫ ψ)) ι₀)) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd W.hom
      (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h ≫
        lift (SSet.const (D.app _ (cospanVertex WalkingCospan.one))) (𝟙 B) ≫ ψ)) ι₀) := by
  refine isWeakEquivalence_start_end hW ht hloc hx hK (fun b y p hp hy => ?_)
    (fun b y p hp hy => ?_) hapex hl hr
  · obtain ⟨y', δ, hδ⟩ := hedge WalkingCospan.Hom.inl b y nofun (by rw [hy, hp])
    refine exists_leg_extension hW (P := {c | c ≠ WalkingCospan.right})
      (z := WalkingCospan.left) nofun nofun ?_ _ b y p hp δ hδ
    rintro (_ | _ | _) hc
    exacts [⟨WalkingCospan.Hom.inl⟩, ⟨𝟙 _⟩, (hc rfl).elim]
  · obtain ⟨y', δ, hδ⟩ := hedge WalkingCospan.Hom.inr b y nofun (by rw [hy, hp])
    refine exists_leg_extension hW (P := {c | c ≠ WalkingCospan.left})
      (z := WalkingCospan.right) nofun nofun ?_ _ b y p hp δ hδ
    rintro (_ | _ | _) hc
    exacts [⟨WalkingCospan.Hom.inr⟩, (hc rfl).elim, ⟨𝟙 _⟩]

end SSet.Eventual

end
