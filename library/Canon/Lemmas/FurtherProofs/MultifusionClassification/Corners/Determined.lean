/-
Morphisms of Morita contexts are determined by their corners.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Lift
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.MonoidalLift
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Reflection
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.CentreOfContext
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Realized

/-!
# Morphisms of Morita contexts and their corners

A weak equivalence of the linear Gray categories of two Morita contexts is a morphism of contexts as
soon as its restriction to the endomorphisms of one object is, and in only one way.

## Main results

* `exists_hom_of_corner`: a weak equivalence is a morphism of contexts if its corner is.
* `hom_ext_of_corner`: morphisms with the same weak equivalence and the same corner are equal.
-/

universe u

open CategoryTheory Bicategory HigherFusion Limits TensorCat
open ShortProofs.HigherFusion (InvertibleContext)

namespace FurtherProofs.Cells

open LinearGrayCat (CentralEnd)
open MonoidalCategory (tensorHom)
open ShortProofs.HigherFusion (InvertibleContext)
open Functor.LaxMonoidal (ε μ)

variable {k : Type u} [Field k] {n : ℕ} {X : CentralCat.{u, u} k (Fin (n + 1)) (SuperVec k).1}
  (hX : InvertibleContext k X)

include hX

/-- Isomorphisms of the values of two central functors at one object come from isomorphisms of the
central functors. -/
theorem exists_hom_of_iso (J : X.toGrayCat.CentralFunctor (SuperVec k).1) (o : Fin (n + 1))
    (τ : J.fn o ≅ X.central.fn o) (hτ : NatTrans.IsMonoidal τ.hom) :
    ∃ Ψ : CentralCat.mk X.toGrayCat J ⟶ X, Ψ.functor = 𝟙 _ ∧
      ∀ e, cell (compatIso Ψ o e).hom = cell (τ.hom.app e) := by
  let ev : X.toGrayCat.CentralEnd ⥤ X.toGrayCat.EndUnit o := CentralEnd.eval o
  replace hX := (hX.isConnectedAt o).isDeterminedAt
  have : ev.Full := ⟨fun ν => hX.exists_hom_app ν⟩
  have : ev.Faithful := ⟨fun h => hX.hom_eq_of_app h⟩
  let σ : J.lift ≅ X.central.lift := Functor.fullyFaithfulCancelRight ev τ
  have hσ (e : (SuperVec k).1) : (σ.hom.app e).app o = τ.hom.app e :=
    ev.map_preimage (X := J.lift.obj e) (Y := X.central.lift.obj e) (τ.hom.app e)
  have h₁ : ε J.lift ≫ σ.hom.app _ = ε X.central.lift :=
    hX.hom_eq_of_app ((congrArg (_ ≫ ·) (hσ _)).trans hτ.unit)
  have h₂ (e e' : (SuperVec k).1) : μ J.lift e e' ≫ σ.hom.app _ =
      tensorHom (σ.hom.app e) (σ.hom.app e') ≫ μ X.central.lift e e' :=
    hX.hom_eq_of_app ((congrArg (_ ≫ ·) (hσ _)).trans ((hτ.tensor e e').trans
      (congrArg₂ (fun a b => tensorHom a b ≫ _) (hσ e).symm (hσ e').symm)))
  have hm {i j : Fin (n + 1)} {x y : X.toGrayCat.hom i j} {f g : x ⟶ y} (η : f ⟶ g) :
      mapFun (LinearGrayCat.Functor.fn (𝟙 X.toGrayCat) i j) (cell η) = cell η := mapFun_cell _ _
  have hc {z z' z'' : X.toGrayCat.CentralEnd} (m : z ⟶ z') (m' : z' ⟶ z'') (i : Fin (n + 1)) :
      cell ((m ≫ m').app i) = cell (m.app i) * cell (m'.app i) := cell_comp (m.app i) (m'.app i)
  refine ⟨centralHom (X := CentralCat.mk X.toGrayCat J) (𝟙 _)
    (fun i e => (CentralEnd.eval i).mapIso (σ.app e)) (fun i e e' a => ?_) (fun i => ?_)
    (fun i e e' => ?_) fun e i j x => ?_, rfl, fun e => congrArg cell (hσ e)⟩
  · exact (congrArg (· * _) (hm _)).trans ((hc (J.lift.map a) (σ.hom.app e') i).symm.trans
      ((congrArg (fun m => cell (CentralEnd.Hom.app m i)) (σ.hom.naturality a)).trans (hc _ _ i)))
  · exact (congrArg (· * _) (hm _)).trans ((hc (ε J.lift) (σ.hom.app _) i).symm.trans
      (congrArg (fun m => cell (CentralEnd.Hom.app m i)) h₁))
  · refine (congrArg (· * _) (hm _)).trans ((hc (μ J.lift e e') (σ.hom.app _) i).symm.trans
      ((congrArg (fun m => cell (CentralEnd.Hom.app m i)) (h₂ e e')).trans ((hc _ _ i).trans
        (congrArg (· * _) ?_))))
    have h₃ : (tensorHom (σ.hom.app e) (σ.hom.app e')).app i =
      tensorHom ((σ.hom.app e).app i) ((σ.hom.app e').app i) := rfl
    rw [h₃, MonoidalCategory.tensorHom_def]
    exact (cell_comp _ _).trans (congrArg₂ (· * ·) (right_cell _ _).symm (left_cell _ _).symm)
  · have h := congrArg cell ((σ.hom.app e).comm x)
    rw [cell_comp, cell_comp, cell_actRight, cell_actLeft] at h
    exact (congrArg (· * _) (hm _)).trans h.symm

end FurtherProofs.Cells

namespace FurtherProofs.MultifusionClassification

open Cells (compatIso centralHom_ext mapFun)

variable {k : Type u} [Field k] {n : ℕ} {V W : BimoduleContext k n} (o : Fin (n + 1))

/-- A weak equivalence is a morphism of contexts if its restriction to the endomorphisms of one
object is. -/
theorem exists_hom_of_corner {Φ : gray V ⟶ gray W}
    (hΦ : LinearGrayCat.Functor.IsWeakEquivalence Φ) (φ : (corner o).obj V ⟶ (corner o).obj W)
    (h : (LinearGrayCat.reindexFunctor fun _ => o).map Φ = φ.1.functor) :
    ∃ Ψ : V ⟶ W, Ψ.1.functor = Φ ∧ (corner o).map Ψ = φ := by
  obtain ⟨⟨F, c⟩, hF⟩ := φ
  obtain rfl : _ = F := h
  let hd := isAdditivelyDense_of_isWeakEquivalence hΦ
  obtain ⟨Ψ, hΨ, h'⟩ := Cells.exists_hom_of_iso W.isInvertible
    (extendedCentral V.toCentralCat.central hd) o (c.iso 0) (c.isMonoidal 0)
  have e : (toPushed V.toCentralCat hd ≫ Ψ).functor = Φ := congrArg (Φ ≫ ·) hΨ
  refine ⟨⟨toPushed V.toCentralCat hd ≫ Ψ, e.symm ▸ hΦ⟩, e, Subtype.ext (centralHom_ext
    (congrArg (LinearGrayCat.reindexFunctor fun _ => o).map e) fun i a => ?_)⟩
  refine (Cells.cell_compatIso_comp (toPushed V.toCentralCat hd) Ψ o a).trans ?_
  refine (congrArg₂ (mapFun (Ψ.functor.fn o o) · * ·) (Cells.cell_id _) (h' a)).trans ?_
  rw [map_one, one_mul]
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
  rfl

/-- Morphisms of contexts with the same weak equivalence and the same restriction to the
endomorphisms of one object are equal. -/
theorem hom_ext_of_corner {Ψ Ψ' : V ⟶ W} (h : Ψ.1.functor = Ψ'.1.functor)
    (h' : (corner o).map Ψ = (corner o).map Ψ') : Ψ = Ψ' := by
  refine Subtype.ext (centralHom_ext h fun i a => ?_)
  have h₀ := congrArg (fun Θ : (corner o).obj V ⟶ _ => Cells.cell (compatIso Θ.1 0 a).hom) h'
  obtain ⟨⟨Φ, c⟩, hΦ⟩ := Ψ
  obtain ⟨⟨Φ', c'⟩, hΦ'⟩ := Ψ'
  obtain rfl : Φ = Φ' := h
  obtain ⟨x, hx⟩ := V.isInvertible.exists_not_isZero o i
  have hy : ¬ IsZero (𝟙 (Φ.obj o i x)) := fun h => hx <| by
    have := hΦ.isEquivalence o i x x
    refine isZero_of_isZero_map (Φ.fn o i) ?_
    rw [(Φ.fn o i).map_id]
    exact h
  obtain ⟨y, hy⟩ := (W.isInvertible.isConnectedAt o).exists_isCondensate hy
  refine congrArg Cells.cell (Cells.eq_of_tensorLeft hy ?_)
  have h₁ := (word_compat c a x).trans ((congrArg (Cells.tensorRight _ (Φ.obj o i x) · * _)
    h₀).trans (word_compat c' a x).symm)
  have h₂ := congrArg (mapFun (Φ.fn o i)
    (Cells.cell (V.toCentralCat.central.halfBraiding a x).inv) * ·) h₁
  simp only [← mul_assoc, ← map_mul, word_inv_mul, map_one, one_mul] at h₂
  exact h₂

end FurtherProofs.MultifusionClassification
