/-
The labels of a Kauffman quotient from a walk rule at its parameters.
-/
import Canon.Lemmas.FurtherTheory.AssociatedFusion.QuotientTower
import Canon.Lemmas.FurtherTheory.AssociatedFusion.TraceComm
import Canon.Lemmas.KazhdanWenzl.BCD.BoxWalk
import Canon.Lemmas.KazhdanWenzl.BCD.Engine.Layers
import Canon.Lemmas.KazhdanWenzl.BCD.Restriction.Transposed
import Canon.Lemmas.KazhdanWenzl.BCD.TowerLabelling
import Canon.TensorCat.Grothendieck
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The labels of a Kauffman quotient from a walk rule

* `FurtherTheory.AssociatedFusion.HasMarkedLabels`: a set of diagrams labels the simple objects with
  the one-box rule, a given object at the one box.
* `FurtherTheory.AssociatedFusion.exists_param`: a walk rule at the parameters of a semisimple
  quotient labels it, with the generator at the one box.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat KazhdanWenzl TubaWenzl

namespace FurtherTheory.AssociatedFusion

universe v u

variable {D : Type u} [Category.{v} D] [Abelian D] [MonoidalCategory D] {V : D} {q r : ℂ}

/-- The diagrams of `S` label the simple objects with the one-box rule and `V` at the one box. -/
def HasMarkedLabels (S : Set YoungDiagram) (V : D) : Prop :=
  ∃ Y : YoungDiagram → D, IsBoxRuleLabelling S Y ∧ Nonempty (Y oneBox ≅ V)

/-- Transposing all labels keeps the generator at the one box. -/
theorem HasMarkedLabels.transpose {S : Set YoungDiagram} (h : HasMarkedLabels S V) :
    HasMarkedLabels (YoungDiagram.transpose ⁻¹' S) V := by
  obtain ⟨Y, hY, ⟨e⟩⟩ := h
  exact ⟨fun μ => Y μ.transpose, hY.transpose,
    ⟨eqToIso (congrArg Y oneBox_transpose) ≪≫ e⟩⟩

/-- Finitely many labels give finitely many classes of simple objects. -/
theorem HasMarkedLabels.finite_simpleClasses {S : Set YoungDiagram} (h : HasMarkedLabels S V)
    (hS : S.Finite) : (GrothendieckRing.simpleClasses D).Finite := by
  obtain ⟨Y, hY, -⟩ := h
  refine (hS.image fun μ => GrothendieckRing.mk (Y μ)).subset ?_
  rintro _ ⟨Z, hZ, rfl⟩
  obtain ⟨μ, ⟨hμ, ⟨i⟩⟩, -⟩ := hY.2.2.2.2.1 Z hZ
  exact ⟨μ, hμ, (GrothendieckRing.mk_eq_of_iso i).symm⟩

/-- The generator is simple. -/
theorem HasMarkedLabels.simple {S : Set YoungDiagram} (h : HasMarkedLabels S V) : Simple V := by
  obtain ⟨Y, hY, ⟨e⟩⟩ := h
  have := hY.2.2.2.1 _ hY.2.1
  exact Simple.of_iso e.symm

variable [Linear ℂ D] [IsSemisimple D]

/-- Finitely many classes of simple objects have finitely many labels. -/
theorem HasMarkedLabels.finite [IsTensor ℂ D] {S : Set YoungDiagram} (h : HasMarkedLabels S V)
    (hD : (GrothendieckRing.simpleClasses D).Finite) : S.Finite := by
  obtain ⟨Y, hY, -⟩ := h
  refine Set.Finite.of_finite_image (f := fun μ => GrothendieckRing.mk (Y μ)) (hD.subset ?_) ?_
  · rintro _ ⟨μ, hμ, rfl⟩
    exact ⟨Y μ, hY.2.2.2.1 μ hμ, rfl⟩
  · intro μ hμ ν hν e
    have := hY.2.2.2.1 μ hμ
    exact (hY.2.2.2.2.1 (Y μ) this).unique ⟨hμ, ⟨Iso.refl _⟩⟩
      ⟨hν, GrothendieckRing.nonempty_iso_of_mk_eq ℂ e⟩

/-- **A walk rule at the parameters labels a quotient**, with the generator at the one box. The
parameters are those of the quotient, both multiplied by a sign `γ`. -/
theorem exists_param [MonoidalPreadditive D] [MonoidalLinear ℂ D] [BraidedCategory D]
    (h : IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹))) (hq : q ≠ 0)
    (hd : 1 + (r - r⁻¹) / (q - q⁻¹) ≠ 0) {γ : ℂ} (hγ : γ ^ 2 = 1) :
    ∃ P : Param ℂ, (P.q : ℂ) = γ * q ∧ (P.r : ℂ) = γ * r ∧
      P.d = 1 + (r - r⁻¹) / (q - q⁻¹) ∧
      ∀ {S : Set YoungDiagram} {Γ : WalkRule P} {f : Γ.V → YoungDiagram}, Γ.IsBoxRule S f →
        oneBox ∈ S → HasMarkedLabels S V := by
  obtain ⟨P, p, T, hq', hr', hd', hT, -, hgen, hnd⟩ := exists_powerTower h hq hd hγ
  refine ⟨P, hq', hr', hd', fun {S Γ f} hΓ hbox => ?_⟩
  have := isTensor_of_quotient h hq hd
  have hgen' := T.isGenerated_of_surjective hgen
  obtain ⟨hbot, hright⟩ := hnd
  have h0 : ∀ a b : End (lpow V 0), a * b = b * a := fun a b => by
    obtain ⟨a, rfl⟩ := hbot.2 a
    exact Algebra.commutes a b
  have := IsLocallyFinite.hasKernels ℂ D
  obtain ⟨K⟩ := T.exists_cornerRule hgen' ⟨hbot, trace_comm T hgen' h0, hright⟩ Γ
  obtain ⟨Y, hY, -, hY1, -⟩ := K.exists_labelling hT (fun h0 => by simp [h0] at hγ)
    (exists_retract_lpow h) (fun _ _ hnm f => lpow_eq_zero h hnm f) f hΓ.injective hΓ.range hΓ.root
    hΓ.nbr hbox
  exact ⟨Y, hY, hY1⟩

end FurtherTheory.AssociatedFusion
