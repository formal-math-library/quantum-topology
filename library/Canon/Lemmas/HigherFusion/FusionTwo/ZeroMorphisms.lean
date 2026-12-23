import Canon.Lemmas.HigherFusion.FusionTwo.DeloopingInvertible
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Completion
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.ReflectContext

/-!
# A context of invertible bimodules with a zero morphism

The completion of the delooping of super vector spaces is a multifusion 2-category, so it has a zero
object.

## Main results

* `HigherFusion.exists_invertibleContext_isZero`: some context on one object has a zero morphism.
-/

open CategoryTheory HigherFusion TensorCat FurtherProofs.MultifusionClassification
open ShortProofs.HigherFusion (InvertibleContext)

/-- Some context of invertible bimodules on one object has a zero morphism. -/
theorem HigherFusion.exists_invertibleContext_isZero (k : Type 1) [Field k] [IsAlgClosed k]
    [CharZero k] : ∃ (X : CentralCat.{1, 1} k (Fin 1) (SuperVec k).1) (x : X.toGrayCat.hom 0 0),
      InvertibleContext k X ∧ Limits.IsZero (𝟙 x) := by
  obtain ⟨K, η, -, hη⟩ := exists_multifusion_completion.{1} k (SuperVec k).1
  let X := Delooping.superCentralCat k
  have hX : InvertibleContext k X := Delooping.invertibleContext (by
    ext z
    exact ⟨fun _ => Delooping.mugerCenter_superWord k z,
      fun _ => Functor.EssSurj.mem_essImage (F := Delooping.superWord k) z⟩)
      fun _ => Delooping.mugerCenter_superWord k _
  obtain ⟨x, hx⟩ := hX.exists_not_isZero 0 0
  obtain ⟨h₁, h₂⟩ := hη X ⟨hX.isFiniteSemisimple 0 0, fun f => hX.hasAdjoints f, hX.hasDuals, 1,
    fun _ => x, fun y => by
      obtain ⟨m, _, h⟩ := ShortProofs.HigherFusion.WittInvertible.generates_single hX x hx y
      exact ⟨m, fun _ => 0, h⟩⟩
  have h := h₂.isFiniteSemisimpleTwoCategory
  obtain ⟨z, hz⟩ := h.hasFiniteDirectSums.exists_isZero
  refine ⟨K.obj X, z, InvertibleContext.of_isWeakEquivalence_source hX (η.app X) h₁
    (fun i j => ?_) (fun {i j} => ?_) h₂.hasDuals, hz⟩
  · obtain rfl := Fin.eq_zero i
    obtain rfl := Fin.eq_zero j
    exact h.isFiniteSemisimple
  · obtain rfl := Fin.eq_zero i
    obtain rfl := Fin.eq_zero j
    exact h.hasAdjoints
