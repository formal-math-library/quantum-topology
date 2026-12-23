/-
Universal elements over a free model of the spectrum.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.Elements
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.Tannaka

/-!
# Universal elements over a free model of the spectrum

Linear functors on super vector spaces that depend functorially on the points of a free model of the
spectrum of `E`, such that the parity acts by the parity, have a universal element: an object of `E`
with an element at the values at each point.
-/

universe u

open CategoryTheory MonoidalCategory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification.FreeModel

variable {k : Type u} [Field k] {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E] (P : FreeModel k E)

variable [IsMultifusion k E] [IsAlgClosed k] [CharZero k]

/-- **Universal elements.** -/
theorem exists_universal (M : P.Obj ⥤ (SuperVec k).1 ⥤ ModuleCat.{u} k)
    (hM : ∀ q, (M.obj q).Additive ∧ (M.obj q).Linear k)
    (hM' : ∀ q s, FiniteDimensional k ((M.obj q).obj s))
    (hi : ∀ {q r : P.Obj} (u : q ⟶ r), IsIso (M.map u))
    (hτ : ∀ q s, (M.map (P.parity.app q)).app s =
      (M.obj q).map ((HigherFusion.parity k).toIdInvolution.app s)) :
    ∃ (e : E) (θ : ∀ q, (M.obj q).obj ((P.evaluation.obj e).obj q)),
      (∀ {q r : P.Obj} (u : q ⟶ r),
        (M.map u).app _ ((M.obj q).map ((P.evaluation.obj e).map u) (θ q)) = θ r) ∧
      ∀ q s, Function.Bijective fun m : (P.evaluation.obj e).obj q ⟶ s =>
        (M.obj q).map m (θ q) := by
  have := SuperVec.isFusion k
  obtain ⟨V, v, hV, hv, hv'⟩ := exists_universalElements M hM hM' hi
  have hm {q} {s t t' : (SuperVec k).1} (f : s ⟶ t) (g : t ⟶ t') (x : (M.obj q).obj s) :
      (M.obj q).map g ((M.obj q).map f x) = (M.obj q).map (f ≫ g) x := by
    rw [(M.obj q).map_comp, ModuleCat.comp_apply]
  have hP : P.IsRepresentation V := ⟨hV, fun q => (hv' q _).1 ?_⟩
  · obtain ⟨e, ⟨i⟩⟩ := P.exists_evaluation_iso hP
    refine ⟨e, fun q => (M.obj q).map (i.inv.app q) (v q), fun {q r} u => ?_, fun q s => ?_⟩
    · refine (congrArg _ ((hm _ _ _).trans ?_)).trans
        ((ConcreteCategory.congr_hom ((M.map u).naturality (i.inv.app r)) _).trans
          (congrArg ((M.obj r).map (i.inv.app r)) (hv u)))
      rw [← i.inv.naturality u, ← hm]
      rfl
    · refine (congrArg Function.Bijective (funext fun m => (hm _ m _).symm)).mp
        ((hv' q s).comp ((i.app q).homFromEquiv (Z := s)).bijective)
  · have h := congrArg ((M.obj q).map ((HigherFusion.parity k).toIdInvolution.app (V.obj q)))
      (hv (P.parity.app q))
    rw [hτ, hm, IdInvolution.square, (M.obj q).map_id] at h
    exact h

end FurtherProofs.MultifusionClassification.FreeModel
