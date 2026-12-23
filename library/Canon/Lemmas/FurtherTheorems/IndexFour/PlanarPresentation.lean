import Canon.Lemmas.SharedLemmas.PresentationOperations.Levels
import Canon.Lemmas.PlanarAlgebra.Isomorphism.Operations

/-!
# Presented planar algebras on shaded spaces

Two subfactor planar algebras that are presented on tangles labelled with their own elements can be
isomorphic as planar star algebras. Every such algebra is isomorphic to the presentation of a
subfactor planar algebra on shaded spaces.

## Main definitions

* `FurtherTheorems.IndexFour.ArePlanarIsomorphic`: isomorphism of presented planar star algebras.

## Main results

* `FurtherTheorems.IndexFour.exists_operations`: every presented subfactor planar algebra comes from
  shaded spaces.
-/

namespace FurtherTheorems.IndexFour

open PlanarAlgebraB (Presentation TangleB)
open PlanarEmbedding
open PlanarEmbedding.SubfactorCalculus (EndBox)
open ShadedPlanar (Colour Operations IsSubfactor)

universe u

section Isomorphism

variable {A : ℕ → Type*} [∀ k, Ring (A k)] [∀ k, Algebra ℂ (A k)] [∀ k, StarRing (A k)]
  {B : ℕ → Type*} [∀ k, Ring (B k)] [∀ k, Algebra ℂ (B k)] [∀ k, StarRing (B k)]
  {C : ℕ → Type*} [∀ k, Ring (C k)] [∀ k, Algebra ℂ (C k)] [∀ k, StarRing (C k)]
  {i : ∀ k, A k →ₐ[ℂ] A (k + 1)} {j : ∀ k, B k →ₐ[ℂ] B (k + 1)} {l : ∀ k, C k →ₐ[ℂ] C (k + 1)}

/-- Two planar star algebras, presented on tangles that are labelled with their own elements, are
isomorphic. -/
def ArePlanarIsomorphic (Φ : Presentation ℂ A A i) (Ψ : Presentation ℂ B B j) : Prop :=
  ∃ θ : ∀ k, A k ≃⋆ₐ[ℂ] B k, Φ.IsPlanarHom Ψ fun k => (θ k).toAlgEquiv.toLinearMap

variable {Φ : Presentation ℂ A A i} {Ψ : Presentation ℂ B B j} {Ξ : Presentation ℂ C C l}

/-- Isomorphism of presented planar algebras is symmetric. -/
theorem ArePlanarIsomorphic.symm (h : ArePlanarIsomorphic Φ Ψ)
    (hΦ : ∀ k x, Φ.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x) :
    ArePlanarIsomorphic Ψ Φ := by
  obtain ⟨θ, hθ⟩ := h
  refine ⟨fun k => (θ k).symm, hΦ, fun k T => EquivLike.injective (θ k) ?_⟩
  have h2 := hθ.2 k (TangleB.relabel (fun j x => (θ j).symm x) T)
  have e : (fun (j : ℕ) (x : B j) => θ j ((θ j).symm x)) = fun _ x => x :=
    funext fun j => funext fun x => (θ j).apply_symm_apply x
  simp only [hΦ, hθ.1, TangleB.relabel_relabel] at h2 ⊢
  refine ((θ k).apply_symm_apply _).trans (Eq.trans ?_ h2.symm)
  refine congrArg (fun S => Ψ.toFun k (MonoidAlgebra.of ℂ _ S)) ?_
  exact (TangleB.relabel_id T).symm.trans (congrArg (fun f => TangleB.relabel f T) e.symm)

/-- Isomorphism of presented planar algebras is transitive. -/
theorem ArePlanarIsomorphic.trans (h : ArePlanarIsomorphic Φ Ψ) (h' : ArePlanarIsomorphic Ψ Ξ) :
    ArePlanarIsomorphic Φ Ξ := by
  obtain ⟨θ, hθ⟩ := h
  obtain ⟨η, hη⟩ := h'
  refine ⟨fun k => (θ k).trans (η k), hη.1, fun k T => ?_⟩
  have h2 := hη.2 k (TangleB.relabel
    (fun j x => θ j (Φ.toFun j (MonoidAlgebra.of ℂ _ (TangleB.box x)))) T)
  rw [TangleB.relabel_relabel] at h2
  simp only [hθ.1] at h2
  exact (congrArg (η k) (hθ.2 k T)).trans h2

end Isomorphism

/-- The presentation of a calculus is labelled with its own boxes. -/
theorem presentation_box {W : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]
    (K : SubfactorCalculus W) (k : ℕ) (x : K.EndBox k) :
    K.presentation.toFun k (MonoidAlgebra.of ℂ _ (TangleB.box x)) = x := by
  rw [K.presentation_of, K.valHom_box]

/-- **Every presented subfactor planar algebra comes from shaded spaces.** -/
theorem exists_operations {A : ℕ → Type u} [∀ k, Ring (A k)] [∀ k, StarRing (A k)]
    [∀ k, Algebra ℂ (A k)] [∀ k, StarModule ℂ (A k)] {i : ∀ k, A k →ₐ[ℂ] A (k + 1)}
    (Φ : Presentation ℂ A A i) (hΦ : Φ.IsSubfactorPlanarAlgebra) {δ : ℝ} (hδ : 0 < δ)
    (hloop : Φ.loopParameter false = (δ : ℂ)) :
    ∃ (P : Colour → Type u) (_ : ∀ c, AddCommGroup (P c)) (_ : ∀ c, Module ℂ (P c))
      (O : Operations P) (hO : IsSubfactor O δ),
      ArePlanarIsomorphic Φ (subfactorCalculus hO).presentation := by
  have hstd : PlanarAlgebraB.GJS.Std Φ δ := ⟨hΦ.isSpherical, hΦ.isCStar, hδ, hloop⟩
  let K := SharedLemmas.PresentedBoxes.subfactorCalculus hstd
  have hO : IsSubfactor (SharedLemmas.PresentedBoxes.operations K) δ :=
    SharedLemmas.PresentedBoxes.isSubfactor_operations K
  refine ⟨_, _, _, SharedLemmas.PresentedBoxes.operations K, hO, ?_⟩
  obtain ⟨F, hF, hbij⟩ := PlanarIso.exists_isStarHom_operations hO
  refine ArePlanarIsomorphic.trans (Ψ := K.presentation) ?_
    (PlanarIso.exists_isPlanarHom_presentation hF hbij)
  have hval : ∀ {k} (T : TangleB A false k k),
      EndBox.val (SharedLemmas.PresentedBoxes.levelHom hstd k (Φ.toFun k (MonoidAlgebra.of ℂ _ T))) =
        K.tangleVal (SharedLemmas.PresentedBoxes.boxLabel_mem_gr hstd) T := fun T => by
    rw [SharedLemmas.PresentedBoxes.levelHom_toFun, SharedLemmas.PresentedBoxes.combValue_of]
    rfl
  refine ⟨fun k => StarAlgEquiv.ofBijective (SharedLemmas.PresentedBoxes.levelHom hstd k)
    (SharedLemmas.PresentedBoxes.levelHom_bijective hstd k), presentation_box K,
    fun k T => EndBox.ext ((hval T).trans ?_)⟩
  obtain ⟨⟨w, hw⟩⟩ := T
  rw [K.presentation_of]
  refine Eq.trans ?_ (PlanarIso.tangleOp_map_relabel K.toSliceCalculus _ _ w _).symm
  refine congrArg (fun x => K.tangleOp x w (K.idn false k)) (funext fun j => funext fun l => ?_)
  exact ((hval (TangleB.box l)).trans (K.tangleVal_box _ l)).symm

end FurtherTheorems.IndexFour
