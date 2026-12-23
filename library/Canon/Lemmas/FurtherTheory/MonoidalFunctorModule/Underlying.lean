import Canon.InfinityCat.MonoidalFunctorModule
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.InfinityCat.SymmetricMonoidalOfValues
import Canon.Lemmas.InfinityCat.TransportNaturality

/-!
# Monoidal functors that are equivalences

A monoidal functor is an equivalence exactly when it is one on the underlying infinity-categories:
by the Segal condition the map over `[n]` is the product of `n` copies of the underlying one.

## Main results

* `FurtherTheory.MonoidalEquivalence.isEquivalence_iff`
-/

universe u

open CategoryTheory Simplicial Limits SSet
open InfinityCat

namespace FurtherTheory.MonoidalEquivalence

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1} {f : A ⟶ B}

/-- The map over `I` is an equivalence if the one of the underlying infinity-categories is. -/
theorem isEquivalence_fibreMap (hp : IsDeltaMonoidal 1 p) (hq : IsDeltaMonoidal 1 q)
    (hf : IsMonoidalFunctor p q f)
    (h : InfinityCat.IsEquivalence (fibreMap f hf.1 (NDelta.corolla 1)))
    (I : Fin 1 → SimplexCategory) :
    InfinityCat.IsEquivalence (fibreMap f hf.1 (NDelta.pt I)) := by
  obtain ⟨F, hF, hFe⟩ := hp.segal I
  obtain ⟨G, hG, hGe⟩ := hq.segal I
  refine hGe.of_comp_right ((hFe.comp (isEquivalence_pi_map (fun _ : DeltaN.Cell I =>
    fibreMap f hf.1 (NDelta.corolla 1)) fun _ => h)).of_areNaturallyEquivalent ?_)
  have e₁ : Pi.lift F ≫ (Pi.lift fun c : DeltaN.Cell I =>
      Pi.π (fun _ => (fibre p (NDelta.corolla 1) : SSet.{u})) c ≫
        fibreMap f hf.1 (NDelta.corolla 1)) =
      Pi.lift fun c => F c ≫ fibreMap f hf.1 (NDelta.corolla 1) := Pi.hom_ext _ _ fun i => by simp
  have e₂ : fibreMap f hf.1 (NDelta.pt I) ≫ Pi.lift G =
      Pi.lift fun c => fibreMap f hf.1 (NDelta.pt I) ≫ G c := Pi.hom_ext _ _ fun i => by simp
  have : Quasicategory (fibre q (NDelta.corolla 1) : SSet.{u}) := h.2.1
  rw [e₁, e₂]
  exact AreNaturallyEquivalent.pi_lift fun c =>
    (hF c).areNaturallyEquivalent_comp_fibreMap hq.isCoCartesianFibration f hf.1 hf.2 (hG c)

/-- **A monoidal functor is an equivalence exactly when it is one on the underlying
infinity-categories.** -/
theorem isEquivalence_iff (hp : IsDeltaMonoidal 1 p) (hq : IsDeltaMonoidal 1 q)
    (hf : IsMonoidalFunctor p q f) :
    InfinityCat.IsEquivalence f ↔
      InfinityCat.IsEquivalence (fibreMap f hf.1 (NDelta.corolla 1)) := by
  have hpc := hp.isCoCartesianFibration
  have hqc := hq.isCoCartesianFibration
  have := hpc.1
  have := hqc.1
  have := quasicategory_nDelta_one.{u}
  refine ⟨fun h => (h.isEquivalenceOver hpc hqc hf.1).isEquivalence_fibreMap _, fun h => ?_⟩
  obtain ⟨rfl, hf₂⟩ := id hf
  refine isEquivalence_of_fibrewise hqc hpc hf₂ fun s => ?_
  obtain ⟨⟨⟨I⟩⟩, rfl⟩ := nerveEquiv.symm.surjective s
  exact isEquivalence_fibreMap hp hq hf h I

end FurtherTheory.MonoidalEquivalence
