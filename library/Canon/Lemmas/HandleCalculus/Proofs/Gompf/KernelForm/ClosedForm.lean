/-
The intersection form of a closed four-manifold over a ring.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Pairing
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.TrivialHomology

/-!
# The intersection form over a ring

The second homology of a closed oriented four-manifold with coefficients in any commutative ring
carries a symmetric intersection form.  Maps of open sets that are injective and positive local
diffeomorphisms keep it, and so do ring homomorphisms.

## Main definitions

* `HandleCalculus.Gompf.closedForm`: the intersection form.

## Main results

* `HandleCalculus.Gompf.closedForm_symm`: symmetry.
* `HandleCalculus.Gompf.closedForm_push`: the form on an open set.
* `HandleCalculus.Gompf.closedForm_mapTrivial`: mapping the coefficients to another ring.
-/

open Canon Canon.EdgeTwist Finsupp Set
open HandleCalculus.Wall (ClosedFour)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

/-- A space as a subset of itself. -/
def toUniv (X : Type) [TopologicalSpace X] : C(X, (univ : Set X)) :=
  ⟨fun x => ⟨x, mem_univ x⟩, by fun_prop⟩

/-- The classes of a space as those of the space as a subset of itself. -/
def toUnivHomology (X : Type) [TopologicalSpace X] (R : Type) [CommRing R] (k : ℕ) :
    (EdgeTwist.trivial X R).Homology univ k →ₗ[R]
      (EdgeTwist.trivial (univ : Set X) R).Homology univ k :=
  pushHomology (EdgeTwist.trivial (univ : Set X) R) (toUniv X) k

/-- The **intersection form** of a closed oriented four-manifold over a commutative ring. -/
def closedForm (M : ClosedFour) (R : Type) [CommRing R] :
    LinearMap.BilinForm R ((EdgeTwist.trivial M.carrier R).Homology univ 2) :=
  (twistedForm isOpen_univ (trivial_inv (X := (univ : Set M.carrier)) (R := R)).symm).compl₁₂
    (toUnivHomology M.carrier R 2) (toUnivHomology M.carrier R 2)

variable {M M' : ClosedFour} {R S : Type} [CommRing R] [CommRing S] {U : Set M.carrier}

/-- The intersection form is symmetric. -/
theorem closedForm_symm (x y : (EdgeTwist.trivial M.carrier R).Homology univ 2) :
    closedForm M R x y = closedForm M R y x :=
  twistedForm_symm isOpen_univ trivial_inv.symm trivial_inv.symm (toUnivHomology M.carrier R 2 x)
    (toUnivHomology M.carrier R 2 y)

/-- **The form on an open set.**  An injective map of an open set to another manifold that is a
positive local diffeomorphism keeps the intersection numbers. -/
theorem closedForm_push (hU : IsOpen U) {f : C(U, M'.carrier)} (hf : Function.Injective f)
    {g : M.carrier → M'.carrier} (hg : ∀ u : U, f u = g u)
    (hd : ∀ u ∈ U, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ g u)
    (ho : ∀ u ∈ U, M.orientation.PreservesAt M'.orientation g u)
    (x y : (EdgeTwist.trivial U R).Homology univ 2) :
    closedForm M' R (pushHomology (EdgeTwist.trivial M'.carrier R) f 2 x)
        (pushHomology (EdgeTwist.trivial M'.carrier R) f 2 y) =
      twistedForm hU trivial_inv.symm x y := by
  have e : ∀ z : (EdgeTwist.trivial U R).Homology univ 2, toUnivHomology M'.carrier R 2
      (pushHomology (EdgeTwist.trivial M'.carrier R) f 2 z) =
        pushHomology (EdgeTwist.trivial (univ : Set M'.carrier) R) ((toUniv M'.carrier).comp f) 2
          z :=
    fun z => (pushHomology_comp (EdgeTwist.trivial (univ : Set M'.carrier) R) (toUniv M'.carrier)
      f z).symm
  refine (congrArg₂ (fun a b => twistedForm isOpen_univ (trivial_inv (X := (univ : Set M'.carrier))
    (R := R)).symm a b) (e x) (e y)).trans ?_
  exact twistedForm_push hU isOpen_univ (f := (toUniv M'.carrier).comp f)
    (fun a b e => hf (congrArg Subtype.val e)) hg hd ho
    (trivial_inv (X := (univ : Set M'.carrier)) (R := R)).symm trivial_inv.symm x y

variable (ψ : R →+* S)

/-- The intersection numbers of an open set when the coefficients are mapped. -/
theorem twistedForm_mapTrivial (hU : IsOpen U) (x y : (EdgeTwist.trivial U R).Homology univ 2) :
    twistedForm hU trivial_inv.symm (mapTrivial ψ 2 x) (mapTrivial ψ 2 y) =
      ψ (twistedForm hU trivial_inv.symm x y) := by
  have key : ∀ {κ : EdgeTwist U S} (_ : (EdgeTwist.trivial U R).mapRing ψ = κ) (h : κ = κ.inv)
      (hb : ∀ k (c : TwistedChains U R (k + 1)), mapCoeffs ψ k
        ((EdgeTwist.trivial U R).boundary k c) = κ.boundary k (mapCoeffs ψ (k + 1) c)),
      twistedForm hU h
        (relMap (mapCoeffs ψ) (fun _ _ h => mapCoeffs_mem_within ψ h)
          (fun _ c hc => by rw [(Submodule.mem_bot R).1 hc, map_zero]; exact zero_mem _) hb 2 x)
        (relMap (mapCoeffs ψ) (fun _ _ h => mapCoeffs_mem_within ψ h)
          (fun _ c hc => by rw [(Submodule.mem_bot R).1 hc, map_zero]; exact zero_mem _) hb 2 y) =
      ψ (twistedForm hU trivial_inv.symm x y) := by
    rintro _ rfl h hb
    exact twistedForm_mapRing hU _ ψ h x y
  exact key (Published2.Links.LocalCoefficients.edgeTwist_ext fun _ => map_one _) _ _

/-- **Change of coefficients**: a ring homomorphism keeps the intersection form. -/
theorem closedForm_mapTrivial (x y : (EdgeTwist.trivial M.carrier R).Homology univ 2) :
    closedForm M S (mapTrivial ψ 2 x) (mapTrivial ψ 2 y) = ψ (closedForm M R x y) := by
  have e : ∀ z, toUnivHomology M.carrier S 2 (mapTrivial ψ 2 z) =
      mapTrivial ψ 2 (toUnivHomology M.carrier R 2 z) := fun z =>
    (mapTrivial_pushHomology ψ (toUniv M.carrier) z).symm
  exact (congrArg₂ (fun a b => twistedForm isOpen_univ (trivial_inv (X := (univ : Set M.carrier))
    (R := S)).symm a b) (e x) (e y)).trans (twistedForm_mapTrivial ψ isOpen_univ _ _)

end HandleCalculus.Gompf
