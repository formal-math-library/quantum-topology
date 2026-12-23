/-
Splitting, scaling and deleting colours of open Jacobi diagrams, in the proofs and officially.
-/
import Canon.Lemmas.Links2.LegLabels.Reparametrize
import Canon.Lemmas.Links2.Proofs.JacobiDiagrams.OpenSpace
import Canon.Published2.LegLabels.Substitution

/-!
# Splitting, scaling and deleting the colours on the legs

The algebra of open Jacobi diagrams of the proofs, in which every component has a leg, is a
subalgebra of the official algebra of diagrams with coloured legs.  On this subalgebra three changes
of the colours agree with the official ones: every colour is replaced by the sum of the colours over
it, every colour is multiplied by a scalar, and one colour is set to zero.

## Main results

* `Published2.Links.LegLabels.ofOpen_pullColour`,
  `Published2.Links.LegLabels.ofOpen_comp_pullColourHom`: splitting colours.
* `Published2.Links.LegLabels.ofOpen_legScale`,
  `Published2.Links.LegLabels.ofOpen_comp_legScaleHom`: scaling colours.
* `Published2.Links.LegLabels.ofOpen_killColour`: setting a colour to zero.
-/

open Canon.FiniteType Canon.FiniteType.JacobiDiagram FiniteTypeFoundations
open FiniteTypeFoundations.DiagramSpace Published2.LegLabels Published2.Links.JacobiDiagrams
open Published2.Links.Jacobi (graph Tip)

noncomputable section

namespace Published2.Links.LegLabels

universe u

variable {R : Type u} [CommRing R] {C C' : Type}

/-- Without a skeleton the legs are the coloured legs. -/
def legTip (D : JacobiDiagram (Skeleton.circles 0) C) : Fin D.numLegs ≃ Tip D where
  toFun := Sum.inr
  invFun := Sum.elim (fun a => (Sum.elim Fin.elim0 Fin.elim0 a.1 : Fin D.numLegs)) id
  left_inv _ := rfl
  right_inv := by
    rintro (⟨x | x, p⟩ | j)
    exacts [x.elim0, x.elim0, rfl]

/-- **Scaling colours.** Multiplying every diagram by the product of the scalars `a c` of the
colours `c` of its legs, as the proofs do, is the official change of variables `c ↦ a c • c`. -/
theorem ofOpen_legScale (a : C → R) (x : OpenJacobiSpace R C) :
    ofOpen R C (OpenJacobiSpace.legScale a x) = scaleLegs a (ofOpen R C x) := by
  classical
  refine LinearMap.congr_fun (f := (ofOpen R C).toLinearMap ∘ₗ OpenJacobiSpace.legScale a)
    (g := (scaleLegs a).toLinearMap ∘ₗ (ofOpen R C).toLinearMap)
    (JacobiModule.linearMap_ext fun D h => ?_) x
  have e : D.legWeight a = ∏ l, a (tipColour D l) := Fintype.prod_equiv (legTip D) _ _ fun _ => rfl
  have hD : (ofOpen R C).toLinearMap (JacobiModule.mk D h) = of R (graph D) (tipColour D) :=
    ofOpen_mk R D h
  rw [LinearMap.comp_apply, LinearMap.comp_apply, OpenJacobiSpace.legScale_mk, map_smul, hD, e,
    AlgHom.toLinearMap_apply, scaleLegs, reparametrize_of_eq_sum_piFinset _ _ _
      (fun l => {tipColour D l}) fun l => Finsupp.support_single_subset,
    Fintype.piFinset_singleton, Finset.sum_singleton]
  simp

/-- Scaling colours, as a map of algebras, for all scalars. -/
theorem ofOpen_comp_legScaleHom (a : C → R) :
    (ofOpen R C).comp (OpenJacobiSpace.legScaleHom a) = (scaleLegs a).comp (ofOpen R C) :=
  AlgHom.ext (ofOpen_legScale a)

/-- **Setting a colour to zero.** Deleting the diagrams with a leg of the colour `y`, as the proofs
do, is the official substitution of zero for `y`. -/
theorem ofOpen_killColour [DecidableEq C] (y : C) (x : OpenJacobiSpace R C) :
    ofOpen R C (OpenJacobiSpace.killColour y x) = setZero {y} (ofOpen R C x) := by
  refine (ofOpen_legScale _ x).trans (DFunLike.congr_fun (congrArg reparametrize ?_) _)
  funext c
  by_cases h : c = y
  · simp [h]
  · simp [h]

/-- The official splitting of colours on a diagram, as a sum over the colourings over its own. -/
theorem splitColours_of_eq_sum [Fintype C] [DecidableEq C'] (f : C → C')
    (hf : ∀ c', (f ⁻¹' {c'}).Finite) {V L : Type} [Fintype V] [Fintype L] [DecidableEq L]
    (G : Jacobi.Diagram V L) (col : L → C') :
    splitColours f hf (of R G col) = ∑ g : {g : L → C // ∀ l, f (g l) = col l}, of R G g.1 := by
  classical
  have hM (c' : C') (c : C) : (∑ b ∈ (hf c').toFinset, Finsupp.single b (1 : R)) c =
      if f c = c' then 1 else 0 := by
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [splitColours, reparametrize_of_eq_sum, ← Finset.sum_subtype
    (Finset.univ.filter fun g : L → C => ∀ l, f (g l) = col l) (by simp) (of R G),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [hM, Finset.prod_boole, Finset.mem_univ, true_imp_iff]
  split_ifs <;> simp

/-- **Splitting colours.** Taking every diagram to the sum of all colourings of its legs that lie
over its own along a map `f` of colours, as the proofs do, is the official splitting of colours
along `f`, for every map from a finite set of colours. -/
theorem ofOpen_pullColour [Fintype C] [DecidableEq C'] (f : C → C')
    (hf : ∀ c', (f ⁻¹' {c'}).Finite) (x : OpenJacobiSpace R C') :
    ofOpen R C (OpenJacobiSpace.pullColour R f x) = splitColours f hf (ofOpen R C' x) := by
  refine LinearMap.congr_fun (f := (ofOpen R C).toLinearMap ∘ₗ OpenJacobiSpace.pullColour R f)
    (g := (splitColours f hf).toLinearMap ∘ₗ (ofOpen R C').toLinearMap)
    (JacobiModule.linearMap_ext fun D h => ?_) x
  have hD : (ofOpen R C').toLinearMap (JacobiModule.mk D h) = of R (graph D) (tipColour D) :=
    ofOpen_mk R D h
  have hσ (σ : Fin D.numLegs → C) : (ofOpen R C).toLinearMap (JacobiSpace.cls R (D.recolour σ)) =
      of R (graph D) (σ ∘ (legTip D).symm) := by
    rw [JacobiSpace.cls_of (D := D.recolour σ) h]
    refine (ofOpen_mk R (D.recolour σ) h).trans (congrArg (of R (graph D)) (funext fun l => ?_))
    obtain ⟨j, rfl⟩ := (legTip D).surjective l
    exact congrArg σ ((legTip D).symm_apply_apply j).symm
  rw [LinearMap.comp_apply, LinearMap.comp_apply, OpenJacobiSpace.pullColour_mk, colouringSum,
    map_sum, hD, AlgHom.toLinearMap_apply, splitColours_of_eq_sum]
  refine Fintype.sum_equiv (((legTip D).arrowCongr (Equiv.refl C)).subtypeEquiv fun σ => ?_) _ _
    fun σ => hσ σ.1
  exact (legTip D).forall_congr fun j => Iff.rfl

/-- Splitting colours, as a map of algebras, for every map from a finite set of colours. -/
theorem ofOpen_comp_pullColourHom [Fintype C] [DecidableEq C'] (f : C → C')
    (hf : ∀ c', (f ⁻¹' {c'}).Finite) :
    (ofOpen R C).comp (OpenJacobiSpace.pullColourHom R f) =
      (splitColours f hf).comp (ofOpen R C') :=
  AlgHom.ext (ofOpen_pullColour f hf)

end Published2.Links.LegLabels

end
