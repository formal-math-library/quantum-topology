/-
The standard surface is the oriented boundary of the standard handlebody.
-/
import Canon.Bordism.Ends
import Canon.Lemmas.BordismPresentation.Signature.StandardHandlebody
import Canon.Lemmas.QuantumRep.InfiniteImage.ThickeningOrientation
import Canon.Published2.StandardSurface

/-!
# The standard handlebody as a bordism to the standard surface

The standard smooth handlebody of genus `g`, with the orientation of three-space, is a bordism from
the empty surface to the standard surface, and the collar of its end is the inclusion of the
surface into three-space at height zero.  So the orientation of the standard surface is the
boundary orientation.

## Main results

* `Published2.preserves_push`: the push of the standard surface into the handlebody reverses the
  orientation of three-space, when the inward coordinate comes first.
* `Published2.exists_handlebody_bordism`: the bordism.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2

open BordismPresentation.SignatureLayer
open Surface.StandardModel (defect)

/-- The push `(s, x) ↦ x - δ arctan s • ∇ G x` of the standard surface into the handlebody reverses
orientation: it carries the product of the orientation of the line and of the orientation of the
standard surface to the opposite of the orientation of three-space. -/
theorem preserves_push (g : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hbij : ∀ q, Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3)
      (QuantumRep.standardThickening g δ) q)) :
    (Manifold.lineOrientation.prod (Surface.standardOrientation g)).Preserves
      (-(Manifold.Orientation.euclidean 3)) (push g δ) := by
  have hneg : ∀ s : ℝ, Manifold.lineOrientation.PreservesAt (-Manifold.lineOrientation)
      (fun t : ℝ => -t) s := fun s =>
    Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg (hasDerivAt_id s).neg
      (by norm_num) _
  have hnegd : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => -t) := fun s =>
    ((hasDerivAt_id s).neg.differentiableAt).mdifferentiableAt
  have hidd : MDifferentiable (𝓡 2) (𝓡 2) (id : Surface.standard g → Surface.standard g) :=
    mdifferentiable_id
  have h1 : (Manifold.lineOrientation.prod (Surface.standardOrientation g)).Preserves
      ((-Manifold.lineOrientation).prod (Surface.standardOrientation g))
      (Prod.map (fun t : ℝ => -t) id) :=
    Manifold.Orientation.Preserves.prodMap hneg
      (fun x => Manifold.Orientation.preservesAt_id _ x) hnegd hidd
  have h2 : ((-Manifold.lineOrientation).prod (Surface.standardOrientation g)).Preserves
      ((Surface.standardOrientation g).prod (-Manifold.lineOrientation)) Prod.swap :=
    Manifold.Orientation.preserves_prod_swap_of_even _ _ (by simp)
  have h3 : ((Surface.standardOrientation g).prod Manifold.lineOrientation).Preserves
      (Manifold.Orientation.euclidean 3) (QuantumRep.standardThickening g δ) :=
    QuantumRep.preserves_standardThickening g hδ hbij
  intro p
  have h4 : ((Surface.standardOrientation g).prod (-Manifold.lineOrientation)).PreservesAt
      (-(Manifold.Orientation.euclidean 3)) (QuantumRep.standardThickening g δ)
      (Prod.swap (Prod.map (fun t : ℝ => -t) id p)) := by
    rw [Manifold.Orientation.prod_neg]
    exact (h3 _).neg
  have hd1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2))
      (Prod.map (fun t : ℝ => -t) (id : Surface.standard g → Surface.standard g)) p :=
    (hnegd p.1).prodMap (hidd p.2)
  have hd2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (Prod.swap : ℝ × Surface.standard g → Surface.standard g × ℝ)
      (Prod.map (fun t : ℝ => -t) id p) :=
    mdifferentiableAt_snd.prodMk mdifferentiableAt_fst
  have h5 := Manifold.Orientation.PreservesAt.comp (h2 _) (h1 p) hd2 hd1
  exact Manifold.Orientation.PreservesAt.comp h4 h5
    ((QuantumRep.contMDiff_standardThickening g δ).mdifferentiableAt (by simp))
    (hd2.comp p hd1)

/-- **The standard surface is the oriented boundary of the standard handlebody**: there is a bordism
`W` from the empty surface to the standard surface of genus `g`, with a smooth injective map `j`
onto the standard smooth handlebody in three-space, which preserves orientation inside `W` and is on
the end of `W` the inclusion of the standard surface. -/
theorem exists_handlebody_bordism (g : ℕ) :
    ∃ (W : BordismB (BordismB.ClosedOrientedManifold.empty 2) (standardSurface g))
      (j : W.carrier → EuclideanSpace ℝ (Fin 3)),
      ContMDiff (𝓡∂ (2 + 1)) (𝓡 3) ∞ j ∧ Injective j ∧ range j = Manifold3.smoothHandlebody g ∧
        (∀ w ∈ (𝓡∂ (2 + 1)).interior W.carrier,
          W.orientation.PreservesAt (Manifold.Orientation.euclidean 3) j w) ∧
        ∀ x : Surface.standard g, j (W.outEnd x) = x := by
  have hc : CompactSpace (Surface.standard g) :=
    isCompact_iff_compactSpace.1 (Surface.isCompact_standard g)
  let L : BordismB.ClosedOrientedManifold 2 :=
    { carrier := Surface.standard g, orientation := Surface.standardOrientation g }
  obtain ⟨δ, hδ, hinj, hbij⟩ := QuantumRep.exists_pos_standardThickening g
  have ho := preserves_push g hδ hbij
  set X := Manifold.OverHalfSpace 3 (EuclideanSpace ℝ (Fin 3))
  set e : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ X :=
    Manifold.OverHalfSpace.diffeomorph 3 (EuclideanSpace ℝ (Fin 3)) ∞ with he
  set oX : Manifold.Orientation (𝓡∂ 3) X :=
    Manifold.OverHalfSpace.orientation 3 (Manifold.Orientation.euclidean 3) with hoX
  let β₁ : ℝ × (BordismB.ClosedOrientedManifold.empty 2).carrier → X := fun q => isEmptyElim q.2
  let β₂ : ℝ × L.carrier → X := fun q => e (push g δ q)
  have hβd : ∀ p, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ β₂ p := fun p =>
    (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (BoundarylessManifold.isInteriorPoint' p)
      (Eventually.of_forall fun y => contMDiff_push y) (bijective_mfderiv_push hbij p)).comp _ _
      (e.isLocalDiffeomorph _)
  have hβi : Injective β₂ := e.injective.comp fun p q h =>
    (swapNeg g).injective (hinj h)
  have hβo : ∀ p, (Manifold.lineOrientation.prod L.orientation).PreservesAt (-oX) β₂ p := fun p =>
    Manifold.Orientation.PreservesAt.comp (g := e) (f := push g δ)
      (Manifold.ModelChange.preserves_equiv _ _ _ _).neg (ho p)
      (e.mdifferentiable (by simp) _) (contMDiff_push.mdifferentiableAt (by simp))
  have key := @BordismB.exists_of_bicollars 2 X _ inferInstance inferInstance _ oX
    (BordismB.ClosedOrientedManifold.empty 2) L β₁ β₂
    (e '' Manifold3.smoothHandlebody g) 1
  obtain ⟨W, j, hj, hjinj, hrange, hjo, -, ε, hε, -, hjε⟩ := key one_pos
    ((Manifold3.isCompact_smoothHandlebody g).image e.continuous)
    (fun x _ => BoundarylessManifold.isInteriorPoint' x)
    (fun p => isEmptyElim p.2) (fun p _ => hβd p)
    (fun p => isEmptyElim p.2) hβi.injOn
    (Set.disjoint_left.2 fun x hx => isEmptyElim (Classical.choose hx).2)
    (fun p => isEmptyElim p.2)
    (fun p _ => Manifold.Orientation.PreservesAt.halfCollar
      (hβo (Manifold.halfLineCoord p.1, p.2)) ((hβd _).contMDiffAt.mdifferentiableAt (by simp)))
    (fun p => isEmptyElim p.2)
    (fun p _ => by
      refine e.injective.mem_set_image.trans ?_
      rw [Manifold3.smoothHandlebody_eq]
      exact defect_push_le_zero_iff hδ hinj p)
    (fun y hy => by
      have h1 : y ∈ e '' frontier (Manifold3.smoothHandlebody g) := by
        have h2 := e.toHomeomorph.image_frontier (Manifold3.smoothHandlebody g)
        exact (h2.symm ▸ hy :)
      obtain ⟨z, hz, rfl⟩ := h1
      rw [Manifold3.smoothHandlebody_eq] at hz
      have hz0 : defect g z = 0 :=
        frontier_le_subset_eq (Surface.contDiff_defect g).continuous continuous_const hz
      have hzS : z ∈ Surface.standard g :=
        (Surface.isRegularLevelSet_standard g).mem_iff _ |>.2 hz0
      exact Or.inr ⟨(0, ⟨z, hzS⟩), rfl, congrArg e (push_zero g δ ⟨z, hzS⟩)⟩)
  refine ⟨W, e.symm ∘ j, e.symm.contMDiff.comp hj, e.symm.injective.comp hjinj, ?_, ?_, ?_⟩
  · rw [range_comp, hrange, ← image_comp, show (e.symm ∘ e : _ → _) = id from funext e.left_inv,
      image_id]
  · intro w hw
    obtain ⟨h1, h2⟩ := hjo w hw
    exact Manifold.Orientation.PreservesAt.comp (g := e.symm) (f := j)
      (Manifold.ModelChange.preserves_equiv_symm _ _ _ _) h2
      (e.symm.mdifferentiable (by simp) _) (h1.contMDiffAt.mdifferentiableAt (by simp))
  · intro x
    have h0 : (Manifold.halfLineMk 0).1 0 = (0 : ℝ) := by simp [Manifold.halfLineMk]
    have h1 := hjε (Manifold.halfLineMk 0, x) (h0.trans_lt hε)
    have h2 : j (W.outEnd x) = e (push g δ (0, x)) := by
      rw [← h0]
      exact h1
    show e.symm (j (W.outEnd x)) = x
    rw [h2, push_zero]
    exact e.left_inv _

end Published2
