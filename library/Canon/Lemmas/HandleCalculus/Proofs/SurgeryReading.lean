/-
Framed links off the cores of a surgery, read in the space surgered.
-/
import Canon.Other.Proofs.Lemmas.Knot.SphereChart
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.Pieces
import Canon.Other.Proofs.Manifold.Surgery.Gluing

/-!
# Reading a framed link through a surgery gluing

The complement of a link in space is open, not empty, and mapped by the exterior map of a surgery
gluing injectively and with bijective differentials.  So a framed link of the surgered manifold
that stays in the image of this complement is the image of a framed link of space.

## Main results

* `HandleCalculus.exists_framedLink_tangentMap_eq`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open Canon (Link FramedLink ManifoldOrientation SphereThree toSphereThree)

namespace HandleCalculus

/-- A framed link of a surgered manifold whose points come from space off the surgery link is
the image of a framed link of space off that link. -/
theorem exists_framedLink_tangentMap_eq {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : ManifoldOrientation (𝓡 3) M} {F : Link}
    {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
    {σ : Fin F.numComponents → ℝ × ℂ → M}
    (g : F.IsSurgeryGluing o τ ψ σ) (L : FramedLink (𝓡 3) M)
    (hL : ∀ i t, ∃ x ∉ F.image, ψ (toSphereThree x) = (L.band i t).proj) :
    ∃ (R : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
      (ι : Fin L.numComponents ≃ Fin R.numComponents), Disjoint R.image F.image ∧
      ∀ j t, L.band j t = tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (R.band (ι j) t) := by
  have hF : IsCompact F.image := isCompact_iUnion fun i =>
    (F.periodic i).compact_of_continuous one_ne_zero (F.smooth i).continuous
  let U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) := ⟨F.imageᶜ, hF.isClosed.isOpen_compl⟩
  have : Nonempty U := (nonempty_compl.2 hF.ne_univ).to_subtype
  have hv := fun x : U => ManifoldOrientation.bijective_differential_val (I := 𝓡 3) U x
  have hoff : ∀ x : U, toSphereThree x.1 ∉ F.sphereImage := fun x hx =>
    x.2 (Canon.toSphereThree_injective.mem_set_image.1 hx)
  have hloc : ∀ x : U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (ψ ∘ toSphereThree) x.1 := fun x =>
    (Canon.isLocalDiffeomorphAt_of_injOn isOpen_univ Canon.contMDiff_toSphereThree.contMDiffOn
      Canon.toSphereThree_injective.injOn
      (fun y _ => (Canon.preservesOrientationAt_toSphereThree y).bijective)
      (mem_univ x.1)).comp _ _ (g.exterior_localDiffeomorph _ (hoff x))
  have hval : ContMDiff (𝓡 3) (𝓡 3) ∞ (Subtype.val : U → EuclideanSpace ℝ (Fin 3)) :=
    contMDiff_subtype_val
  have hd : ∀ x : U,
      Bijective (mfderiv (𝓡 3) (𝓡 3) ((ψ ∘ toSphereThree) ∘ (Subtype.val : U → _)) x) :=
    fun x => by
      rw [mfderiv_comp x ((hloc x).mdifferentiableAt (by simp))
        (hval.mdifferentiableAt (by simp))]
      exact (Canon.bijective_differential (hloc x) (by simp)).comp (hv x)
  obtain ⟨R, e, he⟩ := L.exists_pull
    (j := (ψ ∘ toSphereThree) ∘ (Subtype.val : U → _))
    (fun x => (hloc x).contMDiffAt.comp x (hval x))
    (fun x y h => Subtype.ext <|
      Canon.toSphereThree_injective (g.exterior_injective (hoff x) (hoff y) h))
    hd fun y hy => by
      obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hy
      obtain ⟨x, hx, hxy⟩ := hL i t
      exact ⟨⟨x, hx⟩, hxy⟩
  refine ⟨R.map hval Subtype.val_injective fun x => (hv x).1, e,
    disjoint_left.2 fun y hy => ?_, fun j t => ?_⟩
  · obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hy
    exact (R.band i t).proj.2
  · exact (he j t).symm.trans (tangentMap_comp_at _ ((hloc _).mdifferentiableAt (by simp))
      (hval.mdifferentiableAt (by simp)))

end HandleCalculus

end
