/-
The map of a cylinder is onto on homology.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.CylinderModel
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.ExistsMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Idempotent
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.OfficialMaps
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.SlabPath
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.ThinSlab
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Inverses

/-!
# Maps of cylinders are onto

The monopoles on a cylinder whose perturbation vanishes on a thin slab have a triangular matrix with
signs on the diagonal.  So the map of the cylinder is onto on homology.

## Main result

* `FurtherProofs.MonopoleKnot.Bordism.IsCylinder.exists_isMap`: a map of a cylinder which agrees
  with an invertible one on homology.
-/

open scoped Manifold ContDiff
open Set Manifold
open FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.Bordism.IsCylinder

open InstantonKnot

variable {m : ℕ} {Y : Fin m → FramedSlice} {X : Bordism Y Y}
  {c : ∀ i, OpenPartialHomeomorph (ℝ × (Y i).Slice) X.Space}

/-- **The map of a cylinder** agrees on homology with a map which is onto. -/
theorem exists_isMap (h : X.IsCylinder c) {σ : X.SignSystem}
    {o₀ : ∀ {Y : FramedSlice} (N : Y.FloerData), N.toSliceDatum.Signs} (hσ : σ.IsOfficial o₀)
    (ho₀ : ∀ {Y : FramedSlice} (N : Y.FloerData), N.IsOfficial (o₀ N))
    {N : ∀ i, (Y i).FloerData} (S : X.Structure N N) : ∃ f g, S.IsMap σ f ∧
      AgreeOnHomology (boundary N) (boundary N) f g ∧ Function.Surjective g := by
  obtain ⟨M, hM⟩ := h.exists_model N
  obtain ⟨P, hP1, hP, hPn, hr⟩ := M.exists_isRegularOver
  have hi := X.isInnerDiffeomorphism_refl.toIsDiffeomorphism
  obtain ⟨τ, hτ⟩ := hσ hi M
  choose f hf using fun i => (N i).toSliceDatum.exists_isHeight
  obtain ⟨w, hw, b, hb, η, hη, ⟨δ, hδ, hw0⟩, hw1, hQ, hQ'⟩ := hM.exists_triangular
    (fun i => (N i).isRegular) (by simp) hf
  have h1 {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
      {P : M.bundle.Family Λ} (hP : P.IsCylindrical M.ends) : τ.signs hP = σ.sign hi M hP :=
    funext (hτ hP)
  have h2 := agreeOnHomology_of_isCylinder hM (by simp) τ
    (fun hR => Bordism.IsCoherent.hasLosses (τ.isCoherent _) ho₀ hR (by simp)) hP hP1 hPn hr hw hδ
      hw0 hw1 hb hη hQ
  rw [h1 hP.isCylindrical] at h2
  obtain ⟨h3, h4⟩ := hQ' ((hM.isOn_family hw hw1).addForm hb hη).isCylindrical τ
  have (i : Fin m) : Finite (N i).CriticalClass := (N i).isRegular.finite_criticalClass
  have h5 {x y : ∀ i, (N i).CriticalClass} {z} (hx : ∀ i, z (.inl i) = x i)
      (hy : ∀ i, z (.inr i) = y i) :
      τ.number ((hM.isOn_family hw hw1).addForm hb hη).isCylindrical univ z =
        τ.number ((hM.isOn_family hw hw1).addForm hb hη).isCylindrical univ (limits x y) :=
    congrArg _ (funext (Sum.rec hx hy))
  exact ⟨_, _, Structure.isMap_of_isEquiv σ (h.isEquiv _ S) hP hr, h2,
    (bijective_mapOfMatrix (h := fun x => ∑ i, f i (x i))
      (fun x y hxy => h3 x y ((h5 (fun _ => rfl) fun _ => rfl).trans_ne hxy))
      fun x => (h4 x).imp (h5 (fun _ => rfl) fun _ => rfl).symm.trans
        (h5 (fun _ => rfl) fun _ => rfl).symm.trans).2⟩

end FurtherProofs.MonopoleKnot.Bordism.IsCylinder
