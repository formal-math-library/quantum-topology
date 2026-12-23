import Canon.FusionFieldTheory.Framed.Proofs.Converse.Main
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.EdgeClass
import Canon.Lemmas.HigherFusion.GappedBoundary.FusEmbeddingPoint

/-!
# Module categories in a part with duals

Let a union of path components of the 3-category of finite tensor categories have duals.  Its arrows
compose, and a bimodule category out of `Vect` whose class lies in it is semisimple.

## Main results

* `FusionFieldTheory.isImageClass_comp`: composites of arrows of a union of path components.
* `FusionFieldTheory.isSemisimple_of_isImageClass`: bimodule categories out of `Vect`.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open CobordismLow.DualLink FusionFieldTheory.Dualizable

open scoped MonoidalCategory

namespace FusionFieldTheory

/-- Two arrows whose classes of 1-morphisms come from a union of path components have a composite
that is the image of an arrow. -/
theorem isImageClass_comp {X Y : NUpleSimplicialSpace.{0} 3} {f : X ⟶ Y}
    (hX : IsCompleteNFoldSegal X) (hY : IsCompleteNFoldSegal Y)
    (hf : ∀ K, IsComponentInclusion (f.app K)) {x y z : Y.Obj}
    {φ : hoCat.mk x ⟶ hoCat.mk y} {ψ : hoCat.mk y ⟶ hoCat.mk z}
    (hφ : edgeClassOf hY φ ∈ Set.range (SSet.mapπ₀ (f.app (op edgeIndex))))
    (hψ : edgeClassOf hY ψ ∈ Set.range (SSet.mapπ₀ (f.app (op edgeIndex)))) :
    IsImageClass f (φ ≫ ψ) := by
  have ends : ∀ {x y : Y.Obj} {φ : hoCat.mk x ⟶ hoCat.mk y} (i : Fin 2),
      edgeClassOf hY φ ∈ Set.range (SSet.mapπ₀ (f.app (op edgeIndex))) →
        ∃ z, objMap f z = ![x, y] i := by
    rintro x y φ i ⟨c, hc⟩
    obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective c
    have h := endVertex_edgeClassOf hY φ i
    rw [← hc, SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
    refine ((hf _).mem_range_of_π₀_eq h).1 ⟨(X.map (endVertex i).op).app (op ⦋0⦌) w, ?_⟩
    exact congrArg (fun t => t.app (op ⦋0⦌) w) (f.naturality (endVertex i).op)
  have back : ∀ p, (Y.map (columnIndex.inv.app ⦋1⦌).op).app (op ⦋0⦌)
      ((Y.map (columnIndex.hom.app ⦋1⦌).op).app (op ⦋0⦌) p) = p := fun p => by
    rw [← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp, Iso.inv_hom_id_app, op_id,
      Y.map_id]
    rfl
  have lift : ∀ {x y : X.Obj} (φ : hoCat.mk (objMap f x) ⟶ hoCat.mk (objMap f y)),
      edgeClassOf hY φ ∈ Set.range (SSet.mapπ₀ (f.app (op edgeIndex))) →
        ∃ g : hoCat.mk x ⟶ hoCat.mk y, (hoCat.map f).map g = φ := by
    rintro x y φ ⟨c, hc⟩
    obtain ⟨a, rfl⟩ := exists_homMk_eq hY φ
    obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective c
    rw [SSet.mapπ₀_mk, edgeClassOf, arrowClass_homMk] at hc
    obtain ⟨w', hw'⟩ := ((hf _).mem_range_of_π₀_eq (hc.trans (SSet.mapπ₀_mk _ _))).1 ⟨w, rfl⟩
    obtain ⟨b, rfl⟩ := HigherFusion.exists_homSpaceMapOfEq_eq f rfl rfl hf a
      ⟨(X.map (columnIndex.inv.app ⦋1⦌).op).app (op ⦋0⦌) w',
        (congrArg (fun t => t.app (op ⦋0⦌) w') (f.naturality (columnIndex.inv.app ⦋1⦌).op)).trans
          ((congrArg ((Y.map (columnIndex.inv.app ⦋1⦌).op).app (op ⦋0⦌)) hw').trans (back _))⟩
    exact ⟨hoCat.homMk b, hoCat.map_map_homMk f b⟩
  obtain ⟨x, rfl⟩ : ∃ w, objMap f w = x := ends 0 hφ
  obtain ⟨y, rfl⟩ : ∃ w, objMap f w = y := ends 1 hφ
  obtain ⟨z, rfl⟩ : ∃ w, objMap f w = z := ends 1 hψ
  obtain ⟨g, rfl⟩ := lift φ hφ
  obtain ⟨h, rfl⟩ := lift ψ hψ
  obtain ⟨a, ha⟩ := exists_homMk_eq hX (g ≫ h)
  exact ⟨x, z, a, 𝟙 _, 𝟙 _, inferInstance, inferInstance,
    ((hoCat.map f).map_comp g h).symm.trans ((congrArg (hoCat.map f).map ha.symm).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm)⟩

variable {k : Type} [Field k] [PerfectField k] {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {ι : D ⟶ A}

/-- **Module categories of a part with duals are semisimple.**  Let `ι` include a union of path
components that has duals. A bimodule category out of `Vect` whose class is the image of an arrow is
semisimple. -/
theorem isSemisimple_of_isImageClass (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K))
    (hD : IsSymmetricMonoidalComplete D) (hd : HasDuals D) {E : FinTensorCat.{0, 0, 1} k}
    (N : FinBimodCat k (FinTensorCat.vect k) E)
    (hN : IsImageClass (ι.app (1 : ℕ)) (oneClass P N)) : IsSemisimple N.carrier := by
  have hj : AdmitsAdjoints 1 (D.obj (1 : ℕ)) := hd.2 1 one_pos (by norm_num)
  have hd₂ : AdmitsAdjoints 2 (D.obj (1 : ℕ)) := hd.2 2 two_pos (by norm_num)
  obtain ⟨M, GF, c, η, hη, hU⟩ :=
    exists_isUniversal_of_isImageClass_left P (hD.2 _) (hι _) hj N hN
  have key := @exists_adjunction_oneHom_of_mem_range 0 (D.obj (1 : ℕ)) (A.obj (1 : ℕ))
  dsimp only [Nat.reduceAdd] at key
  obtain ⟨g, ⟨adj⟩⟩ := key P.complete (hι _) hd₂ (x := P.obj (FinTensorCat.vect k))
    (y := P.obj (FinTensorCat.vect k)) (isCompleteNFoldSegal_oneHom P _ _)
    (Converse.loopsConnected_idPoint_pairs_vect P)
    (M := P.one (FinBimodCat.regular (FinTensorCat.vect k))) (N := P.one GF) (P.two η)
    (mem_range_of_isOverImage P (ι.app (1 : ℕ)) η hη)
  exact isSemisimple_left ((Dualizable.twoTransfer P
    ![FinBimodCat.regular (FinTensorCat.vect k), GF]).projective_unit_of_adjunction η adj) hU

end FusionFieldTheory
