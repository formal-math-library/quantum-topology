/-
The state space of a triangulated extended surface with the opposite orientation.
-/
import Canon.Lemmas.FurtherNotions.TuraevViro.MirrorClosure
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TubeBijective
import Canon.TensorCat.DrinfeldCenter.Rigid

/-!
# The state space of the opposite surface is the dual space

The state space of a triangulated extended surface with the opposite orientation and the dual
colours is dual to the state space of the surface.

## Main results

* `FurtherNotions.MirrorSurface.finrank_unit_hom_discWord`: the two words of a disc are in duality.
* `FurtherNotions.MirrorSurface.nonempty_dual_space`: the two state spaces are in duality.
-/

open CategoryTheory MonoidalCategory TensorCat StringNet TuraevViro PreAbstractSimplicialComplex

universe w v u

noncomputable section

namespace FurtherNotions.MirrorSurface

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]

/-- The vertex colours of a disc coloured by the dual of `Z`, with the sides in the opposite order,
are dual to those of the disc coloured by `Z`. -/
theorem finrank_unit_hom_discWord (Z : DrinfeldCenter C) {W W' : C} (p : ExactPairing W W') :
    Module.finrank k (𝟙_ C ⟶ discWord (some (Zᘁ : DrinfeldCenter C)) W') =
      Module.finrank k (𝟙_ C ⟶ discWord (some Z) W) := by
  let A := (DrinfeldCenter.forget C).obj Z
  change Module.finrank k (𝟙_ C ⟶ (Aᘁ : C) ⊗ W') = Module.finrank k (𝟙_ C ⟶ A ⊗ W)
  obtain ⟨e, -⟩ := exists_linearEquiv_dual_unit_hom (k := k) (A ⊗ W) (W' ⊗ (Aᘁ : C))
  rw [(rotateHom k (Aᘁ : C) W').finrank_eq, e.finrank_eq, Subspace.dual_finrank_eq]

variable {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)} {P P' : Set (Fin 3 → Fin n)}
  {v : ι → Fin n}

/-- **The state space of the opposite surface is the dual space.**  With the mirror image of the
closure by discs and the dual colours of the discs, the state space is dual to the state space of
the surface. -/
theorem nonempty_dual_space_mirrorClosure (S : DiscClosure K P v)
    (hP : ∀ t : K.OrdTriangle, ![t.1.1, t.1.2.1, t.1.2.2] ∈ P' ↔ ![t.1.1, t.1.2.1, t.1.2.2] ∉ P)
    (Y : ι → DrinfeldCenter C) :
    Nonempty ((mirrorClosure S hP).space k (fun j => ((Y j)ᘁ : DrinfeldCenter C)) ≃ₗ[k]
      Module.Dual k (S.space k Y)) := by
  classical
  set S' := mirrorClosure S hP
  have : Finite ι := Finite.of_injective S.discBase fun i j h => Sum.inr_injective
    ((S.face_discBase i).symm.trans ((congrArg _ h).trans (S.face_discBase j)))
  have : Finite K.OrdEdge := Finite.of_surjective _ S.toMap.edge_surjective
  have : Finite (K.OrdTriangle ⊕ ι) := Finite.of_surjective _ S.toMap.face_surjective
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ := Fintype.ofFinite K.OrdEdge
  let _ := Fintype.ofFinite (K.OrdTriangle ⊕ ι)
  let _ := Fintype.ofFinite (SimpleClass C)
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have h := ShortProofs.TuraevViroExtended.finite_and_finrank_extendedStateSpace k S.orientation S.base (S.colours Y)
  have h' := ShortProofs.TuraevViroExtended.finite_and_finrank_extendedStateSpace k S'.orientation S'.base
    (S'.colours fun j => ((Y j)ᘁ : DrinfeldCenter C))
  have := h.1
  have := h'.1
  refine FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (h'.2.trans ?_)
  rw [Subspace.dual_finrank_eq]
  refine Eq.trans (Finset.sum_congr rfl fun l _ => Finset.prod_congr rfl fun f _ => ?_) h.2.symm
  have hmirror := fun d => nonempty_exactPairing_boundaryWord_mirror S.toMap S.orientation
    (M' := S'.toMap) rfl rfl rfl S'.orientation rfl (fun e => (l e).out) d
  rcases f with t | j
  · obtain ⟨T⟩ := nonempty_linearEquiv_hom_boundaryWord k S'.toMap S'.orientation
      (base := S'.base.1) (base' := fun _ => S.rot (S.base.1 (Sum.inl t))) (fun e => (l e).out)
      (Sum.inl t) ((mirror_face_rot S _).trans ((S.base.2 _).trans (S'.base.2 _).symm))
    exact T.finrank_eq.trans (finrank_unit_hom_boundaryWord_mirror k S.toMap S.orientation
      (M' := S'.toMap) rfl rfl rfl S'.orientation rfl (fun e => (l e).out) _)
  · obtain ⟨p⟩ := hmirror (S.discBase j)
    exact finrank_unit_hom_discWord k (Y j) p

variable {N : BordismB.ClosedOrientedManifold 1} {reversed : Bool}
  {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N} {p : ι → N.carrier}

/-- **The space of an extended surface with the opposite orientation.**  With the same triangulation
and the dual colours of the discs, the state space is dual to the state space of the surface. -/
theorem nonempty_dual_space (T : SurfaceTriangulation reversed S p)
    (T' : SurfaceTriangulation (!reversed) S p) (h : T'.triangulation = T.triangulation)
    (Y : ι → DrinfeldCenter C) :
    Nonempty (T'.closure.space k (fun j => ((Y j)ᘁ : DrinfeldCenter C)) ≃ₗ[k]
      Module.Dual k (T.closure.space k Y)) := by
  obtain rfl : T' = mirrorTriangulation T := surfaceTriangulation_ext h
  exact nonempty_dual_space_mirrorClosure k T.closure (mem_positive_iff T) Y

end FurtherNotions.MirrorSurface
