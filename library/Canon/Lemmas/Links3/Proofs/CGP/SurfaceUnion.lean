/-
Disjoint unions of decorated surfaces: the proofs' notion and the official one.
-/
import Canon.Bridge.Proofs.CGP.State.SurfaceSum
import Canon.Lemmas.SharedLemmasB.Proofs.DecoratedSurface
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelSum

/-!
# Disjoint unions of decorated surfaces

The decorated surfaces of the proofs are the official ones with their marked points numbered:
`SharedLemmasB.DecoratedSurface.ofOther` forgets the numbers, and it is a bijection up to the order
of the points.  Under this correspondence the disjoint union of the proofs is the official one.

## Main definitions

* `relabelling`: the identity, from a surface with its marked points in another order.

## Main results

* `ofOther_disjointUnion`: the two disjoint unions are equal.
-/

open Set BordismB SharedLemmasB.DecoratedSurface
open scoped Manifold ContDiff
open Canon.DecoratedSurface (Relabelling)

noncomputable section

namespace Published3.Links.SurfaceUnion

variable {r : ℕ} [r.AtLeastTwo]

/-- Surfaces with numbered points which are diffeomorphic by the identity, with the same order of
the components, differ at most in the order of the points. -/
theorem eq_renumber {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
    [IsManifold (𝓡 2) ∞ X] [T2Space X] [CompactSpace X] {o o' : Canon.ManifoldOrientation (𝓡 2) X}
    {L L' hL hL'} {n : ℕ} {b b' : Fin n → X} (eb : b = b') {hb hb'} {k k' : ℕ}
    {p : Fin k → TangentBundle (𝓡 2) X} {p' : Fin k' → TangentBundle (𝓡 2) X}
    {hv hv' hi hi' hn hn' s s' c c' u u' hu hu'}
    (R : Relabelling
      (⟨⟨⟨X, o⟩, L, hL⟩, n, b, hb, k, p, hv, hi, hn, s, c, u, hu⟩ : Canon.DecoratedSurface r)
      ⟨⟨⟨X, o'⟩, L', hL'⟩, n, b', hb', k', p', hv', hi', hn', s', c', u', hu'⟩)
    (hR : R.toDiffeomorph = Diffeomorph.refl (𝓡 2) X ∞) :
    (⟨⟨⟨X, o'⟩, L', hL'⟩, n, b', hb', k', p', hv', hi', hn', s', c', u', hu'⟩ :
      Canon.DecoratedSurface r) =
      renumber ⟨⟨⟨X, o⟩, L, hL⟩, n, b, hb, k, p, hv, hi, hn, s, c, u, hu⟩ R.pointEquiv.symm := by
  subst eb
  revert hR
  obtain ⟨D, hD, σ, -, hp, hs, hc, hω, hL⟩ := R
  rintro rfl
  obtain rfl : o = o' := (Manifold.Orientation.toOther_eq_of_preserves
    ((Manifold.Orientation.preserves_toOther_iff (.ofOther o') (.ofOther o') id).1
      (Canon.isOrientationPreserving_id _)) hD).symm
  have hp' : ∀ i, p' i = p (σ.symm i) := fun i => by
    refine (congrArg p' (σ.apply_symm_apply i)).symm.trans ((hp (σ.symm i)).trans ?_)
    exact Bundle.TotalSpace.ext rfl (heq_of_eq (DFunLike.congr_fun (mfderiv_id (I := 𝓡 2)) _))
  let ι : C(↥(range fun i => (p' i).proj)ᶜ, ↥(range fun i => (p (σ.symm i)).proj)ᶜ) :=
    ⟨fun v => ⟨v.1, fun h => v.2 (h.imp fun i hi =>
      (congrArg Bundle.TotalSpace.proj (hp' i)).trans hi)⟩, continuous_subtype_val.subtype_mk _⟩
  refine otherSurface_eq (hL.trans (Submodule.ext fun u => ?_)) (funext hp') (funext fun i => ?_)
    (funext fun i => ?_) ι (fun _ => rfl) (fun _ h => h) ?_
  · rw [Submodule.mem_comap]
    convert Iff.rfl using 2
    exact AddMonoidHom.ext fun a => (congrArg u (Canon.singularHomologyMap_id a)).symm
  · exact (congrArg s' (σ.apply_symm_apply i)).symm.trans (hs (σ.symm i))
  · exact (congrArg c' (σ.apply_symm_apply i)).symm.trans (hc (σ.symm i))
  · exact (hω ((renumberCompl _ σ.symm).comp ι) (fun _ h => h) fun _ => rfl).symm.trans
      (Canon.RelativeCohomologyOne.map_map _ _ _ _ _).symm

/-- A surface with its points in another order is diffeomorphic to it by the identity. -/
def relabelling (A : Canon.DecoratedSurface r) {k : ℕ} (σ : Fin k ≃ Fin A.numPoints) :
    Relabelling (renumber A σ) A where
  toDiffeomorph := Diffeomorph.refl _ _ _
  preserves := Canon.isOrientationPreserving_id _
  pointEquiv := σ
  range_basePoint := image_id _
  point_eq p := Bundle.TotalSpace.ext rfl
    (heq_of_eq (DFunLike.congr_fun (mfderiv_id (I := 𝓡 2)) _).symm)
  sign_eq _ := rfl
  colour_eq _ := rfl
  omega_eq g h hg := by
    refine (Canon.RelativeCohomologyOne.map_map _ _ _ _ _).trans ?_
    exact Canon.DecoratedSurface.map_omega_of_val _ _ hg
  lagrangian_eq := (Relabelling.refl A).lagrangian_eq

/-- **Disjoint unions agree.** With the numbers of the marked points forgotten, the disjoint union
of the proofs is the official disjoint union. -/
theorem ofOther_disjointUnion (A B : Canon.DecoratedSurface r) :
    ofOther (A.disjointUnion B) = (ofOther A).sum (ofOther B) := by
  have key : ∀ A : Canon.DecoratedSurface r, ∃ R : Relabelling (ofOther A).toOther A,
      HEq R.toDiffeomorph (Diffeomorph.refl (𝓡 2) A.surface.carrier ∞) := fun A =>
    toOther_ofOther A ▸ ⟨relabelling A (order A), HEq.rfl⟩
  obtain ⟨R, hR⟩ := key A
  obtain ⟨R', hR'⟩ := key B
  have h := eq_renumber (r := r) ?_ (((ofOther A).toOtherSum (ofOther B)).trans (R.sum R')) ?_
  · exact (congrArg ofOther h).trans ((ofOther_renumber _ _).trans (ofOther_toOther _))
  · refine funext fun i => ?_
    obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective i
    · refine ((ofOther A).sumBase_castAdd (ofOther B) a).trans ?_
      exact (congrArg (Sum.map A.basePoint B.basePoint)
        (finSumFinEquiv.symm_apply_apply (Sum.inl a))).symm
    · refine ((ofOther A).sumBase_natAdd (ofOther B) b).trans ?_
      exact (congrArg (Sum.map A.basePoint B.basePoint)
        (finSumFinEquiv.symm_apply_apply (Sum.inr b))).symm
  · refine Diffeomorph.ext fun x => ?_
    rcases x with a | b
    · exact congrArg (fun D : A.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ A.surface.carrier =>
        (Sum.inl (D a) : A.surface.carrier ⊕ B.surface.carrier)) (eq_of_heq hR)
    · exact congrArg (fun D : B.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ B.surface.carrier =>
        (Sum.inr (D b) : A.surface.carrier ⊕ B.surface.carrier)) (eq_of_heq hR')

end Published3.Links.SurfaceUnion
