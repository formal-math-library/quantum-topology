/-
Disjoint unions of bordisms: those of the proofs and the official ones.
-/
import Canon.Lemmas.Links2.Proofs.Bordism.Cylinder
import Canon.Published2.Bordism.DisjointUnion
import Canon.Published2.Bordism.Reparametrise

/-!
# Disjoint unions of bordisms

The disjoint union of two bordisms of the proofs is, by the identity of the points, the official
disjoint union of the two official bordisms, in every dimension.

## Main definitions

* `Published2.Links.Bordism.sumRefl`: the identity between the official disjoint union of two closed
  manifolds and that of the proofs.

## Main results

* `Published2.Links.Bordism.sum_official_equiv`: the two disjoint unions of bordisms are equivalent.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Published2.Links.Bordism

open BordismB.ClosedOrientedManifold (ofOther)
open Published2.Bordism (disjointUnion reparamIn reparamOut)

variable {m : ℕ} {X Y X' Y' : Canon.ClosedOrientedManifold m}

/-- The identity from the official disjoint union of two closed manifolds to the disjoint union of
the proofs. -/
def sumRefl (X X' : Canon.ClosedOrientedManifold m) :
    ((ofOther X).sum (ofOther X')).carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯
      (ofOther (X.disjointUnion X')).carrier :=
  Diffeomorph.refl (𝓡 m) (X.carrier ⊕ X'.carrier) ∞

/-- The identity between the two disjoint unions preserves the orientations. -/
theorem preserves_sumRefl (X X' : Canon.ClosedOrientedManifold m) :
    ((ofOther X).sum (ofOther X')).orientation.Preserves
      (ofOther (X.disjointUnion X')).orientation (sumRefl X X') := by
  have h : (ofOther (X.disjointUnion X')).orientation =
      (ofOther X).orientation.sum (ofOther X').orientation :=
    Manifold.Orientation.otherEquiv.injective
      (BordismB.ClosedOrientedManifold.toOther_sum_orientation (ofOther X) (ofOther X')).symm
  rw [h]
  exact Manifold.Orientation.preserves_diffeomorph_refl _

variable (W : Canon.Bordism X Y) (W' : Canon.Bordism X' Y')

/-- The sum of the identities of two bordisms onto the official bordisms. -/
def sumOfficial :
    (W.carrier ⊕ W'.carrier) ≃ₘ^∞⟮Canon.collarModel m, 𝓡∂ (m + 1)⟯
      ((official W).sum (official W')).carrier where
  toEquiv := Equiv.sumCongr (officialPoint W) (officialPoint W')
  contMDiff_toFun := ContMDiff.sumElim
    (ContMDiff.inl.comp (officialDiffeomorph W).contMDiff)
    (ContMDiff.inr.comp (officialDiffeomorph W').contMDiff)
  contMDiff_invFun := ContMDiff.sumElim
    (ContMDiff.inl.comp (officialDiffeomorph W).symm.contMDiff)
    (ContMDiff.inr.comp (officialDiffeomorph W').symm.contMDiff)

/-- The official disjoint union of two bordisms onto the disjoint union of the proofs. -/
def sumDiffeomorph :
    ((official W).sum (official W')).carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯
      (official (W.sum W')).carrier :=
  (sumOfficial W W').symm.trans (officialDiffeomorph (W.sum W'))

/-- The sign `(-1) ^ m` commutes with disjoint unions of orientations. -/
theorem signed_sum {E H P Q : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I 1 P]
    [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I 1 Q] (o : Manifold.Orientation I P)
    (o' : Manifold.Orientation I Q) : signed m (o.sum o') = (signed m o).sum (signed m o') := by
  rcases Nat.even_or_odd m with hm | hm
  · simp only [signed_of_even hm]
  · simp only [signed_of_odd hm, Manifold.Orientation.neg_sum]

/-- The orientation of a disjoint union in the proofs is the sum of the two orientations. -/
theorem ofOther_sum :
    Manifold.Orientation.ofOther (W.sum W').orientation =
      (Manifold.Orientation.ofOther W.orientation).sum
        (Manifold.Orientation.ofOther W'.orientation) :=
  congrArg Manifold.Orientation.ofOther (Manifold.Orientation.toOther_sum
    (Manifold.Orientation.ofOther W.orientation) (Manifold.Orientation.ofOther W'.orientation)).symm

/-- The map between the two disjoint unions preserves the orientations. -/
theorem preserves_sumDiffeomorph :
    ((official W).sum (official W')).orientation.Preserves (official (W.sum W')).orientation
      (sumDiffeomorph W W') := fun p =>
  (preserves_officialDiffeomorph (W.sum W') _).comp
    (((congrArg (signed m) (ofOther_sum W W')).trans (signed_sum _ _)).symm ▸
      Manifold.Orientation.Preserves.sumMap (preserves_officialDiffeomorph_symm W)
        (preserves_officialDiffeomorph_symm W') p)
    ((officialDiffeomorph (W.sum W')).mdifferentiable (by simp) _)
    ((sumOfficial W W').symm.mdifferentiable (by simp) _)

/-- **Disjoint unions of bordisms.**  The official disjoint union of two bordisms is equivalent to
the disjoint union of the proofs, in every dimension. -/
theorem sum_official_equiv :
    (reparamOut (disjointUnion (official W) (official W')) (sumRefl Y Y')
      (preserves_sumRefl Y Y')).Equiv
      (reparamIn (official (W.sum W')) (sumRefl X X') (preserves_sumRefl X X')) :=
  ⟨sumDiffeomorph W W', preserves_sumDiffeomorph W W',
    ⟨1, one_pos, fun ⟨_, x⟩ _ => by rcases x with x | x <;> rfl⟩,
    ⟨1, one_pos, fun ⟨_, x⟩ _ => by rcases x with x | x <;> rfl⟩⟩

end Published2.Links.Bordism

end
