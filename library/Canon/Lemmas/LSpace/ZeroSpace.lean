import Canon.Lemmas.FoundationalLemmas.SAlgebra.ActionLaws

/-!
# The action of the linear isometries on the zeroth space of an `𝕃`-spectrum

An isometry `k` carries the zeroth space `E(0)` of an `𝕃`-spectrum `E` to `E(k0) = E(0)`. So the
monoid of the linear isometries acts on `E(0)`. The action is continuous along compact spaces.

## Main definitions

* `ComplementaryLemmas.zeroAct`: the action of an isometry on the zeroth space.

## Main results

* `ComplementaryLemmas.zeroAct_id`, `ComplementaryLemmas.zeroAct_comp`: it is an action of the monoid.
* `ComplementaryLemmas.continuous_zeroAct`: it is continuous along compact spaces.
* `ComplementaryLemmas.map_zeroAct`: maps of `𝕃`-spectra commute with it.
-/

universe u v

open CategoryTheory CoordinateFree FoundationalLemmas
open CoordinateFree.IndexingSet (mapIsometry)

noncomputable section

namespace ComplementaryLemmas

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : LinearIsometriesMonad.{u, v} U}

variable (U) in
/-- The zero subspace of `U` as an index. -/
abbrev bottomLevel : (IndexingSet.univ : IndexingSet U) :=
  ⟨⊥, (inferInstance : FiniteDimensional ℝ (⊥ : Submodule ℝ U))⟩

/-- An isometry carries the zero subspace to itself. -/
theorem mapIsometry_bottomLevel (k : U →ₗᵢ[ℝ] U) :
    mapIsometry k (bottomLevel U) = bottomLevel U :=
  Subtype.ext (Submodule.map_bot _)

/-- An isometry carries the zero subspace into itself. -/
theorem mapIsometry_bottomLevel_le (k : U →ₗᵢ[ℝ] U) :
    (mapIsometry k (bottomLevel U)).1 ≤ (bottomLevel U).1 :=
  (Submodule.map_bot _).le

/-- A structure map between equal levels is the identity at the zero vector. -/
theorem structureMap_heq (X : Prespectrum.{u, v} (IndexingSet.univ : IndexingSet U))
    {V W : (IndexingSet.univ : IndexingSet U)} (e : V = W) (h : V.1 ≤ W.1) (x : X.space V) :
    X.structureMap V W h (x, OnePoint.some 0) ≍ x := by
  subst e
  exact heq_of_eq (X.structureMap_self V x)

variable (M : LSpectrum 𝕃)

/-- The action of an isometry `k` on the zeroth space of an `𝕃`-spectrum, `x ↦ kx` in the level
`k0 = 0`. -/
def zeroAct (k : LinearIsometrySpace U U) (x : M.A.obj.space (bottomLevel U)) :
    M.A.obj.space (bottomLevel U) :=
  M.A.obj.structureMap _ _ (mapIsometry_bottomLevel_le k.toLinearIsometry)
    (LSpectrum.act M k _ x, OnePoint.some 0)

/-- On the zeroth space an isometry acts as it does on all levels. -/
theorem zeroAct_heq (k : LinearIsometrySpace U U) (x : M.A.obj.space (bottomLevel U)) :
    zeroAct M k x ≍ LSpectrum.act M k _ x :=
  structureMap_heq _ (mapIsometry_bottomLevel _) _ _

/-- The identity acts trivially on the zeroth space. -/
theorem zeroAct_id (x : M.A.obj.space (bottomLevel U)) :
    zeroAct M ⟨LinearIsometry.id⟩ x = x :=
  eq_of_heq ((zeroAct_heq M _ x).trans (SAlgebra.act_id M _ x))

/-- The isometries act on points of equal levels alike. -/
theorem act_heq (k : LinearIsometrySpace U U) {V W : (IndexingSet.univ : IndexingSet U)}
    (e : V = W) {x : M.A.obj.space V} {y : M.A.obj.space W} (h : x ≍ y) :
    LSpectrum.act M k V x ≍ LSpectrum.act M k W y := by
  subst e
  rw [eq_of_heq h]

/-- Composites act on the zeroth space by composition. -/
theorem zeroAct_comp (g h : LinearIsometrySpace U U) (x : M.A.obj.space (bottomLevel U)) :
    zeroAct M ⟨g.toLinearIsometry.comp h.toLinearIsometry⟩ x = zeroAct M g (zeroAct M h x) :=
  eq_of_heq ((zeroAct_heq M _ x).trans ((SAlgebra.act_act M g h _ x).symm.trans
    ((act_heq M g (mapIsometry_bottomLevel _).symm (zeroAct_heq M h x)).symm.trans
      (zeroAct_heq M g _).symm)))

/-- The action on the zeroth space is continuous along compact spaces. -/
theorem continuous_zeroAct {S : Type*} [TopologicalSpace S] [CompactSpace S]
    {k : S → LinearIsometrySpace U U} {x : S → M.A.obj.space (bottomLevel U)}
    (hk : Continuous k) (hx : Continuous x) : Continuous fun s => zeroAct M (k s) (x s) := by
  have h := SAlgebra.continuous_thom_act M (Set.range k) (isCompact_range hk) (bottomLevel U)
    (bottomLevel U) fun t _ => mapIsometry_bottomLevel_le t.toLinearIsometry
  have hs : Continuous fun s => (⟨(k s, 0), ⟨s, rfl⟩, zero_mem _⟩ :
      {p : LinearIsometrySpace U U × (bottomLevel U).1 // p.1 ∈ Set.range k ∧
        (p.2 : U) ∈ (mapIsometry p.1.toLinearIsometry (bottomLevel U)).1ᗮ}) :=
    (hk.prodMk continuous_const).subtype_mk _
  exact h.comp ((OnePoint.continuous_coe.comp hs).prodMk hx)

/-- Maps of `𝕃`-spectra commute with the action on the zeroth spaces. -/
theorem map_zeroAct {M N : LSpectrum 𝕃} (φ : M ⟶ N) (k : LinearIsometrySpace U U)
    (x : M.A.obj.space (bottomLevel U)) :
    φ.f.hom.map _ (zeroAct M k x) = zeroAct N k (φ.f.hom.map _ x) := by
  have h : φ.f.hom.map _ (LSpectrum.act M k _ x) = LSpectrum.act N k _ (φ.f.hom.map _ x) :=
    (congrArg (fun ψ : 𝕃.toMonad.obj M.A ⟶ N.A => ψ.hom.map
      (mapIsometry k.toLinearIsometry (bottomLevel U)) (((𝕃.ι M.A).hom k).map _ x)) φ.h).symm.trans
        (congrArg (N.a.hom.map _) (𝕃.map_ι φ.f k _ x))
  exact (φ.f.hom.map_structureMap _ _ _ _).trans (congrArg (fun y => N.A.obj.structureMap _ _
    (mapIsometry_bottomLevel_le k.toLinearIsometry) (y, OnePoint.some 0)) h)

end ComplementaryLemmas
