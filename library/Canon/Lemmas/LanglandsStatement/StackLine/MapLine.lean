import Canon.LanglandsStatement.StackLine
import Canon.Lemmas.LanglandsSpectral.HK.Segal.RatioMaps

/-!
# The line of maps between two lines

The linear maps between the values of two lines at each point form a line on the same prestack in
groupoids.  The two lines are isomorphic when it is trivial.

## Main definitions

* `LanglandsStatement.StackLine.mapLine M N`: the line of maps from `M` to `N`.

## Main results

* `LanglandsStatement.StackLine.nonempty_iso_of_mapLine`
-/

universe u

open CategoryTheory TensorProduct DerivedGeometry

noncomputable section

namespace LanglandsStatement.StackLine

variable {k : Type u} [CommRing k] {V : ClassicalPrestack k} (M N : StackLine V)

/-- The map of a line along a morphism of points, as a semilinear map. -/
def semilinearMap {a b : V.obj} (φ : a ⟶ b) :
    M.module a →ₛₗ[(V.p.map φ).hom.toRingHom] M.module b :=
  { M.map φ with map_smul' := M.map_smul φ }

variable {M} in
/-- The map between the values of two lines at the end of a morphism of points that extends one at
its start. -/
def extendMap {a b : V.obj} (φ : a ⟶ b) :
    (M.module a →ₗ[V.p.obj a] N.module a) →ₛₗ[(V.p.map φ).hom.toRingHom]
      (M.module b →ₗ[V.p.obj b] N.module b) :=
  transfer (φ := M.semilinearMap φ) (M.span_range_map φ) (N.semilinearMap φ)

variable {M N} in
/-- The extended map on the images of vectors. -/
theorem extendMap_apply {a b : V.obj} (φ : a ⟶ b) (f : M.module a →ₗ[V.p.obj a] N.module a) (x) :
    extendMap N φ f (M.map φ x) = N.map φ (f x) :=
  transfer_apply (φ := M.semilinearMap φ) (M.span_range_map φ) (N.semilinearMap φ) f x

variable {M N} in
/-- A map that commutes with the maps of the lines is the extended one. -/
theorem extendMap_eq {a b : V.obj} (φ : a ⟶ b) {f : M.module a →ₗ[V.p.obj a] N.module a}
    {g : M.module b →ₗ[V.p.obj b] N.module b} (h : ∀ x, g (M.map φ x) = N.map φ (f x)) :
    extendMap N φ f = g :=
  transfer_eq (φ := M.semilinearMap φ) (M.span_range_map φ) (N.semilinearMap φ) h

/-- **The line of maps** from one line to another. -/
def mapLine : StackLine V where
  module a := ModuleCat.of (V.p.obj a) (M.module a →ₗ[V.p.obj a] N.module a)
  invertible a := LanglandsSpectral.invertible_linearMap
  map φ := (extendMap N φ).toAddMonoidHom
  map_smul φ := (extendMap N φ).map_smulₛₗ
  span_range_map φ := span_range_transfer (φ := M.semilinearMap φ) (M.span_range_map φ)
    (N.span_range_map φ)
  map_id a f := extendMap_eq (𝟙 a) fun x => by rw [M.map_id, N.map_id]
  map_comp φ ψ f := extendMap_eq (φ ≫ ψ) fun x => by
    rw [M.map_comp, N.map_comp]
    exact (extendMap_apply ψ _ _).trans (congrArg (N.map ψ) (extendMap_apply φ f x))

variable {M N}

/-- **Lines are isomorphic** when the line of maps between them is trivial. -/
theorem nonempty_iso_of_mapLine (e : (trivial V).Iso (M.mapLine N)) : Nonempty (M.Iso N) := by
  let t (a : V.obj) : M.module a →ₗ[V.p.obj a] N.module a := e.app a (1 : V.p.obj a)
  have ht {a b : V.obj} (φ : a ⟶ b) : extendMap N φ (t a) = t b :=
    (e.naturality φ (1 : V.p.obj a)).symm.trans
      (congrArg (e.app b) (map_one (V.p.map φ).hom))
  have hs (a : V.obj) : Function.Bijective (t a) := by
    refine Module.Invertible.bijective_of_surjective fun y => ?_
    obtain ⟨n, ξ, x, h⟩ := LanglandsSpectral.exists_sum_dual_eq_one (V.p.obj a) (M.module a)
    have h' (i : Fin n) : ∃ r : V.p.obj a, r • t a = (ξ i).smulRight y := by
      obtain ⟨r, hr⟩ := (e.app a).surjective ((ξ i).smulRight y)
      exact ⟨(r : V.p.obj a), ((e.app a).map_smul (r : V.p.obj a) (1 : V.p.obj a)).symm.trans
        ((congrArg (fun t : V.p.obj a => e.app a t) (mul_one (M := V.p.obj a) r)).trans hr)⟩
    choose r hr using h'
    refine ⟨∑ i, r i • x i, ?_⟩
    rw [map_sum, ← one_smul (V.p.obj a) y, ← h, Finset.sum_smul]
    exact Finset.sum_congr rfl fun i _ => ((t a).map_smul (r i) (x i)).trans
      (DFunLike.congr_fun (hr i) (x i))
  exact ⟨{ app a := LinearEquiv.ofBijective (t a) (hs a)
           naturality φ x := (DFunLike.congr_fun (ht φ).symm (M.map φ x)).trans
            (extendMap_apply φ (t _) x) }⟩

end LanglandsStatement.StackLine

end
