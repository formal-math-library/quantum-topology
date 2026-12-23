import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Euler characteristics of bounded complexes of finite-dimensional spaces

The alternating sum of the dimensions of the cohomology of a cochain complex of finite-dimensional
vector spaces, almost all zero, is that of the dimensions of its terms, and in an additive
functor of a mapping cone the dimensions add up.
-/

universe w v

open CategoryTheory Limits

namespace FloerLinks.Webster

variable {k : Type v} [Field k]

/-- A dimension of homology: with the ranks of the two maps it gives that of the middle term. -/
theorem finrank_homology_add (S : ShortComplex (ModuleCat.{w} k)) [Module.Finite k S.X₂] :
    Module.finrank k S.homology + Module.finrank k (LinearMap.range S.f.hom) +
      Module.finrank k (LinearMap.range S.g.hom) = Module.finrank k S.X₂ := by
  have h1 := S.moduleCatHomologyIso.toLinearEquiv.finrank_eq
  have h2 := Submodule.finrank_quotient_add_finrank (LinearMap.range S.moduleCatToCycles)
  have h3 : (LinearMap.range S.moduleCatToCycles).map (LinearMap.ker S.g.hom).subtype =
      LinearMap.range S.f.hom := by
    rw [← LinearMap.range_comp]
    rfl
  have h4 : Module.finrank k (LinearMap.range S.moduleCatToCycles) =
      Module.finrank k (LinearMap.range S.f.hom) := by
    rw [← h3]
    exact (Submodule.equivMapOfInjective _ (LinearMap.ker S.g.hom).injective_subtype _).finrank_eq
  have h5 := LinearMap.finrank_range_add_finrank_ker S.g.hom
  have h6 : Module.finrank k S.moduleCatLeftHomologyData.H =
      Module.finrank k (LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles) := rfl
  rw [h1, ← h4]
  omega

/-- The rank of the differential out of the degree `i` of a cochain complex of vector spaces. -/
private noncomputable def diffRank (K : CochainComplex (ModuleCat.{w} k) ℤ) (i : ℤ) : ℕ :=
  Module.finrank k (LinearMap.range (K.d i (i + 1)).hom)

/-- In each degree the dimension of a term is that of the cohomology plus the ranks of the two
differentials. -/
private theorem finrank_homology_add_diffRank (K : CochainComplex (ModuleCat.{w} k) ℤ) (i : ℤ)
    [Module.Finite k (K.X i)] :
    Module.finrank k (K.homology i) + diffRank K (i - 1) + diffRank K i =
      Module.finrank k (K.X i) := by
  have : Module.Finite k (K.sc i).X₂ := inferInstanceAs (Module.Finite k (K.X i))
  have h := finrank_homology_add (K.sc i)
  have hf : Module.finrank k (LinearMap.range (K.sc i).f.hom) = diffRank K (i - 1) := by
    show Module.finrank k (LinearMap.range (K.d ((ComplexShape.up ℤ).prev i) i).hom) = _
    rw [CochainComplex.prev]
    unfold diffRank
    have : ∀ b, b = i → Module.finrank k (LinearMap.range (K.d (i - 1) i).hom) =
        Module.finrank k (LinearMap.range (K.d (i - 1) b).hom) := fun b hb => by subst hb; rfl
    exact this _ (by omega)
  have hg : Module.finrank k (LinearMap.range (K.sc i).g.hom) = diffRank K i := by
    show Module.finrank k (LinearMap.range (K.d i ((ComplexShape.up ℤ).next i)).hom) = _
    rw [CochainComplex.next]
    rfl
  rw [hf, hg] at h
  exact h

/-- The Euler characteristic of the cohomology of a complex of finite-dimensional spaces, almost
all zero, is that of its terms. -/
theorem finsum_finrank_homology (K : CochainComplex (ModuleCat.{w} k) ℤ)
    [∀ i, Module.Finite k (K.X i)] (hK : {i | ¬Subsingleton (K.X i)}.Finite) :
    ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (Module.finrank k (K.homology i) : ℤ) =
      ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (Module.finrank k (K.X i) : ℤ) := by
  have hz : ∀ i, i ∉ {i | ¬Subsingleton (K.X i)} → Module.finrank k (K.X i) = 0 := fun i hi => by
    have : Subsingleton (K.X i) := not_not.1 hi
    exact Module.finrank_zero_of_subsingleton
  have hle := finrank_homology_add_diffRank K
  let s : ℤ → ℤ := fun i => (i.negOnePow : ℤ)
  have hH : (Function.support fun i => s i * (Module.finrank k (K.homology i) : ℤ)).Finite :=
    hK.subset fun i hi => by_contra fun h => hi (by
      have := hle i; have := hz i h
      show s i * _ = 0
      rw [show Module.finrank k (K.homology i) = 0 by omega]
      simp)
  have hr : (Function.support fun i => s i * (diffRank K i : ℤ)).Finite :=
    hK.subset fun i hi => by_contra fun h => hi (by
      have := hle i; have := hz i h
      show s i * _ = 0
      rw [show diffRank K i = 0 by omega]
      simp)
  have hr' : (Function.support fun i => s i * (diffRank K (i - 1) : ℤ)).Finite :=
    hK.subset fun i hi => by_contra fun h => hi (by
      have := hle i; have := hz i h
      show s i * _ = 0
      rw [show diffRank K (i - 1) = 0 by omega]
      simp)
  have htel : (∑ᶠ i, s i * (diffRank K (i - 1) : ℤ)) = -∑ᶠ i, s i * (diffRank K i : ℤ) := by
    rw [← finsum_comp_equiv (Equiv.addRight (1 : ℤ)), ← finsum_neg_distrib]
    refine finsum_congr fun i => ?_
    show ((i + 1).negOnePow : ℤ) * (diffRank K (i + 1 - 1) : ℤ) = -((i.negOnePow : ℤ) * _)
    rw [add_sub_cancel_right, Int.negOnePow_succ, Units.val_neg, neg_mul]
  have hadd : (∑ᶠ i, s i * (Module.finrank k (K.X i) : ℤ)) =
      (∑ᶠ i, s i * (Module.finrank k (K.homology i) : ℤ)) +
        (∑ᶠ i, s i * (diffRank K (i - 1) : ℤ)) + ∑ᶠ i, s i * (diffRank K i : ℤ) := by
    rw [← finsum_add_distrib hH hr', ← finsum_add_distrib ((hH.union hr').subset
      (Function.support_add _ _)) hr]
    refine finsum_congr fun i => ?_
    rw [← hle i]
    push_cast
    ring
  rw [hadd, htel]
  ring

section Cone

variable {A : Type*} [Category A] [Preadditive A] [HasBinaryBiproducts A]

/-- In an additive functor to vector spaces the dimension of a term of a mapping cone is the sum
of those of the two terms it is made of. -/
theorem finrank_map_mappingCone (F : A ⥤ ModuleCat.{w} k) [F.Additive]
    {K L : CochainComplex A ℤ} (φ : K ⟶ L) (i : ℤ) [Module.Finite k (F.obj (K.X (i + 1)))]
    [Module.Finite k (F.obj (L.X i))] :
    Module.finrank k (F.obj ((CochainComplex.mappingCone φ).X i)) =
      Module.finrank k (F.obj (K.X (i + 1))) + Module.finrank k (F.obj (L.X i)) := by
  let a := (F.map ((CochainComplex.mappingCone.fst φ).1.v i (i + 1) rfl)).hom
  let b := (F.map ((CochainComplex.mappingCone.snd φ).v i i (add_zero i))).hom
  let c := (F.map ((CochainComplex.mappingCone.inl φ).v (i + 1) i (by omega))).hom
  let e := (F.map ((CochainComplex.mappingCone.inr φ).f i)).hom
  have hac : ∀ x, a (c x) = x := fun x => by
    show (F.map _ ≫ F.map _) x = x
    rw [← F.map_comp, CochainComplex.mappingCone.inl_v_fst_v, F.map_id]
    rfl
  have hbc : ∀ x, b (c x) = 0 := fun x => by
    show (F.map _ ≫ F.map _) x = 0
    rw [← F.map_comp, CochainComplex.mappingCone.inl_v_snd_v, F.map_zero]
    rfl
  have hbe : ∀ x, b (e x) = x := fun x => by
    show (F.map _ ≫ F.map _) x = x
    rw [← F.map_comp, CochainComplex.mappingCone.inr_f_snd_v, F.map_id]
    rfl
  have hae : ∀ x, a (e x) = 0 := fun x => by
    show (F.map _ ≫ F.map _) x = 0
    rw [← F.map_comp, CochainComplex.mappingCone.inr_f_fst_v, F.map_zero]
    rfl
  have hid : ∀ x, c (a x) + e (b x) = x := fun x => by
    show ((F.map _ ≫ F.map _ + F.map _ ≫ F.map _ : F.obj _ ⟶ F.obj _)).hom x = x
    rw [← F.map_comp, ← F.map_comp, ← F.map_add, CochainComplex.mappingCone.id_X, F.map_id]
    rfl
  let q : F.obj ((CochainComplex.mappingCone φ).X i) ≃ₗ[k]
      F.obj (K.X (i + 1)) × F.obj (L.X i) :=
    LinearEquiv.ofLinearMap (a.prod b) (c.coprod e)
      (LinearMap.ext fun x => Prod.ext
        (by show a (c x.1 + e x.2) = x.1; rw [map_add, hac, hae, add_zero])
        (by show b (c x.1 + e x.2) = x.2; rw [map_add, hbc, hbe, zero_add]))
      (LinearMap.ext hid)
  rw [q.finrank_eq, Module.finrank_prod]

end Cone

end FloerLinks.Webster
