/-
Characteristic polynomials along the Mayer–Vietoris sequence of a space with a self-map.
-/
import Canon.Lemmas.LinearAlgebra.CharpolyExact
import Canon.Lemmas.SingularHomology.MayerVietorisElementwise
import Canon.Lemmas.SingularHomology.ZerothHomologyMap

/-!
# Characteristic polynomials along a Mayer–Vietoris sequence

Let a space `Y` be the union of two open pieces `A` and `B` with intersection `P`, and let a
self-map of `Y` preserve the pieces.  If the homology of `P` vanishes in degree two and embeds
into that of `A` in degree zero, the Mayer–Vietoris sequence with coefficients in a field gives
an exact sequence

`0 → H₂(A) ⊕ H₂(B) → H₂(Y) → H₁(P) → H₁(A) ⊕ H₁(B) → H₁(Y) → 0`

of vector spaces with endomorphisms.  When the homology of `Y` and `P` in the degrees that occur
is finite dimensional, so is the homology of `A` and `B`, and the characteristic polynomials of
the induced endomorphisms satisfy the product formula of an exact sequence.

In the proof of the Fox–Milnor theorem `Y` is the infinite cyclic covering of the complement of
the double of a slice disc, `A` and `B` are the two halves, exchanged by a lift of the
reflection, and `P` is a thickening of the infinite cyclic covering of the knot complement.

## Main definitions

* `SingularHomology.fieldHomology k n`: singular homology of degree `n` with coefficients in the
  field `k`, as a functor from spaces to vector spaces.

## Main results

* `SingularHomology.injective_fieldHomology_zero_map`: a map from a path connected space is
  injective on homology of degree zero.
* `SingularHomology.charpoly_fieldHomology_map_eq_of_isIso`: self-maps that correspond under a
  homology isomorphism induce endomorphisms with the same characteristic polynomial.
* `SingularHomology.IsMayerVietorisSquare.charpoly_mul_eq`: the product formula for the
  characteristic polynomials along the Mayer–Vietoris sequence.
-/

open CategoryTheory AlgebraicTopology

namespace SingularHomology

/-- Singular homology of degree `n` with coefficients in a field `k`, as a functor from
topological spaces to vector spaces over `k`. -/
noncomputable abbrev fieldHomology (k : Type) [Field k] (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} k :=
  (singularHomologyFunctor (ModuleCat.{0} k) n).obj (ModuleCat.of k k)

variable (k : Type) [Field k]

/-- The map induced by a composite of continuous maps on homology is the composite of the
induced maps, in terms of elements. -/
theorem fieldHomology_map_comp_apply (n : ℕ) {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : (fieldHomology k n).obj X) :
    ((fieldHomology k n).map (f ≫ g)).hom x =
      ((fieldHomology k n).map g).hom (((fieldHomology k n).map f).hom x) := by
  rw [Functor.map_comp]
  rfl

/-- Equal composites of continuous maps induce equal composites on homology, in terms of
elements. -/
theorem fieldHomology_map_apply_comm (n : ℕ) {X Y Y' Z : TopCat.{0}} {f : X ⟶ Y} {g : Y ⟶ Z}
    {f' : X ⟶ Y'} {g' : Y' ⟶ Z} (h : f ≫ g = f' ≫ g') (x : (fieldHomology k n).obj X) :
    ((fieldHomology k n).map g).hom (((fieldHomology k n).map f).hom x) =
      ((fieldHomology k n).map g').hom (((fieldHomology k n).map f').hom x) := by
  rw [← fieldHomology_map_comp_apply, ← fieldHomology_map_comp_apply, h]

/-- A continuous map from a path connected space induces an injective map on singular homology
of degree zero. -/
theorem injective_fieldHomology_zero_map {X X' : Type} [TopologicalSpace X]
    [TopologicalSpace X'] [PathConnectedSpace X] (f : C(X, X')) :
    Function.Injective ((fieldHomology k 0).map (TopCat.ofHom f)).hom := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have hsub : Subsingleton (ZerothHomotopy X) :=
    (pathConnectedSpace_iff_zerothHomotopy.1 inferInstance).2
  obtain ⟨v, rfl⟩ := (singularHomologyZeroLinearEquiv (ModuleCat.of k k) X).symm.surjective z
  have hv : v = Finsupp.single (ZerothHomotopy.mk x₀) (v (ZerothHomotopy.mk x₀)) := by
    ext c
    rw [Subsingleton.elim c (ZerothHomotopy.mk x₀), Finsupp.single_eq_same]
  rw [hv] at hz ⊢
  have h1 := singularHomologyZeroLinearEquiv_symm_single_map (ModuleCat.of k k) f x₀
    (v (ZerothHomotopy.mk x₀))
  rw [h1, LinearEquiv.map_eq_zero_iff, Finsupp.single_eq_zero] at hz
  rw [hz, Finsupp.single_zero, map_zero]

/-- Self-maps `t` of `X` and `t'` of `X'` that correspond under a continuous map `X ⟶ X'` which
induces an isomorphism on homology of degree `n` induce endomorphisms of that homology with the
same characteristic polynomial. -/
theorem charpoly_fieldHomology_map_eq_of_isIso (n : ℕ) {X X' : TopCat.{0}} (f : X ⟶ X')
    [IsIso ((fieldHomology k n).map f)] (t : X ⟶ X) (t' : X' ⟶ X') (h : f ≫ t' = t ≫ f)
    [Module.Finite k ((fieldHomology k n).obj X)] [Module.Finite k ((fieldHomology k n).obj X')] :
    ((fieldHomology k n).map t').hom.charpoly = ((fieldHomology k n).map t).hom.charpoly := by
  let E : (fieldHomology k n).obj X ≃ₗ[k] (fieldHomology k n).obj X' :=
    (asIso ((fieldHomology k n).map f)).toLinearEquiv
  have hconj : E.conj ((fieldHomology k n).map t).hom = ((fieldHomology k n).map t').hom := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := E.surjective y
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    exact (fieldHomology_map_apply_comm k n h x).symm
  rw [← hconj, LinearEquiv.charpoly_conj]

namespace IsMayerVietorisSquare

variable {P A B Y : TopCat.{0}} {a : P ⟶ A} {b : P ⟶ B} {ja : A ⟶ Y} {jb : B ⟶ Y}

/-- **Characteristic polynomials along a Mayer–Vietoris sequence.**  Let `Y` be covered by the
interiors of two pieces `A` and `B` with intersection `P`, and let `tY` be a self-map of `Y`
that restricts to self-maps `tA`, `tB`, `tP` of the pieces and of the intersection.  Suppose
that, with coefficients in a field, the homology of `P` vanishes in degree two, the homology of
`P` of degree zero embeds into that of `A`, and the homology of `Y` in degrees one and two and
of `P` in degree one is finite dimensional.  Then the homology of `A` and of `B` in degrees one
and two is finite dimensional, and the characteristic polynomials `c` of the endomorphisms
induced by the self-maps satisfy

`c(H₂ A) * c(H₂ B) * c(H₁ P) * c(H₁ Y) = c(H₂ Y) * (c(H₁ A) * c(H₁ B))`,

the product formula of the exact sequence
`0 → H₂(A) ⊕ H₂(B) → H₂(Y) → H₁(P) → H₁(A) ⊕ H₁(B) → H₁(Y) → 0`. -/
theorem charpoly_mul_eq (sq : IsMayerVietorisSquare a b ja jb) (tP : P ⟶ P) (tA : A ⟶ A)
    (tB : B ⟶ B) (tY : Y ⟶ Y) (ha : a ≫ tA = tP ≫ a) (hb : b ≫ tB = tP ≫ b)
    (hja : ja ≫ tY = tA ≫ ja) (hjb : jb ≫ tY = tB ≫ jb)
    (h2 : Subsingleton ((fieldHomology k 2).obj P))
    (h0 : Function.Injective ((fieldHomology k 0).map a).hom)
    [Module.Finite k ((fieldHomology k 1).obj Y)] [Module.Finite k ((fieldHomology k 2).obj Y)]
    [Module.Finite k ((fieldHomology k 1).obj P)] :
    ∃ (_ : Module.Finite k ((fieldHomology k 1).obj A))
      (_ : Module.Finite k ((fieldHomology k 1).obj B))
      (_ : Module.Finite k ((fieldHomology k 2).obj A))
      (_ : Module.Finite k ((fieldHomology k 2).obj B)),
      ((fieldHomology k 2).map tA).hom.charpoly * ((fieldHomology k 2).map tB).hom.charpoly *
          ((fieldHomology k 1).map tP).hom.charpoly * ((fieldHomology k 1).map tY).hom.charpoly =
        ((fieldHomology k 2).map tY).hom.charpoly *
          (((fieldHomology k 1).map tA).hom.charpoly *
            ((fieldHomology k 1).map tB).hom.charpoly) := by
  -- the four maps of the sequence
  let f₁ : ((fieldHomology k 2).obj A × (fieldHomology k 2).obj B) →ₗ[k]
      (fieldHomology k 2).obj Y :=
    ((fieldHomology k 2).map ja).hom.coprod (-((fieldHomology k 2).map jb).hom)
  let f₂ : (fieldHomology k 2).obj Y →ₗ[k] (fieldHomology k 1).obj P :=
    (sq.δ (ModuleCat.of k k) 1).hom
  let f₃ : (fieldHomology k 1).obj P →ₗ[k]
      ((fieldHomology k 1).obj A × (fieldHomology k 1).obj B) :=
    ((fieldHomology k 1).map a).hom.prod ((fieldHomology k 1).map b).hom
  let f₄ : ((fieldHomology k 1).obj A × (fieldHomology k 1).obj B) →ₗ[k]
      (fieldHomology k 1).obj Y :=
    ((fieldHomology k 1).map ja).hom.coprod (-((fieldHomology k 1).map jb).hom)
  have hf₁ : ∀ u v, f₁ (u, v) =
      ((fieldHomology k 2).map ja).hom u - ((fieldHomology k 2).map jb).hom v := by
    intro u v
    change ((fieldHomology k 2).map ja).hom u + (-((fieldHomology k 2).map jb).hom) v = _
    rw [LinearMap.neg_apply, ← sub_eq_add_neg]
  have hf₄ : ∀ u v, f₄ (u, v) =
      ((fieldHomology k 1).map ja).hom u - ((fieldHomology k 1).map jb).hom v := by
    intro u v
    change ((fieldHomology k 1).map ja).hom u + (-((fieldHomology k 1).map jb).hom) v = _
    rw [LinearMap.neg_apply, ← sub_eq_add_neg]
  -- exactness
  have h₁ : Function.Injective f₁ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, v⟩ huv
    rw [hf₁, sub_eq_zero] at huv
    obtain ⟨z, rfl, rfl⟩ := (sq.map_eq_map_iff (ModuleCat.of k k) 2 u v).1 huv
    rw [Subsingleton.elim z 0, map_zero, map_zero]
    rfl
  have h₁₂ : Function.Exact f₁ f₂ := by
    intro x
    constructor
    · intro hx
      obtain ⟨u, v, huv⟩ := (sq.δ_apply_eq_zero_iff (ModuleCat.of k k) 1 x).1 hx
      exact ⟨(u, v), (hf₁ u v).trans huv⟩
    · rintro ⟨⟨u, v⟩, rfl⟩
      exact (sq.δ_apply_eq_zero_iff (ModuleCat.of k k) 1 _).2 ⟨u, v, (hf₁ u v).symm⟩
  have h₂₃ : Function.Exact f₂ f₃ := by
    intro z
    constructor
    · intro hz
      have hz' : ((fieldHomology k 1).map a).hom z = 0 ∧ ((fieldHomology k 1).map b).hom z = 0 :=
        Prod.mk_eq_zero.1 hz
      exact (sq.exists_δ_apply_eq_iff (ModuleCat.of k k) 1 z).2 hz'
    · rintro ⟨x, rfl⟩
      exact Prod.mk_eq_zero.2 ((sq.exists_δ_apply_eq_iff (ModuleCat.of k k) 1 _).1 ⟨x, rfl⟩)
  have h₃₄ : Function.Exact f₃ f₄ := by
    rintro ⟨u, v⟩
    rw [hf₄, sub_eq_zero, sq.map_eq_map_iff (ModuleCat.of k k) 1 u v]
    constructor
    · rintro ⟨z, hu, hv⟩
      exact ⟨z, Prod.ext hu hv⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, congrArg Prod.fst hz, congrArg Prod.snd hz⟩
  have h₄ : Function.Surjective f₄ := by
    intro x
    have hδ : (sq.δ (ModuleCat.of k k) 0).hom x = 0 := by
      apply h0
      rw [map_zero]
      exact ((sq.exists_δ_apply_eq_iff (ModuleCat.of k k) 0 _).1 ⟨x, rfl⟩).1
    obtain ⟨u, v, huv⟩ := (sq.δ_apply_eq_zero_iff (ModuleCat.of k k) 0 x).1 hδ
    exact ⟨(u, v), (hf₄ u v).trans huv⟩
  -- finite dimension
  have hfin2 : Module.Finite k ((fieldHomology k 2).obj A × (fieldHomology k 2).obj B) :=
    Module.Finite.of_injective f₁ h₁
  have hfin1 : Module.Finite k ((fieldHomology k 1).obj A × (fieldHomology k 1).obj B) :=
    Module.Finite.of_exact_ends f₃ f₄ h₃₄
  have hW2A : Module.Finite k ((fieldHomology k 2).obj A) :=
    Module.Finite.of_surjective (LinearMap.fst k _ ((fieldHomology k 2).obj B))
      LinearMap.fst_surjective
  have hW2B : Module.Finite k ((fieldHomology k 2).obj B) :=
    Module.Finite.of_surjective (LinearMap.snd k ((fieldHomology k 2).obj A) _)
      LinearMap.snd_surjective
  have hW1A : Module.Finite k ((fieldHomology k 1).obj A) :=
    Module.Finite.of_surjective (LinearMap.fst k _ ((fieldHomology k 1).obj B))
      LinearMap.fst_surjective
  have hW1B : Module.Finite k ((fieldHomology k 1).obj B) :=
    Module.Finite.of_surjective (LinearMap.snd k ((fieldHomology k 1).obj A) _)
      LinearMap.snd_surjective
  refine ⟨hW1A, hW1B, hW2A, hW2B, ?_⟩
  -- the maps of the sequence commute with the endomorphisms
  have c₁ : ∀ x, f₁ ((((fieldHomology k 2).map tA).hom.prodMap
      ((fieldHomology k 2).map tB).hom) x) = ((fieldHomology k 2).map tY).hom (f₁ x) := by
    rintro ⟨u, v⟩
    rw [LinearMap.prodMap_apply, hf₁, hf₁, map_sub, fieldHomology_map_apply_comm k 2 hja u,
      fieldHomology_map_apply_comm k 2 hjb v]
  have c₂ : ∀ x, f₂ (((fieldHomology k 2).map tY).hom x) =
      ((fieldHomology k 1).map tP).hom (f₂ x) := fun x =>
    sq.δ_apply_map_apply (ModuleCat.of k k) sq tP tA tB tY ha hb hja hjb 1 x
  have c₃ : ∀ z, f₃ (((fieldHomology k 1).map tP).hom z) =
      (((fieldHomology k 1).map tA).hom.prodMap ((fieldHomology k 1).map tB).hom) (f₃ z) := by
    intro z
    exact Prod.ext (fieldHomology_map_apply_comm k 1 ha z).symm
      (fieldHomology_map_apply_comm k 1 hb z).symm
  have c₄ : ∀ x, f₄ ((((fieldHomology k 1).map tA).hom.prodMap
      ((fieldHomology k 1).map tB).hom) x) = ((fieldHomology k 1).map tY).hom (f₄ x) := by
    rintro ⟨u, v⟩
    rw [LinearMap.prodMap_apply, hf₄, hf₄, map_sub, fieldHomology_map_apply_comm k 1 hja u,
      fieldHomology_map_apply_comm k 1 hjb v]
  have key := LinearMap.charpoly_mul_mul_eq_mul_of_exact
    (((fieldHomology k 2).map tA).hom.prodMap ((fieldHomology k 2).map tB).hom)
    ((fieldHomology k 2).map tY).hom ((fieldHomology k 1).map tP).hom
    (((fieldHomology k 1).map tA).hom.prodMap ((fieldHomology k 1).map tB).hom)
    ((fieldHomology k 1).map tY).hom f₁ f₂ f₃ f₄ h₁ h₁₂ h₂₃ h₃₄ h₄ c₁ c₂ c₃ c₄
  rw [LinearMap.charpoly_prodMap, LinearMap.charpoly_prodMap] at key
  exact key

end IsMayerVietorisSquare

end SingularHomology
