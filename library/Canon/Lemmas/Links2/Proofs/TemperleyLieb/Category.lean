import Canon.Lemmas.Links2.Proofs.TemperleyLieb.Diagram
import Canon.Lemmas.TemperleyLieb.TensorLaws
import Canon.Other.Proofs.DiagramAlgebra.TemperleyLieb.Algebra
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Tensor
import Canon.TemperleyLieb.Algebra
import Canon.TemperleyLieb.TensorIdeal
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The two Temperley–Lieb categories

The Temperley–Lieb category of the proofs, with combinations of planar matchings as morphisms, is
isomorphic to the official one, for every commutative ring and every loop value. The isomorphism is
linear, sends a matching to the diagram with the same arcs and carries juxtaposition to
juxtaposition. On endomorphisms it is an isomorphism of the Temperley–Lieb algebras, under which the
bases of diagrams, the generators and the coefficients of the identity diagram correspond.

## Main results

* `homEquiv`, `homEquiv_comp`, `homEquiv_id`: the isomorphism on morphisms.
* `toOfficial`: the linear equivalence of categories.
* `homEquiv_basis`, `algEquiv_basis`: the bases of diagrams.
* `homEquiv_tensorHomBilin`: the juxtaposition of morphisms.
* `algEquiv`, `algEquiv_e`, `eps_algEquiv`: the Temperley–Lieb algebras.
-/

noncomputable section

namespace Published2.Links.TemperleyLieb

open CategoryTheory Canon

universe u

variable {R : Type u} [CommRing R] {δ : R} {n m k n' m' : ℕ}

/-- The morphisms of the Temperley–Lieb category of the proofs are those of the official one: a
combination of planar matchings is the combination of the diagrams with the same arcs. -/
def homEquiv (δ : R) (n m : ℕ) :
    (TLCat.of δ n ⟶ TLCat.of δ m) ≃ₗ[R]
      (TemperleyLiebB.TLCat.obj R δ n ⟶ TemperleyLiebB.TLCat.obj R δ m) :=
  (Finsupp.domLCongr (matchingEquiv n m) :
    (PlanarMatching n m →₀ R) ≃ₗ[R] (TemperleyLiebB.Diagram n m →₀ R))

/-- A multiple of a planar matching is sent to the same multiple of its diagram. -/
theorem homEquiv_single (D : PlanarMatching n m) (a : R) :
    homEquiv δ n m (Finsupp.single D a : PlanarMatching n m →₀ R) =
      (Finsupp.single (matchingEquiv n m D) a : TemperleyLiebB.Diagram n m →₀ R) :=
  Finsupp.domLCongr_single _ _ _

/-- The morphism of one planar matching is sent to its diagram. -/
theorem homEquiv_diagram (D : PlanarMatching n m) :
    homEquiv δ n m (TL.diagram δ D) =
      (Finsupp.single (matchingEquiv n m D) 1 : TemperleyLiebB.Diagram n m →₀ R) :=
  homEquiv_single D 1

/-- The basis vectors of the morphisms from `n` to `m` are sent to the diagrams. -/
theorem homEquiv_basis (D : PlanarMatching n m) :
    homEquiv δ n m (TL.basis δ n m D) =
      (Finsupp.single (matchingEquiv n m D) 1 : TemperleyLiebB.Diagram n m →₀ R) := by
  rw [TL.basis_apply, homEquiv_diagram]

/-- The identities of the two categories correspond. -/
theorem homEquiv_id (n : ℕ) :
    homEquiv δ n n (𝟙 (TLCat.of δ n)) = 𝟙 (TemperleyLiebB.TLCat.obj R δ n) :=
  homEquiv_diagram (PlanarMatching.id n)

/-- The isomorphism on morphisms carries composites to composites. -/
theorem homEquiv_comp (f : TLCat.of δ n ⟶ TLCat.of δ m) (g : TLCat.of δ m ⟶ TLCat.of δ k) :
    homEquiv δ n k (f ≫ g) = homEquiv δ n m f ≫ homEquiv δ m k g := by
  have h (D : PlanarMatching n m) (E : PlanarMatching m k) :
      homEquiv δ n k (TL.diagram δ D ≫ TL.diagram δ E) =
        homEquiv δ n m (TL.diagram δ D) ≫ homEquiv δ m k (TL.diagram δ E) := by
    rw [TL.diagram_comp, map_smul, homEquiv_diagram, homEquiv_diagram, homEquiv_diagram,
      matchingEquiv_comp, loopCount_eq]
    refine Eq.trans ?_ (TemperleyLiebB.compose_single_single _ _ _ _ _).symm
    exact (Finsupp.smul_single_one _ _).trans (congrArg _ (by rw [one_mul, one_mul]; rfl))
  induction f using TL.hom_induction with
  | h0 => simp only [Limits.zero_comp, map_zero]
  | hadd f f' hf hf' => simp only [Preadditive.add_comp, map_add, hf, hf']
  | hsingle D a =>
    induction g using TL.hom_induction with
    | h0 => simp only [Limits.comp_zero, map_zero]
    | hadd g g' hg hg' => simp only [Preadditive.comp_add, map_add, hg, hg']
    | hsingle E b => simp only [Linear.smul_comp, Linear.comp_smul, map_smul, h]

/-- The isomorphism on morphisms carries juxtaposition to juxtaposition. -/
theorem homEquiv_tensorHomBilin (f : TLCat.of δ n ⟶ TLCat.of δ m)
    (g : TLCat.of δ n' ⟶ TLCat.of δ m') :
    homEquiv δ (n + n') (m + m') (TL.tensorHomBilin f g) =
      TemperleyLiebB.tensorLin (homEquiv δ n m f) (homEquiv δ n' m' g) := by
  let T : (TemperleyLiebB.TLCat.obj R δ n ⟶ TemperleyLiebB.TLCat.obj R δ m) →ₗ[R]
      (TemperleyLiebB.TLCat.obj R δ n' ⟶ TemperleyLiebB.TLCat.obj R δ m') →ₗ[R]
        (TemperleyLiebB.TLCat.obj R δ (n + n') ⟶ TemperleyLiebB.TLCat.obj R δ (m + m')) :=
    TemperleyLiebB.tensorLin
  have h (D : PlanarMatching n m) (E : PlanarMatching n' m') :
      homEquiv δ (n + n') (m + m') (TL.tensorHomBilin (TL.diagram δ D) (TL.diagram δ E)) =
        T (homEquiv δ n m (TL.diagram δ D)) (homEquiv δ n' m' (TL.diagram δ E)) := by
    rw [TL.tensorHomBilin_diagram, homEquiv_diagram, homEquiv_diagram, homEquiv_diagram,
      matchingEquiv_tensor]
    exact ((TemperleyLiebB.tensorLin_single_single _ _ _ _).trans
      (congrArg _ (mul_one 1))).symm
  change _ = T _ _
  clear_value T
  induction f using TL.hom_induction with
  | h0 => simp only [map_zero, LinearMap.zero_apply]
  | hadd f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf']
  | hsingle D a =>
    induction g using TL.hom_induction with
    | h0 => simp only [map_zero]
    | hadd g g' hg hg' => simp only [map_add, hg, hg']
    | hsingle E b => simp only [map_smul, LinearMap.smul_apply, h]

variable (δ)

/-- The functor from the Temperley–Lieb category of the proofs to the official one that keeps the
number of points and the arcs. -/
def toOfficial : TLCat δ ⥤ TemperleyLiebB.TLCat R δ where
  obj X := TemperleyLiebB.TLCat.obj R δ X.n
  map {X Y} f := homEquiv δ X.n Y.n f
  map_id X := homEquiv_id X.n
  map_comp f g := homEquiv_comp f g

instance : (toOfficial δ).Additive where
  map_add {X Y f g} := map_add (homEquiv δ X.n Y.n) f g

instance : (toOfficial δ).Linear R where
  map_smul {X Y} f r := map_smul (homEquiv δ X.n Y.n) r f

instance : (toOfficial δ).Faithful where
  map_injective {X Y} := (homEquiv δ X.n Y.n).injective

instance : (toOfficial δ).Full where
  map_surjective {X Y} := (homEquiv δ X.n Y.n).surjective

instance : (toOfficial δ).EssSurj where
  mem_essImage n := ⟨TLCat.of δ n, ⟨Iso.refl _⟩⟩

/-- The linear functor that keeps the number of points and the arcs is an equivalence from the
Temperley–Lieb category of the proofs to the official one; on objects it is a bijection. -/
instance : (toOfficial δ).IsEquivalence where

/-- The functor to the official category is bijective on objects. -/
theorem toOfficial_obj_bijective : Function.Bijective (toOfficial δ).obj :=
  ⟨fun _ _ h => TLCat.ext h, fun n => ⟨TLCat.of δ n, rfl⟩⟩

/-- The Temperley–Lieb algebra of the proofs is the official one, for every number of strands: the
isomorphism keeps the arcs of each diagram. -/
def algEquiv (n : ℕ) : TemperleyLieb δ n ≃ₐ[R] TemperleyLiebB.TL R δ n :=
  AlgEquiv.ofLinearEquiv (homEquiv δ n n) (homEquiv_id n) fun x y => homEquiv_comp y x

variable {δ}

/-- The basis of the planar matchings of the proofs is the official basis of diagrams. -/
theorem algEquiv_basis (D : PlanarMatching n n) :
    algEquiv δ n (TL.basis δ n n D) = TemperleyLiebB.TL.basis R δ n (matchingEquiv n n D) :=
  (homEquiv_basis D).trans (congrFun Finsupp.coe_basisSingleOne _).symm

/-- The generators of the two Temperley–Lieb algebras correspond. -/
theorem algEquiv_e (i : Fin (n - 1)) :
    algEquiv δ n (TL.e δ i) = TemperleyLiebB.TL.gen R δ i (by omega) := by
  refine (congrArg (algEquiv δ n) (TL.basis_apply δ _).symm).trans ((algEquiv_basis _).trans ?_)
  rw [matchingEquiv_capCup]
  rfl

/-- The coefficients of the identity diagram agree. -/
theorem eps_algEquiv (x : TemperleyLieb δ n) :
    TemperleyLiebB.TL.eps R δ n (algEquiv δ n x) = TL.idCoeff x := by
  refine LinearMap.congr_fun (f := (TemperleyLiebB.TL.eps R δ n).comp (algEquiv δ n).toLinearMap)
    (g := TL.idCoeff) ((TL.basis δ n n).ext fun D => ?_) x
  change TemperleyLiebB.TL.eps R δ n (algEquiv δ n (TL.basis δ n n D)) =
    (TL.basis δ n n).coord (PlanarMatching.id n) (TL.basis δ n n D)
  rw [algEquiv_basis, TemperleyLiebB.TL.eps, Module.Basis.coord_apply, Module.Basis.coord_apply,
    Module.Basis.repr_self, Module.Basis.repr_self, ← matchingEquiv_id,
    Finsupp.single_apply_left (matchingEquiv n n).injective]

end Published2.Links.TemperleyLieb
