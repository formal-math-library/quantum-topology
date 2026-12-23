import Canon.Lemmas.InfinityCat.TypeFamiliesFibre
import Canon.Lemmas.InfinityCat.NerveProduct
import Canon.Lemmas.InfinityCat.TruthValuesMonoidal

/-!
# Finite families of types form a symmetric monoidal ∞-category

The nerve of the category of finite families of types, with its map to the nerve of pointed
finite sets, is a symmetric monoidal ∞-category: the functor associated to the edge `ρ^i` out
of `⟨n⟩` takes the member of index `i` of a family of `n` types, and the product of these
functors is the isomorphism between the nerve of the category of `n`-tuples of types and the
`n`-fold product of the nerve of the category of types.

## Main definitions and results

* `InfinityCat.TypeFam.evalHom i X`: the morphism from a family `X` of `n` types to the family
  with the one member `X i`, over the pointed map `ρ^i`; its edge is coCartesian
  (`InfinityCat.TypeFam.isCoCartesianEdge_evalHom`).
* `InfinityCat.TypeFam.evalTransformation n i`: these morphisms as a natural transformation.
* `InfinityCat.TypeFam.isAssociatedFunctor_rho`: taking the member of index `i` is a functor
  associated to the edge `ρ^i`.
* `InfinityCat.TypeFam.isSymmetricMonoidal_proj`: the nerve of finite families of types is a
  symmetric monoidal ∞-category.
-/

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

namespace TypeFam

/-- The partial map from the disjoint union of a family of `n` types to its member of index
`i`: the identity on that member, undefined on the others. -/
def evalFun {n : ℕ} (i : Fin n) (X : Fin n → Type) (x : Σ j, X j) :
    Option (Σ _ : Fin 1, X i) :=
  if h : x.1 = i then some ⟨0, h ▸ x.2⟩ else none

/-- The partial map to the member of index `i` lies over the pointed map `ρ^i`. -/
theorem evalFun_map_fst {n : ℕ} (i : Fin n) (X : Fin n → Type) (x : Σ j, X j) :
    (evalFun i X x).map Sigma.fst = FinPtd.rho.{1} n i x.1 := by
  unfold evalFun FinPtd.rho
  split <;> rfl

/-- The partial map to the member of index `i` is the identity on that member. -/
theorem evalFun_self {n : ℕ} (i : Fin n) (X : Fin n → Type) (a : X i) :
    evalFun i X ⟨i, a⟩ = some ⟨0, a⟩ :=
  dif_pos rfl

/-- The partial map to the member of index `i` is undefined on the other members. -/
theorem evalFun_of_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) (X : Fin n → Type) (a : X j) :
    evalFun i X ⟨j, a⟩ = none :=
  dif_neg h

/-- The partial map to the member of index `i` is a bijection onto that member. -/
theorem existsUnique_evalFun {n : ℕ} (i : Fin n) (X : Fin n → Type)
    (y : Σ _ : Fin 1, X i) : ∃! x, evalFun i X x = some y := by
  obtain ⟨j, a⟩ := y
  obtain rfl : j = 0 := Subsingleton.elim _ _
  refine ⟨⟨i, a⟩, dif_pos rfl, ?_⟩
  rintro ⟨k, b⟩ hx
  unfold evalFun at hx
  split at hx
  · next h =>
    dsimp only at h
    subst h
    exact congrArg (fun z : Σ _ : Fin 1, X k => (⟨k, z.2⟩ : Σ j, X j)) (Option.some.inj hx)
  · exact absurd hx (by simp)

/-- The morphism from a family of `n` types to the one-member family of its member of index
`i`, over the pointed map `ρ^i`. -/
def evalHom {n : ℕ} (i : Fin n) (X : Fin n → Type) :
    (fam n).obj X ⟶ single.obj (X i) :=
  ⟨(FinPtd.rho.{1} n i, evalFun i X), evalFun_map_fst i X⟩

/-- The edge of the morphism to the member of index `i` is coCartesian. -/
theorem isCoCartesianEdge_evalHom {n : ℕ} (i : Fin n) (X : Fin n → Type) :
    IsCoCartesianEdge proj (ComposableArrows.mk₁ (evalHom i X)) :=
  isCoCartesianEdge_of_bijective _ (existsUnique_evalFun i X)

/-- The morphisms from the families of `n` types to their members of index `i` form a natural
transformation. -/
def evalTransformation (n : ℕ) (i : Fin n) :
    fam n ⟶ Pi.eval (fun _ : Fin n => Type) i ⋙ single where
  app X := evalHom i X
  naturality X Y f := by
    refine hom_ext (funext fun j => ?_) (funext fun x => ?_)
    · change (some j).bind (FinPtd.rho.{1} n i) = (FinPtd.rho.{1} n i j).bind some
      exact (Option.bind_fun_some _).symm
    · obtain ⟨j, a⟩ := x
      change Fin n at j
      change X j at a
      change evalFun i Y ⟨j, f j a⟩ = (evalFun i X ⟨j, a⟩).bind fun z => some ⟨z.1, f i z.2⟩
      by_cases h : j = i
      · subst h
        rw [evalFun_self, evalFun_self]
        rfl
      · rw [evalFun_of_ne h, evalFun_of_ne h]
        rfl

/-- The natural transformation to the members of index `i` lies over the pointed map
`ρ^i`. -/
theorem transformationFunctor_evalTransformation_comp_index (n : ℕ) (i : Fin n) :
    transformationFunctor (evalTransformation n i) ⋙ index =
      CategoryTheory.Prod.fst (Fin 2) (Fin n → Type) ⋙
        ComposableArrows.mk₁ (FinPtd.rho.{1} n i) := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨k, X⟩
    fin_cases k <;> rfl
  · rintro ⟨k, X⟩ ⟨l, Y⟩ ⟨f, g⟩
    fin_cases k <;> fin_cases l
    · exact heq_of_eq rfl
    · exact heq_of_eq (funext fun a => Option.bind_fun_some (FinPtd.rho.{1} n i a))
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
    · exact heq_of_eq rfl

/-- Taking the member of index `i` of a family of `n` types is a functor associated to the
edge `ρ^i`, under the identifications of the fibre over `⟨n⟩` with the nerve of `n`-tuples of
types and of the underlying ∞-category with the nerve of types. -/
theorem isAssociatedFunctor_rho (n : ℕ) (i : Fin n) :
    IsAssociatedFunctor proj (NFin.rho n i)
      ((fibreIso n).inv ≫ nerveMap (Pi.eval (fun _ : Fin n => Type) i) ≫ underlyingIso.hom) :=
  isAssociatedFunctor_of_transformation index (FinPtd.rho.{1} n i)
    (Pi.eval (fun _ : Fin n => Type) i) (evalTransformation n i)
    (fibreIso n) (fibreIso_hom_ι n) underlyingIso underlyingIso_hom_ι
    (transformationFunctor_evalTransformation_comp_index n i)
    (fun X => isCoCartesianEdge_evalHom i X)

/-- The nerve of the category of finite families of types, with its map to the nerve of
pointed finite sets, is a symmetric monoidal ∞-category: the types with disjoint union as
tensor product. -/
instance isSymmetricMonoidal_proj : IsSymmetricMonoidal proj where
  isCoCartesianFibration := isCoCartesianFibration_proj
  segal n := by
    refine ⟨fun i => (fibreIso n).inv ≫ nerveMap (Pi.eval (fun _ : Fin n => Type) i) ≫
      underlyingIso.hom, fun i => isAssociatedFunctor_rho n i, ?_⟩
    have h1 : IsIso (Pi.lift fun i : Fin n => nerveMap (Pi.eval (fun _ : Fin n => Type) i)) :=
      isIso_pi_lift_nerveMap_eval _
    have h2 : (Pi.lift fun i : Fin n => (fibreIso n).inv ≫
          nerveMap (Pi.eval (fun _ : Fin n => Type) i) ≫ underlyingIso.hom) =
        (fibreIso n).inv ≫
          (Pi.lift fun i : Fin n => nerveMap (Pi.eval (fun _ : Fin n => Type) i)) ≫
            Limits.Pi.map (fun _ : Fin n => underlyingIso.hom) := by
      refine Limits.Pi.hom_ext _ _ fun i => ?_
      simp
    rw [h2]
    have : InnerFibration proj := isCoCartesianFibration_proj.1
    exact isEquivalence_of_isIso _

end TypeFam

end InfinityCat
