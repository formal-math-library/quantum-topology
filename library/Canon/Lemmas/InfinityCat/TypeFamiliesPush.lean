import Canon.Lemmas.InfinityCat.TypeFamiliesMonoidal
import Canon.Lemmas.InfinityCat.NerveAssociated

/-!
# Pushforwards of finite families of types

For the nerve of finite families of types over the nerve of pointed finite sets, the functor
associated to the edge of a pointed map `α` from `⟨m⟩` to `⟨k⟩` is the pushforward of
`m`-tuples of types along `α`: the member of index `j` of the pushforward is the disjoint
union of the members of index `i` with `α i = j`.  For the pointed map that sends every point
other than the base point to `1` this is the disjoint union of the `n` members: the `n`-fold
tensor product of this symmetric monoidal ∞-category is the disjoint union.

## Main definitions and results

* `InfinityCat.TypeFam.pushFunctor α`: the pushforward along `α`, a functor from `m`-tuples to
  `k`-tuples of types.
* `InfinityCat.TypeFam.isAssociatedFunctor_pushFunctor`: the pushforward along `α` is a
  functor associated to the edge of `α`.
* `InfinityCat.TypeFam.sigmaFunctor n`: the disjoint union of `n` types, as a functor.
* `InfinityCat.TypeFam.isAssociatedFunctor_fold`: the disjoint union is a functor associated
  to the edge of the pointed map that sends every point other than the base point to `1`.
* `InfinityCat.TypeFam.exists_iso_pushFunctor_of_isAssociatedFunctor`,
  `InfinityCat.TypeFam.exists_iso_sigmaFunctor_of_isAssociatedFunctor`,
  `InfinityCat.TypeFam.exists_iso_eval_of_isAssociatedFunctor`: every functor associated to
  one of these edges is the nerve of a functor naturally isomorphic to the pushforward, to the
  disjoint union, to the member of index `i`.
-/

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

namespace TypeFam

/-- The pushforward of `m`-tuples of types along a pointed map `α` from `⟨m⟩` to `⟨k⟩`, as a
functor to `k`-tuples of types: the member of index `j` of the pushforward is the disjoint
union of the members of index `i` with `α i = j`. -/
def pushFunctor {m k : ℕ} (α : Fin m → Option (Fin k)) : (Fin m → Type) ⥤ (Fin k → Type) where
  obj X := (push α X).mem
  map φ := fun _ => ↾fun x => ⟨x.1, φ x.1.1 x.2⟩

/-- The partial map to the pushforward is undefined on the members whose index is sent to the
base point. -/
theorem toPushFun_of_eq_none {m k : ℕ} (α : Fin m → Option (Fin k)) (X : Fin m → Type)
    {i : Fin m} (h : α i = none) (a : X i) : toPushFun α X ⟨i, a⟩ = none := by
  unfold toPushFun
  split
  · rfl
  · next j h' => exact absurd (h.symm.trans h') (by simp)

/-- The morphisms from the families of `m` types to their pushforwards along a pointed map
`α` form a natural transformation. -/
def pushTransformation {m k : ℕ} (α : Fin m → Option (Fin k)) :
    fam m ⟶ pushFunctor α ⋙ fam k where
  app X := toPush α X
  naturality X Y f := by
    refine hom_ext (funext fun j => ?_) (funext fun x => ?_)
    · change (some j).bind α = (α j).bind some
      exact (Option.bind_fun_some _).symm
    · obtain ⟨i, a⟩ := x
      change Fin m at i
      change X i at a
      change toPushFun α Y ⟨i, f i a⟩ = (toPushFun α X ⟨i, a⟩).bind
        fun z => some ⟨z.1, ⟨z.2.1, f z.2.1.1 z.2.2⟩⟩
      cases h : α i with
      | none =>
        rw [toPushFun_of_eq_none α Y h, toPushFun_of_eq_none α X h]
        rfl
      | some j =>
        rw [toPushFun_mk α Y ⟨i, h⟩, toPushFun_mk α X ⟨i, h⟩]
        rfl

/-- The natural transformation to the pushforwards along `α` lies over `α`. -/
theorem transformationFunctor_pushTransformation_comp_index {m k : ℕ}
    (α : FinPtd.of.{1} m ⟶ FinPtd.of k) :
    transformationFunctor (pushTransformation α) ⋙ index =
      CategoryTheory.Prod.fst (Fin 2) (Fin m → Type) ⋙ ComposableArrows.mk₁ α := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨i, X⟩
    fin_cases i <;> rfl
  · rintro ⟨i, X⟩ ⟨j, Y⟩ ⟨f, g⟩
    fin_cases i <;> fin_cases j
    · exact heq_of_eq rfl
    · exact heq_of_eq (funext fun a => Option.bind_fun_some (α a))
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
    · exact heq_of_eq rfl

/-- The pushforward along a pointed map `α` from `⟨m⟩` to `⟨k⟩` is a functor associated to the
edge of `α`, under the identifications of the fibres over `⟨m⟩` and `⟨k⟩` with the nerves of
the categories of `m`-tuples and of `k`-tuples of types. -/
theorem isAssociatedFunctor_pushFunctor {m k : ℕ} (α : FinPtd.of.{1} m ⟶ FinPtd.of k) :
    IsAssociatedFunctor proj (nerve.edgeMk α)
      ((fibreIso m).inv ≫ nerveMap (pushFunctor α) ≫ (fibreIso k).hom) :=
  isAssociatedFunctor_of_transformation index α (pushFunctor α) (pushTransformation α)
    (fibreIso m) (fibreIso_hom_ι m) (fibreIso k) (fibreIso_hom_ι k)
    (transformationFunctor_pushTransformation_comp_index α)
    (fun X => isCoCartesianEdge_toPush α X)

/-- The disjoint union of an `n`-tuple of types, as a functor from `n`-tuples of types to
types. -/
def sigmaFunctor (n : ℕ) : (Fin n → Type) ⥤ Type where
  obj X := Σ i, X i
  map φ := ↾fun x => ⟨x.1, φ x.1 x.2⟩

/-- The partial map from the disjoint union of a family of `n` types to the one-member family
of that disjoint union: the identity. -/
def foldFun {n : ℕ} (X : Fin n → Type) (x : Σ i, X i) : Option (Σ _ : Fin 1, Σ i, X i) :=
  some ⟨0, x⟩

/-- The morphism from a family of `n` types to the one-member family of its disjoint union,
over the pointed map that sends every point other than the base point to `1`. -/
def foldHom {n : ℕ} (X : Fin n → Type) : (fam n).obj X ⟶ single.obj (Σ i, X i) :=
  ⟨(FinPtd.fold.{1} n, foldFun X), fun _ => rfl⟩

/-- The edge of the morphism to the disjoint union is coCartesian. -/
theorem isCoCartesianEdge_foldHom {n : ℕ} (X : Fin n → Type) :
    IsCoCartesianEdge proj (ComposableArrows.mk₁ (foldHom X)) := by
  refine isCoCartesianEdge_of_bijective _ fun (y : Σ _ : Fin 1, Σ i, X i) => ?_
  obtain ⟨j, a⟩ := y
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact ⟨a, rfl, fun b hb =>
    congrArg (fun z : Σ _ : Fin 1, Σ i, X i => z.2) (Option.some.inj hb)⟩

/-- The morphisms from the families of `n` types to their disjoint unions form a natural
transformation. -/
def foldTransformation (n : ℕ) : fam n ⟶ sigmaFunctor n ⋙ single where
  app X := foldHom X
  naturality X Y f := by
    refine hom_ext (funext fun j => ?_) (funext fun x => ?_)
    · change (some j).bind (FinPtd.fold.{1} n) = (FinPtd.fold.{1} n j).bind some
      exact (Option.bind_fun_some _).symm
    · rfl

/-- The natural transformation to the disjoint unions lies over the pointed map that sends
every point other than the base point to `1`. -/
theorem transformationFunctor_foldTransformation_comp_index (n : ℕ) :
    transformationFunctor (foldTransformation n) ⋙ index =
      CategoryTheory.Prod.fst (Fin 2) (Fin n → Type) ⋙
        ComposableArrows.mk₁ (FinPtd.fold.{1} n) := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨i, X⟩
    fin_cases i <;> rfl
  · rintro ⟨i, X⟩ ⟨j, Y⟩ ⟨f, g⟩
    fin_cases i <;> fin_cases j
    · exact heq_of_eq rfl
    · exact heq_of_eq (funext fun a => Option.bind_fun_some (FinPtd.fold.{1} n a))
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
    · exact heq_of_eq rfl

/-- The disjoint union of `n` types is an `n`-fold tensor product of the nerve of finite
families of types: it is a functor associated to the edge of the pointed map that sends every
point other than the base point to `1`, under the identifications of the fibre over `⟨n⟩` with
the nerve of `n`-tuples of types and of the underlying ∞-category with the nerve of types. -/
theorem isAssociatedFunctor_fold (n : ℕ) :
    IsAssociatedFunctor proj (NFin.fold n)
      ((fibreIso n).inv ≫ nerveMap (sigmaFunctor n) ≫ underlyingIso.hom) :=
  isAssociatedFunctor_of_transformation index (FinPtd.fold.{1} n) (sigmaFunctor n)
    (foldTransformation n) (fibreIso n) (fibreIso_hom_ι n) underlyingIso underlyingIso_hom_ι
    (transformationFunctor_foldTransformation_comp_index n)
    (fun X => isCoCartesianEdge_foldHom X)

/-- Every functor associated to the edge of a pointed map `α` is the nerve of a functor
naturally isomorphic to the pushforward along `α`. -/
theorem exists_iso_pushFunctor_of_isAssociatedFunctor {m k : ℕ}
    (α : FinPtd.of.{1} m ⟶ FinPtd.of k)
    {F : (fibre proj (NFin.pt m) : SSet.{1}) ⟶ fibre proj (NFin.pt k)}
    (hF : IsAssociatedFunctor proj (nerve.edgeMk α) F) :
    ∃ Φ : (Fin m → Type) ⥤ (Fin k → Type), Nonempty (Φ ≅ pushFunctor α) ∧
      F = (fibreIso m).inv ≫ nerveMap Φ ≫ (fibreIso k).hom :=
  exists_iso_of_isAssociatedFunctor index α (pushFunctor α) (pushTransformation α)
    (fibreIso m) (fibreIso_hom_ι m) (fibreIso k) (fibreIso_hom_ι k)
    (transformationFunctor_pushTransformation_comp_index α)
    (fun X => isCoCartesianEdge_toPush α X) hF

/-- Every `n`-fold tensor product of the nerve of finite families of types, that is, every
functor associated to the edge of the pointed map that sends every point other than the base
point to `1`, is the nerve of a functor naturally isomorphic to the disjoint union. -/
theorem exists_iso_sigmaFunctor_of_isAssociatedFunctor (n : ℕ)
    {T : (fibre proj (NFin.pt n) : SSet.{1}) ⟶ underlying proj}
    (hT : IsAssociatedFunctor proj (NFin.fold n) T) :
    ∃ Φ : (Fin n → Type) ⥤ Type, Nonempty (Φ ≅ sigmaFunctor n) ∧
      T = (fibreIso n).inv ≫ nerveMap Φ ≫ underlyingIso.hom :=
  exists_iso_of_isAssociatedFunctor index (FinPtd.fold.{1} n) (sigmaFunctor n)
    (foldTransformation n) (fibreIso n) (fibreIso_hom_ι n) underlyingIso underlyingIso_hom_ι
    (transformationFunctor_foldTransformation_comp_index n)
    (fun X => isCoCartesianEdge_foldHom X) hT

/-- Every functor associated to the edge `ρ^i` is the nerve of a functor naturally isomorphic
to the functor taking the member of index `i`. -/
theorem exists_iso_eval_of_isAssociatedFunctor (n : ℕ) (i : Fin n)
    {F : (fibre proj (NFin.pt n) : SSet.{1}) ⟶ underlying proj}
    (hF : IsAssociatedFunctor proj (NFin.rho n i) F) :
    ∃ Φ : (Fin n → Type) ⥤ Type, Nonempty (Φ ≅ Pi.eval (fun _ : Fin n => Type) i) ∧
      F = (fibreIso n).inv ≫ nerveMap Φ ≫ underlyingIso.hom :=
  exists_iso_of_isAssociatedFunctor index (FinPtd.rho.{1} n i)
    (Pi.eval (fun _ : Fin n => Type) i) (evalTransformation n i)
    (fibreIso n) (fibreIso_hom_ι n) underlyingIso underlyingIso_hom_ι
    (transformationFunctor_evalTransformation_comp_index n i)
    (fun X => isCoCartesianEdge_evalHom i X) hF

end TypeFam

end InfinityCat
