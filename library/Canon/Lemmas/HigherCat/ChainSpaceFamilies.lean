import Canon.InfinityCat.FinPointedSmash
import Canon.Lemmas.HigherCat.ChainSpaceOne
import Mathlib.CategoryTheory.Pi.Basic

/-!
# The `Γ`-object of families of chains of composite monotone predicates

A map of pointed finite sets carries a finite family of composite monotone predicates to the
family of the disjunctions over its fibres.  So the uple spaces of finite families of chains of
composite monotone predicates form a `Γ`-object, the candidate for the `Γ`-object of composite
algebras of the truth values with disjunction.  For one tensor product the slices of its values
are nerves of products of categories in which every isomorphism is an identity, so the 2-fold
Segal spaces underlying its values are complete.

## Main definitions

* `PropFam.CompPred.fibreSup`: the disjunctions over the fibres of a map.
* `PropFam.chainFamilies`: families of chains, as a functor of the pointed finite set.
* `PropFam.chainGamma`: the `Γ`-object of these families, with discrete levels.

## Main results

* `PropFam.chainFamilies_map_iff`: the maps of families take disjunctions over fibres.
* `PropFam.isCompleteNFoldSegal_underlyingSegal_chainGamma_one`: completeness for one tensor
  product.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace InfinityCat

/-! ### Powers of discrete levels -/

/-- The `c`-th power of a set, as a functor. -/
def typePower (c : ℕ) : Type u ⥤ Type u where
  obj T := Fin c → T
  map f := ↾fun x i => f (x i)

/-- The nerve of a power of a category is the power of its nerve. -/
def nervePowerIso (c : ℕ) (C : Type u) [Category.{u} C] :
    nerve (Fin c → C) ≅ nerve C ⋙ typePower c :=
  NatIso.ofComponents
    (fun _ => Equiv.toIso
      { toFun := fun F i => F ⋙ Pi.eval (fun _ : Fin c => C) i
        invFun := fun G => Functor.pi' G
        left_inv := fun _ => CategoryTheory.Functor.pi_ext _ _ fun _ => rfl
        right_inv := fun _ => rfl })
    (fun _ => rfl)

/-- If every isomorphism of a category is an identity, the power of its nerve is, with discrete
levels, a complete Segal space. -/
theorem isCompleteSegalSpace_nerve_typePower (c : ℕ) (C : Type u) [Category.{u} C]
    (h : ∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ e : a = b, f = eqToHom e) :
    IsCompleteSegalSpace ((nerve C ⋙ typePower c) ⋙ discrete) := by
  refine IsCompleteSegalSpace.of_iso (Functor.isoWhiskerRight (nervePowerIso c C) discrete)
    ((isCompleteSegalSpace_nerve_comp_discrete_iff _).2 fun a b f hf => ?_)
  have hi : ∀ i, ∃ e : a i = b i, f i = eqToHom e := fun i =>
    h _ _ _ (inferInstanceAs (IsIso ((Pi.eval (fun _ : Fin c => C) i).map f)))
  choose e he using hi
  obtain rfl : a = b := funext e
  exact ⟨rfl, funext fun i => he i⟩

namespace PropFam

variable {n : ℕ}

/-- The disjunctions over the fibres of a map of pointed finite sets of a family of composite
monotone predicates. -/
def CompPred.fibreSup {a b : ℕ} (α : Fin a → Option (Fin b)) {I : Fin n → SimplexCategory}
    (P : Fin a → CompPred.{u} n I) (j : Fin b) : CompPred.{u} n I :=
  ⟨fun ξ => ∃ i, α i = some j ∧ (P i).1 ξ, fun _ _ h ⟨i, hi, hξ⟩ => ⟨i, hi, (P i).mono h hξ⟩,
    fun _ ⟨i, hi, hξ⟩ => by
      obtain ⟨a, c, hc⟩ := (P i).exists_actCell hξ
      exact ⟨a, c, i, hi, hc⟩⟩

/-- The disjunctions over the fibres of a family of chains, as a monotone family. -/
def chainFibreSup {a b : ℕ} (α : Fin a → Option (Fin b)) (K : Fin (n + 1) → SimplexCategory)
    (c : Fin a → (chainType.{u} n).obj (op K)) (j : Fin b) :
    (chainType.{u} n).obj (op K) :=
  (chainEquiv K).symm
    ⟨fun r => CompPred.fibreSup α (fun i => chainEquiv K (c i) r) j,
      fun _ _ h _ ⟨i, hi, hξ⟩ => ⟨i, hi, (chainEquiv K (c i)).monotone h _ hξ⟩⟩

/-- The disjunctions over the fibres commute with the structure maps. -/
theorem map_chainFibreSup {a b : ℕ} (α : Fin a → Option (Fin b))
    {K K' : Fin (n + 1) → SimplexCategory} (f : K' ⟶ K)
    (c : Fin a → (chainType.{u} n).obj (op K)) (j : Fin b) :
    chainFibreSup α K' (fun i => (chainType n).map f.op (c i)) j =
      (chainType n).map f.op (chainFibreSup α K c j) :=
  (chainEquiv K').injective (OrderHom.ext _ _ (funext fun _ => CompPred.ext fun _ => Iff.rfl))

/-- Finite families of chains of composite monotone predicates, as a functor of the pointed
finite set of indices: a map takes the disjunctions over its fibres. -/
def chainFamilies (n : ℕ) : FinPtd.{u} ⥤ (Fin (n + 1) → SimplexCategory)ᵒᵖ ⥤ Type u where
  obj a := chainType.{u} n ⋙ typePower a.card
  map α :=
    { app := fun K => ↾fun c => chainFibreSup α K.unop c
      naturality := fun K K' g => by
        ext c
        exact funext fun j => map_chainFibreSup α g.unop c j }
  map_id a := by
    ext K c
    exact funext fun j => (chainEquiv K.unop).injective (OrderHom.ext _ _ (funext fun r =>
      CompPred.ext fun ξ => ⟨fun ⟨i, hi, hξ⟩ => Option.some.inj hi ▸ hξ,
        fun hξ => ⟨j, rfl, hξ⟩⟩))
  map_comp α β := by
    ext K c
    refine funext fun j => (chainEquiv K.unop).injective (OrderHom.ext _ _ (funext fun r =>
      CompPred.ext fun ξ => ⟨?_, ?_⟩))
    · rintro ⟨i, hi, hξ⟩
      obtain ⟨l, hl, hl'⟩ := Option.bind_eq_some_iff.1 hi
      exact ⟨l, hl', i, hl, hξ⟩
    · rintro ⟨l, hl', i, hl, hξ⟩
      exact ⟨i, Option.bind_eq_some_iff.2 ⟨l, hl, hl'⟩, hξ⟩

/-- The map of families induced by a map of pointed finite sets takes disjunctions over its
fibres. -/
theorem chainFamilies_map_iff {a b : FinPtd.{u}} (α : a ⟶ b)
    (K : Fin (n + 1) → SimplexCategory) (c : Fin a.card → (chainType.{u} n).obj (op K))
    (j : Fin b.card) (r : Fin ((K (Fin.last n)).len + 1))
    (ξ : DeltaN.corolla.{u} n ⟶ DeltaN.of ((initFunctor n).obj K)) :
    (chainEquiv K (((chainFamilies n).map α).app (op K) c j) r).1 ξ ↔
      ∃ i, α i = some j ∧ (chainEquiv K (c i) r).1 ξ :=
  Iff.rfl

/-- The `Γ`-object of families of chains of composite monotone predicates, with discrete
levels. -/
def chainGamma (n : ℕ) : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1) :=
  FinPtd.ofGamma.{u} ⋙ chainFamilies n ⋙ (Functor.whiskeringRight _ _ _).obj discrete

/-- For one tensor product, every slice of a value of the `Γ`-object of families of chains is a
complete Segal space. -/
theorem isCompleteSegalSpace_chainGamma_one_slice (m : SegalGamma) (i : Fin 2)
    (K : Fin 2 → SimplexCategory) :
    IsCompleteSegalSpace (((chainGamma.{u} 1).obj m).slice i K) := by
  let c := (FinPtd.ofGamma.{u}.obj m).card
  let ev := (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)
  suffices h : ∃ (C : Type u) (_ : Category.{u} C),
      (∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ e : a = b, f = eqToHom e) ∧
        Nonempty ((sliceFunctor i K).op ⋙ chainType.{u} 1 ≅ nerve C) by
    obtain ⟨C, _, hC, ⟨e⟩⟩ := h
    exact IsCompleteSegalSpace.of_iso
      (Functor.isoWhiskerRight (Functor.isoWhiskerRight e.symm (typePower c)) discrete)
      (isCompleteSegalSpace_nerve_typePower c C hC)
  obtain rfl | rfl : i = (0 : Fin 1).castSucc ∨ i = Fin.last 1 := by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact ⟨Bim (ULift.{u} (Fin ((K (Fin.last 1)).len + 1) →o Prop)), inferInstance,
      fun _ _ f _ => Bim.eq_eqToHom_of_isIso f,
      ⟨eqToIso (congrArg (· ⋙ ev) (chainSpace_slice_castSucc.{u} (0 : Fin 1) K)) ≪≫
        chainSliceIso ((initFunctor 1).obj K) (K (Fin.last 1))⟩⟩
  · exact ⟨CompPredLift.{u} 1 ((initFunctor 1).obj K), inferInstance,
      forall_isIso_eq_eqToHom_of_partialOrder _,
      ⟨eqToIso (congrArg (· ⋙ ev) (chainSpace_slice_last.{u} K))⟩⟩

/-- For one tensor product, the 2-fold Segal space underlying a value of the `Γ`-object of
families of chains is complete. -/
theorem isCompleteNFoldSegal_underlyingSegal_chainGamma_one (m : SegalGamma) :
    IsCompleteNFoldSegal ((underlyingSegal 2).obj ((chainGamma.{u} 1).obj m)) :=
  isCompleteNFoldSegal_underlyingSegal_two_comp_discrete
    ((chainFamilies.{u} 1).obj (FinPtd.ofGamma.{u}.obj m))
    (fun i K => (isCompleteSegalSpace_chainGamma_one_slice m i K).1)
    fun i K => isCompleteSegalSpace_chainGamma_one_slice m i (zeroAfter i K)

end PropFam

end InfinityCat
