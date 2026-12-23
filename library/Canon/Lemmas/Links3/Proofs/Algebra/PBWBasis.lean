/-
The bases of the components of a braiding of finite Cartan type.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Components.PositiveParts
import Canon.Published3.Algebra.PBWBasis

/-!
# PBW bases of the components of a braiding of finite Cartan type

The root vectors at the positions of a component give a PBW basis of its algebra, with all
exponents, and this basis has leading terms.

## Main results

* `Published3.Links.PBWBasis.isPBWBasis_componentBases`: the bases of the components are PBW bases.
* `Published3.Links.PBWBasis.hasLeadingTerms_leadingBases`: they have leading terms.
-/

open GarsideBaxter.FiniteGeneration.Pointed Submodule

namespace Published3.Links.PBWBasis

section OrderedMonomial

variable {ι A B : Type*} [Fintype ι] [LinearOrder ι] [Monoid A] [Monoid B]

/-- Powers with the exponent zero can be left out of an ordered monomial. -/
theorem orderedMonomial_extend (x : ι → A) {p : ι → Prop} [DecidablePred p] (a : {i // p i} → ℕ) :
    orderedMonomial x (Function.extend Subtype.val a 0) =
      orderedMonomial (fun i : {i // p i} => x i) a := by
  have h : (Finset.univ : Finset {i // p i}).sort.map Subtype.val =
      (Finset.univ : Finset ι).sort.filter p := by
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·))
      (List.pairwise_map.2 (Finset.pairwise_sort _ _)) ((Finset.pairwise_sort _ _).filter _)
      ((List.perm_ext_iff_of_nodup ((Finset.sort_nodup _ _).map Subtype.val_injective)
        ((Finset.sort_nodup _ _).filter _)).2 fun i => ?_)
    simp
  have h1 (l : List ι) : ((l.filter p).map fun i => x i ^ Function.extend Subtype.val a 0 i).prod =
      (l.map fun i => x i ^ Function.extend Subtype.val a 0 i).prod := by
    induction l with
    | nil => rfl
    | cons i l ih => by_cases hi : p i <;> simp [hi, ih]
  rw [orderedMonomial, ← h1, ← h, List.map_map, orderedMonomial]
  congr 2
  funext i
  simp

theorem map_orderedMonomial (f : A →* B) (x : ι → A) (a : ι → ℕ) :
    f (orderedMonomial x a) = orderedMonomial (fun i => f (x i)) a := by
  simp [orderedMonomial, map_list_prod, Function.comp_def]

/-- Over the positions of a list the ordered monomial is the product of the list of powers. -/
theorem orderedMonomial_fin {n : ℕ} (x : Fin n → A) (a : Fin n → ℕ) :
    orderedMonomial x a = (List.ofFn fun i => x i ^ a i).prod := by
  have h : (Finset.univ : Finset (Fin n)).sort = List.finRange n :=
    List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ _) (List.pairwise_le_finRange n)
      (Multiset.coe_eq_coe.1 (Finset.sort_eq _ _))
  rw [orderedMonomial, h, List.ofFn_eq_map]

end OrderedMonomial

variable {k ι Γ : Type*} [Field k] [Fintype ι] [DecidableEq ι] [CommGroup Γ] {D : Datum k Γ ι}

/-- An exponent of a component is determined by its values at the variables of the component. -/
theorem extend_restrict {σ : Type*} {p : σ → Prop} {a : σ → ℕ} (h : ∀ r, ¬p r → a r = 0) :
    Function.extend Subtype.val (fun r : {r // p r} => a r) 0 = a :=
  funext fun r => by
    by_cases hr : p r
    · exact Subtype.val_injective.extend_apply (fun r : {r // p r} => a r) 0 ⟨r, hr⟩
    · simp [hr, h r hr]

/-- The basis of a component, indexed by the exponents of its variables. -/
theorem exists_basis {S : Linking D} {σ : Type*} [Fintype σ] (P : S.ComponentBases σ) (n : ℕ) :
    ∃ b : Module.Basis ({r // P.part r = n} → ℕ) k (S.ComponentAlgebra n),
      ∀ a, b a = S.componentMk n (P.mono (Function.extend Subtype.val a 0)) := by
  let e : P.ExpAt n ≃ ({r // P.part r = n} → ℕ) :=
    { toFun α r := α.1 r
      invFun a := ⟨Function.extend Subtype.val a 0, fun r hr => by simp [hr]⟩
      left_inv α := Subtype.ext (extend_restrict α.2)
      right_inv a := funext fun r => by simp }
  exact ⟨(Module.Basis.mk (P.linearIndependent n) (P.span_eq_top n).ge).reindex e, fun a => by
    rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]
    rfl⟩

variable (T : CartanTypeDatum D.braiding) (lam : ι → ι → k)
  (hlam : ∀ a b, lam a b ≠ 0 → D.χ a * D.χ b = 1)

/-- The basis of a component consists of the ordered monomials in the root vectors. -/
theorem componentMk_mono (n : ℕ) (a : {r // (T.componentBases lam hlam).part r = n} → ℕ) :
    (T.linking lam hlam).componentMk n
        ((T.componentBases lam hlam).mono (Function.extend Subtype.val a 0)) =
      orderedMonomial (fun r : {r // (T.componentBases lam hlam).part r = n} =>
        (T.linking lam hlam).componentMk n (T.rootVec r)) a := by
  have h : (T.componentBases lam hlam).mono (Function.extend Subtype.val a 0) =
      orderedMonomial T.rootVec (Function.extend Subtype.val a 0) := (orderedMonomial_fin _ _).symm
  rw [h, orderedMonomial_extend]
  exact map_orderedMonomial ((T.linking lam hlam).componentMk n).toMonoidHom _ _

/-- **The bases of the components are PBW bases** in the root vectors. -/
theorem isPBWBasis_componentBases (n : ℕ) :
    IsPBWBasis k (fun r : {r // (T.componentBases lam hlam).part r = n} =>
      (T.linking lam hlam).componentMk n (T.rootVec r)) ⊤ := by
  obtain ⟨b, hb⟩ := exists_basis (T.componentBases lam hlam) n
  refine ⟨b.reindex (Equiv.subtypeUnivEquiv fun a i => ENat.natCast_lt_top _).symm, fun a => ?_⟩
  rw [Module.Basis.reindex_apply, hb, componentMk_mono]
  rfl

/-- **The bases of the components have leading terms** for the orders on their exponents. -/
theorem hasLeadingTerms_leadingBases (n : ℕ) :
    ∃ b : Module.Basis ({r // (T.leadingBases lam hlam).part r = n} → ℕ) k
        ((T.linking lam hlam).ComponentAlgebra n),
      (∀ a, b a = orderedMonomial (fun r : {r // (T.leadingBases lam hlam).part r = n} =>
        (T.linking lam hlam).componentMk n (T.rootVec r)) a) ∧
        HasLeadingTerms
          (fun a => (T.leadingBases lam hlam).ord n (Function.extend Subtype.val a 0)) b := by
  obtain ⟨b, hb⟩ := exists_basis (T.leadingBases lam hlam).toComponentBases n
  refine ⟨b, fun a => (hb a).trans (componentMk_mono T lam hlam n a), fun a a' => ?_⟩
  have h0 (a : {r // (T.leadingBases lam hlam).part r = n} → ℕ) (r)
      (hr : (T.leadingBases lam hlam).part r ≠ n) : Function.extend Subtype.val a 0 r = 0 := by
    simp [hr]
  have hadd : Function.extend Subtype.val (a + a') (0 : Fin T.w.length → ℕ) =
      Function.extend Subtype.val a 0 + Function.extend Subtype.val a' 0 := by
    rw [← Function.extend_add, add_zero]
  obtain ⟨c, hc, h⟩ := (T.leadingBases lam hlam).mono_mul n ⟨_, h0 a⟩ ⟨_, h0 a'⟩
  refine ⟨Units.mk0 c hc, ?_⟩
  rw [hb, hb, hb, ← map_mul, hadd]
  refine span_mono ?_ h
  rintro _ ⟨γ, hγ, rfl⟩
  have hγ' := extend_restrict γ.2
  exact ⟨fun r => γ.1 r, by simpa only [Set.mem_ofPred, hγ', hadd] using hγ, by rw [hb, hγ']⟩

end Published3.Links.PBWBasis
