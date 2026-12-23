/-
Functors of disjoint groups of variables.
-/
import Canon.Lemmas.FurtherProofs.CatC.Proofs.KellyExists

/-!
# Restriction along Kelly products of disjoint groups of variables

For Kelly products `q l` of disjoint groups of variables, the right exact functors of the variables
in some of these groups are the right exact functors of the Kelly products of these groups.

## Main results

* `FurtherProofs.CatC.IsMultiRex.pi_comp`: functors of the Kelly products restrict.
* `FurtherProofs.CatC.existsUnique_whiskerLeft_pi`: restriction is fully faithful.
* `FurtherProofs.CatC.exists_extension_pi`: restriction is essentially surjective.
-/

open CategoryTheory CategoryTheory.Limits

namespace FurtherProofs.CatC

variable {ι : Type} {A : ι → Type} [∀ i, SmallCategory (A i)] [∀ i, Preadditive (A i)]
  [∀ i, Linear ℂ (A i)] {κ : Type} {K : κ → Type} [∀ l, SmallCategory (K l)]
  [∀ l, Preadditive (K l)] [∀ l, Linear ℂ (K l)] {S : κ → Set ι} {q : ∀ l, (∀ i, A i) ⥤ K l}

/-- Functors of several variables restrict along functors of disjoint groups of variables. -/
theorem IsMultiRex.pi_comp {E : Type*} [Category.{0} E] [Preadditive E] [Linear ℂ E]
    [∀ i, HasFiniteColimits (A i)] (hS : Pairwise fun l l' => Disjoint (S l) (S l'))
    (hq : ∀ l, IsMultiRex (S l) (q l)) {R : Set κ} {T : (∀ l, K l) ⥤ E} (hT : IsMultiRex R T) :
    IsMultiRex (⋃ l ∈ R, S l) (Functor.pi' q ⋙ T) where
  isRex i hi φ hφ := by
    obtain ⟨l, hl, hi⟩ := Set.mem_iUnion₂.1 hi
    have h (l' : κ) : ∃ c, l' ≠ l → Nonempty (φ ⋙ q l' ≅ (Functor.const _).obj c) := by
      by_cases h : l' = l
      · exact ⟨(q l').obj fun j => ⊥_ (A j), fun h' => (h' h).elim⟩
      · obtain ⟨c, hc⟩ := (hq l').exists_iso_const (Set.disjoint_right.1 (hS h) hi) hφ
        exact ⟨c, fun _ => hc⟩
    choose c hc using h
    obtain ⟨ψ, hψ, hψ'⟩ := exists_isSlot l c
    have e (l' : κ) : Nonempty ((φ ⋙ Functor.pi' q) ⋙ Pi.eval K l' ≅
        ((φ ⋙ q l) ⋙ ψ) ⋙ Pi.eval K l') := by
      by_cases h : l' = l
      · obtain ⟨e⟩ := hψ
        subst h
        exact ⟨Functor.isoWhiskerLeft (φ ⋙ q _) e.symm⟩
      · obtain ⟨e⟩ := hc l' h
        obtain ⟨e'⟩ := hψ' l' h
        exact ⟨e ≪≫ (Functor.isoWhiskerLeft (φ ⋙ q l) e').symm⟩
    exact (((hq l).isRex i hi φ hφ).comp (hT.isRex l hl ψ ⟨hψ, fun j hj => ⟨_, hψ' j hj⟩⟩)).of_iso
      (Functor.isoWhiskerRight (NatIso.pi' fun l' => (e l').some) T).symm
  isIso_map f hf := hT.isIso_map _ fun l hl => (hq l).isIso_map f fun i hi =>
    hf i (Set.mem_biUnion hl hi)

variable [∀ l, HasFiniteColimits (K l)] {E : Type 1} [Category.{0} E] [Preadditive E] [Linear ℂ E]

/-- Restriction along Kelly products is bijective on transformations between functors of one
variable. -/
theorem bijective_whiskerLeft_pi_singleton (hq : ∀ l, IsKelly (S l) (q l)) {l : κ}
    {T T' : (∀ l, K l) ⥤ E} (hT : IsMultiRex {l} T) (hT' : IsMultiRex {l} T') :
    Function.Bijective (Functor.whiskerLeft (Functor.pi' q) : (T ⟶ T') → _) := by
  obtain ⟨G, hG, ⟨e⟩⟩ := hT.exists_iso_eval
  obtain ⟨G', hG', ⟨e'⟩⟩ := hT'.exists_iso_eval
  exact bijective_whiskerLeft_of_iso e e' ((Function.Bijective.of_comp_iff _
    ((isKelly_eval l).bijective_whiskerLeft hG hG')).1 ((hq l).bijective_whiskerLeft hG hG'))

variable [∀ i, HasFiniteColimits (A i)] [Finite κ]

/-- Restriction along Kelly products of disjoint groups of variables is bijective on
transformations. -/
theorem bijective_whiskerLeft_pi (hS : Pairwise fun l l' => Disjoint (S l) (S l'))
    (hq : ∀ l, IsKelly (S l) (q l)) {R : Set κ} {T T' : (∀ l, K l) ⥤ E} (hT : IsMultiRex R T)
    (hT' : IsMultiRex R T') :
    Function.Bijective (Functor.whiskerLeft (Functor.pi' q) : (T ⟶ T') → _) := by
  induction R, R.toFinite using Set.Finite.induction_on generalizing T T' with
  | empty =>
    have := hasInitial_pi (A := A)
    have := hasInitial_pi (A := K)
    let t (F : (∀ l, K l) ⥤ ∀ l, K l) : (Functor.const _).obj (⊥_ (∀ l, K l)) ⟶ F :=
      { app := fun _ => initial.to _ }
    exact bijective_whiskerLeft_of_zigzag (σ := (Functor.const _).obj (⊥_ (∀ i, A i))) (t _) (t _)
      { app := fun _ => initial.to _ } (fun _ => initial.hom_ext _ _)
      (fun _ => hT.isIso_map _ fun _ h => h.elim) fun _ => hT'.isIso_map _ fun _ h => h.elim
  | @insert l R hl _ ih =>
    have hl' : Disjoint {l} R := Set.disjoint_singleton_left.2 hl
    obtain ⟨B, hB₁, hB₂, ⟨e⟩⟩ := IsMultiRex.exists_family hl' hT
    obtain ⟨B', hB'₁, hB'₂, ⟨e'⟩⟩ := IsMultiRex.exists_family hl' hT'
    refine bijective_whiskerLeft_of_iso e e' ((Function.Bijective.of_comp_iff _
      (bijective_whiskerLeft_diag hl' (isIso_map_of_sect hB₁ hB₂)
        (isIso_map_of_sect hB'₁ hB'₂))).1 ?_)
    have h {B : (∀ l, K l) × (∀ l, K l) ⥤ E} (hB : ∀ b, IsMultiRex {l} (Prod.sectL _ b ⋙ B))
        (hB' : ∀ a, IsMultiRex R (Prod.sectR a _ ⋙ B)) {a b : (∀ i, A i) × (∀ i, A i)} (f : a ⟶ b)
        (hf : ∀ i ∈ S l, IsIso (f.1 i)) (hf' : ∀ i ∈ ⋃ l ∈ R, S l, IsIso (f.2 i)) :
        IsIso (((Functor.pi' q).prod (Functor.pi' q) ⋙ B).map f) :=
      isIso_map_of_sect hB hB' (((Functor.pi' q).prod (Functor.pi' q)).map f)
        (fun l' h => by
          obtain rfl : l' = l := h
          exact (hq l').isMultiRex.isIso_map _ hf)
        fun l' h => (hq l').isMultiRex.isIso_map _ fun i hi => hf' i (Set.mem_biUnion h hi)
    exact bijective_whiskerLeft_prod' (u := Functor.pi' q) (v := Functor.pi' q)
      (fun b b' => bijective_whiskerLeft_pi_singleton hq (hB₁ b) (hB'₁ b'))
      (fun a a' => ih (hB₂ a) (hB'₂ a'))
      (bijective_whiskerLeft_diag (Set.disjoint_iUnion₂_right.2 fun l' h =>
        hS (ne_of_mem_of_not_mem h hl).symm) (h hB₁ hB₂) (h hB'₁ hB'₂))

/-- Restriction along Kelly products of disjoint groups of variables is fully faithful. -/
theorem existsUnique_whiskerLeft_pi (hS : Pairwise fun l l' => Disjoint (S l) (S l'))
    (hq : ∀ l, IsKelly (S l) (q l)) {R : Set κ} {T T' : (∀ l, K l) ⥤ E} (hT : IsMultiRex R T)
    (hT' : IsMultiRex R T') (η : Functor.pi' q ⋙ T ⟶ Functor.pi' q ⋙ T') :
    ∃! θ : T ⟶ T', Functor.whiskerLeft (Functor.pi' q) θ = η :=
  (Function.bijective_iff_existsUnique _).1 (bijective_whiskerLeft_pi hS hq hT hT') η

/-- Restriction along Kelly products of disjoint groups of variables is essentially
surjective. -/
theorem exists_extension_pi [HasFiniteColimits E]
    (hS : Pairwise fun l l' => Disjoint (S l) (S l')) (hq : ∀ l, IsKelly (S l) (q l)) {R : Set κ}
    {T : (∀ i, A i) ⥤ E} (hT : IsMultiRex (⋃ l ∈ R, S l) T) :
    ∃ G : (∀ l, K l) ⥤ E, IsMultiRex R G ∧ Nonempty (Functor.pi' q ⋙ G ≅ T) := by
  obtain ⟨K', _, _, _, _, p, hp, hp'⟩ := exists_isKelly_pi hS hq R
  obtain ⟨G, hG, ⟨e⟩⟩ := hp'.exists_extension hT
  exact ⟨p ⋙ G, hp.isMultiRex.comp hG, ⟨e⟩⟩

end FurtherProofs.CatC
