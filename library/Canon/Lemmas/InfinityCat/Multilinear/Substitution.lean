import Canon.Lemmas.InfinityCat.Multilinear.Currying

/-!
# Substituting universal maps into each other

If for every index `p` of a finite family `Y` a map `g p` to `Y p` from the product of the
members of a family `X` lying over `p` is universal among multilinear maps, then so is the map
`piSSet X ⟶ piSSet Y` that they give together.

See more: Lurie, *Higher algebra*, Proposition 4.8.1.15.

## Main results

* `InfinityCat.mem_biMultilinearMaps_split_iff`: multilinear maps on a family split into two.
* `InfinityCat.IsUniversalMultilinear.of_split`: products of two universal maps.
* `InfinityCat.isUniversalMultilinear_substitution`: finite products of universal maps.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite
open CobordismGeneral.Localisation

noncomputable section

namespace InfinityCat

variable {ι κ α β γ δ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq α] [DecidableEq β]
  [DecidableEq γ] [DecidableEq δ] {X : ι → SSet.{u}} {Y : κ → SSet.{u}} {E : SSet.{u}}

/-- The map that separates two groups of members of a family. -/
def piSSetSplit (X : ι → SSet.{u}) (a : α → ι) (b : β → ι) :
    piSSet X ⟶ piSSet (fun q => X (a q)) ⊗ piSSet (fun q => X (b q)) :=
  lift (piSSetLift fun q => piSSetProj (a q)) (piSSetLift fun q => piSSetProj (b q))

variable {a : α → ι} {b : β → ι}

omit [DecidableEq ι] [DecidableEq α] [DecidableEq β] in
/-- Separating two complementary groups is an isomorphism. -/
theorem isIso_piSSetSplit (h : Function.Bijective (Sum.elim a b)) :
    IsIso (piSSetSplit X a b) := by
  let e := Equiv.ofBijective _ h
  let g := Equiv.piCongrLeft
    (fun i => (piSSet (fun q => X (a q)) ⊗ piSSet (fun q => X (b q)) : SSet.{u}) ⟶ X i) e
    fun s => match s with
      | Sum.inl q => fst _ _ ≫ piSSetProj (X := fun q => X (a q)) q
      | Sum.inr q => snd _ _ ≫ piSSetProj (X := fun q => X (b q)) q
  have hg : ∀ q, g (a q) = fst _ _ ≫ piSSetProj (X := fun q => X (a q)) q := fun q =>
    Equiv.piCongrLeft_apply_apply _ e _ (Sum.inl q)
  have hg' : ∀ q, g (b q) = snd _ _ ≫ piSSetProj (X := fun q => X (b q)) q := fun q =>
    Equiv.piCongrLeft_apply_apply _ e _ (Sum.inr q)
  refine ⟨piSSetLift g, piSSet_hom_ext fun i => ?_, ?_⟩
  · rw [Category.assoc, piSSetLift_proj, Category.id_comp]
    obtain ⟨q | q, rfl⟩ := h.2 i
    · rw [Sum.elim_inl, hg, piSSetSplit, lift_fst_assoc, piSSetLift_proj]
    · rw [Sum.elim_inr, hg', piSSetSplit, lift_snd_assoc, piSSetLift_proj]
  · apply CartesianMonoidalCategory.hom_ext <;> rw [Category.assoc, Category.id_comp, piSSetSplit]
    · rw [lift_fst]
      exact piSSet_hom_ext fun q => hg q
    · rw [lift_snd]
      exact piSSet_hom_ext fun q => hg' q

omit [DecidableEq β] in
/-- An insertion in the first group, separated. -/
theorem piSSetInsert_comp_split_left (h : Function.Bijective (Sum.elim a b)) (q : α)
    (x : ∀ i', i' ≠ a q → (X i') _⦋0⦌) :
    piSSetInsert (a q) x ≫ piSSetSplit X a b =
      piSSetInsert (X := fun q => X (a q)) q
          (fun q' hq' => x (a q') fun e => hq' (Sum.inl.inj (h.1 e))) ≫
        lift (𝟙 _) (SSet.const (show (piSSet fun p => X (b p)) _⦋0⦌ from
          fun p => x (b p) fun e => Sum.inr_ne_inl (h.1 e))) := by
  rw [piSSetSplit, comp_lift, comp_lift, Category.comp_id, SSet.comp_const,
    piSSetInsert_comp_reindex a (fun q q' e => Sum.inl.inj (h.1 e)),
    piSSetInsert_comp_reindex_of_ne b (a q) (fun p e => Sum.inr_ne_inl (h.1 e)) x]

omit [DecidableEq α] in
/-- An insertion in the second group, separated. -/
theorem piSSetInsert_comp_split_right (h : Function.Bijective (Sum.elim a b)) (q : β)
    (x : ∀ i', i' ≠ b q → (X i') _⦋0⦌) :
    piSSetInsert (b q) x ≫ piSSetSplit X a b =
      piSSetInsert (X := fun q => X (b q)) q
          (fun q' hq' => x (b q') fun e => hq' (Sum.inr.inj (h.1 e))) ≫
        lift (SSet.const (show (piSSet fun p => X (a p)) _⦋0⦌ from
          fun p => x (a p) fun e => Sum.inl_ne_inr (h.1 e))) (𝟙 _) := by
  rw [piSSetSplit, comp_lift, comp_lift, Category.comp_id, SSet.comp_const,
    piSSetInsert_comp_reindex b (fun q q' e => Sum.inr.inj (h.1 e)),
    piSSetInsert_comp_reindex_of_ne a (b q) (fun p e => Sum.inl_ne_inr (h.1 e)) x]

/-- A map of a family split into two groups is multilinear exactly when it is in each. -/
theorem mem_biMultilinearMaps_split_iff (h : Function.Bijective (Sum.elim a b))
    (v : ((ihom (piSSet (fun q => X (a q)) ⊗ piSSet (fun q => X (b q)))).obj E) _⦋0⦌) :
    ((pre (piSSetSplit X a b)).app E).app _ v ∈ multilinearMaps.{w} X E ↔
      v ∈ biMultilinearMaps.{w} (fun q => X (a q)) (fun q => X (b q)) E := by
  change PreservesColimitsSeparately.{w} (homOfVertex _) ↔ _
  rw [homOfVertex_pre]
  let e := Equiv.ofBijective _ h
  constructor
  · intro hv
    constructor
    · intro y q z
      let z' : ∀ s, e s ≠ a q → (X (e s)) _⦋0⦌ := fun s => match s with
        | Sum.inl q' => fun hs => z q' fun hq => hs (congrArg a hq)
        | Sum.inr p => fun _ => y p
      let x := Equiv.piCongrLeft (fun i' => i' ≠ a q → (X i') _⦋0⦌) e z'
      have hx : ∀ s hs, x (e s) hs = z' s hs := fun s hs =>
        congrFun (Equiv.piCongrLeft_apply_apply (fun i' => i' ≠ a q → (X i') _⦋0⦌) e z' s) hs
      have := hv (a q) x
      rw [← Category.assoc, piSSetInsert_comp_split_left h, Category.assoc] at this
      refine cast ?_ this
      exact congr_arg₂ (fun f (g : (piSSet fun p => X (b p)) _⦋0⦌) => PreservesSmallColimits.{w}
          (piSSetInsert (X := fun q => X (a q)) q f ≫ lift (𝟙 _) (SSet.const g) ≫ homOfVertex v))
        (funext fun q' => funext fun _ => hx (Sum.inl q') _) (funext fun p => hx (Sum.inr p) _)
    · intro y q z
      let z' : ∀ s, e s ≠ b q → (X (e s)) _⦋0⦌ := fun s => match s with
        | Sum.inl p => fun _ => y p
        | Sum.inr q' => fun hs => z q' fun hq => hs (congrArg b hq)
      let x := Equiv.piCongrLeft (fun i' => i' ≠ b q → (X i') _⦋0⦌) e z'
      have hx : ∀ s hs, x (e s) hs = z' s hs := fun s hs =>
        congrFun (Equiv.piCongrLeft_apply_apply (fun i' => i' ≠ b q → (X i') _⦋0⦌) e z' s) hs
      have := hv (b q) x
      rw [← Category.assoc, piSSetInsert_comp_split_right h, Category.assoc] at this
      refine cast ?_ this
      exact congr_arg₂ (fun f (g : (piSSet fun p => X (a p)) _⦋0⦌) => PreservesSmallColimits.{w}
          (piSSetInsert (X := fun q => X (b q)) q f ≫ lift (SSet.const g) (𝟙 _) ≫ homOfVertex v))
        (funext fun q' => funext fun _ => hx (Sum.inr q') _) (funext fun p => hx (Sum.inl p) _)
  · rintro ⟨h₁, h₂⟩ i x
    obtain ⟨q | q, rfl⟩ := h.2 i
    · change ∀ i', i' ≠ a q → (X i') _⦋0⦌ at x
      change PreservesSmallColimits.{w} (piSSetInsert (a q) x ≫ piSSetSplit X a b ≫ homOfVertex v)
      rw [← Category.assoc, piSSetInsert_comp_split_left h, Category.assoc]
      exact h₁ _ q _
    · change ∀ i', i' ≠ b q → (X i') _⦋0⦌ at x
      change PreservesSmallColimits.{w} (piSSetInsert (b q) x ≫ piSSetSplit X a b ≫ homOfVertex v)
      rw [← Category.assoc, piSSetInsert_comp_split_right h, Category.assoc]
      exact h₂ _ q _

variable [∀ i, Quasicategory (X i)] [∀ p, Quasicategory (Y p)]

/-- **Products of two universal maps.** -/
theorem IsUniversalMultilinear.of_split {c : γ → κ} {d : δ → κ}
    (hab : Function.Bijective (Sum.elim a b)) (hcd : Function.Bijective (Sum.elim c d))
    {r₁ : piSSet (fun q => X (a q)) ⟶ piSSet (fun q => Y (c q))}
    {r₂ : piSSet (fun q => X (b q)) ⟶ piSSet (fun q => Y (d q))}
    (h₁ : IsUniversalMultilinear.{w} r₁) (h₂ : IsUniversalMultilinear.{w} r₂)
    {r : piSSet X ⟶ piSSet Y}
    (hr : r ≫ piSSetSplit Y c d = piSSetSplit X a b ≫ (r₁ ⊗ₘ r₂)) :
    IsUniversalMultilinear.{w} r := by
  intro E _ hE
  have := isIso_piSSetSplit (X := X) hab
  have := isIso_piSSetSplit (X := Y) hcd
  refine RestrictsToEquivalence.of_comp_isIso (ψ := piSSetSplit Y c d)
    (mem_biMultilinearMaps_split_iff hcd) ?_
  rw [hr]
  exact (h₁.restrictsToEquivalence_tensor h₂ hE).comp
    (restrictsToEquivalence_of_isIso _ (mem_biMultilinearMaps_split_iff hab))

/-- **Finite products of universal maps are universal.** -/
theorem isUniversalMultilinear_substitution [Fintype κ] (π : ι → κ)
    (g : ∀ p, piSSet (fun q : {i // π i = p} => X q.1) ⟶ Y p)
    (hg : ∀ p, IsUniversalMultilinear.{w} (Y := fun _ : Unit => Y p) (piSSetLift fun _ => g p)) :
    IsUniversalMultilinear.{w} (piSSetLift fun p =>
      piSSetLift (fun q : {i // π i = p} => piSSetProj (X := X) q.1) ≫ g p) := by
  suffices H : ∀ t : Finset κ, IsUniversalMultilinear.{w} (X := fun i : {i // π i ∈ t} => X i.1)
      (piSSetLift (X := fun p : {p // p ∈ t} => Y p.1) fun p =>
        piSSetLift (fun q : {i // π i = p.1} => piSSetProj (X := fun i : {i // π i ∈ t} => X i.1)
          ⟨q.1, q.2.symm ▸ p.2⟩) ≫ g p.1) by
    intro E _ hE
    have hι : Function.Bijective fun i : {i // π i ∈ Finset.univ} => i.1 :=
      ⟨Subtype.val_injective, fun i => ⟨⟨i, Finset.mem_univ _⟩, rfl⟩⟩
    have hκ : Function.Bijective fun p : {p : κ // p ∈ Finset.univ} => p.1 :=
      ⟨Subtype.val_injective, fun p => ⟨⟨p, Finset.mem_univ _⟩, rfl⟩⟩
    have := isIso_piSSetLift_proj (X := Y) hκ
    exact RestrictsToEquivalence.of_comp_isIso (mem_multilinearMaps_reindex_iff hκ)
      ((isUniversalMultilinear_reindex (X := X) hι).comp (H Finset.univ) E hE)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    have : IsEmpty {p : κ // p ∈ (∅ : Finset κ)} := ⟨fun p => Finset.notMem_empty _ p.2⟩
    have : IsEmpty {i : ι // π i ∈ (∅ : Finset κ)} := ⟨fun p => Finset.notMem_empty _ p.2⟩
    intro E _ _
    have : IsIso (piSSetLift (X := fun p : {p // p ∈ (∅ : Finset κ)} => Y p.1) fun p =>
        piSSetLift (fun q : {i // π i = p.1} =>
          piSSetProj (X := fun i : {i // π i ∈ (∅ : Finset κ)} => X i.1) ⟨q.1, q.2.symm ▸ p.2⟩) ≫
            g p.1) :=
      ⟨piSSetLift isEmptyElim, piSSet_hom_ext isEmptyElim, piSSet_hom_ext isEmptyElim⟩
    refine restrictsToEquivalence_of_isIso _ fun v => ?_
    exact iff_of_true (fun i => isEmptyElim i) fun i => isEmptyElim i
  | insert p₀ t hp₀ ih =>
    refine IsUniversalMultilinear.of_split
      (a := fun i : {i // π i = p₀} => ⟨i.1, i.2.symm ▸ Finset.mem_insert_self _ _⟩)
      (b := fun i : {i // π i ∈ t} => ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
      (c := fun _ : Unit => ⟨p₀, Finset.mem_insert_self _ _⟩)
      (d := fun p : {p // p ∈ t} => ⟨p.1, Finset.mem_insert_of_mem p.2⟩)
      ⟨?_, ?_⟩ ⟨?_, ?_⟩ (hg p₀) ih ?_
    · rintro (i | i) (j | j) e <;> simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at e
      · exact congrArg Sum.inl (Subtype.ext e)
      · exact (hp₀ (i.2 ▸ e ▸ j.2)).elim
      · exact (hp₀ (j.2 ▸ e ▸ i.2)).elim
      · exact congrArg Sum.inr (Subtype.ext e)
    · rintro ⟨i, hi⟩
      rcases Finset.mem_insert.1 hi with h | h
      · exact ⟨Sum.inl ⟨i, h⟩, rfl⟩
      · exact ⟨Sum.inr ⟨i, h⟩, rfl⟩
    · rintro (i | i) (j | j) e <;> simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at e
      · rfl
      · exact (hp₀ (e ▸ j.2)).elim
      · exact (hp₀ (e ▸ i.2)).elim
      · exact congrArg Sum.inr (Subtype.ext e)
    · rintro ⟨i, hi⟩
      rcases Finset.mem_insert.1 hi with h | h
      · exact ⟨Sum.inl (), Subtype.ext h.symm⟩
      · exact ⟨Sum.inr ⟨i, h⟩, rfl⟩
    · rfl

end InfinityCat
