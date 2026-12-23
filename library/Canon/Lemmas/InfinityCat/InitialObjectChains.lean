import Canon.Lemmas.InfinityCat.AbelianCones.ApexCone

/-!
# Chains in a category with an initial object adjoined

The nerve of a category `P` with an initial object adjoined is the cone on the nerve of `P`: a
natural family of simplices indexed by its chains is the same as a natural family indexed by the
chains of `P`, one dimension higher, together with the common apex.  The reason is that a chain
is the constant chain at the initial object or a degeneracy of a face of the apex chain of a
chain of `P`, and that any two such presentations agree after refinement.

## Main results

* `CoherentNerve.exists_extend_apexChain`: extension to the chains with an initial object;
* `CoherentNerve.eq_of_apexChain`: a natural family is known on apex chains and at the apex.
-/

universe v w

open CategoryTheory Simplicial Opposite

namespace CoherentNerve

variable {P : Type v} [Category.{v} P]

/-- A functor that avoids the initial object factors through the inclusion. -/
theorem exists_comp_incl_eq {J : Type*} [Category J] (F : J ⥤ WithInitial P)
    (h : ∀ j, F.obj j ≠ .star) : ∃ G : J ⥤ P, G ⋙ WithInitial.incl = F := by
  have key : ∀ j, ∃ p, WithInitial.incl.obj p = F.obj j := fun j => by
    generalize hX : F.obj j = X
    cases X with
    | of p => exact ⟨p, rfl⟩
    | star => exact absurd hX (h j)
  choose p hp using key
  refine ⟨{
    obj := p
    map := fun {i j} g => WithInitial.incl.preimage (eqToHom (hp i) ≫ F.map g ≫ eqToHom (hp j).symm)
    map_id := fun j => WithInitial.incl.map_injective (by
      rw [Functor.map_preimage, F.map_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
      exact (WithInitial.incl.map_id (p j)).symm)
    map_comp := fun {a b c} f g => WithInitial.incl.map_injective (by
      rw [WithInitial.incl.map_comp, Functor.map_preimage, Functor.map_preimage,
        Functor.map_preimage, F.map_comp]
      simp only [Category.assoc]
      congr 2
      rw [← Category.assoc (eqToHom _) (eqToHom _)]
      erw [eqToHom_trans, eqToHom_refl, Category.id_comp]) }, ?_⟩
  refine CategoryTheory.Functor.ext hp fun i j g => ?_
  exact WithInitial.incl.map_preimage _

/-- Functors are known after composition with the inclusion. -/
theorem comp_incl_injective {J : Type*} [Category J] {G G' : J ⥤ P}
    (h : G ⋙ WithInitial.incl = G' ⋙ WithInitial.incl) : G = G' := by
  have hobj : ∀ j, G.obj j = G'.obj j := fun j =>
    WithInitial.of.inj (Functor.congr_obj h j)
  refine CategoryTheory.Functor.ext hobj fun i j g => WithInitial.incl.map_injective ?_
  simpa [eqToHom_map] using Functor.congr_hom h g

/-- Restrictions of chains compose. -/
theorem whiskerLeft_comp {C : Type*} [Category C] {m n l : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) (f : ⦋n⦌ ⟶ ⦋l⦌)
    (x : ComposableArrows C l) :
    x.whiskerLeft (SimplexCategory.toCat.map (g ≫ f)).toFunctor =
      (x.whiskerLeft (SimplexCategory.toCat.map f).toFunctor).whiskerLeft
        (SimplexCategory.toCat.map g).toFunctor :=
  rfl

variable {n l l' : ℕ} (x : ComposableArrows (WithInitial P) n)

/-- After an object of `P` come objects of `P`. -/
theorem ne_star_of_le {i j : Fin (n + 1)} (hij : i ≤ j) (hi : x.obj i ≠ .star) :
    x.obj j ≠ .star := by
  intro hj
  generalize hX : x.obj i = X at hi
  cases X with
  | of p => exact WithInitial.false_of_to_star (eqToHom hX.symm ≫ x.map (homOfLE hij) ≫ eqToHom hj)
  | star => exact hi rfl

/-- Arrows of a chain between equal vertices are equal. -/
theorem map_heq_of_eq {J : Type*} [Preorder J] {C : Type*} [Category C] (F : J ⥤ C) {a b a' b' : J}
    (ha : a = a') (hb : b = b') (g : a ⟶ b) (g' : a' ⟶ b') : HEq (F.map g) (F.map g') := by
  subst ha hb
  rw [Subsingleton.elim g g']

/-- The collapse of the vertices at the initial object to the apex. -/
noncomputable def collapseMap : ⦋n⦌ ⟶ ⦋n + 1⦌ := by
  classical
  exact SimplexCategory.mkHom
    ⟨fun i => if x.obj i = .star then 0 else i.succ, fun a b hab => by
      by_cases hb : x.obj b = .star
      · dsimp only
        rw [if_pos hb, if_pos (not_not.1 (mt (ne_star_of_le x hab) (not_not.2 hb)))]
      · by_cases ha : x.obj a = .star
        · simp only [ha, if_true]
          exact Fin.zero_le _
        · simp only [ha, hb, if_false]
          exact Fin.succ_le_succ_iff.2 hab⟩

/-- A chain with an object of `P` has a first one. -/
theorem exists_least_ne_star {x : ComposableArrows (WithInitial P) n}
    (hx : ∃ a, x.obj a ≠ .star) : ∃ a, x.obj a ≠ .star ∧ ∀ i, i < a → x.obj i = .star := by
  obtain ⟨a, ha, hmin⟩ :=
    WellFounded.has_min wellFounded_lt (Set.ofPred fun i : Fin (n + 1) => x.obj i ≠ .star) hx
  exact ⟨a, ha, fun i hi => not_not.1 fun h => hmin i h hi⟩

variable {x}

/-- A presentation of a chain puts exactly its initial vertices at the apex. -/
theorem eq_zero_iff_of_presentation {σ : ComposableArrows P l} {f : ⦋n⦌ ⟶ ⦋l + 1⦌}
    (hf : (apexChain σ).whiskerLeft (SimplexCategory.toCat.map f).toFunctor = x) (i : Fin (n + 1)) :
    f.toOrderHom i = 0 ↔ x.obj i = .star := by
  have hi : (apexChain σ).obj (f.toOrderHom i) = x.obj i := Functor.congr_obj hf i
  rw [← hi]
  refine ⟨fun h => by rw [h]; rfl, fun h => ?_⟩
  induction hc : f.toOrderHom i using Fin.cases with
  | zero => rfl
  | succ c =>
    rw [hc] at h
    exact absurd h (show WithInitial.of (σ.obj c) ≠ .star by simp)

/-- A chain with an object of `P` has, through each presentation, the same refinement. -/
theorem exists_refinement {σ : ComposableArrows P l} {f : ⦋n⦌ ⟶ ⦋l + 1⦌}
    (hf : (apexChain σ).whiskerLeft (SimplexCategory.toCat.map f).toFunctor = x) (a : Fin (n + 1))
    (ha : x.obj a ≠ .star) :
    ∃ h : ⦋n⦌ ⟶ ⦋l⦌, σ.whiskerLeft (SimplexCategory.toCat.map h).toFunctor ⋙ WithInitial.incl =
        x.whiskerLeft (SimplexCategory.toCat.map (SimplexCategory.mkHom
          ⟨fun i => max i a, fun _ _ hij => max_le_max hij le_rfl⟩ : ⦋n⦌ ⟶ ⦋n⦌)).toFunctor ∧
      ((∀ i, i < a → x.obj i = .star) → collapseMap x ≫ coneSimplexMap h = f) := by
  have hne : ∀ i, f.toOrderHom (max i a) ≠ 0 := fun i h =>
    ne_star_of_le x (le_max_right i a) ha ((eq_zero_iff_of_presentation hf _).1 h)
  obtain ⟨h, hh⟩ : ∃ h : ⦋n⦌ ⟶ ⦋l⦌,
      ∀ i, (h.toOrderHom i).succ = f.toOrderHom (max i a) :=
    ⟨SimplexCategory.mkHom ⟨fun i => (f.toOrderHom (max i a)).pred (hne i), fun i j hij =>
      (Fin.pred_le_pred_iff (ha := hne i) (hb := hne j)).2
        (f.toOrderHom.monotone (max_le_max hij le_rfl))⟩, fun i => Fin.succ_pred _ (hne i)⟩
  refine ⟨h, ?_, fun hlow => ?_⟩
  · obtain ⟨m, hm₀⟩ : ∃ m : ⦋n⦌ ⟶ ⦋n⦌, m = SimplexCategory.mkHom
        ⟨fun i => max i a, fun _ _ hij => max_le_max hij le_rfl⟩ := ⟨_, rfl⟩
    have hm : m ≫ f = h ≫ SimplexCategory.δ 0 :=
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
        subst hm₀
        change f.toOrderHom (max i a) = (0 : Fin (l + 2)).succAbove (h.toOrderHom i)
        rw [Fin.succAbove_zero]
        exact (hh i).symm))
    rw [← hm₀, ← hf, ← whiskerLeft_comp, hm, whiskerLeft_comp, whiskerLeft_apexChain]
    rfl
  · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    change (coneSimplexMap h).toOrderHom ((collapseMap x).toOrderHom i) = f.toOrderHom i
    by_cases hi : x.obj i = .star
    · have hc : (collapseMap x).toOrderHom i = 0 := if_pos hi
      rw [hc, (eq_zero_iff_of_presentation hf i).2 hi]
      rfl
    · have hc : (collapseMap x).toOrderHom i = i.succ := if_neg hi
      have hai : a ≤ i := not_lt.1 fun hlt => hi (hlow i hlt)
      rw [hc]
      exact (hh i).trans (congrArg f.toOrderHom (max_eq_left hai))

variable {X : SSet.{w}}
  (T : ∀ {n : ℕ}, ComposableArrows P n → X.obj (op ⦋n + 1⦌))
  (hT : ∀ {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (σ : ComposableArrows P n),
    X.map (coneSimplexMap f).op (T σ) =
      T (σ.whiskerLeft (SimplexCategory.toCat.map f).toFunctor))
  {v : X.obj (op ⦋0⦌)}
  (hv : ∀ {n : ℕ} (σ : ComposableArrows P n),
    X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op (T σ) = v)

include hv in
/-- A presentation of a chain at the initial object gives the apex. -/
theorem map_eq_const_of_forall_star {σ : ComposableArrows P l} {f : ⦋n⦌ ⟶ ⦋l + 1⦌}
    (hf : (apexChain σ).whiskerLeft (SimplexCategory.toCat.map f).toFunctor = x)
    (hx : ∀ i, x.obj i = .star) :
    X.map f.op (T σ) = X.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op v := by
  have : f = SimplexCategory.const ⦋n⦌ ⦋0⦌ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋l + 1⦌ 0 :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i =>
      (eq_zero_iff_of_presentation hf i).2 (hx i)))
  rw [this, op_comp, Functor.map_comp_apply, hv]

include hT hv in
/-- Two presentations of one chain give one simplex. -/
theorem map_eq_of_presentations {σ : ComposableArrows P l} {f : ⦋n⦌ ⟶ ⦋l + 1⦌}
    {σ' : ComposableArrows P l'} {f' : ⦋n⦌ ⟶ ⦋l' + 1⦌}
    (hf : (apexChain σ).whiskerLeft (SimplexCategory.toCat.map f).toFunctor = x)
    (hf' : (apexChain σ').whiskerLeft (SimplexCategory.toCat.map f').toFunctor = x) :
    X.map f.op (T σ) = X.map f'.op (T σ') := by
  by_cases hx : ∀ i, x.obj i = .star
  · rw [map_eq_const_of_forall_star T hv hf hx, map_eq_const_of_forall_star T hv hf' hx]
  push Not at hx
  obtain ⟨a, ha, hmin⟩ := exists_least_ne_star hx
  obtain ⟨h, h₁, h₂⟩ := exists_refinement hf a ha
  obtain ⟨h', h₁', h₂'⟩ := exists_refinement hf' a ha
  rw [← h₂ hmin, ← h₂' hmin, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply,
    hT, hT, comp_incl_injective (h₁.trans h₁'.symm)]

/-- A chain with an object of `P` is a degeneracy of a face of an apex chain. -/
theorem exists_presentation (x : ComposableArrows (WithInitial P) n) {a : Fin (n + 1)}
    (ha : x.obj a ≠ .star) :
    ∃ (σ : ComposableArrows P n) (f : ⦋n⦌ ⟶ ⦋n + 1⦌),
      (apexChain σ).whiskerLeft (SimplexCategory.toCat.map f).toFunctor = x := by
  obtain ⟨b, hb, hmin⟩ := exists_least_ne_star ⟨a, ha⟩
  let m : ⦋n⦌ ⟶ ⦋n⦌ :=
    SimplexCategory.mkHom ⟨fun i => max i b, fun _ _ hij => max_le_max hij le_rfl⟩
  obtain ⟨τ, hτ⟩ := exists_comp_incl_eq (x.whiskerLeft (SimplexCategory.toCat.map m).toFunctor)
    fun i => ne_star_of_le x (le_max_right i b) hb
  have hfix : ∀ i, x.obj i ≠ .star → max i b = i := fun i hi =>
    max_eq_left (not_lt.1 fun hlt => hi (hmin i hlt))
  have hcs : ∀ i, x.obj i = .star → (collapseMap x).toOrderHom i = 0 := fun i hi => if_pos hi
  have hcp : ∀ i, x.obj i ≠ .star → (collapseMap x).toOrderHom i = i.succ := fun i hi => if_neg hi
  have hobj : ∀ i, (apexChain τ).obj ((collapseMap x).toOrderHom i) = x.obj i := fun i => by
    by_cases hi : x.obj i = .star
    · rw [hcs i hi, hi]
      rfl
    · rw [hcp i hi]
      exact (Functor.congr_obj hτ i).trans (congrArg x.obj (hfix i hi))
  refine ⟨τ, collapseMap x, CategoryTheory.Functor.hext hobj fun i j g => ?_⟩
  by_cases hi : x.obj i = .star
  · have key : ∀ {A A' B B' : WithInitial P} (_ : A' = .star) (_ : A = A') (_ : B = B')
        (p : A ⟶ B) (q : A' ⟶ B'), HEq p q := by
      rintro _ _ _ _ rfl rfl rfl p q
      exact heq_of_eq (WithInitial.starInitial.hom_ext p q)
    exact key hi (hobj i) (hobj j) _ _
  · have hj := ne_star_of_le x (leOfHom g) hi
    refine (map_heq_of_eq (apexChain τ) (hcp i hi) (hcp j hj) _
      (homOfLE (Fin.succ_le_succ_iff.2 (leOfHom g)))).trans ?_
    refine HEq.trans ?_ (map_heq_of_eq x (hfix i hi) (hfix j hj)
      (homOfLE (max_le_max (leOfHom g) le_rfl)) g)
    refine (heq_of_eq (Functor.congr_hom hτ g)).trans ?_
    exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)

include hT hv in
/-- A natural family on the apex chains with a common apex extends to all chains. -/
theorem exists_extend_apexChain :
    ∃ S : ∀ {n : ℕ}, ComposableArrows (WithInitial P) n → X.obj (op ⦋n⦌),
      (∀ {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (x : ComposableArrows (WithInitial P) n),
        X.map f.op (S x) = S (x.whiskerLeft (SimplexCategory.toCat.map f).toFunctor)) ∧
      (∀ {n : ℕ} (σ : ComposableArrows P n), S (apexChain σ) = T σ) ∧
      S (ComposableArrows.mk₀ .star) = v := by
  classical
  let Pres {n : ℕ} (x : ComposableArrows (WithInitial P) n) :=
    { p : (l : ℕ) × ComposableArrows P l × (⦋n⦌ ⟶ ⦋l + 1⦌) //
      (apexChain p.2.1).whiskerLeft (SimplexCategory.toCat.map p.2.2).toFunctor = x }
  let S {n : ℕ} (x : ComposableArrows (WithInitial P) n) : X.obj (op ⦋n⦌) :=
    if h : Nonempty (Pres x) then X.map h.some.1.2.2.op (T h.some.1.2.1)
    else X.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op v
  have hS : ∀ {n l : ℕ} {x : ComposableArrows (WithInitial P) n} {σ : ComposableArrows P l}
      {f : ⦋n⦌ ⟶ ⦋l + 1⦌},
      (apexChain σ).whiskerLeft (SimplexCategory.toCat.map f).toFunctor = x →
        S x = X.map f.op (T σ) := by
    intro n l x σ f hf
    have h : Nonempty (Pres x) := ⟨⟨⟨l, σ, f⟩, hf⟩⟩
    exact (dif_pos h).trans (map_eq_of_presentations T hT hv h.some.2 hf)
  have hS₀ : ∀ {n : ℕ} {x : ComposableArrows (WithInitial P) n}, (∀ i, x.obj i = .star) →
      S x = X.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op v := by
    intro n x hx
    by_cases h : Nonempty (Pres x)
    · exact (dif_pos h).trans (map_eq_const_of_forall_star T hv h.some.2 hx)
    · exact dif_neg h
  refine ⟨fun {n} x => S x, fun {m n} g x => ?_, fun {n} σ => ?_, ?_⟩
  · show X.map g.op (S x) = S _
    by_cases hx : ∀ i, x.obj i = .star
    · refine (congrArg (X.map g.op) (hS₀ hx)).trans (Eq.trans ?_
        (hS₀ (x := x.whiskerLeft (SimplexCategory.toCat.map g).toFunctor)
          fun i => hx (g.toOrderHom i)).symm)
      rw [← Functor.map_comp_apply, ← op_comp]
      rfl
    · push Not at hx
      obtain ⟨a, ha⟩ := hx
      obtain ⟨σ, f, hf⟩ := exists_presentation x ha
      have hgf : (apexChain σ).whiskerLeft (SimplexCategory.toCat.map (g ≫ f)).toFunctor =
          x.whiskerLeft (SimplexCategory.toCat.map g).toFunctor := by rw [← hf]; rfl
      refine (congrArg (X.map g.op) (hS hf)).trans (Eq.trans ?_ (hS hgf).symm)
      rw [op_comp, Functor.map_comp_apply]
  · refine (hS (f := 𝟙 _) (σ := σ) rfl).trans ?_
    rw [op_id, Functor.map_id_apply]
  · refine (hS₀ fun _ => rfl).trans ?_
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from
      SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)),
      op_id, Functor.map_id_apply]

/-- A natural family is known on the apex chains and at the apex. -/
theorem eq_of_apexChain {S S' : ∀ {n : ℕ}, ComposableArrows (WithInitial P) n → X.obj (op ⦋n⦌)}
    (hS : ∀ {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (x : ComposableArrows (WithInitial P) n),
      X.map f.op (S x) = S (x.whiskerLeft (SimplexCategory.toCat.map f).toFunctor))
    (hS' : ∀ {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (x : ComposableArrows (WithInitial P) n),
      X.map f.op (S' x) = S' (x.whiskerLeft (SimplexCategory.toCat.map f).toFunctor))
    (h : ∀ {n : ℕ} (σ : ComposableArrows P n), S (apexChain σ) = S' (apexChain σ))
    (h₀ : S (ComposableArrows.mk₀ .star) = S' (ComposableArrows.mk₀ .star))
    {n : ℕ} (x : ComposableArrows (WithInitial P) n) : S x = S' x := by
  classical
  by_cases hx : ∀ i, x.obj i = .star
  · have hc : x = (ComposableArrows.mk₀ (WithInitial.star : WithInitial P)).whiskerLeft
        (SimplexCategory.toCat.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)).toFunctor := by
      refine CategoryTheory.Functor.ext hx fun a b g => ?_
      have key : ∀ {A B : WithInitial P} (_ : A = .star) (hB : B = .star) (p q : A ⟶ B),
          p = q := by
        rintro _ _ rfl rfl p q
        exact WithInitial.starInitial.hom_ext p q
      exact key (hx a) (hx b) _ _
    rw [hc, ← hS, ← hS', h₀]
  · push Not at hx
    obtain ⟨a, ha⟩ := hx
    obtain ⟨σ, f, rfl⟩ := exists_presentation x ha
    rw [← hS, ← hS', h]

end CoherentNerve
