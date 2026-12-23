/-
A loop laid twice on an edge, with another string between the two layers.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.BondPair
import Canon.Lemmas.FurtherTheorems.WalkerWang.ParallelLoopLeft

/-!
# An edge on which a string passes between two layers of a loop

On one edge a string `s` ends between two loops `t` and `u`. If `s` and `t` are exchanged by an
endomorphism and the two loops are then fused to `w`, the sum over `u` weighted by the dimensions
is the endomorphism with the leg `t` closed: a scalar.

## Main results

* `FurtherTheorems.WalkerWang.sum_qdim_gauge_inner`, `FurtherTheorems.WalkerWang.sum_qdim_gauge_outer`
-/

open CategoryTheory MonoidalCategory FusionTheory LatticeConjectures FusionTheory.BondPair

universe u

namespace FurtherTheorems.WalkerWang

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- Pairs of junctions are orthonormal. -/
theorem pairVec_comp_adjointHom {x y D U : M} (r r' : Pairs T x y D U) :
    pairVec r ≫ adjointHom (pairVec r') = if r = r' then 𝟙 _ else 0 := by
  obtain ⟨X, j, k⟩ := r
  obtain ⟨X', j', k'⟩ := r'
  simp only [pairVec, adjointHom_comp, adjointHom_whiskerLeft, Category.assoc]
  rw [← whiskerLeft_comp_assoc]
  by_cases hX : X = X'
  · subst hX
    rw [FusionTheory.splitting_comp_adjointHom]
    by_cases hk : k = k'
    · subst hk
      rw [if_pos rfl, one_smul, whiskerLeft_id, Category.id_comp,
        FusionTheory.splitting_comp_adjointHom]
      by_cases hj : j = j'
      · subst hj
        simp
      · rw [if_neg hj, if_neg fun h => hj (by cases h; rfl), zero_smul]
    · rw [if_neg hk, if_neg fun h => hk (by cases h; rfl), zero_smul]
      simp
  · rw [hom_simpleObj_eq_zero hX (splitting k ≫ adjointHom (splitting k')),
      if_neg fun h => hX (congrArg Sigma.fst h)]
    simp

/-- The coefficients of a sum of pairs of junctions. -/
theorem coeff_eq_of_sum_pairVec {x y D U : M} {a a' : Pairs T x y D U → ℂ}
    (h : ∑ r, a r • pairVec r = ∑ r, a' r • pairVec r) (r : Pairs T x y D U) : a r = a' r := by
  have h' := congrArg (· ≫ adjointHom (pairVec r)) h
  simp only [Preadditive.sum_comp, Linear.smul_comp, pairVec_comp_adjointHom, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h'
  exact smul_left_injective ℂ (id_simpleObj_ne_zero U) h'

/-- A pair of junctions seen in the channel `i` of its two strings. -/
theorem pairVec_comp_channel {t u w D X : M} (q : Pairs T t u D X) (i : T.V t u w) :
    pairVec q ≫ (α_ _ _ _).inv ≫ adjointHom (splitting i) ▷ simpleObj T D =
      ∑ l : T.V w D X, gaugeAgainst T t u D X q ⟨w, i, l⟩ • splitting l := by
  have key : ∀ {w' : M} (i' : T.V t u w') (l : T.V w' D X),
      fuseVec (⟨w', i', l⟩ : Fusions T t u D X) ≫ (α_ _ _ _).inv ≫
        adjointHom (splitting i) ▷ simpleObj T D =
      splitting l ≫ (splitting i' ≫ adjointHom (splitting i)) ▷ simpleObj T D := by
    intro w' i' l
    simp only [fuseVec, Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight]
  rw [pairVec_eq_against q, Preadditive.sum_comp, Fintype.sum_sigma, Fintype.sum_eq_single w,
    Fintype.sum_prod_type, Fintype.sum_eq_single i]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [Linear.smul_comp, key, FusionTheory.splitting_comp_adjointHom, if_pos rfl, one_smul,
      id_whiskerRight, Category.comp_id]
  · intro i' hi
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [Linear.smul_comp, key, FusionTheory.splitting_comp_adjointHom, if_neg hi, zero_smul]
    simp
  · intro w' hw
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [Linear.smul_comp, key, hom_simpleObj_eq_zero hw (splitting l.1 ≫ adjointHom (splitting i))]
    simp

/-- One channel of the two loops, `u` inner, with the string `s` outside exchanged with `t`. -/
theorem pairVec_comp_inner {s t u w D U : M} {f : simpleObj T s ⊗ simpleObj T t ⟶
      simpleObj T s ⊗ simpleObj T t}
    {κ : ∀ Y, Matrix (Pairs T s t Y U) (Pairs T s t Y U) ℂ}
    (hκ : ∀ Y r', pairVec r' ≫ (α_ _ _ _).inv ≫ f ▷ simpleObj T Y ≫ (α_ _ _ _).hom =
      ∑ r, κ Y r' r • pairVec r)
    (i : T.V t u w) (r' : Pairs T s w D U) :
    pairVec r' ≫ (α_ _ _ _).inv ≫ ((simpleObj T s ◁ splitting i) ≫ (α_ _ _ _).inv ≫
        (f ▷ simpleObj T u) ≫ (α_ _ _ _).hom ≫ (simpleObj T s ◁ adjointHom (splitting i))) ▷
          simpleObj T D ≫ (α_ _ _ _).hom =
      ∑ r : Pairs T s w D U, (∑ Y, ∑ k : T.V t Y r.1, ∑ k' : T.V t Y r'.1, ∑ m : T.V u D Y,
        κ Y ⟨r'.1, r'.2.1, k'⟩ ⟨r.1, r.2.1, k⟩ *
          (gaugeAgainst T t u D r.1 ⟨Y, k, m⟩ ⟨w, i, r.2.2⟩ *
            star (gaugeAgainst T t u D r'.1 ⟨Y, k', m⟩ ⟨w, i, r'.2.2⟩))) • pairVec r := by
  obtain ⟨X', a', l'⟩ := r'
  have h1 : pairVec (⟨X', a', l'⟩ : Pairs T s w D U) ≫ (α_ _ _ _).inv ≫
      ((simpleObj T s ◁ splitting i) ≫ (α_ _ _ _).inv ≫
        (f ▷ simpleObj T u) ≫ (α_ _ _ _).hom ≫ (simpleObj T s ◁ adjointHom (splitting i))) ▷
          simpleObj T D ≫ (α_ _ _ _).hom =
      splitting a' ≫ simpleObj T s ◁ fuseVec (⟨w, i, l'⟩ : Fusions T t u D X') ≫
        (α_ _ _ _).inv ≫ (f ▷ (simpleObj T u ⊗ simpleObj T D)) ≫ (α_ _ _ _).hom ≫
          simpleObj T s ◁ ((α_ _ _ _).inv ≫ adjointHom (splitting i) ▷ simpleObj T D) := by
    simp only [pairVec, fuseVec]
    monoidal
  have h2 : ∀ {Y : M} (k' : T.V t Y X') (m : T.V u D Y), splitting a' ≫
      simpleObj T s ◁ pairVec (⟨Y, k', m⟩ : Pairs T t u D X') ≫ (α_ _ _ _).inv ≫
        (f ▷ (simpleObj T u ⊗ simpleObj T D)) ≫ (α_ _ _ _).hom ≫
          simpleObj T s ◁ ((α_ _ _ _).inv ≫ adjointHom (splitting i) ▷ simpleObj T D) =
      ∑ r : Pairs T s t Y U, κ Y ⟨X', a', k'⟩ r • (splitting r.2.1 ≫
        simpleObj T s ◁ (pairVec (⟨Y, r.2.2, m⟩ : Pairs T t u D r.1) ≫ (α_ _ _ _).inv ≫
          adjointHom (splitting i) ▷ simpleObj T D)) := by
    intro Y k' m
    have h := congrArg (· ≫ simpleObj T s ◁ (simpleObj T t ◁ splitting m ≫ (α_ _ _ _).inv ≫
      adjointHom (splitting i) ▷ simpleObj T D)) (hκ Y ⟨X', a', k'⟩)
    simp only [Preadditive.sum_comp, Linear.smul_comp, pairVec, Category.assoc,
      whiskerLeft_comp] at h ⊢
    rw [← h, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc]
  have h3 : ∀ {X Y : M} (a : T.V s X U) (k : T.V t Y X) (m : T.V u D Y), splitting a ≫
      simpleObj T s ◁ (pairVec (⟨Y, k, m⟩ : Pairs T t u D X) ≫ (α_ _ _ _).inv ≫
        adjointHom (splitting i) ▷ simpleObj T D) =
      ∑ l : T.V w D X, gaugeAgainst T t u D X ⟨Y, k, m⟩ ⟨w, i, l⟩ •
        pairVec (⟨X, a, l⟩ : Pairs T s w D U) := by
    intro X Y a k m
    rw [pairVec_comp_channel, whiskerLeft_sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]
    rfl
  rw [h1, fuseVec_eq]
  simp only [whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, Preadditive.comp_sum,
    Preadditive.sum_comp, Linear.smul_comp, Linear.comp_smul]
  simp only [Fintype.sum_sigma (ι := M), Fintype.sum_prod_type, h2, h3, Finset.smul_sum, smul_smul,
    Finset.sum_smul]
  have reorder : ∀ {α β γ δ ε : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
      [Fintype ε] (G : α → β → γ → δ → ε →
        (simpleObj T U ⟶ simpleObj T s ⊗ (simpleObj T w ⊗ simpleObj T D))),
      ∑ k', ∑ m, ∑ a, ∑ k, ∑ l, G k' m a k l = ∑ a, ∑ l, ∑ k, ∑ k', ∑ m, G k' m a k l := by
    intro α β γ δ ε _ _ _ _ _ G
    simp only [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ⟨fun x => (x.2.2.1, x.2.2.2.2, x.2.2.2.1, x.1, x.2.1),
      fun x => (x.2.2.2.1, x.2.2.2.2, x.1, x.2.2.1, x.2.1), fun _ => rfl, fun _ => rfl⟩ _ _
      fun _ => rfl
  rw [Finset.sum_congr rfl fun Y _ =>
    (Finset.sum_congr rfl fun k' _ => Finset.sum_comm).trans Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  refine (Finset.sum_congr rfl fun Y _ => reorder (α := T.V t Y X') (β := T.V u D Y)
    (γ := T.V s X U) (δ := T.V t Y X) (ε := T.V w D X) _).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun Y _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ =>
      Finset.sum_congr rfl fun m _ => congrArg (· • _) ?_
  rw [Matrix.conjTranspose_apply]
  ring

/-- **An edge on which a string passes outside between two layers of a loop.** Summed over the
channels of the two loops and over the inner loop `u`, weighted by its dimension, the exchange of
the string `s` with the outer loop `t` is the scalar of that exchange with `t` closed. -/
theorem sum_qdim_gauge_inner {s t w D U : M} {f : simpleObj T s ⊗ simpleObj T t ⟶
      simpleObj T s ⊗ simpleObj T t}
    {κ : ∀ Y, Matrix (Pairs T s t Y U) (Pairs T s t Y U) ℂ}
    (hκ : ∀ Y r', pairVec r' ≫ (α_ _ _ _).inv ≫ f ▷ simpleObj T Y ≫ (α_ _ _ _).hom =
      ∑ r, κ Y r' r • pairVec r) {c : ℂ} (hc : closeLabel t f = c • 𝟙 (simpleObj T s))
    (r r' : Pairs T s w D U) :
    ∑ u, (T.qdim u : ℂ) * ∑ i : T.V t u w, ∑ Y, ∑ k : T.V t Y r.1, ∑ k' : T.V t Y r'.1,
        ∑ m : T.V u D Y, κ Y ⟨r'.1, r'.2.1, k'⟩ ⟨r.1, r.2.1, k⟩ *
          (gaugeAgainst T t u D r.1 ⟨Y, k, m⟩ ⟨w, i, r.2.2⟩ *
            star (gaugeAgainst T t u D r'.1 ⟨Y, k', m⟩ ⟨w, i, r'.2.2⟩)) =
      if r = r' then T.qdim w * c else 0 := by
  refine coeff_eq_of_sum_pairVec (a := fun r => ∑ u, (T.qdim u : ℂ) * ∑ i : T.V t u w, ∑ Y,
    ∑ k : T.V t Y r.1, ∑ k' : T.V t Y r'.1, ∑ m : T.V u D Y,
      κ Y ⟨r'.1, r'.2.1, k'⟩ ⟨r.1, r.2.1, k⟩ *
        (gaugeAgainst T t u D r.1 ⟨Y, k, m⟩ ⟨w, i, r.2.2⟩ *
          star (gaugeAgainst T t u D r'.1 ⟨Y, k', m⟩ ⟨w, i, r'.2.2⟩)))
    (a' := fun r => if r = r' then T.qdim w * c else 0) ?_ r
  have h := congrArg (fun g => pairVec r' ≫ (α_ _ _ _).inv ≫ g ▷ simpleObj T D ≫ (α_ _ _ _).hom)
    (sum_qdim_smul_splitting t w f)
  simp only [sum_whiskerRight, MonoidalLinear.smul_whiskerRight, Preadditive.comp_sum,
    Preadditive.sum_comp, Linear.smul_comp, Linear.comp_smul, Finset.smul_sum, hc, id_whiskerRight,
    Category.id_comp, Iso.inv_hom_id, Category.comp_id, pairVec_comp_inner hκ, smul_smul] at h
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← h,
    Finset.mul_sum (s := (Finset.univ : Finset (T.V t _ w))), Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_comm

/-- One channel of the two loops, `u` outer, with the string `s` inside exchanged with `t`. -/
theorem pairVec_comp_outer {s t u w D U : M} {f : simpleObj T t ⊗ simpleObj T s ⟶
      simpleObj T t ⊗ simpleObj T s}
    {κ : ∀ Y, Matrix (Pairs T t s D Y) (Pairs T t s D Y) ℂ}
    (hκ : ∀ Y r', pairVec r' ≫ (α_ _ _ _).inv ≫ f ▷ simpleObj T D ≫ (α_ _ _ _).hom =
      ∑ r, κ Y r' r • pairVec r)
    (i : T.V u t w) (r' : Pairs T w s D U) :
    pairVec r' ≫ (α_ _ _ _).inv ≫ ((splitting i ▷ simpleObj T s) ≫ (α_ _ _ _).hom ≫
        (simpleObj T u ◁ f) ≫ (α_ _ _ _).inv ≫ (adjointHom (splitting i) ▷ simpleObj T s)) ▷
          simpleObj T D ≫ (α_ _ _ _).hom =
      ∑ r : Pairs T w s D U, (∑ Y, ∑ k : T.V t r.1 Y, ∑ k' : T.V t r'.1 Y, ∑ m : T.V u Y U,
        κ Y ⟨r'.1, k', r'.2.2⟩ ⟨r.1, k, r.2.2⟩ *
          (gaugeAgainst T u t r.1 U ⟨Y, m, k⟩ ⟨w, i, r.2.1⟩ *
            star (gaugeAgainst T u t r'.1 U ⟨Y, m, k'⟩ ⟨w, i, r'.2.1⟩))) • pairVec r := by
  obtain ⟨X', l', a'⟩ := r'
  have h1 : pairVec (⟨X', l', a'⟩ : Pairs T w s D U) ≫ (α_ _ _ _).inv ≫
      ((splitting i ▷ simpleObj T s) ≫ (α_ _ _ _).hom ≫
        (simpleObj T u ◁ f) ≫ (α_ _ _ _).inv ≫ (adjointHom (splitting i) ▷ simpleObj T s)) ▷
          simpleObj T D ≫ (α_ _ _ _).hom =
      fuseVec (⟨w, i, l'⟩ : Fusions T u t X' U) ≫
        simpleObj T u ◁ (simpleObj T t ◁ splitting a' ≫ (α_ _ _ _).inv ≫
          f ▷ simpleObj T D ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
            adjointHom (splitting i) ▷ (simpleObj T s ⊗ simpleObj T D) := by
    have hx : splitting l' ≫ simpleObj T w ◁ splitting a' ≫
        splitting i ▷ (simpleObj T s ⊗ simpleObj T D) =
        splitting l' ≫ splitting i ▷ simpleObj T X' ≫
          (simpleObj T u ⊗ simpleObj T t) ◁ splitting a' := by
      rw [whisker_exchange]
    have hx' := congrArg (· ≫ (α_ _ _ _).hom ≫ simpleObj T u ◁ ((α_ _ _ _).inv ≫
      f ▷ simpleObj T D ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
        adjointHom (splitting i) ▷ (simpleObj T s ⊗ simpleObj T D)) hx
    simp only [Category.assoc] at hx'
    refine Eq.trans ?_ (hx'.trans ?_)
    · simp only [pairVec]
      monoidal
    · simp only [fuseVec]
      monoidal
  have h2 : ∀ {Y : M} (m : T.V u Y U) (k' : T.V t X' Y),
      pairVec (⟨Y, m, k'⟩ : Pairs T u t X' U) ≫
        simpleObj T u ◁ (simpleObj T t ◁ splitting a' ≫ (α_ _ _ _).inv ≫
          f ▷ simpleObj T D ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
            adjointHom (splitting i) ▷ (simpleObj T s ⊗ simpleObj T D) =
      ∑ r : Pairs T t s D Y, κ Y ⟨X', k', a'⟩ r • (splitting m ≫
        simpleObj T u ◁ pairVec r ≫ (α_ _ _ _).inv ≫
          adjointHom (splitting i) ▷ (simpleObj T s ⊗ simpleObj T D)) := by
    intro Y m k'
    have h := congrArg (fun g => splitting m ≫ simpleObj T u ◁ g ≫ (α_ _ _ _).inv ≫
      adjointHom (splitting i) ▷ (simpleObj T s ⊗ simpleObj T D)) (hκ Y ⟨X', k', a'⟩)
    simp only [whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, Preadditive.comp_sum,
      Preadditive.sum_comp, Linear.smul_comp, Linear.comp_smul] at h
    rw [← h]
    simp only [pairVec, whiskerLeft_comp, Category.assoc]
  have h3 : ∀ {X Y : M} (a : T.V s D X) (k : T.V t X Y) (m : T.V u Y U), splitting m ≫
      simpleObj T u ◁ pairVec (⟨X, k, a⟩ : Pairs T t s D Y) ≫ (α_ _ _ _).inv ≫
        adjointHom (splitting i) ▷ (simpleObj T s ⊗ simpleObj T D) =
      ∑ l : T.V w X U, gaugeAgainst T u t X U ⟨Y, m, k⟩ ⟨w, i, l⟩ •
        pairVec (⟨X, l, a⟩ : Pairs T w s D U) := by
    intro X Y a k m
    have h := congrArg (· ≫ simpleObj T w ◁ splitting a)
      (pairVec_comp_channel (⟨Y, m, k⟩ : Pairs T u t X U) i)
    simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, pairVec] at h ⊢
    rw [← h, ← whisker_exchange, whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_right_assoc]
  rw [h1, fuseVec_eq]
  simp only [Preadditive.sum_comp, Linear.smul_comp]
  simp only [Fintype.sum_sigma (ι := M), Fintype.sum_prod_type, h2, h3, Finset.smul_sum, smul_smul,
    Finset.sum_smul]
  have reorder : ∀ {α β γ δ ε : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
      [Fintype ε] (G : α → β → γ → δ → ε →
        (simpleObj T U ⟶ simpleObj T w ⊗ (simpleObj T s ⊗ simpleObj T D))),
      ∑ m, ∑ k', ∑ k, ∑ a, ∑ l, G m k' k a l = ∑ l, ∑ a, ∑ k, ∑ k', ∑ m, G m k' k a l := by
    intro α β γ δ ε _ _ _ _ _ G
    simp only [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ⟨fun x => (x.2.2.2.2, x.2.2.2.1, x.2.2.1, x.2.1, x.1),
      fun x => (x.2.2.2.2, x.2.2.2.1, x.2.2.1, x.2.1, x.1), fun _ => rfl, fun _ => rfl⟩ _ _
      fun _ => rfl
  rw [Finset.sum_congr rfl fun Y _ =>
    (Finset.sum_congr rfl fun m _ => Finset.sum_comm).trans Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  refine (Finset.sum_congr rfl fun Y _ => reorder (α := T.V u Y U) (β := T.V t X' Y)
    (γ := T.V t X Y) (δ := T.V s D X) (ε := T.V w X U) _).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun Y _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ =>
      Finset.sum_congr rfl fun m _ => congrArg (· • _) ?_
  rw [Matrix.conjTranspose_apply]
  ring

/-- **An edge on which a string passes inside between two layers of a loop.** Summed over the
channels of the two loops and over the outer loop `u`, weighted by its dimension, the exchange of
the inner loop `t` with the string `s` is the scalar of that exchange with `t` closed. -/
theorem sum_qdim_gauge_outer {s t w D U : M} {f : simpleObj T t ⊗ simpleObj T s ⟶
      simpleObj T t ⊗ simpleObj T s}
    {κ : ∀ Y, Matrix (Pairs T t s D Y) (Pairs T t s D Y) ℂ}
    (hκ : ∀ Y r', pairVec r' ≫ (α_ _ _ _).inv ≫ f ▷ simpleObj T D ≫ (α_ _ _ _).hom =
      ∑ r, κ Y r' r • pairVec r) {c : ℂ} (hc : closeLabelLeft t f = c • 𝟙 (simpleObj T s))
    (r r' : Pairs T w s D U) :
    ∑ u, (T.qdim u : ℂ) * ∑ i : T.V u t w, ∑ Y, ∑ k : T.V t r.1 Y, ∑ k' : T.V t r'.1 Y,
        ∑ m : T.V u Y U, κ Y ⟨r'.1, k', r'.2.2⟩ ⟨r.1, k, r.2.2⟩ *
          (gaugeAgainst T u t r.1 U ⟨Y, m, k⟩ ⟨w, i, r.2.1⟩ *
            star (gaugeAgainst T u t r'.1 U ⟨Y, m, k'⟩ ⟨w, i, r'.2.1⟩)) =
      if r = r' then T.qdim w * c else 0 := by
  refine coeff_eq_of_sum_pairVec (a := fun r => ∑ u, (T.qdim u : ℂ) * ∑ i : T.V u t w, ∑ Y,
    ∑ k : T.V t r.1 Y, ∑ k' : T.V t r'.1 Y, ∑ m : T.V u Y U,
      κ Y ⟨r'.1, k', r'.2.2⟩ ⟨r.1, k, r.2.2⟩ *
        (gaugeAgainst T u t r.1 U ⟨Y, m, k⟩ ⟨w, i, r.2.1⟩ *
          star (gaugeAgainst T u t r'.1 U ⟨Y, m, k'⟩ ⟨w, i, r'.2.1⟩)))
    (a' := fun r => if r = r' then T.qdim w * c else 0) ?_ r
  have h := congrArg (fun g => pairVec r' ≫ (α_ _ _ _).inv ≫ g ▷ simpleObj T D ≫ (α_ _ _ _).hom)
    (sum_qdim_smul_splitting_left t w f)
  simp only [sum_whiskerRight, MonoidalLinear.smul_whiskerRight, Preadditive.comp_sum,
    Preadditive.sum_comp, Linear.smul_comp, Linear.comp_smul, Finset.smul_sum, hc, whiskerLeft_id,
    MonoidalLinear.whiskerLeft_smul, id_whiskerRight, Category.id_comp, Iso.inv_hom_id,
    Category.comp_id, pairVec_comp_outer hκ, smul_smul] at h
  simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, ← h,
    Finset.mul_sum (s := (Finset.univ : Finset (T.V _ t w))), Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_comm

/-! ### The double exchange of two strings -/

/-- The endomorphism of two strings that is the scalar `μ c` on their channel `c`. -/
noncomputable def channelScalar (x y : M) (μ : M → ℂ) :
    simpleObj T x ⊗ simpleObj T y ⟶ simpleObj T x ⊗ simpleObj T y :=
  ∑ p : Σ c, T.V x y c, μ p.1 • (adjointHom (splitting p.2) ≫ splitting p.2)

/-- A splitting is multiplied by the scalar of its channel. -/
theorem splitting_comp_channelScalar {x y c : M} (μ : M → ℂ) (i : T.V x y c) :
    splitting i ≫ channelScalar x y μ = μ c • splitting i := by
  rw [channelScalar, Preadditive.comp_sum, Fintype.sum_sigma, Fintype.sum_eq_single c,
    Fintype.sum_eq_single i]
  · rw [Linear.comp_smul, ← Category.assoc, FusionTheory.splitting_comp_adjointHom, if_pos rfl,
      one_smul, Category.id_comp]
  · intro j hj
    rw [Linear.comp_smul, ← Category.assoc, FusionTheory.splitting_comp_adjointHom,
      if_neg hj.symm, zero_smul, Limits.zero_comp, smul_zero]
  · intro c' hc
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Linear.comp_smul, ← Category.assoc,
      hom_simpleObj_eq_zero hc.symm (splitting i ≫ adjointHom (splitting j)), Limits.zero_comp,
      smul_zero]

/-- A pair of junctions under a scalar on each channel. -/
theorem pairVec_comp_channelScalar {x y D U : M} (μ : M → ℂ) (r' : Pairs T x y D U) :
    pairVec r' ≫ (α_ _ _ _).inv ≫ channelScalar x y μ ▷ simpleObj T D ≫ (α_ _ _ _).hom =
      ∑ r, (gaugeAgainst T x y D U * 
        Matrix.diagonal (fun l : Fusions T x y D U => μ l.1) *
          (gaugeAgainst T x y D U).conjTranspose) r' r • pairVec r := by
  have h : ∀ l : Fusions T x y D U, fuseVec l ≫ (α_ _ _ _).inv ≫
      channelScalar x y μ ▷ simpleObj T D ≫ (α_ _ _ _).hom = μ l.1 • fuseVec l := by
    rintro ⟨w, i, l⟩
    simp only [fuseVec, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, splitting_comp_channelScalar, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp, Linear.comp_smul]
  rw [pairVec_eq_against r', Preadditive.sum_comp]
  simp only [Linear.smul_comp, h]
  simp only [fuseVec_eq, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_smul, Matrix.mul_apply]
  refine congrArg (· • _) (Finset.sum_congr rfl fun l _ => ?_)
  rw [Matrix.mul_diagonal, mul_assoc]

/-- A scalar on each channel, with the first string closed on the left. -/
theorem closeLabelLeft_channelScalar (x y : M) (μ : M → ℂ) :
    closeLabelLeft x (channelScalar x y μ) = ((T.qdim y : ℂ)⁻¹ *
      ∑ c, (Fintype.card (T.V x y c) : ℂ) * (T.qdim c : ℂ) * μ c) • 𝟙 (simpleObj T y) := by
  have hsum : ∀ {ι : Type u} (S : Finset ι) (k : ι → ℂ)
      (f : ι → (simpleObj T x ⊗ simpleObj T y ⟶ simpleObj T x ⊗ simpleObj T y)),
      closeLabelLeft x (∑ i ∈ S, k i • f i) = ∑ i ∈ S, k i • closeLabelLeft x (f i) := by
    intro ι S k f
    simp only [closeLabelLeft, whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul,
      Preadditive.comp_sum, Preadditive.sum_comp, Linear.comp_smul, Linear.smul_comp]
  rw [channelScalar, hsum]
  simp only [closeLabelLeft_channel, smul_smul, ← Finset.sum_smul]
  congr 1
  rw [Finset.mul_sum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  push_cast
  ring

/-- A scalar on each channel, with the second string closed on the right. -/
theorem closeLabel_channelScalar (x y : M) (μ : M → ℂ) :
    closeLabel y (channelScalar x y μ) = ((T.qdim x : ℂ)⁻¹ *
      ∑ c, (Fintype.card (T.V x y c) : ℂ) * (T.qdim c : ℂ) * μ c) • 𝟙 (simpleObj T x) := by
  rw [channelScalar, closeLabel_sum_smul]
  simp only [closeLabel_channel, smul_smul, ← Finset.sum_smul]
  congr 1
  rw [Finset.mul_sum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  push_cast
  ring

/-- The value of a loop `t` round the string `s`, over the dimension of `s`, in one of the two
senses. -/
noncomputable def loopValue (B : T.Braiding) (σ : Bool) (s t : M) : ℂ :=
  (T.qdim s : ℂ)⁻¹ *
    ∑ c, (Fintype.card (T.V s t c) : ℂ) * (T.qdim c : ℂ) * B.monodromy σ s t c

/-- Exchanging two strings twice in one sense is their monodromy. -/
theorem exchangeGauge_mul_exchangeGauge (B : T.Braiding) (σ : Bool) (x y D U : M) :
    exchangeGauge B σ x y D U * exchangeGauge B σ y x D U =
      gaugeAgainst T x y D U *
        Matrix.diagonal (fun l : Fusions T x y D U => B.monodromy σ x y l.1) *
          (gaugeAgainst T x y D U).conjTranspose := by
  have h : crossBlock B σ x y D U =
      Matrix.diagonal (fun l : Fusions T x y D U => B.monodromy σ x y l.1) *
        crossBlock B (!σ) x y D U := by
    ext ⟨w, i, l⟩ ⟨w', i', l'⟩
    rw [Matrix.diagonal_mul]
    by_cases hw : w = w'
    · subst hw
      simp only [crossBlock, Matrix.blockDiagonal'_apply_eq, Matrix.kronecker_apply]
      rw [B.exchangeMatrix_eq_monodromy_smul σ, Matrix.smul_apply, smul_eq_mul, mul_assoc]
    · simp [crossBlock, Matrix.blockDiagonal'_apply_ne _ _ _ hw]
  have h' := crossBlock_mul_not B (!σ) x y D U
  rw [Bool.not_not] at h'
  rw [exchangeGauge, exchangeGauge]
  calc _ = gaugeAgainst T x y D U * (crossBlock B σ x y D U *
        ((gaugeAgainst T y x D U).conjTranspose * gaugeAgainst T y x D U) *
          crossBlock B σ y x D U) * (gaugeAgainst T x y D U).conjTranspose := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [conjTranspose_mul_gaugeAgainst, Matrix.mul_one, h, Matrix.mul_assoc (Matrix.diagonal _),
          h', Matrix.mul_one]

end FurtherTheorems.WalkerWang
