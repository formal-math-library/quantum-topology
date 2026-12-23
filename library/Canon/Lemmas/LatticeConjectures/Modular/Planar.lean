import Canon.Lemmas.LatticeConjectures.Modular.PlanarStep
import Canon.Lemmas.LatticeConjectures.Modular.Matching

/-!
# The evaluation of noncrossing cups against chains of junctions

A word of points of curves with labels of the gaps between them and a junction at each point is a
chain. The chains are an orthonormal basis of the morphisms from the leftmost gap into the word
times the rightmost gap. Against the cups of a noncrossing matching a chain evaluates to zero
unless partners have the same junction, and then to the product over the chords of
`√(d_m / d_g)`, `m` the gap just inside the chord and `g` the gap just outside.

## Main results

* `chainVec_comp_adjointHom`, `sum_adjointHom_chainVec_comp`: orthonormal and complete.
* `IsCups.comp_adjointHom_chainVec`: the evaluation.
-/

open CategoryTheory MonoidalCategory FusionTheory

universe u v w

namespace LatticeConjectures.Modular

/-- A creation at the left of a product, bracketed either way. -/
theorem insert_tensor {C : Type w} [Category.{v} C] [MonoidalCategory C] {A B W Y : C}
    (η : 𝟙_ C ⟶ A ⊗ B) :
    ((λ_ W).inv ≫ η ▷ W ≫ (α_ A B W).hom) ▷ Y ≫ (α_ _ _ _).hom ≫ A ◁ (α_ B W Y).hom =
      (λ_ (W ⊗ Y)).inv ≫ η ▷ (W ⊗ Y) ≫ (α_ A B (W ⊗ Y)).hom := by
  monoidal

/-- A creation at the left is natural in what stands to its right. -/
theorem insert_naturality {C : Type w} [Category.{v} C] [MonoidalCategory C] {A B Y Y' : C}
    (η : 𝟙_ C ⟶ A ⊗ B) (f : Y ⟶ Y') :
    (λ_ Y).inv ≫ η ▷ Y ≫ (α_ A B Y).hom ≫ A ◁ (B ◁ f) =
      f ≫ (λ_ Y').inv ≫ η ▷ Y' ≫ (α_ A B Y').hom := by
  rw [← associator_naturality_right, ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {α : Type*}

variable (T) in
/-- A point of a curve with the gaps beside it and a junction. -/
abbrev Junction : Type u := Σ p : M × Bool, Σ g : M, Σ h : M, Step T p g h

/-- A junction seen from the other end of its piece of curve. -/
def Junction.flip : Junction T → Junction T
  | ⟨p, g, h, φ⟩ => ⟨opposite p, h, g, stepFlip φ⟩

/-- Seen from the other end twice, a junction is itself. -/
theorem Junction.flip_flip : ∀ J : Junction T, J.flip.flip = J
  | ⟨(_, true), _, _, _⟩ => rfl
  | ⟨(_, false), _, _, _⟩ => rfl

variable (T) in
/-- A chain of junctions on a word of points, with its leftmost and rightmost gap. -/
@[reducible] def Chain (pt : α → M × Bool) : List α → M → M → Type u
  | [], g, h => {_x : PUnit.{u + 1} // g = h}
  | a :: l, g, h => Σ k : M, Step T (pt a) g k × Chain pt l k h

variable {pt : α → M × Bool}

/-- The chains with given outer gaps are finite. -/
instance instFintypeChain : ∀ (l : List α) (g h : M), Fintype (Chain T pt l g h)
  | [], g, h => inferInstanceAs (Fintype {_x : PUnit.{u + 1} // g = h})
  | a :: l, g, h =>
    have := fun k => instFintypeChain l k h
    inferInstanceAs (Fintype (Σ k : M, Step T (pt a) g k × Chain T pt l k h))

/-- The chains with given outer gaps have decidable equality. -/
instance instDecidableEqChain : ∀ (l : List α) (g h : M), DecidableEq (Chain T pt l g h)
  | [], g, h => inferInstanceAs (DecidableEq {_x : PUnit.{u + 1} // g = h})
  | a :: l, g, h =>
    have := fun k => instDecidableEqChain l k h
    inferInstanceAs (DecidableEq (Σ k : M, Step T (pt a) g k × Chain T pt l k h))

variable (T pt) in
/-- The object of a word of points. -/
noncomputable abbrev pointsObj (l : List α) : T.Obj := wordObj (fun a => pointObj T (pt a)) l

variable (T pt) in
/-- The sheeted object of a pair of words of points. -/
noncomputable abbrev pointsPair (w : Bool → List α) : T.Obj × T.Obj :=
  wordPair (fun a => pointObj T (pt a)) w

/-- A chain as a morphism out of its leftmost gap. -/
noncomputable def chainVec : ∀ {l : List α} {g h : M}, Chain T pt l g h →
    (simpleObj T g ⟶ pointsObj T pt l ⊗ simpleObj T h)
  | [], _, h, c => eqToHom (congrArg (simpleObj T) c.2) ≫ (λ_ (simpleObj T h)).inv
  | a :: _, _, _, ⟨_, φ, c⟩ =>
    stepVec φ ≫ pointObj T (pt a) ◁ chainVec c ≫ (α_ _ _ _).inv

/-- The adjoint of the chain of a longer word. -/
theorem adjointHom_chainVec_cons (a : α) {l : List α} {g k h : M} (φ : Step T (pt a) g k)
    (c : Chain T pt l k h) :
    adjointHom (chainVec (l := a :: l) (⟨k, φ, c⟩ : Chain T pt (a :: l) g h)) =
      (α_ _ _ _).hom ≫ pointObj T (pt a) ◁ adjointHom (chainVec c) ≫
        adjointHom (stepVec φ) := by
  rw [chainVec, adjointHom_comp, adjointHom_comp, adjointHom_whiskerLeft,
    show adjointHom (α_ (pointObj T (pt a)) (pointsObj T pt l) (simpleObj T h)).inv = _ from
      (isUnitaryIso_associator _ _ _).symm, Category.assoc]
  rfl

/-- The chains with given outer gaps are orthonormal. -/
theorem chainVec_comp_adjointHom : ∀ {l : List α} {g h : M} (c c' : Chain T pt l g h),
    chainVec c ≫ adjointHom (chainVec c') = (if c = c' then (1 : ℂ) else 0) • 𝟙 (simpleObj T g)
  | [], g, h, c, c' => by
    obtain rfl : c = c' := Subtype.ext rfl
    obtain rfl : g = h := c.2
    rw [if_pos rfl, one_smul, chainVec, eqToHom_refl, Category.id_comp, adjointHom_leftUnitor_inv,
      Iso.inv_hom_id]
  | a :: l, g, h, ⟨k, φ, c⟩, ⟨k', φ', c'⟩ => by
    rw [adjointHom_chainVec_cons, chainVec]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc]
    by_cases hk : k = k'
    · subst hk
      rw [chainVec_comp_adjointHom c c', MonoidalLinear.whiskerLeft_smul, whiskerLeft_id,
        Linear.smul_comp, Category.id_comp, Linear.comp_smul, stepVec_comp_adjointHom, smul_smul]
      congr 1
      by_cases h₁ : φ = φ'
      · by_cases h₂ : c = c'
        · subst h₁ h₂
          simp
        · rw [if_neg h₂, zero_mul, if_neg]
          intro e
          cases e
          exact h₂ rfl
      · rw [if_neg h₁, mul_zero, if_neg]
        intro e
        cases e
        exact h₁ rfl
    · rw [hom_simpleObj_eq_zero hk (chainVec c ≫ adjointHom (chainVec c')),
        MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero,
        if_neg, zero_smul]
      intro e
      cases e
      exact hk rfl

/-- The chains with a given rightmost gap are complete. -/
theorem sum_adjointHom_chainVec_comp : ∀ (l : List α) (h : M),
    ∑ g, ∑ c : Chain T pt l g h, adjointHom (chainVec c) ≫ chainVec c =
      𝟙 (pointsObj T pt l ⊗ simpleObj T h)
  | [], h => by
    have : ∀ g, Subsingleton (Chain T pt [] g h) := fun g => ⟨fun _ _ => Subtype.ext rfl⟩
    rw [Finset.sum_eq_single h, Fintype.sum_subsingleton _ (⟨⟨⟩, rfl⟩ : Chain T pt [] h h),
      chainVec, eqToHom_refl, Category.id_comp, adjointHom_leftUnitor_inv, Iso.hom_inv_id]
    · intro g _ hg
      have : IsEmpty (Chain T pt [] g h) := ⟨fun c => hg c.2⟩
      exact Fintype.sum_empty _
    · simp
  | a :: l, h => by
    refine Eq.trans ?_ ((congrArg (fun f => (α_ (pointObj T (pt a)) (pointsObj T pt l)
        (simpleObj T h)).hom ≫ pointObj T (pt a) ◁ f ≫ (α_ _ _ _).inv)
      (sum_adjointHom_chainVec_comp l h)).trans (by simp; rfl))
    simp only [whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum]
    calc _ = ∑ g, ∑ k, ∑ φ : Step T (pt a) g k, ∑ c : Chain T pt l k h,
          (α_ _ _ _).hom ≫ pointObj T (pt a) ◁ adjointHom (chainVec c) ≫
            (adjointHom (stepVec φ) ≫ stepVec φ) ≫
              pointObj T (pt a) ◁ chainVec c ≫ (α_ _ _ _).inv := by
          refine Finset.sum_congr rfl fun g _ => ?_
          refine (Fintype.sum_sigma _).trans (Finset.sum_congr rfl fun k _ => ?_)
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun φ _ => Finset.sum_congr rfl fun c _ => ?_
          rw [adjointHom_chainVec_cons, chainVec]
          simp only [Category.assoc]
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_congr rfl fun g _ => Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          simp only [← Preadditive.comp_sum, ← Preadditive.sum_comp, sum_adjointHom_stepVec_comp,
            Category.id_comp, ← whiskerLeft_comp_assoc]

section

variable [DecidableEq α]

/-- The junction of a chain at a point of its word. -/
def junctionAt : ∀ {l : List α} {g h : M}, Chain T pt l g h → α → Option (Junction T)
  | [], _, _, _, _ => none
  | a :: _, g, _, ⟨k, φ, c⟩, x => if x = a then some ⟨pt a, g, k, φ⟩ else junctionAt c x

/-- Partners have the same junction. -/
def Matched (σ : α → α) {l : List α} {g h : M} (c : Chain T pt l g h) : Prop :=
  ∀ x ∈ l, junctionAt c (σ x) = (junctionAt c x).map Junction.flip

/-- The weights of the chords, each taken at its left end. -/
noncomputable def chordWeight (σ : α → α) :
    ∀ {l : List α} {g h : M}, Chain T pt l g h → ℝ
  | [], _, _, _ => 1
  | a :: l, g, _, ⟨k, _, c⟩ =>
    (if σ a ∈ l then √(T.qdim k / T.qdim g) else 1) * chordWeight σ c

end

variable {σ : α → α} (hσ : ∀ a, pt (σ a) = opposite (pt a))

/-- The creation of a point and its partner. -/
noncomputable def cupAt (a : α) :
    𝟙_ T.Obj ⟶ pointObj T (pt a) ⊗ pointObj T (pt (σ a)) :=
  cup (pt a) ≫ pointObj T (pt a) ◁ eqToHom (congrArg (pointObj T) (hσ a).symm)

/-- A cup against two junctions whose outer gaps agree. -/
theorem cupAt_comp_chord (a : α) {g m : M} (φ : Step T (pt a) g m) (ψ : Step T (pt (σ a)) m g) :
    (λ_ (simpleObj T g)).inv ≫ cupAt hσ a ▷ simpleObj T g ≫ (α_ _ _ _).hom ≫
        pointObj T (pt a) ◁ adjointHom (stepVec ψ) ≫ adjointHom (stepVec φ) =
      (if (⟨pt (σ a), m, g, ψ⟩ : Junction T) = Junction.flip ⟨pt a, g, m, φ⟩
        then (√(T.qdim m / T.qdim g) : ℂ) else 0) • 𝟙 (simpleObj T g) := by
  have key : ∀ (q : M × Bool) (e : opposite (pt a) = q) (ψ : Step T q m g),
      (λ_ (simpleObj T g)).inv ≫
        (cup (pt a) ≫ pointObj T (pt a) ◁ eqToHom (congrArg (pointObj T) e)) ▷ simpleObj T g ≫
          (α_ _ _ _).hom ≫ pointObj T (pt a) ◁ adjointHom (stepVec ψ) ≫
            adjointHom (stepVec φ) =
      (if (⟨q, m, g, ψ⟩ : Junction T) = Junction.flip ⟨pt a, g, m, φ⟩
        then (√(T.qdim m / T.qdim g) : ℂ) else 0) • 𝟙 (simpleObj T g) := by
    rintro q rfl ψ
    rw [eqToHom_refl, whiskerLeft_id, Category.comp_id]
    refine Eq.trans ?_ ((cupInsert_comp_chord φ ψ).trans ?_)
    · simp only [cupInsert, Category.assoc]
    · congr 1
      refine if_congr ⟨fun e => by rw [e]; rfl, fun e => ?_⟩ rfl rfl
      simpa [Junction.flip] using e
  exact key _ (hσ a).symm ψ

variable [DecidableEq α]

omit [DecidableEq α] in
/-- The word after the insertion of a pair. -/
theorem Insertion.perm {C : Type w} [Category.{v} C] [MonoidalCategory C] {obj : α → C}
    {cup : ∀ a, 𝟙_ C ⟶ obj a ⊗ obj (σ a)} {a : α} {l l' : List α}
    {i : wordObj obj l ⟶ wordObj obj l'} (hi : Insertion σ cup a l l' i) :
    l'.Perm (a :: σ a :: l) := by
  induction hi with
  | here l => exact List.Perm.refl _
  | cons x _ ih =>
    exact (ih.cons x).trans ((List.Perm.swap a x _).trans ((List.Perm.swap _ x _).cons a))

/-- Removing an adjacent pair from a word with a chain. -/
theorem Insertion.comp_adjointHom_chainVec {a : α} {l l' : List α}
    {i : pointsObj T pt l ⟶ pointsObj T pt l'}
    (hi : Insertion (obj := fun a => pointObj T (pt a)) σ (cupAt hσ) a l l' i) :
    l'.Nodup → Function.Involutive σ → ∀ {g h : M} (c' : Chain T pt l' g h),
      (junctionAt c' (σ a) ≠ (junctionAt c' a).map Junction.flip ∧
          i ▷ simpleObj T h ≫ adjointHom (chainVec c') = 0) ∨
      junctionAt c' (σ a) = (junctionAt c' a).map Junction.flip ∧ ∃ c : Chain T pt l g h,
        ∃ r : ℝ, chordWeight σ c' = r * chordWeight σ c ∧
          (∀ x, x ≠ a → x ≠ σ a → junctionAt c' x = junctionAt c x) ∧
          i ▷ simpleObj T h ≫ adjointHom (chainVec c') = (r : ℂ) • adjointHom (chainVec c) := by
  induction hi with
  | here l =>
    intro hl hinv g h c'
    obtain ⟨m, φ, k, ψ, c⟩ := c'
    obtain ⟨ha, hl'⟩ := List.nodup_cons.1 hl
    have hne : σ a ≠ a := fun e => ha (by simp [e])
    have hal : a ∉ l := fun e => ha (List.mem_cons_of_mem _ e)
    have hcomp : (insertPair σ (cupAt hσ) a l) ▷ simpleObj T h ≫
        adjointHom (chainVec (l := a :: σ a :: l) (⟨m, φ, k, ψ, c⟩ :
            Chain T pt (a :: σ a :: l) g h)) =
        adjointHom (chainVec c) ≫ (λ_ (simpleObj T k)).inv ≫ cupAt hσ a ▷ simpleObj T k ≫
          (α_ _ _ _).hom ≫ pointObj T (pt a) ◁ adjointHom (stepVec ψ) ≫
            adjointHom (stepVec φ) := by
      erw [adjointHom_chainVec_cons, adjointHom_chainVec_cons]
      rw [insertPair]
      simp only [whiskerLeft_comp, Category.assoc]
      erw [reassoc_of% (insert_tensor (W := pointsObj T pt l) (Y := simpleObj T h) (cupAt hσ a)),
        reassoc_of% (insert_naturality (cupAt hσ a) (adjointHom (chainVec c)))]
    have h₁ : junctionAt (l := a :: σ a :: l) (⟨m, φ, k, ψ, c⟩ :
        Chain T pt (a :: σ a :: l) g h) (σ a) =
        some ⟨pt (σ a), m, k, ψ⟩ := by
      simp [junctionAt, hne]
    have h₂ : junctionAt (l := a :: σ a :: l) (⟨m, φ, k, ψ, c⟩ : Chain T pt (a :: σ a :: l) g h) a =
        some ⟨pt a, g, m, φ⟩ := by
      simp [junctionAt]
    rw [h₁, h₂, hcomp]
    by_cases hk : k = g
    · subst hk
      rw [cupAt_comp_chord hσ a φ ψ, Linear.comp_smul, Category.comp_id]
      by_cases hj : (⟨pt (σ a), m, k, ψ⟩ : Junction T) = Junction.flip ⟨pt a, k, m, φ⟩
      · refine Or.inr ⟨by rw [hj]; rfl, c, √(T.qdim m / T.qdim k), ?_, ?_, by rw [if_pos hj]⟩
        · simp [chordWeight, hinv a, hal]
        · intro x hx hx'
          simp [junctionAt, hx, hx']
      · exact Or.inl ⟨fun e => hj (Option.some.inj e), by rw [if_neg hj, zero_smul]⟩
    · refine Or.inl ⟨fun e => hk ?_, ?_⟩
      · have := congrArg (fun J : Junction T => J.2.2.1) (Option.some.inj e)
        exact this
      · rw [hom_simpleObj_eq_zero hk ((λ_ (simpleObj T k)).inv ≫ cupAt hσ a ▷ simpleObj T k ≫
          (α_ _ _ _).hom ≫ pointObj T (pt a) ◁ adjointHom (stepVec ψ) ≫
            adjointHom (stepVec φ)), Limits.comp_zero]
  | @cons x l l' i hi ih =>
    intro hl hinv g h c'
    obtain ⟨k, φ, c'⟩ := c'
    obtain ⟨hx, hl'⟩ := List.nodup_cons.1 hl
    have hperm := hi.perm
    have hxa : x ≠ a := fun e => hx (hperm.mem_iff.2 (by simp [e]))
    have hxs : x ≠ σ a := fun e => hx (hperm.mem_iff.2 (by simp [e]))
    have hcomp : (pointObj T (pt x) ◁ i) ▷ simpleObj T h ≫
        adjointHom (chainVec (l := x :: l') (⟨k, φ, c'⟩ : Chain T pt (x :: l') g h)) =
        (α_ _ _ _).hom ≫ pointObj T (pt x) ◁ (i ▷ simpleObj T h ≫ adjointHom (chainVec c')) ≫
          adjointHom (stepVec φ) := by
      rw [adjointHom_chainVec_cons, whiskerLeft_comp, Category.assoc,
        associator_naturality_middle_assoc]
    simp only [junctionAt, if_neg (Ne.symm hxa), if_neg (Ne.symm hxs)]
    rw [hcomp]
    rcases ih hl' hinv c' with ⟨hne, h0⟩ | ⟨hm, c, r, hw, hj, heq⟩
    · exact Or.inl ⟨hne, by rw [h0]; simp⟩
    · refine Or.inr ⟨hm, ⟨k, φ, c⟩, r, ?_, ?_, ?_⟩
      · have hmem : σ x ∈ l' ↔ σ x ∈ l := by
          rw [hperm.mem_iff, List.mem_cons, List.mem_cons]
          refine ⟨?_, fun e => Or.inr (Or.inr e)⟩
          rintro (e | e | e)
          · exact absurd (by rw [← e, hinv x]) hxs.symm
          · exact absurd (hinv.injective e) hxa
          · exact e
        simp only [chordWeight, hw, hmem]
        ring
      · intro y hy hy'
        by_cases hyx : y = x
        · simp [hyx]
        · simp [hyx, hj y hy hy']
      · rw [heq, adjointHom_chainVec_cons]
        rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]

/-- **The evaluation of a matched word.** Against the cups of a noncrossing matching a chain
gives zero unless partners have the same junction, and then the product of the chord weights. -/
theorem IsCups.comp_adjointHom_chainVec (hinv : Function.Involutive σ) :
    ∀ {l : List α}, l.Nodup → ∀ {f : 𝟙_ T.Obj ⟶ pointsObj T pt l},
      IsCups (obj := fun a => pointObj T (pt a)) σ (cupAt hσ) l f →
      ∀ {g : M} (c : Chain T pt l g g) [Decidable (Matched σ c)],
        (λ_ (simpleObj T g)).inv ≫ f ▷ simpleObj T g ≫ adjointHom (chainVec c) =
          (if Matched σ c then (chordWeight σ c : ℂ) else 0) • 𝟙 (simpleObj T g) := by
  intro l
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
  intro hl f hf g c _
  subst hn
  by_cases hnil : l = []
  · subst hnil
    cases hf
    have hm : Matched σ c := fun x hx => by simp at hx
    rw [if_pos hm]
    simp [chordWeight, chainVec, adjointHom_leftUnitor_inv]
  obtain ⟨a, l₀, f₀, i, hf₀, hi, rfl⟩ := hf.exists_insertion hnil
  have hperm := hi.perm
  have hl₀ : l₀.Nodup := (List.nodup_cons.1 (List.nodup_cons.1 (hperm.nodup_iff.1 hl)).2).2
  have hlen : l₀.length < l.length := by
    rw [hperm.length_eq]
    simp
  rw [comp_whiskerRight, Category.assoc]
  rcases hi.comp_adjointHom_chainVec hσ hl hinv c with ⟨hne, h0⟩ | ⟨hm, c₀, r, hw, hj, heq⟩
  · rw [h0, Limits.comp_zero, Limits.comp_zero,
      if_neg fun hM => hne (hM a (hperm.mem_iff.2 (List.mem_cons_self))), zero_smul]
  · classical
    rw [heq, Linear.comp_smul, Linear.comp_smul, ih _ hlen rfl hl₀ hf₀ c₀, smul_smul, hw]
    congr 1
    have h2 := List.nodup_cons.1 (hperm.nodup_iff.1 hl)
    have hM : Matched σ c ↔ Matched σ c₀ := by
      have ha : a ∉ l₀ := fun e => h2.1 (List.mem_cons_of_mem _ e)
      have hs : σ a ∉ l₀ := (List.nodup_cons.1 h2.2).1
      have hout : ∀ x ∈ l₀, x ≠ a ∧ x ≠ σ a ∧ σ x ≠ a ∧ σ x ≠ σ a := fun x hx =>
        ⟨fun e => ha (e ▸ hx), fun e => hs (e ▸ hx),
          fun e => hs (by rwa [← e, hinv x]), fun e => ha (hinv.injective e ▸ hx)⟩
      refine ⟨fun hM x hx => ?_, fun hM x hx => ?_⟩
      · obtain ⟨h3, h4, h5, h6⟩ := hout x hx
        rw [← hj _ h5 h6, ← hj _ h3 h4]
        exact hM x (hperm.mem_iff.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
      · have hx' := hperm.mem_iff.1 hx
        simp only [List.mem_cons] at hx'
        rcases hx' with rfl | rfl | hx'
        · exact hm
        · rw [hinv a, hm, Option.map_map]
          simp [Function.comp_def, Junction.flip_flip]
        · obtain ⟨h3, h4, h5, h6⟩ := hout x hx'
          rw [hj _ h5 h6, hj _ h3 h4]
          exact hM x hx'
    simp only [hM]
    push_cast
    split_ifs <;> simp

end LatticeConjectures.Modular
