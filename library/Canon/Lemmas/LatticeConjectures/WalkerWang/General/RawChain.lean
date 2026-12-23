import Canon.Lemmas.LatticeConjectures.WalkerWang.General.EdgeGauge

/-!
# Chains of plain junctions

A list of plain junctions on a word of points gives a morphism out of the gap on its left, with a
given gap on its right: the junctions of the points one after another, zero unless they carry the
labels of their points and their gaps fit. Where they are those of a chain it is the morphism of
the chain.

## Main definitions

* `LatticeConjectures.Modular.rawStep`, `LatticeConjectures.Modular.rawVec`: one junction, a list.

## Main results

* `LatticeConjectures.Modular.rawVec_chain`, `LatticeConjectures.Modular.exists_of_rawVec_ne_zero`:
  the chains of a list.
* `LatticeConjectures.Modular.rawVec_append`: the list of a concatenation.
* `LatticeConjectures.Modular.rawVec_eq_of_singleton`: the vector of one point.
* `LatticeConjectures.Modular.rawVec_eq_of_nil`: the vector of no point.
-/

open CategoryTheory MonoidalCategory FusionTheory

universe u w

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {α : Type w}
  {pt : α → M × Bool}

/-- The gap on the left of a plain junction at a point. -/
def rawLeft (p : M × Bool) (j : Σ a b c, T.V a b c) : M :=
  bif p.2 then j.2.2.1 else j.2.1

/-- The gap on the right of a plain junction at a point. -/
def rawRight (p : M × Bool) (j : Σ a b c, T.V a b c) : M :=
  bif p.2 then j.2.1 else j.2.2.1

/-- A plain junction at a point beside the gap `a`, zero unless it has the label of the point and
`a` on its right. -/
noncomputable def rawStep : ∀ (p : M × Bool) (j : Σ a b c, T.V a b c) (a : M),
    simpleObj T (rawLeft p j) ⟶ pointObj T p ⊗ simpleObj T a
  | (s, true), ⟨s', h, g, φ⟩, a =>
    if e : s' = s then
      stepVec (p := (s, true)) (g := g) (h := h) (e ▸ φ) ≫ pointObj T (s, true) ◁ simpleMap T h a
    else 0
  | (s, false), ⟨s', g, h, φ⟩, a =>
    if e : s' = s then
      stepVec (p := (s, false)) (g := g) (h := h) (e ▸ φ) ≫ pointObj T (s, false) ◁ simpleMap T h a
    else 0

variable (pt) in
/-- The gap on the left of a list of plain junctions on a word with the gap `a` on its right. -/
def rawTop : List α → List (Σ a b c, T.V a b c) → M → M
  | [], _, a => a
  | _ :: _, [], a => a
  | x :: _, j :: _, _ => rawLeft (pt x) j

variable (pt) in
/-- A list of plain junctions on a word with the gap `a` on its right. -/
noncomputable def rawVec : ∀ (l : List α) (js : List (Σ a b c, T.V a b c)) (a : M),
    simpleObj T (rawTop pt l js a) ⟶ pointsObj T pt l ⊗ simpleObj T a
  | [], _, a => (λ_ (simpleObj T a)).inv
  | _ :: _, [], _ => 0
  | x :: l, j :: js, a =>
    rawStep (pt x) j (rawTop pt l js a) ≫ pointObj T (pt x) ◁ rawVec l js a ≫ (α_ _ _ _).inv

/-- The gaps of the plain junction of a junction. -/
theorem rawLeft_raw : ∀ (p : M × Bool) {g h : M} (φ : Step T p g h),
    rawLeft p (Junction.raw ⟨p, g, h, φ⟩) = g ∧ rawRight p (Junction.raw ⟨p, g, h, φ⟩) = h
  | (_, true), _, _, _ => ⟨rfl, rfl⟩
  | (_, false), _, _, _ => ⟨rfl, rfl⟩

/-- The plain junction of a junction is that junction, beside the gap on its right. -/
theorem rawStep_raw : ∀ (p : M × Bool) {g h : M} (φ : Step T p g h) (a : M),
    simpleMap T g (rawLeft p (Junction.raw ⟨p, g, h, φ⟩)) ≫
        rawStep p (Junction.raw ⟨p, g, h, φ⟩) a = stepVec φ ≫ pointObj T p ◁ simpleMap T h a
  | (s, true), g, h, φ, a => by
    have e : rawStep (T := T) (s, true) ⟨s, h, g, φ⟩ a =
        stepVec (p := (s, true)) φ ≫ pointObj T (s, true) ◁ simpleMap T h a := dif_pos rfl
    exact ((congrArg (· ≫ _) (simpleMap_self g)).trans (Category.id_comp _)).trans e
  | (s, false), g, h, φ, a => by
    have e : rawStep (T := T) (s, false) ⟨s, g, h, φ⟩ a =
        stepVec (p := (s, false)) φ ≫ pointObj T (s, false) ◁ simpleMap T h a := dif_pos rfl
    exact ((congrArg (· ≫ _) (simpleMap_self g)).trans (Category.id_comp _)).trans e

/-- A plain junction that does not vanish has the label of its point and the gap on its right. -/
theorem of_rawStep_ne_zero : ∀ {p : M × Bool} {j : Σ a b c, T.V a b c} {a : M},
    rawStep p j a ≠ 0 → j.1 = p.1 ∧ rawRight p j = a
  | (s, true), ⟨s', h, g, φ⟩, a, hne => by
    have e : s' = s := by_contra fun e => hne (dif_neg e)
    subst e
    refine ⟨rfl, by_contra fun h' => hne ?_⟩
    refine (dif_pos rfl).trans ?_
    exact (congrArg (_ ≫ ·) ((congrArg (pointObj T _ ◁ ·) (simpleMap_of_ne (h' : ¬h = a))).trans
      MonoidalPreadditive.whiskerLeft_zero)).trans Limits.comp_zero
  | (s, false), ⟨s', g, h, φ⟩, a, hne => by
    have e : s' = s := by_contra fun e => hne (dif_neg e)
    subst e
    refine ⟨rfl, by_contra fun h' => hne ?_⟩
    refine (dif_pos rfl).trans ?_
    exact (congrArg (_ ≫ ·) ((congrArg (pointObj T _ ◁ ·) (simpleMap_of_ne (h' : ¬h = a))).trans
      MonoidalPreadditive.whiskerLeft_zero)).trans Limits.comp_zero

/-- The gap on the left of the junctions of a chain. -/
theorem rawTop_chain : ∀ {l : List α} {g h : M} (c : Chain T pt l g h),
    rawTop pt l (chainJunctions c) h = g
  | [], _, _, c => c.2.symm
  | x :: _, _, _, ⟨_, φ, _⟩ => (rawLeft_raw (pt x) φ).1

/-- **The junctions of a chain give the morphism of the chain.** -/
theorem rawVec_chain : ∀ {l : List α} {g h : M} (c : Chain T pt l g h),
    simpleMap T g (rawTop pt l (chainJunctions c) h) ≫ rawVec pt l (chainJunctions c) h =
      chainVec c
  | [], g, h, c => by
    obtain ⟨⟨⟩, rfl⟩ := c
    simp [rawVec, rawTop, chainVec, chainJunctions]
  | x :: l, g, h, ⟨k, φ, c⟩ => by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (rawStep_raw (pt x) φ (rawTop pt l (chainJunctions c) h))).trans ?_)
    rw [Category.assoc, ← whiskerLeft_comp_assoc, rawVec_chain c]
    rfl

/-- **A list that does not vanish is that of a chain.** -/
theorem exists_of_rawVec_ne_zero : ∀ {l : List α} {js : List (Σ a b c, T.V a b c)} {h : M},
    rawVec pt l js h ≠ 0 → js.length = l.length →
      ∃ (g : M) (c : Chain T pt l g h), chainJunctions c = js
  | [], js, h, _, hlen => ⟨h, ⟨⟨⟩, rfl⟩, (List.eq_nil_of_length_eq_zero hlen).symm⟩
  | x :: l, [], h, hne, _ => absurd rfl hne
  | x :: l, j :: js, h, hne, hlen => by
    have hs : rawStep (pt x) j (rawTop pt l js h) ≠ 0 := fun e =>
      hne ((congrArg (· ≫ _) e).trans Limits.zero_comp)
    have hv : rawVec pt l js h ≠ 0 := fun e => hne ((congrArg
      (fun f => rawStep (pt x) j _ ≫ pointObj T (pt x) ◁ f ≫ (α_ _ _ _).inv) e).trans
        (by simp; rfl))
    obtain ⟨hlab, hright⟩ := of_rawStep_ne_zero hs
    obtain ⟨g, k, φ, rfl⟩ := exists_raw_eq (pt x) hlab
    obtain ⟨g', c, rfl⟩ := exists_of_rawVec_ne_zero hv (Nat.succ.inj hlen)
    obtain rfl : k = g' := (rawLeft_raw (pt x) φ).2.symm.trans (hright.trans (rawTop_chain c))
    exact ⟨g, ⟨k, φ, c⟩, rfl⟩

/-- The gap on the left of a concatenation. -/
theorem rawTop_append : ∀ {l₁ : List α} {js₁ : List (Σ a b c, T.V a b c)} (l₂ : List α)
    (js₂ : List (Σ a b c, T.V a b c)) (a : M), js₁.length = l₁.length →
      rawTop pt (l₁ ++ l₂) (js₁ ++ js₂) a = rawTop pt l₁ js₁ (rawTop pt l₂ js₂ a)
  | [], js₁, _, _, _, h => by
    obtain rfl := List.eq_nil_of_length_eq_zero h
    rfl
  | _ :: _, _ :: _, _, _, _, _ => rfl

/-- A left unit in front of a morphism into a product. -/
theorem comp_leftUnitor_inv_whiskerRight {A P Y : T.Obj} (f : A ⟶ P ⊗ Y) :
    f ≫ (λ_ P).inv ▷ Y ≫ (α_ _ _ _).hom = (λ_ A).inv ≫ 𝟙_ T.Obj ◁ f := by
  rw [← leftUnitor_inv_naturality]
  congr 1
  monoidal

/-- **The list of a concatenation.** -/
theorem rawVec_append : ∀ {l₁ : List α} {js₁ : List (Σ a b c, T.V a b c)} (l₂ : List α)
    (js₂ : List (Σ a b c, T.V a b c)) (a : M) (h : js₁.length = l₁.length),
      rawVec pt (l₁ ++ l₂) (js₁ ++ js₂) a ≫
          (appendIso (fun x => pointObj T (pt x)) l₁ l₂).hom ▷ simpleObj T a ≫ (α_ _ _ _).hom =
        eqToHom (congrArg (simpleObj T) (rawTop_append l₂ js₂ a h)) ≫
          rawVec pt l₁ js₁ (rawTop pt l₂ js₂ a) ≫ pointsObj T pt l₁ ◁ rawVec pt l₂ js₂ a
  | [], js₁, l₂, js₂, a, h => by
    obtain rfl := List.eq_nil_of_length_eq_zero h
    exact (comp_leftUnitor_inv_whiskerRight (rawVec pt l₂ js₂ a)).trans
      (Category.id_comp _).symm
  | x :: l₁, j :: js₁, l₂, js₂, a, h => by
    have ih := rawVec_append (l₁ := l₁) (js₁ := js₁) l₂ js₂ a (Nat.succ.inj h)
    have hr : rawStep (pt x) j (rawTop pt (l₁ ++ l₂) (js₁ ++ js₂) a) ≫
          pointObj T (pt x) ◁ eqToHom (congrArg (simpleObj T)
            (rawTop_append l₂ js₂ a (Nat.succ.inj h))) =
        rawStep (pt x) j (rawTop pt l₁ js₁ (rawTop pt l₂ js₂ a)) := by
      have key : ∀ (c c' : M) (e : c = c'), rawStep (pt x) j c ≫
          pointObj T (pt x) ◁ eqToHom (congrArg (simpleObj T) e) = rawStep (pt x) j c' := by
        rintro c _ rfl
        simp
      exact key _ _ (rawTop_append l₂ js₂ a (Nat.succ.inj h))
    change (rawStep (pt x) j _ ≫ pointObj T (pt x) ◁ rawVec pt (l₁ ++ l₂) (js₁ ++ js₂) a ≫
        (α_ _ _ _).inv) ≫ ((pointObj T (pt x) ◁ (appendIso _ l₁ l₂).hom) ≫ (α_ _ _ _).inv) ▷
          simpleObj T a ≫ (α_ _ _ _).hom =
      𝟙 _ ≫ (rawStep (pt x) j _ ≫ pointObj T (pt x) ◁ rawVec pt l₁ js₁ (rawTop pt l₂ js₂ a) ≫
        (α_ _ _ _).inv) ≫ (pointObj T (pt x) ⊗ pointsObj T pt l₁) ◁ rawVec pt l₂ js₂ a
    rw [Category.id_comp, ← hr]
    have mid : ∀ {A R : T.Obj} (p : A ⟶ pointsObj T pt (l₁ ++ l₂) ⊗ simpleObj T a)
        (q : A ⟶ pointsObj T pt l₁ ⊗ R) (k : R ⟶ pointsObj T pt l₂ ⊗ simpleObj T a),
        p ≫ (appendIso _ l₁ l₂).hom ▷ simpleObj T a ≫ (α_ _ _ _).hom =
          q ≫ pointsObj T pt l₁ ◁ k →
        (pointObj T (pt x) ◁ p ≫ (α_ _ _ _).inv) ≫
            ((pointObj T (pt x) ◁ (appendIso _ l₁ l₂).hom) ≫ (α_ _ _ _).inv) ▷ simpleObj T a ≫
              (α_ _ _ _).hom =
          pointObj T (pt x) ◁ q ≫ (α_ _ _ _).inv ≫
            (pointObj T (pt x) ⊗ pointsObj T pt l₁) ◁ k := by
      intro A R p q k hpq
      calc _ = pointObj T (pt x) ◁ (p ≫ (appendIso _ l₁ l₂).hom ▷ simpleObj T a ≫
              (α_ _ _ _).hom) ≫ (α_ _ _ _).inv := by monoidal
        _ = _ := by
          rw [hpq]
          monoidal
    rw [← Category.assoc (eqToHom _)] at ih
    simp only [Category.assoc]
    refine congrArg (rawStep (pt x) j _ ≫ ·) ?_
    simpa only [whiskerLeft_comp, Category.assoc] using
      mid (rawVec pt (l₁ ++ l₂) (js₁ ++ js₂) a) _ _ ih

variable {c a : M} {X : T.Obj}

/-- The vector of one point, from that of its junction. -/
theorem rawVec_eq_of_singleton {w : List α} {x : α} {js : List (Σ a b c, T.V a b c)}
    {j : Σ a b c, T.V a b c} (hw : w = [x]) (hj : js = [j]) (e : X = pointObj T (pt x))
    (f : simpleObj T c ⟶ X ⊗ simpleObj T a)
    (h : simpleMap T c (rawLeft (pt x) j) ≫ rawStep (pt x) j a = f ≫ eqToHom e ▷ _) :
    simpleMap T c (rawTop pt w js a) ≫ rawVec pt w js a =
      f ≫ (eqToIso e ≪≫ (ρ_ _).symm ≪≫
        eqToIso (congrArg (pointsObj T pt) hw.symm)).hom ▷ simpleObj T a := by
  subst hw hj e
  simp only [eqToHom_refl, id_whiskerRight, Category.comp_id] at h
  change _ ≫ rawStep (pt x) j a ≫ pointObj T (pt x) ◁ (λ_ (simpleObj T a)).inv ≫
    (α_ _ _ _).inv = _
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (congrArg (f ≫ ·) ?_))
  simp

/-- The vector of no point. -/
theorem rawVec_eq_of_nil {w : List α} {js : List (Σ a b c, T.V a b c)} (hw : w = [])
    (hj : js = []) (e : X = pointsObj T pt w) (e' : X = 𝟙_ T.Obj)
    (f : simpleObj T c ⟶ X ⊗ simpleObj T a)
    (h : simpleMap T c a ≫ (λ_ _).inv = f ≫ eqToHom e' ▷ _) :
    simpleMap T c (rawTop pt w js a) ≫ rawVec pt w js a = f ≫ (eqToIso e).hom ▷ simpleObj T a := by
  subst hw hj
  exact h

/-- The vector of one point needs the label of the point and the gap on its right. -/
theorem of_rawVec_singleton_ne_zero {x : α} {j : Σ a b c, T.V a b c}
    (h : rawVec pt [x] [j] a ≠ 0) : j.1 = (pt x).1 ∧ rawRight (pt x) j = a :=
  of_rawStep_ne_zero fun e => h ((congrArg (· ≫ _) e).trans Limits.zero_comp)

end LatticeConjectures.Modular
