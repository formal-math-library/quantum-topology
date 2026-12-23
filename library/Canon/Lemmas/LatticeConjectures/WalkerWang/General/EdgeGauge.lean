import Canon.Lemmas.LatticeConjectures.Modular.Combing
import Canon.Lemmas.LatticeConjectures.Modular.PassPoint
import Canon.Lemmas.LatticeConjectures.Modular.PlanarAppend

/-!
# The passages on one edge as one exchange

The waiting end of a curve passes the points that the moving end leaves on its edge one after
another. Read from the end at which the waiting point is in front of the others, the weighted
product of the passages is the coefficient, between the chains of junctions at the two ends, of
taking that point from the front to the back; it vanishes unless the junctions form such chains.

## Main definitions

* `LatticeConjectures.Modular.chainJunctions`: the junctions of a chain as plain junctions.

## Main results

* `LatticeConjectures.Modular.prod_passStep_eq`: the product is the coefficient of `passFront`.
* `LatticeConjectures.Modular.exists_of_prod_passStep_ne_zero`: it needs chains of junctions.
-/

open CategoryTheory MonoidalCategory FusionTheory
open Autonomous (crossMap)

universe w v u

namespace LatticeConjectures.Modular

/-- An exchange in front of two words slides behind the rest. -/
theorem exchange_step {C : Type w} [Category.{v} C] [MonoidalCategory C]
    {G K L H J X A W W' : C} (φ : G ⟶ X ⊗ K) (χ : K ⟶ A ⊗ L) (t : L ⟶ W ⊗ H)
    (σ : X ⊗ A ⟶ A ⊗ X) (P : X ⊗ W ⟶ W') (r : W' ⊗ H ⟶ J) :
    (φ ≫ X ◁ (χ ≫ A ◁ t ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv) ≫
        (((α_ _ _ _).inv ≫ σ ▷ W ≫ (α_ _ _ _).hom) ≫ A ◁ P) ▷ H ≫ (α_ _ _ _).hom ≫ A ◁ r =
      φ ≫ X ◁ χ ≫ (α_ _ _ _).inv ≫ σ ▷ L ≫ (α_ _ _ _).hom ≫
        A ◁ (X ◁ t ≫ (α_ _ _ _).inv ≫ P ▷ H ≫ r) := by
  have h : σ ▷ L ≫ (α_ A X L).hom ≫ A ◁ (X ◁ t) =
      (X ⊗ A) ◁ t ≫ σ ▷ (W ⊗ H) ≫ (α_ A X (W ⊗ H)).hom := by
    rw [← associator_naturality_right, ← whisker_exchange_assoc]
  rw [whiskerLeft_comp A (X ◁ t), reassoc_of% h]
  monoidal

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {α : Type w} {pt : α → M × Bool}

/-- The plain junctions of a chain, from the left. -/
def chainJunctions : ∀ {l : List α} {g h : M}, Chain T pt l g h → List (Σ a b c, T.V a b c)
  | [], _, _, _ => []
  | a :: _, g, _, ⟨k, φ, d⟩ => Junction.raw ⟨pt a, g, k, φ⟩ :: chainJunctions d

/-- The junctions of a concatenated chain are those of its parts. -/
theorem chainJunctions_chainAppend : ∀ {l₁ l₂ : List α} {g k h : M} (c : Chain T pt l₁ g k)
    (d : Chain T pt l₂ k h), chainJunctions (chainAppend T pt l₁ l₂ g h ⟨k, c, d⟩) =
      chainJunctions c ++ chainJunctions d
  | [], _, _, _, _, ⟨⟨⟩, hk⟩, d => by subst hk; rfl
  | _ :: _, _, _, _, _, ⟨j, φ, c⟩, d => congrArg (_ :: ·) (chainJunctions_chainAppend c d)

/-- A plain junction with the label of a point is one of a junction at it. -/
theorem exists_raw_eq (p : M × Bool) {z : Σ a b c, T.V a b c} (hz : z.1 = p.1) :
    ∃ (g h : M) (φ : Step T p g h), Junction.raw ⟨p, g, h, φ⟩ = z := by
  obtain ⟨s, o⟩ := p
  obtain ⟨a, b, c, ψ⟩ := z
  obtain rfl : a = s := hz
  cases o
  exacts [⟨b, c, ψ, rfl⟩, ⟨c, b, ψ, rfl⟩]

variable (B) in
/-- **The passages on an edge are the exchange that takes the waiting point to the back.** -/
theorem prod_passStep_eq (o : α → Bool) (x : α) (front back : α → Σ a b c, T.V a b c) :
    ∀ {l : List α}, (∀ a ∈ l, (pt a).1 = (pt x).1) → ∀ {g k j h : M}
      (φ : Step T (pt x) g k) (d : Chain T pt l k h) (d' : Chain T pt l g j)
      (φ' : Step T (pt x) j h), chainJunctions d = l.map front → chainJunctions d' = l.map back →
      letI := B.braidedCategory
      (l.map fun a => passStep B (pt x) (pt a) (o a) (front a) (back a)).prod
          (Junction.raw ⟨pt x, g, k, φ⟩) (Junction.raw ⟨pt x, j, h, φ'⟩) =
        orientHom (pt x) (scalarOf (chainVec (l := x :: l) (⟨k, φ, d⟩ : Chain T pt (x :: l) g h) ≫
          passFront (fun a => pointObj T (pt a)) o x l ▷ simpleObj T h ≫
            adjointHom (chainVec (chainAppend T pt l [x] g h
              ⟨j, d', ⟨h, φ', ⟨⟨⟩, rfl⟩⟩⟩))))
  | [], _, g, k, j, h, φ, ⟨⟨⟩, hk⟩, ⟨⟨⟩, hj⟩, φ', _, _ => by
    let _ := B.braidedCategory
    subst hk hj
    rw [List.map_nil, List.prod_nil, Matrix.one_apply, passFront, id_whiskerRight,
      Category.id_comp]
    refine Eq.trans ?_ (congrArg (fun m => orientHom (pt x) (scalarOf m))
      (chainVec_comp_adjointHom (l := [x]) (⟨k, φ, ⟨⟨⟩, rfl⟩⟩ : Chain T pt [x] g k)
        ⟨k, φ', ⟨⟨⟩, rfl⟩⟩)).symm
    rw [scalarOf_smul_id]
    by_cases e : φ = φ'
    · subst e
      simp
    · rw [if_neg, if_neg, map_zero]
      · intro e'
        cases e'
        exact e rfl
      · intro e'
        have := Junction.raw_injective (T := T) (pt x) (a₁ := ⟨g, k, φ⟩) (a₂ := ⟨g, k, φ'⟩) e'
        cases this
        exact e rfl
  | a :: l, hl, g, k, j, h, φ, ⟨k₂, χ, d⟩, ⟨j₁, χ', d'⟩, φ', hd, hd' => by
    let _ := B.braidedCategory
    obtain ⟨hf, hd⟩ := List.cons.inj hd
    obtain ⟨hb, hd'⟩ := List.cons.inj hd'
    have ha := hl a List.mem_cons_self
    -- the exchange with the first point, then the rest
    let G : pointObj T (pt x) ⊗ simpleObj T k₂ ⟶ simpleObj T j₁ :=
      pointObj T (pt x) ◁ chainVec d ≫ (α_ _ _ _).inv ≫
        passFront (fun b => pointObj T (pt b)) o x l ▷ simpleObj T h ≫
          adjointHom (chainVec (chainAppend T pt l [x] j₁ h ⟨j, d', ⟨h, φ', ⟨⟨⟩, rfl⟩⟩⟩))
    let two : simpleObj T g ⟶ pointObj T (pt a) ⊗ (pointObj T (pt x) ⊗ simpleObj T k₂) :=
      stepVec φ ≫ pointObj T (pt x) ◁ stepVec χ ≫ (α_ _ _ _).inv ≫
        crossMap (o a) (pointObj T (pt x)) (pointObj T (pt a)) ▷ simpleObj T k₂ ≫
          (α_ _ _ _).hom
    have hsplit : chainVec (l := x :: a :: l) (⟨k, φ, k₂, χ, d⟩ : Chain T pt (x :: a :: l) g h) ≫
        passFront (fun b => pointObj T (pt b)) o x (a :: l) ▷ simpleObj T h ≫
          adjointHom (chainVec (chainAppend T pt (a :: l) [x] g h
            ⟨j, ⟨j₁, χ', d'⟩, ⟨h, φ', ⟨⟨⟩, rfl⟩⟩⟩)) =
        two ≫ pointObj T (pt a) ◁ G ≫ adjointHom (stepVec χ') := by
      change _ ≫ _ ≫ adjointHom (chainVec (l := a :: (l ++ [x]))
        (⟨j₁, χ', chainAppend T pt l [x] j₁ h ⟨j, d', ⟨h, φ', ⟨⟨⟩, rfl⟩⟩⟩⟩ :
          Chain T pt (a :: (l ++ [x])) g h)) = _
      erw [adjointHom_chainVec_cons]
      simp only [chainVec, passFront, swapFront]
      refine Eq.trans ?_ ((congrArg (· ≫ adjointHom (stepVec χ')) (exchange_step (stepVec φ)
        (stepVec χ) (chainVec d) (crossMap (o a) (pointObj T (pt x)) (pointObj T (pt a)))
        (passFront (fun b => pointObj T (pt b)) o x l)
        (adjointHom (chainVec (chainAppend T pt l [x] j₁ h
          ⟨j, d', ⟨h, φ', ⟨⟨⟩, rfl⟩⟩⟩))))).trans ?_)
      · simp only [Category.assoc]
        rfl
      · simp only [two, G, Category.assoc]
    -- the junctions of the waiting point between the two
    have hG : G = ∑ φ₁ : Step T (pt x) j₁ k₂, scalarOf (chainVec (l := x :: l)
        (⟨k₂, φ₁, d⟩ : Chain T pt (x :: l) j₁ h) ≫
          passFront (fun b => pointObj T (pt b)) o x l ▷ simpleObj T h ≫
            adjointHom (chainVec (chainAppend T pt l [x] j₁ h
              ⟨j, d', ⟨h, φ', ⟨⟨⟩, rfl⟩⟩⟩))) • adjointHom (stepVec φ₁) := by
      conv_lhs => rw [← Category.id_comp G, ← sum_adjointHom_stepVec_comp (T := T) (pt x) k₂]
      simp only [Preadditive.sum_comp, Category.assoc]
      rw [Finset.sum_eq_single j₁]
      · refine Finset.sum_congr rfl fun φ₁ _ => ?_
        conv_lhs => rw [eq_scalarOf_smul (stepVec φ₁ ≫ G), simpleMap_self, Linear.comp_smul,
          Category.comp_id]
        congr 2
        simp only [G, chainVec, Category.assoc]
      · intro b _ hb
        refine Finset.sum_eq_zero fun φ₁ _ => ?_
        rw [hom_simpleObj_eq_zero hb (stepVec φ₁ ≫ G), Limits.comp_zero]
      · simp
    rw [hsplit, hG, whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum, scalarOf_sum,
      map_sum, List.map_cons, List.prod_cons, Matrix.mul_apply]
    refine (Fintype.sum_of_injective (fun φ₁ : Step T (pt x) j₁ k₂ =>
      Junction.raw (⟨pt x, j₁, k₂, φ₁⟩ : Junction T)) ?_ _ _ ?_ fun φ₁ => ?_).symm
    · intro φ₁ φ₂ e
      have := Junction.raw_injective (T := T) (pt x) (a₁ := ⟨j₁, k₂, φ₁⟩) (a₂ := ⟨j₁, k₂, φ₂⟩) e
      cases this
      rfl
    · intro y hy
      by_contra hne
      obtain ⟨_, _, _, _, φ₀, χ₁, χ₂, φ₁, e₁, e₂, -, e₄⟩ :=
        exists_of_passStep_ne_zero B ha (left_ne_zero_of_mul hne)
      rw [← hf] at e₁
      rw [← hb] at e₂
      have h₁ := Junction.raw_injective (T := T) (pt a) (a₁ := ⟨_, _, χ⟩) (a₂ := ⟨_, _, χ₁⟩) e₁
      have h₂ := Junction.raw_injective (T := T) (pt a) (a₁ := ⟨_, _, χ'⟩) (a₂ := ⟨_, _, χ₂⟩) e₂
      cases h₁
      cases h₂
      exact hy ⟨φ₁, e₄.symm⟩
    · rw [prod_passStep_eq o x front back (fun b hb => hl b (List.mem_cons_of_mem _ hb)) φ₁ d d'
        φ' hd hd', ← hf, ← hb, passStep_raw B (o a) ha φ χ χ' φ₁, ← map_mul,
        MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, scalarOf_smul,
        mul_comm]
      congr 2
      simp only [two, Category.assoc, adjointHom_comp, adjointHom_whiskerLeft]

/-- **A non-zero product of passages has chains of junctions at both ends.** -/
theorem exists_of_prod_passStep_ne_zero (o : α → Bool) (x : α)
    (front back : α → Σ a b c, T.V a b c) : ∀ {l : List α},
    (∀ a ∈ l, (pt a).1 = (pt x).1) → ∀ {z y : Σ a b c, T.V a b c}, z.1 = (pt x).1 →
      (l.map fun a => passStep B (pt x) (pt a) (o a) (front a) (back a)).prod z y ≠ 0 →
      ∃ (g k j h : M) (φ : Step T (pt x) g k) (d : Chain T pt l k h) (d' : Chain T pt l g j)
        (φ' : Step T (pt x) j h), chainJunctions d = l.map front ∧
          chainJunctions d' = l.map back ∧ z = Junction.raw ⟨pt x, g, k, φ⟩ ∧
          y = Junction.raw ⟨pt x, j, h, φ'⟩
  | [], _, z, y, hz, hne => by
    rw [List.map_nil, List.prod_nil, Matrix.one_apply, ite_ne_right_iff] at hne
    obtain ⟨g, k, φ, rfl⟩ := exists_raw_eq (pt x) hz
    exact ⟨g, k, g, k, φ, ⟨⟨⟩, rfl⟩, ⟨⟨⟩, rfl⟩, φ, rfl, rfl, rfl, hne.1.symm⟩
  | a :: l, hl, z, y, hz, hne => by
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply] at hne
    obtain ⟨z₁, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨g, k, j₁, k₂, φ, χ, χ', φ₁, e₁, e₂, rfl, rfl⟩ :=
      exists_of_passStep_ne_zero B (hl a List.mem_cons_self) (left_ne_zero_of_mul hne)
    obtain ⟨g', k', j, h, φ₂, d, d', φ', hd, hd', e, rfl⟩ :=
      exists_of_prod_passStep_ne_zero o x front back
        (fun b hb => hl b (List.mem_cons_of_mem _ hb)) rfl (right_ne_zero_of_mul hne)
    have := Junction.raw_injective (T := T) (pt x) (a₁ := ⟨j₁, k₂, φ₁⟩) (a₂ := ⟨g', k', φ₂⟩) e
    cases this
    exact ⟨g, k, j, h, φ, ⟨k₂, χ, d⟩, ⟨j₁, χ', d'⟩, φ',
      by rw [chainJunctions, hd, List.map_cons, e₁],
      by rw [chainJunctions, hd', List.map_cons, e₂], rfl, rfl⟩

end LatticeConjectures.Modular
