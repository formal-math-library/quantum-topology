/-
The contraction of two relative handlebodies in layers, one on the other.
-/
import Canon.Lemmas.FurtherNotions.KirbyPlug.StandardRow

/-!
# The contraction of a stack

The picture of a relative 2-handlebody in layers consists of a row of coupons, a Kirby tangle and
another row of coupons.  In a stack of two of them, the upper row of the first one and the lower row
of the second one are a single row: the feet in the seam belong to both.  So the stack contracts to
the composite of the contractions, because identity diagrams are idempotent.

## Main definitions

* `FurtherNotions.KirbyPlug.IsLayered`: a row of coupons, a Kirby tangle and a row of coupons.
* `FurtherNotions.KirbyPlug.IsStacked`: two Kirby tangles between three rows of coupons.

## Main results

* `FurtherNotions.KirbyPlug.exists_contract_stacked`.
-/

open CategoryTheory MonoidalCategory Kirby

noncomputable section

namespace FurtherNotions.KirbyPlug

open Enlargement KirbyHandles

attribute [local instance] KirbyValue.rightRigidCategory arrowMonoid

variable {N : ℕ}

/-- The row of the identity diagram of `s` pairs of ends and of handles on which the numbers `k` of
strands stand, in Kirby tangles. -/
def standingRow (s : ℕ) (k : List ℕ) : Arrow KirbyTangleCat :=
  Arrow.mk (idClass s) * (k.map fun n => Arrow.mk (clasp (𝟙_ _) (KirbyTangleCat.mk n))).prod

/-- The identity diagram on the side of the first `s` pairs of ends does not change such a row. -/
theorem idClass_comp_eq {s : ℕ} {k : List ℕ} {A : KirbyTangleCat}
    {g : KirbyTangleCat.mk (2 * s) ⟶ A} (hg : Arrow.mk g = standingRow s k) :
    idClass s ≫ g = g := by
  have h (k : List ℕ) : ∃ (B : KirbyTangleCat) (c : 𝟙_ KirbyTangleCat ⟶ B),
      (k.map fun n => Arrow.mk (clasp (𝟙_ _) (KirbyTangleCat.mk n))).prod = Arrow.mk c := by
    induction k with
    | nil => exact ⟨𝟙_ _, 𝟙 _, rfl⟩
    | cons n k ih =>
      obtain ⟨B, c, hc⟩ := ih
      refine ⟨_, NormalForm.standing (KirbyTangleCat.mk n) ≫ (ρ_ _).inv ≫ _ ◁ c, ?_⟩
      rw [arrow_mk_comp_whiskerLeft, arrow_mk_standing, ← hc, List.map_cons, List.prod_cons]
  obtain ⟨B, c, hc⟩ := h k
  rw [standingRow, hc, ← arrow_mk_comp_whiskerLeft] at hg
  obtain ⟨-, rfl, -⟩ := (Arrow.mk_eq_mk_iff _ _).1 hg
  rw [Arrow.mk_injective _ _ hg, ← Category.assoc, idClass_comp_idClass]

/-- The coupons of handles with one strand below and one above each foot, beside those of standing
handles. -/
theorem plugRow_standing {s : ℕ} {k : List ℕ} {a b : List (Fin N)} (ha : a.length = s)
    (hb : b.length = k.length) (hn : (a ++ b).Nodup) :
    plugRow ((a.map fun j => (j, 1, 1)) ++ (b.zip k).map fun p => (p.1, 0, p.2)) =
      usedArrow {j | j ∈ a ++ b} (standingRow s k) := by
  subst ha
  obtain ⟨h₁, h₂, h⟩ := List.nodup_append'.1 hn
  have hd : Disjoint {j | j ∈ a} {j | j ∈ b} := Set.disjoint_left.2 fun j hj hj' => h hj hj'
  rw [plugRow, List.map_append, List.prod_append]
  refine (congrArg₂ (· * ·) (plugRow_one_one a h₁) (plugRow_zero b k h₂ hb)).trans ?_
  have e : {j | j ∈ a} ∪ {j | j ∈ b} = {j | j ∈ a ++ b} := by
    ext j
    simp
  rw [usedArrow_mul hd, e]
  rfl

/-- A morphism made with the handles of `J` is made from a morphism between the same objects. -/
theorem exists_eq_used {J : Set (Fin N)} {f : Arrow KirbyTangleCat} {X Y : KirbyFeet N} {g : X ⟶ Y}
    (h : Arrow.mk g = usedArrow J f) :
    ∃ g' : X.base ⟶ Y.base, Arrow.mk g' = f ∧ g = used J g' := by
  obtain ⟨rfl, rfl, -⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
  exact ⟨f.hom, rfl, Arrow.mk_injective _ _ h⟩

/-- `F` consists of layers: the coupons of `s` handles with one strand below and one above each
foot, beside those of handles on which `k` strands stand, then the Kirby tangle `f`, then the
coupons of `t` handles with one strand below and one above each foot. -/
def IsLayered (s : ℕ) (k : List ℕ) (t : ℕ) {A B : KirbyTangleCat} (f : A ⟶ B)
    (F : (strands (2 * s) : KirbyFeet N) ⟶ strands (2 * t)) : Prop :=
  ∃ a b c : List (Fin N), a.length = s ∧ b.length = k.length ∧ c.length = t ∧
    (a ++ b ++ c).Nodup ∧ (∀ j, j ∈ a ++ b ++ c) ∧
    ∃ (X Y Z W : KirbyFeet N) (g : X ⟶ Y) (h : Y ⟶ Z) (l : Z ⟶ W),
      Arrow.mk g = plugRow ((a.map fun j => (j, 1, 1)) ++ (b.zip k).map fun p => (p.1, 0, p.2)) ∧
      Arrow.mk h = Arrow.mk (incl f : (⟨A⟩ : KirbyFeet N) ⟶ ⟨B⟩) ∧
      Arrow.mk l = plugRow (c.map fun j => (j, 1, 1)) ∧ Arrow.mk F = Arrow.mk (g ≫ h ≫ l)

/-- `F` consists of the layers of two pictures, one on the other: the upper row of the first one and
the lower row of the second one are one row of coupons. -/
def IsStacked (s : ℕ) (k : List ℕ) (t : ℕ) (k' : List ℕ) (u : ℕ)
    {A B A' B' : KirbyTangleCat} (f : A ⟶ B) (f' : A' ⟶ B')
    (F : (strands (2 * s) : KirbyFeet N) ⟶ strands (2 * u)) : Prop :=
  ∃ a b c b' c' : List (Fin N), a.length = s ∧ b.length = k.length ∧ c.length = t ∧
    b'.length = k'.length ∧ c'.length = u ∧
    (a ++ b ++ c ++ b' ++ c').Nodup ∧ (∀ j, j ∈ a ++ b ++ c ++ b' ++ c') ∧
    ∃ (X Y Z W X' Y' : KirbyFeet N) (g : X ⟶ Y) (h : Y ⟶ Z) (l : Z ⟶ W) (h' : W ⟶ X')
      (l' : X' ⟶ Y'),
      Arrow.mk g = plugRow ((a.map fun j => (j, 1, 1)) ++ (b.zip k).map fun p => (p.1, 0, p.2)) ∧
      Arrow.mk h = Arrow.mk (incl f : (⟨A⟩ : KirbyFeet N) ⟶ ⟨B⟩) ∧
      Arrow.mk l = plugRow ((c.map fun j => (j, 1, 1)) ++ (b'.zip k').map fun p => (p.1, 0, p.2)) ∧
      Arrow.mk h' = Arrow.mk (incl f' : (⟨A'⟩ : KirbyFeet N) ⟶ ⟨B'⟩) ∧
      Arrow.mk l' = plugRow (c'.map fun j => (j, 1, 1)) ∧
      Arrow.mk F = Arrow.mk (g ≫ h ≫ l ≫ h' ≫ l')

/-- The contraction of layers. -/
theorem IsLayered.exists_contract_eq {s t : ℕ} {k : List ℕ} {A B : KirbyTangleCat} {f : A ⟶ B}
    {F : (strands (2 * s) : KirbyFeet N) ⟶ strands (2 * t)} (h : IsLayered s k t f F) :
    ∃ (g : KirbyTangleCat.mk (2 * s) ⟶ A) (l : B ⟶ KirbyTangleCat.mk (2 * t)),
      Arrow.mk g = standingRow s k ∧ Arrow.mk l = Arrow.mk (idClass t) ∧
      contract F = (linear kirbyRings (ULift.{1} ℤ)).of (g ≫ f ≫ l) := by
  obtain ⟨a, b, c, ha, hb, rfl, hn, hu, X, Y, Z, W, g, h, l, hg, hh, hl, hF⟩ := h
  obtain ⟨hab, hc, hd⟩ := List.nodup_append'.1 hn
  obtain ⟨rfl, rfl, -⟩ := (Arrow.mk_eq_mk_iff _ _).1 hh
  obtain ⟨rfl, rfl, -⟩ := (Arrow.mk_eq_mk_iff _ _).1 hF
  obtain rfl := Arrow.mk_injective _ _ hh
  obtain rfl := Arrow.mk_injective _ _ hF
  obtain ⟨g, hg', rfl⟩ := exists_eq_used (hg.trans (plugRow_standing ha hb hab))
  obtain ⟨l, hl', rfl⟩ := exists_eq_used (hl.trans (plugRow_one_one c hc))
  have hd' : Disjoint {j | j ∈ a ++ b} {j | j ∈ c} :=
    Set.disjoint_left.2 fun j h h' => hd h h'
  have e : {j | j ∈ a ++ b} ∪ {j | j ∈ c} = Set.univ :=
    Set.eq_univ_of_forall fun j => List.mem_append.1 (hu j)
  refine ⟨g, l, hg', hl', ?_⟩
  have key : used {j | j ∈ a ++ b} g ≫ incl f ≫ used {j | j ∈ c} l = used Set.univ (g ≫ f ≫ l) := by
    rw [incl_comp_used, used_comp hd', e]
  rw [key]
  exact contract_used_univ _

/-- **The contraction of a stack** is the composite of the contractions of its two parts. -/
theorem exists_contract_stacked {N₁ N₂ s t u : ℕ} {k k' : List ℕ} {A B A' B' : KirbyTangleCat}
    {f : A ⟶ B} {f' : A' ⟶ B'} {F₁ : (strands (2 * s) : KirbyFeet N₁) ⟶ strands (2 * t)}
    {F₂ : (strands (2 * t) : KirbyFeet N₂) ⟶ strands (2 * u)}
    {F : (strands (2 * s) : KirbyFeet N) ⟶ strands (2 * u)} (h₁ : IsLayered s k t f F₁)
    (h₂ : IsLayered t k' u f' F₂) (h : IsStacked s k t k' u f f' F) :
    ∃ (v₁ : KirbyTangleCat.mk (2 * s) ⟶ ⟨2 * t⟩) (v₂ : KirbyTangleCat.mk (2 * t) ⟶ ⟨2 * u⟩),
      contract F₁ = (linear kirbyRings (ULift.{1} ℤ)).of v₁ ∧
      contract F₂ = (linear kirbyRings (ULift.{1} ℤ)).of v₂ ∧
      contract F = (linear kirbyRings (ULift.{1} ℤ)).of (v₁ ≫ v₂) := by
  obtain ⟨g₁, l₁, hg₁, hl₁, e₁⟩ := h₁.exists_contract_eq
  obtain ⟨g₂, l₂, hg₂, hl₂, e₂⟩ := h₂.exists_contract_eq
  refine ⟨_, _, e₁, e₂, ?_⟩
  obtain ⟨a, b, c, b', c', ha, hb, hc, hb', rfl, hn, hu, X, Y, Z, W, X', Y', g, h, l, h', l', hg,
    hh, hl, hh', hl', hF⟩ := h
  obtain ⟨hn₁, hc', hd₁⟩ := List.nodup_append'.1 hn
  rw [List.append_assoc] at hn₁ hd₁
  obtain ⟨hab, hcb, hd₂⟩ := List.nodup_append'.1 hn₁
  obtain ⟨rfl, rfl, -⟩ := (Arrow.mk_eq_mk_iff _ _).1 hh
  obtain ⟨rfl, rfl, -⟩ := (Arrow.mk_eq_mk_iff _ _).1 hh'
  obtain ⟨rfl, rfl, -⟩ := (Arrow.mk_eq_mk_iff _ _).1 hF
  obtain rfl := Arrow.mk_injective _ _ hh
  obtain rfl := Arrow.mk_injective _ _ hh'
  obtain rfl := Arrow.mk_injective _ _ hF
  obtain ⟨g, hg', rfl⟩ := exists_eq_used (hg.trans (plugRow_standing ha hb hab))
  obtain ⟨l, hm, rfl⟩ := exists_eq_used (hl.trans (plugRow_standing hc hb' hcb))
  obtain ⟨l', hm', rfl⟩ := exists_eq_used (hl'.trans (plugRow_one_one c' hc'))
  obtain rfl : g = g₁ := Arrow.mk_injective _ _ (hg'.trans hg₁.symm)
  obtain rfl : l' = l₂ := Arrow.mk_injective _ _ (hm'.trans hl₂.symm)
  obtain ⟨rfl, -, -⟩ := (Arrow.mk_eq_mk_iff _ _).1 hl₁
  obtain rfl := Arrow.mk_injective _ _ hl₁
  obtain rfl : l = g₂ := Arrow.mk_injective _ _ (hm.trans hg₂.symm)
  have hd₃ : Disjoint {j | j ∈ a ++ b} ({j | j ∈ c ++ b'} ∪ {j | j ∈ c'}) := by
    refine Set.disjoint_left.2 fun j h h' => h'.elim (hd₂ h) fun h' => hd₁ ?_ h'
    exact List.mem_append_left _ h
  have hd₄ : Disjoint {j | j ∈ c ++ b'} {j | j ∈ c'} :=
    Set.disjoint_left.2 fun j h h' => hd₁ (List.mem_append_right _ h) h'
  have e : {j | j ∈ a ++ b} ∪ ({j | j ∈ c ++ b'} ∪ {j | j ∈ c'}) = Set.univ := by
    refine Set.eq_univ_of_forall fun j => ?_
    have := hu j
    simp only [List.mem_append] at this
    simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append]
    tauto
  have key : used {j | j ∈ a ++ b} g ≫ incl f ≫ used {j | j ∈ c ++ b'} l ≫ incl f' ≫
      used {j | j ∈ c'} l' = used Set.univ (g ≫ f ≫ l ≫ f' ≫ l') := by
    rw [incl_comp_used, used_comp hd₄, incl_comp_used, used_comp hd₃, e]
  rw [key]
  refine (contract_used_univ _).trans (congrArg _ (Eq.symm ?_))
  exact (Category.assoc _ _ _).trans (congrArg (g ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (f ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ f' ≫ l') (idClass_comp_eq hg₂))))))

end FurtherNotions.KirbyPlug

end
