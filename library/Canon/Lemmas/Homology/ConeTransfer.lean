/-
Cones of commuting endomorphisms and maps that are bijective on homology.
-/
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Abel

/-!
# The cone of an endomorphism of a differential group

For a differential `d` of an abelian group and an endomorphism `u` commuting with it, a pair
`(a, b)` is a cycle of the cone of `u` when `d a + u b = 0` and `d b = 0`, and a boundary when it is
`(d a' + u b', -d b')`.  A map that commutes with both endomorphisms and is bijective on homology,
on the whole groups and on chosen subgroups, is bijective on the homology of the cones.

* `HomologyCone.IsQuasiIso.hasClass_iff`: cycles that do not bound, in chosen subgroups.
* `HomologyCone.IsQuasiIso.atMostOneClass_iff`: whether any two cycles that
  do not bound are homologous.
-/

namespace HomologyCone

variable {A C : Type*} [AddCommGroup A] [AddCommGroup C]

/-- The pair bounds in the cone of `u`. -/
def IsBoundary (d u : A →+ A) (a b : A) : Prop :=
  ∃ a' b', d a' + u b' = a ∧ -d b' = b

/-- Some cycle of the cone with parts in the subgroups `L₀` and `L₁` is not a boundary. -/
def HasClass (d u : A →+ A) (L₀ L₁ : AddSubgroup A) : Prop :=
  ∃ a ∈ L₀, ∃ b ∈ L₁, d a + u b = 0 ∧ d b = 0 ∧ ¬IsBoundary d u a b

/-- Any two cycles of the cone that are not boundaries are homologous. -/
def AtMostOneClass (d u : A →+ A) : Prop :=
  ∀ ⦃a b a' b'⦄, d a + u b = 0 → d b = 0 → d a' + u b' = 0 → d b' = 0 →
    ¬IsBoundary d u a b → ¬IsBoundary d u a' b' → IsBoundary d u (a - a') (b - b')

/-- The map is bijective on the homology of the subgroup `L` and that of the subgroup `M`. -/
def BijOn (dC : C →+ C) (dA : A →+ A) (φ : C →+ A) (L : AddSubgroup C) (M : AddSubgroup A) :
    Prop :=
  (∀ c ∈ L, φ c ∈ M) ∧ (∀ c ∈ L, dC c = 0 → (∃ a ∈ M, dA a = φ c) → ∃ c' ∈ L, dC c' = c) ∧
    ∀ a ∈ M, dA a = 0 → ∃ c ∈ L, dC c = 0 ∧ ∃ a' ∈ M, dA a' = φ c - a

/-- The map commutes with the two pairs of endomorphisms and is bijective on homology. -/
structure IsQuasiIso (dC uC : C →+ C) (dA uA : A →+ A) (φ : C →+ A) : Prop where
  /-- The map commutes with the differentials. -/
  map_d : ∀ c, φ (dC c) = dA (φ c)
  /-- The map commutes with the endomorphisms. -/
  map_u : ∀ c, φ (uC c) = uA (φ c)
  /-- The endomorphism of the target commutes with its differential. -/
  comm : ∀ a, dA (uA a) = uA (dA a)
  /-- The endomorphism of the source commutes with its differential. -/
  comm' : ∀ c, dC (uC c) = uC (dC c)
  /-- The map is bijective on homology. -/
  bij : BijOn dC dA φ ⊤ ⊤

variable {dC uC : C →+ C} {dA uA : A →+ A} {φ : C →+ A}

/-- A boundary is mapped to a boundary. -/
theorem IsQuasiIso.isBoundary_map (h : IsQuasiIso dC uC dA uA φ) {a b : C}
    (hab : IsBoundary dC uC a b) : IsBoundary dA uA (φ a) (φ b) := by
  obtain ⟨p, q, rfl, rfl⟩ := hab
  exact ⟨φ p, φ q, by rw [map_add, h.map_d, h.map_u], by rw [map_neg, h.map_d]⟩

/-- A cycle whose image bounds is a boundary. -/
theorem IsQuasiIso.isBoundary_of_map (h : IsQuasiIso dC uC dA uA φ) {a b : C}
    (hab : dC a + uC b = 0) (hb : dC b = 0) (hB : IsBoundary dA uA (φ a) (φ b)) :
    IsBoundary dC uC a b := by
  obtain ⟨p, q, hp, hq⟩ := hB
  obtain ⟨-, hinj, hsurj⟩ := h.bij
  obtain ⟨b₁, -, hb₁⟩ := hinj b trivial hb ⟨-q, trivial, by rw [map_neg, hq]⟩
  -- correct the primitive of `b` by a cycle
  obtain ⟨z, -, hz, g, -, hg⟩ := hsurj (φ (-b₁) - q) trivial (by
    rw [map_sub, map_neg, map_neg, ← h.map_d, hb₁, ← neg_inj, neg_sub, neg_zero, sub_neg_eq_add,
      ← hq, add_neg_cancel])
  have hq' : q = φ (-b₁ - z) + dA g := by
    rw [hg, map_sub, map_neg]
    abel
  obtain ⟨a₁, -, ha₁⟩ := hinj (a - uC (-b₁ - z)) trivial (by
    rw [map_sub, h.comm', map_sub, hz, map_neg, hb₁, map_sub, map_neg, map_zero, sub_zero,
      sub_neg_eq_add, hab]) ⟨p + uA g, trivial, by
    rw [map_add, h.comm, map_sub, h.map_u, ← hp, hq', map_add]
    abel⟩
  refine ⟨a₁, -b₁ - z, by rw [ha₁]; abel, ?_⟩
  rw [map_sub, map_neg, hb₁, hz]
  abel

/-- Every cycle of the target is the image of a cycle up to a boundary. -/
theorem IsQuasiIso.exists_map_eq (h : IsQuasiIso dC uC dA uA φ) {L₀ L₁ : AddSubgroup C}
    {M₀ M₁ : AddSubgroup A} (h₀ : BijOn dC dA φ L₀ M₀) (h₁ : BijOn dC dA φ L₁ M₁)
    (hL : ∀ c ∈ L₁, uC c ∈ L₀) (hM : ∀ a ∈ M₁, uA a ∈ M₀) {a b : A} (ha : a ∈ M₀) (hb : b ∈ M₁)
    (hab : dA a + uA b = 0) (hdb : dA b = 0) :
    ∃ p ∈ L₀, ∃ q ∈ L₁, dC p + uC q = 0 ∧ dC q = 0 ∧ IsBoundary dA uA (φ p - a) (φ q - b) := by
  obtain ⟨q, hq, hdq, g, hg, hdg⟩ := h₁.2.2 b hb hdb
  obtain ⟨p₁, hp₁, hdp₁⟩ := h₀.2.1 (uC q) (hL q hq) (by rw [h.comm', hdq, map_zero])
    ⟨uA g - a, sub_mem (hM g hg) ha, by
      rw [map_sub, h.comm, hdg, map_sub, ← h.map_u, sub_sub, add_comm (uA b) (dA a), hab,
        sub_zero]⟩
  have hw : φ (-p₁) - a + uA g ∈ M₀ := add_mem (sub_mem (h₀.1 _ (neg_mem hp₁)) ha) (hM g hg)
  obtain ⟨z, hz, hdz, k, -, hdk⟩ := h₀.2.2 _ hw (by
    rw [map_add, map_sub, map_neg, map_neg, ← h.map_d, hdp₁, h.comm, hdg, map_sub, ← h.map_u,
      show -φ (uC q) - dA a + (φ (uC q) - uA b) = -(dA a + uA b) by abel, hab, neg_zero])
  refine ⟨-p₁ - z, sub_mem (neg_mem hp₁) hz, q, hq, ?_, hdq, -k, -g, ?_, ?_⟩
  · rw [map_sub, map_neg, hdp₁, hdz]
    abel
  · rw [map_neg, map_neg, hdk, map_sub φ (-p₁) z]
    abel
  · rw [map_neg, neg_neg, hdg]

/-- The homology of the cones meets the chosen subgroups alike. -/
theorem IsQuasiIso.hasClass_iff (h : IsQuasiIso dC uC dA uA φ) {L₀ L₁ : AddSubgroup C}
    {M₀ M₁ : AddSubgroup A} (h₀ : BijOn dC dA φ L₀ M₀) (h₁ : BijOn dC dA φ L₁ M₁)
    (hL : ∀ c ∈ L₁, uC c ∈ L₀) (hM : ∀ a ∈ M₁, uA a ∈ M₀) :
    HasClass dC uC L₀ L₁ ↔ HasClass dA uA M₀ M₁ := by
  refine ⟨fun ⟨a, ha, b, hb, hab, hdb, hne⟩ => ?_, fun ⟨a, ha, b, hb, hab, hdb, hne⟩ => ?_⟩
  · exact ⟨φ a, h₀.1 a ha, φ b, h₁.1 b hb,
      by rw [← h.map_d, ← h.map_u, ← map_add, hab, map_zero],
      by rw [← h.map_d, hdb, map_zero], fun hB => hne (h.isBoundary_of_map hab hdb hB)⟩
  · obtain ⟨p, hp, q, hq, hpq, hdq, x, y, hx, hy⟩ := h.exists_map_eq h₀ h₁ hL hM ha hb hab hdb
    refine ⟨p, hp, q, hq, hpq, hdq, fun hB => hne ?_⟩
    obtain ⟨s, t, hs, ht⟩ := h.isBoundary_map hB
    refine ⟨s - x, t - y, ?_, ?_⟩
    · rw [map_sub, map_sub, sub_add_sub_comm, hs, hx]
      abel
    · rw [show -dA (t - y) = -dA t - -dA y by rw [map_sub]; abel, ht, hy]
      abel

/-- Two cycles that do not bound are homologous in the source exactly if they are in the
target. -/
theorem IsQuasiIso.atMostOneClass_iff (h : IsQuasiIso dC uC dA uA φ) :
    AtMostOneClass dC uC ↔ AtMostOneClass dA uA := by
  refine ⟨fun H a b a' b' hab hb hab' hb' hne hne' => ?_,
    fun H a b a' b' hab hb hab' hb' hne hne' => ?_⟩
  · obtain ⟨p, -, q, -, hpq, hq, x, y, hx, hy⟩ :=
      h.exists_map_eq h.bij h.bij (fun _ _ => trivial) (fun _ _ => trivial) (a := a) (b := b)
        trivial trivial hab hb
    obtain ⟨p', -, q', -, hpq', hq', x', y', hx', hy'⟩ :=
      h.exists_map_eq h.bij h.bij (fun _ _ => trivial) (fun _ _ => trivial) (a := a') (b := b')
        trivial trivial hab' hb'
    have key : ∀ {p q : C} {a b x y : A}, dA x + uA y = φ p - a → -dA y = φ q - b →
        IsBoundary dC uC p q → IsBoundary dA uA a b := by
      intro p q a b x y hx hy hB
      obtain ⟨s, t, hs, ht⟩ := h.isBoundary_map hB
      refine ⟨s - x, t - y, ?_, ?_⟩
      · rw [map_sub, map_sub, sub_add_sub_comm, hs, hx]
        abel
      · rw [show -dA (t - y) = -dA t - -dA y by rw [map_sub]; abel, ht, hy]
        abel
    exact key (x := x - x') (y := y - y')
      (by rw [map_sub, map_sub, sub_add_sub_comm, hx, hx', map_sub]; abel)
      (by rw [map_sub, neg_sub', hy, hy', map_sub]; abel)
      (H hpq hq hpq' hq' (fun hB => hne (key hx hy hB)) fun hB => hne' (key hx' hy' hB))
  · have hmap : ∀ {a b : C}, dC a + uC b = 0 → dA (φ a) + uA (φ b) = 0 := fun hab => by
      rw [← h.map_d, ← h.map_u, ← map_add, hab, map_zero]
    refine h.isBoundary_of_map ?_ (by rw [map_sub, hb, hb', sub_zero]) ?_
    · rw [map_sub, map_sub, sub_add_sub_comm, hab, hab', sub_zero]
    · rw [map_sub, map_sub]
      exact H (hmap hab) (by rw [← h.map_d, hb, map_zero]) (hmap hab')
        (by rw [← h.map_d, hb', map_zero]) (fun hB => hne (h.isBoundary_of_map hab hb hB))
        fun hB => hne' (h.isBoundary_of_map hab' hb' hB)

end HomologyCone
