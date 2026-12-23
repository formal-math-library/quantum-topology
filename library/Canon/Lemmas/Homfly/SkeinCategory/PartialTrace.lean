/-
Closing the first strand of a combination of braids.
-/
import Canon.Lemmas.Homfly.SkeinCategory.BraidSpan
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Closing the first strand of a combination of braids

In a linear braided category let `cup : 𝟙 ⟶ X' ⊗ X` and `cap : X' ⊗ X ⟶ 𝟙` be given such that
the braiding of `X` with itself satisfies a crossing relation, the loop of `cup` and `cap` is a
scalar and the closure of one strand of a crossing is a scalar.  Then the closure of the first
strand of a combination of braids is a combination of braids.  The proof is the decomposition of a
braid on `n + 2` strands, modulo the crossing relation, into braids on the last `n + 1` strands
and products of two of them with the first crossing in between.

* `Homfly.loopTrace`: the closure of the first strand.
* `Homfly.PTree.IsBraidComb.loopTrace`: it preserves combinations of braids.
-/

open CategoryTheory MonoidalCategory BraidRep

universe w v u

namespace Homfly

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X X' : C}

/-- The closure of the first strand of a morphism by a cup and a cap on its left. -/
def loopTrace (cup : 𝟙_ C ⟶ X' ⊗ X) (cap : X' ⊗ X ⟶ 𝟙_ C) {A B : C} (g : X ⊗ A ⟶ X ⊗ B) :
    A ⟶ B :=
  (λ_ A).inv ≫ cup ▷ A ≫ (α_ X' X A).hom ≫ X' ◁ g ≫ (α_ X' X B).inv ≫ cap ▷ B ≫ (λ_ B).hom

variable (cup : 𝟙_ C ⟶ X' ⊗ X) (cap : X' ⊗ X ⟶ 𝟙_ C)

/-- The closure of the first strand is natural in the other strands. -/
theorem loopTrace_naturality {A A' B B' : C} (a : A ⟶ A') (g : X ⊗ A' ⟶ X ⊗ B) (b : B ⟶ B') :
    loopTrace cup cap (X ◁ a ≫ g ≫ X ◁ b) = a ≫ loopTrace cup cap g ≫ b := by
  simp only [loopTrace, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc (f := cap) (g := b),
    ← leftUnitor_inv_naturality_assoc, leftUnitor_naturality]

/-- The closure of the first strand does not touch strands on the right. -/
theorem loopTrace_whiskerRight {A B : C} (g : X ⊗ A ⟶ X ⊗ B) (U : C) :
    loopTrace cup cap ((α_ X A U).inv ≫ g ▷ U ≫ (α_ X B U).hom) = loopTrace cup cap g ▷ U := by
  simp only [loopTrace, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  monoidal

/-- The closure of a straight strand is the loop. -/
theorem loopTrace_id (A : C) :
    loopTrace cup cap (𝟙 (X ⊗ A)) = (λ_ A).inv ≫ (cup ≫ cap) ▷ A ≫ (λ_ A).hom := by
  simp [loopTrace]

section Linear

variable {R : Type w} [CommRing R] [Preadditive C] [Linear R C] [MonoidalPreadditive C]

theorem loopTrace_zero {A B : C} : loopTrace cup cap (0 : X ⊗ A ⟶ X ⊗ B) = 0 := by
  simp [loopTrace]

theorem loopTrace_add {A B : C} (f g : X ⊗ A ⟶ X ⊗ B) :
    loopTrace cup cap (f + g) = loopTrace cup cap f + loopTrace cup cap g := by
  simp [loopTrace]

theorem loopTrace_smul [MonoidalLinear R C] {A B : C} (r : R) (f : X ⊗ A ⟶ X ⊗ B) :
    loopTrace cup cap (r • f) = r • loopTrace cup cap f := by
  simp [loopTrace]

end Linear

variable [BraidedCategory C] {R : Type w} [CommRing R] [Preadditive C] [Linear R C]
  [MonoidalPreadditive C] [MonoidalLinear R C]

variable (X R) in
/-- The combinations of braids on `n + 1` strands, typed as endomorphisms of `X ⊗ X^{⊗n}`. -/
abbrev oneSpan (n : ℕ) : Submodule R (X ⊗ tensorPow X n ⟶ X ⊗ tensorPow X n) :=
  braidSpan X R (n + 1) (n + 1)

variable (X R) in
/-- The combinations of braids on the last `n + 1` of `n + 2` strands, and of products of two of
them with the first crossing in between. -/
def splitSpan (n : ℕ) :
    Submodule R (X ⊗ (X ⊗ tensorPow X n) ⟶ X ⊗ (X ⊗ tensorPow X n)) :=
  Submodule.span R
    ({f | ∃ a ∈ oneSpan X R n, X ◁ a = f} ∪
      {f | ∃ a ∈ oneSpan X R n, ∃ a' ∈ oneSpan X R n,
        X ◁ a ≫ (braidFirst X (tensorPow X n)).hom ≫ X ◁ a' = f})

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
theorem whiskerLeft_mem_splitSpan {n : ℕ} {a : X ⊗ tensorPow X n ⟶ X ⊗ tensorPow X n}
    (ha : a ∈ oneSpan X R n) : X ◁ a ∈ splitSpan X R n :=
  Submodule.subset_span (.inl ⟨a, ha, rfl⟩)

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
theorem crossing_mem_splitSpan {n : ℕ} {a a' : X ⊗ tensorPow X n ⟶ X ⊗ tensorPow X n}
    (ha : a ∈ oneSpan X R n) (ha' : a' ∈ oneSpan X R n) :
    X ◁ a ≫ (braidFirst X (tensorPow X n)).hom ≫ X ◁ a' ∈ splitSpan X R n :=
  Submodule.subset_span (.inr ⟨a, ha, a', ha', rfl⟩)

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
theorem comp_mem_oneSpan {n : ℕ} {a a' : X ⊗ tensorPow X n ⟶ X ⊗ tensorPow X n}
    (ha : a ∈ oneSpan X R n) (ha' : a' ∈ oneSpan X R n) : a ≫ a' ∈ oneSpan X R n :=
  comp_mem_braidSpan ha ha'

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
theorem id_mem_oneSpan (n : ℕ) : 𝟙 (X ⊗ tensorPow X n) ∈ oneSpan X R n :=
  id_mem_braidSpan (n + 1)

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
theorem braidFirst_mem_braidSpan (n : ℕ) :
    ((braidFirst X (tensorPow X n)).hom : tensorPow X (n + 2) ⟶ tensorPow X (n + 2)) ∈
      braidSpan X R (n + 2) (n + 2) :=
  hom_mem_braidSpan (.of (gen X (n + 1) 0) ⟨Braid.BraidGroup.σ (n := n + 2) (0 : Fin (n + 1)),
    rep_σ X (n + 1) 0⟩)

theorem whiskerLeft_mem_braidSpan {n m : ℕ} {a : tensorPow X n ⟶ tensorPow X m}
    (ha : a ∈ braidSpan X R n m) :
    (X ◁ a : tensorPow X (n + 1) ⟶ tensorPow X (m + 1)) ∈ braidSpan X R (n + 1) (m + 1) := by
  induction ha using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨e, he, rfl⟩ := hf
    exact hom_mem_braidSpan he.whiskerLeft
  | zero =>
    rw [MonoidalPreadditive.whiskerLeft_zero]
    exact zero_mem _
  | add f g _ _ hf hg =>
    rw [MonoidalPreadditive.whiskerLeft_add]
    exact add_mem hf hg
  | smul r f _ hf =>
    rw [MonoidalLinear.whiskerLeft_smul]
    exact Submodule.smul_mem _ r hf

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
/-- Combinations of braids on one strand are multiples of the identity. -/
theorem eq_smul_id_of_mem_braidSpan_one {f : tensorPow X 1 ⟶ tensorPow X 1}
    (hf : f ∈ braidSpan X R 1 1) : ∃ r : R, f = r • 𝟙 _ := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨e, he, rfl⟩ := hf
    cases he with
    | of g hg =>
      obtain ⟨b, rfl⟩ := hg
      rw [rep_eq_one_of_le_one X le_rfl b]
      exact ⟨1, (one_smul R _).symm⟩
  | zero => exact ⟨0, (zero_smul R _).symm⟩
  | add f g _ _ hf hg =>
    obtain ⟨r, rfl⟩ := hf
    obtain ⟨r', rfl⟩ := hg
    exact ⟨r + r', (add_smul r r' _).symm⟩
  | smul r f _ hf =>
    obtain ⟨r', rfl⟩ := hf
    exact ⟨r * r', smul_smul r r' _⟩

variable (x : Rˣ) (z : R)

/-- The square of the first crossing. -/
theorem braidFirst_sq
    (hq : (↑x⁻¹ : R) • (β_ X X).hom - (x : R) • (β_ X X).inv = z • 𝟙 (X ⊗ X)) (Y : C) :
    (braidFirst X Y).hom ≫ (braidFirst X Y).hom =
      ((x : R) * z) • (braidFirst X Y).hom + ((x : R) * x) • 𝟙 _ := by
  have h : (β_ X X).hom ≫ (β_ X X).hom =
      ((x : R) * z) • (β_ X X).hom + ((x : R) * x) • 𝟙 (X ⊗ X) := by
    have h1 := congrArg (fun f => (x : R) • ((β_ X X).hom ≫ f)) hq
    simp only [Preadditive.comp_sub, Linear.comp_smul, Iso.hom_inv_id, Category.comp_id,
      smul_sub, smul_smul, Units.mul_inv, one_smul] at h1
    exact sub_eq_iff_eq_add.1 h1
  rw [braidFirst_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, h]
  simp [Preadditive.comp_add, Preadditive.add_comp]

omit [MonoidalPreadditive C] [MonoidalLinear R C] in
/-- The inverse of a crossing is a combination of the crossing and the identity. -/
theorem braiding_inv_eq
    (hq : (↑x⁻¹ : R) • (β_ X X).hom - (x : R) • (β_ X X).inv = z • 𝟙 (X ⊗ X)) :
    (β_ X X).inv =
      ((↑x⁻¹ : R) * ↑x⁻¹) • (β_ X X).hom + (-((↑x⁻¹ : R) * z)) • 𝟙 (X ⊗ X) := by
  rw [neg_smul, ← sub_eq_add_neg, mul_smul, mul_smul, ← smul_sub, ← hq]
  simp [smul_smul]

omit [MonoidalPreadditive C] [MonoidalLinear R C] [BraidedCategory C] [Preadditive C] in
/-- Moving the first crossing past a crossing of the following strands. -/
theorem crossing_exchange {Z : C} (G : X ⊗ Z ⟶ X ⊗ Z) (c G₀ c' a' : Z ⟶ Z)
    (e : G ≫ X ◁ c = X ◁ c ≫ G) (e' : G ≫ X ◁ c' = X ◁ c' ≫ G)
    (yb : G ≫ X ◁ G₀ ≫ G = X ◁ G₀ ≫ G ≫ X ◁ G₀) :
    G ≫ X ◁ (c ≫ G₀ ≫ c') ≫ G ≫ X ◁ a' = X ◁ (c ≫ G₀) ≫ G ≫ X ◁ (G₀ ≫ c' ≫ a') := by
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% e, ← reassoc_of% e', reassoc_of% yb]

/-- The first crossing, before a split combination, gives a split combination, when braids on
one strand fewer are split combinations. -/
theorem braidFirst_comp_mem_splitSpan
    (hq : (↑x⁻¹ : R) • (β_ X X).hom - (x : R) • (β_ X X).inv = z • 𝟙 (X ⊗ X)) (n : ℕ)
    (ih : ∀ m, m < n → ∀ f ∈ oneSpan X R (m + 1), f ∈ splitSpan X R m)
    {a a' : X ⊗ tensorPow X n ⟶ X ⊗ tensorPow X n} (ha : a ∈ oneSpan X R n)
    (ha' : a' ∈ oneSpan X R n) :
    (braidFirst X (tensorPow X n)).hom ≫ X ◁ a ≫ (braidFirst X (tensorPow X n)).hom ≫ X ◁ a' ∈
      splitSpan X R n := by
  have sq : ∀ c ∈ oneSpan X R n,
      X ◁ c ≫ ((braidFirst X (tensorPow X n)).hom ≫ (braidFirst X (tensorPow X n)).hom) ≫
        X ◁ a' ∈ splitSpan X R n := by
    intro c hc
    rw [braidFirst_sq x z hq]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
      Linear.comp_smul, Category.id_comp, ← MonoidalCategory.whiskerLeft_comp]
    exact add_mem (Submodule.smul_mem _ _ (crossing_mem_splitSpan hc ha'))
      (Submodule.smul_mem _ _ (whiskerLeft_mem_splitSpan (comp_mem_oneSpan hc ha')))
  cases n with
  | zero =>
    obtain ⟨r, rfl⟩ := eq_smul_id_of_mem_braidSpan_one ha
    have h := Submodule.smul_mem _ r (sq _ (id_mem_oneSpan 0))
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.assoc] at h
    erw [MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id, Linear.smul_comp,
      Category.id_comp, Linear.comp_smul]
    exact h
  | succ m =>
    have hb : a ∈ splitSpan X R m := ih m (Nat.lt_succ_self m) a ha
    clear ha
    induction hb using Submodule.span_induction with
    | zero =>
      erw [MonoidalPreadditive.whiskerLeft_zero, Limits.zero_comp, Limits.comp_zero]
      exact zero_mem _
    | add f g _ _ hf hg =>
      erw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add]
      exact add_mem hf hg
    | smul r f _ hf =>
      erw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul]
      exact Submodule.smul_mem _ r hf
    | mem f hf =>
      rcases hf with ⟨c, hc, rfl⟩ | ⟨c, hc, c', hc', rfl⟩
      · have h := sq _ (whiskerLeft_mem_braidSpan hc)
        rw [Category.assoc] at h
        have e : (braidFirst X (X ⊗ tensorPow X m)).hom ≫ X ◁ X ◁ c =
            X ◁ X ◁ c ≫ (braidFirst X (X ⊗ tensorPow X m)).hom := braidFirst_comm X c
        erw [reassoc_of% e]
        exact h
      · have e : (braidFirst X (X ⊗ tensorPow X m)).hom ≫ X ◁ X ◁ c =
            X ◁ X ◁ c ≫ (braidFirst X (X ⊗ tensorPow X m)).hom := braidFirst_comm X c
        have e' : (braidFirst X (X ⊗ tensorPow X m)).hom ≫ X ◁ X ◁ c' =
            X ◁ X ◁ c' ≫ (braidFirst X (X ⊗ tensorPow X m)).hom := braidFirst_comm X c'
        have yb := braidFirst_yang_baxter X (tensorPow X m)
        have hg : (braidFirst X (tensorPow X m)).hom ∈ oneSpan X R (m + 1) :=
          braidFirst_mem_braidSpan m
        have h := crossing_mem_splitSpan
          (comp_mem_oneSpan (n := m + 1) (whiskerLeft_mem_braidSpan hc) hg)
          (comp_mem_oneSpan (n := m + 1) hg
            (comp_mem_oneSpan (n := m + 1) (whiskerLeft_mem_braidSpan hc') ha'))
        erw [← crossing_exchange _ _ _ _ a' e e' yb] at h
        exact h

/-- A combination of braids is a split combination. -/
theorem mem_splitSpan_of_mem_braidSpan
    (hq : (↑x⁻¹ : R) • (β_ X X).hom - (x : R) • (β_ X X).inv = z • 𝟙 (X ⊗ X)) :
    ∀ (n : ℕ), ∀ f ∈ oneSpan X R (n + 1), f ∈ splitSpan X R n := by
  intro n
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro f hf
  refine (Submodule.span_le (p := splitSpan X R n)).2 ?_ hf
  rintro _ ⟨e, he, rfl⟩
  cases he with | of _ hg =>
  rename' e => g
  have hgen : ∀ (i : Fin (n + 1)) (h : X ⊗ (X ⊗ tensorPow X n) ⟶ X ⊗ (X ⊗ tensorPow X n)),
      h ∈ splitSpan X R n → (gen X (n + 1) i).hom ≫ h ∈ splitSpan X R n := by
    intro i h hh
    induction hh using Submodule.span_induction with
    | zero =>
      erw [Limits.comp_zero]
      exact zero_mem _
    | add f g _ _ hf hg =>
      erw [Preadditive.comp_add]
      exact add_mem hf hg
    | smul r f _ hf =>
      erw [Linear.comp_smul]
      exact Submodule.smul_mem _ r hf
    | mem f hf =>
      induction i using Fin.cases with
      | succ j =>
        have hj : (gen X n j).hom ∈ oneSpan X R n := hom_mem_braidSpan
          (.of (gen X n j) ⟨Braid.BraidGroup.σ (n := n + 1) j, rep_σ X n j⟩)
        change X ◁ (gen X n j).hom ≫ f ∈ _
        rcases hf with ⟨a, ha, rfl⟩ | ⟨a, ha, a', ha', rfl⟩
        · erw [← MonoidalCategory.whiskerLeft_comp]
          exact whiskerLeft_mem_splitSpan (comp_mem_oneSpan hj ha)
        · erw [← MonoidalCategory.whiskerLeft_comp_assoc]
          exact crossing_mem_splitSpan (comp_mem_oneSpan hj ha) ha'
      | zero =>
        change (braidFirst X (tensorPow X n)).hom ≫ f ∈ _
        rcases hf with ⟨a, ha, rfl⟩ | ⟨a, ha, a', ha', rfl⟩
        · have := crossing_mem_splitSpan (id_mem_oneSpan n) ha
          rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at this
          exact this
        · exact braidFirst_comp_mem_splitSpan x z hq n ih ha ha'
  suffices H : ∀ h : X ⊗ (X ⊗ tensorPow X n) ⟶ X ⊗ (X ⊗ tensorPow X n),
      h ∈ splitSpan X R n → g.hom ≫ h ∈ splitSpan X R n by
    have h1 : 𝟙 (X ⊗ (X ⊗ tensorPow X n)) ∈ splitSpan X R n := by
      simpa using whiskerLeft_mem_splitSpan (id_mem_oneSpan (X := X) (R := R) n)
    have := H _ h1
    erw [Category.comp_id] at this
    exact this
  have hG : g ∈ Subgroup.closure (Set.range (gen X (n + 1))) := by
    rwa [← range_rep_succ]
  have hinv : ∀ (k : ℕ) (i : Fin k), (gen X k i).inv =
      ((↑x⁻¹ : R) * ↑x⁻¹) • (gen X k i).hom + (-((↑x⁻¹ : R) * z)) • 𝟙 _ := by
    intro k
    induction k with
    | zero => exact fun i => i.elim0
    | succ k ihk =>
      intro i
      induction i using Fin.cases with
      | zero =>
        change (braidFirst X (tensorPow X k)).inv =
          _ • (braidFirst X (tensorPow X k)).hom + _ • 𝟙 (X ⊗ (X ⊗ tensorPow X k))
        simp only [braidFirst, Iso.trans_inv, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
          whiskerRightIso_hom, whiskerRightIso_inv, braiding_inv_eq x z hq,
          MonoidalPreadditive.add_whiskerRight, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
          Preadditive.add_comp, Preadditive.comp_add, Linear.comp_smul, Linear.smul_comp,
          Category.id_comp, Category.assoc, Iso.inv_hom_id]
        rfl
      | succ j =>
        change X ◁ (gen X k j).inv = _ • (X ◁ (gen X k j).hom) + _ • 𝟙 (X ⊗ tensorPow X (k + 1))
        rw [ihk j, MonoidalPreadditive.whiskerLeft_add, MonoidalLinear.whiskerLeft_smul,
          MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id]
        rfl
  clear hg
  induction hG using Subgroup.closure_induction'' with
  | mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    exact hgen i
  | inv_mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    intro h hh
    change (gen X (n + 1) i).inv ≫ h ∈ _
    erw [hinv _ i, Preadditive.add_comp, Linear.smul_comp, Linear.smul_comp, Category.id_comp]
    exact add_mem (Submodule.smul_mem _ _ (hgen i h hh)) (Submodule.smul_mem _ _ hh)
  | one =>
    intro h hh
    erw [Category.id_comp]
    exact hh
  | mul g g' _ _ hg hg' =>
    intro h hh
    change (g'.hom ≫ g.hom) ≫ h ∈ _
    erw [Category.assoc]
    exact hg' _ (hg h hh)

omit [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- Rebracketing a power with one strand in front. -/
theorem norm_tensor_pt (S : PTree) :
    ((PTree.tensor .pt S).norm X).hom = X ◁ (S.norm X).hom := by
  change ((ρ_ X).inv ⊗ₘ (S.norm X).hom) ≫ (α_ X (𝟙_ C) (tensorPow X S.len)).hom ≫
    X ◁ (λ_ (tensorPow X S.len)).hom = _
  rw [tensorHom_def']
  simp

variable {x z}

/-- **The closure of the first strand of a combination of braids is a combination of braids.** -/
theorem PTree.IsBraidComb.loopTrace
    (hq : (↑x⁻¹ : R) • (β_ X X).hom - (x : R) • (β_ X X).inv = z • 𝟙 (X ⊗ X)) {δ κ : R}
    (hloop : cup ≫ cap = δ • 𝟙 (𝟙_ C))
    (hcurl : Homfly.loopTrace cup cap (β_ X X).hom = κ • 𝟙 X) {S T : PTree}
    {g : X ⊗ S.obj X ⟶ X ⊗ T.obj X}
    (hg : PTree.IsBraidComb X R (.tensor .pt S) (.tensor .pt T) g) :
    PTree.IsBraidComb X R S T (Homfly.loopTrace cup cap g) := by
  have key : ∀ {n m : ℕ} (f : X ⊗ tensorPow X n ⟶ X ⊗ tensorPow X m),
      f ∈ braidSpan X R (n + 1) (m + 1) →
        Homfly.loopTrace cup cap f ∈ braidSpan X R n m := by
    have hid : ∀ A : C, Homfly.loopTrace cup cap (𝟙 (X ⊗ A)) = δ • 𝟙 A := fun A => by
      simp [loopTrace_id, hloop]
    intro n m f hf
    by_cases hnm : n = m
    · subst hnm
      cases n with
      | zero =>
        obtain ⟨r, rfl⟩ := eq_smul_id_of_mem_braidSpan_one hf
        erw [loopTrace_smul]
        refine Submodule.smul_mem _ r ?_
        change Homfly.loopTrace cup cap (𝟙 (X ⊗ tensorPow X 0)) ∈ _
        rw [hid]
        exact Submodule.smul_mem _ δ (id_mem_braidSpan 0)
      | succ k =>
        have hs : f ∈ splitSpan X R k := mem_splitSpan_of_mem_braidSpan x z hq k f hf
        clear hf
        induction hs using
          Submodule.span_induction with
        | zero =>
          erw [loopTrace_zero]
          exact zero_mem _
        | add f g _ _ hf hg =>
          erw [loopTrace_add]
          exact add_mem hf hg
        | smul r f _ hf =>
          erw [loopTrace_smul]
          exact Submodule.smul_mem _ r hf
        | mem f hf =>
          rcases hf with ⟨a, ha, rfl⟩ | ⟨a, ha, a', ha', rfl⟩
          · have e : Homfly.loopTrace cup cap (X ◁ a) = δ • a := by
              have := loopTrace_naturality cup cap a (𝟙 _) (𝟙 _)
              simpa [hid] using this
            erw [e]
            exact Submodule.smul_mem _ δ ha
          · have e : Homfly.loopTrace cup cap
                (X ◁ a ≫ (braidFirst X (tensorPow X k)).hom ≫ X ◁ a') = κ • (a ≫ a') := by
              erw [loopTrace_naturality, braidFirst_hom, loopTrace_whiskerRight, hcurl]
              simp
            erw [e]
            exact Submodule.smul_mem _ κ (comp_mem_braidSpan ha ha')
    · have h0 : f = 0 := by
        have hempty : braidSpan X R (n + 1) (m + 1) = ⊥ := by
          refine Submodule.span_eq_bot.2 ?_
          rintro _ ⟨e, he, rfl⟩
          exact absurd (show n + 1 = m + 1 by cases he; rfl) (by omega)
        rw [hempty] at hf
        exact (Submodule.mem_bot R).1 hf
      rw [h0, loopTrace_zero]
      exact zero_mem _
  have h := key (X ◁ (S.norm X).inv ≫ g ≫ X ◁ (T.norm X).hom) (by
    have e : ((PTree.tensor .pt S).norm X).inv = X ◁ (S.norm X).inv := by
      refine (cancel_epi ((PTree.tensor .pt S).norm X).hom).1 ?_
      rw [Iso.hom_inv_id, norm_tensor_pt]
      erw [← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id]
      simp
    have := hg
    unfold PTree.IsBraidComb at this
    rw [e, norm_tensor_pt] at this
    exact this)
  rwa [loopTrace_naturality] at h

end Homfly
