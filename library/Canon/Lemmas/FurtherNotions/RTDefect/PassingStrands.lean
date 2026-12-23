/-
Strands that pass each other.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.PieceProjection

/-!
# Strands that pass each other

Between two rows of objects there is a morphism with a strand along a piece of a wall.  A strand
along another piece that does not cross the first one can be joined before it or after it.  If the
two ends of a piece pass each other, the strand along it projects to the morphisms for which a
strand gives the same at both ends.

## Main results

* `FurtherNotions.RTDefect.commute_alongPiece`: the strands along two pieces commute.
* `FurtherNotions.RTDefect.isProj_alongPiece`: a strand along a piece is a projection.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat DefectTQFT DefectTQFT.RTDefect
open FurtherTheory.RTDefect

noncomputable section

universe v u

namespace FurtherNotions.RTDefect

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B] {A C M N M' N' : B}

/-- A morphism with a strand that is joined before it and after it, where `t` gives the two ends of
the strand. -/
def joined (t : 𝟙_ B ⟶ A ⊗ A) (a : A ⊗ M ⟶ M') (b : A ⊗ N' ⟶ N) (f : M' ⟶ N') : M ⟶ N :=
  (λ_ M).inv ≫ t ▷ M ≫ (α_ A A M).hom ≫ A ◁ (a ≫ f) ≫ b

variable {t : 𝟙_ B ⟶ A ⊗ A} {s : 𝟙_ B ⟶ C ⊗ C}

omit [BraidedCategory B] in
/-- Maps of modules may pass the first end of the strand. -/
theorem comp_joined {a : A ⊗ M ⟶ M} {a' : A ⊗ M' ⟶ M'} {h : M' ⟶ M} (ha : A ◁ h ≫ a = a' ≫ h)
    (b : A ⊗ N' ⟶ N) (f : M ⟶ N') : h ≫ joined t a b f = joined t a' b (h ≫ f) := by
  calc _ = 𝟙 _ ⊗≫ (𝟙_ B ◁ h ≫ t ▷ M) ⊗≫ A ◁ (a ≫ f) ≫ b := by rw [joined]; monoidal
    _ = 𝟙 _ ⊗≫ t ▷ M' ⊗≫ A ◁ (A ◁ h ≫ a) ≫ A ◁ f ≫ b := by rw [whisker_exchange]; monoidal
    _ = _ := by rw [ha, joined]; monoidal

omit [BraidedCategory B] in
/-- Maps of modules may pass the second end of the strand. -/
theorem joined_comp {b : A ⊗ N ⟶ N} {b' : A ⊗ N' ⟶ N'} {h : N ⟶ N'} (hb : A ◁ h ≫ b' = b ≫ h)
    (a : A ⊗ M ⟶ M') (f : M' ⟶ N) : joined t a b f ≫ h = joined t a b' (f ≫ h) := by
  simp only [joined, Category.assoc, ← hb, MonoidalCategory.whiskerLeft_comp]

/-- The strand passes another one. -/
theorem joined_passOne (σ : Bool) (a : A ⊗ M ⟶ M) (b : A ⊗ N ⟶ N) (f : M ⟶ N) :
    joined t (passOne σ C a) (passOne σ C b) (C ◁ f) = C ◁ joined t a b f := by
  have h := strandCrossing_naturality_left σ t C
  rw [strandCrossing_tensor_left, strandCrossing_unit] at h
  calc _ = 𝟙 _ ⊗≫ t ▷ (C ⊗ M) ⊗≫ A ◁ strandCrossing σ A C ▷ M ⊗≫
        ((A ⊗ C) ◁ (a ≫ f) ≫ strandCrossing σ A C ▷ N) ⊗≫ C ◁ b := by rw [joined]; monoidal
    _ = 𝟙 _ ⊗≫ (t ▷ C ≫ (α_ A A C).hom ≫ A ◁ strandCrossing σ A C ≫ (α_ A C A).inv ≫
        strandCrossing σ A C ▷ A ≫ (α_ C A A).hom) ▷ M ⊗≫ C ◁ (A ◁ (a ≫ f) ≫ b) := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [h, joined]; monoidal

/-- A strand of `C` that is joined to `M` by `c` respects an action of `A` on `M` if the strand of
`A` passes it in front or, for true `σ`, behind it. -/
def Passes (σ : Bool) (c : C ⊗ M ⟶ M) (a : A ⊗ M ⟶ M) : Prop :=
  A ◁ c ≫ a = passOne σ C a ≫ c

/-- The two strands exchange their roles. -/
theorem Passes.symm {σ : Bool} {c : C ⊗ M ⟶ M} {a : A ⊗ M ⟶ M} (h : Passes σ c a) :
    Passes (!σ) a c := by
  rw [Passes] at h ⊢
  cases σ <;> simp [passOne, strandCrossing, h]

/-- Strands that pass each other belong to actions that commute. -/
theorem passes_iff {σ : Bool} {c : C ⊗ M ⟶ M} {a : A ⊗ M ⟶ M} :
    Passes σ c a ↔ if σ then BraidCommute a c else BraidCommute c a := by
  have key {A C : B} {c : C ⊗ M ⟶ M} {a : A ⊗ M ⟶ M} : Passes false c a ↔ BraidCommute c a := by
    simp [Passes, passOne, strandCrossing, BraidCommute]
  cases σ
  exacts [key, ⟨fun h => key.1 h.symm, fun h => (key.2 h).symm⟩]

/-- A strand that respects another one at its first end may start before it. -/
theorem whiskerLeft_joined_comp_passOne {σ : Bool} {c : C ⊗ M ⟶ M} {a : A ⊗ M ⟶ M}
    (h : Passes σ c a) : A ◁ joined s c (𝟙 (C ⊗ M)) (𝟙 M) ≫ passOne σ C a =
      a ≫ joined s c (𝟙 (C ⊗ M)) (𝟙 M) := by
  have h' := strandCrossing_naturality_right σ A s
  rw [strandCrossing_tensor_right] at h'
  have hu : strandCrossing σ A (𝟙_ B) = (ρ_ A).hom ≫ (λ_ A).inv := by
    cases σ
    · exact braiding_tensorUnit_right A
    · exact braiding_inv_tensorUnit_left A
  rw [hu] at h'
  rw [Passes] at h
  calc _ = 𝟙 _ ⊗≫ A ◁ s ▷ M ⊗≫ ((A ⊗ C) ◁ c ≫ strandCrossing σ A C ▷ M) ⊗≫ C ◁ a := by
        rw [joined]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ s ▷ M ⊗≫ strandCrossing σ A C ▷ (C ⊗ M) ⊗≫ C ◁ (A ◁ c ≫ a) := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (A ◁ s ≫ (α_ A C C).inv ≫ strandCrossing σ A C ▷ C ≫ (α_ C A C).hom ≫
        C ◁ strandCrossing σ A C ≫ (α_ C C A).inv) ▷ M ⊗≫ C ◁ (C ◁ a ≫ c) := by
      rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ (s ▷ (A ⊗ M) ≫ (C ⊗ C) ◁ a) ⊗≫ C ◁ c := by rw [h']; monoidal
    _ = _ := by rw [← whisker_exchange, joined]; monoidal

/-- Two strands that run side by side from one object to another one. -/
theorem joined_joined {σ : Bool} {a : A ⊗ M ⟶ M} {b : A ⊗ N ⟶ N} {c : C ⊗ M ⟶ M} {d : C ⊗ N ⟶ N}
    (h : Passes σ c a) (h' : Passes σ d b) (f : M ⟶ N) :
    joined s c d (joined t a b f) = joined t a b (joined s c d f) := by
  have e (g : M ⟶ N) : joined s c d g = joined s c (𝟙 (C ⊗ M)) (𝟙 M) ≫ C ◁ g ≫ d := by
    simp [joined]
  rw [e, ← joined_passOne σ, joined_comp h', comp_joined (whiskerLeft_joined_comp_passOne h), e]

/-- A strand with both ends joined to an object respects another one that passes both ends. -/
theorem whiskerLeft_joined_comp {σ : Bool} {c : C ⊗ M ⟶ M} {a a' : A ⊗ M ⟶ M}
    (h : Passes σ c a) (h' : Passes σ c a') :
    C ◁ joined t a a' (𝟙 M) ≫ c = c ≫ joined t a a' (𝟙 M) := by
  rw [← joined_passOne σ, joined_comp h', comp_joined h, Category.comp_id, whiskerLeft_id,
    Category.id_comp]

/-- Two strands with both ends joined to an object, of which one passes both ends of the other. -/
theorem joined_comp_joined {p q r v : Bool} {a a' : A ⊗ M ⟶ M} {c c' : C ⊗ M ⟶ M}
    (h₁ : Passes p c a) (h₂ : Passes q c a') (h₃ : Passes r c' a) (h₄ : Passes v c' a')
    (h : p = q ∧ r = v ∨ p = r ∧ q = v) : joined t a a' (𝟙 M) ≫ joined s c c' (𝟙 M) =
      joined s c c' (𝟙 M) ≫ joined t a a' (𝟙 M) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [comp_joined (whiskerLeft_joined_comp h₁ h₂), joined_comp (whiskerLeft_joined_comp h₃ h₄),
      Category.comp_id, Category.id_comp]
  · rw [comp_joined (whiskerLeft_joined_comp h₁.symm h₃.symm),
      joined_comp (whiskerLeft_joined_comp h₂.symm h₄.symm), Category.comp_id, Category.id_comp]

/-- Two strands from the left to objects of two rows pass each other: `p` says whether the strand of
`A` ends left of that of `C` in the same row. -/
def RowPasses {M : Bool → B} (behind p : Bool) :
    ∀ {b b' : Bool}, (C ⊗ M b' ⟶ M b') → (A ⊗ M b ⟶ M b) → Prop
  | false, false, c, a => Passes (p ^^ behind) c a
  | true, true, c, a => Passes (p ^^ behind) c a
  | false, true, _, _ => p = false
  | true, false, _, _ => p = false

variable (k : Type*) [CommRing k] [Preadditive B] [Linear k B] [MonoidalPreadditive B]
  [MonoidalLinear k B] {n : Bool → ℕ} {X : ∀ b, Fin (n b) → B} [FrobeniusObj A]

/-- Strands along two pieces of walls that do not cross can be joined in any order. -/
theorem commute_alongPiece [FrobeniusObj C] {behind behind' b c b' c' : Bool} {i : Fin (n b)}
    {j : Fin (n c)} {i' : Fin (n b')} {j' : Fin (n c')} {a : A ⊗ X b i ⟶ X b i}
    {a' : A ⊗ X c j ⟶ X c j} {e : C ⊗ X b' i' ⟶ X b' i'} {e' : C ⊗ X c' j' ⟶ X c' j'}
    {p q r v : Bool}
    (h₁ : RowPasses (M := fun b => orderedTensor (X b)) behind p (passAlong behind' (X b') i' e)
      (passAlong behind (X b) i a))
    (h₂ : RowPasses (M := fun b => orderedTensor (X b)) behind q (passAlong behind' (X b') i' e)
      (passAlong behind (X c) j a'))
    (h₃ : RowPasses (M := fun b => orderedTensor (X b)) behind r (passAlong behind' (X c') j' e')
      (passAlong behind (X b) i a))
    (h₄ : RowPasses (M := fun b => orderedTensor (X b)) behind v (passAlong behind' (X c') j' e')
      (passAlong behind (X c) j a'))
    (h : p = q ↔ r = v) (h' : b = c → p = q ∧ r = v ∨ p = r ∧ q = v) :
    Commute (alongPiece k behind b c i j a a') (alongPiece k behind' b' c' i' j' e e') := by
  have harc {A M : B} [FrobeniusObj A] (a a' : A ⊗ M ⟶ M) :
      arc a a' = joined (η[A] ≫ Δ[A]) a a' (𝟙 M) := by simp [arc, joined]
  have hg {A C M : B} [FrobeniusObj A] {σ : Bool} {c : C ⊗ M ⟶ M} {a a' : A ⊗ M ⟶ M}
      (h : Passes σ c a) (h' : Passes σ c a') : C ◁ arc a a' ≫ c = c ≫ arc a a' := by
    rw [harc]
    exact whiskerLeft_joined_comp h h'
  replace h := (by decide : ∀ p q r v : Bool, (p = q ↔ r = v) → (p ^^ q) = (r ^^ v)) p q r v h
  rcases b <;> rcases c <;> rcases b' <;> rcases c' <;> refine LinearMap.ext fun f => ?_ <;>
    simp only [RowPasses] at h₁ h₂ h₃ h₄ <;> subst_vars <;> simp at h h' <;> try subst h
  · change arc _ _ ≫ arc _ _ ≫ f = arc _ _ ≫ arc _ _ ≫ f
    rw [harc, harc, ← Category.assoc, joined_comp_joined h₁ h₂ h₃ h₄ (by simpa using h'),
      Category.assoc]
  · exact comp_joined (hg h₁ h₂) _ _
  · exact comp_joined (hg h₃ h₄) _ _
  · exact (Category.assoc _ _ _).symm
  · exact (comp_joined (hg h₁.symm h₃.symm) _ _).symm
  · exact (joined_joined h₁ h₄ f).symm
  · exact (joined_joined h₃ h₂ f).symm
  · exact (joined_comp (hg h₂.symm h₄.symm) _ _).symm
  · exact (comp_joined (hg h₂.symm h₄.symm) _ _).symm
  · exact (joined_joined h₂ h₃ f).symm
  · exact (joined_joined h₄ h₁ f).symm
  · exact (joined_comp (hg h₁.symm h₃.symm) _ _).symm
  · exact Category.assoc _ _ _
  · exact joined_comp (hg h₃ h₄) _ _
  · exact joined_comp (hg h₁ h₂) _ _
  · change (f ≫ arc _ _) ≫ arc _ _ = (f ≫ arc _ _) ≫ arc _ _
    rw [harc, harc, Category.assoc, ← joined_comp_joined h₁ h₂ h₃ h₄ (by simpa using h'),
      Category.assoc]

variable {k} {θ : 𝟭 B ≅ 𝟭 B}

omit [MonoidalPreadditive B] [Preadditive B] [Linear k B] [MonoidalLinear k B] [FrobeniusObj A] in
/-- An algebra and its opposite act on an object by `l` and `r`.  After a turn of the second strand,
if needed, the actions commute in the given order, for one of the two braidings. -/
theorem exists_braiding {A : Mon B} {M : B} (hθ : IsTwist θ) (c : Bool) {σ : Bool}
    {l r R : A.X ⊗ M ⟶ M} (hr : IsAction (Mon.braidedOpposite A) r)
    (h : if c then Passes σ l r else Passes σ r l)
    (hR : R = (if σ then θ.hom.app A.X else 𝟙 A.X) ▷ _ ≫ r) :
    ∃ β : BraidedCategory B, IsAction (@Mon.braidedOpposite B _ _ β A) R ∧
      if c then @BraidCommute B _ _ β _ _ _ l R else @BraidCommute B _ _ β _ _ _ R l := by
  simp only [passes_iff] at h
  subst hR
  cases σ
  · have hR : 𝟙 A.X ▷ M ≫ r = r := by simp
    exact ⟨inferInstance, by simpa [hR] using hr, by simpa [hR] using h⟩
  · refine ⟨reverseBraiding B, isAction_turn hθ hr, ?_⟩
    cases c
    exacts [braidCommute_reverse (h.restrict _), braidCommute_reverse (h.restrict_left _)]

/-- For a Δ-separable Frobenius algebra a strand along a piece of a wall is the projection to the
morphisms for which a strand gives the same at both ends.  Here `p` says whether the piece runs to
the right from one place to another one in the same row. -/
theorem isProj_alongPiece (hθ : IsTwist θ) (hA : Δ[A] ≫ μ[A] = 𝟙 A) (behind p : Bool) {b c : Bool}
    {i : Fin (n b)} {j : Fin (n c)} {s s' : ℤˣ} (hs : s = if b then -1 else 1)
    (hs' : s' = if c then 1 else -1) {a : A ⊗ X b i ⟶ X b i} {a' : A ⊗ X c j ⟶ X c j}
    (ha : IsSignedAction ⟨A⟩ s a) (ha' : IsSignedAction ⟨A⟩ s' a')
    (h : RowPasses (M := fun b => orderedTensor (X b)) behind p (passAlong behind (X c) j a')
      (passAlong behind (X b) i a)) :
    let t := strandTurn θ behind s b c (!p).toNat p.toNat A ▷ _ ≫ a
    let t' := strandTurn θ behind s' c b p.toNat (!p).toNat A ▷ _ ≫ a'
    LinearMap.IsProj (LinearMap.eqLocus (strandMap k behind b i t) (strandMap k behind c j t'))
      (alongPiece k behind b c i j t t') := by
  intro t t'
  have hid {b : Bool} (i : Fin (n b)) (a : A ⊗ X b i ⟶ X b i) : 𝟙 A ▷ _ ≫ a = a := by simp
  have hR {q : Prop} [Decidable q] {b : Bool} (i : Fin (n b)) (a : A ⊗ X b i ⟶ X b i)
      (hq : q ↔ (p ^^ behind) = true) :
      passAlong behind (X b) i ((if q then θ.hom.app A else 𝟙 A) ▷ _ ≫ a) =
        (if p ^^ behind then θ.hom.app A else 𝟙 A) ▷ _ ≫ passAlong behind (X b) i a := by
    rw [passAlong_restrict, if_congr hq rfl rfl]
  subst hs hs'
  rcases b <;> rcases c
  · have ht : t = a := by
      simp only [t, strandTurn]
      rw [if_neg (fun h => absurd h.1 (by decide)), hid]
    have hL := isAction_passAlong behind (X false) i (ha.1 rfl)
    obtain ⟨β, h₁, h₂⟩ := exists_braiding (R := passAlong behind _ j t') hθ false
      (isAction_passAlong behind _ j (ha'.2 rfl)) h (hR j a' (by cases p <;> cases behind <;> simp))
    rw [← ht] at hL h₂
    exact ⟨fun f => (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f)
      (@comp_arc _ _ _ _ _ _ _ _ hL β h₁ h₂)).trans (Category.assoc _ _ _)),
      fun f hf => arc_comp_eq_self hL hA (LinearMap.mem_eqLocus.1 hf)⟩
  · have ht : t = a := by
      simp only [t, strandTurn]
      rw [if_neg (fun h => absurd h.1 (by decide)), hid]
    have ht' : t' = a' := by
      simp only [t', strandTurn]
      rw [if_neg (fun h => absurd h.1 (by decide)), hid]
    have h := isProj_betweenStrands (k := k) hA (isSignedAction_passAlong behind (X false) i ha)
      (isSignedAction_passAlong behind (X true) j ha')
    rw [← ht, ← ht'] at h
    exact ⟨fun f => (h.map_mem f).symm, fun f hf => h.map_id f hf.symm⟩
  · have ht : t = a := by
      simp only [t, strandTurn]
      rw [if_neg (fun h => absurd h.2.1 (by decide)), hid]
    have ht' : t' = a' := by
      simp only [t', strandTurn]
      rw [if_neg (fun h => absurd h.2.1 (by decide)), hid]
    have h := isProj_betweenStrands (k := k) hA (isSignedAction_passAlong behind (X false) j ha')
      (isSignedAction_passAlong behind (X true) i ha)
    rw [← ht, ← ht'] at h
    exact ⟨h.map_mem, h.map_id⟩
  · have ht : t' = a' := by
      simp only [t', strandTurn]
      rw [if_neg (fun h => absurd h.1 (by decide)), hid]
    have hL := isAction_passAlong behind (X true) j (ha'.1 rfl)
    obtain ⟨β, h₁, h₂⟩ := exists_braiding (R := passAlong behind _ i t) hθ true
      (isAction_passAlong behind _ i (ha.2 rfl)) h (hR i a (by cases p <;> cases behind <;> simp))
    rw [← ht] at hL h₂
    have hw (f : orderedTensor (X false) ⟶ orderedTensor (X true))
        (q : A ⊗ orderedTensor (X true) ⟶ orderedTensor (X true)) (g : orderedTensor (X true) ⟶ _) :
        A ◁ (f ≫ g) ≫ q = A ◁ f ≫ A ◁ g ≫ q := by simp
    exact ⟨fun f => ((hw f _ _).trans (congrArg (A ◁ f ≫ ·)
      (@whiskerLeft_arc_comp _ _ _ _ _ _ _ _ hL β h₁ h₂).symm)).trans (hw f _ _).symm,
      fun f hf => comp_arc_eq_self hL hA (LinearMap.mem_eqLocus.1 hf).symm⟩

end FurtherNotions.RTDefect

end
