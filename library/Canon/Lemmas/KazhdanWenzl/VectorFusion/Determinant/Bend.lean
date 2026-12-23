/-
A morphism out of the unit object that no tangle closes.
-/
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Determinant.Count

/-!
# A morphism that no tangle closes

An endomorphism of `X ^ a` orthogonal to the tangles, for the closing of the strands on the right,
becomes a morphism `𝟙 ⟶ X ^ (2 a)` that no tangle closes when its strands are turned up.

* `TubaWenzl.closing`: all strands closed on the right.
* `TubaWenzl.Tower.IsPowerTower.exists_mem_orth`: two independent endomorphisms with the same
  character give such a morphism.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory KazhdanWenzl TensorCat Module

namespace TubaWenzl

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {X : C} (p : ExactPairing X X)

variable (k) in
/-- All strands of a square morphism closed on the right. -/
def closing : ∀ a : ℕ, (lpow X a ⟶ lpow X a) →ₗ[k] (𝟙_ C ⟶ 𝟙_ C)
  | 0 => LinearMap.id
  | a + 1 => closing a ∘ₗ
    { toFun := fun h => lastCup p a ≫ h ▷ X ≫ lastCap p a
      map_add' := fun h h' => by
        rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]
      map_smul' := fun c h => by
        rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]
        rfl }

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A strand turned up and down again. -/
theorem lastCup_comp_whiskerRight_lastCap {a b : ℕ} (h : lpow X (a + 1) ⟶ lpow X b) :
    (lastCup p a ≫ h ▷ X) ▷ X ≫ lastCap p b = h := by
  rw [comp_whiskerRight, Category.assoc, ← lastCap_comp, ← Category.assoc]
  erw [lastCup_whiskerRight_lastCap]
  exact Category.id_comp h

/-- Closing all strands after one has been turned up. -/
theorem closing_lastCup_comp {a b : ℕ} (h : lpow X (a + 1) ⟶ lpow X b)
    (y : lpow X (b + 1) ⟶ lpow X a) :
    closing k p a ((lastCup p a ≫ h ▷ X) ≫ y) =
      closing k p (a + 1) (h ≫ lastCup p b ≫ y ▷ X) := by
  refine congrArg (closing k p a) ?_
  change _ = lastCup p a ≫ (h ≫ lastCup p b ≫ y ▷ X) ▷ X ≫ lastCap p a
  simp only [comp_whiskerRight, Category.assoc]
  rw [← lastCap_comp, ← Category.assoc (lastCup p b ▷ X), lastCup_whiskerRight_lastCap]
  exact congrArg (lastCup p a ≫ h ▷ X ≫ ·) (Category.id_comp y).symm

namespace Tower.IsPowerTower

variable {p} [BraidedCategory C] {P : Param k} {γ : k} {T : Tower P fun n => End (lpow X n)}

/-- A morphism orthogonal to all tangles for the closing becomes a morphism out of the unit object
that no tangle closes. -/
theorem exists_mem_orth_of_closing (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0) {c : k} {m : ℕ} :
    ∀ (a b : ℕ), 2 ≤ b → b + a = m → ∀ h : lpow X a ⟶ lpow X b, h ≠ 0 →
      h ≫ (T.gAt b 0 : End (lpow X b)) = c • h →
      (∀ y : lpow X b ⟶ lpow X a, IsPadded T p y → closing k p a (h ≫ y) = 0) →
      ∃ f : 𝟙_ C ⟶ lpow X m, f ≠ 0 ∧ f ∈ orth T p m ∧
        f ≫ (T.gAt m 0 : End (lpow X m)) = c • f := by
  intro a
  induction a with
  | zero =>
    rintro b - rfl h h0 hg hc
    exact ⟨h, h0, fun y hy => hc y hy, hg⟩
  | succ a ih =>
    intro b hb hm h h0 hg hc
    refine ih (b + 1) (by omega) (by omega) (lastCup p a ≫ h ▷ X) (fun h1 => h0 ?_) ?_
      fun y hy => ?_
    · rw [← lastCup_comp_whiskerRight_lastCap p h, h1, MonoidalPreadditive.zero_whiskerRight,
        zero_comp]
    · rw [T.coe_gAt_succ hb, hT.incl_eq, Category.assoc]
      erw [← comp_whiskerRight]
      rw [hg, MonoidalLinear.smul_whiskerRight, Linear.comp_smul]
    · rw [closing_lastCup_comp]
      exact hc _ (hT.isPadded_comp hγ (hT.isPadded_lastCup hγ b) (hT.isPadded_whiskerRight hγ hy))

/-- **The determinant.** Two independent endomorphisms of a power with the same character give a
morphism out of the unit object that no tangle closes. -/
theorem exists_mem_orth (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0)
    (hk : ∀ t : 𝟙_ C ⟶ 𝟙_ C, ∃ s : k, t = s • 𝟙 _) {m : ℕ} (hm : 2 ≤ m)
    {h₁ h₂ : lpow X m ⟶ lpow X m} (hli : ∀ a b : k, a • h₁ + b • h₂ = 0 → a = 0 ∧ b = 0)
    (hχ : ∀ x, ∃ c : k, h₁ ≫ T.genHom m x = c • h₁ ∧ h₂ ≫ T.genHom m x = c • h₂) {c : k}
    (hg : h₁ ≫ (T.gAt m 0 : End (lpow X m)) = c • h₁)
    (hg' : h₂ ≫ (T.gAt m 0 : End (lpow X m)) = c • h₂) :
    ∃ f : 𝟙_ C ⟶ lpow X (m + m), f ≠ 0 ∧ f ∈ orth T p (m + m) ∧
      f ≫ (T.gAt (m + m) 0 : End (lpow X (m + m))) = c • f := by
  obtain ⟨s₁, hs₁⟩ := hk (closing k p m h₁)
  obtain ⟨s₂, hs₂⟩ := hk (closing k p m h₂)
  obtain ⟨a, b, hab, h0⟩ : ∃ a b : k, (a ≠ 0 ∨ b ≠ 0) ∧ a * s₁ + b * s₂ = 0 := by
    by_cases h : s₁ = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by rw [h]; ring⟩
    · exact ⟨s₂, -s₁, Or.inr (neg_ne_zero.2 h), by ring⟩
  have hc : closing k p m (a • h₁ + b • h₂) = 0 := by
    rw [map_add, map_smul, map_smul, hs₁, hs₂, smul_smul, smul_smul, ← add_smul, h0, zero_smul]
  refine hT.exists_mem_orth_of_closing hγ m m hm rfl (a • h₁ + b • h₂)
    (fun h => hab.elim (absurd (hli a b h).1) (absurd (hli a b h).2)) ?_ fun y hy => ?_
  · rw [Preadditive.add_comp, Linear.smul_comp, Linear.smul_comp, hg, hg', smul_add, smul_comm a,
      smul_comm b]
  · obtain ⟨x, hx⟩ := hT.mem_range_of_isPadded hγ hy
    obtain ⟨t, ht, ht'⟩ := hχ x
    have hx' : T.genHom m x = y := hx
    rw [← hx', Preadditive.add_comp, Linear.smul_comp, Linear.smul_comp, ht, ht', smul_comm a,
      smul_comm b, ← smul_add, map_smul, hc, smul_zero]

end Tower.IsPowerTower

end TubaWenzl
