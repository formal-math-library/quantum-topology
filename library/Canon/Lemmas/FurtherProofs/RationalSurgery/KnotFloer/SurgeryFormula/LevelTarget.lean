/-
The target of the second map of a level: class maps on the labels and a square to them.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.LevelAssembly

/-!
# The target of a level

What the comparisons of a level ask of the end of the bridge and the seam: a complex on the labels
with class maps to the complex of the knot, bijective on hat homology of the hooks, their two
parts up to the flip, and a square from the second map of the twisted triangle to the split of
these counts, with one degree on each label and on each copy.  With the twisted triangle of all
classes they give the comparisons of every residue.

## Main definitions

* `KnotFloer.SurgeryFormula.LevelTarget`: the target.

## Main results

* `KnotFloer.SurgeryFormula.LevelTarget.exists_residueComparisons`: the comparisons.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels
  FurtherProofs.RationalSurgery.FloerAnalysis.GradedTower

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
@[reducible] private def FU : Type := MvPolynomial (Fin 1) (ZMod 2)

/-- *A target below `n`, seen below `n'`*: labels in `P` periods of `k + step` from `P * a` with
their class maps, split into the copies of the label from `P * M` on and of the label moved by
`P * step` below `P * N'`, and the square from the second map `f₂` to them. -/
structure LevelTarget {G : Type} {C : KnotComplex G} (hC : HasFlipEquivalence C) (s : ℤ → ℤ)
    (n n' P k : ℕ) (step a M N' : ℤ) {X₂ XQ : Type} (b₂ : X₂ → X₂ → ℤ → ZMod 2)
    (bQ : XQ → XQ → ℤ → ZMod 2) (f₂ : X₂ → XQ → ℤ → ZMod 2) (lab₂ : X₂ → ℤ)
    (copy : XQ → ZMod (P * k)) (M₂ : X₂ → ℤ) (MQ : XQ → ℤ) where
  /-- The generators of the labels. -/
  X : Type
  /-- The generators of one copy. -/
  G₀ : Type
  [finiteX : Finite X]
  [finiteG₀ : Finite G₀]
  /-- The differential of a copy. -/
  c₀ : G₀ → G₀ → ℤ → ZMod 2
  /-- The differential of the labels. -/
  b : X → X → ℤ → ZMod 2
  /-- The label. -/
  lab : X → ℤ
  /-- The counts into the copy of the label. -/
  ev : X → G₀ → ℤ → ZMod 2
  /-- The counts into the copy of the label moved by the step. -/
  eh : X → G₀ → ℤ → ZMod 2
  /-- The map of the middle complexes. -/
  gm : X₂ → X → ℤ → ZMod 2
  /-- The map of the labelled complexes. -/
  km : XQ → G₀ × ZMod (P * k) → ℤ → ZMod 2
  /-- The homotopy of the square. -/
  Hs : X₂ → G₀ × ZMod (P * k) → ℤ → ZMod 2
  /-- The generators of a copy are those of the knot. -/
  e₀ : G₀ ≃ G
  /-- The degree of the class maps. -/
  gr : X → ℤ
  /-- The class maps. -/
  Ψ : ∀ t, ({x // lab x = t} →₀ FU) →ₗ[FU] (G →₀ FU)
  /-- The differentials of the classes. -/
  δ : ∀ t, ({x // lab x = t} →₀ FU) →ₗ[FU] ({x // lab x = t} →₀ FU)
  /-- The class of the sphere in the column. -/
  cl : (bComplex C).Chain
  /-- The class of the sphere in the row. -/
  cl' : (bComplex' C).Chain
  /-- The shift of the middle map on a label. -/
  σ₂ : ℤ → ℤ
  /-- The shift of the map of the copies on a name. -/
  σQ : ZMod (P * k) → ℤ
  square : IsNaturalitySquare {j : ℤ | j < (n : ℤ)} b₂ bQ f₂ b (copiesCoeff c₀ (P * k))
    (splitCoeff lab ev eh (P * k) (P * step)) gm km Hs
  gm_bijective : IsHatBijective b₂ b gm
  km_bijective : IsHatBijective bQ (copiesCoeff c₀ (P * k)) km
  coeff₀ : ∀ x y (j : ℕ), c₀ x y j = (C.differential (single (e₀ x) 1) (e₀ y)).coeff (single 0 j)
  graded : IsGradedBy b gr
  keeps : ∀ x y j, b x y j ≠ 0 → lab x = lab y
  lab_mem : ∀ x, lab x ∈ Set.Ico ((P : ℤ) * a) (P * (a + (k + step)))
  level_le : ∀ t ∈ Set.Ico ((P : ℤ) * a) (P * (a + (k + step))),
    HasLevelLE (Ψ t) C.alexander (s t)
  coeff : ∀ t ∈ Set.Ico ((P : ℤ) * a) (P * (a + (k + step))),
    ∀ (x y : {x // lab x = t}) (j : ℕ), b x y j = (δ t (single x 1) y).coeff (single 0 j)
  chain : ∀ t ∈ Set.Ico ((P : ℤ) * a) (P * (a + (k + step))),
    Ψ t ∘ₗ δ t = C.differential ∘ₗ Ψ t
  hook : ∀ t ∈ Set.Ico ((P : ℤ) * a) (P * (a + (k + step))),
    (P : ℤ) * N' ≤ t → Function.Bijective (hookPart (Ψ t) C.alexander (s t))
  hook_homology : ∀ t (ht : t ∈ Set.Ico ((P : ℤ) * a) (P * (a + (k + step)))), t < P * N' →
    Function.Bijective (homologyMap (hookPart (Ψ t) C.alexander (s t))
      (hookPart_comm (level_le t ht) (chain t ht)))
  degree : ∀ t ∈ Set.Ico ((P : ℤ) * a) (P * (a + (k + step))), ∀ (x : {x // lab x = t}) v,
    ∀ μ ∈ (Ψ t (single x 1) v).support, C.maslov v - 2 * (μ 0 : ℤ) = gr x
  ev_eq : ∀ x y, ∀ j < (n : ℤ),
    ev x y j = if (P : ℤ) * M ≤ lab x then classCounts Ψ e₀ (fun _ _ => 0) x y j else 0
  neg_v : ∀ x y j, j < 0 → ev x y j = 0
  neg_h : ∀ x y j, j < 0 → eh x y j = 0
  eh_zero : ∀ x, (P : ℤ) * N' ≤ lab x → ∀ y, ∀ j < (n : ℤ), eh x y j = 0
  flip : ∀ t ∈ Set.Ico ((P : ℤ) * a) (P * (a + (k + step))), t < P * N' →
    ∃ H : ({x // lab x = t} × plusLevels →₀ ZMod 2) →ₗ[ZMod 2] (bComplex C).Chain,
      (∀ u, H (lowerLevel (ZMod 2) _ plusLevels u) = (bComplex C).U (H u)) ∧
      IsHomogeneous (levelDegree fun x : {x // lab x = t} => gr x) (bComplex C).grading
        (1 - 2 * s t) H ∧
      ∀ u, (flipEquivalence C hC).1 (copyModel e₀ (fun v => -C.alexander v)
          (mem_bRegion'_iff C.alexander)
            (levelMap (coeffCounts (Ψ t) e₀ fun v => C.alexander v - s t) plusLevels u)) +
          copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander)
            (levelMap (fun x : {x // lab x = t} => eh x) plusLevels u) =
        H (levelDifferential (fun x y : {x // lab x = t} => b x y) plusLevels u) +
          (bComplex C).differential (H u)
  eh_degree : ∀ x y, ∀ j < (n' : ℤ), eh x y j ≠ 0 →
    C.maslov (e₀ y) = gr x + 2 * j - 2 * s (lab x)
  sphere : (columnTower C).IsSphereClass cl
  sphere' : (rowTower C).IsSphereClass cl'
  gm_label : ∀ x y j, gm x y j ≠ 0 → lab y = lab₂ x
  gm_degree : ∀ x y j, gm x y j ≠ 0 → gr y = M₂ x + σ₂ (lab₂ x) + 2 * j
  km_degree : ∀ q p j, km q p j ≠ 0 →
    p.2 = copy q ∧ C.maslov (e₀ p.1) = MQ q + σQ (copy q) + 2 * j

namespace LevelTarget

variable {G : Type} [Finite G] {C : KnotComplex G} {hC : HasFlipEquivalence C} {s : ℤ → ℤ}
  {n n' P k : ℕ} [NeZero P] [NeZero k] {step a M N' : ℤ} {X₂ XQ : Type} [Finite X₂] [Finite XQ]
  {b₂ : X₂ → X₂ → ℤ → ZMod 2} {bQ : XQ → XQ → ℤ → ZMod 2} {f₂ : X₂ → XQ → ℤ → ZMod 2}
  {lab₂ : X₂ → ℤ} {copy : XQ → ZMod (P * k)} {M₂ : X₂ → ℤ} {MQ : XQ → ℤ}
  (τ : LevelTarget hC s n n' P k step a M N' b₂ bQ f₂ lab₂ copy M₂ MQ)

include τ

/-- **The comparisons of every residue from a target.** -/
theorem exists_residueComparisons (hn' : 0 < n') (hnn : n' ≤ n)
    (hstep : step = 1 ∨ step = -1) {G₁ Ω : Type} [Finite G₁] [LinearOrder Ω]
    {c₁ : G₁ → G₁ → ℤ → ZMod 2} {g : G₁ ⊕ XQ ≃ X₂} {f₁ : G₁ → X₂ → ℤ → ZMod 2}
    {Hn : G₁ → XQ → ℤ → ZMod 2} {A : X₂ → Ω}
    (T : IsTwistedTriangle {j : ℤ | j < (n : ℤ)} g c₁ b₂ bQ f₁ f₂ Hn A) {cls₁ : G₁ → ZMod P}
    (hg₁ : ∀ x, (lab₂ (g (Sum.inl x)) : ZMod P) = cls₁ x)
    (hgQ : ∀ q, (lab₂ (g (Sum.inr q)) : ZMod P) = ZMod.cast (copy q))
    (hk₁ : ∀ x y j, c₁ x y j ≠ 0 → cls₁ y = cls₁ x)
    (hkf₁ : ∀ x y j, f₁ x y j ≠ 0 → (lab₂ y : ZMod P) = cls₁ x)
    (hb₂ : IsGradedBy b₂ M₂) (hbQ : IsGradedBy bQ MQ)
    (hkeep : ∀ x y j, b₂ x y j ≠ 0 → lab₂ x = lab₂ y)
    (hkeepQ : ∀ p q j, bQ p q j ≠ 0 → copy p = copy q)
    (hMa : a + 1 ≤ M) (hMN : M ≤ N') (hNa : N' + 1 ≤ a + k) (hNk : N' + 1 ≤ M + k)
    (hpart : ∀ l t, ∃ e, ∀ x q, ∀ j < (n : ℤ), f₂ x q j ≠ 0 → lab₂ x = l → copy q = t →
      MQ q = M₂ x + 2 * j + e)
    (hmeet : ∀ x q, ∀ j < (n' : ℤ), f₂ x q j ≠ 0 →
      lab₂ x ∈ Set.Ico ((P : ℤ) * a) (P * (a + (k + step))) ∧
      (copy q = (lab₂ x : ZMod (P * k)) ∧ (P : ℤ) * M ≤ lab₂ x ∧
          (∀ v, C.alexander v - s (lab₂ x) < n) ∨
        copy q = ((lab₂ x + P * step : ℤ) : ZMod (P * k)) ∧ lab₂ x < P * N' ∧
          ∀ v, s (lab₂ x) - C.alexander v < n)) :
    ∃ (f₂' : X₂ → XQ → ℤ → ZMod 2) (gr₀ : X₂ ⊕ XQ → ℤ) (ρ : ℤ → ℤ) (ρQ : ZMod (P * k) → ℤ),
      IsGradedBy (coneCoeff b₂ bQ f₂') gr₀ ∧ (∀ x, gr₀ (Sum.inl x) = M₂ x + ρ (lab₂ x)) ∧
      (∀ t ∈ Set.Ico ((P : ℤ) * a) (P * (a + (k + step))), ∀ (u : ZMod (P * k)) (e : ℤ),
        (∀ x q, ∀ j < (n : ℤ), f₂ x q j ≠ 0 → lab₂ x = t → copy q = u →
          MQ q = M₂ x + 2 * j + e) →
        (u = (t : ZMod (P * k)) ∧ (P : ℤ) * M ≤ t ∧ (∀ v, C.alexander v - s t < n) ∨
          u = ((t + P * step : ℤ) : ZMod (P * k)) ∧ t < P * N' ∧
            ∀ v, s t - C.alexander v < n) →
        e + ρQ u = ρ t - 1) ∧
      ∀ i : ℤ, 0 ≤ i → i < P → ∀ (s' sh : ℤ → ℤ), (∀ l, s' l = s (i + P * l)) →
        IsWindow C s' step M N' → (∀ l, sh (l + step) = sh l + 2 * s' l) →
        ∀ (S₁ : Set G₁) (M₁ : G₁ → ℤ) (d : ℤ), (∀ x, x ∈ S₁ ↔ cls₁ x = (i : ZMod P)) →
          (∀ x ∈ S₁, gr₀ (Sum.inl (g (Sum.inl x))) = M₁ x + d) →
          Nonempty (SurgeryComparisonData hC s' step sh (fun x y : S₁ => c₁ x y)
            (fun x : S₁ => M₁ x) n') := by
  have := τ.finiteX
  have := τ.finiteG₀
  obtain ⟨f₂', gr₀, -, hgr, ⟨ρ, ρQ, hl, -, hseen⟩, h⟩ :=
    KnotFloer.SurgeryFormula.exists_residueComparisons hn' hnn hstep T hg₁ hgQ hk₁ hkf₁ hb₂ hbQ
      hkeep hkeepQ τ.square τ.gm_bijective τ.km_bijective τ.e₀ τ.coeff₀ τ.graded τ.keeps τ.lab_mem
      hMa hMN hNa hNk τ.level_le τ.coeff τ.chain τ.hook τ.hook_homology τ.degree τ.ev_eq τ.neg_v
      τ.neg_h τ.eh_zero τ.flip τ.eh_degree τ.sphere τ.sphere' τ.gm_label τ.gm_degree τ.km_degree
      hpart hmeet
  exact ⟨f₂', gr₀, ρ, ρQ, hgr, hl, hseen, h⟩

end LevelTarget

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
