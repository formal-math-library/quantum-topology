/-
The pieces of the surgery formulas from one bundle of comparisons for each class and level.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.DiagramCriterion
import Canon.Lemmas.KnotFloer.SurgeryFormula.SquareComparison

/-!
# From comparisons to the pieces of the surgery formulas

For one `Spin^c` class of a surgery diagram and a level `n`, the bundle `SurgeryComparisonData`
holds what the geometry gives: the twisted triangle below `n`, the square to the counts read at
the first basepoint of the knot, the comparisons with `A⁺` and `B⁺` on a window and the far
labels.  When a class has one for arbitrarily large `n`, its homology is that of the cone; for the
integer formula with coefficient `p` the labels are `s k = i + p * k`, for `p / q` they are
`s k = ⌊(i + p * k) / q⌋`, and in both the direction `σ` is the sign of `p`.  The leading degrees
come from `lead_degree_eq`.

## Main definitions

* `KnotFloer.SurgeryFormula.SurgeryComparisonData`: the bundle at a level.
* `KnotFloer.SurgeryFormula.HasComparisons`: a class with bundles at arbitrarily large levels.

## Main results

* `KnotFloer.SurgeryFormula.HasComparisons.exists_piece`: the piece of a class.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.ConeTails FloerAnalysis.FlavourLevels
  FloerAnalysis.GradedTower
open scoped Manifold ContDiff DirectSum Polynomial

namespace KnotFloer.SurgeryFormula

/-- The comparisons at the level `n` between the counts `c₁` of a class of the surgery, graded by
`M₁`, and the cone with labels `s`, step `step` and shifts `sh`. -/
structure SurgeryComparisonData {G : Type} {C : KnotComplex G} (hC : HasFlipEquivalence C)
    (s : ℤ → ℤ) (step : ℤ) (sh : ℤ → ℤ) {G₁ : Type} (c₁ : G₁ → G₁ → ℤ → ZMod 2) (M₁ : G₁ → ℤ)
    (n : ℕ) where
  /-- The middle generators read at the basepoint of the surgery. -/
  X₂ : Type
  /-- The labelled generators read there. -/
  XQ : Type
  /-- The middle generators read at the first basepoint of the knot. -/
  G₂ : Type
  /-- The generators of one copy read there. -/
  G₀ : Type
  /-- The weights. -/
  W : Type
  [finite₂ : Finite X₂]
  [finiteQ : Finite XQ]
  [finiteG₂ : Finite G₂]
  [finiteG₀ : Finite G₀]
  [orderW : LinearOrder W]
  /-- The number of copies. -/
  m : ℕ
  [neZero : NeZero m]
  /-- The matching of the middle generators. -/
  g : G₁ ⊕ XQ ≃ X₂
  /-- The differential of the middle diagram. -/
  b₂ : X₂ → X₂ → ℤ → ZMod 2
  /-- The labelled differential. -/
  bQ : XQ → XQ → ℤ → ZMod 2
  /-- The first map. -/
  f₁ : G₁ → X₂ → ℤ → ZMod 2
  /-- The second map. -/
  f₂ : X₂ → XQ → ℤ → ZMod 2
  /-- The null homotopy. -/
  Hn : G₁ → XQ → ℤ → ZMod 2
  /-- The weight of a middle generator. -/
  A : X₂ → W
  triangle : IsTwistedTriangle {j : ℤ | j < (n : ℤ)} g c₁ b₂ bQ f₁ f₂ Hn A
  /-- The degrees of the cone at the basepoint of the surgery. -/
  gr₀ : X₂ ⊕ XQ → ℤ
  graded₀ : IsGradedBy (coneCoeff b₂ bQ f₂) gr₀
  /-- The degree of the leading parts. -/
  d : ℤ
  lead : ∀ x, gr₀ (Sum.inl (g (Sum.inl x))) = M₁ x + d
  /-- The differential of a copy. -/
  c₀ : G₀ → G₀ → ℤ → ZMod 2
  /-- The differential of the labels. -/
  c₂ : G₂ → G₂ → ℤ → ZMod 2
  /-- The label. -/
  lab : G₂ → ℤ
  /-- The map to the copy of the same label. -/
  fv : G₂ → G₀ → ℤ → ZMod 2
  /-- The map to the copy of the label moved by the step. -/
  fh : G₂ → G₀ → ℤ → ZMod 2
  /-- The map of the middle complexes. -/
  gm : X₂ → G₂ → ℤ → ZMod 2
  /-- The map of the labelled complexes. -/
  km : XQ → G₀ × ZMod m → ℤ → ZMod 2
  /-- The homotopy of the square. -/
  Hs : X₂ → G₀ × ZMod m → ℤ → ZMod 2
  square : IsNaturalitySquare {j : ℤ | j < (n : ℤ)} b₂ bQ f₂ c₂ (copiesCoeff c₀ m)
    (splitCoeff lab fv fh m step) gm km Hs
  gm_bijective : IsHatBijective b₂ c₂ gm
  km_bijective : IsHatBijective bQ (copiesCoeff c₀ m) km
  /-- The degrees of the cone at the first basepoint of the knot. -/
  gr' : G₂ ⊕ G₀ × ZMod m → ℤ
  graded' : IsGradedBy (coneCoeff c₂ (copiesCoeff c₀ m) (splitCoeff lab fv fh m step)) gr'
  /-- The degree of the square. -/
  d' : ℤ
  square_degree : ∀ p q j, squareCoeff gm km Hs p q j ≠ 0 → gr' q = gr₀ p + 2 * j + d'
  /-- The first label. -/
  a : ℤ
  lab_mem : ∀ x, lab x ∈ Set.Ico a (a + (m + step))
  sq_label : ∀ k ∈ Set.Ico a (a + (m + step)), ∀ v,
    levelDifferential (fun x y : {x // lab x = k} => c₂ x y) Flavour.plus.levels
      (levelDifferential (fun x y : {x // lab x = k} => c₂ x y) Flavour.plus.levels v) = 0
  sq_copy : ∀ v, levelDifferential c₀ Flavour.plus.levels
    (levelDifferential c₀ Flavour.plus.levels v) = 0
  keeps_label : ∀ x y k, c₂ x y k ≠ 0 → lab x = lab y
  neg_v : ∀ x y k, k < 0 → fv x y k = 0
  neg_h : ∀ x y k, k < 0 → fh x y k = 0
  /-- The start of the window. -/
  M : ℤ
  /-- The end of the window. -/
  N' : ℤ
  isWindow : IsWindow C s step M N'
  le_start : a ≤ M
  end_le : N' ≤ a + (m + step)
  end_le_step : N' ≤ M + step + m
  end_le_copies : N' ≤ M + m
  v_zero : ∀ x, lab x < M → ∀ y, ∀ j < (n : ℤ), fv x y j = 0
  h_zero : ∀ x, N' ≤ lab x → ∀ y, ∀ j < (n : ℤ), fh x y j = 0
  h_far : ∀ k ∈ Set.Ico a M,
    IsPlusQuasiIso (fun x y : {x // lab x = k} => c₂ x y) c₀ fun x => fh x.1
  v_far : ∀ k ∈ Set.Ico N' (a + (m + step)),
    IsPlusQuasiIso (fun x y : {x // lab x = k} => c₂ x y) c₀ fun x => fv x.1
  /-- The degree of the comparisons. -/
  c : ℤ
  /-- The large surgery maps, isomorphisms on the window. -/
  Φ : ∀ k, ({x // lab x = k} × Flavour.plus.levels →₀ ZMod 2) →ₗ[ZMod 2] (aComplex C (s k)).Chain
  /-- The isomorphism of a copy with `B⁺`. -/
  Φ₀ : (G₀ × Flavour.plus.levels →₀ ZMod 2) ≃ₗ[ZMod 2] (bComplex C).Chain
  /-- The homotopies for `v`. -/
  Kv : ∀ k, ({x // lab x = k} × Flavour.plus.levels →₀ ZMod 2) →ₗ[ZMod 2] (bComplex C).Chain
  /-- The homotopies for `h`. -/
  Kh : ∀ k, ({x // lab x = k} × Flavour.plus.levels →₀ ZMod 2) →ₗ[ZMod 2] (bComplex C).Chain
  comparison : IsPlusComparison hC sh c₀ c₂ lab fv fh step gr' c M N' Φ Φ₀ Kv Kh

namespace SurgeryComparisonData

variable {G : Type} {C : KnotComplex G} {hC : HasFlipEquivalence C} {s : ℤ → ℤ} {step : ℤ}
  {sh : ℤ → ℤ} {G₁ : Type} [Finite G₁] {c₁ : G₁ → G₁ → ℤ → ZMod 2} {M₁ : G₁ → ℤ} {n : ℕ}

/-- The bundle gives the kernel form at its level. -/
theorem exists_window_equiv (E : SurgeryComparisonData hC s step sh c₁ M₁ n)
    (H₁ : IsGradedBy c₁ M₁)
    (hsq₁ : ∀ v, levelDifferential c₁ Flavour.plus.levels
      (levelDifferential c₁ Flavour.plus.levels v) = 0)
    (hn : 0 < n) (hsh : ∀ k, sh (k + step) = sh k + 2 * s k) :
    ∃ M N, IsWindow C s step M N ∧
      ∃ PW : IsPlusComplex (windowEnd (coneU C s) (window C s step M N))
          (windowEnd (coneDifferential C hC s step) (window C s step M N))
          (fun x : window C s step M N => shiftGrading C s sh x),
        HasRelativelyGradedEquiv (R := ZMod 2)
          (deltaPiece (isPlusComplex_levels H₁ hsq₁).commute (levelDegree M₁) n)
          (deltaPiece PW.commute (fun x : window C s step M N => shiftGrading C s sh x) n) := by
  have := E.finite₂
  have := E.finiteQ
  have := E.finiteG₂
  have := E.finiteG₀
  let _ := E.orderW
  have := E.neZero
  exact ⟨E.M, E.N', E.isWindow, exists_window_equiv_of_square H₁ hsq₁ hn E.triangle E.graded₀
    E.lead E.square E.gm_bijective E.km_bijective E.square_degree E.graded' E.lab_mem E.sq_label
    E.sq_copy E.keeps_label E.neg_v E.neg_h hsh E.isWindow E.le_start E.end_le E.end_le_step
    E.end_le_copies E.v_zero E.h_zero E.h_far E.v_far E.comparison⟩

end SurgeryComparisonData

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- *A class with comparisons*: its grading has no indeterminacy, its counts square to zero and
for arbitrarily large levels there are the comparisons with the cone with the labels `s k` read in
the direction `σ` of the sign of the coefficient. -/
def HasComparisons {G : Type} {C : KnotComplex G} (hC : HasFlipEquivalence C) (s : ℤ → ℤ) (σ : ℤ)
    (D : AnalyticDiagram o) (J : D.StructurePath) (S : Set D.Generator) : Prop :=
  D.gradingIndeterminacy S = 0 ∧
    (∀ v, levelDifferential (fun x y : S => levelCount SymmetricProductSpace.mk
        (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct)
        (y.1 : D.SymProduct)) Flavour.plus.levels
      (levelDifferential (fun x y : S => levelCount SymmetricProductSpace.mk
        (Set.range ∘ D.lower) (Set.range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct)
        (y.1 : D.SymProduct)) Flavour.plus.levels v) = 0) ∧
    ∃ M₁ : {M : D.Generator → ℤ // D.IsRelativeGrading S M}, ∀ N₁ : ℕ, ∃ n ≥ N₁,
      Nonempty (SurgeryComparisonData hC (fun k => s (σ * k)) σ (fun k => coneShift s 1 (σ * k))
        (fun x y : S => levelCount SymmetricProductSpace.mk (Set.range ∘ D.lower)
          (Set.range ∘ D.upper) D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct))
        (fun x : S => M₁.1 x) n)

/-- **The piece of a class.** -/
theorem HasComparisons.exists_piece {G : Type} {C : KnotComplex G} {hC : HasFlipEquivalence C}
    {s : ℤ → ℤ} {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {D : AnalyticDiagram o} [Finite D.Generator]
    {J : D.StructurePath} {S : Set D.Generator} (h : HasComparisons hC s σ D J S) :
    ∃ M : {M : D.Generator → ℤ // D.IsRelativeGrading S M},
      HasRelativelyGradedEquiv (R := ZMod 2) (coneHomologyDegree C hC s 1)
        (D.homologyDegree J .plus S M) := by
  obtain ⟨h0, hsq, M₁, hdata⟩ := h
  refine ⟨M₁, ?_⟩
  rcases hσ with rfl | rfl
  · refine hasRelativelyGradedEquiv_homologyDegree_of_delta M₁ h0 hsq hC fun N₁ => ?_
    obtain ⟨n, hn, ⟨E⟩⟩ := hdata (max N₁ 1)
    simp only [one_mul] at E
    exact ⟨n, le_trans (le_max_left _ _) hn,
      E.exists_window_equiv (isGradedBy_levelCount J M₁.2 h0) hsq
        (lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right _ _) hn))
        fun k => coneShift_succ s k⟩
  · refine hasRelativelyGradedEquiv_homologyDegree_of_delta_neg M₁ h0 hsq hC fun N₁ => ?_
    obtain ⟨n, hn, ⟨E⟩⟩ := hdata (max N₁ 1)
    simp only [neg_one_mul] at E
    exact ⟨n, le_trans (le_max_left _ _) hn,
      E.exists_window_equiv (isGradedBy_levelCount J M₁.2 h0) hsq
        (lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right _ _) hn))
        fun k => reverseShift_add k⟩

end KnotFloer.SurgeryFormula
