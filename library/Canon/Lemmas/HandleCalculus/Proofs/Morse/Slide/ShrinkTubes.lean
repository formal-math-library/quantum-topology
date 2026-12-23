/-
Tubes narrowed each by its own factor.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Unique
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Bend.InnerTube
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.IsotopicTubes

/-!
# Tubes narrowed each by its own factor

Narrowing the tubes of a node by factors which depend on the tube gives joined nodes, as long as
both are regular; and isotopic systems of tubes in a level give one move.

## Main definitions

* `HandleCalculus.Cerf.shrinkTubes l T`: the tube `i` narrowed by `l i`.

## Main results

* `HandleCalculus.Cerf.IsTubeSystem.areIsotopicTubes_shrinkTubes`;
* `HandleCalculus.Cerf.eqvGen_isKeptMove_of_areIsotopicTubes`;
* `HandleCalculus.Cerf.eqvGen_isKeptMove_shrinkTubes`: two narrowings of tubes give joined nodes.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} {m n : ℕ}

/-- The tube `i` narrowed by the factor `l i`. -/
def shrinkTubes (l : Fin m → ℝ) (T : Fin m → ℝ × ℂ → M) (i : Fin m) (p : ℝ × ℂ) : M :=
  T i (p.1, shrinkDisc (l i) p.2)

/-- Narrowing twice is narrowing by the product. -/
theorem shrinkDisc_shrinkDisc {a b : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1)
    (w : ℂ) : shrinkDisc a (shrinkDisc b w) = shrinkDisc (a * b) w := by
  rw [← unsquash_squash (shrinkDisc a (shrinkDisc b w)), ← unsquash_squash (shrinkDisc (a * b) w),
    squash_shrinkDisc (pow_le_one₀ ha.le ha1), squash_shrinkDisc (pow_le_one₀ hb.le hb1),
    squash_shrinkDisc (pow_le_one₀ (mul_pos ha hb).le (mul_le_one₀ ha1 hb.le hb1)), smul_smul]

/-- Narrowing tubes twice is narrowing them by the products. -/
theorem shrinkTubes_shrinkTubes {a b : Fin m → ℝ} (ha : ∀ i, a i ∈ Ioc (0 : ℝ) 1)
    (hb : ∀ i, b i ∈ Ioc (0 : ℝ) 1) (T : Fin m → ℝ × ℂ → M) :
    shrinkTubes b (shrinkTubes a T) = shrinkTubes (fun i => a i * b i) T :=
  funext fun i => funext fun p => congrArg (fun w => T i (p.1, w))
    (shrinkDisc_shrinkDisc (ha i).1 (ha i).2 (hb i).1 (hb i).2 p.2)

/-- Nodes with renumbered tubes by an equality of the numbers are equal. -/
theorem Node.mk_comp_cast (h : M → ℝ) (e : m = n) (T : Fin n → ℝ × ℂ → M) :
    (⟨h, m, fun i => T (Fin.cast e i)⟩ : Node M) = ⟨h, n, T⟩ := by
  subst e
  rfl

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {S : Set M} {T T' : Fin m → ℝ × ℂ → M} {h : M → ℝ}

omit [IsManifold (𝓡 4) ∞ M] in
/-- Tubes narrowed each by its own factor are tubes. -/
theorem IsTubeSystem.shrinkTubes (hT : IsTubeSystem S T) {l : Fin m → ℝ}
    (hl : ∀ i, l i ∈ Ioc (0 : ℝ) 1) : IsTubeSystem S (shrinkTubes l T) := by
  have h := hT.comp_normals (fun _ => 0) (ε := fun _ => 1) (fun _ => .inl rfl)
    (fun i => contDiff_shrinkDisc (hl i).1.le (hl i).2)
    (fun i => shrinkDisc_injective (hl i).1 (hl i).2)
    (fun i => fderiv_shrinkDisc_injective (hl i).1 (hl i).2)
  simp only [zero_add, one_mul] at h
  exact h

omit [IsManifold (𝓡 4) ∞ M] in
/-- Tubes are isotopic to their narrowings, each by its own factor. -/
theorem IsTubeSystem.areIsotopicTubes_shrinkTubes (hT : IsTubeSystem S T) {l : Fin m → ℝ}
    (hl : ∀ i, l i ∈ Ioc (0 : ℝ) 1) : AreIsotopicTubes S T (Cerf.shrinkTubes l T) := by
  set ρ : ℝ → Fin m → ℝ := fun u i => 1 - (1 - l i) * Real.smoothTransition u
  have hρ : ∀ u i, ρ u i ∈ Ioc (0 : ℝ) 1 := fun u i => by
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    constructor <;> simp only [ρ] <;> nlinarith [(hl i).1, (hl i).2]
  refine ⟨fun u => Cerf.shrinkTubes (ρ u) T, fun i => ?_, fun u => hT.shrinkTubes (hρ u),
    funext fun i => funext fun p => by simp [Cerf.shrinkTubes, ρ, shrinkDisc_one],
    by simp [ρ]⟩
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℂ) ∞
      fun q : ℝ × ℝ × ℂ => shrinkDisc (ρ q.1 i) q.2.2 := fun q =>
    (contDiffAt_shrinkDisc (q := (ρ q.1 i, q.2.2))
      (pow_le_one₀ (hρ q.1 i).1.le (hρ q.1 i).2)).contMDiffAt.comp q
        (((contDiff_const.sub (contDiff_const.mul Real.smoothTransition.contDiff)).contMDiff.comp
          contMDiff_fst).prodMk_space (contMDiff_snd.comp contMDiff_snd)).contMDiffAt
  exact (hT.contMDiff i).comp ((contMDiff_fst.comp contMDiff_snd).prodMk h2)

omit [IsManifold (𝓡 4) ∞ M] in
/-- Isotopic systems of tubes in the level of a regular cut give nodes one move apart. -/
theorem eqvGen_isKeptMove_of_areIsotopicTubes (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hne : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hiso : AreIsotopicTubes {x | h x = 0} T T') :
    Relation.EqvGen Node.IsKeptMove (⟨h, m, T⟩ : Node M) ⟨h, m, T'⟩ := by
  obtain ⟨H, hH, hHt, rfl, rfl⟩ := hiso
  exact .rel _ _ ⟨⟨hh, hne, hHt 0⟩, ⟨hh, hne, hHt 1⟩,
    .inr (.inl ⟨rfl, rfl, Equiv.refl _, H, hH, hHt, rfl, fun i => rfl⟩)⟩

omit [IsManifold (𝓡 4) ∞ M] in
/-- A regular node is joined to that with narrowed tubes. -/
theorem eqvGen_isKeptMove_shrinkTubes_self (hN : Node.IsRegular (⟨h, m, T⟩ : Node M))
    {l : Fin m → ℝ} (hl : ∀ i, l i ∈ Ioc (0 : ℝ) 1) :
    Relation.EqvGen Node.IsKeptMove (⟨h, m, T⟩ : Node M) ⟨h, m, Cerf.shrinkTubes l T⟩ :=
  eqvGen_isKeptMove_of_areIsotopicTubes hN.contMDiff_cut hN.mfderiv_ne_zero
    (hN.isTubeSystem.areIsotopicTubes_shrinkTubes hl)

omit [IsManifold (𝓡 4) ∞ M] in
/-- Two regular narrowings of one system of maps give joined nodes. -/
theorem eqvGen_isKeptMove_shrinkTubes {a b : Fin m → ℝ} (ha : ∀ i, a i ∈ Ioc (0 : ℝ) 1)
    (hb : ∀ i, b i ∈ Ioc (0 : ℝ) 1)
    (h₀ : Node.IsRegular (⟨h, m, Cerf.shrinkTubes a T⟩ : Node M))
    (h₁ : Node.IsRegular (⟨h, m, Cerf.shrinkTubes b T⟩ : Node M)) :
    Relation.EqvGen Node.IsKeptMove (⟨h, m, Cerf.shrinkTubes a T⟩ : Node M)
      ⟨h, m, Cerf.shrinkTubes b T⟩ := by
  refine (eqvGen_isKeptMove_shrinkTubes_self h₀ hb).trans _ _ _ ?_
  refine .trans _ _ _ ?_ ((eqvGen_isKeptMove_shrinkTubes_self h₁ ha).symm _ _)
  rw [shrinkTubes_shrinkTubes ha hb, shrinkTubes_shrinkTubes hb ha,
    funext fun i => mul_comm (a i) (b i)]
  exact .refl _

end HandleCalculus.Cerf

end
