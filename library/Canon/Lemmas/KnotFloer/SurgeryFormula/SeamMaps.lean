/-
The map of one class into a knot complex from the counts of one level.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.DiscCounts
import Canon.Lemmas.FloerAnalysis.MINUS.Differential
import Canon.Lemmas.KnotFloer.SurgeryFormula.LevelTriangles

/-!
# The map of a class at one level

The counts of a triple at one level give, on each class that the discs keep, a chain map into the
knot complex of level at most that one, with no condition on its part onto the hook.  These are
the maps of the steps of the seam; their coefficients and those of the differentials are the
numbers of triangles and of discs of each multiplicity at `w`.

## Main results

* `FloerAnalysis.DiscLevels.coeff_minusDifferential`: the entries of a minus differential at one
  point as counts of discs.
* `FloerAnalysis.Surgery.LevelTriangles.HasCounts.exists_seamMap`: the map of a class.
-/

noncomputable section

open scoped Manifold ContDiff
open HeegaardFloer HeegaardFloer.CurveFamily KnotFloer KnotFloer.SurgeryFormula Set Finsupp

open FloerAnalysis.Degeneration (Gen)

namespace FloerAnalysis

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β γ : Fin d → Circle → S} {w z : S}

/-- **The entries of a minus differential at one point** are the counts of the discs of each
multiplicity there, where the discs of index one are finitely many. -/
theorem DiscLevels.coeff_minusDifferential [Finite (Gen α β)]
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {x y : Gen α β} (hfin : Finite (MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk
      (range ∘ α) (range ∘ β) J x.1 y.1)) (n : ℕ) :
    (minusDifferential (range ∘ α) (range ∘ β) (fun _ : Fin 1 => w) J (single x 1) y).coeff
        (single 0 n) = DiscLevels.count α β w J x y n := by
  classical
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ α) ∩
      torus.model SymmetricProductSpace.mk (range ∘ β)) := ‹Finite (Gen α β)›
  refine (MinusDifferential.coeff_single_apply (q := SymmetricProductSpace.mk)
    (w := fun _ : Fin 1 => w) (x := x) (y := y) hfin (single 0 n)).trans ?_
  rw [← MinusDifferential.diskCount_eq_natCard hfin, DiscLevels.count, levelCount,
    if_neg (not_lt.2 (Int.natCast_nonneg n))]
  congr 1
  funext φ
  simp [Fin.forall_fin_one]

namespace Surgery.LevelTriangles.HasCounts

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
private abbrev FU : Type := MvPolynomial (Fin 1) (ZMod 2)

variable {A : SymmetricProductSpace S d → ℤ} {t : ℤ}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {K : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {θ : ↥(torus (range ∘ β) ∩ torus (range ∘ γ))}
  (h : HasCounts (range ∘ α) (range ∘ β) (range ∘ γ) w z A t Jab Jbc Jac K θ)
  (hw : (∀ k, w ∉ (range ∘ α) k) ∧ (∀ k, w ∉ (range ∘ β) k) ∧ ∀ k, w ∉ (range ∘ γ) k)
  (hz : (∀ k, z ∉ (range ∘ α) k) ∧ (∀ k, z ∉ (range ∘ β) k) ∧ ∀ k, z ∉ (range ∘ γ) k)
  (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hγ : IsCurveFamily γ)
  (hαβ : Crosses α β) (hβγ : Crosses β γ) (hαγ : Crosses α γ)
include h hw hz hα hβ hγ hαβ hβγ hαγ

/-- **The map of a class.** -/
theorem exists_seamMap {C : KnotComplex (Gen α γ)} (hA : ∀ v, C.alexander v = A v.1)
    (hC : C.differential = minusDifferential (range ∘ α) (range ∘ γ) (fun _ : Fin 1 => w) Jac)
    {L : Type*} {lab : Gen α β → L} {l : L}
    (hlab : ∀ x y, minusDifferential (range ∘ α) (range ∘ β) (fun _ : Fin 1 => w) Jab
      (single x 1) y ≠ 0 → lab y = lab x) :
    (∀ v' v (j : ℕ), (C.differential (single v' 1) v).coeff (single 0 j) =
        DiscLevels.count α γ w Jac v' v j) ∧
      ∃ (f : ({x // lab x ∈ ({l} : Set L)} →₀ FU) →ₗ[FU] (Gen α γ →₀ FU))
        (δ : ({x // lab x ∈ ({l} : Set L)} →₀ FU) →ₗ[FU]
          ({x // lab x ∈ ({l} : Set L)} →₀ FU)),
        (∀ x y (j : ℕ), (δ (single x 1) y).coeff (single 0 j) =
            DiscLevels.count α β w Jab x.1 y.1 j) ∧
          HasLevelLE f C.alexander t ∧
          (∀ x v (j : ℕ), (f (single x 1) v).coeff (single 0 j) =
            (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ α) (range ∘ β) (range ∘ γ) K
                (selection (range ∘ α) (range ∘ β) (range ∘ γ) w z A t) x.1.1 θ.1 v.1 //
              IsTriangleMultiplicity w u.1.1.1 (j : ℤ)} : ZMod 2)) ∧
          f ∘ₗ δ = C.differential ∘ₗ f := by
  classical
  have : Finite (Gen α β) := (finite_generators hα hβ hαβ).to_subtype
  have : Finite (Gen α γ) := (finite_generators hα hγ hαγ).to_subtype
  refine ⟨fun v' v j => by
    rw [hC]; exact DiscLevels.coeff_minusDifferential (h.finite_discs.2.2 v' v) j, ?_⟩
  obtain ⟨f, hf, hlev, hfd⟩ := h.exists_levelMap hw hz hα hβ hγ hαβ hβγ hαγ
  have hι : ∀ x : {x // lab x ∈ ({l} : Set L)},
      (f ∘ₗ lmapDomain FU FU Subtype.val) (single x 1) = f (single x.1 1) := fun x => by
    rw [LinearMap.comp_apply, lmapDomain_apply, mapDomain_single]
  refine ⟨f ∘ₗ lmapDomain FU FU Subtype.val,
    classPart lab l (minusDifferential (range ∘ α) (range ∘ β) (fun _ : Fin 1 => w) Jab),
    fun x y j => by
      rw [classPart_single]
      exact DiscLevels.coeff_minusDifferential (h.finite_discs.1 x.1 y.1) j,
    fun x v m hm => ?_, fun x v k => by rw [hι]; exact hf x.1 v k, ?_⟩
  · rw [hA]
    exact hlev x.1 v m (by rwa [hι] at hm)
  · rw [hC, LinearMap.comp_assoc, lmapDomain_comp_classPart hlab, ← LinearMap.comp_assoc, ← hfd,
      LinearMap.comp_assoc]

end Surgery.LevelTriangles.HasCounts

end FloerAnalysis
