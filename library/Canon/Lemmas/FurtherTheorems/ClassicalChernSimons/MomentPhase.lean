/-
The phases of two maps whose slices classify one path of connections.
-/
import Canon.Lemmas.ChernSimons.Prequantum.Curvature
import Canon.Lemmas.FurtherTheory.ChernSimons.Prequantum.FlatPhase
import Canon.Lemmas.FurtherTheorems.ClassicalChernSimons.MomentInterpolation

/-!
# Phases along a path of connections

Two maps of `ℝ × P` whose slices classify one path of connections pull the universal connection
back to forms that differ by `ζ dt`. Seen between vectors of the lines at the ends, their phases
differ by `exp (-2πi ∫ 2 ⟨ζ, F⟩)`, the integral being over the path and the surface.

## Main results

* `FurtherTheorems.ClassicalChernSimons.segmentPhase_eq_exp_mul`
-/

open Bundle MulOpposite Set Manifold Manifold.SmoothSimplex ChernSimons
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.ClassicalChernSimons

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  {P : SurfaceBundle I G} {K J : ℝ × P.bundle.E → D.bundle.E}
  {k j : ℝ × P.surface.carrier → D.B}

/-- The phases of the edges of a square of maps whose sides are paths of classifying maps. -/
theorem segmentPhase_square {A B : P.Connection} {W : ℝ × (ℝ × P.bundle.E) → D.bundle.E}
    {w : ℝ × (ℝ × P.surface.carrier) → D.B}
    (hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) D.IB ∞ w)
    (hwW : ∀ s t q, w (s, (t, P.bundle.proj q)) = D.bundle.proj (W (s, (t, q))))
    (hA : PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection A.1
      fun z : ℝ × P.bundle.E => W (z.1, (0, z.2)))
    (hB : PrincipalBundle.IsConnectionFamily 𝓘(ℝ, ℝ) D.connection B.1
      fun z : ℝ × P.bundle.E => W (z.1, (1, z.2)))
    {F₀ F₀' : PrincipalBundle.connectionMaps D.connection A.1}
    {F₁ F₁' : PrincipalBundle.connectionMaps D.connection B.1}
    (h₀ : ∀ q, F₀.1 q = W (0, (0, q))) (h₀' : ∀ q, F₀'.1 q = W (1, (0, q)))
    (h₁ : ∀ q, F₁.1 q = W (0, (1, q))) (h₁' : ∀ q, F₁'.1 q = W (1, (1, q)))
    (σ : D.line (P.field A).surface.orientation (P.field A).connection)
    (τ : D.line (P.field B).surface.orientation (P.field B).connection)
    (y : SmoothFundamentalCycle P.surface.orientation 2) :
    τ.1 F₁' y * (D.productPhase (k := fun p : ℝ × P.surface.carrier => w (0, p))
        (hw.comp (contMDiff_const.prodMk contMDiff_id)) (Finsupp.single (segmentPath 0 1) 1)
          y.chain * σ.1 F₀ y) =
      Complex.exp (-2 * Real.pi * Complex.I *
        (chainIntegral (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2)))
          (pullback (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) D.IB w D.chernWeilForm)
          (crossOne 3 (Finsupp.single unitPath 1)
            (crossOne 2 (Finsupp.single unitPath 1) y.chain)) : ℝ)) *
      (τ.1 F₁ y * (D.productPhase (k := fun p : ℝ × P.surface.carrier => w (1, p))
        (hw.comp (contMDiff_const.prodMk contMDiff_id)) (Finsupp.single (segmentPath 0 1) 1)
          y.chain * σ.1 F₀' y)) := by
  have hside : ∀ t : ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞
      fun p : ℝ × P.surface.carrier => w (p.1, (t, p.2)) := fun t =>
    hw.comp (contMDiff_fst.prodMk (contMDiff_const.prodMk contMDiff_snd))
  have hflip : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) ∞
      fun p : (ℝ × ℝ) × P.surface.carrier => (p.1.2, (p.1.1, p.2)) :=
    ((contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contMDiff.comp contMDiff_fst).prodMk
      (((contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd)
  have e := square_phase (D := D) (P := P) (hw.comp hflip) y
  have hσ : σ.1 F₀' y = D.cylinderPhase (hside 0) y.chain * σ.1 F₀ y :=
    σ.2.1 y F₀ F₀' _ hA (fun q => (h₀ q).symm) (fun q => (h₀' q).symm) _ (hside 0)
      fun s q => hwW s 0 q
  have hτ : τ.1 F₁' y = D.cylinderPhase (hside 1) y.chain * τ.1 F₁ y :=
    τ.2.1 y F₁ F₁' _ hB (fun q => (h₁ q).symm) (fun q => (h₁' q).symm) _ (hside 1)
      fun s q => hwW s 1 q
  have hseg : segmentPath 0 1 = unitPath := Subtype.ext (funext fun x => by
    show (0 : ℝ) + _ * (1 - 0) = _
    simp)
  have hcyl : ∀ {l : ℝ × P.surface.carrier → D.B} (hl : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ l),
      D.cylinderPhase hl y.chain =
        D.productPhase hl (Finsupp.single (segmentPath 0 1) 1) y.chain := fun hl => by
    rw [hseg]
    rfl
  rw [hσ, hτ, hcyl, hcyl]
  change _ = Complex.exp (-2 * Real.pi * Complex.I *
        (chainIntegral (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2)))
          (pullback (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) D.IB w D.chernWeilForm)
          (crossOne 3 (Finsupp.single unitPath 1)
            (crossOne 2 (Finsupp.single unitPath 1) y.chain)) : ℝ)) * _ at e
  linear_combination (τ.1 F₁ y * σ.1 F₀ y) * e

/-- **The phases of two maps with the same slices** differ, seen between vectors of the lines at
the ends, by the exponential of the integral of `2 ⟨ζ, F⟩`. -/
theorem segmentPhase_eq_exp_mul {γ : ℝ → P.Connection}
    (hK : ContMDiff (pathModel P) D.IP ∞ K)
    (hKg : ∀ (g : G) t q, K (t, op g • q) = op g • K (t, q))
    (hKs : ∀ t, (fun q => K (t, q)) ∈ PrincipalBundle.connectionMaps D.connection (γ t).1)
    (hJ : ContMDiff (pathModel P) D.IP ∞ J)
    (hJg : ∀ (g : G) t q, J (t, op g • q) = op g • J (t, q))
    (hJs : ∀ t, (fun q => J (t, q)) ∈ PrincipalBundle.connectionMaps D.connection (γ t).1)
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ k)
    (hj : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) D.IB ∞ j)
    (hkK : ∀ t q, k (t, P.bundle.proj q) = D.bundle.proj (K (t, q)))
    (hjJ : ∀ t q, j (t, P.bundle.proj q) = D.bundle.proj (J (t, q)))
    {β : ℝ → (x : P.surface.carrier) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hβ : ∀ t (q : P.bundle.E) (u v : TangentSpace P.IQ q),
      β t (P.bundle.proj q) ![mfderiv P.IQ (𝓡 2) P.bundle.proj q u,
          mfderiv P.IQ (𝓡 2) P.bundle.proj q v] =
        D.form.1 ![verticalGap K J (t, q), LieGroup.curvatureForm I P.IQ (γ t).1 q u v])
    {Ka Ja : PrincipalBundle.connectionMaps D.connection (γ 0).1}
    {Kb Jb : PrincipalBundle.connectionMaps D.connection (γ 1).1}
    (hKa : ∀ q, Ka.1 q = K (0, q)) (hKb : ∀ q, Kb.1 q = K (1, q))
    (hJa : ∀ q, Ja.1 q = J (0, q)) (hJb : ∀ q, Jb.1 q = J (1, q))
    (σ : D.line (P.field (γ 0)).surface.orientation (P.field (γ 0)).connection)
    (τ : D.line (P.field (γ 1)).surface.orientation (P.field (γ 1)).connection)
    (y : SmoothFundamentalCycle P.surface.orientation 2) :
    τ.1 Jb y * (D.productPhase hk (Finsupp.single (segmentPath 0 1) 1) y.chain * σ.1 Ka y) =
      Complex.exp (-2 * Real.pi * Complex.I *
        ((∫ t in (0 : ℝ)..1, 2 * chainIntegral (𝓡 2) (β t) y.chain : ℝ) : ℂ)) *
        (τ.1 Kb y * (D.productPhase hj (Finsupp.single (segmentPath 0 1) 1) y.chain *
          σ.1 Ja y)) := by
  obtain ⟨W, w, hW, hWg, hw, hwW, hcon, hWt, hW0, hW1⟩ :=
    exists_interpolation hK hKg hKs hJ hJg hJs
  have hι : ∀ s : ℝ, ContMDiff (pathModel P) (squareModel P) ∞
      fun z : ℝ × P.bundle.E => (s, z) := fun s => contMDiff_const.prodMk contMDiff_id
  have hι' : ∀ s : ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) ∞
      fun z : ℝ × P.surface.carrier => (s, z) := fun s => contMDiff_const.prodMk contMDiff_id
  have hmem : ∀ s t, (fun q => W (s, (t, q))) ∈
      PrincipalBundle.connectionMaps D.connection (γ t).1 := fun s t =>
    PrincipalBundle.PullsBackToProd.slice (hWt t) s
  have e1 := segmentPhase_eq_of_pullback hK hKg (hW.comp (hι 0)) (fun g t q => hWg g 0 t q) hW0 hk
    (hw.comp (hι' 0)) hkK (fun t q => hwW 0 t q) hKa hKb (Ja := ⟨_, hmem 0 0⟩)
    (Jb := ⟨_, hmem 0 1⟩) (fun _ => rfl) (fun _ => rfl) σ τ y
  have e2 := segmentPhase_square hw hwW (hWt 0) (hWt 1) (F₀ := ⟨_, hmem 0 0⟩)
    (F₀' := ⟨_, hmem 1 0⟩) (F₁ := ⟨_, hmem 0 1⟩) (F₁' := ⟨_, hmem 1 1⟩) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) σ τ y
  have e3 := segmentPhase_eq_of_pullback (hW.comp (hι 1)) (fun g t q => hWg g 1 t q) hJ hJg
    (fun z => (hW1 z).symm) (hw.comp (hι' 1)) hj (fun t q => hwW 1 t q) hjJ (Ka := ⟨_, hmem 1 0⟩)
    (Kb := ⟨_, hmem 1 1⟩) (fun _ => rfl) (fun _ => rfl) hJa hJb σ τ y
  rw [chainIntegral_crossOne_square (by simp) (D.isSmoothForm.pullback hw)
    y.chainBoundary_eq_zero, show (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, chainIntegral (𝓡 2)
        (sliceContraction (sliceContraction (pullback (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) D.IB w
          D.chernWeilForm) s) t) y.chain) =
      ∫ t in (0 : ℝ)..1, 2 * chainIntegral (𝓡 2) (β t) y.chain from
    intervalIntegral.integral_congr fun t _ => by
      simp only [hcon _ t (β t) (hβ t), chainIntegral_const_smul, intervalIntegral.integral_const,
        sub_zero, one_smul]] at e2
  by_cases h0 : τ.1 ⟨_, hmem 0 1⟩ y = 0
  · rw [D.apply_eq_zero (F' := Jb) (y' := y) h0, D.apply_eq_zero (F' := Kb) (y' := y) h0, zero_mul,
      zero_mul, mul_zero]
  have h1 : τ.1 ⟨_, hmem 1 1⟩ y ≠ 0 := fun h => h0 (D.apply_eq_zero h)
  refine mul_left_cancel₀ (mul_ne_zero h0 h1) ?_
  generalize Complex.exp (-2 * Real.pi * Complex.I *
    ((∫ t in (0 : ℝ)..1, 2 * chainIntegral (𝓡 2) (β t) y.chain : ℝ) : ℂ)) = c at e2 ⊢
  linear_combination (τ.1 ⟨_, hmem 1 1⟩ y * τ.1 Jb y) * e1 + (τ.1 Jb y * τ.1 Kb y) * e2 +
    (c * τ.1 ⟨_, hmem 0 1⟩ y * τ.1 Kb y) * e3

end FurtherTheorems.ClassicalChernSimons

end
