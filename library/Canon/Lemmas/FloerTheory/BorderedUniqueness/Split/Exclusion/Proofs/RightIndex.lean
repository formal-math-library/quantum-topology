/-
The right factors of split triangles near a scaled family have index at least zero.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Exclusion.AppendWinding
import Canon.Lemmas.FloerApplications.Based.TRI.Proofs.TriangleLimitAtComplexStructure
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Exclusion.ScaledEnds
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Exclusion.SplitIndex
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Exclusion.Proofs.Splitting
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.TriangleSwitch
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.Renumber

/-!
# The index of the right factor

Along a sequence of split triples of scaled products whose switch sets shrink to a closed set of
left tuples, away from the left vertices in `C₀`, a triangle in a class avoiding confining points
splits, from any left vertices, into a holomorphic left triangle and a right triangle of the scaled
family.  Off `C₀` that family is the complex structure, so the scaling may be changed to be one
near the vertices; the latter triangle then is smooth off them and has finite energy; by
the theorem on switched triangles it eventually has index at least zero, and the index is the sum
of the two.

## Main results

* `FloerTheory.BorderedUniqueness.eventually_zero_le_rightIndex`: the statement.
* `FloerTheory.BorderedUniqueness.eventually_exists_leftClass`: the left classes, renumbered.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Metric Filter SymmetricProductSpace HeegaardFloer FarFloer.Based
open FloerAnalysis hiding MultiDiagram MultiAnalyticData

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- A scaling that is one near the vertices where a property fails agrees, where it fails, with a
scaling that is one near all vertices. -/
private theorem exists_scaling_eq_one_near_vertices {c : ℂ → ℝ}
    (hc : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ c puncturedTriangle) (hc01 : ∀ z, c z ∈ Icc (0 : ℝ) 1)
    {p : ℂ → Prop} (hp : ∀ v ∈ ({-Complex.I, -1, Complex.I} : Set ℂ),
      ∀ᶠ z in 𝓝[closedBall (0 : ℂ) 1] v, c z = 1 ∨ p z) :
    ∃ c' : ℂ → ℝ, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ c' puncturedTriangle ∧
      (∀ z, c' z ∈ Icc (0 : ℝ) 1) ∧ (∀ v ∈ ({-Complex.I, -1, Complex.I} : Set ℂ),
        ∀ᶠ z in 𝓝[closedBall (0 : ℂ) 1] v, c' z = 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ¬ p z → c' z = c z) ∧ ∀ z, c' z ≠ 1 → c z ≠ 1 := by
  set W := interior {z | z ∈ closedBall (0 : ℂ) 1 → c z = 1 ∨ p z} with hW
  have hd : Disjoint ({-Complex.I, -1, Complex.I} : Set ℂ) Wᶜ :=
    disjoint_compl_right_iff_subset.2 fun v hv =>
      mem_interior_iff_mem_nhds.2 (eventually_nhdsWithin_iff.1 (hp v hv))
  obtain ⟨ρ, hρ0, hρ1, hρI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℂ) (n := ⊤)
    (Set.toFinite ({-Complex.I, -1, Complex.I} : Set ℂ)).isClosed isOpen_interior.isClosed_compl hd
  refine ⟨fun z => 1 - ρ z * (1 - c z),
    contMDiffOn_const.sub (ρ.contMDiff.contMDiffOn.mul (contMDiffOn_const.sub hc)),
    fun z => ?_, fun v hv => ?_, fun z hz hpz => ?_, fun z hne h => hne (by simp [h])⟩
  · have h₀ : 0 ≤ ρ z * (1 - c z) := mul_nonneg (hρI z).1 (sub_nonneg.2 (hc01 z).2)
    have h₁ : ρ z * (1 - c z) ≤ 1 :=
      mul_le_one₀ (hρI z).2 (sub_nonneg.2 (hc01 z).2) (by linarith [(hc01 z).1])
    exact ⟨by linarith, by linarith⟩
  · filter_upwards [(hρ0.filter_mono (nhds_le_nhdsSet hv)).filter_mono nhdsWithin_le_nhds] with z h
    simp [h]
  · show 1 - ρ z * (1 - c z) = c z
    by_cases hzW : z ∈ W
    · rw [(interior_subset hzW hz).resolve_right hpz]
      ring
    · rw [hρ1.self_of_nhdsSet z hzW]
      ring

variable {NR : ℕ} {DR : MultiDiagram NR} (ΔR : MultiAnalyticData DR) {iR jR lR : Fin NR}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {kR : ℕ} {wR : Fin kR → DR.Surface}
  {P₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin DR.d → ℂ) (SymmetricProductSpace DR.Surface DR.d)}
  {T : ℝ} {KR : EndomorphismFamily 𝓘(ℝ, Fin DR.d → ℂ) (SymmetricProductSpace DR.Surface DR.d)}

variable (hij : iR ≠ jR) (hjl : jR ≠ lR) (hil : iR ≠ lR) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hadm : DR.IsAdmissible) (hw : ∀ o, wR o ∉ ⋃ a, familySet DR.curve a)
  (hbase : range DR.w ⊆ range wR)
  (hP₀ : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk ΔR.nearDiagonal ΔR.metric (P₀ k))
  (hKR : IsTriangleFamily (range ∘ DR.curve iR) (range ∘ DR.curve jR) (range ∘ DR.curve lR)
    ΔR.marked ΔR.nearDiagonal ΔR.metric (P₀ 0) (P₀ 1) (P₀ 2) T KR)
  (hd₁ : ∀ (g g' : DR.Generator iR jR) (φ : DR.DiscClass g g'),
    IsWFree (range ∘ DR.curve iR) (range ∘ DR.curve jR) wR φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin DR.d → ℂ) (P₀ 0) (torus (range ∘ DR.curve iR))
      (torus (range ∘ DR.curve jR)) g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
    ∃ ν, 0 ≤ ν ∧ IsMaslovIndex (range ∘ DR.curve iR) (range ∘ DR.curve jR) φ ν)
  (hd₂ : ∀ (g g' : DR.Generator jR lR) (φ : DR.DiscClass g g'),
    IsWFree (range ∘ DR.curve jR) (range ∘ DR.curve lR) wR φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin DR.d → ℂ) (P₀ 1) (torus (range ∘ DR.curve jR))
      (torus (range ∘ DR.curve lR)) g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
    ∃ ν, 0 ≤ ν ∧ IsMaslovIndex (range ∘ DR.curve jR) (range ∘ DR.curve lR) φ ν)
  (hd₃ : ∀ (g g' : DR.Generator iR lR) (φ : DR.DiscClass g g'),
    IsWFree (range ∘ DR.curve iR) (range ∘ DR.curve lR) wR φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin DR.d → ℂ) (P₀ 2) (torus (range ∘ DR.curve iR))
      (torus (range ∘ DR.curve lR)) g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
    ∃ ν, 0 ≤ ν ∧ IsMaslovIndex (range ∘ DR.curve iR) (range ∘ DR.curve lR) φ ν)
  {Start : DR.Generator iR jR → DR.Generator jR lR → Prop}
  (hstart₁ : ∀ (g g' : DR.Generator iR jR) (h : DR.Generator jR lR) (φ : DR.DiscClass g g'),
    IsWFree (range ∘ DR.curve iR) (range ∘ DR.curve jR) wR φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin DR.d → ℂ) (P₀ 0) (torus (range ∘ DR.curve iR))
      (torus (range ∘ DR.curve jR)) g.1 g'.1 φ, (∃ z z', u z ≠ u z') → Start g h → Start g' h)
  (hstart₂ : ∀ (g : DR.Generator iR jR) (h h' : DR.Generator jR lR) (φ : DR.DiscClass h h'),
    IsWFree (range ∘ DR.curve jR) (range ∘ DR.curve lR) wR φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin DR.d → ℂ) (P₀ 1) (torus (range ∘ DR.curve jR))
      (torus (range ∘ DR.curve lR)) h.1 h'.1 φ, (∃ z z', u z ≠ u z') → Start g h → Start g h')
  (hreg : ∀ (x : DR.Generator iR jR) (y : DR.Generator jR lR) (v : DR.Generator iR lR)
    (c : DR.TriClass x y v) (μ : ℤ), Start x y → μ ≤ 0 → IsWFreeTriangle wR c →
    IsTriangleIndex (range ∘ DR.curve iR) (range ∘ DR.curve jR) (range ∘ DR.curve lR) c μ →
    ∀ u ∈ triangleModuli 𝓘(ℝ, Fin DR.d → ℂ) KR c,
      IsRegularTriangle p KR (torus (range ∘ DR.curve iR)) (torus (range ∘ DR.curve jR))
        (torus (range ∘ DR.curve lR)) x.1 y.1 v.1 u)

variable {NL : ℕ} {DL : MultiDiagram NL}
  (ΔL : MultiAnalyticData DL) {iL jL lL : Fin NL} (hij' : iL ≠ jL) (hjl' : jL ≠ lL)
  (hil' : iL ≠ lL) (hadmL : DL.IsAdmissible)
  {e : OpenPartialHomeomorph DR.Surface DL.Surface} {U : Set DL.Surface}
  {A B C : Fin (DR.d + DL.d) → Circle → DL.Surface} {k₀ : ℕ} {wN : Fin k₀ → DL.Surface}
  {J : ℕ → ℂ → ∀ x : SymmetricProductSpace DL.Surface (DR.d + DL.d),
    TangentSpace 𝓘(ℝ, Fin (DR.d + DL.d) → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (DR.d + DL.d) → ℂ) x}
  (h : ∀ n, IsSplitTriple e U (DR.curve iR) (DR.curve jR) (DR.curve lR) A B C
    (DL.curve iL) (DL.curve jL) (DL.curve lL) (J n))
  (hwR : ∀ o, wR o ∉ e.source)
  (hconf : ∀ n, IsConfining (range ∘ A) (range ∘ B) (range ∘ C) wN (e.target ∪ U) (J n))
  (hwN : range DL.w ⊆ range wN)
  {χ : ℕ → SymmetricProductSpace DL.Surface DL.d → ℝ} (hχI : ∀ n q, χ n q ∈ Icc (0 : ℝ) 1)
  (hχsm : ∀ n, ContMDiff 𝓘(ℝ, Fin DL.d → ℂ) 𝓘(ℝ, ℝ) ∞ (χ n))
  (hscale : ∀ n, ∀ z ∈ ball (0 : ℂ) 1, ∀ q : SymmetricProductSpace DL.Surface DL.d,
    (∀ r ∈ points q, r ∈ U) → IsProductOn e {q}
      (fun _ => Scaling.scaledPath (fun _ _ => χ n q) (fun _ => KR z) 0) (fun _ => J n z))
  {C₀ Q : Set (SymmetricProductSpace DL.Surface DL.d)} (hC₀ : IsClosed C₀) (hQ : IsClosed Q)
  (hQ₁ : ∀ g : DL.Generator iL jL, g.1 ∈ C₀ → g.1 ∉ Q)
  (hQ₂ : ∀ g : DL.Generator jL lL, g.1 ∈ C₀ → g.1 ∉ Q)
  (hQ₃ : ∀ g : DL.Generator iL lL, g.1 ∈ C₀ → g.1 ∉ Q)
  {M : Set DL.Surface} (hM : M.Finite) (hMoff : ∀ r ∈ M, r ∉ ⋃ a, familySet DL.curve a)
  (hQC₀ : ∀ s ∈ C₀ ∩ Q, ¬ (points s).Nodup ∨ ∃ r ∈ M, r ∈ points s)
  (hχ : ∀ V : Set (SymmetricProductSpace DL.Surface DL.d), IsOpen V → Q ⊆ V →
    ∀ᶠ n in atTop, ∀ q, χ n q ≠ 1 → q ∈ V)
  (hΩ : ∀ (x' : DL.Generator iL jL) (y' : DL.Generator jL lL) (v' : DL.Generator iL lL)
    (f : C(closedBall (0 : ℂ) 1, SymmetricProductSpace DL.Surface DL.d)),
    IsWhitneyTriangle (torus (range ∘ DL.curve iL)) (torus (range ∘ DL.curve jL))
      (torus (range ∘ DL.curve lL)) x'.1 y'.1 v'.1 f →
    IsHolomorphicDisk 𝓘(ℝ, Fin DL.d → ℂ) StandardDisk.smulI f →
    (∀ z, ∀ r ∈ points (f z), r ∈ U ∧ r ∉ range wN) →
    ∀ z ∈ ball (0 : ℂ) 1, diskExtension f z ∉ C₀ →
      ∀ (s : SymmetricProductSpace DR.Surface DR.d) (τ : Fin DR.d → ℂ),
        KR z s τ = Complex.I • τ)

include ΔL hij hjl hil hp hp' hadm hw hbase hP₀ hKR hd₁ hd₂ hd₃ hstart₁ hstart₂ hreg hij' hjl' hil'
  hadmL h hwR hconf hwN hχI hχsm hscale hC₀ hQ hQ₁ hQ₂ hQ₃ hM hMoff hQC₀ hχ hΩ

/-- **The right index is at least zero.**  Eventually every triangle in a class avoiding the
confining points, from any left vertices, splits with a right factor of index at least zero. -/
theorem eventually_zero_le_rightIndex
    {xR : DR.Generator iR jR} {yR : DR.Generator jR lR} (hs : Start xR yR)
    (hxR : ∀ r ∈ points xR.1, r ∈ e.source) (hyR : ∀ r ∈ points yR.1, r ∈ e.source) :
    ∀ᶠ n in atTop, ∀ (x' : DL.Generator iL jL) (y' : DL.Generator jL lL),
      (∀ r ∈ points x'.1, r ∈ U) → (∀ r ∈ points y'.1, r ∈ U) →
      ∀ (v : SymmetricProductSpace DL.Surface (DR.d + DL.d))
        (ψ : TriangleClass (torus (range ∘ A)) (torus (range ∘ B)) (torus (range ∘ C))
          (gluePair e (xR.1, x'.1)) (gluePair e (yR.1, y'.1)) v),
      IsWFreeTriangle wN ψ → ∀ u ∈ triangleModuli 𝓘(ℝ, Fin (DR.d + DL.d) → ℂ) (J n) ψ,
      ∃ (vR : DR.Generator iR lR) (v' : DL.Generator iL lL)
        (u₁ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace DR.Surface DR.d))
        (u₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace DL.Surface DL.d))
        (h₁ : IsWhitneyTriangle (torus (range ∘ DR.curve iR)) (torus (range ∘ DR.curve jR))
          (torus (range ∘ DR.curve lR)) xR.1 yR.1 vR.1 u₁)
        (h₂ : IsWhitneyTriangle (torus (range ∘ DL.curve iL)) (torus (range ∘ DL.curve jL))
          (torus (range ∘ DL.curve lL)) x'.1 y'.1 v'.1 u₂) (μR μL : ℤ),
        v = gluePair e (vR.1, v'.1) ∧ (∀ z, (u₁ z, u₂ z) ∈ blockPairs e U) ∧
        (∀ z, gluePair e (u₁ z, u₂ z) = u z) ∧
        IsHolomorphicDisk 𝓘(ℝ, Fin DL.d → ℂ) StandardDisk.smulI u₂ ∧
        (∀ z, ∀ r ∈ points (u₂ z), r ∈ U ∧ r ∉ range wN) ∧ 0 ≤ μR ∧
        IsTriangleIndex (range ∘ DR.curve iR) (range ∘ DR.curve jR) (range ∘ DR.curve lR)
          (Quot.mk _ ⟨u₁, h₁⟩ : DR.TriClass xR yR vR) μR ∧
        IsTriangleIndex (range ∘ DL.curve iL) (range ∘ DL.curve jL) (range ∘ DL.curve lL)
          (Quot.mk _ ⟨u₂, h₂⟩ : DL.TriClass x' y' v') μL ∧
        IsTriangleIndex (range ∘ A) (range ∘ B) (range ∘ C) ψ (μR + μL) := by
  classical
  have : Finite (DR.Generator iR lR) := (DR.pair iR lR hil).finite_generator
  have : Finite (DL.Generator iL jL) := (DL.pair iL jL hij').finite_generator
  have : Finite (DL.Generator jL lL) := (DL.pair jL lL hjl').finite_generator
  have : Finite (DL.Generator iL lL) := (DL.pair iL lL hil').finite_generator
  obtain ⟨ha, hb, hc, hab, hbc, hac⟩ := (h 0).familiesR
  obtain ⟨hA, hB, hC, hAB, hBC, hAC⟩ := (h 0).families
  obtain ⟨hα, hβ, hγ, hαβ, hβγ, hαγ⟩ := (h 0).familiesL
  -- a right factor of negative index at the stage `n`
  set P : ℕ → DL.Generator iL jL → DL.Generator jL lL → DR.Generator iR lR →
      DL.Generator iL lL → Prop := fun n x' y' vR v' =>
    ∃ (ψ : TriangleClass (torus (range ∘ A)) (torus (range ∘ B)) (torus (range ∘ C))
        (gluePair e (xR.1, x'.1)) (gluePair e (yR.1, y'.1)) (gluePair e (vR.1, v'.1)))
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace DL.Surface (DR.d + DL.d)))
      (u₁ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace DR.Surface DR.d))
      (u₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace DL.Surface DL.d))
      (h₁ : IsWhitneyTriangle (torus (range ∘ DR.curve iR)) (torus (range ∘ DR.curve jR))
        (torus (range ∘ DR.curve lR)) xR.1 yR.1 vR.1 u₁) (μR : ℤ),
      IsWFreeTriangle wN ψ ∧ u ∈ triangleModuli 𝓘(ℝ, Fin (DR.d + DL.d) → ℂ) (J n) ψ ∧
      (∀ z, (u₁ z, u₂ z) ∈ blockPairs e U) ∧ (∀ z, gluePair e (u₁ z, u₂ z) = u z) ∧
      IsWhitneyTriangle (torus (range ∘ DL.curve iL)) (torus (range ∘ DL.curve jL))
        (torus (range ∘ DL.curve lL)) x'.1 y'.1 v'.1 u₂ ∧
      IsHolomorphicDisk 𝓘(ℝ, Fin DL.d → ℂ) StandardDisk.smulI u₂ ∧
      (∀ z, ∀ r ∈ points (u₂ z), r ∈ U ∧ r ∉ range wN) ∧
      IsTriangleIndex (range ∘ DR.curve iR) (range ∘ DR.curve jR) (range ∘ DR.curve lR)
        (Quot.mk _ ⟨u₁, h₁⟩ : DR.TriClass xR yR vR) μR ∧ μR ≤ -1 with hP
  suffices hev : ∀ x' y' vR v', ∀ᶠ n in atTop, ¬ P n x' y' vR v' by
    filter_upwards [eventually_all.2 fun x' => eventually_all.2 fun y' => eventually_all.2
      fun vR => eventually_all.2 fun v' => hev x' y' vR v'] with n hn
    intro x' y' hx' hy' v ψ hψ u hu
    obtain ⟨vR, v', u₁, u₂, rfl, hm, hval, h₁, h₂, hhol, havoid⟩ := (h n).exists_split (hconf n)
      hxR hyR hx' hy' x'.2.1 x'.2.2 y'.2.2 hψ hu
    obtain ⟨-, -, gvR⟩ := h₁.vertices_mem
    obtain ⟨-, -, gv'⟩ := h₂.vertices_mem
    have hout : ∀ z, ∀ r ∈ points (u₂ z), r ∈ U ∧ r ∉ range wN := fun z r hr => by
      refine ⟨(hm z).2 r hr, ?_⟩
      rintro ⟨o, rfl⟩
      exact havoid o z (hval z ▸ (mem_points_gluePair_iff (h n).disjointU (hm z)
        ((hm z).2 _ hr)).2 hr)
    obtain ⟨μR, hμR, -⟩ := Polygon.existsUnique_isTriangleIndex ha hb hc hab hbc hac
      (Quot.mk _ ⟨u₁, h₁⟩ : TriangleClass (torus (range ∘ DR.curve iR))
        (torus (range ∘ DR.curve jR)) (torus (range ∘ DR.curve lR)) xR.1 yR.1 vR)
    obtain ⟨μL, hμL, -⟩ := Polygon.existsUnique_isTriangleIndex hα hβ hγ hαβ hβγ hαγ
      (Quot.mk _ ⟨u₂, h₂⟩ : TriangleClass (torus (range ∘ DL.curve iL))
        (torus (range ∘ DL.curve jL)) (torus (range ∘ DL.curve lL)) x'.1 y'.1 v')
    refine ⟨⟨vR, gvR⟩, ⟨v', gv'⟩, u₁, u₂, h₁, h₂, μR, μL, rfl, hm, hval, hhol, hout, ?_, hμR,
      hμL, ?_⟩
    · by_contra hneg
      exact hn x' y' ⟨vR, gvR⟩ ⟨v', gv'⟩ ⟨ψ, u, u₁, u₂, h₁, μR, hψ, hu, hm, hval, h₂, hhol, hout,
        hμR, by omega⟩
    · obtain ⟨hW, hcls, -⟩ := id hu
      rw [← hcls]
      exact (h n).isTriangleIndex_of_split hm hval h₁ h₂ hW hμR hμL
  intro x' y' vR v'
  have : CompactSpace (SymmetricProductSpace DL.Surface DL.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  -- near the left vertices the scaling is eventually one or the tuples are outside `C₀`
  have hone : ∀ g, (g ∈ C₀ → g ∉ Q) →
      ∀ᶠ n in atTop, ∀ᶠ q in 𝓝 g, χ n q = 1 ∨ q ∉ C₀ := fun g hg => by
    by_cases hgC : g ∈ C₀
    swap
    · exact Eventually.of_forall fun n => (hC₀.isOpen_compl.eventually_mem hgC).mono fun q => Or.inr
    replace hg := hg hgC
    obtain ⟨K, hK, hKcl, hKQ⟩ := exists_mem_nhds_isClosed_subset (hQ.isOpen_compl.mem_nhds hg)
    filter_upwards [hχ Kᶜ hKcl.isOpen_compl fun q hq hqK => hKQ hqK hq] with n hn
    exact Filter.mem_of_superset hK fun q hq => Or.inl (not_not.1 fun hne => hn q hne hq)
  by_contra hnot
  obtain ⟨σ, hσm, hσ⟩ := extraction_of_frequently_atTop ((not_eventually.1 hnot).and_eventually
    ((hone _ (hQ₁ x')).and ((hone _ (hQ₂ y')).and (hone _ (hQ₃ v')))))
  simp only [not_not, hP] at hσ
  have hends := fun n => (hσ n).2
  have hσ := fun n => (hσ n).1
  choose ψ u u₁ u₂ h₁ μR hψ hu hm hval h₂ hhol hout hμR hneg using hσ
  -- the left triangles avoid the basepoints of the left diagram
  have hfree' : ∀ n, IsWFreeTriangle DL.w (Quot.mk _ ⟨u₂ n, h₂ n⟩ : DL.TriClass x' y' v') :=
    fun n => DL.isWFreeTriangle_of_zero fun o =>
      Stab.isTriangleMultiplicity_zero_of_notMem (p := DL.w o) (h₂ n) fun z hz =>
        (hout n z _ hz).2 (hwN (mem_range_self o))
  have hq : ∀ n, u₂ n ∈ triangleModuli 𝓘(ℝ, Fin DL.d → ℂ)
      (fun _ => complexStructure (SymmetricProductSpace DL.Surface DL.d))
      (Quot.mk _ ⟨u₂ n, h₂ n⟩ : DL.TriClass x' y' v') := fun n =>
    ⟨h₂ n, rfl, (hhol n).1, fun z hz => (hhol n).2 z hz⟩
  have hfree : ∀ n, IsWFreeTriangle wR (Quot.mk _ ⟨u₁ n, h₁ n⟩ : DR.TriClass xR yR vR) :=
    fun n o k => by
      have hz := Stab.isTriangleMultiplicity_zero_of_notMem (p := wR o) (h₁ n) fun z hz =>
        hwR o ((hm n z).1 _ hz)
      exact ⟨fun hk => (isTriangleMultiplicity_unique
        (fun t => ⟨DR.notMem_circle (hw o) iR t, DR.notMem_circle (hw o) jR t,
          DR.notMem_circle (hw o) lR t⟩) hk hz), fun hk => hk ▸ hz⟩
  -- the scaling is a family over the triangle, so the first part is smooth off the vertices
  have hcx := ΔL.isNearlySymmetricPathFor_complexStructurePath
  have hu₂ : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin DL.d → ℂ) ∞ (diskExtension (u₂ n))
      puncturedTriangle := fun n => (ΔL.triangle_regularity hij' hjl' hil' hcx hcx hcx
    (ΔL.isTriangleFamily_complexStructure iL jL lL) (hq n)).1
  -- where it is not one near a vertex, the family is the complex structure and may be scaled by one
  have hcut : ∀ n, ∃ c : ℂ → ℝ, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ c puncturedTriangle ∧
      (∀ z, c z ∈ Icc (0 : ℝ) 1) ∧ (∀ t ∈ ({-Complex.I, -1, Complex.I} : Set ℂ),
        ∀ᶠ z in 𝓝[closedBall (0 : ℂ) 1] t, c z = 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ¬ diskExtension (u₂ n) z ∉ C₀ →
        c z = χ (σ n) (diskExtension (u₂ n) z)) ∧
      ∀ z, c z ≠ 1 → χ (σ n) (diskExtension (u₂ n) z) ≠ 1 := fun n => by
    refine exists_scaling_eq_one_near_vertices ((hχsm _).comp_contMDiffOn (hu₂ n))
      (fun z => hχI _ _) fun t ht => ?_
    have htb : t ∈ closedBall (0 : ℂ) 1 := by rcases ht with rfl | rfl | rfl <;> simp
    refine (MultiplicityUnique.continuousOn_diskExtension (u₂ n) t htb).eventually
      (p := fun q => χ (σ n) q = 1 ∨ q ∉ C₀) ?_
    rw [show diskExtension (u₂ n) t = u₂ n ⟨t, htb⟩ from dif_pos htb]
    obtain ⟨e₁, e₂, e₃⟩ := hends n
    obtain ⟨g₁, g₂, g₃, -⟩ := h₂ n
    rcases ht with rfl | rfl | rfl
    exacts [g₁ ⟨_, htb⟩ rfl ▸ e₁, g₂ ⟨_, htb⟩ rfl ▸ e₂, g₃ ⟨_, htb⟩ rfl ▸ e₃]
  choose c hcsm hcI hc1 hceq hcne using hcut
  have hfam : ∀ n, ∃ T', IsTriangleFamily (range ∘ DR.curve iR) (range ∘ DR.curve jR)
      (range ∘ DR.curve lR) ΔR.marked ΔR.nearDiagonal ΔR.metric (P₀ 0) (P₀ 1) (P₀ 2) T'
      (fun z => Scaling.scaledPath (fun _ _ => c n z) (fun _ => KR z) 0) := fun n =>
    exists_isTriangleFamily_scaled ΔR hKR (hcsm n) (fun z _ => hcI n z) (hc1 n)
  have hsmball : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (DR.d + DL.d) → ℂ) ∞
      (diskExtension (u n)) (ball 0 1) := fun n => (hu n).choose_spec.2.1
  have heq₁ : ∀ n, ∀ z ∈ ball (0 : ℂ) 1,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin DR.d → ℂ) (diskExtension (u₁ n)) z Complex.I =
        Scaling.scaledPath (fun _ _ => c n z) (fun _ => KR z) 0 (diskExtension (u₁ n) z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin DR.d → ℂ) (diskExtension (u₁ n)) z (1 : ℂ)) :=
    fun n z hz => by
    have hmem : ∀ r ∈ points (diskExtension (u₂ n) z), r ∈ U := by
      simp only [diskExtension]
      split_ifs <;> exact fun r hr => (hout n _ r hr).1
    refine ((h (σ n)).mfderiv_first (hm n) (hval n) (hsmball n) (hu n).choose_spec.2.2 hz
      (hscale (σ n) z hz _ hmem)).trans ?_
    by_cases hC : diskExtension (u₂ n) z ∈ C₀
    · rw [hceq n z (ball_subset_closedBall hz) (not_not.2 hC)]
    · have hI := hΩ x' y' v' (u₂ n) (h₂ n) (hhol n) (hout n) z hz hC (diskExtension (u₁ n) z)
      exact (Scaling.scaledPath_apply_of_eq hI _).trans (Scaling.scaledPath_apply_of_eq hI _).symm
  have hu₁ : ∀ n, u₁ n ∈ triangleModuli 𝓘(ℝ, Fin DR.d → ℂ)
      (fun z => Scaling.scaledPath (fun _ _ => c n z) (fun _ => KR z) 0)
      (Quot.mk _ ⟨u₁ n, h₁ n⟩ : DR.TriClass xR yR vR) := fun n =>
    ⟨h₁ n, rfl, fun z hz => ((h (σ n)).contMDiffAt_factors (hm n) (hval n) (hsmball n)
      hz).fst.contMDiffWithinAt, heq₁ n⟩
  refine false_of_switched_triangle ΔR hij hjl hil hp hp' hadm hw hbase hP₀ hKR hd₁ hd₂ hd₃
    hstart₁ hstart₂ hreg ΔL hij' hjl' hil' hadmL hfree' hq hC₀ hQ hQ₁ hQ₂ hQ₃ hM hMoff hQC₀
    (U := fun n => {q | χ (σ n) q ≠ 1}) (fun V hV hQV => hσm.tendsto_atTop.eventually (hχ V hV hQV))
    hs hfree (fun n μ hμ => ?_) (u := u₁) (fun n => ⟨h₁ n, rfl⟩) (fun G n => ?_)
    (c := c) (fun n => ?_) fun n z hz hc => ?_
  · rw [(Polygon.existsUnique_isTriangleIndex ha hb hc hab hbc hac _).unique hμ (hμR n)]
    exact hneg n
  · obtain ⟨T', hT'⟩ := hfam n
    exact ΔR.triangle_energy_ne_top G hij hjl hil (hP₀ 0) (hP₀ 1) (hP₀ 2) hT' (hu₁ n)
  · obtain ⟨T', hT'⟩ := hfam n
    exact ⟨fun z _ => hcI n z,
      (ΔR.triangle_regularity hij hjl hil (hP₀ 0) (hP₀ 1) (hP₀ 2) hT' (hu₁ n)).1, heq₁ n⟩
  · by_cases hC : diskExtension (u₂ n) z ∈ C₀
    exacts [Or.inl ⟨hcne n z hc, hC⟩,
      Or.inr (hΩ x' y' v' (u₂ n) (h₂ n) (hhol n) (hout n) z hz hC)]

/-- **The left class.**  Eventually, the circles and places renumbered, every triangle in a class
avoiding the confining points, from pairs of right starts and left vertices, has a left class with
its multiplicities outside the image of the piece and at the confining points, and at most its
index. -/
theorem eventually_exists_leftClass {n₀ : ℕ} (hn : DR.d + DL.d = n₀)
    {A' B' C' : Fin n₀ → Circle → DL.Surface}
    (hA : ∃ σ : Fin n₀ ≃ Fin (DR.d + DL.d), ∀ o, range (A' o) = range (A (σ o)))
    (hB : ∃ σ : Fin n₀ ≃ Fin (DR.d + DL.d), ∀ o, range (B' o) = range (B (σ o)))
    (hC : ∃ σ : Fin n₀ ≃ Fin (DR.d + DL.d), ∀ o, range (C' o) = range (C (σ o))) :
    ∀ᶠ n in atTop, ∀ (xR : DR.Generator iR jR) (yR : DR.Generator jR lR), Start xR yR →
      (∀ r ∈ points xR.1, r ∈ e.source) → (∀ r ∈ points yR.1, r ∈ e.source) →
      ∀ (x' : DL.Generator iL jL) (y' : DL.Generator jL lL),
      (∀ r ∈ points x'.1, r ∈ U) → (∀ r ∈ points y'.1, r ∈ U) →
      ∀ (x y v : SymmetricProductSpace DL.Surface n₀)
        (c : TriangleClass (torus (range ∘ A')) (torus (range ∘ B')) (torus (range ∘ C')) x y v),
      x = castTuple hn (gluePair e (xR.1, x'.1)) → y = castTuple hn (gluePair e (yR.1, y'.1)) →
      IsWFreeTriangle wN c →
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin n₀ → ℂ) (fun z => castStructure hn (J n z)) c,
      ∃ (vR : DR.Generator iR lR) (v' : DL.Generator iL lL) (χ : DL.TriClass x' y' v'),
        v = castTuple hn (gluePair e (vR.1, v'.1)) ∧ (∀ r ∈ points vR.1, r ∈ e.source) ∧
        (∀ r ∈ points v'.1, r ∈ U) ∧
        (∀ q, (q ∉ e.target ∨ q ∈ range wN) →
          (∀ o, q ∉ range (A' o) ∧ q ∉ range (B' o) ∧ q ∉ range (C' o)) →
          q ∉ ⋃ a, familySet DL.curve a →
          ∀ m, IsTriangleMultiplicity q c m → IsTriangleMultiplicity q χ m) ∧
        ∀ μ ν, IsTriangleIndex (range ∘ A') (range ∘ B') (range ∘ C') c μ →
          IsTriangleIndex (range ∘ DL.curve iL) (range ∘ DL.curve jL) (range ∘ DL.curve lL) χ ν →
          ν ≤ μ := by
  classical
  have : Finite (DR.Generator iR jR) := (DR.pair iR jR hij).finite_generator
  have : Finite (DR.Generator jR lR) := (DR.pair jR lR hjl).finite_generator
  refine eventually_all.2 fun xR => eventually_all.2 fun yR => ?_
  by_cases hok : Start xR yR ∧ (∀ r ∈ points xR.1, r ∈ e.source) ∧ ∀ r ∈ points yR.1, r ∈ e.source
  swap
  · exact Eventually.of_forall fun n hs hxR hyR => absurd ⟨hs, hxR, hyR⟩ hok
  filter_upwards [eventually_zero_le_rightIndex ΔR hij hjl hil hp hp' hadm hw hbase hP₀ hKR hd₁ hd₂
    hd₃ hstart₁ hstart₂ hreg ΔL hij' hjl' hil' hadmL h hwR hconf hwN hχI hχsm hscale hC₀ hQ hQ₁
    hQ₂ hQ₃ hM hMoff hQC₀ hχ hΩ hok.1 hok.2.1 hok.2.2] with n hev
  intro _ hxR hyR x' y' hx' hy' x y v c hx hy hfree u hu
  subst hn hx hy
  obtain ⟨σA, hσA⟩ := hA
  obtain ⟨σB, hσB⟩ := hB
  obtain ⟨σC, hσC⟩ := hC
  have eA : range ∘ A' = (range ∘ A) ∘ σA := funext hσA
  have eB : range ∘ B' = (range ∘ B) ∘ σB := funext hσB
  have eC : range ∘ C' = (range ∘ C) ∘ σC := funext hσC
  have tA : torus (range ∘ A') = torus (range ∘ A) := eA ▸ torus_comp_perm _ σA
  have tB : torus (range ∘ B') = torus (range ∘ B) := eB ▸ torus_comp_perm _ σB
  have tC : torus (range ∘ C') = torus (range ∘ C) := eC ▸ torus_comp_perm _ σC
  have hiff : ∀ {x y v} {f}, IsWhitneyTriangle (torus (range ∘ A')) (torus (range ∘ B'))
      (torus (range ∘ C')) x y v f ↔ IsWhitneyTriangle (torus (range ∘ A)) (torus (range ∘ B))
      (torus (range ∘ C)) x y v f := fun {x y v f} => by rw [tA, tB, tC]
  obtain ⟨ψ, hψ⟩ := exists_class_of_eq tA tB tC c
  obtain ⟨hW, hcls, hsm, hhol⟩ := id hu
  have hfreeψ : IsWFreeTriangle wN ψ := fun o k =>
    ⟨fun ⟨f, hf, he, hk⟩ => (hfree o k).1 ⟨f, hiff.2 hf, (hψ f (hiff.2 hf) hf).2 he, hk⟩,
      fun hk => by
        obtain ⟨f, hf, he, hm⟩ := (hfree o k).2 hk
        exact ⟨f, hiff.1 hf, (hψ f hf (hiff.1 hf)).1 he, hm⟩⟩
  obtain ⟨vR, v', u₁, u₂, h₁, h₂, μR, μL, hv, hm, hval, -, hout, h0, -, hμL, hμ⟩ :=
    hev x' y' hx' hy' v ψ hfreeψ u ⟨hiff.1 hW, (hψ u hW _).1 hcls, hsm, hhol⟩
  subst hv
  refine ⟨vR, v', Quot.mk _ ⟨u₂, h₂⟩, rfl, ?_, ?_, fun q hq hqA hqL k hk => ?_,
    fun μ ν hμc hν => ?_⟩
  · exact h₁.2.2.1 ⟨Complex.I, by simp⟩ rfl ▸ (hm _).1
  · exact h₂.2.2.1 ⟨Complex.I, by simp⟩ rfl ▸ (hm _).2
  · rcases hq with hq | ⟨o, rfl⟩
    · rw [← hcls] at hk
      exact isTriangleMultiplicity_of_gluePair hW h₂ (fun z => (hm z).1) hval hq hqA
        (fun o => ⟨DL.notMem_circle hqL iL o, DL.notMem_circle hqL jL o, DL.notMem_circle hqL lL o⟩)
        hk
    · rw [(hfree o k).1 hk]
      exact Stab.isTriangleMultiplicity_zero_of_notMem h₂ fun z hz =>
        (hout z _ hz).2 (mem_range_self o)
  · obtain ⟨ha, hb, hc, hab, hbc, hac⟩ := (h n).familiesL
    obtain ⟨hA', hB', hC', hAB, hBC, hAC⟩ := (h n).families
    rw [(Polygon.existsUnique_isTriangleIndex ha hb hc hab hbc hac _).unique hν hμL]
    obtain ⟨f, hf, he, hi⟩ := hμc
    have := hasTriangleIndex_renumber σA.symm σB.symm σC.symm hi
    simp only [eA, eB, eC, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at this
    have heq := (Polygon.existsUnique_isTriangleIndex hA' hB' hC' hAB hBC hAC _).unique hμ
      ⟨f, hiff.1 hf, (hψ f hf (hiff.1 hf)).1 he, this⟩
    omega

end FloerTheory.BorderedUniqueness

end
