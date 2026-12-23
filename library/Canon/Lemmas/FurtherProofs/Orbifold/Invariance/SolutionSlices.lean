/-
Slices for the classes of solutions near a solution with a gap, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.NearZeros
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.SliceFirstOrder
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.SliceLinearization
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.TranslateDistance
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.SobolevGap

/-!
# Slices near a solution over orbifolds

Let the metrics of a family of equations on a four-orbifold with cylindrical ends differ on a
compact set only.  Near a solution with a gap the classes of solutions are the small zeros of the
equation with gauge fixing.  This gives a slice for each map which is this equation.

## Main results

* `FurtherProofs.Orbifold.Problem.SolutionSpace.exists_isTranslateChart`: the small zeros are
  a chart.
* `FurtherProofs.Orbifold.Problem.SolutionSpace.exists_isSlice`: slices.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot (ImaginaryForm IsPart IsTranslateChart toForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

/-- A neighbourhood of zero as a chart. -/
private theorem isTranslateChart_interior {X F Y G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [PseudoEMetricSpace Y] [Group G] [MulAction G Y]
    {t : X → Y → Prop} {z : Y} {Ψ : X → F} (hΨ : ContDiff ℝ 1 Ψ) {N : Set X} (hN : N ∈ 𝓝 0)
    (h1 : ∀ x ∈ N, Ψ x = 0 → ∃ y, t x y) {C : ℝ≥0}
    (h2 : ∀ x x' y y', t x y → t x' y' → edist y y' ≤ C * edist x x')
    (h3 : ∀ U ∈ 𝓝 (0 : X), ∀ᶠ y in 𝓝 z, ∃ x ∈ U, Ψ x = 0 ∧ ∃ g : G, t x (g • y))
    (h4 : ∀ x ∈ N, ∀ x' ∈ N, Ψ x = 0 → Ψ x' = 0 → ∀ (g : G) y, t x y → t x' (g • y) → x = x') :
    IsTranslateChart G t z Ψ (interior N) where
  isOpen := isOpen_interior
  zero_mem := mem_interior_iff_mem_nhds.2 hN
  contDiffOn := hΨ.contDiffOn
  exists_of_eq_zero x hx := h1 x (interior_subset hx)
  edist_le := ⟨C, fun x _ x' _ => h2 x x'⟩
  eventually_exists := h3
  eq_of_smul x hx x' hx' := h4 x (interior_subset hx) x' (interior_subset hx')

/-- An operator in each neighbourhood of another one. -/
private theorem eq_of_forall_mem_nhds {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A B : X →L[ℝ] Y} (h : ∀ N ∈ 𝓝 A, B ∈ N) : B = A :=
  by_contra fun h1 => h {B}ᶜ (isOpen_compl_singleton.mem_nhds (Ne.symm h1)) rfl

/-- An operator as a part of itself. -/
private theorem isPart_prodMap_id {A X Y G : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : A × X →L[ℝ] Y × G) :
    IsPart ((ContinuousLinearMap.id ℝ A).prodMap (.id ℝ X))
      ((ContinuousLinearMap.id ℝ Y).prodMap (.id ℝ G)) L L := .id L

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Φ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} (W : F.Ends N ε)

namespace Problem.SolutionSpace

variable [I.Boundaryless] {P : Problem F.theory Λ Φ} {Q : Λ → Perturbation F}
  (hQ : ∀ l, (Q l).toFun = P.term l) (hG : MetricFrame.IsSmoothFamily P.metric) {K : Set M}
  (hK : IsCompact K) (h1 : ∀ l, ∀ x ∉ K, (P.metric l).toFun x = 1) {S : Set (Λ × (M → FormSpace))}
  [P.IsInvariant S] (z : P.SolutionSpace S) {C D : ℝ≥0} (hC : F.HasGap z.field C)
  {Ψ : Λ × F.imaginaryForms.jets → Lp (ImaginaryForm 4) 2 T.volume × Φ}
  (hΨ : P.IsSliceMap (z.parameter, z.field) Ψ)
include W hQ hG hK h1 hC hΨ

/-- **Small zeros as a chart** for the classes of solutions near a solution with a gap. -/
theorem exists_isTranslateChart [T2Space M] [J.Boundaryless]
    (hD : ∀ᶠ l in 𝓝 z.parameter, (Q l).majorant.bound ≤ D) (hd : ContDiff ℝ 1 Ψ)
    (hS : ∀ᶠ x : Λ × F.imaginaryForms.jets in 𝓝 0, ∀ y, F.theory.IsTranslate
      (z.parameter, z.field) x y → P.IsSolution y → y ∈ S) :
    ∃ U, IsTranslateChart F.boundedGaugeGroup (fun (x : Λ × F.imaginaryForms.jets)
      (y : P.SolutionSpace S) =>
      F.theory.IsTranslate (z.parameter, z.field) x (y.parameter, y.field)) z Ψ U := by
  have hτ := W.isEndSystem
  obtain ⟨χ, hχ⟩ := hτ.exists_isSlowCutoff
  obtain ⟨B, hB⟩ := hτ.exists_isSobolevPiece_univ
  have hB' := F.imaginaryForms.isEmbedded hB
  have hA := z.isSolution.isField.1
  obtain ⟨r, hr, h2⟩ := exists_eventually_eq hG hK h1 hχ hA z.parameter hB' fun φ hφ =>
    hC.eLpNorm_four_le hB hA.2 hφ
  have h2 := h2.self_of_nhds
  have h3 : ∀ᶠ x : Λ × F.imaginaryForms.jets in 𝓝 0, ‖x.2‖ < r :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_lt_const (NNReal.coe_pos.2 hr)
  obtain ⟨N, hN, h4⟩ := eventually_iff_exists_mem.1
    (((hΨ.eventually_exists_isSolution W hQ hG hK h1 z.isSolution hC hD).and hS).and h3)
  refine ⟨_, isTranslateChart_interior hd hN (fun x hx h0 => ?_) (C := max 1 (B + 1))
    (fun x x' y y' => edist_le_of_isTranslate (𝒯 := F.theory) hB')
    (fun U hU => eventually_exists_isTranslate hQ hG hK h1 W z hC (eventually_intertwinesUpTo hD) hΨ
      hU)
    fun x hx x' hx' h0 h0' g y ⟨v, hv, hy⟩ ⟨v', hv', hy'⟩ => ?_⟩
  · obtain ⟨⟨h5, h6⟩, -⟩ := h4 x hx
    obtain ⟨w, hw, hs, -⟩ := h5 h0
    exact ⟨⟨_, hs, h6 _ ⟨w, hw, rfl⟩ hs⟩, w, hw, rfl⟩
  · obtain ⟨⟨h5, -⟩, h6⟩ := h4 x hx
    obtain ⟨⟨h7, -⟩, h8⟩ := h4 x' hx'
    obtain ⟨w, hw, -, hf⟩ := h5 h0
    obtain ⟨w', hw', -, hf'⟩ := h7 h0'
    obtain rfl := hw.section_eq hv
    obtain rfl := hw'.section_eq hv'
    have h9 : x.1 = x'.1 := add_left_cancel (a := z.parameter)
      ((congrArg Prod.fst hy).symm.trans (congrArg Prod.fst hy'))
    have h10 := (exists_smul_eq_iff.1 ⟨g, rfl⟩ : y.parameter = (g • y).parameter ∧
      F.IsGaugeEquivalent y.field (g • y).field).2
    rw [show y.field = z.field + fun p => toForm (w p) from congrArg Prod.snd hy,
      show (g • y).field = z.field + fun p => toForm (w' p) from congrArg Prod.snd hy'] at h10
    exact Prod.ext h9 (h2 x.2 x'.2 w w' hw hw' h6.le h8.le hf hf' h10)

/-- **Slices near a solution with a gap.** -/
theorem exists_isSlice [T2Space M] [J.Boundaryless] [FiniteDimensional ℝ Λ]
    (hD : ∀ᶠ l in 𝓝 z.parameter, (Q l).majorant.bound ≤ D) (hd : ContDiff ℝ 1 Ψ)
    (hS : ∀ᶠ x : Λ × F.imaginaryForms.jets in 𝓝 0, ∀ y,
      F.theory.IsTranslate (z.parameter, z.field) x y → P.IsSolution y → y ∈ S)
    (hL : ∀ y : P.SolutionSpace S, P.IsLinearization (y.parameter, y.field)
      (P.linearization (y.parameter, y.field))) :
    ∃ U, P.IsSlice (F.sliceSpaces hG hK h1) F.boundedGaugeGroup
      (fun y : P.SolutionSpace S => (y.parameter, y.field)) z Ψ U := by
  have hτ := W.isEndSystem
  obtain ⟨χ, hχ⟩ := hτ.exists_isSlowCutoff
  obtain ⟨B, hB⟩ := hτ.exists_isSobolevPiece_univ
  have hB' := F.imaginaryForms.isEmbedded hB
  have hA := z.isSolution.isField.1.1
  have hmem {N : Set (Λ × F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Φ)}
      (hN : N ∈ 𝓝 (fderiv ℝ Ψ 0)) : ∀ᶠ x : Λ × F.imaginaryForms.jets in 𝓝 0,
        ∀ y : P.SolutionSpace S, F.theory.IsTranslate (z.parameter, z.field) x
          (y.parameter, y.field) → P.linearization (y.parameter, y.field) ∈ N := by
    filter_upwards [hΨ.eventually_linearization_mem hd hG hK h1 hA hB' hN] with x hx y ⟨w, hw, hy⟩
    exact hx w _ hw ((congrArg (P.IsLinearization · (P.linearization (y.parameter, y.field))) hy).mp
      (hL y))
  have hz : P.linearization (z.parameter, z.field) = fderiv ℝ Ψ 0 :=
    eq_of_forall_mem_nhds fun N hN => (hmem hN).self_of_nhds z (F.theory.isTranslate_zero _)
  obtain ⟨U, hU⟩ := exists_isTranslateChart W hQ hG hK h1 z hC hΨ hD hd hS
  exact ⟨U, {
    toIsTranslateChart := hU
    isLinearization := hL z
    isPart := by
      rw [hz]
      exact isPart_prodMap_id _
    eventually_linearization_mem := fun N hN => by
      rw [hz] at hN
      exact (hmem hN).mono fun x hx _ y hy => hx y hy
    eventually_inner_le := fun k hk c hc => eventually_inner_le hG hK h1 hχ
      (fun l B hB x => by rw [← hQ, (Q l).apply_zero x hB]) z hC (hL z) hk hc }⟩

end Problem.SolutionSpace

end FurtherProofs.Orbifold
