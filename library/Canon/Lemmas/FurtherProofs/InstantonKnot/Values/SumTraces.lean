/-
Numbers of products of surfaces of genus one and two with a torus, and their limits.
-/
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.FlatSlices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.Metric
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.OddLine
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.OddSlice
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.SphereNumbers
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.TwistedSums
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.RegularMetrics
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.ProductTorus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.PointLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.SurfaceNumbers
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.TorusTraces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.TorusPair
import Canon.Lemmas.Surface.PuncturedPlaneSphere

/-!
# Traces with known limits

The closed sums of discs and tori with a hole, times a torus, are the products of surfaces of genus
zero, one and two with the torus.  The numbers of the sphere are known.  So those of the other
surfaces have limits for long necks, and they are traces on instanton homology.

## Main result

* `FurtherProofs.InstantonKnot.exists_areTwistedTraces`: the traces and the limits.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Real Quaternion
open Set Module Manifold Metric Function Filter BoundaryCoordinates SphereFourDiscs HeegaardFloer
open FurtherProofs.PropertyP (originCoordinates ball_subset_originCoord_target FormSpace)
open InstantonFloer.Admissible
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.InstantonKnot

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  Canon.Models.RiemannSphereOnePoint.sphere_isManifold
  Canon.Models.RiemannSphereOnePoint.sphere_riemannSurface

/-! ### The halves -/

section Halves

variable {g : FlatTorus 2 → Matrix (Fin 2) (Fin 2) ℂ} (hg : IsLineField (𝓡 2) g)
  {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X] {m : ℕ}
  {c : BoundaryCoordinates X m} {i : Fin m} (hc : ball 0 2 ⊆ (c.coord i).target)
  {f : holedSurface c i → FlatTorus 2} (hf : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ f)
include hc hf

/-- The left halves. -/
private theorem exists_left (hfS : ∀ (S : HoledMetric c i (1 / 16) 1) (p : ℝ × FlatTorus 1),
    -2 < 1 * p.1 → f (S.map p) = 0) :
    ∃ (S : HoledMetric c i (1 / 16) 1)
      (L : Half (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface c i × FlatTorus 2) (lineSlice hg) 1),
      S.IsHalf (fun _ => .single 0 0 1) f L := by
  have h := (closedBall_exp_subset le_rfl).trans hc
  obtain ⟨S⟩ := nonempty_holedMetric (ε := 1) (by norm_num) h (one_mul 1)
  exact ⟨S, S.exists_isHalf (one_mul 1) (by norm_num) h hg (Q := fun _ => .single 0 0 1)
    ⟨fun _ _ => contMDiff_const, fun _ => ⟨_, projectsOnto_single 0⟩⟩ (fun _ _ => rfl) hf
    fun p hp => hfS S p (by linarith)⟩

/-- The right halves: the line turns once around the hole. -/
private theorem exists_right (hfS : ∀ (S : HoledMetric c i (1 / 16) (-1)) (p : ℝ × FlatTorus 1),
    -2 < -1 * p.1 → f (S.map p) = 0) :
    ∃ (S : HoledMetric c i (1 / 16) (-1)) (Q : holedSurface c i → Matrix (Fin 2) (Fin 2) ℂ)
      (L : Half (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface c i × FlatTorus 2) (lineSlice hg) (-1)),
      S.IsCollarLine Q ∧ S.IsHalf Q f L := by
  have h := (closedBall_exp_subset le_rfl).trans hc
  obtain ⟨S⟩ := nonempty_holedMetric (ε := -1) (by norm_num) h (by norm_num)
  obtain ⟨Q, hQ⟩ := S.exists_isCollarLine (by norm_num) (by norm_num) h
  exact ⟨S, Q, (S.exists_isHalf (by norm_num) (by norm_num) h hg hQ.isLineField
    (fun p hp => hQ.apply_map p hp) hf fun p hp => hfS S p (by linarith)).imp fun L hL =>
      ⟨hQ, hL⟩⟩

end Halves

private instance {n : ℕ} : ConnectedSpace (FlatTorus n) :=
  inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin n)))

private instance {g : FlatTorus 2 → Matrix (Fin 2) (Fin 2) ℂ} {hg : IsLineField (𝓡 2) g} :
    ConnectedSpace (lineSlice hg).Slice :=
  inferInstanceAs (ConnectedSpace (FlatTorus 1 × FlatTorus 2))

private instance : ConnectedSpace (holedSurface originCoordinates 0 × FlatTorus 2) := by
  have h := (isConnected_range (continuous_coverMap (annulusPlane_subset 0))).union
    (range_coverMap_inter ▸ range_nonempty _)
    (isConnected_range (continuous_coverMap (annulusPlane_subset 1)))
  rw [range_coverMap_union] at h
  exact connectedSpace_iff_univ.2 h

/-! ### The flat connections on the halves -/

variable {g : FlatTorus 2 → Matrix (Fin 2) (Fin 2) ℂ} {x₀ : FlatTorus 2}
  (hg : IsLineOf (𝓡 2) {x₀} g)

/-- The flat connections on a half. -/
private theorem hasFlatNumber_of_isFlatSystem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
    [ConnectedSpace X] {ε : ℝ} {L : Half I X (lineSlice hg.toIsLineField) ε}
    {a : {a // (lineSlice hg.toIsLineField).term.IsCritical a}} {ι : Type*} [Fintype ι]
    [Nonempty ι] {A : ι → X → FormSpace} (hA : (L.ends.endAt (.inl ())).IsFlatSystem a.1 A) :
    L.HasFlatNumber ⟦a⟧ (Fintype.card ι) ∧ L.HasFlatSlice a.1 := by
  have := L.sigmaCompactSpace
  have h := Half.hasFlatNumber rfl (hasOddOrbits_lineSlice hg) hA
  exact ⟨h, Half.hasFlatSlice h.isRegularUpTo (isParallel_lineSlice _) hA⟩

/-! ### The closed sums -/

variable {o₀ : ∀ N : FloerSlice, N.datum.Signs} (ho₀ : ∀ N : FloerSlice, N.IsOfficial (o₀ N))
  (hσ : ∀ {ι κ : Type} [Finite ι] [Finite κ] {N : ι → FloerSlice} {N' : κ → FloerSlice}
    {X : Bordism N N'} (m : X.Model) {r : ι → ℕ} {r' : κ → ℕ}, Injective r → Injective r' →
    ∀ Q : Perturbation m.bundle, Nonempty (Bordism.SignSystem m.ends Q o₀ r r'))
  (hS : ∀ N : FloerSlice, ∃ η d τ, N.HasOfficialSigns η d (o₀ N) ∧
    Official.IsCarried N.orientation d τ)
include ho₀ hσ hS

section Sums

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  [RiemannSurface X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {m n : ℕ}
  {c : BoundaryCoordinates X m} {i : Fin m} {d : BoundaryCoordinates Y n} {j : Fin n}
  [MeasurableSpace (holedSurface c i × FlatTorus 2)] [BorelSpace (holedSurface c i × FlatTorus 2)]
  [MeasurableSpace (holedSurface d j × FlatTorus 2)] [BorelSpace (holedSurface d j × FlatTorus 2)]
  {L : Half (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface c i × FlatTorus 2) (lineSlice hg.toIsLineField) 1}
  {R : Half (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface d j × FlatTorus 2) (lineSlice hg.toIsLineField)
    (-1)}

omit ho₀ hσ hS in
/-- The anti-self-dual connections on a closed sum have limits, and the index is four. -/
private theorem eventually_isProperAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {B : Type} [TopologicalSpace B]
    [ChartedSpace H B] [IsManifold I ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
    [MeasurableSpace (B × FlatTorus 2)] [BorelSpace (B × FlatTorus 2)]
    {Z : ClosedSum (I.prod (𝓡 2)) (B × FlatTorus 2) L R} {γ : ℝ × FlatTorus 1 → B}
    {Q : B → Matrix (Fin 2) (Fin 2) ℂ} {f : B → FlatTorus 2} (hZ : Z.IsProduct γ Q f)
    (h : Z.HasIndexFour) : ∀ᶠ n in atTop,
      ((0 : Perturbation (Z.bundle n)).family Unit).IsProperAt () ∧
        ∃ A, (Z.bundle n).IsConnection A ∧
          (0 : Perturbation (Z.bundle n)).problem.HasDimension ((), A) 4 := by
  obtain ⟨x⟩ : Nonempty B := ConnectedSpace.toNonempty
  refine .of_forall fun n => ?_
  have h0 := (Z.bundle n).isConnection_zero
  refine ⟨Family.isProperAt_of_charge_lt (Perturbation.family_term 0)
    ((hZ.consistsOf n).isOfLine.isOddTorus_fibre hZ.isLineField hg x).source_ne_univ ?_ (),
    0, h0, h.hasDimension h0⟩
  have h1 : (2 * π ^ 2)⁻¹ * _ = (1 / 2 : ℝ) := h.charge_eq h0
  rw [inv_mul_eq_iff_eq_mul₀ (by positivity)] at h1
  rw [h1]
  nlinarith [Real.pi_pos]

variable {X₀ Y₀ : Type} [TopologicalSpace X₀] [ChartedSpace ℂ X₀]
  [RiemannSurface X₀] [TopologicalSpace Y₀] [ChartedSpace ℂ Y₀] [RiemannSurface Y₀] {m₀ n₀ : ℕ}
  {c₀ : BoundaryCoordinates X₀ m₀} {i₀ : Fin m₀} {d₀ : BoundaryCoordinates Y₀ n₀} {j₀ : Fin n₀}
  [MeasurableSpace (holedSurface c₀ i₀ × FlatTorus 2)]
  [BorelSpace (holedSurface c₀ i₀ × FlatTorus 2)]
  [MeasurableSpace (holedSurface d₀ j₀ × FlatTorus 2)]
  [BorelSpace (holedSurface d₀ j₀ × FlatTorus 2)]
  {L₀ : Half (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface c₀ i₀ × FlatTorus 2)
    (lineSlice hg.toIsLineField) 1}
  {R₀ : Half (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface d₀ j₀ × FlatTorus 2) (lineSlice hg.toIsLineField)
    (-1)}

/-- The numbers of closed sums over twisted surfaces. -/
private theorem exists_hasNumbers {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [FiniteDimensional ℝ E₀] [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type} [TopologicalSpace H₀]
    {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless] {M₀ : Type} [TopologicalSpace M₀]
    [ChartedSpace H₀ M₀] [IsManifold I₀ ∞ M₀] [T2Space M₀] [CompactSpace M₀] [MeasurableSpace M₀]
    [BorelSpace M₀] {S₀ : ClosedSum I₀ M₀ L₀ R₀} (h₀ : S₀.HasIndexFour) (hE₀ : finrank ℝ E₀ = 4)
    {a b : {a // (lineSlice hg.toIsLineField).term.IsCritical a}}
    (hL₀ : L₀.HasFlatSlice a.1) (hR₀ : R₀.HasFlatSlice b.1)
    (hL : L.HasFlatSlice a.1) (hR : R.HasFlatSlice b.1) {k : ℕ} (h : HasTwistedSum L R k) :
    ∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℝ, ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B)
      (_ : MeasurableSpace (B × FlatTorus 2)) (_ : BorelSpace (B × FlatTorus 2))
      (Z : ClosedSum (𝓘(ℝ, ℂ).prod (𝓡 2)) (B × FlatTorus 2) L R) (p q : ℕ → ℝ),
      Z.HasNumbers p q ∧ (∀ᶠ n in atTop,
        ((0 : Perturbation (Z.bundle n)).family Unit).IsProperAt () ∧
          ∃ A, (Z.bundle n).IsConnection A ∧
            (0 : Perturbation (Z.bundle n)).problem.HasDimension ((), A) 4) ∧
      ∀ᶠ n in atTop, AreTwistedTraces k (p n) (q n) := by
  obtain ⟨B, _, _, _, _, _, _, Z, γ, Q, f, hZ, hk, hb⟩ := h
  have := hk.isOfType.compactSpace
  have := hk.isOfType.connectedSpace
  have h1 : Z.HasIndexFour := .of_hasFlatSlice h₀ hE₀ (by simp) (by simp) (by simp)
    (isRegular_lineSlice hg) hL₀ hR₀ hL hR
  obtain ⟨p, q, h2⟩ := h1.exists_hasNumbers (hasOddOrbits_lineSlice hg)
  exact ⟨B, _, _, inferInstance, inferInstance, inferInstance, inferInstance, _, inferInstance, Z,
    p, q, h2, eventually_isProperAt hg hZ h1,
    hZ.eventually_areTwistedTraces ho₀ hσ hS h1 hb hg hk h2⟩

end Sums

/-- **The numbers of the closed sums** are traces, and they have limits. -/
theorem exists_areTwistedTraces : ∃ p₁ q₁ p₂ q₂ p₃ q₃ : ℕ → ℝ,
    (∀ᶠ n in atTop, AreTwistedTraces 1 (p₁ n) (q₁ n)) ∧
    (∀ᶠ n in atTop, AreTwistedTraces 1 (p₂ n) (q₂ n)) ∧
    (∀ᶠ n in atTop, AreTwistedTraces 2 (p₃ n) (q₃ n)) ∧
    Tendsto (fun n => |p₁ n|) atTop (𝓝 8) ∧ Tendsto (fun n => |p₃ n|) atTop (𝓝 32) ∧
    Tendsto (fun n => q₃ n / p₃ n - (q₁ n / p₁ n + q₂ n / p₂ n)) atTop (𝓝 1) := by
  obtain ⟨f, hf, hf', hg⟩ := exists_squareLine_pair 0
  obtain ⟨U, hU⟩ := (isOfLine_oddTorus (LineBundle.isOfLine hf hf')).exists_isLineBy
  let _ : MeasurableSpace (holedSurface oneDisc 0 × FlatTorus 2) := borel _
  have : BorelSpace (holedSurface oneDisc 0 × FlatTorus 2) := ⟨rfl⟩
  let _ : MeasurableSpace (holedSurface originCoordinates 0 × FlatTorus 2) := borel _
  have : BorelSpace (holedSurface originCoordinates 0 × FlatTorus 2) := ⟨rfl⟩
  have h0 : ball 0 2 ⊆ (oneDisc.coord 0).target :=
    (subset_univ _).trans_eq (shiftChart_target _).symm
  have h0' := ball_subset_originCoord_target
  -- the halves
  obtain ⟨S₁, L₁, hL₁⟩ := exists_left hg.toIsLineField h0 (f := fun _ => 0) contMDiff_const
    fun _ _ _ => rfl
  obtain ⟨S₂, L₂, hL₂⟩ := exists_left hg.toIsLineField (i := 0) h0' contMDiff_handleShift
    fun S p hp => handleShift_map (by norm_num) le_rfl S hp
  obtain ⟨T₁, Q₁, R₁, hQ₁, hR₁⟩ := exists_right hg.toIsLineField h0 (f := fun _ => 0)
    contMDiff_const fun _ _ _ => rfl
  obtain ⟨T₂, Q₂, R₂, hQ₂, hR₂⟩ := exists_right hg.toIsLineField (i := 0) h0' contMDiff_handleShift
    fun S p hp => handleShift_map (by norm_num) le_rfl S hp
  -- flat connections on them
  obtain ⟨a, ha⟩ := exists_isFlatLimit hg.toIsLineField hU (c := fun _ => 1) contMDiff_const
    (by simp)
  obtain ⟨b, hb⟩ := exists_isFlatLimit hg.toIsLineField hU
    (c := fun y => conj (FlatTorus.torusPhase (fun _ => 1) y))
    ((FlatTorus.contMDiff_iff_contDiff_comp_proj _).2
      (Complex.conjCLE.contDiff.comp (FlatTorus.contDiff_torusPhase _)))
    fun y => by simp [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      FlatTorus.norm_torusPhase]
  have hv : (Pi.single 0 1 : Fin 2 → ℂ) = ![1, 0] := by
    ext i
    fin_cases i <;> rfl
  have := contractibleSpace_holedSurface_oneDisc
  have hr : (0 : ℝ) < 1 / 16 := by norm_num
  obtain ⟨_, hx₁⟩ := S₁.exists_isFlatSystem hU (v := fun _ => Pi.single 0 1)
    (fun _ => contMDiff_const) (fun _ => projectsOnto_single 0) (fun _ _ => hv) hL₁.frame_eq
    (by simpa using hL₁.consistsOf) hL₁.endAt_map ha
  obtain ⟨_, hx₂⟩ := S₂.exists_isFlatSystem_handle hr le_rfl hU (v := fun _ => Pi.single 0 1)
    (fun _ => contMDiff_const) (fun _ => projectsOnto_single 0) (fun _ _ => hv) hL₂.frame_eq
    hL₂.consistsOf hL₂.endAt_map ha
  obtain ⟨v₁, hv₁, hvQ₁, hvT₁⟩ := hQ₁.exists_vector
  obtain ⟨_, hy₁⟩ := T₁.exists_isFlatSystem hU hv₁ hvQ₁ (fun p hp => hvT₁ p (by linarith))
    hR₁.frame_eq (by simpa using hR₁.consistsOf) hR₁.endAt_map hb
  obtain ⟨v₂, hv₂, hvQ₂, hvT₂⟩ := hQ₂.exists_vector
  obtain ⟨_, hy₂⟩ := T₂.exists_isFlatSystem_handle hr le_rfl hU hv₂ hvQ₂
    (fun p hp => hvT₂ p (by linarith)) hR₂.frame_eq hR₂.consistsOf hR₂.endAt_map hb
  obtain ⟨hx₁, hx₁'⟩ := hasFlatNumber_of_isFlatSystem hg hx₁
  obtain ⟨hx₂, hx₂'⟩ := hasFlatNumber_of_isFlatSystem hg hx₂
  obtain ⟨hy₁, hy₁'⟩ := hasFlatNumber_of_isFlatSystem hg hy₁
  obtain ⟨hy₂, hy₂'⟩ := hasFlatNumber_of_isFlatSystem hg hy₂
  -- the sphere
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := connectedSpace_sphere 2
  obtain ⟨i, i', γ, hi⟩ := exists_isTwoDiscs hr S₁ T₁
  obtain ⟨Z, Q, s, hZ, hZi, hZi', hZn, -⟩ := hi.exists_closedSum hL₁ hR₁
  have hZ4 := hi.hasIndexFour hr hf hf' hL₁.frame_eq hQ₁ hZ hZi hZi' hZn
  have hp := hi.hasNumbers hr hf hf' hL₁.frame_eq hQ₁ hZ hZi hZi' hZn
  -- the other closed sums
  obtain ⟨B₁, _, _, _, _, _, _, _, _, Z₁, p₁, q₁, hp₁, hZ₁, h₁⟩ :=
    exists_hasNumbers hg ho₀ hσ hS hZ4 (by simp) hx₁' hy₁' hx₂' hy₁'
      (hasTwistedSum_left hg hr le_rfl h0 Surface.isOfType_onePoint_complex hL₂ hR₁ hQ₁)
  obtain ⟨B₂, _, _, _, _, _, _, _, _, Z₂, p₂, q₂, hp₂, hZ₂, h₂⟩ :=
    exists_hasNumbers hg ho₀ hσ hS hZ4 (by simp) hx₁' hy₁' hx₁' hy₂'
      (hasTwistedSum_right hg hr le_rfl h0 Surface.isOfType_onePoint_complex hL₁ hR₂ hQ₂)
  obtain ⟨B₃, _, _, _, _, _, _, _, _, Z₃, p₃, q₃, hp₃, hZ₃, h₃⟩ :=
    exists_hasNumbers hg ho₀ hσ hS hZ4 (by simp) hx₁' hy₁' hx₂' hy₂'
      (hasTwistedSum_both hg hr le_rfl hL₂ hR₂ hQ₂)
  -- the limits
  have hZp := eventually_isProperAt hg hZ hZ4
  have := L₁.sigmaCompactSpace
  have := L₂.sigmaCompactSpace
  have key {u v : ℕ → ℝ} {c : ℝ} (hu : Tendsto u atTop (𝓝 c))
      (h : Tendsto (fun n => (4 : ℕ) * u n - (1 : ℕ) * v n) atTop (𝓝 0)) :
      Tendsto v atTop (𝓝 (4 * c)) := by
    simpa using (hu.const_mul 4).sub h
  have h8 := key tendsto_const_nhds (hp.tendsto_left hp₁ hx₁ hx₂ hy₁ hZp hZ₁ (by simp) (by simp)
    (by simp) (by simp))
  have h8' := key tendsto_const_nhds (hp.tendsto_right hp₂ hx₁ hy₁ hy₂ hZp hZ₂ (by simp) (by simp)
    (by simp) (by simp))
  have h32 := key h8' (hp₂.tendsto_left hp₃ hx₁ hx₂ hy₂ hZ₂ hZ₃ (by simp) (by simp) (by simp)
    (by simp))
  norm_num at h8 h8' h32
  refine ⟨p₁, q₁, p₂, q₂, p₃, q₃, h₁, h₂, h₃, h8, h32, ?_⟩
  have h := (hp.tendsto_div hp₁ hp₂ hp₃ hZp hZ₁ hZ₂ hZ₃ (by simp) (by simp) (by simp) (by simp) hx₁
    hx₂ hy₁ hy₂ one_pos (by
    filter_upwards [h8.eventually_const_le (by norm_num : (1 : ℝ) < 8),
      h8'.eventually_const_le (by norm_num : (1 : ℝ) < 8),
      h32.eventually_const_le (by norm_num : (1 : ℝ) < 32)] with n h1 h2 h3
    exact ⟨by norm_num, h1, h2, h3⟩)).add_const 1
  rw [zero_add] at h
  exact h.congr fun n => by ring

end FurtherProofs.InstantonKnot
