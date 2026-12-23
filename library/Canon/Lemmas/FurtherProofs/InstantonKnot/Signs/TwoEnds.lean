/-
The cylinder over a slice as a manifold with two ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CylinderEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EitherSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MetricLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SmallerClasses

/-!
# The cylinder as a manifold with two ends

The cylinder over a slice is a manifold with an early and a late end.  Its operators with given
limits are those of the cylinder, up to limits of operators of finite rank.  So the signs of the
operators over the cylinder give coherent signs of the manifold with two ends, for all metrics.

## Main definitions

* `FurtherProofs.InstantonKnot.SliceDatum.UnitForm.atEnds`,
  `FurtherProofs.InstantonKnot.SliceDatum.Label.atEnds`: unit forms and limits at the two ends.

## Main results

* `FurtherProofs.InstantonKnot.SliceDatum.pieces_cylinder_inl`,
  `FurtherProofs.InstantonKnot.SliceDatum.pieces_cylinder_inr`: both ends are cut like the
  cylinder.
* `FurtherProofs.InstantonKnot.SliceDatum.labelClass_atEnds`: **the operators** with given limits.
* `FurtherProofs.InstantonKnot.SliceDatum.exists_cylinderSigns`: **coherent signs** exist.
-/

open scoped Manifold ContDiff BoundedContinuousFunction
open Set Function Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (neckLeft)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Congr

variable {E F E₁ F₁ E₂ F₂ ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] {l : Filter ι} {P P' : ι → Pieces E F (E₁ × E₂) (F₁ × F₂)}
  {𝒟 : Set (E →L[ℝ] F)} {𝒟₁ : Set (E₁ →L[ℝ] F₁)} {𝒟₂ : Set (E₂ →L[ℝ] F₂)}

private theorem isGlueing_of_eq (hP : P' = P) (h : IsGlueing l P 𝒟 𝒟₁ 𝒟₂) :
    IsGlueing l P' 𝒟 𝒟₁ 𝒟₂ := hP ▸ h

private theorem multiplies_of_eq {χ : ℤ} {σ : BorderFunction E F} {σ₁ : BorderFunction E₁ F₁}
    {σ₂ : BorderFunction E₂ F₂} (hP : P' = P) (h : Multiplies l P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂) :
    Multiplies l P' χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂ := hP ▸ h

end Congr

section Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Fintype κ]
  {N : κ → SliceDatum J} {ε : κ → ℝ} {v : ∀ k, (N k).UnitForm}

/-- An operator of Dirac type which splits at the ends has the limits of its parts. -/
private theorem diracOperator_mem_labelClass {W : F.Ends N ε} {x : ∀ k, SliceDatum.Label (v k)}
    {U : Lp (ImaginaryForm 4) 2 T.volume →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (h : ∀ k, IsSplitting atTop (W.pieces k)
      (fun _ => F.imaginaryForms.diracOperator imaginarySymbol U)
      ((F.imaginaryForms.diracOperator imaginarySymbol U).prodMap
        ((N k).line (.const ℝ (x k).term)))) :
    F.imaginaryForms.diracOperator imaginarySymbol U ∈ W.labelClass x 1 := by
  have h1 := W.isEndSystem.mem_endClass_of_isSplitting (Φ := fun k => (W.toEnd k).toEnd)
    (F' := fun k => (N k).bundle.cylinder.imaginaryForms)
    (fun k c => ((N k).bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _)
    (fun k => (W.endAt k).isIdentification.forms.restrict _ _) h
  unfold QuaternionBundle.Ends.labelClass QuaternionBundle.metricOperator
  rw [MetricBundle.metricOperator_one continuous_metricSymbol metricSymbol_one]
  exact h1

end Ends

namespace SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [J.Boundaryless] {N : SliceDatum J}

omit [J.Boundaryless] in
private theorem mem_target_map {ε : ℝ} (hε : ε * ε = 1) {p : ℝ × N.Slice} (hp : 4 < ε * p.1) :
    p ∈ (N.cylinderEnd ε hε).map.target :=
  (N.frame.mem_target_cylinderEnd hε p).2 (by linarith)

/-- **The late end of a cylinder** is cut like the cylinder. -/
theorem pieces_cylinder_inr (h : (1 : ℝ) * 1 = 1) :
    N.cylinder.pieces (.inr 0) = N.cuts 1 h (-2) := by
  funext r
  refine LongNeck.pieces_eq (fun p => ?_) (fun _ => rfl) fun p => Prod.ext ?_ rfl
  · refine (N.cylinder.isEndSystem.neckLeft_lateTimeOn (s := fun p => 1 * p.1) (fun p _ => ?_)
      (fun _ => mem_target_map h) r.2 p).trans ?_
    · show 1 * (p.1 + 1) = 1 * p.1 + 1
      ring
    · show _ = neckLeft ((1 * p.1 + 2 * -2) / r - 1)
      congr 3
      ring
  · show p.1 + 1 * (2 * r + 3) + 1 = p.1 + 1 * (2 * r - 2 * -2)
    ring

/-- **The early end of a cylinder** is cut like the cylinder with times in the other direction. -/
theorem pieces_cylinder_inl (h : (-1 : ℝ) * -1 = 1) :
    N.cylinder.pieces (.inl 0) = N.cuts (-1) h (-2) := by
  funext r
  refine LongNeck.pieces_eq (fun p => ?_) (fun _ => rfl) fun p => Prod.ext ?_ rfl
  · refine (N.cylinder.isEndSystem.neckLeft_lateTimeOn (s := fun p => -1 * p.1) (fun p _ => ?_)
      (fun _ => mem_target_map h) r.2 p).trans ?_
    · show -1 * (p.1 + -1) = -1 * p.1 + 1
      ring
    · show _ = neckLeft ((-1 * p.1 + 2 * -2) / r - 1)
      congr 3
      ring
  · show p.1 + -1 * (2 * r + 3) + -1 = p.1 + -1 * (2 * r - 2 * -2)
    ring

set_option maxSynthPendingDepth 3

private theorem line_eq {ε : ℝ} (hε : ε * ε = 1) (b : ℝ →ᵇ N.ZeroTerm) : N.line b =
    N.bundle.imaginaryPairs.lineOperator (Ψ := N.frame.cylinderEnd ε hε)
      N.bundle.cylinder.imaginaryForms imaginarySymbol
      (imaginaryPair : ImaginaryForm 4 →L[ℝ] pairsIn imaginary (valuesIn 3 imaginary))
      (imaginaryPair.symm : pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ] ImaginaryForm 4) b := by
  unfold SliceDatum.line MetricBundle.lineOperator
  rfl

private theorem lines_eq {ε : ℝ} (hε : ε * ε = 1) (β₀ β₁ : N.ZeroTerm) : N.lines ε β₀ β₁ =
    N.bundle.imaginaryPairs.lineOperators (Ψ := N.frame.cylinderEnd ε hε)
      N.bundle.cylinder.imaginaryForms imaginarySymbol
      (imaginaryPair : ImaginaryForm 4 →L[ℝ] pairsIn imaginary (valuesIn 3 imaginary))
      (imaginaryPair.symm : pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ] ImaginaryForm 4)
      β₀ β₁ := by
  unfold SliceDatum.lines MetricBundle.lineOperators SliceDatum.line MetricBundle.lineOperator
  rfl

/-- An operator over a cylinder far out at one end. -/
private theorem isSplitting_cuts {ε : ℝ} (hε : ε * ε = 1) (a : ℝ) {β₀ β₁ : N.ZeroTerm}
    {K : N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume} (hK : K ∈ N.lines ε β₀ β₁)
    {P : Ioi (0 : ℝ) → Pieces N.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)
      (N.bundle.cylinder.imaginaryForms.jets × N.bundle.cylinder.imaginaryForms.jets)
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume ×
        Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)} (hP : P = N.cuts ε hε a) :
    IsSplitting atTop P (fun _ => K) (K.prodMap (N.line (.const ℝ β₁))) := by
  subst hP
  rw [lines_eq hε] at hK
  rw [line_eq hε]
  exact MetricBundle.isSplitting_of_mem_lineOperators (Ψ := N.frame.cylinderEnd ε hε)
    (F' := N.bundle.cylinder.imaginaryForms)
    (fun c => (N.bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _) hK

variable {v : N.UnitForm}

/-- The unit form `v` at both ends of the cylinder. -/
def UnitForm.atEnds (v : N.UnitForm) :
    ∀ k : Fin 1 ⊕ Fin 1, (Sum.elim (fun _ => N) (fun _ => N) k).UnitForm
  | .inl _ => v
  | .inr _ => v

/-- The limits `s` and `t` at the ends of the cylinder. -/
def Label.atEnds (s t : Label v) : ∀ k, Label (v.atEnds k)
  | .inl _ => s
  | .inr _ => t

private theorem update_atEnds_inl (s t u : Label v) :
    update (s.atEnds t) (.inl 0) u = u.atEnds t :=
  funext (Sum.rec (Fin.forall_fin_one.2 (update_self _ _ _))
    (Fin.forall_fin_one.2 (update_of_ne Sum.inr_ne_inl _ _)))

private theorem update_atEnds_inr (s t u : Label v) :
    update (s.atEnds t) (.inr 0) u = s.atEnds u :=
  funext (Sum.rec (Fin.forall_fin_one.2 (update_of_ne Sum.inl_ne_inr _ _))
    (Fin.forall_fin_one.2 (update_self _ _ _)))

/-- Operators over the cylinder with two limits are operators over the manifold with two ends. -/
private theorem lines_subset_labelClass (s t : Label v) :
    N.lines 1 s.term t.term ⊆ N.cylinder.labelClass (s.atEnds t) 1 := by
  intro K hK
  have h1 : K ∈ N.lines (-1) t.term s.term := by rwa [lines_neg]
  have h2 (k : Fin 1 ⊕ Fin 1) : IsSplitting atTop (N.cylinder.pieces k) (fun _ => K)
      (K.prodMap ((Sum.elim (fun _ => N) (fun _ => N) k).line (.const ℝ (s.atEnds t k).term))) :=
    Sum.rec (Fin.forall_fin_one.2 (isSplitting_cuts (by norm_num) (-2) h1 (pieces_cylinder_inl _)))
      (Fin.forall_fin_one.2 (isSplitting_cuts (one_mul 1) (-2) hK (pieces_cylinder_inr _))) k
  obtain ⟨b, -, -, rfl⟩ := hK
  exact diracOperator_mem_labelClass h2

private theorem isRegular_elim (hN : N.term.IsRegular) : ∀ k : Fin 1 ⊕ Fin 1,
    (Sum.elim (fun _ => N) (fun _ => N) k).term.IsRegular
  | .inl _ => hN
  | .inr _ => hN

variable (hN : N.term.IsRegular)
include hN

private theorem isMoving_labelClass (s t : Label v) :
    IsMoving N.bundle.cylinder.metricOperator (N.cylinder.labelClass (s.atEnds t)) :=
  (N.cylinder.hasEnds_isMoving (isRegular_elim hN)).2 _

/-- Operators over the manifold are glued at the early end. -/
private theorem isGlueing_labelClass_inl (s t u : Label v) (G : N.frame.cylinder.Metric) :
    IsGlueing atTop (N.cylinder.pieces (.inl 0)) (N.cylinder.labelClass (u.atEnds t) G)
      (N.cylinder.labelClass (s.atEnds t) G) (N.lines (-1) s.term u.term) := by
  have h := (N.cylinder.hasEnds_isMoving (v := v.atEnds) (isRegular_elim hN)).1 G
  have h1 := h.isGlueing (s.atEnds t) (.inl 0) u
  rwa [update_atEnds_inl] at h1

/-- Operators over the manifold are glued at the late end. -/
private theorem isGlueing_labelClass_inr (s t u : Label v) (G : N.frame.cylinder.Metric) :
    IsGlueing atTop (N.cylinder.pieces (.inr 0)) (N.cylinder.labelClass (s.atEnds u) G)
      (N.cylinder.labelClass (s.atEnds t) G) (N.lines 1 t.term u.term) := by
  have h := (N.cylinder.hasEnds_isMoving (v := v.atEnds) (isRegular_elim hN)).1 G
  have h1 := h.isGlueing (s.atEnds t) (.inr 0) u
  rwa [update_atEnds_inr] at h1

/-- Operators over the cylinder are glued at the early end. -/
private theorem isGlueing_lines_inl (s t u : Label v) : IsGlueing atTop (N.cylinder.pieces (.inl 0))
    (N.lines 1 u.term t.term) (N.lines 1 s.term t.term) (N.lines (-1) s.term u.term) := by
  have h : (-1 : ℝ) * -1 = 1 := by norm_num
  have h1 := isGlueing_lines h (isInvertible_line hN) (-2) t s u
  rw [lines_neg, lines_neg] at h1
  exact isGlueing_of_eq (pieces_cylinder_inl h) h1

/-- Operators over the cylinder are glued at the late end. -/
private theorem isGlueing_lines_inr (s t u : Label v) : IsGlueing atTop (N.cylinder.pieces (.inr 0))
    (N.lines 1 s.term u.term) (N.lines 1 s.term t.term) (N.lines 1 t.term u.term) :=
  isGlueing_of_eq (pieces_cylinder_inr (one_mul 1))
    (isGlueing_lines (one_mul 1) (isInvertible_line hN) (-2) s t u)

/-- **The operators over the cylinder as a manifold with two ends.** -/
theorem labelClass_atEnds (s t : Label v) :
    N.cylinder.labelClass (s.atEnds t) 1 = hull (N.lines 1 s.term t.term) :=
  QuaternionBundle.Ends.hull_labelClass.symm.trans
    (hull_eq_hull (isGlueing_lines_inr hN s s t).whole
      ((isMoving_labelClass hN s t).isOperatorClass 1) (lines_subset_labelClass s t)).symm

section Multiplies

variable {s t u : Label v} {χ : ℤ} {τ τ₁ : N.frame.cylinder.Metric → BorderFunction
    N.bundle.cylinder.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}
  {σ σ₁ σ₂ : BorderFunction N.bundle.cylinder.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}
  (hτ₁ : OrientsMoving N.bundle.cylinder.metricOperator (N.cylinder.labelClass (s.atEnds t)) τ₁)
  (e₁ : IsMultiple 1 (N.lines 1 s.term t.term) σ₁ (τ₁ 1))
include hτ₁ e₁

/-- Signs multiply at the early end for all metrics if they do on the cylinder. -/
private theorem multiplies_inl {h : (-1 : ℝ) * -1 = 1}
    (hτ : OrientsMoving N.bundle.cylinder.metricOperator (N.cylinder.labelClass (u.atEnds t)) τ)
    (e : IsMultiple 1 (N.lines 1 u.term t.term) σ (τ 1))
    (hσ₂ : Orients (N.lines (-1) s.term u.term) σ₂)
    (hχ : Multiplies atTop (N.cuts (-1) h (-2)) χ (N.lines 1 u.term t.term) σ
      (N.lines 1 s.term t.term) σ₁ (N.lines (-1) s.term u.term) σ₂) (G : N.frame.cylinder.Metric) :
    Multiplies atTop (N.cylinder.pieces (.inl 0)) χ (N.cylinder.labelClass (u.atEnds t) G) (τ G)
      (N.cylinder.labelClass (s.atEnds t) G) (τ₁ G) (N.lines (-1) s.term u.term) σ₂ :=
  hτ.multiplies_of_subset hτ₁ hσ₂ (isGlueing_labelClass_inl hN s t u)
    (isGlueing_lines_inl hN s t u) (lines_subset_labelClass u t) (lines_subset_labelClass s t) e e₁
      (multiplies_of_eq (pieces_cylinder_inl h) hχ) G

/-- Signs multiply at the late end for all metrics if they do on the cylinder. -/
private theorem multiplies_inr {h : (1 : ℝ) * 1 = 1}
    (hτ : OrientsMoving N.bundle.cylinder.metricOperator (N.cylinder.labelClass (s.atEnds u)) τ)
    (e : IsMultiple 1 (N.lines 1 s.term u.term) σ (τ 1))
    (hσ₂ : Orients (N.lines 1 t.term u.term) σ₂)
    (hχ : Multiplies atTop (N.cuts 1 h (-2)) χ (N.lines 1 s.term u.term) σ
      (N.lines 1 s.term t.term) σ₁ (N.lines 1 t.term u.term) σ₂) (G : N.frame.cylinder.Metric) :
    Multiplies atTop (N.cylinder.pieces (.inr 0)) χ (N.cylinder.labelClass (s.atEnds u) G) (τ G)
      (N.cylinder.labelClass (s.atEnds t) G) (τ₁ G) (N.lines 1 t.term u.term) σ₂ :=
  hτ.multiplies_of_subset hτ₁ hσ₂ (isGlueing_labelClass_inr hN s t u)
    (isGlueing_lines_inr hN s t u) (lines_subset_labelClass s u) (lines_subset_labelClass s t) e e₁
      (multiplies_of_eq (pieces_cylinder_inr h) hχ) G

end Multiplies

variable {σ : Label v → Label v → BorderFunction N.bundle.cylinder.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)} {d : Label v → ZMod 2} {h : (-1 : ℝ) * -1 = 1}
  (hσ : IsNormalLine atTop (fun a : Ioi (0 : ℝ) => N.cuts (-1) h a)
    (fun s t : Label v => N.lines (-1) s.term t.term) N.conjugateJets N.conjugateLp (range .inr)
    (fun _ _ => complexSigns v.jetStructure v.lpStructure) σ)
  (hd : ∀ s t : Label v, HasParity (N.lines 1 s.term t.term) (d s + d t))
include hσ hd

private theorem multiplies_cuts_neg_one (s t u : Label v) :
    Multiplies atTop (N.cuts (-1) h (-2)) 1 (N.lines 1 u.term t.term) (σ t u)
      (N.lines 1 s.term t.term) (σ t s) (N.lines (-1) s.term u.term) (σ s u) := by
  have h1 := multiplies_endSigns hN h hd hσ (-2) t s u
  simp only [endSigns_neg_one] at h1
  rwa [if_neg (by norm_num), lines_neg, lines_neg] at h1

private theorem multiplies_cuts_one (s t u : Label v) : Multiplies atTop (N.cuts 1 (one_mul 1) (-2))
    ((-1) ^ ((d t + d u) * (d s + d t)).val) (N.lines 1 s.term u.term) (σ u s)
      (N.lines 1 s.term t.term) (σ t s) (N.lines 1 t.term u.term) (σ u t) := by
  have h1 := multiplies_endSigns hN (one_mul 1) hd hσ (-2) s t u
  simp only [endSigns_one, if_true] at h1
  rwa [mul_comm (d s + d t)] at h1

/-- **Coherent signs over the cylinder** as a manifold with two ends, for all metrics.  For the
metric of the cylinder they are the signs `σ`, with the late limit in the first place. -/
theorem exists_cylinderSigns :
    ∃ τ : Label v → Label v → N.frame.cylinder.Metric → BorderFunction
        N.bundle.cylinder.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume),
      (∀ s t, OrientsMoving N.bundle.cylinder.metricOperator (N.cylinder.labelClass (s.atEnds t))
        (τ s t)) ∧
      (∀ s t, IsMultiple 1 (N.lines 1 s.term t.term) (σ t s) (τ s t 1)) ∧
      (∀ s t u G, Multiplies atTop (N.cylinder.pieces (.inl 0)) 1
        (N.cylinder.labelClass (u.atEnds t) G) (τ u t G) (N.cylinder.labelClass (s.atEnds t) G)
        (τ s t G) (N.lines (-1) s.term u.term) (σ s u)) ∧
      ∀ s t u G, Multiplies atTop (N.cylinder.pieces (.inr 0))
        ((-1) ^ ((d t + d u) * (d s + d t)).val)
        (N.cylinder.labelClass (s.atEnds u) G) (τ s u G) (N.cylinder.labelClass (s.atEnds t) G)
        (τ s t G) (N.lines 1 t.term u.term) (σ u t) := by
  have h1 (s t : Label v) : Orients (N.lines 1 s.term t.term) (σ t s) := by
    rw [← lines_neg]
    exact hσ.orients t s
  choose τ hτ hσ' using fun s t : Label v =>
    (isMoving_labelClass hN s t).exists_orientsMoving_of_subset (h1 s t)
      (isGlueing_lines_inr hN s s t).whole (lines_subset_labelClass s t)
  exact ⟨τ, hτ, hσ', fun s t u => multiplies_inl hN (hτ s t) (hσ' s t) (hτ u t) (hσ' u t)
    (hσ.orients s u) (multiplies_cuts_neg_one hN hσ hd s t u), fun s t u => multiplies_inr hN
      (hτ s t) (hσ' s t) (hτ s u) (hσ' s u) (h1 t u) (multiplies_cuts_one hN hσ hd s t u)⟩

end SliceDatum

end FurtherProofs.InstantonKnot
