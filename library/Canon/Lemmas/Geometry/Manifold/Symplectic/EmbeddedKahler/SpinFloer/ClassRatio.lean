/-
Two strips over one class with spin frames, and the ratio there.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.ConstantOperator
import Canon.Lemmas.FloerAnalysis.Orientation.Spin.NormalRatio
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.SteadyEdges

/-!
# Spin frames along a class of strips

Spin frames, and the ratio of a system of orientations to signs of the normal forms, are carried
along the families of strips over one class with fixed ends.  So two strips over one class with spin
frames are joined to two such strips with the same map.

## Main definition

* `SpinFloer.IsSpinStrip`: strips with spin frames and the ratio there.

## Main results

* `FloerAnalysis.Orientation.HasNormalRatio.of_isSteadyRepFamily`: the ratio is carried along.
* `SpinFloer.IsSpinFrame.of_isSteadyRepFamily`: spin frames are carried along.
* `SpinFloer.exists_isSpinStrip_map_eq`: two strips over one class.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {T₀ T₁ : Set M} {x y : ↥(T₀ ∩ T₁)}
  {φ : WhitneyClass T₀ T₁ (x : M) y} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M)}
  {o : CoherentOrientation 𝒥 T₀ T₁}
  {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ} {e : ℤˣ}
  {r : ℝ → StripRep d M}

/-- **The ratio** is the same along steady families of strips with complex frames. -/
theorem HasNormalRatio.of_isSteadyRepFamily
    (hJ : complexPath d M ∈ 𝒥) (hr : IsSteadyRepFamily φ r)
    (hI : ∀ τ ∈ Icc (0 : ℝ) 1, IsComplexRep (complexPath d M) (r τ))
    (h : HasNormalRatio o sgn φ (complexPath d M) (r 0) e) :
    HasNormalRatio o sgn φ (complexPath d M) (r 1) e := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  intro f hf
  rw [hr.potential_eq 1 h1] at hf ⊢
  rw [← h f hf]
  refine sign_eq_of_family o hJ hr.isOver hr.isContinuousFamily (fun τ hτ => ?_) ?_
  · rw [operator_eq_modelOperator_of_lead (hI τ hτ), operator_eq_modelOperator_of_lead (hI 0 h0),
      hr.potential_eq τ hτ]
  · rw [operator_eq_modelOperator_of_lead (hI 0 h0)]
    exact hf

/-- In a complex frame the complex structure is `i`. -/
theorem isComplexRep_complexPath_iff {r : StripRep d M}
    (hr : r.IsOver φ) : IsComplexRep (complexPath d M) r ↔
      ∀ p ∈ strip, Commute (r.frame p) (Gauge.mulI d) := by
  refine forall₂_congr fun p hp => ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := SeidelSmith.StripIndex.frame_lead hr (J := complexPath d M) hp
    rw [h] at h1
    exact h1
  · have h1 : lead r (complexPath d M) p = r.coframe p * (Gauge.mulI d * r.frame p) := rfl
    rw [h1, ← h.eq, ← mul_assoc, show r.coframe p * r.frame p = 1 from (hr.2.1 p hp).2, one_mul]

end FloerAnalysis.Orientation

namespace SpinFloer

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {T₀ T₁ : Set M}
  {A₀ : SpinSubmanifold d T₀} {A₁ : SpinSubmanifold d T₁} {c : Caps A₀ A₁} {x y : ↥(T₀ ∩ T₁)}
  {φ : WhitneyClass T₀ T₁ (x : M) y} {r : ℝ → StripRep d M} {k : ℤ}

/-- **Spin frames** are carried along steady families of strips with complex frames. -/
theorem IsSpinFrame.of_isSteadyRepFamily (hr : IsSteadyRepFamily φ r)
    (hI : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, Commute ((r τ).frame p) (Gauge.mulI d))
    (h : IsSpinFrame c (r 0) x y k fun _ => .id ℝ _) :
    IsSpinFrame c (r 1) x y k fun _ => .id ℝ _ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hG := h.isStripGauge (hr.isOver 0 h0)
  exact
    { contDiffOn := contDiffOn_const
      bijective := fun _ _ => bijective_id
      map_smul_I := fun p hp v => DFunLike.congr_fun (hI 1 h1 p hp).eq v
      edge_fst := h.edge_fst.of_isSteadyRepFamily hr hI h1
        (fun τ hτ t => ⟨(map_edge_mem (hr.isOver τ hτ) t).1, ((hr.isOver τ hτ).2.2.2.2.1 t).1⟩)
        (c.incl_fst x) (c.incl_fst y)
      edge_snd := h.edge_snd.of_isSteadyRepFamily hr hI h0
        (fun τ hτ t => ⟨(map_edge_mem (hr.isOver τ hτ) t).2, ((hr.isOver τ hτ).2.2.2.2.1 t).2⟩)
        (c.incl_snd x) (c.incl_snd y)
      left := (hr.left 1 h1 _ hG.left).convergesAtEnd
      right := (hr.right 1 h1 _ hG.right).convergesAtEnd }

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M)} {o : CoherentOrientation 𝒥 T₀ T₁}
  {sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ} {e e' : ℤˣ}

/-- The strip `r` over `φ` has a spin frame, a normal form, and there the ratio `e`. -/
structure IsSpinStrip (c : Caps A₀ A₁) (o : CoherentOrientation 𝒥 T₀ T₁)
    (sgn : (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ)
    (φ : WhitneyClass T₀ T₁ (x : M) y) (k : ℤ) (e : ℤˣ) (r : StripRep d M) : Prop where
  isSpinFrame : IsSpinFrame c r x y k fun _ => .id ℝ _
  isPotential : IsPotential (c.angle x) (shiftEnd k (c.angle y)) r.potential
  hasNormalRatio : HasNormalRatio o sgn φ (complexPath d M) r e

/-- **Two strips over one class** with spin frames are joined to two with the same map. -/
theorem exists_isSpinStrip_map_eq [T2Space M] (hfl : HasFlatCharts (d := d) T₀ T₁)
    (hK : IsTamedPath T₀ T₁ (complexPath d M)) (hJ : complexPath d M ∈ 𝒥) {k' : ℤ}
    {r r' : StripRep d M} (hr : r.IsOver φ) (hr' : r'.IsOver φ) (h : IsSpinStrip c o sgn φ k e r)
    (h' : IsSpinStrip c o sgn φ k' e' r') : ∃ q q' : StripRep d M, q.IsOver φ ∧ q'.IsOver φ ∧
      (∀ p ∈ strip, q'.map p = q.map p) ∧ IsSpinStrip c o sgn φ k e q ∧
        IsSpinStrip c o sgn φ k' e' q' := by
  have hP (k : ℤ) (e : ℤˣ) (r : ℝ → StripRep d M) (hr : IsSteadyRepFamily φ r)
      (hI : ∀ τ ∈ Icc (0 : ℝ) 1, IsComplexRep (complexPath d M) (r τ))
      (h : IsSpinStrip c o sgn φ k e (r 0)) : IsSpinStrip c o sgn φ k e (r 1) :=
    ⟨h.isSpinFrame.of_isSteadyRepFamily hr fun τ hτ =>
        (isComplexRep_complexPath_iff (hr.isOver τ hτ)).1 (hI τ hτ),
      hr.potential_eq 1 (right_mem_Icc.2 zero_le_one) ▸ h.isPotential,
      h.hasNormalRatio.of_isSteadyRepFamily hJ hr hI⟩
  have hI {k : ℤ} {e : ℤˣ} {r : StripRep d M} (hr : r.IsOver φ) (h : IsSpinStrip c o sgn φ k e r) :
      IsComplexRep (complexPath d M) r := (isComplexRep_complexPath_iff hr).2 fun p hp =>
    ContinuousLinearMap.ext fun v => h.isSpinFrame.map_smul_I p hp v
  obtain ⟨q, q', hq, hq', hm, ⟨-, h1⟩, -, h2⟩ := exists_complexRep_map_eq hfl hK (hP k e) (hP k' e')
    hr hr' (hI hr h) (hI hr' h') h h'
  exact ⟨q, q', hq, hq', hm, h1, h2⟩

end SpinFloer
