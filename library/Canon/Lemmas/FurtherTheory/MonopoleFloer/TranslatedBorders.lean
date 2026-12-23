/-
Borders of the translates of a path have one sign.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.EqualSigns
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SignedBorders

/-!
# Borders of translates

The translates of a path in time have translated operators.  Borders of two of them which are
positive on the same solutions, up to the translation, have the same sign.

## Main definition

* `FurtherProofs.MonopoleKnot.shiftBorders`: translations of borders.

## Main results

* `FurtherProofs.MonopoleKnot.IsSquareTerm.comp`: operators at other times.
* `FurtherProofs.MonopoleKnot.SliceDatum.eventually_eq_of_isSigned`: **borders of translates**.
-/

open Set Module Filter Topology UniformSpace Manifold MeasureTheory MonopoleFloer
open FarTopology.InstantonClosed (FrameFields BorderEquiv)
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SingularInstanton (Border)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Terms

variable {f : C(EReal × EReal, EReal × EReal)}
  (hf : ∀ (t : ℝ) p q, f (t + p, t + q) = (t + (f (p, q)).1, t + (f (p, q)).2))
include hf

/-- Paths of terms at other times. -/
theorem diagonal_comp {X : Type*} [NormedAddCommGroup X] (B : C(EReal × EReal, X)) (p q : EReal) :
    diagonal (B.comp f) p q = diagonal B (f (p, q)).1 (f (p, q)).2 :=
  BoundedContinuousFunction.ext fun t => congrArg B (hf t p q)

/-- **Terms at other times.** -/
theorem IsSquareTerm.comp {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
    {hT : SolvableOperator T} {k : EReal → EReal → End ℝ S}
    {B : C(EReal × EReal, Completion S →L[ℝ] Completion S)} (h : IsSquareTerm hT k B) :
    IsSquareTerm hT (fun p q => k (f (p, q)).1 (f (p, q)).2) (B.comp f) where
  apply_coe p q := h.apply_coe (f (p, q)).1 (f (p, q)).2
  exists_lifts hn := by
    obtain ⟨L, h1, h2⟩ := h.exists_lifts hn
    exact ⟨L.comp f, fun p q j => (diagonal_comp hf L p q).symm ▸ h1 _ _ j, fun p q => h2 _ _⟩

end Terms

section Shift

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] in
private theorem shift_neg_shift (c : ℝ) (v : ExtendedPath Y) : shift (-c) (shift c v) = v := by
  rw [isTimeShift_shift.add, neg_add_cancel, isTimeShift_shift.zero]

include he in
private theorem shift_mem_slowPaths {δ : ℝ} (c : ℝ) {v : ExtendedPath Y} (hv : v ∈ slowPaths Y δ) :
    shift c v ∈ slowPaths Y δ := by
  obtain ⟨w, hw, -⟩ := (arePaths_slowSections (he := he) (δ := δ)).exists_move c ⟨v, hv⟩
  exact hw ▸ w.2

/-- **Borders are translated in time.** -/
def shiftBorders (δ c : ℝ) : BorderEquiv (slowPaths Y δ : Set (ExtendedPath Y))
    (slowPaths Y δ : Set (ExtendedPath Y)) (evalForms Y) (slowPaths Y δ : Set (ExtendedPath Y))
    (slowPaths Y δ : Set (ExtendedPath Y)) (evalForms Y) :=
  let E : ExtendedPath Y ≃ₗ[ℝ] ExtendedPath Y :=
    { toFun := shift c
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := shift (-c)
      left_inv := shift_neg_shift c
      right_inv := fun v => by rw [isTimeShift_shift.add, add_neg_cancel, isTimeShift_shift.zero] }
  have hE (v : ExtendedPath Y) : E v ∈ slowPaths Y δ ↔ v ∈ slowPaths Y δ :=
    ⟨fun h => shift_neg_shift c v ▸ shift_mem_slowPaths he (-c) h, shift_mem_slowPaths he c⟩
  { unknown := E
    rhs := E
    mem_unknown := hE
    mem_rhs := hE
    mem_form := fun l => ⟨fun h => (congrArg (· ∈ evalForms Y) (funext fun v =>
        congrArg l (E.symm_apply_apply v))).mp (comp_shift_mem_evalForms h c),
      fun h => comp_shift_mem_evalForms h (-c)⟩ }

end Shift

namespace SliceDatum

variable {D : SliceDatum}

attribute [local instance] normedSections innerSections

/-- The operators over the cylinder with terms at other times. -/
theorem cylinderOperator_comp {f : C(EReal × EReal, EReal × EReal)}
    (hf : ∀ (t : ℝ) p q, f (t + p, t + q) = (t + (f (p, q)).1, t + (f (p, q)).2))
    (B : C(EReal × EReal, Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields D.isLocalFrameOn SpinorPair))) (δ : ℝ) (p q : EReal) :
    D.cylinderOperator (B.comp f) δ p q = D.cylinderOperator B δ (f (p, q)).1 (f (p, q)).2 := by
  unfold cylinderOperator diagonalOperator
  exact congrArg _ (diagonal_comp hf (D.sliceTerms B δ) p q)

variable {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction D.isLocalFrameOn D.field)}
  {hT : SolvableOperator (freeOperator hn)} {γ : EReal → BlownUp D.Slice}
  {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {K N : EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {k' : EReal → EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {B : C(EReal × EReal, Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
    Completion (FrameFields D.isLocalFrameOn SpinorPair))}
  (h₀ : HaveOperators q γ hn 0 K) (h₁ : HaveOperators q γ hn 1 N)
  (h : IsSquareTerm hT (fun a b => K b + switchTime a • (N b - K b)) B)
  (h' : ∀ a b (v : FrameFields D.isLocalFrameOn SpinorPair),
    ContinuousLinearMap.adjoint (B (a, b)) v = k' a b v)

include h₀ h₁ h h'

/-- **The operators of the translates** are a continuous family after each small exponential
weight. -/
private theorem eventually_realisesFamily : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {r : ℝ → ℝ},
    Continuous r → (D.slowSpaces hδ (hasRates_mul δ)).RealisesFamily (evalForms D.Slice) (Icc 0 1)
      (fun x => switchedOperator D.isLocalFrameOn D.field q γ ⊤ (r x))
      fun x => D.cylinderOperator B δ ⊤ (r x) := by
  let f : C(EReal × EReal, EReal × EReal) := ⟨fun z => (⊤, z.2), by fun_prop⟩
  have hf (t : ℝ) (p q : EReal) : f (t + p, t + q) = (t + (f (p, q)).1, t + (f (p, q)).2) :=
    Prod.ext (EReal.coe_add_top t).symm rfl
  filter_upwards [eventually_realises_cylinderOperator h₀ h₁ h h'] with δ h2 hδ r hr
  refine (isSquareSpace_slowSections hδ (hasRates_mul δ)).realisesFamily _
    (fun x _ => (h2 hδ _ _).2) (fun x _ => (h2 hδ _ _).1) ?_
      (areLocalForms_evalForms.congr D.sectionEquiv)
        (arePaths_slowSections.congr D.sectionEquiv).continuous_size fun x _ l hl => ?_
  · have h3 : Continuous fun x => diagonal (D.sliceTerms B δ) ⊤ (r x) :=
      ((continuous_diagonal ((D.sliceTerms B δ).comp f)).comp
        (continuous_const (y := (0 : ℝ)).prodMk hr)).congr fun x => diagonal_comp hf _ _ _
    exact (continuous_const.add ((continuous_const.clm_comp ((D.pairs.sliceTerm.continuous.comp
      h3).clm_comp continuous_const)).clm_comp continuous_const)).continuousOn
  · have h3 {f : ℝ → ℝ} (hf : Continuous f) : Tendsto (fun i => ((f i + 0 : ℝ) : EReal)) l
        (𝓝 (f x)) := by
      simp only [add_zero]
      exact ((continuous_coe_real_ereal.comp hf).tendsto x).mono_left
        (hl.trans nhdsWithin_le_nhds)
    exact ((h.comp hf).looksLike_slowSections D.contMDiff_field D.field_ne_zero
      (P := fun _ b => switchedOperator D.isLocalFrameOn D.field q γ ⊤ b)
      (fun p q v w hvw => by
        simpa only [EReal.coe_add_top] using! ((switchedOperator_eq_iff h₀ h₁ ⊤ q).2 v w).1 hvw) _
      (h3 (f := fun _ => 0) continuous_const) (h3 hr)).congr D.sectionEquiv

omit h₀ h₁ h h' in
/-- The operator along a translate. -/
private theorem switchedOperator_shift (t c : ℝ) (v : ExtendedPath D.Slice) :
    switchedOperator D.isLocalFrameOn D.field q γ ⊤ t (shift c v) =
      shift c (switchedOperator D.isLocalFrameOn D.field q γ ⊤ ((t + c : ℝ) : EReal) v) := by
  refine (pathOperator_shift _ _ _ _).trans (congrArg (shift c) (congrArg₂
    (pathOperator D.isLocalFrameOn D.field q · · v) (funext fun r => congrArg γ ?_)
      (funext fun r => ?_)))
  · rw [← EReal.coe_add, ← EReal.coe_add]
    exact congrArg _ (by ring)
  · simp only [EReal.coe_add_top]

/-- **Borders of translates** have the same sign if they are positive on the same solutions, up to
the translation, and have at most one unknown, whose vector is given up to the translation, a
positive factor and the values of the operator. -/
theorem eventually_eq_of_isSigned {s s' : ℝ}
    {b b' : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hb : b.IsFraming (switchedOperator D.isLocalFrameOn D.field q γ ⊤ s) (slowPaths D.Slice 0)
      (slowPaths D.Slice 0) (evalForms D.Slice)) {k : ℕ} {v : Fin k → ExtendedPath D.Slice}
    (hv : ∀ j, v j ∈ slowPaths D.Slice 0)
    (hv0 : ∀ j, switchedOperator D.isLocalFrameOn D.field q γ ⊤ 0 (v j) = 0)
    (hbv : HasPositiveValues b fun j => shift (-s) (v j))
    (hbv' : HasPositiveValues b' fun j => shift (-s') (v j)) (hm : b.m = b'.m) (hm1 : b.m ≤ 1)
    (hψ : ∀ i j, ∃ r : ℝ, 0 < r ∧ ∃ u ∈ slowPaths D.Slice 0,
      switchedOperator D.isLocalFrameOn D.field q γ ⊤ 0 u =
        shift s' (b'.ψ j) - r • shift s (b.ψ i)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {𝓛 : Type*}
      {β : 𝓛 → Completion (SmoothSection D.pairs) →L[ℝ] Completion (SmoothSection D.pairs)}
      {σ : 𝓛 → 𝓛 → BorderFunction D.pairs.cylinder.jets (Lp SlicePair 2 D.metric.cylinder.volume)},
      D.AreSigns β σ → ∀ {x y : 𝓛}, β x = D.sliceTerms B δ (⊤, ⊥) → β y = D.sliceTerms B δ (⊤, ⊤) →
      ∀ {r r' : ℤ}, IsSigned hδ (D.cylinderOperator B δ ⊤ s) (σ y x) b r →
        IsSigned hδ (D.cylinderOperator B δ ⊤ s') (σ y x) b' r' → r = r' := by
  choose r hr u hu hψ using hψ
  filter_upwards [eventually_realisesFamily h₀ h₁ h h',
    eventually_gains_switchedOperator h₀ h₁ h h',
    eventually_all.2 fun j => eventually_mem_slowPaths (hb.1 j),
    eventually_all.2 fun j => eventually_mem_slowPaths (hv j),
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_mem_slowPaths (hu i j)] with δ h1
      h2 h3 h4 h5 hδ 𝓛 β σ hσ x y hx hy t t' ht ht'
  refine hσ.eq_of_isPositiveOn (C := shiftBorders D.isLocalFrameOn δ)
    (D := switchedOperator D.isLocalFrameOn D.field q γ ⊤)
      (v := fun j => ⟨shift (-s') (v j), shift_mem_slowPaths D.isLocalFrameOn _ (h4 j)⟩)
        rfl hx hy (h1 hδ) (fun u _ hu => eq_zero_of_evalForms hu)
          (fun c t v => switchedOperator_shift t c v)
            ((h2 ⊤ s).isFraming (slowPaths_le hδ.le) hb h3) ht.hasSign ht'.hasSign (fun j => ?_)
              hbv' ?_ hm hm1 fun i j => ⟨r i j, hr i j, shift (-s') (u i j),
                shift_mem_slowPaths D.isLocalFrameOn _ (h5 i j), ?_⟩
  · rw [switchedOperator_shift, add_neg_cancel, EReal.coe_zero, hv0]
    rfl
  · convert hbv using 2 with j
    refine (isTimeShift_shift.add _ _ _).trans ((isTimeShift_shift.add _ _ _).trans
      (congrArg (shift · (v j)) ?_))
    ring
  · have h6 : shift (-s') (shift s' (b'.ψ j) - r i j • shift s (b.ψ i)) =
        shift (-s') (shift s' (b'.ψ j)) - r i j • shift (-s') (shift s (b.ψ i)) := rfl
    have h7 : -s' + s = (s - s') / 2 + (s - s') / 2 := by ring
    rw [switchedOperator_shift, add_neg_cancel, EReal.coe_zero, hψ, h6, isTimeShift_shift.add,
      isTimeShift_shift.add, neg_add_cancel, isTimeShift_shift.zero, h7, ← isTimeShift_shift.add]
    rfl

end SliceDatum

end FurtherProofs.MonopoleKnot
