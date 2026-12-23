/-
Transport of framings of the orientation operators on the weighted Sobolev spaces.
-/
import Canon.Lemmas.InstantonFloer.Admissible.SobolevFramings
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Borders
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Framings
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.Placed
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.SlidingBorders
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.TestBorders

/-!
# Transport on the weighted Sobolev spaces

The terms of an orientation operator depend on two times.  Transport on the weighted Sobolev spaces
from late first times to late second times gives the product of the signs of four borders.  The sign
depends on the orientations of the operators at the two ends alone.

## Main results

* `FurtherProofs.InstantonKnot.Official.IsSlidingFamily.eventually_transportSign`: the product of
  the signs.
* `FurtherProofs.InstantonKnot.Official.IsSlidingFamily.isTransportSign_mul`: two transports
  differ by the relative signs of their framings.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory UniformSpace InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible hiding switchTime
open SingularInstanton (Border TransportSign)
open SpectralFlow (SolvableOperator)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P : BifoldBundle A} {b b' c c' e e' f f' : Border (FramePairPath A) (FramePairPath A)}

/-- The classes of two borders at two places, the first one at rest. -/
private theorem classBorder_append_transport (hb : IsTestBorder P b) (he : IsTestBorder P e)
    (r : ℝ) : classBorder ((b.transport (shift 0) (shift (-0))).append
      (e.transport (shift (-r)) (shift r))) =
        ((classBorder b).transport (mapClass (shift 0)) (mapClass (shift 0))).append
          ((classBorder e).transport (mapClass (shift (-r))) (mapClass (shift r))) := by
  have h1 := classBorder_transport_shift hb 0
  have h2 := classBorder_transport_shift he (-r)
  rw [neg_zero] at h1
  rw [neg_neg] at h2
  rw [neg_zero, InstantonFloer.Admissible.classBorder_append, h1, h2]

variable [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M] [T2Space M]

/-- The manifold carries the Borel sets. -/
private local instance : MeasurableSpace M := borel M

/-- The manifold carries the Borel sets. -/
private local instance : BorelSpace M := ⟨rfl⟩

variable {g : BifoldMetric A} {ho : A.IsOriented} {hA : ∀ i, Convex ℝ (A.domain i)}
  {B : FrameOneForm A} {hB : P.IsConnection B}
  {K : C(EReal × EReal, Completion (SmoothPair (I := I) g ho hA hB) →L[ℝ]
    Completion (SmoothPair (I := I) g ho hA hB))}
  {D : EReal → EReal → FramePairPath A → FramePairPath A}

/-- **Borders with compact support are movable.** -/
theorem isMovable_classBorder {δ : ℝ} (hb : IsTestBorder P b) :
    IsMovable (Ψ := (frameCover (I := I) g ho hA).toMetricFrame.earlyEnd)
      (F := (quaternionBundle (I := I) g ho hA hB).imaginaryPairs)
      (sobolevRealisation (I := I) g ho hA hB δ) (fun c => mapClass (shift c))
      (fun c => mapClass (shift c)) (classBorder b) where
  exists_first a := by
    have h1 := isPlaced_classBorder (I := I) g ho hA hB (δ := δ) a hb
    rw [neg_zero] at h1
    exact ⟨_, h1⟩
  exists_second a := ⟨_, isPlaced_classBorder_swap (I := I) g ho hA hB a hb⟩
  form_mem c k := ⟨_, comp_shift_mem_testForms (hb.2 k) c,
    funext fun u => congrFun (hb.classBorder_mk _) k⟩

namespace IsSlidingFamily

variable [Nonempty M] (h : IsSlidingFamily (I := I) g ho hA hB K D)

include h

/-- **Transport** along equations whose terms depend on two times gives the product of the signs of
the four borders. -/
theorem eventually_transportSign {hT : SolvableOperator (referenceOperator (I := I) g ho hA hB)}
    (hΦ : IsSlowSpace hT (sectionPath (I := I) g ho hA hB) 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {𝓛 : Type*}
      {γ : 𝓛 → Completion (SmoothPair (I := I) g ho hA hB) →L[ℝ]
        Completion (SmoothPair (I := I) g ho hA hB)}
      {σ : 𝓛 → 𝓛 → BorderFunction (PairJets (I := I) g ho hA hB) (PairValues (I := I) g ho hA)},
      AreLineSigns (Ψ := (frameCover (I := I) g ho hA).toMetricFrame.earlyEnd)
        (F := (quaternionBundle (I := I) g ho hA hB).imaginaryPairs) (cylinderSymbol pairSymbol)
          (.id ℝ _) (.id ℝ _)
            (quaternionBundle (I := I) g ho hA hB).imaginaryPairs.isIdentification_translate γ σ →
      ∀ {x x' y y' : 𝓛}, γ x = K (⊤, ⊥) - δ • .id ℝ _ → γ x' = K (⊥, ⊥) - δ • .id ℝ _ →
      γ y = K (⊤, ⊤) - δ • .id ℝ _ → γ y' = K (⊥, ⊤) - δ • .id ℝ _ →
      ∀ {b c e f : Border (FramePairPath A) (FramePairPath A)} {sb sc se sf : ℤ},
        (hΦ.fasterSpaces hδ).HasSign (slidingOperator pairSymbol K δ ⊤ 0) (σ y x) b sb →
        (hΦ.fasterSpaces hδ).HasSign (slidingOperator pairSymbol K δ ⊥ 0) (σ y' x') c sc →
        (hΦ.fasterSpaces hδ).HasSign (slidingOperator pairSymbol K δ 0 ⊥) (σ x x') e se →
        (hΦ.fasterSpaces hδ).HasSign (slidingOperator pairSymbol K δ 0 ⊤) (σ y y') f sf →
        IsTestBorder P b → IsTestBorder P c → IsTestBorder P e → IsTestBorder P f →
        Even c.m → Even c.n → ∀ᶠ r : ℝ in atTop, ∀ s, TransportSign
          (fun x => InstantonFloer.Admissible.extend P δ
            (D ((2 * r * (1 - x) : ℝ) : EReal) ((2 * r * x : ℝ) : EReal)))
          (sobolevSpace P δ 1) (sobolevSpace P δ 0) (classForms A)
          (classBorder ((b.transport (shift 0) (shift (-0))).append
            (e.transport (shift (-(2 * r))) (shift (2 * r)))))
          (classBorder ((c.transport (shift (-(2 * r))) (shift (2 * r))).append
            (f.transport (shift 0) (shift (-0))))) s ↔
          s = (-1) ^ (b.m * (e.m + e.n)) * (sb * se * (sc * sf)) := by
  filter_upwards [h.eventually_realises, h.eventually_realises_fasterSpaces hΦ]
    with δ h1 h2 hδ 𝓛 γ σ hσ x x' y y' hx hx' hy hy' b c e f sb sc se sf hb hc he hf tb tc te tf
      hm hn
  have h3 := hσ.eventually_transportSign_of_hasSign
    (R := sobolevRealisation (I := I) g ho hA hB δ)
    (exists_realisation (I := I) g ho hA hB δ).choose_spec.1
    (D := fun p q => InstantonFloer.Admissible.extend P δ (D p q)) (fun p q => (h1 p q).2)
    (𝓑 := {b | IsTestBorder P b}) (κ := classBorder) (fun b => isMovable_classBorder)
    (fun b hb p q x y hL s => (hasSign_classBorder_iff g ho hA hB hΦ hδ (h2 hδ p q).2
      (hσ.orients x y) hL hb).2) hx hx' hy hy' hb hc he hf tb tc te tf hm hn
  filter_upwards [h3] with r hr s
  rw [classBorder_append_transport tb te, classBorder_transport_append tc tf]
  exact hr s

/-- **Two transports** differ by the relative signs of their framings. -/
theorem isTransportSign_mul {sb sc sf se : ℤ} (hb : IsFraming P (D ⊤ 0) b)
    (hb' : IsFraming P (D ⊤ 0) b') (hbb : HasRelSign P (D ⊤ 0) b b' sb)
    (hf : IsFraming P (D 0 ⊥) f) (hf' : IsFraming P (D 0 ⊥) f')
    (hff : HasRelSign P (D 0 ⊥) f f' sf) (hc : IsFraming P (D ⊥ 0) c)
    (hc' : IsFraming P (D ⊥ 0) c') (hcc : HasRelSign P (D ⊥ 0) c c' sc)
    (he : IsFraming P (D 0 ⊤) e) (he' : IsFraming P (D 0 ⊤) e')
    (hee : HasRelSign P (D 0 ⊤) e e' se) (hbm : Even b.m) (hbm' : Even b'.m) (hcm : Even c.m)
    (hcn : Even c.n) (hcm' : Even c'.m) (hcn' : Even c'.n) {s s' : ℤ}
    (hs : IsTransportSign P
      (fun T x => D ((2 * T * (1 - x) : ℝ) : EReal) ((2 * T * x : ℝ) : EReal))
      (fun T => (b.transport (shift 0) (shift (-0))).append
        (f.transport (shift (-(2 * T))) (shift (2 * T))))
      (fun T => (c.transport (shift (-(2 * T))) (shift (2 * T))).append
        (e.transport (shift 0) (shift (-0)))) s)
    (hs' : IsTransportSign P
      (fun T x => D ((2 * T * (1 - x) : ℝ) : EReal) ((2 * T * x : ℝ) : EReal))
      (fun T => (b'.transport (shift 0) (shift (-0))).append
        (f'.transport (shift (-(2 * T))) (shift (2 * T))))
      (fun T => (c'.transport (shift (-(2 * T))) (shift (2 * T))).append
        (e'.transport (shift 0) (shift (-0)))) s') : s * s' = sb * sf * (sc * se) := by
  obtain ⟨hT, k, k', hk, hk', -⟩ := id h
  obtain ⟨δ, hs, hs', hD, ⟨b₁, b₂, hbb⟩, ⟨f₁, f₂, hff⟩, ⟨c₁, c₂, hcc⟩, ⟨e₁, e₂, hee⟩, h1⟩ :=
    (hs.and <| hs'.and <| h.eventually_realises.and <| (hb.2.and <| hb'.2.and hbb).and <|
      (hf.2.and <| hf'.2.and hff).and <| (hc.2.and <| hc'.2.and hcc).and <|
        (he.2.and <| he'.2.and hee).and <| hk.eventually_transportSign_mul
          (τ := fun c => mapClass (A := A) (shift c)) (τ' := fun c => mapClass (A := A) (shift c))
          hk' (quaternionBundle (I := I) g ho hA hB).isParallelSymbol_imaginaryPairs
          inner_pairSymbol
          (fun i j p => Subtype.ext (hessianMap_hessianMap i j p.1))
          (congrArg _ (QuaternionBundle.hessian_eq_operator _).symm)).exists
  have h2 := h1 (R := sobolevRealisation (I := I) g ho hA hB δ)
    (exists_realisation (I := I) g ho hA hB δ).choose_spec.1
    (D := fun p q => InstantonFloer.Admissible.extend P δ (D p q)) hD b₁ b₂ c₁ c₂ f₁ f₂ e₁ e₂ (by
      simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq]
      exact ⟨isMovable_classBorder hb.1, isMovable_classBorder hb'.1, isMovable_classBorder hc.1,
        isMovable_classBorder hc'.1, isMovable_classBorder hf.1, isMovable_classBorder hf'.1,
        isMovable_classBorder he.1, isMovable_classBorder he'.1⟩) hbm hbm' hcm hcn hcm' hcn'
  obtain ⟨T, h3, h4, h5⟩ := (hs.and <| hs'.and h2).exists
  rw [classBorder_append_transport hb.1 hf.1, classBorder_transport_append hc.1 he.1] at h3
  rw [classBorder_append_transport hb'.1 hf'.1, classBorder_transport_append hc'.1 he'.1] at h4
  exact (h5 s s' h3 h4).trans (congrArg₂ (· * ·) (congrArg₂ (· * ·) hbb hff)
    (congrArg₂ (· * ·) hcc hee))

end IsSlidingFamily

end FurtherProofs.InstantonKnot.Official
