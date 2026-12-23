/-
Tangent fields of a surface continued over moving discs.
-/
import Canon.Lemmas.FloerAnalysis.IND.Field

/-!
# Tangent fields and moving discs

A family of tangent vectors of a Riemann surface is continuous when its components in charts are.
Let finitely many disjoint closed discs of the surface move in time.  A continuous family of fields
without zeros off the open discs continues to the discs less their centres: in a frame of each disc
it is constant along the radii.

## Main definitions

* `FloerAnalysis.TriangleSpinClass.ContinuousVectorOn b U A`: continuous tangent vectors.

## Main results

* `FloerAnalysis.TriangleSpinClass.ContinuousVectorOn.div`: the ratio of two families.
* `FloerAnalysis.TriangleSpinClass.exists_continuousVectorOn_fill`: the continuation.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric FloerAnalysis.TransverseField

noncomputable section

namespace FloerAnalysis.TriangleSpinClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]

/-- The tangent vectors `U z` at the points `b z` of the surface are continuous on the set `A`:
their components in charts are. -/
def ContinuousVectorOn (b : Z → S) (U : Z → ℂ) (A : Set Z) : Prop :=
  ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
    ContinuousOn (fun z => component (fun _ => U z) φ (b z)) (A ∩ b ⁻¹' φ.source)

namespace ContinuousVectorOn

variable {b : Z → S} {U V : Z → ℂ} {A : Set Z}

/-- They are continuous on smaller sets. -/
theorem mono (h : ContinuousVectorOn b U A) {B : Set Z} (hB : B ⊆ A) : ContinuousVectorOn b U B :=
  fun φ hφ => (h φ hφ).mono (inter_subset_inter_left _ hB)

/-- Equal vectors are continuous. -/
theorem congr (h : ContinuousVectorOn b U A) (e : EqOn V U A) : ContinuousVectorOn b V A :=
  fun φ hφ => (h φ hφ).congr fun z hz => by simp only [component, e hz.1]

/-- Continuous vectors are continuous along continuous maps. -/
theorem comp (h : ContinuousVectorOn b U A) {g : W → Z} {B : Set W} (hg : ContinuousOn g B)
    (hB : MapsTo g B A) : ContinuousVectorOn (b ∘ g) (U ∘ g) B := fun φ hφ =>
  (h φ hφ).comp (hg.mono inter_subset_left) fun _ hw => ⟨hB hw.1, hw.2⟩

/-- Continuous multiples are continuous. -/
theorem mul (h : ContinuousVectorOn b U A) {f : Z → ℂ} (hf : ContinuousOn f A) :
    ContinuousVectorOn b (fun z => f z * U z) A := fun φ hφ =>
  ((hf.mono inter_subset_left).mul (h φ hφ)).congr fun z _ => by
    simp only [component, Pi.mul_apply]
    ring

/-- **The ratio of two families** of continuous vectors is continuous. -/
theorem div [RiemannSurface S] (hb : ContinuousOn b A) (hU : ContinuousVectorOn b U A)
    (hV : ContinuousVectorOn b V A) (h0 : ∀ z ∈ A, V z ≠ 0) :
    ContinuousOn (fun z => U z / V z) A := by
  intro z₀ hz₀
  set ψ := chartAt ℂ (b z₀)
  have hψ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (b z₀)
  have hmem : A ∩ b ⁻¹' ψ.source ∈ 𝓝[A] z₀ := Filter.inter_mem self_mem_nhdsWithin
    ((hb z₀ hz₀).preimage_mem_nhdsWithin (ψ.open_source.mem_nhds (mem_chart_source ℂ _)))
  have hd : ∀ z ∈ A ∩ b ⁻¹' ψ.source,
      deriv (ψ ∘ (chartAt ℂ (b z)).symm) (chartAt ℂ (b z) (b z)) ≠ 0 := fun z hz =>
    ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas _) hψ (mem_chart_source ℂ _) hz.2
  refine ContinuousWithinAt.mono_of_mem_nhdsWithin ((((hU ψ hψ).div (hV ψ hψ)
    fun z hz => mul_ne_zero (hd z hz) (h0 z hz.1)).congr fun z hz => ?_) z₀
      ⟨hz₀, mem_chart_source ℂ _⟩) hmem
  simp only [component, Pi.div_apply]
  rw [mul_div_mul_left _ _ (hd z hz)]

/-- Vectors continuous on finitely many closed pieces are continuous. -/
theorem of_isClosed {ι : Type*} [Finite ι] {F : ι → Set Z} (hF : ∀ i, IsClosed (F i))
    (hA : A ⊆ ⋃ i, F i) (h : ∀ i, ContinuousVectorOn b U (A ∩ F i)) :
    ContinuousVectorOn b U A := by
  intro φ hφ z hz
  have hX : A ∩ b ⁻¹' φ.source ⊆ ⋃ i, (A ∩ F i) ∩ b ⁻¹' φ.source := fun y hy => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hA hy.1)
    exact mem_iUnion.2 ⟨i, ⟨hy.1, hi⟩, hy.2⟩
  refine ContinuousWithinAt.mono ?_ hX
  rw [ContinuousWithinAt, nhdsWithin_iUnion, Filter.tendsto_iSup]
  intro i
  by_cases hi : z ∈ F i
  · exact h i φ hφ z ⟨⟨hz.1, hi⟩, hz.2⟩
  · exact continuousWithinAt_of_notMem_closure fun hc => hi ((hF i).closure_subset
      (closure_mono (inter_subset_left.trans inter_subset_right) hc))

end ContinuousVectorOn

variable [RiemannSurface S] {κ : Type*} [Finite κ] {T : Type*} [TopologicalSpace T]
  [CompactSpace T] [T2Space T]

open scoped Classical in
/-- **Fields continued over moving discs.**  Let `P k (t, ·)` be disjoint closed discs of the
surface, with frames `X k`.  A field without zeros off the open discs continues to the discs less
their centres. -/
theorem exists_continuousVectorOn_fill {P : κ → T × ℂ → S}
    (hP : ∀ k, ContinuousOn (P k) (univ ×ˢ closedBall 0 1))
    (hi : ∀ t k l ζ ξ, ‖ζ‖ ≤ 1 → ‖ξ‖ ≤ 1 → P k (t, ζ) = P l (t, ξ) → k = l ∧ ζ = ξ)
    (hU : ∀ k, IsOpen {x : S × T | ∃ ζ, ‖ζ‖ < 1 ∧ P k (x.2, ζ) = x.1})
    {X : κ → S → ℂ} {A : κ → Set S} (hX : ∀ k, ContinuousVectorOn id (X k) (A k))
    (hX0 : ∀ k, ∀ p ∈ A k, X k p ≠ 0) (hPA : ∀ k t ζ, ‖ζ‖ ≤ 1 → P k (t, ζ) ∈ A k)
    {Y₀ : S × T → ℂ}
    (hY : ContinuousVectorOn Prod.fst Y₀ {x | ∀ k ζ, ‖ζ‖ < 1 → P k (x.2, ζ) ≠ x.1})
    (hY0 : ∀ x : S × T, (∀ k ζ, ‖ζ‖ < 1 → P k (x.2, ζ) ≠ x.1) → Y₀ x ≠ 0) :
    ∃ Y : S × T → ℂ, ContinuousVectorOn Prod.fst Y {x | ∀ k, P k (x.2, 0) ≠ x.1} ∧
      (∀ x : S × T, (∀ k, P k (x.2, 0) ≠ x.1) → Y x ≠ 0) ∧
      ∀ x : S × T, (∀ k ζ, ‖ζ‖ < 1 → P k (x.2, ζ) ≠ x.1) → Y x = Y₀ x := by
  set O : Set (S × T) := {x | ∀ k ζ, ‖ζ‖ < 1 → P k (x.2, ζ) ≠ x.1}
  have hu : ∀ ζ : ℂ, ζ ≠ 0 → ‖ζ / ‖ζ‖‖ = 1 := fun ζ hζ => by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hζ)]
  have hO : ∀ k t ζ, ‖ζ‖ = 1 → (P k (t, ζ), t) ∈ O := fun k t ζ hζ l ξ hξ e => by
    obtain ⟨-, rfl⟩ := hi t l k ξ ζ hξ.le hζ.le e
    exact hξ.ne hζ
  -- the ratio to the frame, constant along the radii
  set Q : κ → T × ℂ → ℂ := fun k y =>
    Y₀ (P k (y.1, y.2 / ‖y.2‖), y.1) / X k (P k (y.1, y.2 / ‖y.2‖)) with hQ
  have hr : ContinuousOn (fun y : T × ℂ => (y.1, y.2 / ‖y.2‖)) {y | y.2 ≠ 0} :=
    continuousOn_fst.prodMk (continuousOn_snd.div (by fun_prop) fun y hy => by
      simpa using hy)
  have hrm : MapsTo (fun y : T × ℂ => (y.1, y.2 / ‖y.2‖)) {y | y.2 ≠ 0}
      (univ ×ˢ closedBall 0 1) := fun y hy =>
    ⟨mem_univ _, mem_closedBall_zero_iff.2 (hu _ hy).le⟩
  have hQc : ∀ k, ContinuousOn (Q k) {y | y.2 ≠ 0} := fun k => by
    have hb : ContinuousOn (fun y : T × ℂ => P k (y.1, y.2 / ‖y.2‖)) {y | y.2 ≠ 0} :=
      (hP k).comp hr hrm
    exact ContinuousVectorOn.div hb
      (hY.comp (g := fun y : T × ℂ => (P k (y.1, y.2 / ‖y.2‖), y.1)) (hb.prodMk continuousOn_fst)
        fun y hy => hO k _ _ (hu _ hy))
      ((hX k).comp hb fun y hy => hPA k _ _ (hu _ hy).le)
      fun y hy => hX0 k _ (hPA k _ _ (hu _ hy).le)
  -- the field
  set Y : S × T → ℂ := fun x => if h : ∃ k ζ, ‖ζ‖ < 1 ∧ P k (x.2, ζ) = x.1 then
    Q h.choose (x.2, h.choose_spec.choose) * X h.choose x.1 else Y₀ x with hYdef
  have hYO : ∀ x ∈ O, Y x = Y₀ x := fun x hx => dif_neg fun ⟨k, ζ, hζ, e⟩ => hx k ζ hζ e
  have hYD : ∀ k t ζ, ‖ζ‖ ≤ 1 → ζ ≠ 0 → Y (P k (t, ζ), t) = Q k (t, ζ) * X k (P k (t, ζ)) := by
    intro k t ζ hζ hζ0
    rcases hζ.lt_or_eq with hlt | heq
    · have h : ∃ l ξ, ‖ξ‖ < 1 ∧ P l (t, ξ) = P k (t, ζ) := ⟨k, ζ, hlt, rfl⟩
      obtain ⟨e₁, e₂⟩ := hi t _ k _ ζ h.choose_spec.choose_spec.1.le hζ h.choose_spec.choose_spec.2
      simp only [hYdef]
      rw [dif_pos h, e₂, e₁]
    · rw [hYO _ (hO k t ζ heq)]
      simp only [hQ, heq, Complex.ofReal_one, div_one]
      rw [div_mul_cancel₀ _ (hX0 k _ (hPA k t ζ hζ))]
  refine ⟨Y, ?_, fun x hx => ?_, hYO⟩
  · let e : κ → T × closedBall (0 : ℂ) 1 → S × T := fun k y => (P k (y.1, y.2), y.1)
    have he : ∀ k, Topology.IsClosedEmbedding (e k) := fun k => by
      have hc : Continuous (e k) := ((hP k).comp_continuous (by fun_prop)
        fun y : T × closedBall (0 : ℂ) 1 => ⟨mem_univ _, y.2.2⟩).prodMk continuous_fst
      refine hc.isClosedEmbedding fun y y' h => ?_
      have h2 : y.1 = y'.1 := congrArg Prod.snd h
      have h1 : P k (y.1, y.2) = P k (y'.1, y'.2) := congrArg Prod.fst h
      rw [← h2] at h1
      exact Prod.ext h2 (Subtype.ext (hi _ _ _ _ _ (mem_closedBall_zero_iff.1 y.2.2)
        (mem_closedBall_zero_iff.1 y'.2.2) h1).2)
    refine ContinuousVectorOn.of_isClosed
      (F := fun o : Option κ => o.elim O fun k => range (e k)) ?_ (fun x _ => ?_) ?_
    · rintro (_ | k)
      · have hOe : O = (⋃ k, {x : S × T | ∃ ζ, ‖ζ‖ < 1 ∧ P k (x.2, ζ) = x.1})ᶜ := by
          ext x
          simp [O]
        exact hOe ▸ (isOpen_iUnion hU).isClosed_compl
      · exact (he k).isClosed_range
    · by_cases h : x ∈ O
      · exact mem_iUnion.2 ⟨none, h⟩
      · simp only [O, mem_ofPred_eq, not_forall, not_not] at h
        obtain ⟨k, ζ, hζ, e⟩ := h
        exact mem_iUnion.2 ⟨some k, (x.2, ⟨ζ, mem_closedBall_zero_iff.2 hζ.le⟩), Prod.ext e rfl⟩
    · rintro (_ | k)
      · exact (hY.mono inter_subset_right).congr fun x hx => hYO x hx.2
      · have hq : ContinuousOn (fun x : S × T => Y x / X k x.1)
            ({x | ∀ k, P k (x.2, 0) ≠ x.1} ∩ range (e k)) := by
          refine ContinuousOn.mono (s := e k '' {y | (y.2 : ℂ) ≠ 0})
            ((he k).isInducing.continuousOn_image_iff.2 ?_) ?_
          · refine ((hQc k).comp (f := fun y : T × closedBall (0 : ℂ) 1 => (y.1, (y.2 : ℂ)))
              (by fun_prop) fun y hy => hy).congr fun y hy => ?_
            have hy1 := mem_closedBall_zero_iff.1 y.2.2
            simp only [comp_apply, e]
            rw [hYD k _ _ hy1 hy, mul_div_cancel_right₀ _ (hX0 k _ (hPA k _ _ hy1))]
          · rintro x ⟨hx, y, rfl⟩
            refine ⟨y, fun h0 => hx k ?_, rfl⟩
            simp only [e, h0]
        have hA : MapsTo Prod.fst ({x : S × T | ∀ k, P k (x.2, 0) ≠ x.1} ∩ range (e k)) (A k) := by
          rintro _ ⟨-, y, rfl⟩
          exact hPA k _ _ (mem_closedBall_zero_iff.1 y.2.2)
        exact (((hX k).comp continuousOn_fst hA).mul hq).congr fun x hx =>
          (div_mul_cancel₀ _ (hX0 k _ (hA hx))).symm
  · by_cases h : x ∈ O
    · rw [hYO x h]
      exact hY0 x h
    · simp only [O, mem_ofPred_eq, not_forall, not_not] at h
      obtain ⟨k, ζ, hζ, e⟩ := h
      have hζ0 : ζ ≠ 0 := by
        rintro rfl
        exact hx k e
      rw [show x = (P k (x.2, ζ), x.2) from Prod.ext e.symm rfl, hYD k _ ζ hζ.le hζ0]
      exact mul_ne_zero (div_ne_zero (hY0 _ (hO k _ _ (hu _ hζ0)))
        (hX0 k _ (hPA k _ _ (hu _ hζ0).le))) (hX0 k _ (hPA k _ _ hζ.le))

end FloerAnalysis.TriangleSpinClass

end
