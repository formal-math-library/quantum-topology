/-
A gauge along a rectangle glued at its last end with one along a disc.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.Exists
import Canon.Lemmas.FloerTheory.RectangleSigns.Orientation.Setting
import Canon.Lemmas.FloerTheory.RectangleSigns.Vertex.EndPotentials
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexLaw.GluedTerm
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GlueField

/-!
# Gauges glued at the last end

Let a chart family be that of a rectangle before the neck and that of a disc moved out after it.
Sections and gauges of the two that agree where they overlap glue to a gauge along the glued
section, with the vertex and the angles of the far end of the disc at the last end.  Its fields are
those of the rectangle before the neck and those of the disc, with the family moved, after it.

## Main definitions

* `FloerTheory.RectangleSigns.IsGluedChart`: a chart family of the two.
* `FloerTheory.RectangleSigns.glueEnd`: a field glued at the last end.

## Main results

* `FloerTheory.RectangleSigns.isRectangleGauge_glueEnd`: the glued gauge.
* `FloerTheory.RectangleSigns.IsGluedChart.fields_main`,
  `FloerTheory.RectangleSigns.IsGluedChart.fields_moved`: the fields.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.IndexBridge FloerAnalysis.GLUB

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ}

/-- The field `f` before the time `T` and the field `g` moved out by `2 T` after it. -/
def glueEnd {Y : Type*} (T : ℝ) (f g : ℝ × ℝ → Y) (p : ℝ × ℝ) : Y :=
  glueField f g T (p + (0, -T))

section Field

variable {Y : Type*} {T M : ℝ} {f g : ℝ × ℝ → Y}

/-- The glued field before and after the time `T`. -/
theorem glueEnd_apply (p : ℝ × ℝ) :
    glueEnd T f g p = if p.2 ≤ T then f p else g (p + (0, -(2 * T))) := by
  obtain ⟨s, t⟩ := p
  simp only [glueEnd, glueField, Prod.mk_add_mk, add_zero]
  split_ifs with h₁ h₂ h₂ <;> first
    | (exfalso; linarith)
    | (congr 2; ring)

variable (hfg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', M ≤ t → t' ≤ -M → f (s, t) = g (s, t'))
include hfg

/-- Fields that agree in the overlap glue to the first up to its end. -/
theorem glueEnd_eq_main {p : ℝ × ℝ} (hp : p ∈ strip) (h : p.2 ≤ 2 * T - M) :
    glueEnd T f g p = f p := by
  obtain ⟨s, t⟩ := p
  rw [glueEnd_apply]
  split_ifs with h'
  · rfl
  · simp only [Prod.mk_add_mk, add_zero] at h h' ⊢
    exact (hfg s hp.1 t _ (by linarith) (by linarith)).symm

/-- Fields that agree in the overlap glue to the second from its beginning. -/
theorem glueEnd_eq_moved (hMT : M ≤ T) {p : ℝ × ℝ} (hp : p ∈ strip) (h : M ≤ p.2) :
    glueEnd T f g p = g (p + (0, -(2 * T))) := by
  obtain ⟨s, t⟩ := p
  rw [glueEnd_apply]
  split_ifs with h'
  · simp only [Prod.mk_add_mk, add_zero] at h h' ⊢
    exact hfg s hp.1 t _ h (by linarith)
  · rfl

/-- Near an interior point before the end of the first it is the first. -/
theorem glueEnd_eventuallyEq_main {p : ℝ × ℝ} (hp : p ∈ interior strip)
    (h : p.2 < 2 * T - M) : glueEnd T f g =ᶠ[𝓝 p] f := by
  filter_upwards [isOpen_interior.mem_nhds hp,
    continuous_snd.continuousAt.preimage_mem_nhds (Iio_mem_nhds h)] with w hw ht
  exact glueEnd_eq_main hfg (interior_subset hw) (le_of_lt ht)

/-- Near an interior point after the beginning of the second it is the second, moved. -/
theorem glueEnd_eventuallyEq_moved (hMT : M ≤ T) {p : ℝ × ℝ} (hp : p ∈ interior strip)
    (h : M < p.2) : glueEnd T f g =ᶠ[𝓝 p] fun w => g (w + (0, -(2 * T))) := by
  filter_upwards [isOpen_interior.mem_nhds hp,
    continuous_snd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h)] with w hw ht
  exact glueEnd_eq_moved hfg hMT (interior_subset hw) (le_of_lt ht)

end Field

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {T R M : ℝ}
  {Φ Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))}

/-- `Φ` is `Φ₁` on its source before the time `2 T - R` and `Φ₂` moved out by `2 T` on its source
after the time `R`. -/
structure IsGluedChart (T R : ℝ) (Φ Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X)
    (V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))) : Prop where
  isOpen_main : IsOpen V₁
  isOpen_moved : IsOpen V₂
  contMDiffOn_main : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ₁ V₁
  contMDiffOn_moved : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ₂ V₂
  main : ∀ q ∈ V₁, q.1.2 < 2 * T - R → Φ q = Φ₁ q
  moved : ∀ q, R < q.1.2 → (q.1 + (0, -(2 * T)), q.2) ∈ V₂ →
    Φ q = Φ₂ (q.1 + (0, -(2 * T)), q.2)

namespace IsGluedChart

variable (hΦ : IsGluedChart T R Φ Φ₁ Φ₂ V₁ V₂)
include hΦ

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The first family is differentiable near the points of its source. -/
theorem eventually_mdifferentiableAt_main {a : (ℝ × ℝ) × (Fin d → ℂ)} (ha : a ∈ V₁) :
    ∀ᶠ b in 𝓝 a, MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ₁ b := by
  filter_upwards [hΦ.isOpen_main.mem_nhds ha] with b hb
  exact (hΦ.contMDiffOn_main.contMDiffAt (hΦ.isOpen_main.mem_nhds hb)).mdifferentiableAt
    (by simp)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The second family is differentiable near the points of its source. -/
theorem eventually_mdifferentiableAt_moved {a : (ℝ × ℝ) × (Fin d → ℂ)} (ha : a ∈ V₂) :
    ∀ᶠ b in 𝓝 a, MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ₂ b := by
  filter_upwards [hΦ.isOpen_moved.mem_nhds ha] with b hb
  exact (hΦ.contMDiffOn_moved.contMDiffAt (hΦ.isOpen_moved.mem_nhds hb)).mdifferentiableAt
    (by simp)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Near a point of the first source before the end the family is the first. -/
theorem eventuallyEq_main {p : ℝ × ℝ} {w : Fin d → ℂ} (hq : (p, w) ∈ V₁)
    (h : p.2 < 2 * T - R) : Φ =ᶠ[𝓝 (p, w)] fun q => Φ₁ (q.1 + (0, 0), q.2) := by
  have hc : Continuous fun q : (ℝ × ℝ) × (Fin d → ℂ) => q.1.2 := continuous_snd.comp continuous_fst
  filter_upwards [hΦ.isOpen_main.mem_nhds hq,
    hc.continuousAt.eventually (eventually_lt_nhds (α := ℝ) h)] with q hq' ht
  rw [show q.1 + ((0 : ℝ), (0 : ℝ)) = q.1 by simp]
  exact hΦ.main q hq' ht

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- Near a point over the second source after the beginning it is the second, moved. -/
theorem eventuallyEq_moved {p : ℝ × ℝ} {w : Fin d → ℂ} (hq : (p + (0, -(2 * T)), w) ∈ V₂)
    (h : R < p.2) : Φ =ᶠ[𝓝 (p, w)] fun q => Φ₂ (q.1 + (0, -(2 * T)), q.2) := by
  have hc : Continuous fun q : (ℝ × ℝ) × (Fin d → ℂ) => q.1.2 := continuous_snd.comp continuous_fst
  have hs : Continuous fun q : (ℝ × ℝ) × (Fin d → ℂ) =>
      ((q.1 + (0, -(2 * T)), q.2) : (ℝ × ℝ) × (Fin d → ℂ)) :=
    (continuous_fst.add continuous_const).prodMk continuous_snd
  filter_upwards [hc.continuousAt.eventually (eventually_gt_nhds (α := ℝ) h),
    hs.continuousAt.preimage_mem_nhds
      (hΦ.isOpen_moved.mem_nhds (x := (((p, w) : (ℝ × ℝ) × (Fin d → ℂ)).1 + (0, -(2 * T)), w)) hq)]
    with q ht hq'
  exact hΦ.moved q ht hq'

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The fibre derivative and the reading of `i` before the end. -/
theorem derivs_main {p : ℝ × ℝ} {w : Fin d → ℂ} (hq : (p, w) ∈ V₁) (h : p.2 < 2 * T - R) :
    fibreDeriv Φ (p, w) = fibreDeriv Φ₁ (p, w) ∧ chartI Φ (p, w) = chartI Φ₁ (p, w) := by
  have hd := (hΦ.eventually_mdifferentiableAt_main hq).self_of_nhds
  have e : p + ((0 : ℝ), (0 : ℝ)) = p := by simp
  have hd' : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) Φ₁
      (((p, w) : (ℝ × ℝ) × (Fin d → ℂ)).1 + (0, 0), w) := e.symm ▸ hd
  have h₁ := fibreDeriv_congr_translate hd' (hΦ.eventuallyEq_main hq h)
  have h₂ := chartI_congr_translate hd' (hΦ.eventuallyEq_main hq h)
  simp only [e] at h₁ h₂
  exact ⟨h₁, h₂⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The fibre derivative and the reading of `i` after the beginning. -/
theorem derivs_moved {p : ℝ × ℝ} {w : Fin d → ℂ} (hq : (p + (0, -(2 * T)), w) ∈ V₂)
    (h : R < p.2) :
    fibreDeriv Φ (p, w) = fibreDeriv Φ₂ (p + (0, -(2 * T)), w) ∧
      chartI Φ (p, w) = chartI Φ₂ (p + (0, -(2 * T)), w) :=
  ⟨fibreDeriv_congr_translate (hΦ.eventually_mdifferentiableAt_moved hq).self_of_nhds
      (hΦ.eventuallyEq_moved hq h),
    chartI_congr_translate (hΦ.eventually_mdifferentiableAt_moved hq).self_of_nhds
      (hΦ.eventuallyEq_moved hq h)⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] hΦ in
/-- An interior point is neither puncture. -/
theorem ne_of_mem_interior {p : ℝ × ℝ} (hp : p ∈ interior strip) (c : ℝ) : p ≠ (0, c) := by
  rw [strip, interior_prod_eq, interior_Icc, interior_univ] at hp
  exact fun e => (lt_irrefl (0 : ℝ)) (e ▸ hp.1).1

end IsGluedChart

section Fields

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {Φ Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {f₁ f₂ : ℝ × ℝ → Fin d → ℂ}
  {G₁ G₂ : ℝ × ℝ → RealLinearMaps d} {J : RectangleFields S d} {H : ℝ}
  (hΦ : IsGluedChart T R Φ Φ₁ Φ₂ V₁ V₂) (hRM : R ≤ M) (hMT : M ≤ T)
  (hf : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', M ≤ t → t' ≤ -M → f₁ (s, t) = f₂ (s, t'))
  (hG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', M ≤ t → t' ≤ -M → G₁ (s, t) = G₂ (s, t'))
include hΦ hRM hMT hf hG

omit hMT in
/-- **The fields before the neck** are those of the rectangle. -/
theorem IsGluedChart.fields_main {p : ℝ × ℝ} (hp : p ∈ interior strip)
    (hmem : p ∈ rectangleStrip H) (hq : (p, f₁ p) ∈ V₁) (h : p.2 < 2 * T - M) (σ : ℝ) :
    gaugedStructure J H Φ (glueEnd T f₁ f₂) (glueEnd T G₁ G₂) (σ, p) =
        gaugedStructure J H Φ₁ f₁ G₁ (σ, p) ∧
      gaugedTerm J H Φ (glueEnd T f₁ f₂) (glueEnd T G₁ G₂) p = gaugedTerm J H Φ₁ f₁ G₁ p := by
  have e : p + ((0 : ℝ), (0 : ℝ)) = p := by simp
  have hfe := glueEnd_eventuallyEq_main hf hp h
  have hGe := glueEnd_eventuallyEq_main hG hp h
  have hd := hΦ.eventually_mdifferentiableAt_main hq
  have hΦe := hΦ.eventuallyEq_main hq (lt_of_lt_of_le h (by linarith))
  rw [← hfe.eq_of_nhds] at hΦe
  have hne := IsGluedChart.ne_of_mem_interior hp 0
  constructor
  · have key := stripStructure_congr_translate (Dom := rectangleStrip H)
      (Dom' := rectangleStrip H) (τ := 0) (Φ := Φ₁) (J := fun x => J (H, trianglePoint x))
      (J' := fun x => J (H, trianglePoint x)) (G := G₁) (G' := glueEnd T G₁ G₂) (f := f₁) hmem
      (e.symm ▸ hmem) (by rw [e]) (by rw [e]; exact hGe.eq_of_nhds)
      (by rw [e]; exact hfe.eq_of_nhds)
      (by rw [e]; exact hd.self_of_nhds) hΦe σ
    rw [e] at key
    exact key
  · have key := stripTerm_congr_translate (τ := 0) (Φ := Φ₁) (G := G₁) (f := f₁)
      (J := fun x => J (H, trianglePoint x)) (J' := fun x => J (H, trianglePoint x)) hp hne
      (by rw [e]; exact hne) (by rw [e])
      (hGe.trans (Eventually.of_forall fun x => by simp [show x + ((0 : ℝ), (0 : ℝ)) = x by simp]))
      (hfe.trans (Eventually.of_forall fun x => by simp [show x + ((0 : ℝ), (0 : ℝ)) = x by simp]))
      (by rw [e]; exact hd) hΦe
    rw [e] at key
    exact key

/-- **The fields after the neck** are those of the disc for the moved family. -/
theorem IsGluedChart.fields_moved {p : ℝ × ℝ} (hp : p ∈ interior strip)
    (hmem : p ∈ rectangleStrip H) (hq : (p + (0, -(2 * T)), f₂ (p + (0, -(2 * T)))) ∈ V₂)
    (h : M < p.2) (σ : ℝ) :
    gaugedStructure J H Φ (glueEnd T f₁ f₂) (glueEnd T G₁ G₂) (σ, p) =
        stripStructure strip Φ₂ (fun q => G₂ q.1)
          (fun x => J (H, trianglePoint (x + (0, 2 * T)))) f₂ (σ, p + (0, -(2 * T))) ∧
      gaugedTerm J H Φ (glueEnd T f₁ f₂) (glueEnd T G₁ G₂) p =
        stripTerm Φ₂ (fun q => G₂ q.1) (fun x => J (H, trianglePoint (x + (0, 2 * T)))) f₂
          (p + (0, -(2 * T))) := by
  have hfe := glueEnd_eventuallyEq_moved hf hMT hp h
  have hGe := glueEnd_eventuallyEq_moved hG hMT hp h
  have hd := hΦ.eventually_mdifferentiableAt_moved hq
  have hΦe := hΦ.eventuallyEq_moved hq (lt_of_le_of_lt hRM h)
  rw [← hfe.eq_of_nhds] at hΦe
  have hJ : J (H, trianglePoint p) =
      J (H, trianglePoint (p + (0, -(2 * T)) + (0, 2 * T))) := by
    rw [show p + ((0 : ℝ), -(2 * T)) + (0, 2 * T) = p by simp [add_assoc]]
  have hmove : p + ((0 : ℝ), -(2 * T)) ∈ interior strip := by
    rw [strip, interior_prod_eq, interior_univ, mem_prod] at hp ⊢
    exact ⟨by simpa using hp.1, mem_univ _⟩
  exact ⟨stripStructure_congr_translate (Dom := strip) (τ := -(2 * T)) (Φ := Φ₂)
      (J := fun x => J (H, trianglePoint (x + (0, 2 * T)))) (G := G₂) (G' := glueEnd T G₁ G₂)
      (f := f₂) hmem (interior_subset hmove) hJ hGe.eq_of_nhds hfe.eq_of_nhds hd.self_of_nhds hΦe σ,
    stripTerm_congr_translate (τ := -(2 * T)) (Φ := Φ₂) (G := G₂) (f := f₂)
      (J := fun x => J (H, trianglePoint (x + (0, 2 * T)))) hp
      (IsGluedChart.ne_of_mem_interior hp 0) (IsGluedChart.ne_of_mem_interior hmove 0) hJ hGe hfe
      hd hΦe⟩

end Fields

section Gauge

variable {Ta Tb Tc Td : Set X} {F : FramedQuadruple (d := d) Ta Tb Tc Td} {H : ℝ} {k₁ k : ℤ}
  {x y z v w : X} {f₁ f₂ : ℝ × ℝ → Fin d → ℂ} {G₁ G₂ : ℝ × ℝ → RealLinearMaps d}

/-- The limits of a field of the abscissa at the last end. -/
theorem tendsto_of_fst {g : ℝ → RealLinearMaps d} (hg : ContDiff ℝ 1 g)
    {u : ℝ × ℝ → RealLinearMaps d} {c s : ℝ}
    (hu : ∀ p ∈ strip, c < p.2 → u p = g p.1) :
    Tendsto u (rectangleEndNhds 3 s) (𝓝 (g s)) ∧
      Tendsto (fderivWithin ℝ u strip) (rectangleEndNhds 3 s)
        (𝓝 ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv g s))) := by
  have hfst : Tendsto (fun p : ℝ × ℝ => p.1) (rectangleEndNhds 3 s) (𝓝 s) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hev : ∀ᶠ p : ℝ × ℝ in rectangleEndNhds 3 s, p ∈ strip ∧ c < p.2 := by
    filter_upwards [(eventually_mem_nhdsWithin (a := s) (s := Icc (0 : ℝ) 1)).prod_inl
      (rectangleEndFilter 3), Filter.Eventually.prod_inr (p := fun t : ℝ => c < t)
        (show ∀ᶠ t in rectangleEndFilter 3, c < t from eventually_gt_atTop c)
        (𝓝[Icc (0 : ℝ) 1] s)] with p h₁ h₂
    exact ⟨⟨h₁, mem_univ _⟩, h₂⟩
  refine ⟨((hg.continuous.tendsto s).comp hfst).congr' (hev.mono fun p hp => (hu p hp.1 hp.2).symm),
    ?_⟩
  have hl : Tendsto (fun p : ℝ × ℝ => (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv g p.1))
      (rectangleEndNhds 3 s) (𝓝 ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv g s))) :=
    (((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) (RealLinearMaps d)
      (ContinuousLinearMap.fst ℝ ℝ ℝ)).continuous.comp
        (hg.continuous_deriv le_rfl)).tendsto s).comp hfst
  refine hl.congr' (hev.mono fun p hp => ?_)
  have hsd : UniqueDiffWithinAt ℝ strip p :=
    ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) p hp.1
  have he : u =ᶠ[𝓝[strip] p] fun q => g q.1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (continuous_snd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hp.2))] with q hq ht
    exact hu q hq ht
  rw [he.fderivWithin_eq (hu p hp.1 hp.2)]
  have hga : HasDerivAt g (deriv g p.1) p.1 := (hg.differentiable one_ne_zero p.1).hasDerivAt
  have hc : HasFDerivWithinAt (fun q : ℝ × ℝ => g q.1) _ strip p :=
    (hga.hasFDerivAt.comp p (hasFDerivAt_fst (p := p))).hasFDerivWithinAt
  rw [hc.fderivWithin hsd]
  exact ContinuousLinearMap.ext fun q => by simp

variable (hΦ : IsGluedChart T R Φ Φ₁ Φ₂ V₁ V₂) (hH : 0 < H) (hRM : R ≤ M) (hHM : H + 1 ≤ M)
  (hMT : M < T)
  (hf : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', M ≤ t → t' ≤ -M → f₁ (s, t) = f₂ (s, t'))
  (hG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', M ≤ t → t' ≤ -M → G₁ (s, t) = G₂ (s, t'))
  (hV₁ : ∀ p ∈ rectangleStrip H, (p, f₁ p) ∈ V₁ ∧ (p, (0 : Fin d → ℂ)) ∈ V₁)
  (hV₂ : ∀ p ∈ strip, (p, f₂ p) ∈ V₂ ∧ (p, (0 : Fin d → ℂ)) ∈ V₂)
  (h₁ : IsRectangleGauge F H Φ₁ x y z v k₁ f₁ G₁)
  (hs₂ : ContDiffOn ℝ ∞ G₂ strip)
  (hu₂ : ∀ p ∈ strip, IsUnit (G₂ p) ∧ G₂ p * Gauge.mulI d = chartI Φ₂ (p, f₂ p) * G₂ p)
  (he₀ : ∀ t, fibreDeriv Φ₂ ((0, t), f₂ (0, t)) * G₂ (0, t) =
    (F.edgeFrame 3 (Φ₂ ((0, t), f₂ (0, t)))).restrictScalars ℝ)
  (he₁ : ∀ t, fibreDeriv Φ₂ ((1, t), f₂ (1, t)) * G₂ (1, t) =
    (F.edgeFrame 0 (Φ₂ ((1, t), f₂ (1, t)))).restrictScalars ℝ)
  (hend : ∀ p ∈ strip, M ≤ p.2 → fibreDeriv Φ₂ (p, 0) * G₂ p =
    F.endFrames x y z w 3 * TR.endRotation (F.angles x y z w k 3) p.1)
include hΦ hH hRM hHM hMT hf hG hV₁ hV₂ h₁ hs₂ hu₂ he₀ he₁ hend

/-- **The glued gauge.** -/
theorem isRectangleGauge_glueEnd :
    IsRectangleGauge F H Φ x y z w k (glueEnd T f₁ f₂) (glueEnd T G₁ G₂) := by
  have hstrip : ∀ {p : ℝ × ℝ}, p ∈ rectangleStrip H → p ∈ strip := fun hp => hp.1
  have hsh : ∀ {p : ℝ × ℝ}, p ∈ strip → p + (0, -(2 * T)) ∈ strip :=
    fun hp => ⟨by simpa using hp.1, mem_univ _⟩
  have hmain : ∀ p ∈ rectangleStrip H, p.2 ≤ T →
      glueEnd T f₁ f₂ p = f₁ p ∧ glueEnd T G₁ G₂ p = G₁ p ∧
      fibreDeriv Φ (p, f₁ p) = fibreDeriv Φ₁ (p, f₁ p) ∧ chartI Φ (p, f₁ p) = chartI Φ₁ (p, f₁ p) ∧
      Φ (p, f₁ p) = Φ₁ (p, f₁ p) := fun p hp ht => by
    obtain ⟨a, b⟩ := hΦ.derivs_main (hV₁ p hp).1 (by linarith)
    exact ⟨glueEnd_eq_main hf (hstrip hp) (by linarith),
      glueEnd_eq_main hG (hstrip hp) (by linarith), a, b,
      hΦ.main _ (hV₁ p hp).1 (show p.2 < _ by linarith)⟩
  have hmoved : ∀ p ∈ rectangleStrip H, T < p.2 →
      glueEnd T f₁ f₂ p = f₂ (p + (0, -(2 * T))) ∧
      glueEnd T G₁ G₂ p = G₂ (p + (0, -(2 * T))) ∧
      fibreDeriv Φ (p, f₂ (p + (0, -(2 * T)))) =
        fibreDeriv Φ₂ (p + (0, -(2 * T)), f₂ (p + (0, -(2 * T)))) ∧
      chartI Φ (p, f₂ (p + (0, -(2 * T)))) =
        chartI Φ₂ (p + (0, -(2 * T)), f₂ (p + (0, -(2 * T)))) ∧
      Φ (p, f₂ (p + (0, -(2 * T)))) =
        Φ₂ (p + (0, -(2 * T)), f₂ (p + (0, -(2 * T)))) := fun p hp ht => by
    have hq := (hV₂ _ (hsh (hstrip hp))).1
    obtain ⟨a, b⟩ := hΦ.derivs_moved hq (by linarith)
    exact ⟨glueEnd_eq_moved hf hMT.le (hstrip hp) (by linarith),
      glueEnd_eq_moved hG hMT.le (hstrip hp) (by linarith), a, b,
      hΦ.moved (p, _) (show R < p.2 by linarith) hq⟩
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun i p hi => ?_, fun j s hs => ?_⟩
  · rcases lt_or_ge p.2 (2 * T - M) with ht | ht
    · refine (h₁.contDiffOn p hp).congr_of_eventuallyEq ?_
        (glueEnd_eq_main hG (hstrip hp) ht.le)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (continuous_snd.continuousAt.preimage_mem_nhds (Iio_mem_nhds ht))] with q hq hqt
      exact glueEnd_eq_main hG (hstrip hq) (le_of_lt hqt)
    · have hM : M < p.2 := by linarith
      refine (((hs₂ _ (hsh (hstrip hp))).comp p
        (contDiff_id.add contDiff_const).contDiffWithinAt fun q hq => hsh hq).mono
          (fun q hq => hstrip hq)).congr_of_eventuallyEq ?_
        (glueEnd_eq_moved hG hMT.le (hstrip hp) hM.le)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (continuous_snd.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hM))] with q hq hqt
      exact glueEnd_eq_moved hG hMT.le (hstrip hq) (le_of_lt hqt)
  · rcases le_or_gt p.2 T with ht | ht
    · obtain ⟨a, b, -, e, -⟩ := hmain p hp ht
      rw [a, b, e]
      exact h₁.frame p hp
    · obtain ⟨a, b, -, e, -⟩ := hmoved p hp ht
      rw [a, b, e]
      exact hu₂ _ (hsh (hstrip hp))
  · have hp := (hi.mem hH).1
    rcases le_or_gt p.2 T with ht | ht
    · obtain ⟨a, b, c, -, e⟩ := hmain p hp ht
      rw [a, b, c, e]
      exact h₁.edge i p hi
    · obtain ⟨a, b, c, -, e⟩ := hmoved p hp ht
      rw [a, b, c, e]
      obtain ⟨s, t⟩ := p
      simp only at ht
      fin_cases i <;> simp only [IsRectangleEdge, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, mem_Ioo] at hi
      · simpa [hi] using he₁ (t + -(2 * T))
      · linarith [hi.2]
      · linarith [hi.2.2]
      · simpa [hi.1] using he₀ (t + -(2 * T))
  · have hL : ∀ j : Fin 4, j ≠ 3 → ∀ q ∈ strip, q.2 < -1 →
        (rectangleEndLine H j q).2 < 2 * T - M := fun j hj q _ hq2 => by
      fin_cases j
      · simp [rectangleEndLine]; linarith
      · have := abs_lt.1 (abs_cornerInv_sub_lt (c := 0) (w := q) hq2.le)
        simp [rectangleEndLine]; linarith
      · have := abs_lt.1 (abs_cornerInv_sub_lt (c := H) (w := q) hq2.le)
        simp [rectangleEndLine]; linarith
      · exact absurd rfl hj
    by_cases hj : j = 3
    · subst hj
      refine tendsto_of_fst (contDiff_const.mul
        (TR.contDiff_endRotation _)) (c := 2 * T + M) fun p hp ht => ?_
      show fibreDeriv Φ (p, 0) * glueEnd T G₁ G₂ p = _
      obtain ⟨a, -⟩ := hΦ.derivs_moved (hV₂ _ (hsh hp)).2 (by linarith)
      rw [a, glueEnd_eq_moved hG hMT.le hp (by linarith),
        hend _ (hsh hp) (by simp; linarith)]
      simp
    · obtain ⟨hlim, hlim'⟩ := h₁.tendsto j s hs
      have hlf : rectangleEndFilter j = atBot := by
        fin_cases j <;> first | rfl | exact absurd rfl hj
      have hev : ∀ᶠ q in rectangleEndNhds j s, q ∈ strip ∧ q.2 < -1 := by
        filter_upwards [(eventually_mem_nhdsWithin (a := s) (s := Icc (0 : ℝ) 1)).prod_inl
          (rectangleEndFilter j), Filter.Eventually.prod_inr (p := fun t : ℝ => t < -1)
            (show ∀ᶠ t in rectangleEndFilter j, t < -1 by
              rw [hlf]; exact eventually_lt_atBot _)
            (𝓝[Icc (0 : ℝ) 1] s)] with q a b
        exact ⟨⟨a, mem_univ _⟩, b⟩
      obtain ⟨M₀, -, hM₀⟩ := exists_rectangleEndLine hH 0
      have hin : ∀ᶠ q in rectangleEndNhds j s,
          ∀ᶠ q' in 𝓝[strip] q, rectangleEndLine H j q' ∈ rectangleStrip H := by
        obtain ⟨hUo, hUl, -⟩ := rectangleEndTimes_mem M₀ j
        filter_upwards [hev, Filter.Eventually.prod_inr (p := (· ∈ rectangleEndTimes M₀ j)) hUl
          (𝓝[Icc (0 : ℝ) 1] s)] with q hq hqU
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
          ((hUo.preimage continuous_snd).mem_nhds hqU)] with q' h₁ h₂
        exact (hM₀ j q' ⟨h₁.1, h₂⟩).1
      have heq : ∀ᶠ q in rectangleEndNhds j s,
          (fun q => fibreDeriv Φ (rectangleEndLine H j q, 0) *
            glueEnd T G₁ G₂ (rectangleEndLine H j q)) =ᶠ[𝓝[strip] q]
          fun q => fibreDeriv Φ₁ (rectangleEndLine H j q, 0) * G₁ (rectangleEndLine H j q) := by
        filter_upwards [hev, hin] with q hq hq'
        filter_upwards [hq', self_mem_nhdsWithin, nhdsWithin_le_nhds
          (continuous_snd.continuousAt.preimage_mem_nhds (Iio_mem_nhds hq.2))] with q' h h' h''
        have ht := hL j hj q' h' h''
        rw [(hΦ.derivs_main (hV₁ _ h).2 (by linarith)).1,
          glueEnd_eq_main hG (hstrip h) ht.le]
      have hval : F.endFrames x y z w j = F.endFrames x y z v j ∧
          F.angles x y z w k j = F.angles x y z v k₁ j := by
        fin_cases j <;> first
          | exact absurd rfl hj
          | exact ⟨by simp [FramedQuadruple.endFrames], by simp [FramedQuadruple.angles]⟩
      have hself : ∀ᶠ q in rectangleEndNhds j s, q ∈ strip := hev.mono fun q hq => hq.1
      rw [hval.1, hval.2]
      exact ⟨hlim.congr' ((heq.and hself).mono fun q hq =>
          (hq.1.eq_of_nhdsWithin hq.2).symm),
        hlim'.congr' ((heq.and hself).mono fun q hq =>
          (hq.1.fderivWithin_eq (hq.1.eq_of_nhdsWithin hq.2)).symm)⟩

end Gauge

end FloerTheory.RectangleSigns

end
