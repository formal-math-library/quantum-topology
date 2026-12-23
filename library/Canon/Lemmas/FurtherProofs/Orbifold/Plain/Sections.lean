/-
Sections of class `L²_1` over manifolds and over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.SmoothSection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Jets
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.SmoothSection
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.WindowVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Jets

/-!
# Sections over manifolds and orbifolds

If an orbifold with a bundle is a manifold with a bundle, then the smooth sections, their
derivatives, the volume and the sections of class `L²_1` are the same.

## Main definitions

* `FurtherProofs.Orbifold.MetricBundle.IsPlain.lpEquiv`: the square integrable sections.
* `FurtherProofs.Orbifold.MetricBundle.IsPlain.jetEquiv`: the sections of class `L²_1`.
* `FurtherProofs.Orbifold.MetricBundle.IsPlain.sectionEquiv`: the smooth sections.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsPlain.isSmooth_iff`,
  `FurtherProofs.Orbifold.MetricBundle.IsPlain.deriv_eq`: smooth sections.
* `FurtherProofs.Orbifold.MetricBundle.IsPlain.volume_eq`: the volume.
-/

open scoped Manifold ContDiff
open Set Filter Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle.IsPlain

open OrbifoldSpace

/-- Equal measures have the same square integrable functions. -/
private theorem exists_lpEquiv {M : Type*} [MeasurableSpace M] {μ ν : Measure M} (h : μ = ν)
    (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ∃ e : Lp W 2 μ ≃ₗᵢ[ℝ] Lp W 2 ν, ∀ f, ⇑(e f) = f := by
  subst h
  exact ⟨.refl ℝ _, fun _ => rfl⟩

/-- Equal measures have the same closed spaces of pairs of functions. -/
private theorem exists_pairEquiv {M : Type*} [MeasurableSpace M] {μ ν : Measure M} (h : μ = ν)
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {p : Submodule ℝ (WithLp 2 (Lp V 2 μ × Lp W 2 μ))}
    {q : Submodule ℝ (WithLp 2 (Lp V 2 ν × Lp W 2 ν))}
    (hpq : ∀ (J : WithLp 2 (Lp V 2 μ × Lp W 2 μ)) (K : WithLp 2 (Lp V 2 ν × Lp W 2 ν)),
      ⇑J.fst = K.fst → ⇑J.snd = K.snd → (J ∈ p ↔ K ∈ q)) :
    ∃ a : p.topologicalClosure ≃ₗᵢ[ℝ] q.topologicalClosure,
      ∀ J, ⇑(a J).1.fst = J.1.fst ∧ ⇑(a J).1.snd = J.1.snd := by
  subst h
  obtain rfl : p = q := Submodule.ext fun J => hpq J J rfl rfl
  exact ⟨.refl ℝ _, fun _ => ⟨rfl, rfl⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
  {T : MetricFrame I M n} {S : InstantonKnot.MetricFrame I M n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {F : MetricBundle T V} {G : InstantonKnot.MetricBundle S V}
  (h : F.IsPlain G) {w : M → V}
include h

section

variable [FiniteDimensional ℝ V]

/-- **The same sections are smooth.** -/
theorem isSmooth_iff : F.IsSmooth w ↔ G.IsSmooth w := by
  rw [MetricBundle.isSmooth_iff, InstantonKnot.MetricBundle.isSmooth_iff]
  exact forall_congr' fun x => h.isBelow.isSmoothAt_comp_iff.symm

/-- **They have the same derivatives.** -/
theorem deriv_eq (hw : F.IsSmooth w) (i : Fin n) : F.deriv i w = G.deriv i w :=
  funext fun x => (h.isBelow.deriv_comp (hw.isDiffAt x) i).symm

theorem gradient_eq (hw : F.IsSmooth w) : F.gradient w = G.gradient w :=
  funext fun x => PiLp.ext fun i => congrFun (h.deriv_eq hw i) x

theorem orderSize_eq (hw : F.IsSmooth w) (m : ℕ) : F.orderSize m w = G.orderSize m w :=
  have := FiniteDimensional.complete ℝ E
  funext fun x => (h.isBelow.orderSize_comp m (hw.isSmoothAt x)).symm

end

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]

theorem volume_eq : T.volume = S.volume := by simpa using h.map_volume.symm

/-- **The square integrable sections** are the same. -/
def lpEquiv (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    Lp W 2 T.volume ≃ₗᵢ[ℝ] Lp W 2 S.volume := (exists_lpEquiv h.volume_eq W).choose

theorem coeFn_lpEquiv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : Lp W 2 T.volume) :
    ⇑(h.lpEquiv W f) = f := (exists_lpEquiv h.volume_eq W).choose_spec f

variable [FiniteDimensional ℝ V]

/-- Smooth sections with their derivatives correspond. -/
private theorem isJet_iff {J : JetSpace T V} {K : InstantonKnot.MetricBundle.JetSpace S V}
    (h1 : ⇑J.fst = K.fst) (h2 : ⇑J.snd = K.snd) : F.IsJet J w ↔ G.IsJet K w := by
  constructor
  · rintro ⟨h3, h4, h5⟩
    refine ⟨h.isSmooth_iff.1 h3, ?_, ?_⟩
    · rwa [← h1, ← h.volume_eq]
    · rwa [← h2, ← h.volume_eq, ← h.gradient_eq h3]
  · rintro ⟨h3, h4, h5⟩
    rw [← h.isSmooth_iff] at h3
    refine ⟨h3, ?_, ?_⟩
    · rwa [h1, h.volume_eq]
    · rwa [h2, h.volume_eq, h.gradient_eq h3]

private theorem exists_jetEquiv : ∃ a : F.jets ≃ₗᵢ[ℝ] G.jets,
    ∀ J, ⇑(a J).1.fst = J.1.fst ∧ ⇑(a J).1.snd = J.1.snd :=
  exists_pairEquiv h.volume_eq fun _ _ h1 h2 =>
    exists_congr fun _ => and_congr_right fun _ => h.isJet_iff h1 h2

/-- **The sections of class `L²_1`** are the same. -/
def jetEquiv : F.jets ≃ₗᵢ[ℝ] G.jets := h.exists_jetEquiv.choose

theorem isJet_jetEquiv_iff {J : F.jets} : G.IsJet (h.jetEquiv J).1 w ↔ F.IsJet J.1 w :=
  (h.isJet_iff (h.exists_jetEquiv.choose_spec J).1.symm
    (h.exists_jetEquiv.choose_spec J).2.symm).symm

theorem jetValue_jetEquiv (J : F.jets) : G.jetValue (h.jetEquiv J) = h.lpEquiv V (F.jetValue J) :=
  Lp.ext (.of_forall fun x => congrFun
    ((h.exists_jetEquiv.choose_spec J).1.trans (h.coeFn_lpEquiv (F.jetValue J)).symm) x)

theorem jetGradient_jetEquiv (J : F.jets) :
    G.jetGradient (h.jetEquiv J) = h.lpEquiv _ (F.jetGradient J) :=
  Lp.ext (.of_forall fun x => congrFun
    ((h.exists_jetEquiv.choose_spec J).2.trans (h.coeFn_lpEquiv (F.jetGradient J)).symm) x)

/-- **The smooth sections** over a closed manifold are the same. -/
def sectionEquiv [T2Space M] [CompactSpace M] : SmoothSection F ≃ₗᵢ[ℝ] InstantonKnot.SmoothSection G
    where
  toFun u := .mk G u (h.isSmooth_iff.1 u.isSmooth)
  invFun u := .mk F u (h.isSmooth_iff.2 u.isSmooth)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  norm_map' u := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, SmoothSection.inner_def,
      InstantonKnot.SmoothSection.inner_def, h.volume_eq]
    rfl

end FurtherProofs.Orbifold.MetricBundle.IsPlain
