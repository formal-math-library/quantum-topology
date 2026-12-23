/-
Instantons of a cobordism of singular instanton homology as solutions over a bifold with ends.
-/
import Canon.Lemmas.TopologicalTheories.Excision.EndsFormUnique
import Canon.Lemmas.TopologicalTheories.Excision.WeightedSections
import Canon.Lemmas.GaugeAnalysis.ExcisionEndTerms
import Canon.Lemmas.FurtherProofs.Excision.CobordismEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsContractions
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsSpace
import Canon.Lemmas.FurtherProofs.Orbifold.Official.WithForm

/-!
# Instantons of a cobordism

The instantons of a cobordism with data of singular instanton homology, on the bundle of a marked
connection, are the solutions over a bifold with ends which tend exponentially to connections of the
slices.

## Main definitions

* `FarTopology.Excision.CobordismData.endTerm`: the terms of the equation on the ends.
* `FarTopology.Excision.CobordismData.endForm`: connections at the ends.

## Main results

* `FarTopology.Excision.CobordismData.isEndsForm_perturb`: the perturbation is a two-form.
* `FarTopology.Excision.CobordismData.isInstanton_withForm_iff`: instantons.
-/

open scoped Manifold ContDiff
open Set InstantonWeb
open GaugeAnalysis (contDiffOn_gradient isOneForm_add isOneForm_gradient isOneForm_smul)
open FurtherProofs.Orbifold.Official

noncomputable section

namespace FarTopology.Excision.CobordismData

variable {X X' : TwistedLink} [Nonempty X.Y] [Nonempty X'.Y] {φ : AddSubgroup (signClasses X.Y)}
  {φ' : AddSubgroup (signClasses X'.Y)} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [T2Space W] [IsManifold (𝓡 4) ∞ W]
  {a : TwistedFloerData X φ} {b : TwistedFloerData X' φ'} {left : ℝ × X.Y → W}
  {right : ℝ × X'.Y → W} {S₄ w₄ : Set W} {φ₄ : AddSubgroup (signClasses W)}
  (E : CobordismData a b left right S₄ w₄ φ₄)
  (α : MarkedConnection a.atlas univ X.curve) (β : MarkedConnection b.atlas univ X'.curve)
  {c : MarkedConnection E.atlas univ w₄}

/-- The terms of the equation on the two ends. -/
def endTerm : ∀ e, ℝ → FrameOneForm (E.slices α β e).atlas → FrameOneForm (E.slices α β e).atlas
  | .inl _ => fun t => E.leftTerm.term a.metric a.perturbation α.spin (perturb.earlyDistance t)
  | .inr _ => fun t => E.rightTerm.term b.metric b.perturbation β.spin (perturb.lateDistance t)

/-- Two connections at the two ends. -/
def endForm (α₁ : FrameOneForm a.atlas) (β₁ : FrameOneForm b.atlas) :
    ∀ e, FrameOneForm (E.slices α β e).atlas
  | .inl _ => α₁
  | .inr _ => β₁

variable {α β}

omit [T2Space W] [IsManifold (𝓡 4) ∞ W] in
/-- The equation on an end. -/
private theorem selfDual_add_eq_zero_iff {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Set M} {A₃ : BifoldAtlas 3 (𝓡 3) M K}
    {g₃ : BifoldMetric A₃} {A : BifoldAtlas 4 (𝓡 4) W S₄} {g : BifoldMetric A} {collar : ℝ × M → W}
    {T : Set ℝ} (e : CylindricalEnd g g₃ collar T) (J : ComplexField g) {P : BifoldBundle A}
    {B : FrameOneForm A} (hB : P.IsConnection B) {γ : FrameTwoForm A} (hγ : P.IsTwoForm γ)
    (hγs : ∀ i, ∀ z ∈ A.domain i, ∀ μ ν, selfDual g γ i z μ ν = γ i z μ ν) {t : ℝ} (ht : t ∈ T)
    {i : A₃.Index} {x : Coord 3} (hx : x ∈ A₃.domain i) :
    (∀ μ ν, selfDual g (curvature B) (e.index i) (timeCons t x) μ ν +
      γ (e.index i) (timeCons t x) μ ν = 0) ↔ ∀ μ, flowForm e.index g₃ B t i x μ +
        (2 : ℝ) • timeContraction e.index γ t i x μ = 0 := by
  have hz := EndOperators.mem_domain e ht hx
  have h1 (μ : Fin 3) : (2 : ℝ) • (selfDual g (curvature B) (e.index i) (timeCons t x) 0 μ.succ +
      γ (e.index i) (timeCons t x) 0 μ.succ) = flowForm e.index g₃ B t i x μ +
        (2 : ℝ) • timeContraction e.index γ t i x μ := by
    have hd (ν : Fin 4) : DifferentiableAt ℝ (fun z => B (e.index i) z ν) (timeCons t x) :=
      ((hB.1 (e.index i) ν).contDiffAt ((A.isOpen_domain _).mem_nhds hz)).differentiableAt (by simp)
    have hs : starTwo g₃ (fun j y κ l => curvature B (e.index j) (timeCons t y) κ.succ l.succ) i x
        μ = starTwo g₃ (curvature (slicePart e.index B t)) i x μ := by
      simp only [starTwo, curvature, EndOperators.pderiv_succ (hd _)]
      rfl
    rw [smul_add, EndOperators.two_selfDual_end e ht hx _ (fun κ l => by
      simp only [curvature]; abel), hs]
    rfl
  have h2 (μ ν : Fin 4) : (curvature B + (1 : ℝ) • γ) (e.index i) (timeCons t x) ν μ =
      -(curvature B + (1 : ℝ) • γ) (e.index i) (timeCons t x) μ ν := by
    simp only [one_smul, Pi.add_apply, curvature, hγ.2.2.2.1 (e.index i) _ μ ν]
    abel
  have h3 (μ ν : Fin 4) : selfDual g (curvature B + (1 : ℝ) • γ) (e.index i) (timeCons t x) μ ν =
      selfDual g (curvature B) (e.index i) (timeCons t x) μ ν +
        γ (e.index i) (timeCons t x) μ ν := by
    rw [selfDual_add_smul, hγs _ _ hz, one_smul]
  refine ⟨fun h μ => ?_, fun h μ ν => ?_⟩
  · rw [← h1, h, FlatModel.smul_zero_end]
  · have h4 := EndsFormUnique.twoForm_eq e ht hx (β := selfDual g (curvature B + (1 : ℝ) • γ))
      (γ := 0) (GaugeAnalysis.ComplexField.selfDual_antisymm h2) (fun _ _ => neg_zero.symm)
      (GaugeAnalysis.ComplexField.selfDual_selfDual J hz h2)
      (fun _ _ => by simp [selfDual, FlatModel.smul_zero_end]) fun μ => ?_
    · rw [← h3, h4]
      rfl
    · rw [h3]
      refine ((smul_eq_zero (R := ℝ) (M := End3)).1 ((h1 μ).trans (h μ))).resolve_left two_ne_zero

omit [IsManifold (𝓡 4) ∞ W] in
/-- The equation with a self-dual two-form which is given on the ends. -/
private theorem forall_add_eq_zero_iff {κ : Type} [Finite κ] {N : κ → BifoldSlice} {ε ρ : κ → ℝ}
    {A : BifoldAtlas 4 (𝓡 4) W S₄} {g : BifoldMetric A} {P : BifoldBundle A}
    (D : BifoldEnds g P N ε ρ) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
    {B : FrameOneForm A} (hB : P.IsConnection B)
    {V : ∀ e, ℝ → FrameOneForm (N e).atlas → FrameOneForm (N e).atlas} {γ : FrameTwoForm A}
    (hγ : P.IsTwoForm γ) (hγs : ∀ i, ∀ z ∈ A.domain i, ∀ μ ν, selfDual g γ i z μ ν = γ i z μ ν)
    (h0 : ∀ i, ∀ z ∈ A.domain i, (∀ e (p : ℝ × (N e).Space), ρ e < ε e * p.1 →
      A.chart i z ≠ D.collar e p) → γ i z = 0)
    (h : ∀ e t, ρ e < ε e * t → ∀ i, ∀ x ∈ (N e).atlas.domain i,
      (∀ μ ν, selfDual g (curvature B) (D.index e i) (timeCons t x) μ ν +
        γ (D.index e i) (timeCons t x) μ ν = 0) ↔
          ∀ μ, flowForm (D.index e) (N e).metric B t i x μ +
            V e t (slicePart (D.index e) B t) i x μ = 0) :
    (∀ i, ∀ z ∈ A.domain i, ∀ μ ν, selfDual g (curvature B) i z μ ν + γ i z μ ν = 0) ↔
      D.Solves V B := by
  have := D.sigmaCompactSpace
  have h1 := isTwoForm_add_smul (isTwoForm_curvature g ho hA hB) hγ 1
  have h2 {i : A.Index} {z : Coord 4} (hz : z ∈ A.domain i) :
      (∀ μ ν, selfDual g (curvature B) i z μ ν + γ i z μ ν = 0) ↔ _ :=
    (forall₂_congr fun μ ν => by
      rw [selfDual_add_smul, hγs i z hz, one_smul]
      simp only [selfDual, indicator_of_mem hz]).trans (selfDual_eq_zero_iff g ho hA h1 hz)
  refine ⟨fun h' => ⟨fun i z hz hi μ ν => ?_, fun e t ht i x hx => (h e t ht i x hx).1
    (h' _ _ ((D.isPiece e).timeCons_mem ht hx))⟩, fun h' i z hz => ?_⟩
  · have h3 := h' i z hz μ ν
    rwa [h0 i z hz hi, Pi.zero_apply, Pi.zero_apply, add_zero] at h3
  · by_cases hi : ∀ e (p : ℝ × (N e).Space), ρ e < ε e * p.1 → A.chart i z ≠ D.collar e p
    · intro μ ν
      rw [h'.1 i z hz hi, h0 i z hz hi, Pi.zero_apply, Pi.zero_apply, add_zero]
    · push Not at hi
      obtain ⟨e, ⟨t, y⟩, ht, hc⟩ := hi
      obtain ⟨k, x, hx, rfl⟩ := (N e).atlas.exists_chart y
      have h3 := (D.isPiece e).timeCons_mem ht hx
      have h4 := (h2 h3).1 ((h e t ht k x hx).2 (h'.2 e t ht k x hx))
      rw [(D.isPiece e).chart_timeCons k ht hx, ← hc] at h4
      exact (h2 hz).2 h4

section Term

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {K w : Set M} {A : BifoldAtlas 3 (𝓡 3) M K} (η : EndTerm A w)
  (g : BifoldMetric A) (π : Perturbation A univ w) {P : BifoldBundle A}
  (L : SpinLift P (univ \ (K ∪ w)))

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- There is no perturbation near the compact part. -/
private theorem term_eq_zero {s : ℝ} (hs : s ≤ 0) (B : FrameOneForm A) : η.term g π L s B = 0 := by
  obtain ⟨δ, hδ, h⟩ := η.cutoff_near
  rw [EndTerm.term, h s (hs.trans hδ.le), η.bump_near s hs]
  refine funext fun i => funext₂ fun x μ => ?_
  show (0 : ℝ) • π.gradient g L B i x μ + (0 : ℝ) • η.auxiliary.gradient g L B i x μ = 0
  rw [FlatModel.zero_smul_end, FlatModel.zero_smul_end, add_zero]

/-- The perturbation is a one-form. -/
private theorem isOneForm_term (s : ℝ) {B : FrameOneForm A} (hB : P.IsConnection B) :
    P.IsOneForm (η.term g π L s B) :=
  isOneForm_add (isOneForm_smul _ (isOneForm_gradient π g L hB))
    (isOneForm_smul _ (isOneForm_gradient η.auxiliary g L hB))

/-- The perturbation along a path of connections is smooth. -/
private theorem contDiffOn_term {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) {C : ℝ → FrameOneForm A}
    (hC : ∀ t, P.IsConnection (C t)) (hCs : ∀ i μ, ContDiffOn ℝ ∞
      (fun r : ℝ × Coord 3 => C r.1 i r.2 μ) (univ ×ˢ A.domain i)) (i : A.Index) (μ : Fin 3) :
    ContDiffOn ℝ ∞ (fun r : ℝ × Coord 3 => η.term g π L (s r.1) (C r.1) i r.2 μ)
      (univ ×ˢ A.domain i) :=
  (((η.contDiff.1.comp hs).comp contDiff_fst).contDiffOn.smul
    (contDiffOn_gradient hC hCs π g L i μ)).add
      (((η.contDiff.2.comp hs).comp contDiff_fst).contDiffOn.smul
        (contDiffOn_gradient hC hCs η.auxiliary g L i μ))

end Term

/-- There are no terms at the first times of the ends. -/
theorem endTerm_eq_zero {e : Fin 1 ⊕ Fin 1} {t : ℝ}
    (h : Sum.elim (fun _ => -1) (fun _ => 1) e * t ≤ 1 + 1)
    (B : FrameOneForm (E.slices α β e).atlas) : E.endTerm α β e t B = 0 := by
  rcases e with i | i
  · exact term_eq_zero _ _ _ _ (show -t - 2 ≤ 0 by linarith [show -1 * t ≤ 1 + 1 from h]) B
  · exact term_eq_zero _ _ _ _ (show t - 2 ≤ 0 by linarith [show 1 * t ≤ 1 + 1 from h]) B

/-- The terms are one-forms. -/
private theorem isOneForm_endTerm (e : Fin 1 ⊕ Fin 1) (t : ℝ)
    {B : FrameOneForm (E.slices α β e).atlas} (hB : (E.slices α β e).bundle.IsConnection B) :
    (E.slices α β e).bundle.IsOneForm (E.endTerm α β e t B) := by
  rcases e with i | i
  exacts [isOneForm_term _ _ _ _ _ hB, isOneForm_term _ _ _ _ _ hB]

/-- The terms along a path of connections are smooth. -/
private theorem contDiffOn_endTerm (e : Fin 1 ⊕ Fin 1) {C : ℝ → FrameOneForm (E.slices α β e).atlas}
    (hC : ∀ t, (E.slices α β e).bundle.IsConnection (C t)) (hCs : ∀ i μ, ContDiffOn ℝ ∞
      (fun r : ℝ × Coord 3 => C r.1 i r.2 μ) (univ ×ˢ (E.slices α β e).atlas.domain i))
    (i : (E.slices α β e).atlas.Index) (μ : Fin 3) :
    ContDiffOn ℝ ∞ (fun r : ℝ × Coord 3 => E.endTerm α β e r.1 (C r.1) i r.2 μ)
      (univ ×ˢ (E.slices α β e).atlas.domain i) := by
  rcases e with j | j
  · exact contDiffOn_term _ _ _ _ (contDiff_id.neg.sub contDiff_const) hC hCs i μ
  · exact contDiffOn_term _ _ _ _ (contDiff_id.sub contDiff_const) hC hCs i μ

variable (hα : E.leftEnd.IsAsymptotic c α (Iic (-2))) (hβ : E.rightEnd.IsAsymptotic c β (Ici 2))
include hα hβ

/-- **The perturbation of a cobordism** is a self-dual two-form, which is half the terms on the
ends. -/
theorem isEndsForm_perturb {B : FrameOneForm E.atlas} (hB : c.bundle.IsConnection B) :
    IsEndsForm E.leftEnd E.rightEnd c.bundle
      (fun t => (0, (2 : ℝ)⁻¹ • E.endTerm α β (.inl 0) t (E.leftEnd.slice B t)))
      (fun t => (0, (2 : ℝ)⁻¹ • E.endTerm α β (.inr 0) t (E.rightEnd.slice B t)))
      (0, E.perturb α β c B) := by
  set D := E.bifoldEnds hα hβ
  have := D.sigmaCompactSpace
  choose C hC hCs hCB using D.exists_eq_slicePart hB one_pos
  obtain ⟨γ, hγ, hγs, hγ0, hγe⟩ := D.exists_timeContraction_eq E.isOriented E.isConvex hB
    one_pos (V := fun e t => (2 : ℝ)⁻¹ • E.endTerm α β e t (C e t))
    (fun e t => isOneForm_smul _ (E.isOneForm_endTerm e t (hC e t)))
    (fun e i μ => (E.contDiffOn_endTerm e (hC e) (hCs e) i μ).const_smul (2 : ℝ)⁻¹)
    fun e t h => by
      rw [E.endTerm_eq_zero h.le]
      exact funext fun i => funext₂ fun x μ => FlatModel.smul_zero_end _
  have h1 (e : Fin 1 ⊕ Fin 1) (t : ℝ) (ht : 1 < Sum.elim (fun _ => -1) (fun _ => 1) e * t) :
      timeContraction (D.index e) γ t =
        (2 : ℝ)⁻¹ • E.endTerm α β e t (slicePart (D.index e) B t) := by
    rw [hγe e t ht]
    rcases le_total (1 + 1) (Sum.elim (fun _ => -1) (fun _ => 1) e * t) with h | h
    · rw [hCB e t h]
    · rw [E.endTerm_eq_zero h, E.endTerm_eq_zero h]
  have h2 : IsEndsForm E.leftEnd E.rightEnd c.bundle
      (fun t => (0, (2 : ℝ)⁻¹ • E.endTerm α β (.inl 0) t (E.leftEnd.slice B t)))
      (fun t => (0, (2 : ℝ)⁻¹ • E.endTerm α β (.inr 0) t (E.rightEnd.slice B t))) (0, γ) := by
    refine ⟨GaugeAnalysis.ExcisionEndTerms.isZeroForm_zero _, hγ, hγs, fun i z hz hi hi' =>
      ⟨rfl, hγ0 i z hz fun e p hp h => ?_⟩, fun i t ht x hx => ⟨rfl, ?_⟩,
        fun i t ht x hx => ⟨rfl, ?_⟩⟩
    · rcases e with j | j
      · exact hi ⟨p, ⟨show p.1 < -1 by linarith [show 1 < -1 * p.1 from hp], trivial⟩, h.symm⟩
      · exact hi' ⟨p, ⟨show 1 < p.1 by linarith [show 1 < 1 * p.1 from hp], trivial⟩, h.symm⟩
    · exact congrFun (congrFun (h1 (.inl 0) t (show 1 < -1 * t by linarith)) i) x
    · exact congrFun (congrFun (h1 (.inr 0) t (show 1 < 1 * t by linarith)) i) x
  have h3 : E.perturb α β c B = γ := by
    unfold perturb
    rw [if_pos (show Supplements.IsBetween E.leftEnd E.rightEnd α β c from ⟨hα, hβ⟩)]
    exact congrArg Prod.snd (EndsFormUnique.endsForm_eq E.isEndPair.1 h2)
  rwa [h3]

/-- The perturbed equation and the equation on the ends. -/
private theorem forall_add_perturb_iff {B : FrameOneForm E.atlas} (hB : c.bundle.IsConnection B) :
    (∀ i, ∀ z ∈ E.atlas.domain i, ∀ μ ν, selfDual E.metric (curvature B) i z μ ν +
      E.perturb α β c B i z μ ν = 0) ↔
        (E.bifoldEnds hα hβ).Solves (E.endTerm α β) B := by
  obtain ⟨-, hγ, hγs, h0, h1, h2⟩ := E.isEndsForm_perturb hα hβ hB
  refine forall_add_eq_zero_iff (E.bifoldEnds hα hβ) E.isOriented E.isConvex hB hγ hγs
    (fun i z hz h => (h0 i z hz ?_ ?_).2) fun e t ht i x hx => ?_
  · rintro ⟨p, hp, hpz⟩
    exact h (.inl 0) p (show 1 < -1 * p.1 by linarith [show p.1 < -1 from hp.1]) hpz.symm
  · rintro ⟨p, hp, hpz⟩
    exact h (.inr 0) p (show 1 < 1 * p.1 by linarith [show 1 < p.1 from hp.1]) hpz.symm
  · rcases e with j | j
    · have ht' : t < -1 := by linarith [show 1 < -1 * t from ht]
      refine (selfDual_add_eq_zero_iff E.leftEnd E.complexField hB hγ hγs ht' hx).trans
        (forall_congr' fun μ => Eq.congr_left (congrArg (HAdd.hAdd _) ?_))
      exact (congrArg ((2 : ℝ) • ·) (congrFun (h1 i t ht' x hx).2 μ)).trans
        (smul_inv_smul₀ two_ne_zero _)
    · have ht' : 1 < t := by linarith [show 1 < 1 * t from ht]
      refine (selfDual_add_eq_zero_iff E.rightEnd E.complexField hB hγ hγs ht' hx).trans
        (forall_congr' fun μ => Eq.congr_left (congrArg (HAdd.hAdd _) ?_))
      exact (congrArg ((2 : ℝ) • ·) (congrFun (h2 i t ht' x hx).2 μ)).trans
        (smul_inv_smul₀ two_ne_zero _)

section WithForm

variable (B : {B // c.bundle.IsConnection B}) (α₁ : {A // α.bundle.IsConnection A})
  (β₁ : {A // β.bundle.IsConnection A})

/-- **Limits at the two ends** of a connection on the bundle of a marked connection. -/
theorem isAsymptotic_withForm_iff :
    E.leftEnd.IsAsymptotic (c.withForm B) (α.withForm α₁) (Iic (-2)) ∧
      E.rightEnd.IsAsymptotic (c.withForm B) (β.withForm β₁) (Ici 2) ↔
        (E.bifoldEnds hα hβ).TendsTo B.1 (E.endForm α β α₁.1 β₁.1) 1 := by
  have h1 : {t : ℝ | 1 + 1 ≤ -1 * t} = Iic (-2) := by
    ext t
    simp only [mem_ofPred_eq, mem_Iic]
    constructor <;> intro h <;> linarith
  have h2 : {t : ℝ | 1 + 1 ≤ 1 * t} = Ici 2 := by
    ext t
    simp only [mem_ofPred_eq, mem_Ici]
    constructor <;> intro h <;> linarith
  constructor
  · rintro h (i | i)
    exacts [h1.symm ▸ h.1.2.2.2, h2.symm ▸ h.2.2.2.2]
  · exact fun h => ⟨⟨hα.1, hα.2.1, hα.2.2.1, h1 ▸ h (.inl 0)⟩,
      hβ.1, hβ.2.1, hβ.2.2.1, h2 ▸ h (.inr 0)⟩

variable {B α₁ β₁} in
/-- **The perturbation** is the same for the connections on a bundle that tend to their limits. -/
theorem perturb_withForm
    (h : (E.bifoldEnds hα hβ).TendsTo B.1 (E.endForm α β α₁.1 β₁.1) 1) :
    E.perturb (α.withForm α₁) (β.withForm β₁) (c.withForm B) = E.perturb α β c := by
  refine funext fun _ => ?_
  unfold perturb
  rw [if_pos (show Supplements.IsBetween E.leftEnd E.rightEnd α β c from ⟨hα, hβ⟩),
    if_pos (show Supplements.IsBetween E.leftEnd E.rightEnd (α.withForm α₁) (β.withForm β₁)
      (c.withForm B) from (E.isAsymptotic_withForm_iff hα hβ B α₁ β₁).2 h)]
  rfl

/-- **Instantons** on the bundle of a marked connection. -/
theorem isInstanton_withForm_iff :
    E.IsInstanton (α.withForm α₁) (β.withForm β₁) (c.withForm B) ↔
      (E.bifoldEnds hα hβ).Solves (E.endTerm α β) B.1 ∧
        (E.bifoldEnds hα hβ).TendsTo B.1 (E.endForm α β α₁.1 β₁.1) 1 := by
  rw [← E.forall_add_perturb_iff hα hβ B.2, and_comm]
  refine and_assoc.symm.trans ((and_congr_left' (E.isAsymptotic_withForm_iff hα hβ B α₁
    β₁)).trans (and_congr_right fun h => ?_))
  rw [E.perturb_withForm hα hβ h]
  rfl

end WithForm

end FarTopology.Excision.CobordismData
