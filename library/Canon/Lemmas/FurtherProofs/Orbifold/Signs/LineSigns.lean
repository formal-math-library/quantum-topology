/-
Coherent signs for the operators over a cylinder, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LineMoved

/-!
# Signs over a cylinder over orbifolds

The operators over a cylinder whose slice terms converge have coherent signs: they multiply if the
cylinder is cut at a late place.  The limits may be any terms whose constant operators are
invertible.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.End.isTwoCuts_laterPieces`: the cylinder is cut at two
  places.
* `FurtherProofs.Orbifold.MetricBundle.exists_lineSigns`: **coherent signs exist.**
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace
open FurtherProofs.InstantonKnot
  (AgreeNear BorderFunction IsNeutral IsTriple Multiplies Orients Pieces corner exists_cylinderSigns
  neckSlope translate)
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.Orbifold

/-- Coherent signs for operators which are neutral behind one without further unknowns. -/
private theorem exists_signs {ι 𝓛 E F : Type*} {l : Filter ι} [l.NeBot] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {P : ι → Pieces E F (E × E) (F × F)} {Y : ι → ι → Pieces E F (E × E) (F × F)}
    {𝒟 : 𝓛 → 𝓛 → Set (E →L[ℝ] F)} {K : 𝓛 → E →L[ℝ] F} {χ : 𝓛 → 𝓛 → ℤ}
    (h : ∀ u r s t, IsTriple l P P P Y (𝒟 u t) (𝒟 u s) (𝒟 r t) (𝒟 u r) (𝒟 r s) (𝒟 s t))
    (hK : ∀ s, K s ∈ 𝒟 s s) (hi : ∀ s, (K s).IsInvertible)
    (hN : ∀ s t (p q : ℕ) (S : E × (Fin 0 → ℝ) →L[ℝ] F × (Fin 0 → ℝ))
      (R : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)), corner S = K s → S.IsInvertible →
        corner R ∈ 𝒟 s t → R.IsInvertible → ∀ᶠ a in l, IsNeutral l (Y a) (𝒟 s t) S R)
    (hχ : ∀ s t, χ s t * χ s t = 1) :
    ∃ σ : 𝓛 → 𝓛 → BorderFunction E F, (∀ s t, Orients (𝒟 s t) (σ s t)) ∧
      ∀ r s t, ∀ᶠ a in l, Multiplies l (Y a) (χ s t * χ r s * χ r t) (𝒟 r t) (σ r t) (𝒟 r s)
        (σ r s) (𝒟 s t) (σ s t) := by
  rcases isEmpty_or_nonempty 𝓛 with h𝓛 | ⟨⟨u⟩⟩
  · exact ⟨fun s => isEmptyElim s, fun s => isEmptyElim s, fun s => isEmptyElim s⟩
  have hα (t : 𝓛) : ∃ α, Orients (𝒟 u t) α := by
    obtain ⟨_, _, S, hS, hi⟩ := (h u u u t).later.whole.exists_isInvertible
    exact ((h u u u t).later.whole.exists_orients hS hi (one_mul 1)).imp fun _ => And.left
  choose α hα using hα
  refine (exists_cylinderSigns (h u) hα (fun s t => ?_) hχ).imp fun σ hσ => ⟨hσ.1, hσ.2.2⟩
  obtain ⟨p, q, R, hR, iR⟩ := (h s s s t).later.whole.exists_isInvertible
  have hS : ((K s).prodMap (.id ℝ (Fin 0 → ℝ))).IsInvertible := (hi s).prodMap ⟨.refl ℝ _, rfl⟩
  exact ⟨0, 0, p, q, (K s).prodMap (.id ℝ _), R, hK s, hR, hS, iR,
    (hN s t p q _ R rfl hS hR iR).frequently⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {n : ℕ} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}

namespace MetricFrame.End

variable (Ψ) in
/-- The second neck of a cylinder is later than the first one. -/
theorem isLater_laterNeck {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : 3 * a ≤ b) :
    (Ψ.laterNeck 0 hb).IsLater (Ψ.laterNeck 0 ha) (Ψ.laterNeck a hb) where
  isSelf := ⟨fun _ => rfl, fun _ => rfl⟩
  isSelf' := ⟨fun _ => rfl, fun _ => rfl⟩
  eq_one y hy := by
    have h1 : (Ψ.sign * y.1 + 2 * 0 - a) / a < 1 / 2 := not_le.1 fun h1 => hy (neckLeft_eq_zero h1)
    rw [div_lt_iff₀ ha] at h1
    refine neckLeft_eq_one ((div_le_iff₀ hb).2 ?_)
    show Ψ.sign * y.1 + 2 * 0 - b ≤ _
    linarith
  time_right p _ := by
    show Ψ.sign * (p.1 + Ψ.sign * (2 * a - 2 * 0)) + 2 * 0 - b = Ψ.sign * p.1 + 2 * a - b
    linear_combination 2 * a * Ψ.sign_mul_self
  right_right p hp := by
    have h1 : -Ψ.sign * p.1 < 2 * b := by
      have h1 : p ∈ (Ψ.laterNeck 0 hb).right.source :=
        not_not.1 fun h1 => hp ((Ψ.laterNeck 0 hb).swap.isSharedCutoff.eq_zero h1)
      rwa [(Ψ.laterNeck 0 hb).isNeckHalf_right.source_eq] at h1
    have h2 : -Ψ.sign * (p.1 + Ψ.sign * (2 * b - 2 * a)) = -Ψ.sign * p.1 - (2 * b - 2 * a) := by
      linear_combination (2 * a - 2 * b) * Ψ.sign_mul_self
    refine ⟨?_, ?_⟩
    · rw [(Ψ.laterNeck 0 ha).isNeckHalf_right.source_eq]
      show -Ψ.sign * (p.1 + Ψ.sign * (2 * b - 2 * a)) < 2 * a
      linarith
    · show (p.1 + Ψ.sign * (2 * b - 2 * a) + Ψ.sign * (2 * a - 2 * 0), p.2) =
        (p.1 + Ψ.sign * (2 * b - 2 * 0), p.2)
      ring_nf

variable [MeasurableSpace E'] [BorelSpace E'] {V' : Type*} [NormedAddCommGroup V']
  [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] {F' : MetricBundle Ψ.frame.cylinder V'}
  (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The cylinder is cut at two places.** -/
theorem isTwoCuts_laterPieces (hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c))
    {a b : Ioi (0 : ℝ)} (hab : 3 * (a : ℝ) ≤ b) : Pieces.IsTwoCuts (laterPieces W hF' 0 b)
      (laterPieces W hF' 0 a) (laterPieces W hF' 0 a) (laterPieces W hF' a b) :=
  (Ψ.isLater_laterNeck a.2 b.2 hab).isTwoCuts W _ _ _ _ _ _

end MetricFrame.End

variable [MeasurableSpace E'] [BorelSpace E'] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {V' : Type*} [NormedAddCommGroup V']
  [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] {W : Type*} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {F : MetricBundle Ψ.frame V}
  {F' : MetricBundle Ψ.frame.cylinder V'} {γ : Fin (n + 1) → V' →L[ℝ] W} {L : V' →L[ℝ] V}
  {L' : V →L[ℝ] W} (hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c)) {𝓛 : Type*}
  {β : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}

open MetricFrame.End (laterPieces)

/-- The operators over the cylinder are glued from three others, in two ways. -/
private theorem isTriple (hβ : ∀ s, (F.lineOperator F' γ L L' (.const ℝ (β s))).IsInvertible)
    (u r s t : 𝓛) : IsTriple atTop (laterPieces W hF' 0) (laterPieces W hF' 0) (laterPieces W hF' 0)
      (fun a : Ioi (0 : ℝ) => laterPieces W hF' a) (F.lineOperators F' γ L L' (β u) (β t))
      (F.lineOperators F' γ L L' (β u) (β s)) (F.lineOperators F' γ L L' (β r) (β t))
      (F.lineOperators F' γ L L' (β u) (β r)) (F.lineOperators F' γ L L' (β r) (β s))
      (F.lineOperators F' γ L L' (β s) (β t)) where
  later := MetricBundle.isGlueing_lineOperators hF' hβ 0 u s t
  first := MetricBundle.isGlueing_lineOperators hF' hβ 0 u r s
  earlier := MetricBundle.isGlueing_lineOperators hF' hβ 0 u r t
  last := .of_forall fun a => MetricBundle.isGlueing_lineOperators hF' hβ a r s t
  exists_isBoundedBy := ⟨4, .of_forall fun a =>
    (Tendsto.eventually_ge_atTop (map_val_Ioi_atTop 0).le neckSlope).mono fun _ hb =>
      MetricFrame.End.isBoundedBy_laterPieces W hF' a hb⟩
  eventually_isTwoCuts := .of_forall fun a =>
    (Tendsto.eventually_ge_atTop (map_val_Ioi_atTop 0).le (3 * (a : ℝ))).mono fun _ hb =>
      MetricFrame.End.isTwoCuts_laterPieces W hF' hb
  exists_agreeNear := by
    have h0 (r t : 𝓛) : ∃ T, T ∈ F.lineOperators F' γ L L' (β r) (β t) := by
      obtain ⟨_, _, S, hS, -⟩ :=
        (MetricBundle.isOperatorClass_lineOperators hF' (hβ r) (hβ t)).exists_isInvertible
      exact ⟨_, hS⟩
    have h1 {T} (s : 𝓛) (hT : T ∈ F.lineOperators F' γ L L' (β r) (β s)) :
        AgreeNear atTop (laterPieces W hF' 0) T (F.lineOperator F' γ L L' (.const ℝ (β r))) :=
      MetricBundle.agreeNear_of_mem_lineOperators
        ((Tendsto.eventually_ge_atTop (map_val_Ioi_atTop 0).le neckSlope).mono fun _ hb =>
          MetricFrame.End.isBoundedBy_laterPieces W hF' 0 hb)
            (fun r => (Ψ.laterNeck 0 r.2).cut_glue_sub_mem' _ _) hT
    exact (h0 r t).elim fun V hV => (h0 r s).elim fun T hT => ⟨V, hV, T, hT, V, _,
      (h1 s hT).trans fun ε hε => (h1 t hV ε hε).mono fun a ha v =>
        (norm_sub_rev _ _).trans_le (ha v),
      fun ε hε => .of_forall fun a => MetricBundle.isSplitting_of_mem_lineOperators hF' hV ε hε⟩

/-- **Coherent signs** for the operators over the cylinder exist. -/
theorem MetricBundle.exists_lineSigns
    (hβ : ∀ s, (F.lineOperator F' γ L L' (.const ℝ (β s))).IsInvertible) {χ : 𝓛 → 𝓛 → ℤ}
    (hχ : ∀ s t, χ s t * χ s t = 1) :
    ∃ σ : 𝓛 → 𝓛 → BorderFunction F'.jets (Lp W 2 Ψ.frame.cylinder.volume),
      (∀ s t, Orients (F.lineOperators F' γ L L' (β s) (β t)) (σ s t)) ∧
      ∀ r s t, ∀ᶠ a : Ioi (0 : ℝ) in atTop,
        Multiplies atTop (laterPieces W hF' a) (χ s t * χ r s * χ r t)
          (F.lineOperators F' γ L L' (β r) (β t)) (σ r t) (F.lineOperators F' γ L L' (β r) (β s))
          (σ r s) (F.lineOperators F' γ L L' (β s) (β t)) (σ s t) :=
  exists_signs (isTriple hF' hβ) (fun s => MetricBundle.const_mem_lineOperators (β s)) hβ
    (fun _ _ _ _ _ _ hS hi hR hi' => .of_forall fun a =>
      MetricBundle.isNeutral_lineOperators hF' a hS hi hR hi') hχ

end FurtherProofs.Orbifold
