/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.Opposite
import Canon.Lemmas.KTheory.PushForward.SurfaceTube
import Canon.Lemmas.QuantisationTheory.SurfaceCorrespondence.Multiples

/-!
# The two signs of an orientation

Spinors with the opposite grading have the opposite Thom class.  So every orientation of the
restriction to the outgoing circles has a companion for which all push-forwards change their sign.

## Main results

* `FurtherProofs.PushPull.exists_flip`: the other sign of an orientation.
-/

noncomputable section

/-- The Thom classes of the two gradings are multiples of each other. -/
theorem KTheory.SpinorModule.thomClass_opposite_eq_zsmul {G V : Type*} [Group G]
    [TopologicalSpace G] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V]
    [ContinuousSMul G V] {q : V → ℝ} (S : KTheory.SpinorModule G V q) :
    S.opposite.thomClass = (-1 : ℤ) • S.thomClass ∧
      S.thomClass = (-1 : ℤ) • S.opposite.thomClass := by
  have key : ∀ {A : Type _} [AddCommGroup A] {a b : A}, a = -b →
      a = (-1 : ℤ) • b ∧ b = (-1 : ℤ) • a := fun h => by
    rw [h, neg_one_zsmul, neg_one_zsmul, neg_neg]
    exact ⟨rfl, rfl⟩
  exact key S.thomClass_opposite

namespace FurtherProofs.PushPull

open KTheory ConjugationTwisting CompactOperatorBundle QuantisationTheory.SurfaceCorrespondence

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

/-- Spinors with the opposite Thom class push the opposite class forward to the same one. -/
theorem isTubularPushforward_neg {K X Y Z V H H' P Q : Type*} [Group K] [TopologicalSpace K]
    [TopologicalSpace X] [MulAction K X] [ContinuousSMul K X] [TopologicalSpace Y] [MulAction K Y]
    [ContinuousSMul K Y] [TopologicalSpace Z] [T2Space Z] [MulAction K Z] [ContinuousSMul K Z]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction K V] [ContinuousSMul K V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] [Nontrivial H']
    [TopologicalSpace P] [MulAction K P] [TopologicalSpace Q] [MulAction K Q] {q : V → ℝ}
    {S S₀ : SpinorModule K V q} (hS : S.thomClass = (-1 : ℤ) • S₀.thomClass)
    {τ : CompactOperatorBundle K X H P} {σ : CompactOperatorBundle K Y H' Q}
    {b : EquivariantMap K Z X} {j : EquivariantMap K (Y × V) Z} {hj : Topology.IsOpenEmbedding j.1}
    {c : equivariantK0 σ.action} {x : equivariantK0 (τ.pullback b).action}
    (h : ∃ κ, τ.IsTubularPushforward b j hj κ S₀ c x) :
    ∃ κ, τ.IsTubularPushforward b j hj κ S ((-1 : ℤ) • c) x := by
  obtain ⟨μ, z, hz, hx⟩ := h
  refine ⟨μ, z, ?_, hx⟩
  rw [hS]
  have e := (hz.zsmul_snd (-1)).zsmul_fst (-1)
  rwa [smul_smul, neg_one_mul, neg_neg, one_smul] at e

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {g p m d : ℕ} [CompactSpace G]

/-- For spinors of the connections with the opposite Thom class the values change their sign. -/
theorem isTubePush_neg {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
    {τ : CompactOperatorBundle G (Conjugation G) H P} {T : PowerSystem τ d}
    {O : NormalSpinors G g p m d}
    {S : SpinorModule (Fin (m + 1) → G) (SourceNormal G g p m d) sourceForm}
    (hs : S.thomClass = (-1 : ℤ) • O.source.thomClass) {x : T.CirclesK p}
    {y : T.CirclesK (m + 1)} (h : IsTubePush T O x y) :
    IsTubePush T ⟨S, O.target⟩ ((-1 : ℤ) • x) y := by
  obtain ⟨Q₀, i₀, i₀', σ₀, c₀, Q', i₁, i₁', τ', ν', y', Q, i₂, i₂', σ, ν, c, π, j, hj, z, hc₀,
    hν', hν, he, hpush, hthom⟩ := h
  have hx : (-1 : ℤ) • inPull (g := g) (p := p) (m := m) T x.val =
      inPull (g := g) (p := p) (m := m) T ((-1 : ℤ) • x).val :=
    ((congrArg _ (val_zsmul x (-1))).trans (map_zsmul _ (-1) _)).symm
  exact ⟨Q₀, i₀, i₀', σ₀, c₀, Q', i₁, i₁', τ', ν', y', Q, i₂, i₂', σ, ν, (-1 : ℤ) • c, π, j, hj, z,
    hc₀, hν', Eq.subst (motive := fun e => ν.IsProduct e c₀ ((-1 : ℤ) • c)) hx (hν.zsmul_fst (-1)),
    he, isTubularPushforward_neg hs hpush, hthom⟩

/-- Spinors of the connections with the opposite Thom class take a class to minus its value. -/
theorem isTubePush_of_thomClass_eq_neg {H P : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
    {τ : CompactOperatorBundle G (Conjugation G) H P} {T : PowerSystem τ d}
    {O : NormalSpinors G g p m d}
    {S : SpinorModule (Fin (m + 1) → G) (SourceNormal G g p m d) sourceForm}
    (hs : S.thomClass = (-1 : ℤ) • O.source.thomClass) {x : T.CirclesK p}
    {y z : T.CirclesK (m + 1)} (hz : (-1 : ℤ) • y = z) (h : IsTubePush T O x y) :
    IsTubePush T ⟨S, O.target⟩ x z := by
  have h' := isTubePush_zsmul (isTubePush_neg hs h) (-1)
  have hx : (-1 : ℤ) • (-1 : ℤ) • x = x :=
    (smul_smul (-1 : ℤ) (-1) x).trans (one_smul ℤ x)
  exact Eq.subst (motive := fun e => IsTubePush T ⟨S, O.target⟩ x e) hz
    (Eq.subst (motive := fun e => IsTubePush T ⟨S, O.target⟩ e ((-1 : ℤ) • y)) hx h')

/-- **The other sign of an orientation** changes the sign of every value of pull-back followed by
push-forward. -/
theorem exists_flip (O : NormalSpinors G g p m d) :
    ∃ O' : NormalSpinors G g p m d, ∀ {K P : Type*} [NormedAddCommGroup K]
      [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K] [TopologicalSpace P]
      [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) K P} (T : PowerSystem τ d)
      (x : T.CirclesK p) (y : T.CirclesK (m + 1)), IsTubePush T O' x y ↔ IsTubePush T O x (-y) := by
  obtain ⟨hs, hs'⟩ := O.source.thomClass_opposite_eq_zsmul
  refine ⟨⟨O.source.opposite, O.target⟩, fun T x y => ⟨fun h => ?_, fun h => ?_⟩⟩
  · exact isTubePush_of_thomClass_eq_neg (O := ⟨O.source.opposite, O.target⟩) hs' (neg_one_zsmul y)
      h
  · exact isTubePush_of_thomClass_eq_neg hs ((neg_one_zsmul (-y)).trans (neg_neg y)) h

end FurtherProofs.PushPull
