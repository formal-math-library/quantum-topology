/-
Solutions of a Sobolev class over the cobordisms of the instanton homology of webs.
-/
import Canon.Lemmas.InstantonFloer.Webs.SobolevOperator
import Canon.Lemmas.FurtherProofs.Orbifold.Components.OfficialTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.FieldOperator
import Canon.Lemmas.FurtherProofs.Orbifold.Official.EndsSobolevGauge
import Canon.Lemmas.FurtherProofs.Webs.InstantonSolutions

/-!
# Instantons over foams as solutions of a Sobolev class

The moduli spaces of instantons over a cobordism of webs consist of the solutions of the perturbed
equation of anti-self-duality in a space of connections `A₀ + L²_k`, up to gauge transformations of
class `L²_{k+1}`.  Here `A₀` is a smooth connection with critical limits at the two ends.  Each of
these solutions has a smooth transform, which tends to the same limits exponentially.  So they are
the instantons of the cobordism.

## Main definition

* `InstantonWeb.CylinderCobordism.IsLeftSide`: the left side of the equation.

## Main results

* `InstantonWeb.CylinderCobordism.exists_carries_isInstanton`: solutions of class `L²_k` are
  instantons up to gauge transformations of class `L²_{k+1}`.
* `InstantonWeb.CylinderCobordism.isSobolevGauge`: gauge transformations between connections of
  class `L²_k` are of this class.
* `InstantonWeb.CylinderCobordism.IsInstanton.exists_isSobolevSolution`: instantons are solutions.
* `InstantonWeb.CylinderCobordism.exists_isLeftSide`: the left side exists.
-/

open scoped Manifold ContDiff Quaternion
open Set FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FarTopology.Excision (IsGaugeTransformation)
open FarTopology.Excision.ParallelFrame (conjTurn)
open GaugeAnalysis (isOneForm_add isOneForm_gradient isOneForm_smul)

noncomputable section

namespace InstantonWeb.CylinderCobordism

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {S U w S' U' w' : Set M} {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'}
  {S₄ U₄ w₄ : Set (ℝ × M)}
  (X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄)

/-- The two-form `v` is the left side `F⁺ + V` of the equation of instantons at the connection `B`.
Between the ends this is the self-dual part of the curvature, and on the ends the perturbation is
added.  There the equation is that of the gradient lines, for the contraction with `2 ∂ₜ`. -/
def IsLeftSide (T : X.Triple) (B : FrameOneForm X.atlas) (v : FrameTwoForm X.atlas) : Prop :=
  (∀ i, ∀ z ∈ X.atlas.domain i, (X.atlas.chart i z).1 ∈ Icc 0 1 → ∀ μ ν,
    selfDualPart X.metric (curvature B) i z μ ν = v i z μ ν) ∧
  (∀ i, ∀ t < 0, ∀ x ∈ a.atlas.domain i, ∀ μ,
    curvature B (X.left.index i) (timeCons t x) 0 μ.succ +
        starTwo a.metric (curvature (X.left.slice B t)) i x μ +
          X.leftPerturbation.term a.metric a.perturbation T.2.1.spin (-t - X.leftCollar)
            (X.left.slice B t) i x μ = (2 : ℝ) • v (X.left.index i) (timeCons t x) 0 μ.succ) ∧
  ∀ i, ∀ t > 1, ∀ x ∈ b.atlas.domain i, ∀ μ,
    curvature B (X.right.index i) (timeCons t x) 0 μ.succ +
        starTwo b.metric (curvature (X.right.slice B t)) i x μ +
          X.rightPerturbation.term b.metric b.perturbation T.2.2.spin (t - 1 - X.rightCollar)
            (X.right.slice B t) i x μ = (2 : ℝ) • v (X.right.index i) (timeCons t x) 0 μ.succ

variable {X} [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] {T : X.Triple}

attribute [local instance] borel

local instance : BorelSpace M := ⟨rfl⟩

/-- The left side over the bifold with ends. -/
private theorem isLeftSide_iff (hT : X.HasLimits T) {B : FrameOneForm X.atlas}
    {v : FrameTwoForm X.atlas} :
    (X.bifoldEnds a.convex_domain b.convex_domain hT.2.2.1 hT.2.2.2).IsLeftSide
      (X.endTerm a.convex_domain b.convex_domain T.2.1 T.2.2) B v ↔ X.IsLeftSide T B v :=
  and_congr (forall₃_congr fun _ _ _ => imp_congr_left
    (X.fst_mem_Icc_iff a.convex_domain b.convex_domain hT.2.2.1 hT.2.2.2).symm)
      (forall_times_iff.trans (and_congr ⟨fun h i t ht => h t ht i, fun h t ht i => h i t ht⟩
        ⟨fun h i t ht => h t ht i, fun h t ht i => h i t ht⟩))

/-- The equation over the bifold with ends. -/
private theorem exists_isLeftSide_and (hT : X.HasLimits T) :
    (∀ B, T.1.bundle.IsConnection B →
      ∃ v, (0, v) ∈ selfDualPairs X.metric T.1.bundle ∧ X.IsLeftSide T B v) ∧
    (∀ k ≥ 3, ∀ B, IsSobolevSolution X.metric T.1.bundle X.IsNormSet (X.IsLeftSide T) k T.1.form B →
      ∃ (C : {C // T.1.bundle.IsConnection C}) (q : X.atlas.Index → Coord 4 → ℍ[ℝ]),
        IsGaugeTransformation T.1.bundle q ∧ Carries (fun i x => conjTurn (q i x)) B C.1 ∧
          X.IsInstanton (T.1.withForm C, T.2)) ∧
    (∀ k ≥ 3, ∀ C, X.IsInstanton (T.1.withForm C, T.2) →
      IsSobolevSolution X.metric T.1.bundle X.IsNormSet (X.IsLeftSide T) k T.1.form C) ∧
    ∃ B : {B // T.1.bundle.IsConnection B}, X.HasLimits (T.1.withForm B, T.2) ∧
      (∀ t < -1, X.left.oneFormPath B.1 t = (0, T.2.1.form)) ∧
        ∀ t > 2, X.right.oneFormPath B.1 t = (0, T.2.2.form) := by
  let N := X.slices a.convex_domain b.convex_domain T.2.1 T.2.2
  let D := X.bifoldEnds a.convex_domain b.convex_domain hT.2.2.1 hT.2.2.2
  let V := X.endTerm a.convex_domain b.convex_domain T.2.1 T.2.2
  obtain ⟨S, -, hS⟩ := exists_isSmoothTerm a.metric a.isOriented a.convex_domain a.perturbation
    T.2.1.spin T.2.1.isConnection
  obtain ⟨S', -, hS'⟩ := exists_isSmoothTerm b.metric b.isOriented b.convex_domain b.perturbation
    T.2.2.spin T.2.2.isConnection
  obtain ⟨δ₁, hδ₁, h1⟩ := X.collar_leftEnd
  obtain ⟨δ₂, hδ₂, h2⟩ := X.collar_rightEnd
  obtain ⟨δ, hδ, hδ₀, hδ₁, hδ₂⟩ : ∃ δ > 0, δ ≤ 1 / 2 ∧ δ + δ ≤ δ₁ ∧ δ + δ ≤ δ₂ :=
    ⟨min (1 / 2) (min δ₁ δ₂ / 2), by positivity, min_le_left _ _, by
      linarith [min_le_right (1 / 2) (min δ₁ δ₂ / 2), min_le_left δ₁ δ₂], by
      linarith [min_le_right (1 / 2) (min δ₁ δ₂ / 2), min_le_right δ₁ δ₂]⟩
  have h3 (s : ℝ) (hs : s ≤ δ + δ) : X.leftEnd.cutoff s = 0 ∧ X.leftEnd.bump s = 0 ∧
      X.rightEnd.cutoff s = 0 ∧ X.rightEnd.bump s = 0 := by
    obtain ⟨h3, h4⟩ := (h1 s).1 (hs.trans hδ₁)
    exact ⟨h3, h4, (h2 s).1 (hs.trans hδ₂)⟩
  obtain ⟨m⟩ := BifoldEnds.nonempty_model (D := D) (ho := X.isOriented) (hA := X.convex_domain)
    (S := X.sliceTerm _ _ S S') T.1.isConnection hδ
  obtain ⟨P, -, -, -, hP, -⟩ := X.exists_family hT.2.2.1 hT.2.2.2 hS hS' hδ.le hδ h3 m
  obtain ⟨Q, -, hQ, -⟩ := P.exists_perturbation ()
  replace hQ : m.IsTermOf Q.toFun V := hQ ▸ hP
  have h4 (e t C) (ht : (Sum.elim (fun _ => -1) fun _ => 1 : _ → ℝ) e * t ≤
      (Sum.elim (fun _ => 0) fun _ => 1 : _ → ℝ) e + δ) : V e t C = 0 := by
    rcases e with e | e
    · obtain ⟨h, h', -, -⟩ := h3 (-t) (by linarith [show -1 * t ≤ 0 + δ from ht])
      exact CollarPerturbation.term_eq_zero ⟨h, h'⟩ C
    · obtain ⟨-, -, h, h'⟩ := h3 (t - 1) (by linarith [show 1 * t ≤ 1 + δ from ht])
      exact CollarPerturbation.term_eq_zero ⟨h, h'⟩ C
  have h5 (e t C) (hC : (N e).bundle.IsConnection C) : (N e).bundle.IsOneForm (V e t C) := by
    rcases e with e | e <;> exact isOneForm_add (isOneForm_smul _ (isOneForm_gradient _ _ _ hC))
      (isOneForm_smul _ (isOneForm_gradient _ _ _ hC))
  -- the limits
  have h6 (C : {C // T.1.bundle.IsConnection C}) := X.isInstanton_withForm_iff a.convex_domain
    b.convex_domain hT.2.2.1 hT.2.2.2 C ⟨_, T.2.1.isConnection⟩ ⟨_, T.2.2.isConnection⟩
  have h7 : X.endForm a.convex_domain b.convex_domain T.2.1 T.2.2 T.2.1.form T.2.2.form =
      fun e => (N e).form := funext fun | .inl _ => rfl | .inr _ => rfl
  have h8 : D.TendsTo T.1.form (fun e => (N e).form) 1 :=
    h7 ▸ (X.forall_isExpSmall_iff a.convex_domain b.convex_domain).2
      ⟨hT.2.2.1.2.2.2, hT.2.2.2.2.2.2⟩
  have h9 : ∀ e, (X.sliceTerm a.convex_domain b.convex_domain S S' e).IsCritical 0
    | .inl _ => by
      have h := (isCritical_toForm_iff a.metric a.isOriented a.convex_domain T.2.1.isConnection hS
        T.2.1.isConnection).2 hT.1
      rwa [sub_self, toForm_zero] at h
    | .inr _ => by
      have h := (isCritical_toForm_iff b.metric b.isOriented b.convex_domain T.2.2.isConnection hS'
        T.2.2.isConnection).2 hT.2.1
      rwa [sub_self, toForm_zero] at h
  have h10 (k : ℕ) : IsSobolevSolution X.metric T.1.bundle X.IsNormSet (X.IsLeftSide T) k T.1.form =
      IsSobolevSolution X.metric T.1.bundle (D.IsNormSet 1) (D.IsLeftSide V) k T.1.form := by
    congr 1
    · exact funext₂ fun i C => propext (isNormSet_iff hT).symm
    · exact funext₂ fun B v => propext (isLeftSide_iff hT).symm
  simp only [h10]
  refine ⟨fun B hB => (m.exists_isLeftSide hB hδ.le hQ h4 h5).imp fun v hv =>
    ⟨hv.1, (isLeftSide_iff hT).1 hv.2⟩, fun k hk B hB => ?_, fun k hk C hC => ?_, ?_⟩
  · obtain ⟨_, -, hc⟩ := X.collar_leftEnd
    obtain ⟨_, -, hc'⟩ := X.collar_rightEnd
    let v : ∀ e, FrameOneForm (N e).atlas → FrameOneForm (N e).atlas
      | .inl _ => a.perturbation.gradient a.metric T.2.1.spin
      | .inr _ => b.perturbation.gradient b.metric T.2.2.spin
    obtain ⟨C, q, hC, hq, hqC, hCs, hCt⟩ := BifoldEnds.Model.exists_carries_solves hδ.le one_pos
      hQ h4 h5 (by linarith) h9 T.1.isConnection h8 hk (v := v)
        (fun e => match e with | .inl _ => hS | .inr _ => hS')
        (fun e => match e with | .inl _ => IsTermOf.isLocal hS | .inr _ => IsTermOf.isLocal hS')
        (fun e => match e with
          | .inl _ => isRegular (M := M) (c := T.2.1) hS a.isGood
          | .inr _ => isRegular (M := M) (c := T.2.2) hS' b.isGood) (le_max_left 0 X.reach)
        (fun e t ht => match e with
          | .inl _ => CollarPerturbation.term_eq_gradient ((hc (-t)).2 (by
              linarith [show 0 + δ + max 0 X.reach < -1 * t from ht, le_max_right 0 X.reach]))
          | .inr _ => CollarPerturbation.term_eq_gradient ((hc' (t - 1)).2 (by
              linarith [show 1 + δ + max 0 X.reach < 1 * t from ht, le_max_right 0 X.reach])))
        (fun x => by
          rw [PreconnectedSpace.connectedComponent_eq_univ]
          exact noncompact_univ (ℝ × M)) hB
    exact ⟨⟨C, hC⟩, q, hq, hqC, (h6 ⟨C, hC⟩).2 ⟨⟨hT.1, hT.2.1⟩, hCs, h7.symm ▸ hCt⟩⟩
  · have h11 := ((h6 C).1 hC).2
    exact BifoldEnds.Model.isSobolevSolution hδ.le one_pos hQ h4 h5 (by linarith) h9
      T.1.isConnection h8 hk C.2 h11.1 (h7 ▸ h11.2)
  · have h11 : D.TendsTo m.form (fun e => (N e).form) 1 := by
      have h := GaugeAnalysis.isOneForm_sub m.isConnection m.isConnection
      refine (BifoldEnds.Model.tendsTo_iff (fun e t ht => m.isConstantAfter e t ht)
        (by linarith)).2 ((m.isExpSmall_iff h one_pos).2 ?_)
      rw [m.read_sub, sub_self]
      exact m.ends.decayingForms.zero_mem.2
    have h12 := (X.forall_isExpSmall_iff a.convex_domain b.convex_domain).1 (h7.symm ▸ h11)
    refine ⟨⟨m.form, m.isConnection⟩, ⟨hT.1, hT.2.1, ⟨hT.2.2.1.1, hT.2.2.1.2.1, hT.2.2.1.2.2.1,
      h12.1⟩, hT.2.2.2.1, hT.2.2.2.2.1, hT.2.2.2.2.2.1, h12.2⟩, fun t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨h, h'⟩ := m.isConstantAfter (.inl 0) t (show (0 : ℝ) + δ < -1 * t by linarith)
      exact Prod.ext h h'
    · obtain ⟨h, h'⟩ := m.isConstantAfter (.inr 0) t (show (1 : ℝ) + δ < 1 * t by linarith)
      exact Prod.ext h h'

variable {k : ℕ} (hk : 3 ≤ k)

/-- **The left side exists** at all smooth connections. -/
theorem exists_isLeftSide (hT : X.HasLimits T) {B : FrameOneForm X.atlas}
    (hB : T.1.bundle.IsConnection B) :
    ∃ v, (0, v) ∈ selfDualPairs X.metric T.1.bundle ∧ X.IsLeftSide T B v :=
  (exists_isLeftSide_and hT).1 B hB

include hk

/-- **Instantons are solutions of class `L²_k`.** -/
theorem IsInstanton.isSobolevSolution (hT : X.HasLimits T) {C : {C // T.1.bundle.IsConnection C}}
    (h : X.IsInstanton (T.1.withForm C, T.2)) :
    IsSobolevSolution X.metric T.1.bundle X.IsNormSet (X.IsLeftSide T) k T.1.form C :=
  (exists_isLeftSide_and hT).2.2.1 k hk C h

/-- **Gauge transformations between connections of class `L²_k`** are of class `L²_{k+1}`. -/
theorem isSobolevGauge (hT : X.HasLimits T) {q : X.atlas.Index → Coord 4 → ℍ[ℝ]}
    (hq : IsGaugeTransformation T.1.bundle q) {B C : FrameOneForm X.atlas}
    (h : Carries (fun i x => conjTurn (q i x)) B C) {φ ψ : ℕ → FrameOneForm X.atlas}
    (hφ : IsSobolevLimit T.1.bundle X.IsNormSet k φ (B - T.1.form))
    (hψ : IsSobolevLimit T.1.bundle X.IsNormSet k ψ (C - T.1.form)) :
    IsSobolevGauge T.1.bundle X.IsNormSet k T.1.form q := by
  let N := X.slices a.convex_domain b.convex_domain T.2.1 T.2.2
  let D := X.bifoldEnds a.convex_domain b.convex_domain hT.2.2.1 hT.2.2.2
  have h1 : D.IsNormSet 1 = X.IsNormSet :=
    funext₂ fun i C => propext (isNormSet_iff hT)
  have h2 : X.endForm a.convex_domain b.convex_domain T.2.1 T.2.2 T.2.1.form T.2.2.form =
      fun e => (N e).form := funext fun | .inl _ => rfl | .inr _ => rfl
  rw [← h1] at hφ hψ ⊢
  exact BifoldEnds.isSobolevGauge one_pos hk T.1.isConnection (fun e => (N e).isConnection)
    (h2 ▸ (X.forall_isExpSmall_iff a.convex_domain b.convex_domain).2
      ⟨hT.2.2.1.2.2.2, hT.2.2.2.2.2.2⟩) hq h hφ hψ

/-- **Solutions of class `L²_k` are instantons up to gauge transformations of class `L²_{k+1}`**:
each solution of the equation `F⁺ + V = 0` in the space `A₀ + L²_k`, for a connection `A₀` with
critical limits, is carried to an instanton with these limits by a gauge transformation of this
class, with determinant one. -/
theorem exists_carries_isInstanton (hT : X.HasLimits T) {B : FrameOneForm X.atlas}
    (h : IsSobolevSolution X.metric T.1.bundle X.IsNormSet (X.IsLeftSide T) k T.1.form B) :
    ∃ (C : {C // T.1.bundle.IsConnection C}) (q : X.atlas.Index → Coord 4 → ℍ[ℝ]),
      IsSobolevGauge T.1.bundle X.IsNormSet k T.1.form q ∧
        Carries (fun i x => conjTurn (q i x)) B C.1 ∧ X.IsInstanton (T.1.withForm C, T.2) := by
  obtain ⟨C, q, hq, hqC, hC⟩ := (exists_isLeftSide_and hT).2.1 k hk B h
  obtain ⟨φ, hφ⟩ := h.exists_isSobolevLimit
  obtain ⟨ψ, hψ⟩ := (IsInstanton.isSobolevSolution hk hT hC).exists_isSobolevLimit
  exact ⟨C, q, isSobolevGauge hk hT hq hqC hφ hψ, hqC, hC⟩

omit hk

/-- **Each instanton is a solution of class `L²_k`** for a connection `A₀` which is constant on the
ends. -/
theorem IsInstanton.exists_isSobolevSolution (h : X.IsInstanton T) :
    ∃ A₀ : {A // T.1.bundle.IsConnection A},
      (∀ t < -1, X.left.oneFormPath A₀.1 t = (0, T.2.1.form)) ∧
        (∀ t > 2, X.right.oneFormPath A₀.1 t = (0, T.2.2.form)) ∧
          ∀ k ≥ 3, IsSobolevSolution X.metric T.1.bundle X.IsNormSet (X.IsLeftSide T) k A₀.1
            T.1.form := by
  obtain ⟨A₀, h1, h2, h3⟩ := (exists_isLeftSide_and ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩).2.2.2
  exact ⟨A₀, h2, h3, fun k hk => IsInstanton.isSobolevSolution hk h1
    (C := ⟨T.1.form, T.1.isConnection⟩) h⟩

end InstantonWeb.CylinderCobordism
