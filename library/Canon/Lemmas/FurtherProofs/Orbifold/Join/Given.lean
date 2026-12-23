/-
Bundles over orbifolds which are cut open and glued crosswise.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Fibres
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Carried
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Union.Agree

/-!
# Crossings of given orbifolds

An orbifold arises from another one when it is cut along two copies of `S` and glued again
crosswise.  If both copies have collars on which a bundle comes from `S`, then this bundle is glued
as well.

## Main definition

* `FurtherProofs.Orbifold.Join.IsFrameCrossing TS T T' u v Ψ`: crossings without bundles.

## Main result

* `FurtherProofs.Orbifold.Join.IsFrameCrossing.exists_isCrossing`: the bundle.
-/

open scoped Manifold Quaternion Topology
open Set Function

noncomputable section

namespace FurtherProofs.Orbifold.Join

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Y Y' : Type*} [TopologicalSpace Y] [OrbifoldSpace I Y] [TopologicalSpace Y'] [OrbifoldSpace I Y']
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S : Type*} [TopologicalSpace S] [OrbifoldSpace I' S] {n : ℕ}

/-- The oriented orbifold `Y'` is `Y`, cut along the middles of the collars `u` of two copies of `S`
and glued again crosswise, by the bijection `Ψ`. -/
structure IsFrameCrossing (TS : MetricFrame I' S n) (T : MetricFrame I Y (n + 1))
    (T' : MetricFrame I Y' (n + 1)) (u : Bool → OpenPartialHomeomorph (ℝ × S) Y)
    (v : Bool → OpenPartialHomeomorph (ℝ × S) Y') (Ψ : Y ≃ Y') : Prop where
  isPair : IsPair u
  isPair' : IsPair v
  apply_of_nonpos (b : Bool) (x : ℝ) (s : S) : x ≤ 0 → Ψ (u b (x, s)) = v b (x, s)
  apply_of_pos (b : Bool) (x : ℝ) (s : S) : 0 < x → Ψ (u b (x, s)) = v (!b) (x, s)
  isPositive (b : Bool) : TS.cylinder.IsPositive T (u b)
  isPositive' (b : Bool) : TS.cylinder.IsPositive T' (v b)
  exists_isPositive (y : Y) : (∀ b s, u b (0, s) ≠ y) →
    ∃ j : OpenPartialHomeomorph Y Y', y ∈ j.source ∧ j =ᶠ[𝓝 y] Ψ ∧ T.IsPositive T' j

variable {TS : MetricFrame I' S n} {T : MetricFrame I Y (n + 1)} {T' : MetricFrame I Y' (n + 1)}
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} {v : Bool → OpenPartialHomeomorph (ℝ × S) Y'}
  {Ψ : Y ≃ Y'}

private theorem IsPair.pairwise_disjoint {Z : Type*} [TopologicalSpace Z]
    {w : Bool → OpenPartialHomeomorph (ℝ × S) Z} (h : IsPair w) :
    Pairwise (Disjoint on fun b => (w b).target) := fun b b' hb => by
  cases b <;> cases b'
  exacts [absurd rfl hb, h.disjoint, h.disjoint.symm, absurd rfl hb]

omit [OrbifoldSpace I Y] [OrbifoldSpace I' S] in
/-- The complement of the middles of the collars is open. -/
theorem IsPair.isOpen_compl_middles [CompactSpace S] [T2Space Y] (h : IsPair u) :
    IsOpen {y | ∀ b s, u b (0, s) ≠ y} := by
  have h1 (b : Bool) : IsClosed (range fun s => u b (0, s)) := (isCompact_range
    ((u b).continuousOn.comp_continuous (by fun_prop) fun s => h.mem_source b _)).isClosed
  convert (h1 false).isOpen_compl.inter (h1 true).isOpen_compl using 1
  ext y
  simp

/-- **A bundle is cut and glued crosswise**, if it comes from `S` on both collars. -/
theorem IsFrameCrossing.exists_isCrossing [I.Boundaryless] [I'.Boundaryless] [CompactSpace S]
    [Nonempty S] [T2Space Y] [T4Space Y'] (h : IsFrameCrossing TS T T' u v Ψ)
    (G : QuaternionBundle TS) (F : QuaternionBundle T) {m : Bool → ℝ × S → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hm : ∀ b x p q, m b x (p * q) = m b x p * m b x q)
    (hG : ∀ b, G.cylinder.IsCovered F.toMetricBundle (u b) (m b)) :
    ∃ (F₁ : QuaternionBundle T) (R : Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (T₁ : MetricFrame I Y' (n + 1))
      (F' : QuaternionBundle T₁), (∀ y p q, R y (p * q) = R y p * R y q) ∧
      F₁.IsCovered F.toMetricBundle (.refl Y) R ∧
      (∀ b, EqOnRegular (𝓘(ℝ, ℝ).prod I') (fun p => R (u b p)) (m b) (u b).source) ∧
      T₁.IsIdentification T' (.refl Y') ∧ IsCrossing G F₁ F' u v Ψ := by
  classical
  have hu (b : Bool) (p : ℝ × S) : p ∈ (u b).source := h.isPair.source_eq b ▸ mem_univ p
  have hv (b : Bool) (p : ℝ × S) : p ∈ (v b).source := h.isPair'.source_eq b ▸ mem_univ p
  have hut (b : Bool) (p : ℝ × S) : u b p ∈ (u b).target := (u b).map_source (hu b p)
  have hd := h.isPair.pairwise_disjoint
  have hd' := h.isPair'.pairwise_disjoint
  -- the identification of the fibres on the collars
  obtain ⟨F₁, R, hR, hFR, hGF⟩ :=
    F.exists_withFibres (fun _ : Bool => G.cylinder) h.isPositive hm hG hd
  -- the complement of the middles
  set U : Set Y := {y | ∀ b s, u b (0, s) ≠ y}
  have hU : IsOpen U := h.isPair.isOpen_compl_middles
  have hUx {b : Bool} {p : ℝ × S} (hp : p.1 ≠ 0) : u b p ∈ U := fun b' s hs => by
    obtain rfl : b' = b := by
      by_contra hb
      exact disjoint_left.1 (hd hb) (hut b' _) (hs ▸ hut b p)
    exact hp (congrArg Prod.fst ((u b').injOn (hu _ _) (hu _ _) hs)).symm
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have : Nonempty Y := ⟨u false (0, s₀)⟩
  -- the two parts of the crossing, in another copy of `Y'`
  let c : ULift.{0} Y' ≃ₜ Y' := Homeomorph.ulift
  obtain ⟨a, ha, haΨ⟩ := MetricBundle.exists_openPartialHomeomorph (f := fun y => c.symm (Ψ y)) hU
    (c.symm.injective.comp Ψ.injective).injOn fun y hy => by
      obtain ⟨j, hj, h1, -⟩ := h.exists_isPositive y hy
      exact ⟨j.transHomeomorph c.symm, hj, h1.fun_comp c.symm⟩
  let w (y : Y) : Y' :=
    if y ∈ (u false).target then v false ((u false).symm y) else v true ((u true).symm y)
  have hw (b : Bool) (p : ℝ × S) : w (u b p) = v b p := by
    cases b
    · simp [w, hut, (u false).left_inv (hu _ p)]
    · simp [w, disjoint_right.1 h.isPair.disjoint (hut true p), (u true).left_inv (hu _ p)]
  have hcollar {y : Y} (hy : y ∈ ⋃ b, (u b).target) : ∃ b p, u b p = y := by
    obtain ⟨b, hb⟩ := mem_iUnion.1 hy
    exact ⟨b, _, (u b).right_inv hb⟩
  have hwu (b : Bool) (p : ℝ × S) : (u b).symm.trans (v b) =ᶠ[𝓝 (u b p)] w := by
    filter_upwards [(u b).open_target.mem_nhds (hut b p)] with y hy
    rw [← (u b).right_inv hy, hw]
    simp [(u b).left_inv (hu b _)]
  obtain ⟨a', ha', haw⟩ := MetricBundle.exists_openPartialHomeomorph (f := fun y => c.symm (w y))
    (isOpen_iUnion fun b => (u b).open_target) (fun y hy y' hy' h1 => by
      obtain ⟨b, p, rfl⟩ := hcollar hy
      obtain ⟨b', p', rfl⟩ := hcollar hy'
      have h2 : v b p = v b' p' := by simpa [hw] using h1
      obtain rfl : b = b' := by
        by_contra hb
        exact disjoint_left.1 (hd' hb) ((v b).map_source (hv b p))
          (h2 ▸ (v b').map_source (hv b' p'))
      exact congrArg _ ((v b).injOn (hv _ _) (hv _ _) h2)) fun y hy => by
        obtain ⟨b, p, rfl⟩ := hcollar hy
        exact ⟨((u b).symm.trans (v b)).transHomeomorph c.symm, ⟨hut b p, hv b _⟩,
          (hwu b p).fun_comp c.symm⟩
  have hnear {b : Bool} {p : ℝ × S} {P : Y → Prop} (h1 : ∀ᶠ q in 𝓝 p, P (u b q)) :
      ∀ᶠ y in 𝓝 (u b p), P y := by
    rw [← (u b).map_nhds_eq (hu b p)]
    exact h1
  have hover : F₁.AgreesAlong F₁.toMetricBundle (a'.trans a.symm) := .of_forall fun y hy => by
    obtain ⟨b, p, rfl⟩ := hcollar (ha'.le hy.1)
    have hp : p.1 ≠ 0 := fun hp => by
      have h1 : a' (u b p) ∈ a.target := hy.2
      have h2 : a (a.symm (a' (u b p))) = c.symm (Ψ (u b p)) := (a.right_inv h1).trans (by
        rw [haw, hw, h.apply_of_nonpos b p.1 p.2 hp.le])
      rw [haΨ] at h2
      exact ha.le (a.map_target h1) b p.2 ((congrArg (u b) (Prod.ext hp.symm rfl :
        ((0 : ℝ), p.2) = p)).trans (Ψ.injective (c.symm.injective h2)).symm)
    rcases lt_or_gt_of_ne hp with hp | hp
    · refine ((MetricBundle.AgreesAlong.refl F₁.toMetricBundle).agreesAt (mem_univ (u b p))).congr
        (hnear ?_)
      filter_upwards [(isOpen_Iio.preimage continuous_fst).mem_nhds hp] with q hq
      have h1 : a (u b q) = a' (u b q) := by
        rw [haΨ, haw, hw, ← h.apply_of_nonpos b q.1 q.2 hq.le]
      exact (congrArg a.symm h1.symm).trans (a.left_inv (ha ▸ hUx hq.ne))
    · refine (((hGF b).1.symm.trans (hGF !b).1).agreesAt ⟨hut b p, hu _ _⟩).congr (hnear ?_)
      filter_upwards [(isOpen_Ioi.preimage continuous_fst).mem_nhds hp] with q hq
      have h1 : a (u (!b) q) = a' (u b q) := by
        have h2 := h.apply_of_pos (!b) q.1 q.2 hq
        rw [Bool.not_not] at h2
        rw [haΨ, haw, hw, ← h2]
      refine ((congrArg a.symm h1.symm).trans (a.left_inv (ha ▸ hUx hq.ne'))).trans ?_
      exact congrArg (u !b) ((u b).left_inv (hu b q)).symm
  have hZ : a.target ∪ a'.target = univ := eq_univ_of_forall fun z => by
    by_cases hz : Ψ.symm (c z) ∈ U
    · have h1 := a.map_source (ha.ge hz)
      rw [haΨ, Ψ.apply_symm_apply, c.symm_apply_apply] at h1
      exact .inl h1
    · obtain ⟨b, s, hs⟩ : ∃ b s, u b (0, s) = Ψ.symm (c z) := by
        by_contra! h1
        exact hz h1
      have h1 := a'.map_source (ha'.ge (mem_iUnion.2 ⟨b, hut b (0, s)⟩))
      rw [haw, hw, ← h.apply_of_nonpos b 0 s le_rfl, hs, Ψ.apply_symm_apply,
        c.symm_apply_apply] at h1
      exact .inr h1
  obtain ⟨O₀, T₀, F₀, h1, h2⟩ := QuaternionBundle.exists_agreesAlong_of_nonempty (a := a) (a' := a')
    ⟨u false (1, s₀), ha.ge (hUx one_ne_zero)⟩
    ⟨u false (0, s₀), ha'.ge (mem_iUnion.2 ⟨false, hut false _⟩)⟩ hZ hover
  have hc : T₀.IsPositive T' c.toOpenPartialHomeomorph := .of_forall fun z _ => by
    rcases hZ.ge (mem_univ z) with hz | hz
    · obtain ⟨j, hj, hjΨ, hjp⟩ := h.exists_isPositive (a.symm z) (ha.le (a.map_target hz))
      refine ⟨a.symm.trans j, ⟨hz, hj⟩, ?_, h1.isPositive.symm.trans hjp⟩
      filter_upwards [(a.symm.continuousAt hz).eventually hjΨ, a.open_target.mem_nhds hz]
        with x hx hx'
      have h3 := congrArg c (a.right_inv hx')
      rw [haΨ, c.apply_symm_apply] at h3
      exact hx.trans h3
    · obtain ⟨b, p, hp⟩ := hcollar (ha'.le (a'.map_target hz))
      refine ⟨a'.symm.trans ((u b).symm.trans (v b)), ⟨hz, ?_, hv _ _⟩, ?_,
        h2.isPositive.symm.trans ((h.isPositive b).symm.trans (h.isPositive' b))⟩
      · show a'.symm z ∈ (u b).target
        exact hp ▸ hut b p
      · filter_upwards [(a'.symm.continuousAt hz).eventually (hp ▸ hwu b p),
          a'.open_target.mem_nhds hz] with x hx hx'
        have h3 := congrArg c (a'.right_inv hx')
        rw [haw, c.apply_symm_apply] at h3
        exact hx.trans h3
  obtain ⟨T₁, F', hT₁, hF'⟩ := F₀.exists_carried hc rfl
  refine ⟨F₁, R, T₁, F', hR, hFR, fun b => (hGF b).2, hT₁, h.isPair, h.isPair',
    h.apply_of_nonpos, h.apply_of_pos, fun b => (hGF b).1, fun b => .of_forall fun p _ => ?_,
    fun y hy => ?_⟩
  · refine ((hF'.agreesAt (mem_univ _)).comp ((h2.agreesAt (ha'.ge (mem_iUnion.2
      ⟨b, hut b p⟩))).comp ((hGF b).1.agreesAt (hu b p)))).congr (.of_forall fun q => ?_)
    exact (((congrArg c (haw _)).trans (c.apply_symm_apply _)).trans (hw b q)).symm
  · refine ((hF'.agreesAt (mem_univ _)).comp (h1.agreesAt (ha.ge hy))).congr
      (.of_forall fun q => ?_)
    exact ((congrArg c (haΨ _)).trans (c.apply_symm_apply _)).symm

end FurtherProofs.Orbifold.Join
