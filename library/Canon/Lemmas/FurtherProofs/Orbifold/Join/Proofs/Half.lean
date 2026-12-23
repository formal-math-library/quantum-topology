/-
Halves of joins of cylinders over orbifolds.
-/
import Canon.Lemmas.Analysis.IncreasingEmbedding
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Cross

/-!
# Halves of joins

A cylinder over `Y` is cut open along two copies of `S`, and the product of `S` and the plane is
glued in, such that the copies of `S` are cut and glued crosswise.  This is the standard cobordism
of an excision.  It is a part of a join.

## Main definitions

* `FurtherProofs.Orbifold.Join.square`: the double covering of the plane.
* `FurtherProofs.Orbifold.Join.IsCobordism u j n`: the standard cobordism.

## Main result

* `FurtherProofs.Orbifold.Join.IsJoin.exists_half`: standard cobordisms in a join.
-/

open scoped Manifold ContDiff Topology
open Set Filter
open FurtherProofs.InstantonKnot.Join (fold fold_mem_slit_iff)

noncomputable section

namespace FurtherProofs.Orbifold.Join

/-- The double covering of the plane of heights and times which is branched at zero. -/
def square (w : ℂ) : ℂ := -Complex.I * w ^ 2

/-- The height below a point. -/
theorem re_square (w : ℂ) : (square w).re = 2 * (w.re * w.im) := by
  simp [square, sq]
  ring

/-- The time below a point. -/
theorem im_square (w : ℂ) : (square w).im = w.im ^ 2 - w.re ^ 2 := by
  simp [square, sq]

variable {S Y N : Type*} [TopologicalSpace S] [TopologicalSpace Y] [TopologicalSpace N]

/-- The space `N` is the standard cobordism of the collars `u` of two copies of `S`.  It consists of
the line times the complement of these copies, by the map `j`, and of the product of `S` and the
plane, by the map `n`. -/
structure IsCobordism (u : Bool → OpenPartialHomeomorph (ℝ × S) Y)
    (j : OpenPartialHomeomorph (ℝ × Y) N) (n : OpenPartialHomeomorph (ℝ × ℝ × S) N) : Prop where
  source_left : j.source = {q | ∀ b s, u b (0, s) ≠ q.2}
  source_right : n.source = univ
  apply_right (p : ℝ × ℝ × S) : (square (toPlane p)).re ≠ 0 →
    n p = j (tube (u (decide (0 < (toPlane p).re))) (planeMap square p))
  compl_target : j.targetᶜ = n '' {p | (square (toPlane p)).re = 0}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [OrbifoldSpace I Y] {Y₁ : Type*}
  [TopologicalSpace Y₁] [OrbifoldSpace I Y₁] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [OrbifoldSpace I' S] {E₄ : Type*} [NormedAddCommGroup E₄]
  [NormedSpace ℝ E₄] [FiniteDimensional ℝ E₄] {H₄ : Type*} [TopologicalSpace H₄]
  {I₄ : ModelWithCorners ℝ E₄ H₄} [OrbifoldSpace I₄ N] {Z : Type*} [TopologicalSpace Z]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod I) Z] {n : ℕ} {T : MetricFrame I Y (n + 1)}
  {T₁ : MetricFrame I Y₁ (n + 1)} {TS : MetricFrame I' S n} {TN : MetricFrame I₄ N (n + 2)}
  {TZ : MetricFrame (𝓘(ℝ, ℝ).prod I) Z (n + 2)} {u : Bool → OpenPartialHomeomorph (ℝ × S) Y}
  {u₁ : Bool → OpenPartialHomeomorph (ℝ × S) Y₁} {i : OpenPartialHomeomorph (ℝ × Y) Z}
  {r : OpenPartialHomeomorph (ℝ × ℝ × S) Z} {t : Z → ℝ} {j : OpenPartialHomeomorph (ℝ × Y₁) N}
  {k : OpenPartialHomeomorph (ℝ × ℝ × S) N}

/-- A map is known near the values of another one. -/
private theorem eventuallyEq_symm_trans {W : Type*} [TopologicalSpace W]
    {g : OpenPartialHomeomorph W Y} {c : OpenPartialHomeomorph W Z} {f : Y → Z} {w : W}
    (hg : w ∈ g.source) (hc : w ∈ c.source) (h : ∀ᶠ z in 𝓝 w, f (g z) = c z) :
    g w ∈ (g.symm.trans c).source ∧ g.symm.trans c =ᶠ[𝓝 (g w)] f := by
  refine ⟨⟨g.map_source hg, ((g.left_inv hg).symm ▸ hc : g.symm (g w) ∈ c.source)⟩, ?_⟩
  filter_upwards [(g.tendsto_symm hg).eventually h, g.open_target.mem_nhds (g.map_source hg)]
    with y hy hy'
  exact hy.symm.trans (congrArg f (g.right_inv hy'))

/-- **Standard cobordisms are parts of joins**: the time changes by `τ`, the closed orbifold by `ρ`
and the plane by `L`. -/
theorem IsJoin.exists_half [Nonempty S] (h : IsJoin u i r t) (hu : IsPair u)
    (hi : T.cylinder.IsPositive TZ i) (hr : TS.cylinder.cylinder.IsPositive TZ r)
    (hN : IsCobordism u₁ j k) (hu₁ : IsPair u₁)
    (hj : T₁.cylinder.IsPositive TN j) (hk : TS.cylinder.cylinder.IsPositive TN k) {τ : ℝ → ℝ}
    (hτ : ContDiff ℝ ∞ τ) (hd : ∀ s, 0 < deriv τ s) {ρ : Y₁ → Y}
    (hρ : BijOn ρ {y | ∀ b s, u₁ b (0, s) ≠ y} {y | ∀ b s, u b (0, s) ≠ y})
    (hρ' : ∀ y, (∀ b s, u₁ b (0, s) ≠ y) → ∃ a : OpenPartialHomeomorph Y₁ Y,
      y ∈ a.source ∧ a =ᶠ[𝓝 y] ρ ∧ T₁.IsPositive T a) {L : ℂ → ℂ} (hL : Function.Injective L)
    (hL' : ∀ w, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ L w ∧ 0 < (fderiv ℝ L w).det)
    (hL₀ : ∀ w, L w ≠ 0) (hLr : ∀ w ≠ 0, (fold w).im ∈ range τ → w ∈ range L)
    (hLf : ∀ w, fold (L w) = ⟨(square w).re, τ (square w).im⟩)
    (hg : ∀ w s, (square w).re ≠ 0 → ρ (u₁ (decide (0 < w.re)) ((square w).re, s)) =
      u (decide (1 < ‖L w‖)) ((square w).re, s)) :
    ∃ e : OpenPartialHomeomorph N Z, e.source = univ ∧ e.target = {z | t z ∈ range τ} ∧
      TN.IsPositive TZ e ∧ (∀ q ∈ j.source, e (j q) = i (τ q.1, ρ q.2)) ∧
        ∀ p, e (k p) = r (planeMap L p) := by
  classical
  have hm := strictMono_of_deriv_pos hd
  obtain ⟨σ, hσ, rfl, -, hσ'⟩ := exists_openPartialHomeomorph_of_deriv_pos hτ hd
  have hks (p : ℝ × ℝ × S) : p ∈ k.source := hN.source_right ▸ mem_univ p
  have hrs (p : ℝ × ℝ × S) : planeMap L p ∈ r.source := h.source_right ▸ hL₀ (toPlane p)
  have hjs {q : ℝ × Y₁} : q ∈ j.source ↔ ∀ b s, u₁ b (0, s) ≠ q.2 := by
    rw [hN.source_left]
    rfl
  have his {q : ℝ × Y₁} (hq : q ∈ j.source) : (σ q.1, ρ q.2) ∈ i.source := by
    rw [h.source_left]
    rintro ⟨-, b, s, hs⟩
    exact hρ.mapsTo (hjs.1 hq) b s hs
  -- where the two parts meet
  have hri (p : ℝ × ℝ × S) (hp : ‖L (toPlane p)‖ ≠ 1) :
      r (planeMap L p) = i (cross u (planeMap L p)) := h.apply_right (planeMap L p) (hL₀ _) hp
  have h1 (p : ℝ × ℝ × S) (hp : (square (toPlane p)).re ≠ 0) : ∃ q ∈ j.source, k p = j q ∧
      r (planeMap L p) = i (σ q.1, ρ q.2) := by
    refine ⟨_, hjs.2 fun b s hs => ?_, hN.apply_right p hp, ?_⟩
    · exact hp (congrArg Prod.fst (hu₁.apply_eq_iff.1 hs).2).symm
    · have h2 : ‖L (toPlane p)‖ ≠ 1 := fun h2 => hp <| by
        have h3 := ((fold_mem_slit_iff (hL₀ _)).2 h2).1
        rwa [hLf] at h3
      rw [hri p h2]
      refine congrArg i (Prod.ext (congrArg Complex.im (hLf _)) ?_)
      refine Eq.trans ?_ (hg _ p.2.2 hp).symm
      exact congrArg (fun x : ℝ => u _ (x, p.2.2)) (congrArg Complex.re (hLf (toPlane p)) :)
  have h2 {q : ℝ × Y₁} (hq : q ∈ j.source) {p : ℝ × ℝ × S} (hp : (square (toPlane p)).re = 0) :
      i (σ q.1, ρ q.2) ≠ r (planeMap L p) := fun h2 => by
    by_cases h3 : ‖L (toPlane p)‖ = 1
    · exact h.compl_target.ge ⟨planeMap L p, h3, rfl⟩ (h2 ▸ i.map_source (his hq))
    · have h0 : (fold (L (toPlane p))).re = 0 := by
        rw [hLf]
        exact hp
      have h4 : cross u (planeMap L p) ∈ i.source :=
        h.source_left ▸ hu.cross_notMem (p := planeMap L p) (hL₀ _) h3
      rw [hri p h3] at h2
      have h5 := congrArg Prod.snd (i.injOn (his hq) h4 h2)
      refine hρ.mapsTo (hjs.1 hq) (decide (1 < ‖L (toPlane p)‖)) p.2.2 (Eq.trans ?_ h5.symm)
      exact congrArg (fun x : ℝ => u _ (x, p.2.2)) h0.symm
  -- the map
  let f (x : N) : Z :=
    if x ∈ j.target then i (σ (j.symm x).1, ρ (j.symm x).2) else r (planeMap L (k.symm x))
  have hf (q : ℝ × Y₁) (hq : q ∈ j.source) : f (j q) = i (σ q.1, ρ q.2) := by
    simp only [f, if_pos (j.map_source hq), j.left_inv hq]
  have hf' (p : ℝ × ℝ × S) : f (k p) = r (planeMap L p) := by
    by_cases hp : (square (toPlane p)).re = 0
    · have h3 : k p ∉ j.target := hN.compl_target.ge ⟨p, hp, rfl⟩
      simp only [f, if_neg h3, k.left_inv (hks p)]
    · obtain ⟨q, hq, h3, h4⟩ := h1 p hp
      rw [h3, hf q hq, h4]
  have hcov (x : N) : (∃ q ∈ j.source, j q = x) ∨
      ∃ p, (square (toPlane p)).re = 0 ∧ k p = x := by
    by_cases hx : x ∈ j.target
    · exact .inl ⟨_, j.map_target hx, j.right_inv hx⟩
    · exact .inr (hN.compl_target.le hx)
  have hinj : Function.Injective f := fun x x' hx => by
    rcases hcov x with ⟨q, hq, rfl⟩ | ⟨p, hp, rfl⟩ <;>
      rcases hcov x' with ⟨q', hq', rfl⟩ | ⟨p', hp', rfl⟩
    · rw [hf q hq, hf q' hq'] at hx
      have h3 := i.injOn (his hq) (his hq') hx
      rw [Prod.ext (hm.injective (congrArg Prod.fst h3))
        (hρ.injOn (hjs.1 hq) (hjs.1 hq') (congrArg Prod.snd h3))]
    · rw [hf q hq, hf'] at hx
      exact (h2 hq hp' hx).elim
    · rw [hf q' hq', hf'] at hx
      exact (h2 hq' hp hx.symm).elim
    · rw [hf', hf'] at hx
      have h3 := r.injOn (hrs p) (hrs p') hx
      have h4 : toPlane p = toPlane p' := hL (congrArg toPlane h3)
      exact congrArg k (Prod.ext (congrArg Complex.im h4)
        (Prod.ext (congrArg Complex.re h4) (congrArg (fun q => q.2.2) h3)))
  -- it is an open embedding near each point
  have hloc (x : N) : ∃ e : OpenPartialHomeomorph N Z, x ∈ e.source ∧ e =ᶠ[𝓝 x] f ∧
      TN.IsPositive TZ e := by
    rcases hcov x with ⟨q, hq, rfl⟩ | ⟨p, -, rfl⟩
    · obtain ⟨a, ha, h3, h4⟩ := hρ' q.2 (hjs.1 hq)
      have h7 : q ∈ ((σ.prod a).trans i).source := by
        refine ⟨⟨hσ ▸ mem_univ q.1, ha⟩, ?_⟩
        show (σ q.1, a q.2) ∈ i.source
        exact h3.eq_of_nhds ▸ his hq
      have h8 := eventuallyEq_symm_trans hq h7 (f := f) <| by
        filter_upwards [j.open_source.mem_nhds hq, continuous_snd.continuousAt.eventually h3]
          with z hz hz'
        rw [hf z hz]
        exact congrArg (fun y => i (σ z.1, y)) hz'.symm
      exact ⟨_, h8.1, h8.2,
        hj.symm.trans ((h4.prod (τ := σ) hτ.contDiffOn hσ' fun s _ => hd s).trans hi)⟩
    · obtain ⟨a, ha, h3, h4⟩ := (MetricBundle.trivial TS ℝ).agreesAt_planeMap (p := p)
        (hL' _).1 (hL' _).2
      have h7 : p ∈ (a.trans r).source :=
        ⟨ha, (h3.eq_of_nhds ▸ hrs p : a p ∈ r.source)⟩
      have h8 := eventuallyEq_symm_trans (hks p) h7 (f := f) <| by
        filter_upwards [h3] with z hz
        rw [hf' z]
        exact congrArg r hz.symm
      exact ⟨_, h8.1, h8.2, hk.symm.trans (h4.isPositive.trans hr)⟩
  have : Nonempty N := ⟨k (0, 0, Classical.arbitrary S)⟩
  obtain ⟨e, he, hef⟩ := MetricBundle.exists_openPartialHomeomorph isOpen_univ hinj.injOn
    fun x _ => (hloc x).imp fun _ h3 => ⟨h3.1, h3.2.1⟩
  refine ⟨e, he, ?_, .of_forall fun x _ => ?_, fun q hq => (hef _).trans (hf q hq),
    fun p => (hef _).trans (hf' p)⟩
  · refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
    · rw [← e.right_inv hz, hef]
      rcases hcov (e.symm z) with ⟨q, hq, h3⟩ | ⟨p, -, h3⟩ <;> rw [← h3]
      · rw [hf q hq, mem_ofPred_eq, h.time_left _ (his hq)]
        exact ⟨q.1, rfl⟩
      · rw [hf', mem_ofPred_eq, h.time_right (planeMap L p) (hL₀ _)]
        exact ⟨_, (congrArg Complex.im (hLf _)).symm⟩
    · suffices h3 : ∃ x, f x = z by
        obtain ⟨x, rfl⟩ := h3
        exact hef x ▸ e.map_source (he ▸ mem_univ x)
      have h3 (p : ℝ × ℝ × S) (hp : toPlane p ≠ 0) (hz : t (r p) ∈ range σ) :
          ∃ x, f x = r p := by
        rw [h.time_right p hp] at hz
        obtain ⟨w, hw⟩ := hLr _ hp hz
        refine ⟨k (w.im, w.re, p.2.2), (hf' _).trans (congrArg r ?_)⟩
        exact Prod.ext (congrArg Complex.im hw) (Prod.ext (congrArg Complex.re hw) rfl)
      by_cases h4 : z ∈ i.target
      · obtain ⟨q, hq, rfl⟩ : ∃ q ∈ i.source, i q = z := ⟨_, i.map_target h4, i.right_inv h4⟩
        by_cases h5 : ∀ b s, u b (0, s) ≠ q.2
        · obtain ⟨y, hy, h6⟩ := hρ.surjOn h5
          rw [mem_ofPred_eq, h.time_left q hq] at hz
          obtain ⟨s, hs⟩ := hz
          exact ⟨j (s, y), (hf (s, y) (hjs.2 hy)).trans (congrArg i (Prod.ext hs h6))⟩
        · push Not at h5
          obtain ⟨b, s, h5⟩ := h5
          have h6 : tube (u b) (q.1, 0, s) = q := Prod.ext rfl h5
          obtain ⟨p, hp, hp', h7⟩ := hu.exists_cross_eq (b := b) (p := (q.1, 0, s))
            (h6.symm ▸ h.source_left.le hq)
          have h8 : r p = i q := (h.apply_right p hp hp').trans (congrArg i (h7.trans h6))
          exact h8 ▸ h3 p hp (h8.symm ▸ hz)
      · obtain ⟨p, hp, rfl⟩ := h.compl_target.le h4
        exact h3 p (fun h5 => one_ne_zero (by rw [← hp, h5, norm_zero])) hz
  · obtain ⟨d, hd, h3, h4⟩ := hloc x
    exact ⟨d, hd, h3.trans (.of_forall fun y => (hef y).symm), h4⟩

end FurtherProofs.Orbifold.Join
