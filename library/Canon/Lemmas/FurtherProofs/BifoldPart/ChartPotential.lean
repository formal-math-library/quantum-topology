/-
The transport along a parallel section near the singular set of a bifold.
-/
import Canon.Lemmas.GaugeAnalysis.Irreducible.Isotropy
import Canon.Lemmas.GaugeAnalysis.Irreducible.PuncturedSpace
import Canon.Lemmas.FurtherProofs.BifoldPart.FlatSection

/-!
# Parallel sections near the singular set

The changes of frames along a parallel section without zeros are defined up to sign, so their
squares have a transport along paths.  Near a singular point of a bifold this transport has a
potential in the chart, which changes by a half turn under the local group.

## Main results

* `GaugeAnalysis.FlatSection.exists_squareTransport`: the transport.
* `FurtherProofs.BifoldPart.exists_chartPotential`: the potential.
-/

open scoped Manifold ContDiff Topology Quaternion Real
open Set Filter InstantonWeb TopologicalSpace FloerAnalysis GaugeAnalysis
open FarTopology.Excision.ParallelFrame

noncomputable section

namespace GaugeAnalysis.FlatSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} {w : Set M} {c : MarkedConnection A univ w}

/-- **The transport of the squares** of the changes of frames, for a parallel section without
zeros. -/
theorem exists_squareTransport (σ : FlatSection c) (hσ : σ.support = univ) :
    ∃ (Θ : ∀ ⦃x y : M⦄, Path x y → Additive Circle) (χ : σ.Frame → M → Additive Circle),
      IsPathInvariant Θ ∧
      (∀ k l : σ.Frame, ∀ x ∈ frameSet k ∩ frameSet l, χ l x = χ k x + squareChange l k x) ∧
      ∀ (k : σ.Frame) (x y : M) (p : Path x y), (∀ t, p t ∈ frameSet k) → Θ p = χ k y - χ k x := by
  refine exists_pathInvariant_of_cocycle (V := frameSet) (g := squareChange) isOpen_frameSet
    (fun x => ?_) (fun k l => (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
      continuous_subtype_val.continuousAt.eventually (eventually_squareChange_eq x.2.1 x.2.2))
    fun k l o x hx => squareChange_comp hx.1.1 hx.1.2 hx.2
  obtain ⟨i, y, hy, rfl⟩ := A.exists_chart x
  obtain ⟨k, hk, hyk, -⟩ := exists_frame (σ := σ) hy (hσ ▸ mem_univ _) univ_mem
  exact ⟨k, y, hyk, by rw [hk]⟩

end GaugeAnalysis.FlatSection

namespace FurtherProofs.BifoldPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S w : Set M} {A : BifoldAtlas 3 I M S} {O : Opens M}
  {hO : Disjoint (O : Set M) S} {c : MarkedConnection A univ w} {u : FrameZeroForm A}
  {hu : c.bundle.IsZeroForm u}
  {hpar : ∀ i, ∀ x ∈ A.domain i, A.chart i x ∈ O → ∀ μ, covDeriv c.form u i x μ = 0}
  {hflat : ∀ i, ∀ x ∈ A.domain i, A.chart i x ∈ O → ∀ μ ν, curvature c.form i x μ ν = 0}

/-- The frame of a piece from a gauge in which the section points along the first axis. -/
private def pieceFrame (p : Piece A O) {g : Coord 3 → ℍ[ℝ]}
    (hg : IsFlatGauge c.form p.index p.domain g)
    (ha : ∀ x ∈ p.domain, ∃ a : ℝ, 0 < a ∧
      g x * spinValue (u p.index x) * star (g x) = a • axisUnit) :
    (flatSection hO hu hpar hflat).Frame where
  index := p
  dom := p.domain
  isOpen_dom := p.isOpen_domain
  subset_domain := subset_rfl
  injOn_chart x hx y hy h := p.injOn_chart hx hy (chart_eq_of_atlas hx hy h)
  gauge := g
  isFlat x hx := by
    refine ⟨(hg x hx).1, ?_⟩
    have h1 : spinForm (markedConnection hO c).form p x = spinForm c.form p.index x := by
      unfold spinForm
      rw [show (markedConnection hO c).form p x = c.form p.index x from oneForm_apply hO c.form hx]
    rw [h1]
    exact (hg x hx).2
  axis x hx := by
    rw [show (flatSection hO hu hpar hflat).toSection p x = u p.index x from
      zeroForm_apply hO u hx]
    exact ha x hx

/-- The change between two such frames, up to sign a point of order four of the circle. -/
private theorem squareChange_pieceFrame {p p' : Piece A O} {g : Coord 3 → ℍ[ℝ]}
    (hg : IsFlatGauge c.form p.index p.domain g)
    (ha : ∀ x ∈ p.domain, ∃ a : ℝ, 0 < a ∧
      g x * spinValue (u p.index x) * star (g x) = a • axisUnit)
    (hg' : IsFlatGauge c.form p'.index p'.domain g)
    (ha' : ∀ x ∈ p'.domain, ∃ a : ℝ, 0 < a ∧
      g x * spinValue (u p'.index x) * star (g x) = a • axisUnit) {x y : Coord 3}
    (hx : x ∈ p.domain) (hy : y ∈ p'.domain) (hxy : A.chart p.index x = A.chart p'.index y)
    {q : ℍ[ℝ]} (hq : LiftsRotation q (c.bundle.transition p.index p'.index x y)) {z : Circle}
    (hz : g y * q * star (g x) * (g y * q * star (g x)) = axisQuat z) :
    FlatSection.squareChange
      (pieceFrame (hO := hO) (hu := hu) (hpar := hpar) (hflat := hflat) p hg ha)
        (pieceFrame p' hg' ha') (p.chart x) = Additive.ofMul z := by
  set k := pieceFrame (hO := hO) (hu := hu) (hpar := hpar) (hflat := hflat) p hg ha
  set l := pieceFrame (hO := hO) (hu := hu) (hpar := hpar) (hflat := hflat) p' hg' ha'
  have h1 : FlatSection.point k (p.chart x) = x := FlatSection.point_eq (k := k) hx
  have h2 : p.chart x = p'.chart y :=
    Subtype.ext (by rw [p.coe_chart hx, p'.coe_chart hy, hxy])
  have h3 : FlatSection.point l (p.chart x) = y := h2 ▸ FlatSection.point_eq (k := l) hy
  have h4 := FlatSection.squareChange_eq (k := k) (l := l) (m := p.chart x) (q := q)
    (mem_image_of_mem _ hx) (h2 ▸ mem_image_of_mem _ hy) (by rw [h1, h3]; exact hq)
  rw [h4, h1, h3]
  refine Additive.toMul.injective (axisQuat_injective ?_)
  have h5 : k.twist l q x y = g y * q * star (g x) := rfl
  rw [two_nsmul, toMul_add, toMul_ofMul, axisQuat_mul, axisQuat_axisCircle
    (AxisFrame.norm_twist (k := k) (l := l) hx hy hq.1) (AxisFrame.twist_commute_axis
      (flatSection hO hu hpar hflat).isZeroForm (k := k) (l := l) hx hy
        (FlatModel.isFree_empty x) h2 hq), h5, hz]
  rfl

/-- **A potential in a chart** near a singular point: it changes by a half turn under the local
group. -/
theorem exists_chartPotential {Θ : ∀ ⦃x y : O⦄, Path x y → Additive Circle}
    {χ : (flatSection hO hu hpar hflat).Frame → O → Additive Circle}
    (hχ : ∀ k l, ∀ x ∈ FlatSection.frameSet k ∩ FlatSection.frameSet l,
      χ l x = χ k x + FlatSection.squareChange l k x)
    (hΘ : ∀ k (x y : O) (p : Path x y), (∀ t, p t ∈ FlatSection.frameSet k) → Θ p = χ k y - χ k x)
    {i : A.Index} {D : Set (Coord 3)} {g : Coord 3 → ℍ[ℝ]} (hD : IsOpen D) (hDi : D ⊆ A.domain i)
    (hDO : ∀ y ∈ D, IsFree (A.axes i) y → A.chart i y ∈ O) (hg : IsFlatGauge c.form i D g)
    (ha : ∀ x ∈ D, ∃ a : ℝ, 0 < a ∧ g x * spinValue (u i x) * star (g x) = a • axisUnit)
    {s : Fin 3 → ℤˣ} (hs : s ∈ signGroup (A.axes i)) (hsD : MapsTo (signAct s) D D)
    (hJ : ∀ y ∈ D, IsFree (A.axes i) y → ∀ q,
      LiftsRotation q (c.bundle.transition i i y (signAct s y)) →
        g (signAct s y) * q * star (g y) * (g (signAct s y) * q * star (g y)) = -1) :
    ∃ X : Coord 3 → Additive Circle, (∀ y ∈ D, IsFree (A.axes i) y →
        X (signAct s y) = X y + Additive.ofMul (Circle.exp π)) ∧
      ∀ y ∈ D, IsFree (A.axes i) y → ∃ N, IsOpen N ∧ y ∈ N ∧ N ⊆ {y ∈ D | IsFree (A.axes i) y} ∧
        ∀ y₁ ∈ N, ∀ y₂ ∈ N, ∀ (x x' : O) (p : Path x x'), (x : M) = A.chart i y₁ →
          (x' : M) = A.chart i y₂ → (∀ t, (p t : M) ∈ A.chart i '' N) → Θ p = X y₂ - X y₁ := by
  classical
  have hex (y : Coord 3) (hy : y ∈ D ∧ IsFree (A.axes i) y) :
      ∃ p : Piece A O, p.index = i ∧ y ∈ p.domain ∧ p.domain ⊆ D :=
    exists_piece ⟨hDi hy.1, hy.2⟩ (hDO y hy.1 hy.2) (hD.mem_nhds hy.1)
  let F (p : Piece A O) (hp : p.index = i) (hpD : p.domain ⊆ D) :
      (flatSection hO hu hpar hflat).Frame :=
    pieceFrame p (g := g) (fun x hx => hp ▸ hg x (hpD hx)) fun x hx => hp ▸ ha x (hpD hx)
  let X (y : Coord 3) : Additive Circle := if hy : y ∈ D ∧ IsFree (A.axes i) y then
    χ (F (hex y hy).choose (hex y hy).choose_spec.1 (hex y hy).choose_spec.2.2)
      ((hex y hy).choose.chart y) else 0
  have hfree {p : Piece A O} (hp : p.index = i) {y : Coord 3} (hy : y ∈ p.domain) :
      IsFree (A.axes i) y := hp ▸ (p.isRegularPoint hy).2
  -- the change between two frames
  have hF {p p' : Piece A O} (hp : p.index = i) (hpD : p.domain ⊆ D) (hp' : p'.index = i)
      (hpD' : p'.domain ⊆ D) {x y : Coord 3} (hx : x ∈ p.domain) (hy : y ∈ p'.domain)
      (hxy : A.chart i x = A.chart i y) {z : Circle} (hz : ∀ q,
        LiftsRotation q (c.bundle.transition i i x y) →
          g y * q * star (g x) * (g y * q * star (g x)) = axisQuat z) :
      χ (F p hp hpD) (p.chart x) = χ (F p' hp' hpD') (p'.chart y) + Additive.ofMul z := by
    have h1 : p.chart x = p'.chart y :=
      Subtype.ext (by rw [p.coe_chart hx, p'.coe_chart hy, hp, hp', hxy])
    obtain ⟨q, hq⟩ := exists_lifts (c.bundle.isRotation i i x y ⟨hDi (hpD hx), hfree hp hx⟩
      ⟨hDi (hpD' hy), hfree hp' hy⟩ hxy)
    rw [← squareChange_pieceFrame (hO := hO) (hu := hu) (hpar := hpar) (hflat := hflat)
      (p := p) (p' := p') (g := g) (fun x hx => hp ▸ hg x (hpD hx)) (fun x hx => hp ▸ ha x (hpD hx))
      (fun x hx => hp' ▸ hg x (hpD' hx)) (fun x hx => hp' ▸ ha x (hpD' hx)) hx hy
      (by rw [hp, hp', hxy]) (q := q) (by rw [hp, hp']; exact hq) (hz q hq), ← h1]
    exact hχ _ _ _ ⟨h1 ▸ mem_image_of_mem _ hy, mem_image_of_mem _ hx⟩
  have hX {p : Piece A O} (hp : p.index = i) (hpD : p.domain ⊆ D) {y : Coord 3}
      (hy : y ∈ p.domain) : X y = χ (F p hp hpD) (p.chart y) := by
    have h1 : y ∈ D ∧ IsFree (A.axes i) y := ⟨hpD hy, hfree hp hy⟩
    rw [show X y = _ from dif_pos h1, hF (hex y h1).choose_spec.1 (hex y h1).choose_spec.2.2 hp hpD
      (hex y h1).choose_spec.2.1 hy rfl (z := 1) fun q hq => ?_, ofMul_one, add_zero]
    have h2 := (unit_mul_star (hg y (hpD hy)).1).1
    have h3 : axisQuat 1 = 1 := by simp [axisQuat]
    rw [c.bundle.transition_self i y ⟨hDi (hpD hy), h1.2⟩] at hq
    rcases eq_or_neg_of_conj_eq hq.1 norm_one fun v =>
      (hq.2 v).symm.trans (FlatModel.liftsRotation_one.2 v) with e | e <;> simp [e, h2, h3]
  refine ⟨X, fun y hy hyf => ?_, fun y hy hyf => ?_⟩
  · have hsy : IsFree (A.axes i) (signAct s y) := (WebAtlas.isFree_signAct s).2 hyf
    obtain ⟨p, hp, hyp, hpD⟩ := hex y ⟨hy, hyf⟩
    obtain ⟨p', hp', hyp', hpD'⟩ := hex (signAct s y) ⟨hsD hy, hsy⟩
    rw [hX hp hpD hyp, hX hp' hpD' hyp']
    refine hF hp' hpD' hp hpD hyp' hyp ((A.chart_eq_iff i _ (hDi (hsD hy)) y (hDi hy)).2
      ⟨s, hs, (WebAtlas.signAct_self s y).symm⟩) fun q hq => ?_
    have h1 := hJ (signAct s y) (hsD hy) hsy q
    rw [WebAtlas.signAct_self] at h1
    rw [h1 hq, axisQuat_exp_pi]
  · obtain ⟨p, hp, hyp, hpD⟩ := hex y ⟨hy, hyf⟩
    refine ⟨p.domain, p.isOpen_domain, hyp, fun z hz => ⟨hpD hz, hfree hp hz⟩,
      fun y₁ h₁ y₂ h₂ x x' r hx hx' hr => ?_⟩
    have h3 {m : O} {z : Coord 3} (hz : z ∈ p.domain) (hm : (m : M) = A.chart i z) :
        m = p.chart z := Subtype.ext (by rw [p.coe_chart hz, hp, hm])
    rw [hX hp hpD h₁, hX hp hpD h₂, ← h3 h₁ hx, ← h3 h₂ hx']
    refine hΘ _ _ _ r fun t => ?_
    obtain ⟨z, hz, h4⟩ := hr t
    exact ⟨z, hz, (h3 hz h4.symm).symm⟩

end FurtherProofs.BifoldPart
