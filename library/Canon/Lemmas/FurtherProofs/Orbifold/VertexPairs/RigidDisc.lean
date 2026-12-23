/-
Flat connections over the product of a disc and two-spheres with three cone points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.PlaneMap
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.RigidFamily
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.RigidTubes

/-!
# Discs of vertices

Let a surface consist of two-spheres with three cone points.  Over its product with the unit disc
flat connections are rigid, if the fibres are twisted at the singular points.

## Main result

* `FurtherProofs.WebHomology.Turnover.isLocallyRigidOver_univ`
-/

open scoped Manifold
open Set Function

noncomputable section

namespace FurtherProofs.WebHomology.Turnover

open Orbifold Orbifold.OrbifoldSpace

/-- The holomorphic map from the right half plane onto the unit disc. -/
private def cayley (w : ℂ) : ℂ := (w - 1) / (w + 1)

private theorem add_one_ne_zero {w : ℂ} (hw : 0 < w.re) : w + 1 ≠ 0 := fun h => by
  have h1 := congrArg Complex.re h
  simp at h1
  linarith

private theorem norm_cayley_lt {w : ℂ} (hw : 0 < w.re) : ‖cayley w‖ < 1 := by
  rw [cayley, norm_div, div_lt_one (norm_pos_iff.2 (add_one_ne_zero hw)),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
  simp
  nlinarith

private theorem exists_cayley_eq {z : ℂ} (hz : ‖z‖ < 1) : ∃ w : ℂ, 0 < w.re ∧ cayley w = z := by
  have h1 : 1 - z ≠ 0 := fun h => by
    rw [← sub_eq_zero.1 h, norm_one] at hz
    exact hz.false
  refine ⟨(1 + z) / (1 - z), ?_, ?_⟩
  · have h2 : z.re * z.re + z.im * z.im < 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      exact pow_lt_one₀ (norm_nonneg _) hz two_ne_zero
    rw [Complex.div_re, ← add_div]
    refine div_pos ?_ (Complex.normSq_pos.2 h1)
    simp
    nlinarith
  · rw [cayley]
    field_simp
    ring

private theorem hasDerivAt_cayley {w : ℂ} (hw : w + 1 ≠ 0) :
    HasDerivAt cayley (2 / (w + 1) ^ 2) w :=
  (((hasDerivAt_id w).sub_const 1).div ((hasDerivAt_id w).add_const 1) hw).congr_deriv <| by
    show (1 * (w + 1) - (w - 1) * 1) / (w + 1) ^ 2 = _
    ring

/-- The product of the plane and an orbifold contains its product with the disc. -/
private theorem exists_disc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [Nonempty X] {n : ℕ}
    (T : MetricFrame I X n) : ∃ c : OpenPartialHomeomorph (ℝ × ℝ × X) (ℝ × ℝ × X),
      c.source = {p | 0 < p.2.1} ∧ (∀ p, c p = planeMap cayley p) ∧
        T.cylinder.cylinder.IsPositive T.cylinder.cylinder c := by
  obtain ⟨c, hc, hc', h1⟩ := MetricBundle.exists_agreesAlong_of_agreesAt
    (F := (MetricBundle.trivial T ℝ).cylinder.cylinder)
    (F' := (MetricBundle.trivial T ℝ).cylinder.cylinder) (f := planeMap cayley)
    (U := {p : ℝ × ℝ × X | 0 < p.2.1}) (isOpen_lt continuous_const continuous_snd.fst)
    (fun p hp p' hp' h => by
      have h2 : cayley (toPlane p) = cayley (toPlane p') := congrArg toPlane h
      have h3 := (div_eq_div_iff (add_one_ne_zero (w := toPlane p) hp)
        (add_one_ne_zero (w := toPlane p') hp')).1 h2
      have h4 : toPlane p = toPlane p' := by linear_combination h3 / 2
      exact Prod.ext (congrArg Complex.im h4) (Prod.ext (congrArg Complex.re h4)
        (congrArg (fun p => p.2.2) h)))
    fun p hp => by
      have h2 : toPlane p + 1 ≠ 0 := add_one_ne_zero hp
      refine MetricBundle.agreesAt_planeMap_of_analyticAt _
        ((analyticAt_id.sub analyticAt_const).div (analyticAt_id.add analyticAt_const) h2) ?_
      rw [(hasDerivAt_cayley h2).deriv]
      exact div_ne_zero two_ne_zero (pow_ne_zero 2 h2)
  exact ⟨c, hc, hc', h1.isPositive⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {S : Type*}
  [TopologicalSpace S] [OrbifoldSpace J S] {TS : MetricFrame J S 2}

/-- **Flat connections are rigid** over the product of the disc and a surface which consists of
two-spheres with three cone points, if the fibres are twisted at the singular points. -/
theorem isLocallyRigidOver_univ {a : OpenPartialHomeomorph M (ℝ × ℝ × S)} (ha : a.source = univ)
    (ha' : a.target = {p | ‖toPlane p‖ < 1}) (haT : T.IsPositive TS.cylinder.cylinder a)
    {μ : Type*} {T₀ : MetricFrame (𝓡 2) Turnover 2} {q : μ → OpenPartialHomeomorph Turnover S}
    (hq : ∀ m, (q m).source = univ) (hd : Pairwise (Disjoint on fun m => (q m).target))
    (hc : ⋃ m, (q m).target = univ) (hqT : ∀ m, T₀.IsPositive TS (q m))
    (hF : ∀ x, (lift (a x).2.2 : Cover J S) ∉ regular → F.toMetricBundle.IsTwistedAt x) :
    F.IsLocallyRigidOver univ := by
  have : Nonempty Turnover := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨c, hcs, hcf, hcT⟩ := exists_disc T₀
  have h0 (t : ℝ) (_ : t ∈ (OpenPartialHomeomorph.refl ℝ).source) :
      0 < deriv (OpenPartialHomeomorph.refl ℝ) t := by
    show 0 < deriv id t
    simp
  let k (m) := (c.trans ((OpenPartialHomeomorph.refl ℝ).prod
    ((OpenPartialHomeomorph.refl ℝ).prod (q m)))).trans a.symm
  have hk (m) {p : ℝ × ℝ × Turnover} (hp : 0 < p.2.1) : p ∈ (k m).source ∧
      a (k m p) = ((cayley (toPlane p)).im, (cayley (toPlane p)).re, q m p.2.2) := by
    have h1 : ((cayley (toPlane p)).im, (cayley (toPlane p)).re, q m p.2.2) ∈ a.target :=
      ha' ▸ norm_cayley_lt hp
    have h2 : c p = ((cayley (toPlane p)).im, (cayley (toPlane p)).re, p.2.2) := hcf p
    refine ⟨⟨⟨hcs.superset hp, mem_univ _, mem_univ _, hq m ▸ mem_univ _⟩, ?_⟩, ?_⟩
    · show ((c p).1, (c p).2.1, q m (c p).2.2) ∈ a.target
      rwa [h2]
    · show a (a.symm ((c p).1, (c p).2.1, q m (c p).2.2)) = _
      rw [h2, a.right_inv h1]
  have h1 (m) : F.IsRigidOver (k m '' (range id ×ˢ range Real.exp ×ˢ univ)) := by
    have h2 (p : ℝ × ℝ × Turnover) (hp : p ∈ range id ×ˢ range Real.exp ×ˢ univ) : 0 < p.2.1 := by
      obtain ⟨s, hs⟩ := hp.2.1
      exact hs ▸ Real.exp_pos s
    refine isRigidOver_image contDiff_id (fun t => by simp) Real.contDiff_exp
      (fun t => by simpa using Real.exp_pos t) (fun p hp => (hk m (h2 p hp)).1)
      ((hcT.trans (((hqT m).prod contDiff_id.contDiffOn contDiff_id.contDiffOn h0).prod
        contDiff_id.contDiffOn contDiff_id.contDiffOn h0)).trans haT.symm) fun p hp hp' => ?_
    refine hF _ ?_
    rw [(hk m (h2 p hp)).2]
    exact fun h => hp' (((hqT m).lift_mem_regular_iff (hq m ▸ mem_univ _)).1 h)
  have h3 {m x} (hx : x ∈ k m '' (range id ×ˢ range Real.exp ×ˢ univ)) :
      (a x).2.2 ∈ (q m).target := by
    obtain ⟨p, ⟨-, ⟨s, hs⟩, -⟩, rfl⟩ := hx
    rw [(hk m (hs ▸ Real.exp_pos s)).2]
    exact (q m).map_source (hq m ▸ mem_univ _)
  have h4 : ⋃ m, k m '' (range id ×ˢ range Real.exp ×ˢ univ) = univ := eq_univ_of_forall fun x => by
    have h5 : a x ∈ a.target := a.map_source (ha ▸ mem_univ x)
    obtain ⟨w, hw, hwx⟩ := exists_cayley_eq (z := toPlane (a x)) (by rwa [ha'] at h5)
    obtain ⟨m, hm⟩ := mem_iUnion.1 (hc ▸ mem_univ (a x).2.2)
    refine mem_iUnion.2 ⟨m, (w.im, w.re, (q m).symm (a x).2.2), ⟨⟨w.im, rfl⟩, ⟨Real.log w.re,
      Real.exp_log hw⟩, mem_univ _⟩, ?_⟩
    refine a.injOn (ha ▸ mem_univ _) (ha ▸ mem_univ _) ((hk m hw).2.trans ?_)
    have h6 : cayley (toPlane (w.im, w.re, (q m).symm (a x).2.2)) = toPlane (a x) := hwx
    rw [h6, (q m).right_inv hm]
    rfl
  exact h4 ▸ .iUnion (fun m => (h1 m).isLocallyRigidOver) fun m n hmn =>
    disjoint_left.2 fun x hx hx' => disjoint_left.1 (hd hmn) (h3 hx) (h3 hx')

end FurtherProofs.WebHomology.Turnover
