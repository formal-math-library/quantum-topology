/-
A flat disk is moved to another height along vertical strands.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.DrawnLevels
import Canon.Lemmas.Kirby.EmbeddedTangle.DrawnStack
import Canon.Lemmas.Kirby.EmbeddedTangle.HalfPlanes
import Canon.Lemmas.Kirby.EmbeddedTangle.RegularLevels
import Canon.Lemmas.Kirby.EmbeddedTangle.VerticalStrands
import Canon.Lemmas.Manifold.SupportedFamilyFibre
import Canon.Lemmas.Manifold.SupportedHomogeneity

/-!
# Flat disks at other heights

Near a level at which a framed tangle is vertical and flat, it consists of vertical strands with the
framing of the plane of the diagram.  A flat disk is moved along these strands to another height, by
an isotopy that carries the tangle to itself.

## Main results

* `Kirby.exists_levelStrands`: the strands near a level.
* `Kirby.exists_isSupportedFamily_column`: the isotopy.
-/

open Filter Function Manifold Metric Set TangleB Topology
open RibbonGraphB (discCoords)
open scoped ContDiff

noncomputable section

namespace Kirby

variable {a c : ℕ} {T : FramedTangleB a c} {ζ : ℝ}

/-- **The strands near a level** at which a framed tangle is vertical and flat.  The list `L` gives
their places, with `true` for a strand that runs downwards. -/
theorem exists_levelStrands (hζ : ζ ∈ Ioo 0 T.height) (hv : T.toTangleB.IsVerticalAt ζ)
    (hf : T.IsFlatAt ζ) : ∃ L : List (ℝ × Bool), L.Pairwise (fun p q => p.1 < q.1) ∧
      (∀ p ∈ L, 0 < p.1 ∧ p.1 < T.width) ∧ ∃ δ > 0, Icc (ζ - δ) (ζ + δ) ⊆ Ioo 0 T.height ∧
        ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), q.1.2.2 ∈ Icc (ζ - δ) (ζ + δ) →
          (q ∈ T.orientedCarrier ↔ ∃ p ∈ L, q.1.1 = p.1 ∧ q.1.2.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2.1 = 0 ∧
            if p.2 then q.2.2.2 < 0 else 0 < q.2.2.2) ∧ (q ∈ T.framing → q.2 = (0, -1, 0)) := by
  obtain ⟨δ, hδ, h1, h2, h3⟩ := exists_forall_isVerticalAt hv hf
  obtain ⟨ε, hε, h4⟩ := exists_between (lt_min hδ (lt_min hζ.1 (sub_pos.2 hζ.2)))
  obtain ⟨hεδ, hε0, hε1⟩ : ε < δ ∧ ε < ζ ∧ ε < T.height - ζ := by simpa using h4
  have hd : ∀ z ∈ Icc (ζ - ε) (ζ + ε), |z - ζ| < δ := fun z hz =>
    (abs_sub_le_iff.2 ⟨by linarith [hz.2], by linarith [hz.1]⟩).trans_lt hεδ
  obtain ⟨hv₀, hf₀⟩ := h1 (ζ - ε) (hd _ ⟨le_rfl, by linarith⟩)
  obtain ⟨hv₁, hf₁⟩ := h1 (ζ + ε) (hd _ ⟨by linarith, le_rfl⟩)
  obtain ⟨a', c', S, hS⟩ := FramedTangleB.exists_isSlabOf (by linarith) (by linarith) (by linarith)
    hv₀ hv₁ hf₀ hf₁
  have hrow : ∀ j ∈ S.jets, j.1.2.1 = 0 ∧ j.2.1 = 0 ∧ j.2.2.1 = 0 := fun j hj =>
    hS.forall_mem_orientedCarrier (fun q hq hz => h2 q hq (hd _ hz)) j
      (S.jets_subset_orientedCarrier hj)
  obtain rfl := eq_zero_of_forall_jets hrow
  obtain ⟨L, hL, hLw, hLc⟩ := exists_orientedCarrier_eq_strandRays hrow
  refine ⟨L, hL, hS.1 ▸ hLw, ε, hε, fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩,
    fun q hq => ⟨?_, fun h => h3 q h (hd _ hq)⟩⟩
  have h4 : q ∈ T.orientedCarrier ↔ (q.1 - (0, 0, ζ - ε), q.2) ∈ S.orientedCarrier := by
    rw [hS.2.2.1, sub_add_cancel]
    refine (and_iff_left ?_).symm
    exact ⟨by simpa using hq.1, by simpa [add_comm ε] using hq.2⟩
  rw [h4, hLc]
  refine exists_congr fun p => and_congr_right fun _ => ?_
  have h5 : q.1.2.2 - (ζ - ε) ∈ Icc 0 S.height := by
    rw [hS.2.1]
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, h5, true_and]

/-- The half planes of vertical strands with the framing of the plane of the diagram. -/
theorem mem_halfPlanes_iff_of_strands {L : List (ℝ × Bool)} {p : ℝ × ℝ × ℝ}
    (ho : ∀ v, (p, v) ∈ T.orientedCarrier ↔ ∃ s ∈ L, p.1 = s.1 ∧ p.2.1 = 0 ∧ v.1 = 0 ∧ v.2.1 = 0 ∧
      if s.2 then v.2.2 < 0 else 0 < v.2.2) (hf : ∀ ν, (p, ν) ∈ T.framing → ν = (0, -1, 0))
    {w : ℝ × ℝ × ℝ} : (p, w) ∈ halfPlanes T ↔
      (∃ s ∈ L, p.1 = s.1) ∧ p.2.1 = 0 ∧ w.1 = 0 ∧ w.2.1 < 0 := by
  constructor
  · rintro ⟨ν, v, hν, hv, s, r, hs, rfl⟩
    obtain rfl := hf ν hν
    obtain ⟨q, hq, h1, h2, h3, h4, -⟩ := (ho v).1 hv
    exact ⟨⟨q, hq, h1⟩, h2, by simp [h3], by simpa [h4] using hs⟩
  · rintro ⟨⟨⟨x, b⟩, hq, h1⟩, h2, h3, h4⟩
    have hv : (p, ((0 : ℝ), (0 : ℝ), if b then (-1 : ℝ) else 1)) ∈ T.orientedCarrier :=
      (ho _).2 ⟨_, hq, h1, h2, rfl, rfl, by cases b <;> simp⟩
    obtain ⟨ν, hν⟩ : ∃ ν, (p, ν) ∈ T.framing := by
      have hp : p ∈ T.carrier := T.image_fst_orientedCarrier.subset ⟨_, hv, rfl⟩
      rcases hp with hp | hp
      · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
        exact ⟨_, Or.inl ⟨i, t, ht, rfl⟩⟩
      · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
        exact ⟨_, Or.inr ⟨j, t, rfl⟩⟩
    obtain rfl := hf ν hν
    refine ⟨_, _, hν, hv, -w.2.1, w.2.2 * if b then (-1 : ℝ) else 1, neg_pos.2 h4, ?_⟩
    ext <;> cases b <;> simp [h3]

/-- **A flat set is moved to another height** along vertical strands with the framing of the plane
of the diagram, by an isotopy that carries the tangle to itself. -/
theorem exists_isSupportedFamily_column {L : List (ℝ × Bool)} {I : Set ℝ} (hI : IsOpen I)
    (hI' : IsPreconnected I) (ho : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), q.1.2.2 ∈ I →
      (q ∈ T.orientedCarrier ↔ ∃ p ∈ L, q.1.1 = p.1 ∧ q.1.2.1 = 0 ∧ q.2.1 = 0 ∧ q.2.2.1 = 0 ∧
        if p.2 then q.2.2.2 < 0 else 0 < q.2.2.2) ∧ (q ∈ T.framing → q.2 = (0, -1, 0)))
    {z z' : ℝ} (hz : z ∈ I) (hz' : z' ∈ I) {D U : Set ℂ} (hD : IsCompact D) (hU : IsOpen U)
    (hDU : D ⊆ U) :
    ∃ W, IsSupportedFamily (discCoords '' (I ×ˢ U)) W ∧
      pushPair (W 1) '' halfPlanes T = halfPlanes T ∧
        ∀ u ∈ D, W 1 (discCoords (z, u)) = discCoords (z', u) := by
  obtain ⟨τ, hτ, hτz⟩ := exists_isSupportedFamily_apply_eq hI hI' hz hz'
  obtain ⟨ρ, hρ, -, hρ1, C, hC, hCU, hρ0⟩ := exists_contDiff_eq_one_near hD hU hDU
  have hW := isSupportedFamily_conj discCoords (hτ.fibre_fst hρ hC hCU hρ0)
  set W : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t x => discCoords
    ((fun (p : ℝ × ℂ) => (τ (t * ρ p.2) p.1, p.2)) (discCoords.symm x)) with hWdef
  have hWd : Differentiable ℝ (W 1) := (hW.contDiff 1).differentiable (by simp)
  have h1 : ∀ p, (W 1 p).1 = p.1 ∧ (W 1 p).2.1 = p.2.1 := fun p => ⟨rfl, rfl⟩
  have hy : ∀ p, HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))) p := fun p =>
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
  have h2 : ∀ p v, (fderiv ℝ (W 1) p v).1 = v.1 ∧ (fderiv ℝ (W 1) p v).2.1 = v.2.1 := fun p v => by
    have h3 := (hWd p).hasFDerivAt
    exact ⟨congrArg (· v) ((hasFDerivAt_fst.comp p h3).unique hasFDerivAt_fst),
      congrArg (· v) (((hy _).comp p h3).unique (hy p))⟩
  have key : ∀ q, pushPair (W 1) q ∈ halfPlanes T ↔ q ∈ halfPlanes T := fun q => by
    by_cases hq : q.1.2.2 ∈ I
    · have hq' : (W 1 q.1).2.2 ∈ I := (hτ.mem_iff _ _).2 hq
      rw [pushPair, mem_halfPlanes_iff_of_strands (fun v => (ho (_, v) hq').1)
        fun ν => (ho (_, ν) hq').2, ← Prod.mk.eta (p := q), mem_halfPlanes_iff_of_strands
          (fun v => (ho (_, v) hq).1) fun ν => (ho (_, ν) hq).2, (h1 _).1, (h1 _).2, (h2 _ _).1,
        (h2 _ _).2]
    · have h3 : W 1 =ᶠ[𝓝 q.1] id := hW.eventually_eq 1 fun h => hq (by
        obtain ⟨x, hx, e⟩ := h
        rw [← e]
        exact hx.1)
      rw [pushPair, h3.self_of_nhds, h3.fderiv_eq, fderiv_id]
      rfl
  refine ⟨W, hW, ?_, fun u hu => ?_⟩
  · refine Subset.antisymm (image_subset_iff.2 fun q hq => (key q).2 hq) fun q hq => ?_
    obtain ⟨p, hp⟩ := (hW.bijective 1).2 q.1
    obtain ⟨v, hv⟩ := (hW.bijective_fderiv 1 p).2 q.2
    have e : pushPair (W 1) (p, v) = q := Prod.ext hp hv
    exact ⟨(p, v), (key _).1 (e ▸ hq), e⟩
  · simp only [hWdef, ContinuousLinearEquiv.symm_apply_apply, one_mul, hρ1.self_of_nhdsSet u hu,
      hτz]

end Kirby

end
