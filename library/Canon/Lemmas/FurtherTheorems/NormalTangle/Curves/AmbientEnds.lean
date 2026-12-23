/-
Ambient isotopies of families of framed curves with fixed ends.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Ambient
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.EndPositions
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Joins
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Ambient isotopies with fixed ends

A smooth family of framed tangles whose ends stand still is carried along by an isotopy of the space
that moves no point off the open cube.  It is the flow of a field of vectors `(W y, 1)` tangent to
the family such that `W` vanishes off the cube.  Next to a face of the cube the family is a graph
over the height and the time, and the derivative of the graph in time is such a field.

## Main results

* `FurtherTheorems.FramedCurves.IsFamily.exists_field_fixed`: the field.
* `FurtherTheorems.FramedCurves.IsFamily.exists_diffeomorph`: the isotopy.
-/

open Set Filter Topology HigherBord
open scoped ContDiff Manifold RealInnerProductSpace NNReal

noncomputable section

namespace FurtherTheorems.FramedCurves

variable {k : ℕ} {a b w : List Bool} {T : Set (EuclideanSpace ℝ (Fin (k + 2)) × ℝ)}
  {f : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}

/-- Near a point over which the curves are vertical and stand still there is a field of vectors
`(W y, 1)` that are tangent to a family, such that `W` vanishes where the curves stand still. -/
theorem IsFamily.exists_field_near (h : IsFamily a b T f) {p : Fin w.length → ℝ} {s : Set ℝ}
    (hs : ∀ u, Runs {x | (x, u) ∈ T} (fun x => f (x, u)) s w p)
    {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ} (hy : y ∈ T) (hys : y.1 height ∈ s) :
    ∃ U, IsOpen U ∧ y ∈ U ∧ ∃ W : EuclideanSpace ℝ (Fin (k + 2)) × ℝ →
      EuclideanSpace ℝ (Fin (k + 2)), ContDiffOn ℝ ∞ W U ∧
        ∀ z ∈ U, (z ∈ T → IsTangent T z (W z, 1)) ∧ (z.1 height ∈ s → W z = 0) := by
  obtain ⟨i₀, hi₀⟩ := (hs y.2 y.1 hys).1.1 hy
  obtain ⟨V, B, g, hV, hyV, hB, hyB, hg, hgy, hgB, hVg⟩ :=
    h.exists_graph hy ((hs y.2 y.1 hys).2 i₀ hi₀)
  let P : EuclideanSpace ℝ (Fin (k + 2)) × ℝ →L[ℝ] ℝ × ℝ :=
    ((EuclideanSpace.proj height).comp (ContinuousLinearMap.fst ℝ _ ℝ)).prod
      (ContinuousLinearMap.snd ℝ _ ℝ)
  have hP : ∀ z, P z = (z.1 height, z.2) := fun _ => rfl
  -- the sheet through the point does not leave its place
  let O : Set (EuclideanSpace ℝ (Fin (k + 2)) × ℝ) := {z | z.1 row ∉ range p \ {p i₀}}
  have hO : IsOpen O :=
    ((finite_range p).sdiff.isClosed.preimage (by fun_prop)).isOpen_compl
  have hB' : IsOpen (B ∩ g ⁻¹' O) := hg.continuousOn.isOpen_inter_preimage hB hO
  have hplace : ∀ b ∈ B ∩ g ⁻¹' O, b.1 ∈ s → g b = (place (p i₀) b.1, b.2) := fun b hb hbs => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hgB b hb.1).2
    have h1' : (g b).1 height = b.1 := h1
    have h2' : (g b).2 = b.2 := h2
    obtain ⟨i, hi⟩ := (hs (g b).2 (g b).1 (h1' ▸ hbs)).1.1 (hgB b hb.1).1.1
    have h3 : p i = p i₀ := by
      by_contra hne
      refine hb.2 ⟨⟨i, ?_⟩, hne ∘ fun h => ?_⟩
      · rw [hi, place_row]
      · rw [mem_singleton_iff, hi, place_row] at h
        exact h
    exact Prod.ext (by rw [hi, h3, h1']) h2'
  have hline : ∀ b ∈ B, HasDerivAt (fun t => g (b.1, b.2 + t)) (fderiv ℝ g b (0, 1)) 0 :=
    fun b hb => by
      have h1 : HasFDerivAt g (fderiv ℝ g b) (b.1, b.2 + 0) := by
        rw [add_zero]
        exact ((hg.contDiffAt (hB.mem_nhds hb)).differentiableAt (by simp)).hasFDerivAt
      exact h1.comp_hasDerivAt 0
        ((hasDerivAt_const (0 : ℝ) b.1).prodMk ((hasDerivAt_id (0 : ℝ)).const_add b.2))
  have hnear {A : Set (ℝ × ℝ)} (hA : IsOpen A) {b : ℝ × ℝ} (hb : b ∈ A) :
      ∀ᶠ t in 𝓝 (0 : ℝ), (b.1, b.2 + t) ∈ A :=
    (Continuous.continuousAt (by fun_prop)).eventually (hA.mem_nhds (by simpa))
  refine ⟨P ⁻¹' (B ∩ g ⁻¹' O) ∩ V, (hB'.preimage P.continuous).inter hV, ⟨⟨hyB, ?_⟩, hyV⟩,
    fun z => (fderiv ℝ g (P z) (0, 1)).1, ?_, fun z hz => ⟨fun hzT => ?_, fun hzs => ?_⟩⟩
  · have h1 : y.1 row = p i₀ := by rw [hi₀, place_row]
    simp [O, hP, hgy, h1]
  · exact (((hg.fderiv_of_isOpen hB (m := ∞) (by simp)).comp P.contDiff.contDiffOn
      fun z hz => hz.1.1).clm_apply contDiffOn_const).fst
  · have h1 : (fderiv ℝ g (P z) (0, 1)).2 = 1 := by
      have h2 := hasFDerivAt_snd.comp_hasDerivAt 0 (hline _ hz.1.1)
      refine h2.unique (((hasDerivAt_id (0 : ℝ)).const_add z.2).congr_of_eventuallyEq ?_)
      filter_upwards [hnear hB hz.1.1] with t ht
      exact congrArg Prod.snd (hgB _ ht).2
    rw [show (((fderiv ℝ g (P z) (0, 1)).1, 1) : EuclideanSpace ℝ (Fin (k + 2)) × ℝ) =
      fderiv ℝ g (P z) (0, 1) from Prod.ext rfl h1.symm]
    intro c' F' hF'
    refine hF'.fderiv_velocity_eq_zero (hline _ hz.1.1) ?_ ?_
    · simpa [hP] using (hVg z ⟨hzT, hz.2⟩).2
    · filter_upwards [hnear hB hz.1.1] with t ht
      exact (hgB _ ht).1.1
  · have h2 := hasFDerivAt_fst.comp_hasDerivAt 0 (hline _ hz.1.1)
    refine h2.unique ((hasDerivAt_const (0 : ℝ)
      (place (p i₀) (z.1 height))).congr_of_eventuallyEq ?_)
    filter_upwards [hnear hB' hz.1] with t ht
    exact congrArg Prod.fst (hplace _ ht hzs)

/-- A family whose ends stand still has a field of tangent vectors `(W y, 1)` such that `W` vanishes
off the open cube. -/
theorem IsFamily.exists_field_fixed (h : IsFamily a b T f) {q : Fin a.length → ℝ}
    {r : Fin b.length → ℝ} (hq : ∀ u, Runs {x | (x, u) ∈ T} (fun x => f (x, u)) (Iic 0) a q)
    (hr : ∀ u, Runs {x | (x, u) ∈ T} (fun x => f (x, u)) (Ici 1) b r) :
    ∃ W : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → EuclideanSpace ℝ (Fin (k + 2)), ContDiff ℝ ∞ W ∧
      ∀ y, (y ∈ T → IsTangent T y (W y, 1)) ∧ ((∃ i, y.1 i ∉ Ioo (0 : ℝ) 1) → W y = 0) := by
  obtain ⟨W₀, hW₀, hW₀T⟩ := exists_tangent_field h.isClosed h.framed
  have hside : IsOpen {z : EuclideanSpace ℝ (Fin (k + 2)) × ℝ |
      ∀ i : Fin (k + 1), z.1 i.castSucc ∈ Ioo (0 : ℝ) 1} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (by fun_prop)
  have hheight {O : Set ℝ} (hO : IsOpen O) :
      IsOpen {z : EuclideanSpace ℝ (Fin (k + 2)) × ℝ | z.1 height ∈ O} :=
    hO.preimage (by fun_prop)
  have hout {z : EuclideanSpace ℝ (Fin (k + 2)) × ℝ}
      (hz : ∀ i : Fin (k + 1), z.1 i.castSucc ∈ Ioo (0 : ℝ) 1) (h1 : ∃ i, z.1 i ∉ Ioo (0 : ℝ) 1) :
      z.1 height ∉ Ioo (0 : ℝ) 1 := by
    obtain ⟨i, hi⟩ := h1
    induction i using Fin.lastCases with
    | last => exact hi
    | cast i => exact absurd (hz i) hi
  -- the allowed values
  let t : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → Set (EuclideanSpace ℝ (Fin (k + 2))) := fun y =>
    {w | (y ∈ T → IsTangent T y (w, 1)) ∧ ((∃ i, y.1 i ∉ Ioo (0 : ℝ) 1) → w = 0)}
  have hconv : ∀ y, Convex ℝ (t y) := fun y w₁ h₁ w₂ h₂ c d _ _ hcd => by
    refine ⟨fun hy n F hF => ?_, fun hi => by rw [h₁.2 hi, h₂.2 hi]; simp⟩
    have h3 : ((c • w₁ + d • w₂, 1) : EuclideanSpace ℝ (Fin (k + 2)) × ℝ) =
        c • (w₁, 1) + d • (w₂, 1) := by simp [hcd]
    rw [h3, map_add, map_smul, map_smul, h₁.1 hy n F hF, h₂.1 hy n F hF]
    simp
  have key {w : List Bool} {p : Fin w.length → ℝ} {s : Set ℝ}
      (hs : ∀ u, Runs {x | (x, u) ∈ T} (fun x => f (x, u)) s w p) {O : Set ℝ} (hO : IsOpen O)
      (hOs : O \ Ioo 0 1 ⊆ s) {y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ} (hy : y ∈ T)
      (hys : y.1 height ∈ s) (hyO : y.1 height ∈ O) :
      ∃ U ∈ 𝓝 y, ∃ g : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → EuclideanSpace ℝ (Fin (k + 2)),
        ContDiffOn ℝ ∞ g U ∧ ∀ z ∈ U, g z ∈ t z := by
    obtain ⟨U, hU, hyU, W, hW, hWU⟩ := h.exists_field_near hs hy hys
    refine ⟨_, ((hU.inter (hside.inter (hheight hO))).mem_nhds ⟨hyU, h.mem_Ioo y hy, hyO⟩), W,
      hW.mono inter_subset_left, fun z hz => ⟨(hWU z hz.1).1, fun hi => ?_⟩⟩
    exact (hWU z hz.1).2 (hOs ⟨hz.2.2, hout hz.2.1 hi⟩)
  have hloc : ∀ y, ∃ U ∈ 𝓝 y, ∃ g : EuclideanSpace ℝ (Fin (k + 2)) × ℝ →
      EuclideanSpace ℝ (Fin (k + 2)), ContDiffOn ℝ ∞ g U ∧ ∀ z ∈ U, g z ∈ t z := fun y => by
    by_cases hy : y ∈ T
    · rcases le_or_gt (y.1 height) 0 with h0 | h0
      · exact key hq isOpen_Iio (fun x hx => not_lt.1 fun h => hx.2 ⟨h, hx.1⟩) hy h0
          (h0.trans_lt one_pos)
      · rcases le_or_gt 1 (y.1 height) with h1 | h1
        · exact key hr isOpen_Ioi (fun x hx => not_lt.1 fun h => hx.2 ⟨hx.1, h⟩) hy h1 h0
        · refine ⟨_, (hside.inter (hheight isOpen_Ioo)).mem_nhds ⟨h.mem_Ioo y hy, h0, h1⟩, W₀,
            hW₀.contDiffOn, fun z hz => ⟨fun hzT => hW₀T z hzT, fun hi => ?_⟩⟩
          exact absurd hz.2 (hout hz.1 hi)
    · exact ⟨_, h.isClosed.isOpen_compl.mem_nhds hy, 0, contDiffOn_const, fun z hz =>
        ⟨fun hzT => absurd hzT hz, fun _ => rfl⟩⟩
  obtain ⟨W, hW⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞))
    (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (k + 2)) × ℝ)) hconv fun y => by
      obtain ⟨U, hU, g, hg, hgt⟩ := hloc y
      exact ⟨U, hU, g, contMDiffOn_iff_contDiffOn.2 hg, hgt⟩
  exact ⟨W, W.contMDiff.contDiff, hW⟩

/-- **Ambient isotopies with fixed ends.**  The curves of a family whose ends stand still are
carried along by diffeomorphisms of the space that move no point off the open cube. -/
theorem IsFamily.exists_diffeomorph (h : IsFamily a b T f) {q : Fin a.length → ℝ}
    {r : Fin b.length → ℝ} (hq : ∀ u, Runs {x | (x, u) ∈ T} (fun x => f (x, u)) (Iic 0) a q)
    (hr : ∀ u, Runs {x | (x, u) ∈ T} (fun x => f (x, u)) (Ici 1) b r) :
    ∃ ψ : ℝ → EuclideanSpace ℝ (Fin (k + 2)) ≃ₘ[ℝ] EuclideanSpace ℝ (Fin (k + 2)),
      ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin (k + 2)) => ψ p.1 p.2) ∧ (∀ x, ψ 0 x = x) ∧
      (∀ u x i, x i ∉ Ioo (0 : ℝ) 1 → ψ u x = x) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, (ψ u x, u) ∈ T ↔ (x, 0) ∈ T := by
  obtain ⟨W, hW, hWT⟩ := h.exists_field_fixed hq hr
  let R : ℝ := √(∑ _i : Fin (k + 2), (1 : ℝ) ^ 2) + 2
  have hR : ∀ y : EuclideanSpace ℝ (Fin (k + 2)) × ℝ, (∀ i, y.1 i ∈ Ioo (0 : ℝ) 1) →
      y.2 ∈ Ioo (-1 : ℝ) 2 → ‖y‖ ≤ R := fun y h1 h2 => by
    refine max_le ?_ (le_add_of_nonneg_of_le (Real.sqrt_nonneg _)
      (abs_le.2 ⟨by linarith [h2.1], h2.2.le⟩))
    rw [EuclideanSpace.norm_eq]
    refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)).trans
      (le_add_of_nonneg_right (by norm_num))
    exact pow_le_pow_left₀ (norm_nonneg _) (abs_le.2 ⟨by linarith [(h1 i).1], (h1 i).2.le⟩) 2
  let β : ContDiffBump (0 : EuclideanSpace ℝ (Fin (k + 2)) × ℝ) :=
    ⟨R, R + 1, by positivity, by linarith⟩
  have hW₁ : ContDiff ℝ ∞ fun y => β y • W y := β.contDiff.smul hW
  have hW₁s : HasCompactSupport fun y => β y • W y := β.hasCompactSupport.smul_right
  obtain ⟨K, hK⟩ := hW₁.lipschitzWith_of_hasCompactSupport hW₁s (by simp)
  obtain ⟨C, hC⟩ := hW₁s.exists_bound_of_continuous hW₁.continuous
  obtain ⟨Θ, Ξ, hΘ, hΞ, h0, hΞΘ, hΘΞ, hΘT, hΘd⟩ := exists_isotopy_of_tangent h.isClosed
    (fun y hy => by
      obtain ⟨c, F, -, hF, -⟩ := (h.framed y hy).exists_localEquation
      exact ⟨c, F, hF⟩) hW₁ hK (fun y => (hC y).trans (Real.le_coe_toNNReal C))
    fun y hy hy2 => by
      by_cases hi : ∃ i, y.1 i ∉ Ioo (0 : ℝ) 1
      · simpa [(hWT y).2 hi] using (hWT y).1 hy
      · rw [β.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (hR y (not_exists_not.1 hi) hy2)),
          one_smul]
        exact (hWT y).1 hy
  refine ⟨fun u => ⟨⟨Θ u, Ξ u, hΞΘ u, hΘΞ u⟩, ?_, ?_⟩, hΘ, h0, fun u x i hx => ?_, hΘT⟩
  · exact (hΘ.comp (contDiff_const.prodMk contDiff_id)).contMDiff
  · exact (hΞ.comp (contDiff_const.prodMk contDiff_id)).contMDiff
  · refine congrFun (ODE_solution_unique_univ (v := fun u z => β (z, u) • W (z, u))
      (s := fun _ => univ) (f := fun u => Θ u x) (g := fun _ => x) (t₀ := 0)
      (fun u => (hK.comp (LipschitzWith.prodMk_right u)).lipschitzOnWith)
      (fun u => ⟨hΘd u x, trivial⟩) (fun u => ⟨?_, trivial⟩) (h0 x)) u
    rw [(hWT (x, u)).2 ⟨i, hx⟩, smul_zero]
    exact hasDerivAt_const u x

end FurtherTheorems.FramedCurves
