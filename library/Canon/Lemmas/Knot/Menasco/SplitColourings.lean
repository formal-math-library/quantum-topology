/-
A split link has a diagram with many Fox colourings.
-/
import Canon.Diagram.FoxColouring
import Canon.Knot.SplitLink
import Canon.Lemmas.Diagram.ExistsRegular
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.LinkUnion
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Fox colourings of split links

When a round ball separates the components of a link into two groups, the group in the ball can be
shrunk and pushed along a straight line that misses the other group until a vertical plane
separates the two.  A regular projection nearly along the vertical direction then shows the two
groups apart, and the colourings that are constant on each group are `p²` Fox colourings modulo
`p`.

## Main results

* `Diagram.PD.IsMarking.sq_le_numFoxColourings_of_separated`: a separated diagram has at least
  `p²` Fox colourings;
* `Knot.Link.IsSplitLink.exists_sq_le_numFoxColourings`: a split link has such a diagram.
-/

open scoped Manifold ContDiff
open Set Metric

namespace Knot

namespace Link

variable {n : ℕ}

/-- A line through a point off some of the components of a link misses them, for a suitable
direction that is not perpendicular to the first axis. -/
theorem exists_line_missing (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (S : Set (Fin n))
    (p : EuclideanSpace ℝ (Fin 3)) (hp : ∀ i ∉ S, ∀ t, L i t ≠ p) :
    ∃ v : EuclideanSpace ℝ (Fin 3), v 0 ≠ 0 ∧ ∀ a : ℝ, ∀ i ∉ S, ∀ t, L i t ≠ p + a • v := by
  let cone : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun i q => q.1 • (L i q.2 - p)
  have hdim : dimH (⋃ i, range (cone i)) < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [dimH_iUnion, finrank_euclideanSpace_fin]
    refine lt_of_le_of_lt (b := ((2 : ℕ) : ENNReal)) (iSup_le fun i => ?_) (by norm_num)
    have h : ContDiff ℝ 1 (cone i) :=
      contDiff_fst.smul ((((L.contDiff i).of_le (by simp)).comp contDiff_snd).sub contDiff_const)
    simpa using h.dimH_range_le
  obtain ⟨v, hv, hv'⟩ := (dense_compl_of_dimH_lt_finrank hdim).inter_open_nonempty
    {v | v 0 ≠ 0} (isOpen_ne_fun (by fun_prop) continuous_const)
    ⟨EuclideanSpace.single 0 1, by simp⟩
  refine ⟨v, hv, fun a i hi t h => hv' (mem_iUnion.2 ⟨i, (a⁻¹, t), ?_⟩)⟩
  have ha : a ≠ 0 := fun ha => hp i hi t (by simpa [ha] using h)
  simp [cone, h, smul_smul, ha]

/-- The components in a set `S` are moved by homotheties about a point followed by translations
in one direction; this is an isotopy as long as they stay off the other components. -/
theorem exists_isotopicB_move (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (S : Set (Fin n))
    (p v : EuclideanSpace ℝ (Fin 3)) (f g : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hf0 : f 0 = 0) (hg0 : g 0 = 1) (hpos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < g u)
    (havoid : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i ∈ S, ∀ j ∉ S, ∀ s t,
      p + f u • v + g u • (L i s - p) ≠ L j t) :
    ∃ L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, L.IsotopicB L' ∧
      (∀ i ∈ S, ∀ t, L' i t = p + f 1 • v + g 1 • (L i t - p)) ∧
        ∀ i ∉ S, ∀ t, L' i t = L i t := by
  classical
  let Γ : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 3) := fun u i t =>
    if i ∈ S then p + f u • v + g u • (L i t - p) else L i t
  have hin : ∀ {u i t}, i ∈ S → Γ u i t = p + f u • v + g u • (L i t - p) := fun h => if_pos h
  have hout : ∀ {u i t}, i ∉ S → Γ u i t = L i t := fun h => if_neg h
  have hsmooth : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Γ q.1 i q.2 := by
    intro i
    by_cases hi : i ∈ S
    · simp only [hin hi]
      exact (contDiff_const.add ((hf.comp contDiff_fst).smul contDiff_const)).add
        ((hg.comp contDiff_fst).smul (((L.contDiff i).comp contDiff_snd).sub contDiff_const))
    · simp only [hout hi]
      exact (L.contDiff i).comp contDiff_snd
  have hper : ∀ u i, Function.Periodic (Γ u i) (2 * Real.pi) := fun u i t => by
    simp only [Γ, L.periodic i t]
  have hderiv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, deriv (Γ u i) t ≠ 0 := by
    intro u hu i t
    by_cases hi : i ∈ S
    · have hd : HasDerivAt (L i) (deriv (L i) t) t :=
        (((L.contDiff i).differentiable (by simp)) t).hasDerivAt
      have h : HasDerivAt (Γ u i) (g u • deriv (L i) t) t := by
        rw [show Γ u i = fun t => p + f u • v + g u • (L i t - p) from funext fun t => hin hi]
        exact ((hd.sub_const p).const_smul (g u)).const_add (p + f u • v)
      rw [h.deriv]
      exact smul_ne_zero (hpos u hu).ne' (L.deriv_ne_zero i t)
    · rw [show Γ u i = L i from funext fun t => hout hi]
      exact L.deriv_ne_zero i t
  have hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, Γ u i s = Γ u j t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro u hu i j s t h
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · rw [hin hi, hin hj] at h
      exact L.injective (sub_left_inj.1
        (smul_right_injective _ (hpos u hu).ne' (add_left_cancel h)))
    · rw [hin hi, hout hj] at h
      exact absurd h (havoid u hu i hi j hj s t)
    · rw [hout hi, hin hj] at h
      exact absurd h.symm (havoid u hu j hj i hi t s)
    · rw [hout hi, hout hj] at h
      exact L.injective h
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n :=
    ofContDiff (Γ 1) (fun i => (hsmooth i).comp (contDiff_const.prodMk contDiff_id)) (hper 1)
      (hderiv 1 h01) (hinj 1 h01)
  refine ⟨L', isotopic_of_curveFamily L L' Γ hsmooth (fun u _ => hper u) hderiv hinj
    (fun i t => ?_) (fun i t => rfl), fun i hi t => hin hi, fun i hi t => hout hi⟩
  simp [Γ, hf0, hg0]

/-- **A split link is isotopic to a link cut in two by a vertical slab.** -/
theorem IsSplitLink.exists_isotopicB_slab {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsSplitLink) :
    ∃ (L₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (S : Set (Fin n)) (c : ℝ),
      L.IsotopicB L₂ ∧ S.Nonempty ∧ Sᶜ.Nonempty ∧
        (∀ i ∈ S, ∀ t, c + 1 < L₂ i t 0) ∧ ∀ i ∉ S, ∀ t, L₂ i t 0 < c - 1 := by
  obtain ⟨L', p, r, S, hiso, hS, hS', hin, hout⟩ := h
  have hr : 0 < r := dist_nonneg.trans_lt (hin _ hS.some_mem 0)
  obtain ⟨v, hv, hline⟩ := L'.exists_line_missing S p fun i hi t he => by
    have := hout i hi t
    rw [he, dist_self] at this
    linarith
  -- a neighbourhood of the line that misses the components outside
  let K : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ i ∈ Sᶜ, range (L' i)
  let ℓ : Set (EuclideanSpace ℝ (Fin 3)) :=
    (fun x => x - p) ⁻¹' (Submodule.span ℝ {v} : Set (EuclideanSpace ℝ (Fin 3)))
  have hK : IsCompact K := (Set.toFinite Sᶜ).isCompact_biUnion fun i _ =>
    Function.Periodic.compact_of_continuous (L'.periodic i) Real.two_pi_pos.ne'
      (L'.contMDiff i).continuous
  have hℓ : IsClosed ℓ := (Submodule.closed_of_finiteDimensional _).preimage (by fun_prop)
  have hdisj : Disjoint K ℓ := by
    rw [Set.disjoint_left]
    intro x hx hxl
    obtain ⟨i, hi, t, rfl⟩ := mem_iUnion₂.1 hx
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hxl
    exact hline a i hi t (by simp only at ha; rw [ha, add_sub_cancel])
  obtain ⟨δ, hδ, hthick⟩ := hdisj.exists_thickenings hK hℓ
  -- shrink the components in the ball
  set ε : ℝ := min 1 (δ / r) with hε
  have hε0 : 0 < ε := lt_min one_pos (div_pos hδ hr)
  have hεr : ε * r ≤ δ := (le_div_iff₀ hr).1 (min_le_right _ _)
  obtain ⟨L₁, hiso₁, h₁, h₁'⟩ := L'.exists_isotopicB_move S p v (fun _ => 0)
    (fun u => 1 - u * (1 - ε)) contDiff_const
    (contDiff_const.sub (contDiff_id.mul contDiff_const)) rfl (by simp)
    (fun u hu => by nlinarith [hu.1, hu.2, min_le_left (1 : ℝ) (δ / r)])
    fun u hu i hi j hj s t he => by
      have h1 := hout j hj t
      rw [← he, dist_eq_norm, zero_smul, add_zero, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs] at h1
      have h2 := hin i hi s
      rw [dist_eq_norm] at h2
      have h3 : |1 - u * (1 - ε)| ≤ 1 := by
        have h4 : ε ≤ 1 := min_le_left _ _
        rw [abs_le]
        constructor <;> nlinarith [hu.1, hu.2]
      linarith [mul_le_of_le_one_left (norm_nonneg (L' i s - p)) h3]
  have hsmall : ∀ i ∈ S, ∀ t, ‖L₁ i t - p‖ < δ := fun i hi t => by
    have h2 := hin i hi t
    rw [dist_eq_norm] at h2
    have : L₁ i t - p = ε • (L' i t - p) := by
      rw [h₁ i hi t]
      simp
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
    exact (mul_lt_mul_of_pos_left h2 hε0).trans_le hεr
  -- push them along the line
  obtain ⟨R, hR0, hR⟩ := L'.exists_forall_norm_le
  set T : ℝ := (R + |p 0| + δ + 3) / v 0 with hT
  obtain ⟨L₂, hiso₂, h₂, h₂'⟩ := L₁.exists_isotopicB_move S p v (fun u => u * T) (fun _ => 1)
    (contDiff_id.mul contDiff_const) contDiff_const (zero_mul T) rfl (fun _ _ => one_pos)
    fun u _ i hi j hj s t he => by
      have hj' : L₁ j t = L' j t := h₁' j hj t
      refine Set.disjoint_left.1 hthick (self_subset_thickening hδ K
        (mem_iUnion₂.2 ⟨j, hj, t, rfl⟩ : L' j t ∈ K))
        (mem_thickening_iff.2 ⟨p + (u * T) • v, ?_, ?_⟩)
      · show p + (u * T) • v - p ∈ Submodule.span ℝ {v}
        rw [add_sub_cancel_left]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
      · rw [← hj', ← he, dist_eq_norm, one_smul, add_sub_cancel_left]
        exact hsmall i hi s
  have h0 : ∀ x : EuclideanSpace ℝ (Fin 3), |x 0| ≤ ‖x‖ := fun x => by
    simpa using PiLp.norm_apply_le x 0
  refine ⟨L₂, S, R + 3 / 2, (hiso.trans hiso₁).trans hiso₂, hS, hS', fun i hi t => ?_,
    fun i hi t => ?_⟩
  · have hx := (abs_lt.1 ((h0 _).trans_lt (hsmall i hi t))).1
    simp only [PiLp.sub_apply] at hx
    have hx2 : L₂ i t 0 = p 0 + T * v 0 + (L₁ i t 0 - p 0) := by
      rw [h₂ i hi t]
      simp
    rw [hx2, hT, div_mul_cancel₀ _ hv]
    linarith [neg_abs_le (p 0)]
  · rw [h₂' i hi t, h₁' i hi t]
    linarith [(le_abs_self _).trans ((h0 (L' i t)).trans (hR i t))]

/-- **A split link has a diagram with two groups of components that do not meet.** -/
theorem IsSplitLink.exists_separated_diagram {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.IsSplitLink) :
    ∃ (D : Diagram.PlaneDiagram n) (S : Set (Fin n)), D.IsDiagramOf L ∧ S.Nonempty ∧
      Sᶜ.Nonempty ∧ ∀ i ∈ S, ∀ j ∉ S, ∀ s t, D i s ≠ D j t := by
  obtain ⟨L₂, S, c, hiso, hS, hS', hin, hout⟩ := h.exists_isotopicB_slab
  obtain ⟨R, hR0, hR⟩ := L₂.exists_forall_norm_le
  have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 3) | v 2 ≠ 0 ∧ 2 * R * |v 0| < |v 2|} :=
    (isOpen_ne_fun (RegularProjection.coord 2).continuous continuous_const).inter
      (isOpen_lt (continuous_const.mul (RegularProjection.coord 0).continuous.abs)
        (RegularProjection.coord 2).continuous.abs)
  obtain ⟨v, hv, hv1, hv2, hv3⟩ :=
    (RegularProjection.dense_regular_directions (γ := fun i => L₂ i)
      fun i => (L₂.contDiff i).of_le (WithTop.coe_le_coe.2 le_top)).inter_open_nonempty _ hopen
      ⟨EuclideanSpace.single 2 1, by simp, by simp⟩
  obtain ⟨L₃, hiso', happ, h1, h2, h3⟩ :=
    RegularProjection.exists_isotopic_shear_regular L₂ hv.1 hv1 hv2 hv3
  have hclose : ∀ i t, |Diagram.vertProj (L₃ i t) 0 - L₂ i t 0| < 1 := fun i t => by
    have he : Diagram.vertProj (L₃ i t) 0 - L₂ i t 0 = -(L₂ i t 2 * (v 0 / v 2)) := by
      rw [happ]
      simp [Diagram.vertProj, RegularProjection.shear_apply]
    have hz : |L₂ i t 2| ≤ R := le_trans (by simpa using PiLp.norm_apply_le (L₂ i t) 2) (hR i t)
    rw [he, abs_neg, abs_mul, abs_div, mul_div_assoc', div_lt_one (abs_pos.2 hv.1)]
    nlinarith [hv.2, mul_le_mul_of_nonneg_right hz (abs_nonneg (v 0)), abs_nonneg (v 0)]
  refine ⟨Diagram.PlaneDiagram.ofLink L₃ h1 h2 h3, S, ⟨L₃, hiso.trans hiso',
    Diagram.PlaneDiagram.isProjectionOf_ofLink L₃ h1 h2 h3⟩, hS, hS',
    fun i hi j hj s t he => ?_⟩
  simp only [Diagram.PlaneDiagram.ofLink_apply] at he
  have a := abs_lt.1 (hclose i s)
  have b := abs_lt.1 (hclose j t)
  rw [he] at a
  linarith [hin i hi s, hout j hj t]

end Link

end Knot

namespace Diagram

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

/-- **A diagram in two separated groups has at least `p²` Fox colourings modulo `p`**: give all
arcs of the first group one colour and all arcs of the second group another. -/
theorem IsMarking.sq_le_numFoxColourings_of_separated (hm : P.IsMarking o D comp par)
    {S : Set (Fin k)} (hS : S.Nonempty) (hS' : Sᶜ.Nonempty)
    (hsep : ∀ i ∈ S, ∀ j ∉ S, ∀ s t, D i s ≠ D j t) (p : ℕ) [NeZero p] :
    p * p ≤ P.numFoxColourings p := by
  classical
  obtain ⟨el⟩ : Nonempty ({i : Fin k // ∀ t, D i t ∉ D.crossings} ≃ Fin P.loops) :=
    ⟨Finite.equivFinOfCardEq hm.2.2.2.2.2.2.symm⟩
  have hside : ∀ d d' : P.Dart, d.1 = d'.1 → (comp d ∈ S ↔ comp d' ∈ S) := fun d d' hdd => by
    have he : D (comp d) (par d) = D (comp d') (par d') := by
      rw [hm.apply_dart_eq d, hm.apply_dart_eq d', hdd]
    by_cases h : comp d ∈ S <;> by_cases h' : comp d' ∈ S
    · exact iff_of_true h h'
    · exact absurd he (hsep _ h _ h' _ _)
    · exact absurd he.symm (hsep _ h' _ h _ _)
    · exact iff_of_false h h'
  let col : ZMod p × ZMod p → Fin k → ZMod p := fun a i => if i ∈ S then a.1 else a.2
  let F : ZMod p × ZMod p → P.FoxColouring p := fun a =>
    { dart := fun d => col a (comp d)
      loop := fun l => col a (el.symm l).1
      dart_edge := fun d => by rw [hm.comp_edge]
      dart_opp := fun d _ => by rw [(hm.1 d).1]
      dart_add := fun d _ => by
        have h' : col a (comp (P.rot d)) = col a (comp d) := by
          simp only [col, hside (P.rot d) d rfl]
        rw [(hm.1 d).1, h', two_mul] }
  have hsee : ∀ a b, F a = F b → ∀ i, col a i = col b i := fun a b hab i => by
    by_cases hfree : ∀ t, D i t ∉ D.crossings
    · have h' : (F a).loop (el ⟨i, hfree⟩) = (F b).loop (el ⟨i, hfree⟩) := by rw [hab]
      simpa [F] using h'
    · simp only [not_forall, not_not] at hfree
      obtain ⟨t, ht⟩ := hfree
      obtain ⟨d, rfl⟩ := hm.exists_comp_eq ht
      have h' : (F a).dart d = (F b).dart d := by rw [hab]
      exact h'
  have hinj : Function.Injective F := fun a b hab =>
    Prod.ext (by simpa [col, hS.some_mem] using hsee a b hab hS.some)
      (by simpa [col, show hS'.some ∉ S from hS'.some_mem] using hsee a b hab hS'.some)
  have : Finite (P.FoxColouring p) :=
    Finite.of_injective (fun f => (f.dart, f.loop)) fun f g h =>
      FoxColouring.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  calc p * p = Nat.card (ZMod p × ZMod p) := by rw [Nat.card_prod, Nat.card_zmod]
    _ ≤ Nat.card (P.FoxColouring p) := Nat.card_le_card_of_injective F hinj

end PD

end Diagram

/-- **A split link has a diagram with at least `p²` Fox colourings modulo every `p ≠ 0`.** -/
theorem Knot.Link.IsSplitLink.exists_sq_le_numFoxColourings {n : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : L.IsSplitLink) :
    ∃ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOf o L ∧
      ∀ p : ℕ, p ≠ 0 → p * p ≤ P.numFoxColourings p := by
  obtain ⟨D, S, hD, hS, hS', hsep⟩ := h.exists_separated_diagram
  obtain ⟨P, o, hP⟩ := Diagram.PD.exists_presents D
  refine ⟨P, o, ⟨D, hP, hD⟩, fun p hp => ?_⟩
  obtain ⟨comp, par, hm⟩ := hP
  have : NeZero p := ⟨hp⟩
  exact hm.sq_le_numFoxColourings_of_separated hS hS' hsep p
