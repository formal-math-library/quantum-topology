/-
The bordered code of an analytic diagram of the torus.
-/
import Canon.BorderedFloer.BorderedDiagram
import Canon.Lemmas.FloerTheory.BorderedUniqueness.NiceCode.Faces

/-!
# The code of a diagram

An analytic bordered diagram of the torus with a pair of loops has a bordered code, in which the
corners of a region that is a disc form one face.  If the diagram is nice, the faces off the base
point are bigons, squares and triangles at the puncture, and the diagram is nice as a bordered
diagram.

## Main results

* `FloerTheory.BorderedUniqueness.exists_isBorderedCodeAt`: the code and its faces.
* `FloerTheory.BorderedUniqueness.exists_isBorderedCode`: the code.
* `FloerTheory.BorderedUniqueness.exists_isBorderedCodeAt_of_isNiceBordered`: the nice code with its
  faces.
* `FloerTheory.BorderedUniqueness.exists_isBorderedCode_of_isNiceBordered`: the nice code.
-/

open Set Filter Topology Metric HeegaardFloer BorderedFloer BorderedFloer.AnalyticDiagramTest
  BorderedFloer.Gluing
open FloerAnalysis FloerAnalysis.Cells
open scoped Real ComplexConjugate Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness

namespace NiceCode

variable (H : AnalyticBorderedDiagram torusCircle)

/-- The direction of the basepoint is in the corner `0` at the puncture. -/
theorem baseRay_subset_punctureCorner : H.baseRay ⊆ (punctureChart H).symm '' sector 0 := by
  rintro _ ⟨r, hr, rfl⟩
  have h0 := angleMap_quarter H (i := 0) (by norm_num)
  have h1 := angleMap_quarter H (i := 1) (by norm_num)
  simp only [endAngle, Nat.cast_zero, zero_mul, Nat.cast_one, one_mul] at h0 h1
  refine (mem_punctureCorner_iff H 0).2 ⟨r, hr, 0, ?_, by simp [polar]⟩
  simp only [Int.cast_zero, zero_mul, zero_add, one_mul, h0, h1]
  exact ⟨(H.angle_spec.2 0).2, by linarith [(H.angle_spec.2 3).1]⟩

/-- The points of a rectangle between consecutive ends near the puncture are in the corner
between them. -/
theorem endPoint_mem_punctureCorner {q q' : Fin (4 * 1)} (hq : q'.val = q.val + 1) {j : ZMod 4}
    (hj0 : j ≠ 0) (hj : endOf j = q') (hj' : endOf (j + 1) = q) {s t : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    endPoint H q q' s t ∈ (punctureChart H).symm '' sector j := by
  have hlt : H.angle q' < H.angle q := H.angle_spec.1 (show q < q' by omega)
  have hv : j.val + 1 ≤ 4 := ZMod.val_lt j
  have ha := angleMap_quarter H (i := j.val) (by omega)
  have hb := angleMap_quarter H (i := j.val + 1) hv
  have ha' : endAngle H j.val = H.angle q' + 2 * π := by
    subst hj
    rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl
    exacts [absurd rfl hj0, rfl, rfl, rfl]
  have hb' : endAngle H (j.val + 1) = H.angle q + 2 * π := by
    subst hj'
    rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl
    exacts [absurd rfl hj0, rfl, rfl, rfl]
  push_cast at hb
  rw [← ZMod.natCast_zmod_val j]
  have h := (mem_punctureCorner_iff H (j.val : ℤ) (x := endPoint H q q' s t)).2
    ⟨t, ht, (1 - s) * H.angle q + s * H.angle q' + 2 * π, ?_, ?_⟩
  · simpa using h
  · push_cast
    rw [ha, hb, ha', hb']
    constructor <;> nlinarith [hs.1, hs.2]
  · rw [show (2 : ℝ) * π = ((1 : ℤ) : ℝ) * (2 * π) by simp, polar_add_int]
    rfl

variable {H} {d : ℕ} {P : CurvePair H.Surface d} (hP : IsAuxPair H P)
  {γ : Fin 2 → Circle → H.Surface} (hγ : IsLoopPair H γ)

include hP hγ

omit hP in
/-- A crossing is on one of the α-circles or loops and on one of the β-circles. -/
theorem exists_curves (x : ↥(H.alphaSet ∩ H.betaSet)) :
    (∃ l, ∃ u, Sum.elim H.alpha γ l u = (x : H.Surface)) ∧
      ∃ j, ∃ u, upperCircles H j u = (x : H.Surface) := by
  have h2 : (x : H.Surface) ∈ ⋃ j, range (upperCircles H j) :=
    (iUnion_range_upperCircles H).symm ▸ x.2.2
  obtain ⟨j, hj⟩ := mem_iUnion.1 h2
  refine ⟨?_, j, hj⟩
  have h1 : (x : H.Surface) ∈ (⋃ i, range (H.alpha i)) ∪ ⋃ s, range (γ s) :=
    (hγ.union_eq H).symm ▸ x.2.1
  rcases h1 with h | h <;> obtain ⟨i, u, hu⟩ := mem_iUnion.1 h
  exacts [⟨.inl i, u, hu⟩, ⟨.inr i, u, hu⟩]

/-- The curve of the lower family through a crossing. -/
def lowOf : Option ↥(H.alphaSet ∩ H.betaSet) → Fin H.alphaCount ⊕ Fin 2
  | some x => (exists_curves hγ x).1.choose
  | none => .inr 0

/-- The β-circle through a crossing. -/
def upOf : Option ↥(H.alphaSet ∩ H.betaSet) → Fin (H.alphaCount + 1)
  | some x => (exists_curves hγ x).2.choose
  | none => 0

/-- In a numbering of the crossings, the charts and strips make a code. -/
theorem isBorderedCodeAt_codeChart {m : ℕ} (e : Fin m ≃ Option ↥(H.alphaSet ∩ H.betaSet))
    {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    (hedge : ∀ d, (e.prodCongr (Equiv.refl _)) (edge d) =
      codeEdge hP (e.prodCongr (Equiv.refl _) d))
    {P₀ : Finset (Fin m × ZMod 4)} (hP₀ : ∀ d, d ∈ P₀ ↔ codeCorner hP (e d.1, d.2) ⊆
      connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ (H.endChart.symm (1 / 2 : ℝ))) :
    IsBorderedCodeAt (univ : Set H.Surface) H.alpha (upperCircles H) γ (e.symm none) edge
      (fun p => lowOf hγ (e p)) (fun p => upOf hγ (e p)) P₀ (fun p => codePoint H (e p))
      (fun p => CornerChart.onUniv (codeChart hP (e p))) (H.endChart.symm (1 / 2 : ℝ)) := by
  have hA := hγ.union_eq H
  have hB := iUnion_range_upperCircles H
  have hreg : ∀ y, region (univ : Set H.Surface) (H.alphaSet ∪ H.betaSet) y =
      connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y := fun y => by
    rw [region, ← compl_eq_univ_sdiff]
  have hl : γ 0 1 = H.puncture := (hγ 0).2.2.1
  simp only [IsBorderedCodeAt, hA, hB, hreg, e.apply_symm_apply]
  refine ⟨⟨(codePoint_injective H).comp e.injective, hl.symm, ?_, fun y => ?_⟩, fun p hp => ?_,
    fun p => ⟨?_, ?_, fun z hz => ?_⟩, ?_, areCoherentlyOriented_codeChart hP _, fun d => ?_,
    ?_, fun d => (hP₀ d).trans Iff.rfl⟩
  · exact notMem_betaSet_of_mem_source H H.endChart_spec.1
  · rw [hl, ← mem_range_codePoint H]
    exact ⟨fun ⟨p, hp⟩ => ⟨e p, hp⟩, fun ⟨x, hx⟩ => ⟨e.symm x, by simpa using hx⟩⟩
  · obtain ⟨x, hx⟩ : ∃ x, e p = some x := Option.ne_none_iff_exists'.1
      fun h => hp (e.injective (h.trans (e.apply_symm_apply none).symm))
    simp only [hx, lowOf, upOf, codePoint]
    exact ⟨(exists_curves hγ x).1.choose_spec, (exists_curves hγ x).2.choose_spec⟩
  · simp [CornerChart.onUniv, codeChart_target]
  · rw [CornerChart.onUniv_symm_apply, codeChart_symm_zero]
  · simp only [CornerChart.onUniv_symm_apply]
    rcases hx : e p with _ | x
    · obtain rfl : p = e.symm none := by rw [← hx, e.symm_apply_apply]
      simp only [↓reduceIte, (hγ 0).2.1, (hγ 1).2.1]
      have h0 := mem_arc_iff H hz 0
      have h1 := mem_arc_iff H hz 1
      simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] at h0 h1
      exact ⟨h0, h1, fun _ h => (mem_alphaSet_iff H hz).1 h, fun _ =>
        notMem_betaSet_of_mem_source H
          ((punctureChart H).map_target ((punctureChart_target H).ge hz))⟩
    · have hne : p ≠ e.symm none := fun h => by simp [h] at hx
      simp only [if_neg hne]
      exact ⟨(codeChart_some_axes hP x hz).1, (codeChart_some_axes hP x hz).2,
        fun h => absurd h hne, fun h => absurd h hne⟩
  · obtain ⟨ε, hε, hεs⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.1
      (eventually_all.2 fun s : Fin 2 => (hγ s).2.2.2)
    refine ⟨ε, hε, fun t ht => ⟨?_, ?_⟩⟩
    · obtain ⟨r, hr, he⟩ := hεs ht 0
      refine ⟨r, hr, he.trans ?_⟩
      refine Eq.trans ?_ (congrArg (punctureChart H).symm (show (r : ℂ) * dir 0 = (r : ℂ) by
        simp [dir]))
      exact (punctureChart_symm_dir H hr.1.le 0).symm
    · obtain ⟨r, hr, he⟩ := hεs ht 1
      refine ⟨r, hr, he.trans ?_⟩
      refine Eq.trans ?_ (congrArg (punctureChart H).symm
        (show (r : ℂ) * dir 1 = (r : ℂ) * Complex.I by
          simp [dir, show (1 : ZMod 4).val = 1 from rfl]))
      exact (punctureChart_symm_dir H hr.1.le 1).symm
  · have h' := hedge d
    have hfst : e (edge d).1 = (codeEdge hP (e d.1, d.2)).1 := congrArg Prod.fst h'
    have hsnd : (edge d).2 = (codeEdge hP (e d.1, d.2)).2 := congrArg Prod.snd h'
    obtain ⟨h, hh, ⟨h0, ⟨ε, hε, hεs⟩, hc0⟩, h1, ⟨δ, hδ, hδs⟩, hc1⟩ :=
      exists_codeStrip hP (e d.1, d.2)
    refine ⟨?_, fun he => ?_, h, hh.continuousOn, h0, ?_, fun t ht => ⟨(hh.bottom t ht).1, ?_⟩,
      ⟨ε, hε, fun t ht => ?_⟩, ⟨δ, hδ, fun t ht => ?_⟩, fun s hs => ⟨?_, ?_, fun t ht =>
        ⟨mem_univ _, hh.off t ht s hs⟩⟩⟩
    · refine (e.prodCongr (Equiv.refl _)).injective ?_
      rw [hedge, hedge, codeEdge_codeEdge]
    · exact codeEdge_ne hP _ ((hedge d).symm.trans (congrArg _ he))
    · simpa [hfst] using h1
    · rintro ⟨p, hp⟩
      exact (hh.bottom t ht).2 ⟨e p, hp⟩
    · obtain ⟨r, hr, h⟩ := hεs t ht
      exact ⟨r, hr, h⟩
    · obtain ⟨r, hr, h⟩ := hδs (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      refine ⟨r, hr, ?_⟩
      simp only [sub_sub_cancel] at h
      rw [CornerChart.onUniv_symm_apply, hfst, hsnd]
      exact h
    · rw [cornerSet_onUniv]
      simpa [besideDart] using hc0 s hs
    · rw [cornerSet_onUniv]
      simp only [faceNext, hfst, hsnd]
      simpa [besideDart] using hc1 s hs
  · refine (isPreconnected_codeCorner hP (none, 0)).subset_connectedComponentIn ?_
      (codeCorner_subset hP _)
    exact baseRay_subset_punctureCorner H ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩

omit hγ in
/-- The corners of the code in a region that is a disc are those of each of its faces there. -/
theorem mem_faceOf_iff {m : ℕ} (e : Fin m ≃ Option ↥(H.alphaSet ∩ H.betaSet))
    {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    (hedge : ∀ d, (e.prodCongr (Equiv.refl _)) (edge d) =
      codeEdge hP (e.prodCongr (Equiv.refl _) d)) {y : H.Surface}
    (hR : Nonempty (↥(connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y) ≃ₜ ball (0 : ℂ) 1))
    {d₁ : Fin m × ZMod 4} (hd : codeCorner hP (e d₁.1, d₁.2) ⊆
      connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y) (d₂ : Fin m × ZMod 4) :
    d₂ ∈ faceOf edge d₁ ↔
      codeCorner hP (e d₂.1, d₂.2) ⊆ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y := by
  set σ := e.prodCongr (Equiv.refl (ZMod 4))
  have hsc : Function.Semiconj σ (faceNext edge) (codeNext hP) := fun d => by
    have hfst : e (edge d).1 = (codeEdge hP (σ d)).1 := congrArg Prod.fst (hedge d)
    have hsnd : (edge d).2 = (codeEdge hP (σ d)).2 := congrArg Prod.snd (hedge d)
    refine Prod.ext hfst ?_
    show (edge d).2 - 1 = _
    simp [codeNext, besideDart, hsnd]
  constructor
  · intro h
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 h
    clear h
    induction n with
    | zero => exact hd
    | succ n ih =>
      have h := codeCorner_codeNext_subset hP (c := σ ((faceNext edge)^[n] d₁)) ih
      rw [← hsc] at h
      rw [Function.iterate_succ_apply']
      exact h
  · intro hd₂
    obtain ⟨n, hn⟩ := exists_iterate_codeNext_eq hP hR (c := σ d₁) (c' := σ d₂) hd hd₂
    have hn' : (faceNext edge)^[n] d₁ = d₂ := σ.injective ((hsc.iterate_right n d₁).trans hn)
    have hinj : Function.Injective (faceNext edge) := fun a b hab => σ.injective
      (codeNext_injective hP (by rw [← hsc, ← hsc, hab]))
    have hper : d₁ ∈ Function.periodicPts (faceNext edge) := hinj.mem_periodicPts d₁
    have hle : Function.minimalPeriod (faceNext edge) d₁ ≤ 4 * m := by
      have h := Finset.card_le_card_of_injOn (fun k => (faceNext edge)^[k] d₁)
        (s := Finset.range (Function.minimalPeriod (faceNext edge) d₁))
        (t := (Finset.univ : Finset (Fin m × ZMod 4))) (fun _ _ => Finset.mem_univ _)
        fun i hi k hk he => Function.iterate_injOn_Iio_minimalPeriod
          (Finset.mem_range.1 hi) (Finset.mem_range.1 hk) he
      simpa [mul_comm] using h
    refine Finset.mem_image.2 ⟨n % Function.minimalPeriod (faceNext edge) d₁, ?_, ?_⟩
    · exact Finset.mem_range.2 ((Nat.mod_lt _
        (Function.minimalPeriod_pos_of_mem_periodicPts hper)).trans_le hle)
    · rw [Function.iterate_mod_minimalPeriod_eq, hn']

end NiceCode

open NiceCode

/-- A diagram with a pair of loops has a code in which the corners of each region that is a disc
form one face. -/
theorem exists_isBorderedCodeAt (H : AnalyticBorderedDiagram torusCircle)
    {γ : Fin 2 → Circle → H.Surface} (hγ : IsLoopPair H γ) :
    ∃ (m : ℕ) (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
      (low : Fin m → Fin H.alphaCount ⊕ Fin 2) (up : Fin m → Fin (H.alphaCount + 1))
      (P : Finset (Fin m × ZMod 4)) (pt : Fin m → H.Surface)
      (c : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ) (w : H.Surface),
      IsBorderedCodeAt (univ : Set H.Surface) H.alpha (upperCircles H) γ p₀ edge low up P pt c w ∧
        ∀ y, Nonempty (↥(region univ (H.alphaSet ∪ H.betaSet) y) ≃ₜ ball (0 : ℂ) 1) →
          ∀ d, cornerSet (c d.1) d.2 ⊆ region univ (H.alphaSet ∪ H.betaSet) y →
            ∀ d', d' ∈ faceOf edge d ↔
              cornerSet (c d'.1) d'.2 ⊆ region univ (H.alphaSet ∪ H.betaSet) y := by
  classical
  obtain ⟨P, hP⟩ := exists_auxPair H
  have := finite_alphaBeta hP
  let e := (Finite.equivFin (Option ↥(H.alphaSet ∩ H.betaSet))).symm
  let σ := e.prodCongr (Equiv.refl (ZMod 4))
  have hedge : ∀ d, σ ((σ.symm ∘ codeEdge hP ∘ σ) d) = codeEdge hP (σ d) := fun d =>
    σ.apply_symm_apply _
  refine ⟨_, e.symm none, σ.symm ∘ codeEdge hP ∘ σ, _, _,
    Finset.univ.filter fun d => codeCorner hP (e d.1, d.2) ⊆
      connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ (H.endChart.symm (1 / 2 : ℝ)),
    _, _, _, isBorderedCodeAt_codeChart hP hγ e hedge (fun d => by simp),
    fun y hR d hd d' => ?_⟩
  have hreg : region univ (H.alphaSet ∪ H.betaSet) y =
      connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y := by rw [region, ← compl_eq_univ_sdiff]
  rw [hreg] at hR hd ⊢
  exact mem_faceOf_iff hP e hedge hR hd d'

/-- A diagram with a pair of loops has a bordered code. -/
theorem exists_isBorderedCode (H : AnalyticBorderedDiagram torusCircle)
    {γ : Fin 2 → Circle → H.Surface} (hγ : IsLoopPair H γ) :
    ∃ (m : ℕ) (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
      (low : Fin m → Fin H.alphaCount ⊕ Fin 2) (up : Fin m → Fin (H.alphaCount + 1))
      (P : Finset (Fin m × ZMod 4)),
      IsBorderedCode (univ : Set H.Surface) H.alpha (upperCircles H) γ p₀ edge low up P := by
  obtain ⟨m, p₀, edge, low, up, P, pt, c, w, h, -⟩ := exists_isBorderedCodeAt H hγ
  exact ⟨m, p₀, edge, low, up, P, pt, c, w, h⟩

namespace NiceCode

variable {H : AnalyticBorderedDiagram torusCircle}

/-- The corners in a region off the basepoint of a nice diagram: none or one at the puncture. -/
theorem region_corners {d : ℕ} {P : CurvePair H.Surface d} (hP : IsAuxPair H P)
    (hnice : Gluing.IsNiceBordered H) {x : H.Surface} (hx : x ∉ H.alphaSet ∪ H.betaSet)
    (hbase : H.endChart.symm (1 / 2 : ℝ) ∉ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x) :
    Nonempty (↥(connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x) ≃ₜ ball (0 : ℂ) 1) ∧
      ∃ (J : Finset (ZMod 4)) (n : ℕ), 0 < n ∧ ((J = ∅ ∧ (n = 2 ∨ n = 4)) ∨ (J.card = 1 ∧ n = 2)) ∧
        (∀ j, codeCorner hP (none, j) ⊆ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x ↔
          j ∈ J) ∧
        {c : ↥(H.alphaSet ∩ H.betaSet) × ZMod 4 | codeCorner hP (some c.1, c.2) ⊆
          connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x}.encard = n := by
  set R := connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x
  have hdis : Disjoint R H.baseRay := disjoint_left.2 fun z hz hzb => hbase <| by
    rw [show R = connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ z from connectedComponentIn_eq hz]
    exact ((isPreconnected_codeCorner hP (none, 0)).subset_connectedComponentIn
      (baseRay_subset_punctureCorner H hzb) (codeCorner_subset hP _))
        (baseRay_subset_punctureCorner H ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩)
  have hcount : ∀ n, HasCorners H.alphaSet H.betaSet n R →
      {c : ↥(H.alphaSet ∩ H.betaSet) × ZMod 4 | codeCorner hP (some c.1, c.2) ⊆ R}.encard = n :=
    fun n hn => hn (fun p => CornerChart.onUniv (codeChart hP (some p)))
      (isCrossingChart_codeChart hP)
  rcases hnice.2 x hx hdis with ⟨hsrc, hdisc, hn⟩ | ⟨q, q', hq, hrect, hn⟩
  · refine ⟨hdisc, ∅, ?_⟩
    have hnone : ∀ j, ¬ codeCorner hP (none, j) ⊆ R := fun j hj => by
      obtain ⟨z, hz⟩ := nonempty_codeCorner hP (none, j)
      exact disjoint_left.1 hsrc (hj hz) (punctureCorner_subset H j hz).1
    rcases hn with hn | hn
    · exact ⟨2, two_pos, Or.inl ⟨rfl, Or.inl rfl⟩, fun j => iff_of_false (hnone j) (by simp),
        hcount 2 hn⟩
    · exact ⟨4, by norm_num, Or.inl ⟨rfl, Or.inr rfl⟩,
        fun j => iff_of_false (hnone j) (by simp), hcount 4 hn⟩
  · obtain ⟨h, hc, hi, himg, hh⟩ := hrect
    obtain ⟨j₀, hj0, hj, hj'⟩ := exists_endOf_pair hq
    refine ⟨?_, {j₀}, 2, two_pos, Or.inr ⟨Finset.card_singleton _, rfl⟩, fun j => ?_, hcount 2 hn⟩
    · have h := (nonempty_homeomorph_rectangle zero_lt_one zero_lt_one hc hi).2
      rwa [himg] at h
    rw [Finset.mem_singleton]
    constructor
    · intro hjR
      obtain ⟨i, rfl⟩ := ZMod.intCast_surjective j
      set φ := (angleMap H (i * (π / 2)) + angleMap H ((i + 1) * (π / 2))) / 2
      have hm := angleMap_strictMono H
        (show (i : ℝ) * (π / 2) < (i + 1) * (π / 2) by nlinarith [Real.pi_pos])
      have hmem : H.endChart.symm (polar (1 / 4) φ) ∈ codeCorner hP (none, (i : ZMod 4)) :=
        (mem_punctureCorner_iff H i).2 ⟨1 / 4, ⟨by norm_num, by norm_num⟩, φ,
          ⟨by simp only [φ]; linarith, by simp only [φ]; linarith⟩, rfl⟩
      obtain ⟨⟨s, t⟩, hst, he⟩ := himg.ge (hjR hmem)
      obtain ⟨h1, h2⟩ := hh s hst.1 t hst.2
      have ht : t ≤ 3 / 4 := by
        by_contra hgt
        refine h2 (not_le.1 hgt) (he ▸ ⟨_, mem_closedBall_zero_iff.2 ?_, rfl⟩)
        rw [norm_polar (by norm_num)]
        norm_num
      refine eq_of_mem_punctureCorner H hmem ?_
      rw [← he, h1 ht]
      exact endPoint_mem_punctureCorner H hq hj0 hj hj' hst.1 hst.2
    · rintro rfl
      have hp : endPoint H q q' (1 / 2) (1 / 4) ∈ R := by
        rw [show R = h '' (Ioo 0 1 ×ˢ Ioo 0 1) from himg.symm]
        exact ⟨(1 / 2, 1 / 4), ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
          (hh _ ⟨by norm_num, by norm_num⟩ _ ⟨by norm_num, by norm_num⟩).1 (by norm_num)⟩
      rw [show R = connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ _ from
        connectedComponentIn_eq hp]
      exact (isPreconnected_codeCorner hP (none, j)).subset_connectedComponentIn
        (endPoint_mem_punctureCorner H hq hj0 hj hj' ⟨by norm_num, by norm_num⟩
          ⟨by norm_num, by norm_num⟩) (codeCorner_subset hP _)

/-- In a nice diagram the faces of the code off the basepoint are small. -/
theorem hasSmallFaces_codeEdge {d : ℕ} {P : CurvePair H.Surface d} (hP : IsAuxPair H P)
    (hnice : Gluing.IsNiceBordered H) {m : ℕ} (e : Fin m ≃ Option ↥(H.alphaSet ∩ H.betaSet))
    {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
    (hedge : ∀ d, (e.prodCongr (Equiv.refl _)) (edge d) =
      codeEdge hP (e.prodCongr (Equiv.refl _) d))
    {P₀ : Finset (Fin m × ZMod 4)} (hP₀ : ∀ d, d ∈ P₀ ↔ codeCorner hP (e d.1, d.2) ⊆
      connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ (H.endChart.symm (1 / 2 : ℝ))) :
    HasSmallFaces (e.symm none) edge P₀ := by
  classical
  set w := H.endChart.symm (1 / 2 : ℝ)
  intro d hd
  obtain ⟨x, hx⟩ := nonempty_codeCorner hP (e d.1, d.2)
  set R := connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ x
  have hdR : codeCorner hP (e d.1, d.2) ⊆ R :=
    (isPreconnected_codeCorner hP _).subset_connectedComponentIn hx (codeCorner_subset hP _)
  have hbase : w ∉ R := fun h => hd <| by
    exact (hP₀ d).2 (hdR.trans (connectedComponentIn_eq h).le)
  obtain ⟨hdisc, J, n, -, hJn, hJ, hn⟩ :=
    region_corners hP hnice (codeCorner_subset hP _ hx) hbase
  have hface := mem_faceOf_iff hP e hedge hdisc hdR
  set F := faceOf edge d
  have hat : F.filter (fun a => a.1 = e.symm none) = J.image fun j => (e.symm none, j) := by
    ext ⟨p, j⟩
    simp only [Finset.mem_filter, Finset.mem_image, Prod.mk.injEq, hface]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨j, (hJ j).1 (by simpa using h), rfl, rfl⟩
    · rintro ⟨k, hk, rfl, rfl⟩
      exact ⟨by simpa using (hJ k).2 hk, rfl⟩
  have hcardJ : (F.filter fun a => a.1 = e.symm none).card = J.card := by
    rw [hat]
    exact Finset.card_image_of_injective _ (Prod.mk_right_injective _)
  have hrest : (F.filter fun a => ¬ a.1 = e.symm none).card = n := by
    have himg : (↑(F.filter fun a => ¬ a.1 = e.symm none) : Set _) =
        (fun c : ↥(H.alphaSet ∩ H.betaSet) × ZMod 4 => (e.symm (some c.1), c.2)) ''
          {c | codeCorner hP (some c.1, c.2) ⊆ R} := by
      ext ⟨p, j⟩
      simp only [Finset.coe_filter, mem_ofPred_eq, hface, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨h, hp⟩
        obtain ⟨z, hz⟩ : ∃ z, e p = some z := Option.ne_none_iff_exists'.1
          fun h => hp (by rw [← h, e.symm_apply_apply])
        exact ⟨(z, j), hz ▸ h, by rw [← hz, e.symm_apply_apply], rfl⟩
      · rintro ⟨c, hc, rfl, rfl⟩
        exact ⟨by rw [e.apply_symm_apply]; exact hc, by simp⟩
    have hinj : Function.Injective
        fun c : ↥(H.alphaSet ∩ H.betaSet) × ZMod 4 => (e.symm (some c.1), c.2) :=
      fun a b hab => by
      simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Option.some.injEq] at hab
      exact Prod.ext hab.1 hab.2
    have h := congrArg encard himg
    rw [hinj.injOn.encard_image, hn, encard_coe_eq_coe_finsetCard] at h
    exact_mod_cast h
  have hsum : F.card = J.card + n := by
    rw [← hcardJ, ← hrest, Finset.card_filter_add_card_filter_not]
  rcases hJn with ⟨rfl, hn24⟩ | ⟨hJ1, rfl⟩
  · rw [if_neg]
    · simpa [hsum] using hn24
    · intro h
      obtain ⟨a, ha, hap⟩ := Finset.mem_image.1 h
      have : a ∈ F.filter fun a => a.1 = e.symm none := Finset.mem_filter.2 ⟨ha, hap⟩
      simp [hat] at this
  · rw [if_pos]
    · exact ⟨by rw [hsum, hJ1], hcardJ.trans hJ1⟩
    · obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 hJ1
      exact Finset.mem_image.2 ⟨(e.symm none, j), (hface _).2 (by simpa using hJ j), rfl⟩

end NiceCode

/-- A nice diagram has a code with small faces, in which every region off the base point is a
disc with a corner and the corners of each region that is a disc form one face. -/
theorem exists_isBorderedCodeAt_of_isNiceBordered (H : AnalyticBorderedDiagram torusCircle)
    (hnice : Gluing.IsNiceBordered H) {γ : Fin 2 → Circle → H.Surface} (hγ : IsLoopPair H γ) :
    ∃ (m : ℕ) (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
      (low : Fin m → Fin H.alphaCount ⊕ Fin 2) (up : Fin m → Fin (H.alphaCount + 1))
      (P : Finset (Fin m × ZMod 4)) (pt : Fin m → H.Surface)
      (c : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ) (w : H.Surface),
      IsBorderedCodeAt (univ : Set H.Surface) H.alpha (upperCircles H) γ p₀ edge low up P pt c w ∧
        HasSmallFaces p₀ edge P ∧
        (∀ y ∈ univ \ (H.alphaSet ∪ H.betaSet), w ∉ region univ (H.alphaSet ∪ H.betaSet) y →
          Nonempty (↥(region univ (H.alphaSet ∪ H.betaSet) y) ≃ₜ ball (0 : ℂ) 1) ∧
            ∃ d : Fin m × ZMod 4, cornerSet (c d.1) d.2 ⊆ region univ (H.alphaSet ∪ H.betaSet) y) ∧
        ∀ y, Nonempty (↥(region univ (H.alphaSet ∪ H.betaSet) y) ≃ₜ ball (0 : ℂ) 1) →
          ∀ d, cornerSet (c d.1) d.2 ⊆ region univ (H.alphaSet ∪ H.betaSet) y →
            ∀ d', d' ∈ faceOf edge d ↔
              cornerSet (c d'.1) d'.2 ⊆ region univ (H.alphaSet ∪ H.betaSet) y := by
  classical
  obtain ⟨P, hP⟩ := exists_auxPair H
  have := finite_alphaBeta hP
  let e := (Finite.equivFin (Option ↥(H.alphaSet ∩ H.betaSet))).symm
  let σ := e.prodCongr (Equiv.refl (ZMod 4))
  have hedge : ∀ d, σ ((σ.symm ∘ codeEdge hP ∘ σ) d) = codeEdge hP (σ d) := fun d =>
    σ.apply_symm_apply _
  set w := H.endChart.symm (1 / 2 : ℝ)
  set P₀ := Finset.univ.filter fun d : Fin (Nat.card (Option ↥(H.alphaSet ∩ H.betaSet))) × ZMod 4 =>
    codeCorner hP (e d.1, d.2) ⊆ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ w with hP₀
  have hcode := isBorderedCodeAt_codeChart hP hγ e hedge (P₀ := P₀) fun d => by simp [hP₀, w]
  have hsmall : HasSmallFaces (e.symm none) (σ.symm ∘ codeEdge hP ∘ σ) P₀ :=
    hasSmallFaces_codeEdge hP hnice e hedge fun d => by simp [hP₀, w]
  have hreg : ∀ y, region (univ : Set H.Surface) (H.alphaSet ∪ H.betaSet) y =
      connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y :=
    fun y => by rw [region, ← compl_eq_univ_sdiff]
  refine ⟨_, _, _, _, _, _, _, _, _, hcode, hsmall, fun y hy hwy => ?_, fun y hR d hd d' => ?_⟩
  · rw [hreg] at hwy ⊢
    obtain ⟨hdisc, J, n, hn0, -, hJ, hn⟩ := region_corners hP hnice hy.2 hwy
    refine ⟨hdisc, ?_⟩
    obtain ⟨c, hc⟩ := encard_ne_zero.1 (by rw [hn]; exact_mod_cast hn0.ne')
    exact ⟨(e.symm (some c.1), c.2), by rw [cornerSet_onUniv, e.apply_symm_apply]; exact hc⟩
  · rw [hreg] at hR hd ⊢
    exact mem_faceOf_iff hP e hedge hR hd d'

/-- **A nice diagram has a nice bordered code.** -/
theorem exists_isBorderedCode_of_isNiceBordered (H : AnalyticBorderedDiagram torusCircle)
    (hnice : Gluing.IsNiceBordered H) {γ : Fin 2 → Circle → H.Surface} (hγ : IsLoopPair H γ) :
    ∃ (m : ℕ) (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
      (low : Fin m → Fin H.alphaCount ⊕ Fin 2) (up : Fin m → Fin (H.alphaCount + 1))
      (P : Finset (Fin m × ZMod 4)),
      IsBorderedCode (univ : Set H.Surface) H.alpha (upperCircles H) γ p₀ edge low up P ∧
        HasSmallFaces p₀ edge P ∧
        IsNiceBorderedDiagram (univ : Set H.Surface) H.alpha (upperCircles H) γ := by
  obtain ⟨m, p₀, edge, low, up, P, pt, c, w, h, hs, hdisc, -⟩ :=
    exists_isBorderedCodeAt_of_isNiceBordered H hnice hγ
  refine ⟨m, p₀, edge, low, up, P, ⟨pt, c, w, h⟩, hs, m, p₀, edge, low, up, P, pt, c, w, h, ?_, hs⟩
  rwa [hγ.union_eq H, iUnion_range_upperCircles H]

end FloerTheory.BorderedUniqueness
