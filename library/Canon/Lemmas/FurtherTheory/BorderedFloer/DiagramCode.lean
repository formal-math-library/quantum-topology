/-
The faces of the codes of an analytic diagram of the torus.
-/
import Canon.Lemmas.FurtherTheory.BorderedFloer.CodeUniqueness
import Canon.Lemmas.FloerTheory.BorderedUniqueness.NiceCode.Faces
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Stabilised.Surface

/-!
# The faces of a code are the regions of the diagram

The crossings of an analytic diagram of the torus, with charts and strips at its arcs, make a code
in which the corners of a region that is a disc form one face.  As two codes of one diagram agree,
this holds in every code.

## Main results

* `FurtherTheory.BorderedCode.exists_isBorderedCodeAt`: the code with its faces.
* `FurtherTheory.BorderedCode.mem_faceOf_of_analytic`: the faces of any code.
-/

open Set Filter Metric Function HeegaardFloer BorderedFloer
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open FloerTheory.BorderedUniqueness FloerTheory.BorderedUniqueness.NiceCode
open FloerTheory.BorderedUniqueness.Stabilised
open FloerAnalysis FloerAnalysis.Cells
open BorderedFloer.CodeGluing (cornerSet_subset_diff isPreconnected_cornerSet)

noncomputable section

namespace FurtherTheory.BorderedCode

variable (H : AnalyticBorderedDiagram torusCircle) {γ : Fin 2 → Circle → H.Surface}
  (hγ : IsLoopPair H γ)

/-- The corner `0` at the puncture is in the direction of the basepoint. -/
theorem basePoint_mem_punctureCorner :
    H.endChart.symm (1 / 2 : ℝ) ∈ (punctureChart H).symm '' sector 0 := by
  have h0 := angleMap_quarter H (i := 0) (by norm_num)
  have h1 := angleMap_quarter H (i := 1) (by norm_num)
  simp only [endAngle, Nat.cast_zero, zero_mul, Nat.cast_one, one_mul] at h0 h1
  refine (mem_punctureCorner_iff H 0).2 ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 0, ?_, by simp [polar]⟩
  simp only [Int.cast_zero, zero_mul, zero_add, one_mul, h0, h1]
  exact ⟨(H.angle_spec.2 0).2, by linarith [(H.angle_spec.2 3).1]⟩

include hγ in
/-- **An analytic diagram has a code** in which the corners of a region that is a disc form one
face. -/
theorem exists_isBorderedCodeAt :
    ∃ (m : ℕ) (p₀ : Fin m) (edge : Fin m × ZMod 4 → Fin m × ZMod 4)
      (low : Fin m → Fin H.alphaCount ⊕ Fin 2) (up : Fin m → Fin (H.alphaCount + 1))
      (P : Finset (Fin m × ZMod 4)) (pt : Fin m → H.Surface)
      (c : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ) (w : H.Surface),
      IsBorderedCodeAt (univ : Set H.Surface) H.alpha (upperCircles H) γ p₀ edge low up P pt c w ∧
        ∀ y, Nonempty (↥(region univ (H.alphaSet ∪ H.betaSet) y) ≃ₜ ball (0 : ℂ) 1) →
          ∀ d d' : Fin m × ZMod 4,
            cornerSet (c d.1) d.2 ⊆ region univ (H.alphaSet ∪ H.betaSet) y →
            cornerSet (c d'.1) d'.2 ⊆ region univ (H.alphaSet ∪ H.betaSet) y →
              d' ∈ faceOf edge d := by
  classical
  obtain ⟨Q, hQ⟩ := exists_auxPair H
  have := finite_alphaBeta hQ
  let e := (Finite.equivFin (Option ↥(H.alphaSet ∩ H.betaSet))).symm
  let σ := e.prodCongr (Equiv.refl (ZMod 4))
  set w := H.endChart.symm (1 / 2 : ℝ)
  set edge := σ.symm ∘ codeEdge hQ ∘ σ with hedge
  have hσ : ∀ d, σ (edge d) = codeEdge hQ (σ d) := fun d => σ.apply_symm_apply _
  have hee : ∀ d, edge (edge d) = d := fun d =>
    σ.injective (by rw [hσ, hσ, codeEdge_codeEdge])
  have hA := hγ.union_eq H
  have hB := iUnion_range_upperCircles H
  have hreg : ∀ y, region (univ : Set H.Surface) (H.alphaSet ∪ H.betaSet) y =
      connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ y := fun y => by
    rw [region, ← compl_eq_univ_sdiff]
  have hl : γ 0 1 = H.puncture := (hγ 0).2.2.1
  -- the curves through a crossing
  have hlow : ∀ x : ↥(H.alphaSet ∩ H.betaSet),
      ∃ k, (x : H.Surface) ∈ range (Sum.elim H.alpha γ k) :=
    fun x => exists_mem_alphaCurves (hA.ge x.2.1)
  have hup : ∀ x : ↥(H.alphaSet ∩ H.betaSet), ∃ j, (x : H.Surface) ∈ range (upperCircles H j) :=
    fun x => mem_iUnion.1 (hB.ge x.2.2)
  choose lo hlo using hlow
  choose hi hhi using hup
  refine ⟨_, e.symm none, edge, fun p => (e p).elim (.inr 0) lo,
    fun p => (e p).elim 0 hi,
    Finset.univ.filter fun d => codeCorner hQ (σ d) ⊆
      connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ w, fun p => codePoint H (e p),
    fun p => CornerChart.onUniv (codeChart hQ (e p)), w, ?_, fun y hR d d' hd hd' => ?_⟩
  swap
  · have hsc : Function.Semiconj σ (faceNext edge) (codeNext hQ) := fun d => by
      have h := hσ d
      refine Prod.ext (congrArg Prod.fst h :) ?_
      show (edge d).2 - 1 = _
      rw [show (edge d).2 = (codeEdge hQ (σ d)).2 from congrArg Prod.snd h]
      simp [codeNext, besideDart]
    rw [hreg] at hR hd hd'
    rw [cornerSet_onUniv] at hd hd'
    obtain ⟨n, hn⟩ := exists_iterate_codeNext_eq hQ hR (c := σ d) (c' := σ d') hd hd'
    exact (HeegaardFloer.mem_faceOf_iff hee).2
      ⟨n, σ.injective ((hsc.iterate_right n d).trans hn)⟩
  simp only [IsBorderedCodeAt, hA, hB, hreg, e.apply_symm_apply]
  refine ⟨⟨(codePoint_injective H).comp e.injective, hl.symm, ?_, fun y => ?_⟩, fun p hp => ?_,
    fun p => ⟨?_, ?_, fun z hz => ?_⟩, ?_, areCoherentlyOriented_codeChart hQ _, fun d => ?_,
    ?_, fun d => ?_⟩
  · exact notMem_betaSet_of_mem_source H H.endChart_spec.1
  · rw [hl, ← mem_range_codePoint H]
    exact ⟨fun ⟨p, hp⟩ => ⟨e p, hp⟩, fun ⟨x, hx⟩ => ⟨e.symm x, by simpa using hx⟩⟩
  · obtain ⟨x, hx⟩ : ∃ x, e p = some x := Option.ne_none_iff_exists'.1
      fun h => hp (e.injective (h.trans (e.apply_symm_apply none).symm))
    simp only [hx, codePoint, Option.elim]
    exact ⟨hlo x, hhi x⟩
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
      exact ⟨(codeChart_some_axes hQ x hz).1, (codeChart_some_axes hQ x hz).2,
        fun h => absurd h hne, fun h => absurd h hne⟩
  · obtain ⟨ε, hε, hεs⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.1
      (eventually_all.2 fun s : Fin 2 => (hγ s).2.2.2)
    have hray : ∀ (r : ℝ), r ∈ Ioo (0 : ℝ) 1 → ∀ s : Fin 2,
        (punctureChart H).symm ((r : ℂ) * dir (s.val : ZMod 4)) =
          BorderedFloer.Gluing.chartPolar H r (H.angle (backEnd s)) := fun r hr s => by
      rw [punctureChart_symm_dir H hr.1.le]
      fin_cases s <;> rfl
    refine ⟨ε, hε, fun t ht => ⟨?_, ?_⟩⟩
    · obtain ⟨r, hr, he⟩ := hεs ht 0
      exact ⟨r, hr, he.trans ((hray r hr 0).symm.trans (by simp [dir]; rfl))⟩
    · obtain ⟨r, hr, he⟩ := hεs ht 1
      exact ⟨r, hr, he.trans ((hray r hr 1).symm.trans (by
        simp [dir, show (1 : ZMod 4).val = 1 from rfl]; rfl))⟩
  · have hfst : e (edge d).1 = (codeEdge hQ (σ d)).1 := congrArg Prod.fst (hσ d)
    have hsnd : (edge d).2 = (codeEdge hQ (σ d)).2 := congrArg Prod.snd (hσ d)
    obtain ⟨h, hh, ⟨h0, ⟨ε, hε, hεs⟩, hc0⟩, h1, ⟨δ, hδ, hδs⟩, hc1⟩ := exists_codeStrip hQ (σ d)
    refine ⟨hee d, fun he => ?_, h, hh.continuousOn, h0, ?_,
      fun t ht => ⟨(hh.bottom t ht).1, ?_⟩,
      ⟨ε, hε, fun t ht => ?_⟩, ⟨δ, hδ, fun t ht => ?_⟩, fun s hs => ⟨?_, ?_, fun t ht =>
        ⟨mem_univ _, hh.off t ht s hs⟩⟩⟩
    · exact codeEdge_ne hQ _ ((hσ d).symm.trans (congrArg _ he))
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
      show h 0 s ∈ codeCorner hQ (σ d)
      simpa [besideDart] using hc0 s hs
    · rw [cornerSet_onUniv]
      simp only [faceNext, hfst, hsnd]
      simpa [besideDart] using hc1 s hs
  · exact (isPreconnected_codeCorner hQ (none, 0)).subset_connectedComponentIn
      (basePoint_mem_punctureCorner H) (codeCorner_subset hQ _)
  · rw [cornerSet_onUniv, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

section Faces

variable {M : Type*} [TopologicalSpace M] {S : Set M} {g m : ℕ}
  {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M}
  {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
  {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)} {pt : Fin m → M}
  {c : Fin m → OpenPartialHomeomorph S ℂ} {w : M}

/-- A corner is in a region as soon as one of its points is. -/
theorem cornerSet_subset_region (h : IsBorderedCodeAt S a b l p₀ edge low up P pt c w)
    (d : Fin m × ZMod 4) {x y : M} (hx : x ∈ cornerSet (c d.1) d.2)
    (hy : x ∈ region S (((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)) y) :
    cornerSet (c d.1) d.2 ⊆
      region S (((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)) y := by
  rw [region, connectedComponentIn_eq hy]
  exact (isPreconnected_cornerSet h d).subset_connectedComponentIn hx (cornerSet_subset_diff h d)

/-- The next corner of a face is in the same region. -/
theorem cornerSet_faceNext_subset_region
    (h : IsBorderedCodeAt S a b l p₀ edge low up P pt c w) (d : Fin m × ZMod 4) {y : M}
    (hd : cornerSet (c d.1) d.2 ⊆
      region S (((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)) y) :
    cornerSet (c (faceNext edge d).1) (faceNext edge d).2 ⊆
      region S (((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)) y := by
  obtain ⟨-, -, K, hK, -, -, -, -, -, hs⟩ := h.2.2.2.2.2.1 d
  obtain ⟨h₀, h₁, hoff⟩ := hs 1 ⟨one_pos, le_rfl⟩
  have hc : IsPreconnected ((fun t => K t 1) '' Icc 0 1) :=
    isPreconnected_Icc.image _ (hK.comp (continuousOn_id.prodMk continuousOn_const)
      fun t ht => ⟨ht, right_mem_Icc.2 zero_le_one⟩)
  refine cornerSet_subset_region h _ h₁ ?_
  rw [region, connectedComponentIn_eq (hd h₀)]
  exact hc.subset_connectedComponentIn ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
    (image_subset_iff.2 hoff) ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩

/-- The corners of a face are in one region. -/
theorem cornerSet_subset_region_of_mem_faceOf
    (h : IsBorderedCodeAt S a b l p₀ edge low up P pt c w) {d d' : Fin m × ZMod 4} {y : M}
    (hd : cornerSet (c d.1) d.2 ⊆
      region S (((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)) y)
    (hd' : d' ∈ faceOf edge d) :
    cornerSet (c d'.1) d'.2 ⊆
      region S (((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ ⋃ j, range (b j)) y := by
  obtain ⟨n, rfl⟩ := (HeegaardFloer.mem_faceOf_iff fun d => (h.2.2.2.2.2.1 d).1).1 hd'
  clear hd'
  induction n with
  | zero => exact hd
  | succ n ih =>
    rw [iterate_succ_apply']
    exact cornerSet_faceNext_subset_region h _ ih

end Faces

variable {H} {m : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin H.alphaCount ⊕ Fin 2} {up : Fin m → Fin (H.alphaCount + 1)}
  {P : Finset (Fin m × ZMod 4)} {pt : Fin m → H.Surface}
  {c : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ} {w : H.Surface}

include hγ in
/-- **In every code of an analytic diagram** the corners of a disc region form one face. -/
theorem mem_faceOf_of_analytic
    (h : IsBorderedCodeAt univ H.alpha (upperCircles H) γ p₀ edge low up P pt c w) {y : H.Surface}
    (hy : Nonempty (↥(region univ (H.alphaSet ∪ H.betaSet) y) ≃ₜ ball (0 : ℂ) 1))
    {d d' : Fin m × ZMod 4}
    (hd : cornerSet (c d.1) d.2 ⊆ region univ (H.alphaSet ∪ H.betaSet) y)
    (hd' : cornerSet (c d'.1) d'.2 ⊆ region univ (H.alphaSet ∪ H.betaSet) y) :
    d' ∈ faceOf edge d := by
  obtain ⟨m', p₀', edge', low', up', P', pt', c', w', h', hface⟩ := exists_isBorderedCodeAt H hγ
  obtain ⟨σ, r, e, hmeet⟩ := exists_equiv_cornerSet_of_riemannSurface h h'
    (isCurveSystem_of_isLoopPair hγ) (loop_one hγ 1)
  have key : ∀ d : Fin m × ZMod 4,
      cornerSet (c d.1) d.2 ⊆ region univ (H.alphaSet ∪ H.betaSet) y →
        cornerSet (c' (cornerMap σ r d).1) (cornerMap σ r d).2 ⊆
          region univ (H.alphaSet ∪ H.betaSet) y := fun d hd => by
    obtain ⟨x, hx, hx'⟩ := hmeet d
    rw [← curves_eq_of_isLoopPair hγ] at hd ⊢
    exact cornerSet_subset_region h' (cornerMap σ r d) hx' (hd hx)
  have h1 := hface y hy _ _ (key d hd) (key d' hd')
  rwa [e.faceOf_cornerMap (fun d => (h.2.2.2.2.2.1 d).1) (fun d => (h'.2.2.2.2.2.1 d).1),
    e.mem_image_iff] at h1

end FurtherTheory.BorderedCode
