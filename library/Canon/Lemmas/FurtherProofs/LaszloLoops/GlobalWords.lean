/-
Matrices of functions on a compact Riemann surface as words of meromorphic root loops.
-/
import Canon.Lemmas.ConformalBlock.Coordinates.Expansion
import Canon.Lemmas.ConformalBlock.Factorisation.Separation
import Canon.Lemmas.ConformalBlock.Propagation.Functions
import Canon.Lemmas.FurtherProofs.LaszloLoops.Regular
import Canon.Lemmas.TangleGeneral.Shear.Factor

/-!
# Global words

A matrix of determinant one, of functions on a compact connected Riemann surface that are
holomorphic off one point and meromorphic there, is a product of transvections with meromorphic
entries.  These have finitely many further poles, and near them the product is holomorphic.

## Main definitions

* `LaszloLoops.meromorphicExpansions`: the field of the expansions of the meromorphic functions.
* `LaszloLoops.wordAtPoint`: the expansions at one of the points of a word of functions.

## Main results

* `LaszloLoops.exists_globalWord`: the words.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology
open CFT CFT.Propagation

namespace LaszloLoops

variable {N : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- A matrix of determinant one with entries in a field of Laurent series is the matrix of a word
with coefficients in the field. -/
theorem exists_word_of_forall_mem {F : Subfield (LaurentSeries ℂ)}
    {M : Matrix.SpecialLinearGroup (Fin N) (LaurentSeries ℂ)} (hM : ∀ i j, M.1 i j ∈ F) :
    ∃ w : List (SeriesFactor N), (∀ f ∈ w, f.2 ∈ F) ∧ seriesMatrix w = M := by
  let M₀ : Matrix (Fin N) (Fin N) F := fun i j => ⟨M.1 i j, hM i j⟩
  have hM₀ : F.subtype.mapMatrix M₀ = M.1 := rfl
  have hdet : M₀.det = 1 := F.subtype.injective (by
    rw [RingHom.map_det, hM₀, M.2, map_one])
  suffices ∃ w : List (SeriesFactor N), (∀ f ∈ w, f.2 ∈ F) ∧
      (seriesMatrix w).1 = F.subtype.mapMatrix M₀ from
    this.imp fun w hw => ⟨hw.1, Subtype.ext hw.2⟩
  refine Submonoid.closure_induction (motive := fun A _ => ∃ w : List (SeriesFactor N),
    (∀ f ∈ w, f.2 ∈ F) ∧ (seriesMatrix w).1 = F.subtype.mapMatrix A) ?_ ?_ ?_
    (TangleGeneral.mem_transvections_of_det_eq_one hdet)
  · rintro _ ⟨t, rfl⟩
    refine ⟨[(⟨(t.i, t.j), t.hij⟩, t.c)], by simp, ?_⟩
    rw [seriesMatrix, List.map_singleton, List.prod_singleton]
    refine Matrix.ext fun a b => ?_
    change Matrix.transvection t.i t.j (t.c : LaurentSeries ℂ) a b =
      ((Matrix.transvection t.i t.j t.c a b : F) : LaurentSeries ℂ)
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    split_ifs <;> simp
  · exact ⟨[], by simp, by simp [seriesMatrix]⟩
  · rintro A B - - ⟨w, hw, hwA⟩ ⟨w', hw', hwB⟩
    refine ⟨w ++ w', fun f hf => (List.mem_append.1 hf).elim (hw f) (hw' f), ?_⟩
    rw [seriesMatrix_append, map_mul, ← hwA, ← hwB]
    rfl

omit [RiemannSurface X] in
/-- A coordinate centred at a given point. -/
theorem exists_centred_coordinate [RiemannSurface X] (p : X) :
    ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X, p ∈ e.source ∧ e p = 0 := by
  have hp := mem_chart_source ℂ p
  have hχ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p
  refine ⟨(chartAt ℂ p).transHomeomorph (Homeomorph.addRight (-chartAt ℂ p p)),
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_, hp, add_neg_cancel _⟩
  · exact (contDiff_id.add contDiff_const).contMDiff.comp_contMDiffOn
      (contMDiffOn_of_mem_maximalAtlas hχ)
  · have hs : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (Homeomorph.addRight (-chartAt ℂ p p)).symm :=
      (contDiff_id.add contDiff_const).contMDiff
    exact (contMDiffOn_symm_of_mem_maximalAtlas hχ).comp hs.contMDiffOn fun z hz => hz

/-- A meromorphic function on a compact surface is holomorphic off finitely many points. -/
theorem finite_setOf_not_mdifferentiableAt [CompactSpace X] {f : X → ℂ}
    (hf : ∀ z, RiemannSurface.MeromorphicAt f z) :
    {z | ¬ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z}.Finite := by
  have h : ∀ x, ∀ᶠ y in 𝓝 x, y ≠ x → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y := fun x => by
    have hs := mem_chart_source ℂ x
    filter_upwards [(chartAt ℂ x).open_source.mem_nhds hs,
      ((chartAt ℂ x).continuousAt hs).eventually
        (eventually_nhdsWithin_iff.1 (hf x).eventually_analyticAt)] with y hy hya hyx
    have hd := (hya fun he => hyx ((chartAt ℂ x).injOn hy hs he)).differentiableAt
    refine MDifferentiableAt.congr_of_eventuallyEq
      (f := (f ∘ (chartAt ℂ x).symm) ∘ chartAt ℂ x) (MDifferentiableAt.comp (I' := 𝓘(ℂ)) y
        hd.mdifferentiableAt ((contMDiffAt_of_mem_maximalAtlas (n := ω)
          (IsManifold.chart_mem_maximalAtlas x) hy).mdifferentiableAt (by simp))) ?_
    filter_upwards [(chartAt ℂ x).open_source.mem_nhds hy] with z hz
    exact congrArg f ((chartAt ℂ x).left_inv hz).symm
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover _ h
  refine t.finite_toSet.subset fun y hy => ?_
  obtain ⟨x, hxt, hx⟩ := mem_iUnion₂.1 (ht.ge (mem_univ y))
  by_contra hyt
  exact hy (hx fun h => hyt (h ▸ hxt))

variable {ι : Type*} (Q : InsertionData X ι)

/-- The expansions at a marked point of the functions that are meromorphic on the surface. -/
def meromorphicExpansions (i : ι) : Subfield (LaurentSeries ℂ) where
  carrier := {c | ∃ f : X → ℂ, (∀ z, RiemannSurface.MeromorphicAt f z) ∧
    c.IsExpansionAtZero (f ∘ (Q.coord i).symm)}
  mul_mem' := fun ⟨f, hf, hc⟩ ⟨u, hu, hd⟩ =>
    ⟨f * u, fun z => (hf z).mul (hu z), hc.mul_series hd⟩
  one_mem' := ⟨1, fun z => MeromorphicAt.const 1 _, Q.isExpansionAtZero_one i⟩
  add_mem' := fun ⟨f, hf, hc⟩ ⟨u, hu, hd⟩ =>
    ⟨f + u, fun z => (hf z).add (hu z), hc.add_series hd⟩
  zero_mem' := ⟨0, fun z => MeromorphicAt.const 0 _, .of_forall fun s => by simp⟩
  neg_mem' := fun {c} ⟨f, hf, hc⟩ => ⟨(-1 : ℂ) • f,
    fun z => (MeromorphicAt.const (-1) _).smul (hf z), neg_one_smul ℂ c ▸ hc.smul_series (-1)⟩
  inv_mem' := fun c ⟨f, hf, hc⟩ => by
    rcases eq_or_ne c 0 with rfl | h0
    · rw [inv_zero]
      exact ⟨f, hf, hc⟩
    · refine ⟨f⁻¹, fun z => (hf z).inv, ?_⟩
      have h := hc.zpow_series ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero
        hc.meromorphicAt).1 (hc.meromorphicOrderAt_eq h0 ▸ WithTop.coe_ne_top)) (-1)
      simp only [zpow_neg_one] at h
      exact h

variable {κ : Type*}

/-- One factor `1 + f Eᵢⱼ`, `i ≠ j`, with the expansions of a function at several points. -/
abbrev GlobalFactor (N : ℕ) (κ : Type*) : Type _ :=
  {p : Fin N × Fin N // p.1 ≠ p.2} × (κ → LaurentSeries ℂ)

/-- The expansions of a word of functions at one of the points. -/
def wordAtPoint (w : List (GlobalFactor N κ)) (k : κ) : List (SeriesFactor N) :=
  w.map fun f => (f.1, f.2 k)

/-- The entries of the matrix of a word of global functions are global functions. -/
theorem seriesMatrix_wordAtPoint_mem {P : InsertionData X κ} {w : List (GlobalFactor N κ)}
    (hw : ∀ f ∈ w, f.2 ∈ P.expansions) (a b : Fin N) :
    (fun k => (seriesMatrix (wordAtPoint w k)).1 a b) ∈ P.expansions := by
  induction w generalizing a with
  | nil =>
    have h : ∀ k, (seriesMatrix (wordAtPoint ([] : List (GlobalFactor N κ)) k)).1 = 1 :=
      fun _ => rfl
    simp only [h]
    rcases eq_or_ne a b with rfl | hab
    · simp only [Matrix.one_apply_eq]
      exact P.one_mem_expansions
    · simp only [Matrix.one_apply_ne hab]
      exact zero_mem P.expansions
  | cons f w ih =>
    have hf := hw f List.mem_cons_self
    have hw' := fun f hf => hw f (List.mem_cons_of_mem _ hf)
    have h : ∀ k, (seriesMatrix (wordAtPoint (f :: w) k)).1 =
        Matrix.transvection f.1.1.1 f.1.1.2 (f.2 k) * (seriesMatrix (wordAtPoint w k)).1 :=
      fun _ => rfl
    simp only [h]
    rcases eq_or_ne a f.1.1.1 with rfl | ha
    · simp only [Matrix.transvection_mul_apply_same]
      exact add_mem (ih hw' _) (P.mul_mem_expansions hf (ih hw' _))
    · simp only [Matrix.transvection_mul_apply_of_ne _ _ _ _ ha]
      exact ih hw' a

/-- A function that is holomorphic near a marked point has a power series for expansion there. -/
theorem exists_vanishesBelow_expansion (P : InsertionData X κ) (k : κ) {f : X → ℂ}
    (hf : ∀ᶠ z in 𝓝 (P.point k), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z) :
    ∃ e : LaurentSeries ℂ, e.IsExpansionAtZero (f ∘ (P.coord k).symm) ∧ VanishesBelow 0 e := by
  obtain ⟨he, hsrc, hzero⟩ := P.2 k
  have ht := (P.coord k).tendsto_symm hsrc
  have h0 := (P.coord k).open_target.mem_nhds ((P.coord k).map_source hsrc)
  rw [hzero] at ht h0
  refine LaurentSeries.exists_isExpansionAtZero_of_analyticAt
    (Complex.analyticAt_iff_eventually_differentiableAt.2 ?_)
  filter_upwards [ht.eventually hf, h0] with s hs hs'
  exact mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (I' := 𝓘(ℂ)) s hs
    (((contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (n := ω) (by simp) s
      hs').mdifferentiableAt ((P.coord k).open_target.mem_nhds hs')))

/-- **Matrices of functions with one pole are words of meromorphic functions**, regular at the
other poles. -/
theorem exists_globalWord [CompactSpace X] [ConnectedSpace X] [Unique ι]
    {M : Matrix.SpecialLinearGroup (Fin N) (LaurentSeries ℂ)}
    (hM : ∀ i j, (fun _ => M.1 i j) ∈ Q.expansions) :
    ∃ (n : ℕ) (P : InsertionData X (Option (Fin n))) (w : List (GlobalFactor N (Option (Fin n)))),
      P.point none = Q.point default ∧ P.coord none = Q.coord default ∧
      (∀ f ∈ w, f.2 ∈ P.expansions) ∧ seriesMatrix (wordAtPoint w none) = M ∧
      ∀ i, seriesMatrix (wordAtPoint w (some i)) ∈ regularLoops N := by
  choose F hF hFM using hM
  obtain ⟨w₀, hw₀, rfl⟩ := exists_word_of_forall_mem (F := meromorphicExpansions Q default)
    (M := M) fun i j => ⟨F i j, fun z => Q.meromorphicOn_of_expansion (hF i j) (hFM i j) z trivial,
      hFM i j default⟩
  choose! u hu hexp using hw₀
  have hS : ((⋃ f ∈ {f | f ∈ w₀}, {z | ¬ MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (u f) z}) \
      {Q.point default}).Finite :=
    (w₀.finite_toSet.biUnion fun f hf => finite_setOf_not_mdifferentiableAt (hu f hf)).subset
      sdiff_subset
  obtain ⟨n, q, hq, hqS⟩ := hS.fin_param
  have hqQ : ∀ i, q i ≠ Q.point default := fun i h => (hqS ▸ mem_range_self i).2 h
  choose e he hsrc hzero using fun i => exists_centred_coordinate (q i)
  let P : InsertionData X (Option (Fin n)) :=
    ⟨(⟨fun k => k.elim (Q.point default) q, by
        rintro (_ | i) (_ | j) h
        · rfl
        · exact absurd h.symm (hqQ j)
        · exact absurd h (hqQ i)
        · exact congrArg some (hq h)⟩, fun k => k.elim (Q.coord default) e), by
      rintro (_ | i)
      · exact Q.2 default
      · exact ⟨he i, hsrc i, hzero i⟩⟩
  choose! c hc using fun f (hf : f ∈ w₀) (i : Fin n) => P.exists_expansion (hu f hf) (some i)
  have hw : ∀ f ∈ w₀.map fun f => ((f.1, fun k => k.elim f.2 (c f)) :
      GlobalFactor N (Option (Fin n))), f.2 ∈ P.expansions := by
    intro f' hf'
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hf'
    refine ⟨u f, fun z hz => ?_, ?_⟩
    · by_contra hd
      refine hz ?_
      by_cases hzQ : z = Q.point default
      · exact ⟨none, hzQ.symm⟩
      · obtain ⟨i, hi⟩ := (hqS.symm ▸ ⟨mem_biUnion hf hd, hzQ⟩ : z ∈ range q)
        exact ⟨some i, hi⟩
    · rintro (_ | i)
      · exact hexp f hf
      · exact hc f hf i
  set w := w₀.map fun f => ((f.1, fun k => k.elim f.2 (c f)) : GlobalFactor N (Option (Fin n)))
  have hnone : wordAtPoint w none = w₀ := List.map_map.trans (List.map_id _)
  refine ⟨n, P, w, rfl, rfl, hw, by rw [hnone], fun i => mem_regularLoops_iff.2 fun a b => ?_⟩
  choose r hr hr0 using fun i => exists_vanishesBelow_expansion P (some i) (f := F a b) <|
    eventually_of_mem (isOpen_compl_singleton.mem_nhds (hqQ i)) fun z hz => hF a b z (by
      rintro ⟨j, hj⟩
      exact hz (by rw [← hj, Unique.eq_default j]; rfl))
  have hd : (fun k => k.elim ((seriesMatrix w₀).1 a b) r : Option (Fin n) → LaurentSeries ℂ) ∈
      P.expansions := by
    refine ⟨F a b, fun z hz => hF a b z ?_, ?_⟩
    · rintro ⟨j, hj⟩
      exact hz ⟨none, by rw [← hj, Unique.eq_default j]; rfl⟩
    · rintro (_ | i)
      · exact hFM a b default
      · exact hr i
  have h := P.eq_zero_of_apply_eq_zero (sub_mem (seriesMatrix_wordAtPoint_mem hw a b) hd)
    (j := none) (by
      change (seriesMatrix (wordAtPoint w none)).1 a b - (seriesMatrix w₀).1 a b = 0
      rw [hnone, sub_self])
  have hi : (seriesMatrix (wordAtPoint w (some i))).1 a b = r i :=
    sub_eq_zero.1 (congrFun h (some i))
  exact hi ▸ hr0 i

end LaszloLoops
