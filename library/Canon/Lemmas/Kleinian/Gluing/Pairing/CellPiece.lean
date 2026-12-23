/-
The map at infinity of two matched bent surfaces over one face of a cell.
-/
import Canon.Lemmas.Kleinian.Gluing.Pairing.Controlled
import Canon.Lemmas.Kleinian.Gluing.Pairing.CellComparable
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Cells as pieces

A face of a cell and as many orthogonal planes through it as fill up four dimensions make a piece,
on whose points the map of the bent surfaces is that of the piece.  So it is controlled there, as
are its translates by isometries, if the linear map of the piece reverses the orientation.  The
sign of that map does not change when a vertex is exchanged for a plane.

## Main definitions and results

* `Kleinian.Gluing.Pairing.IsPosed`, `Kleinian.Gluing.Pairing.IsPair`: the hypotheses on vertices
  and on a face with its planes.
* `Kleinian.Gluing.Pairing.IsReversedPair.exchange`: exchanging a vertex for a plane.
* `Kleinian.Gluing.Pairing.IsMatched.exists_controlled_of_pair`: the map over one face.
-/

open Set Filter Topology MeasureTheory
open Hyperbolic Hyperbolic.UpperHalfSpace
open scoped OnePoint ComplexConjugate

noncomputable section

namespace Kleinian.Gluing.Pairing

variable {ι V : Type*}

/-- The vertices of the cells are future causal vectors in the chamber. -/
structure IsPosed (P : RightAngledWalls ι) (S : Set (Finset V)) (pos : V → Fin 4 → ℝ) : Prop where
  /-- The vertices point to the future. -/
  future : ∀ c ∈ S, ∀ v ∈ c, 0 < pos v 0 ∧ lorentz (pos v) (pos v) ≤ 0
  /-- The vertices are in the chamber. -/
  nonneg : ∀ c ∈ S, ∀ v ∈ c, ∀ i, 0 ≤ lorentz (P.wall i).normalVector (pos v)

/-- A face of a cell with orthogonal planes through it filling up four dimensions. -/
structure IsPair (P : RightAngledWalls ι) (S : Set (Finset V)) (pos : V → Fin 4 → ℝ) (s : Finset V)
    (T : Finset ι) : Prop where
  /-- It is a face of a cell. -/
  exists_cell : ∃ c ∈ S, s ⊆ c
  /-- Four dimensions. -/
  card_add : s.card + T.card = 4
  /-- There is a plane. -/
  nonempty : T.Nonempty
  /-- The planes are orthogonal. -/
  orth : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → (P.wall i).inner (P.wall j) = 0
  /-- They contain the face. -/
  zero : ∀ v ∈ s, ∀ i ∈ T, lorentz (P.wall i).normalVector (pos v) = 0
  /-- The face has a finite vertex. -/
  timelike : ∃ v ∈ s, lorentz (pos v) (pos v) < 0

/-- A linear map reversing the orientation carries a face and its planes to the others. -/
def IsReversedPair (P P' : RightAngledWalls ι) (pos pos' : V → Fin 4 → ℝ) (s : Finset V)
    (T : Finset ι) : Prop :=
  ∃ M : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ), LinearMap.det M < 0 ∧ (∀ v ∈ s, M (pos v) = pos' v) ∧
    ∀ i ∈ T, M (P.wall i).normalVector = (P'.wall i).normalVector

/-- **Exchange.** A vertex on the positive side of a plane orthogonal to the others, which contains
the other vertices, may be exchanged for that plane. -/
theorem IsReversedPair.exchange [DecidableEq ι] [DecidableEq V] {P P' : RightAngledWalls ι}
    {pos pos' : V → Fin 4 → ℝ} {s : Finset V} {T : Finset ι} {v : V} {m : ι}
    (h : IsReversedPair P P' pos pos' (insert v s) T)
    (hv : 0 < lorentz (P.wall m).normalVector (pos v))
    (hv' : 0 < lorentz (P'.wall m).normalVector (pos' v))
    (hs : ∀ w ∈ s, lorentz (P.wall m).normalVector (pos w) = 0)
    (hs' : ∀ w ∈ s, lorentz (P'.wall m).normalVector (pos' w) = 0)
    (hT : ∀ i ∈ T, (P.wall m).inner (P.wall i) = 0)
    (hT' : ∀ i ∈ T, (P'.wall m).inner (P'.wall i) = 0) :
    IsReversedPair P P' pos pos' s (insert m T) := by
  obtain ⟨M, hdet, hM, hMT⟩ := h
  set γ := lorentz (P.wall m).normalVector (pos v)
  set γ' := lorentz (P'.wall m).normalVector (pos' v)
  set f : Module.Dual ℝ (Fin 4 → ℝ) := γ⁻¹ • lorentz (P.wall m).normalVector with hf
  set f' : Module.Dual ℝ (Fin 4 → ℝ) := γ'⁻¹ • lorentz (P'.wall m).normalVector with hf'
  refine ⟨(LinearMap.transvection f' (γ • (P'.wall m).normalVector - pos' v)).comp
    (M.comp (LinearMap.transvection f (pos v - γ • (P.wall m).normalVector))), ?_, fun w hw => ?_,
    fun i hi => ?_⟩
  · rw [LinearMap.det_comp, LinearMap.det_comp, LinearMap.transvection.det,
      LinearMap.transvection.det]
    have e : f (pos v - γ • (P.wall m).normalVector) = 0 := by
      simp [hf, Wall.lorentz_normalVector_self, γ]
    have e' : 1 + f' (γ • (P'.wall m).normalVector - pos' v) = γ / γ' := by
      simp only [hf', LinearMap.smul_apply, map_sub, map_smul, smul_eq_mul,
        Wall.lorentz_normalVector_self, mul_one]
      show 1 + (γ * γ'⁻¹ - γ'⁻¹ * γ') = γ / γ'
      rw [inv_mul_cancel₀ hv'.ne', div_eq_mul_inv]
      ring
    rw [e, e', add_zero, mul_one]
    exact mul_neg_of_pos_of_neg (div_pos hv hv') hdet
  · simp [LinearMap.transvection.apply, hf, hf', hs w hw, hs' w hw,
      hM w (Finset.mem_insert_of_mem hw)]
  · rcases Finset.mem_insert.1 hi with hi | hi
    · have hK : LinearMap.transvection f (pos v - γ • (P.wall m).normalVector)
          (P.wall m).normalVector = γ⁻¹ • pos v := by
        simp [LinearMap.transvection.apply, hf, Wall.lorentz_normalVector_self, smul_sub, smul_smul,
          inv_mul_cancel₀ hv.ne']
      rw [hi, LinearMap.comp_apply, LinearMap.comp_apply, hK, map_smul, map_smul,
        hM v (Finset.mem_insert_self v s), LinearMap.transvection.apply,
        show f' (pos' v) = 1 from inv_mul_cancel₀ hv'.ne', one_smul, add_sub_cancel, smul_smul,
        inv_mul_cancel₀ hv.ne', one_smul]
    · have e := hT i hi
      have e' := hT' i hi
      rw [Wall.inner_eq_lorentz] at e e'
      simp [LinearMap.transvection.apply, hf, hf', e, e', hMT i hi]

/-- The coordinates of a face and its planes. -/
theorem IsPair.exists_chart {P : RightAngledWalls ι} {A : Set ι} {S : Set (Finset V)}
    {pos : V → Fin 4 → ℝ} {s : Finset V} {T : Finset ι} (hp : IsPair P S pos s T)
    (h : IsComplex P A S pos) :
    ∃ e : ((s → ℝ) × (T → ℝ)) ≃ₗ[ℝ] (Fin 4 → ℝ),
      (∀ k t, e (k, t) = point pos (weights s k) - ∑ i : T, t i • (P.wall i).normalVector) ∧
      (∀ x y, lorentz (e x) (e y) =
        -cellForm pos (weights s x.1) (weights s y.1) + ∑ i, x.2 i * y.2 i) ∧
      ∀ (x : (s → ℝ) × (T → ℝ)) (j : T), lorentz (P.wall j).normalVector (e x) = -x.2 j := by
  classical
  let φ : ((s → ℝ) × (T → ℝ)) →ₗ[ℝ] (Fin 4 → ℝ) :=
    (point pos ∘ₗ weights s) ∘ₗ LinearMap.fst ℝ _ _ -
      Fintype.linearCombination ℝ (fun i : T => (P.wall i).normalVector) ∘ₗ LinearMap.snd ℝ _ _
  have hφ : ∀ k t, φ (k, t) = point pos (weights s k) - ∑ i : T, t i • (P.wall i).normalVector :=
    fun k t => by simp [φ, Fintype.linearCombination_apply]
  have hzero : ∀ (j : T) (k : s → ℝ),
      lorentz (P.wall j).normalVector (point pos (weights s k)) = 0 := fun j k => by
    rw [point_weights, map_sum]
    exact Finset.sum_eq_zero fun v _ => by rw [map_smul, hp.zero v v.2 j j.2, smul_zero]
  have hnormal : ∀ (j : T) (t : T → ℝ),
      lorentz (P.wall j).normalVector (∑ i : T, t i • (P.wall i).normalVector) = t j :=
    fun j t => by
    rw [map_sum, Finset.sum_eq_single j (fun i _ hij => ?_) fun hh => (hh (Finset.mem_univ j)).elim]
    · simp [Wall.lorentz_normalVector_self]
    · rw [map_smul, ← Wall.inner_eq_lorentz,
        hp.orth j j.2 i i.2 fun e => hij (Subtype.ext e.symm), smul_zero]
  have hval : ∀ (k : s → ℝ) (t : T → ℝ) (j : T),
      lorentz (P.wall j).normalVector (φ (k, t)) = -t j := fun k t j => by
    rw [hφ, map_sub, hzero, hnormal, zero_sub]
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨k, t⟩ hkt
    have ht : t = 0 := funext fun j => by simpa [hkt] using hval k t j
    obtain ⟨c, hc, hsc⟩ := hp.exists_cell
    rw [hφ, ht] at hkt
    exact Prod.ext (h.eq_zero_of_point_weights hc hsc (by simpa using hkt)) ht
  refine ⟨LinearMap.linearEquivOfInjective φ hinj ?_, fun k t => hφ k t, ?_,
    fun x j => hval x.1 x.2 j⟩
  · simp [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, hp.card_add]
  rintro ⟨k, t⟩ ⟨k', t'⟩
  show lorentz (φ (k, t)) (φ (k', t')) = _
  rw [hφ k t, hφ k' t', map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply]
  have h0 : ∀ (k : s → ℝ) (t : T → ℝ),
      lorentz (∑ i : T, t i • (P.wall i).normalVector) (point pos (weights s k)) = 0 :=
    fun k t => by
      rw [map_sum, LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun i _ => by rw [map_smul, LinearMap.smul_apply, hzero, smul_zero]
  have h1 : lorentz (∑ i : T, t i • (P.wall i).normalVector)
      (∑ i : T, t' i • (P.wall i).normalVector) = ∑ i, t i * t' i := by
    rw [map_sum lorentz, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, LinearMap.smul_apply, hnormal, smul_eq_mul]
  rw [cellForm_apply, h0,
    lorentz_comm (point pos (weights s k)) (∑ i : T, t' i • (P.wall i).normalVector), h0, h1]
  ring

/-- An isometry keeps future causal vectors in the future. -/
theorem lorentzMap_zero_pos (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) {v : Fin 4 → ℝ}
    (hv : lorentz v v ≤ 0) (h0 : 0 < v 0) : 0 < lorentzMap g v 0 := by
  refine zero_lt_of_lorentz_neg (y := lorentzMap g (toHyperboloid basePoint))
    (by rwa [lorentz_lorentzMap]) (by simp [lorentz_lorentzMap, lorentz_toHyperboloid_self]) ?_ ?_
  · rw [lorentzMap_toHyperboloid]
    exact (toHyperboloid_zero_pos _).le
  · rw [lorentz_lorentzMap, lorentz_comm]
    exact lorentz_neg_of_future (by simp [lorentz_toHyperboloid_self]) (toHyperboloid_zero_pos _)
      hv h0

namespace Piece

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : Type*} [Fintype κ]
  (P : Piece E κ)

/-- A piece with both surfaces moved by isometries. -/
def translate (g g₁ : UpperHalfSpace ≃ᵢ UpperHalfSpace) : Piece E κ where
  chart := P.chart.trans (lorentzMap g)
  chart' := P.chart'.trans (lorentzMap g₁)
  form := P.form
  form' := P.form'
  lorentz_chart x y := by simp [lorentz_lorentzMap, P.lorentz_chart]
  lorentz_chart' x y := by simp [lorentz_lorentzMap, P.lorentz_chart']
  cone := P.cone
  isClosed_cone := P.isClosed_cone
  smul_mem := P.smul_mem
  L := P.L
  comparable := P.comparable
  future a ha hne := lorentzMap_zero_pos g (by
    simpa [P.lorentz_chart] using P.comparable.nonneg a ha a ha) (P.future a ha hne)
  future' a ha hne := lorentzMap_zero_pos g₁ (by
    simpa [P.lorentz_chart'] using P.comparable.nonneg' a ha a ha) (P.future' a ha hne)

/-- The translated piece at a null vector. -/
theorem translate_apply (g g₁ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (v : Fin 4 → ℝ) :
    ((P.translate g g₁).chart.symm v = P.chart.symm ((lorentzMap g).symm v)) ∧
      (P.translate g g₁).map v = lorentzMap g₁ (P.map ((lorentzMap g).symm v)) :=
  ⟨rfl, rfl⟩

/-- The translated piece is over the translated points, where it is the conjugate map. -/
theorem translate_sphereMap (g g₁ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (w : OnePoint ℂ) :
    (Hyperbolic.sphereMap g w ∈ (P.translate g g₁).sphereSource ↔ w ∈ P.sphereSource) ∧
      (w ∈ P.sphereSource → (P.translate g g₁).sphereMap (Hyperbolic.sphereMap g w) =
        Hyperbolic.sphereMap g₁ (P.sphereMap w)) := by
  obtain ⟨c, hc, e⟩ := exists_nullLift_sphereMap g w
  have hsymm : (lorentzMap g).symm (nullLift (Hyperbolic.sphereMap g w)) = c⁻¹ • nullLift w := by
    rw [LinearEquiv.symm_apply_eq, _root_.map_smul, e, smul_smul, inv_mul_cancel₀ hc.ne',
      one_smul]
  refine ⟨?_, fun hw => ?_⟩
  · rw [mem_sphereSource_iff, mem_sphereSource_iff]
    have key : nullLift (Hyperbolic.sphereMap g w) ∈ (P.translate g g₁).source ↔
        c⁻¹ • nullLift w ∈ P.source := by
      simp only [source, mem_ofPred_eq, (P.translate_apply g g₁ _).1, hsymm,
        lorentz_nullLift_self, and_true]
      simp [translate, lorentz_nullLift_self]
    rw [key]
    refine ⟨fun h => ?_, fun h => P.smul_mem_source h (inv_nonneg.2 hc.le)⟩
    simpa [smul_smul, mul_inv_cancel₀ hc.ne'] using P.smul_mem_source h hc.le
  · obtain ⟨d, hd, hmap⟩ := P.exists_map_nullLift hw
    obtain ⟨r, hr, hu⟩ := unitLift_eq_smul (Hyperbolic.sphereMap g w)
    rw [sphereMap, hu, (P.translate g g₁).map_smul hr.ne', nullPoint_smul hr.ne',
      (P.translate_apply g g₁ _).2, hsymm, P.map_smul (inv_ne_zero hc.ne'), hmap,
      _root_.map_smul, _root_.map_smul, nullPoint_smul (inv_ne_zero hc.ne'),
      nullPoint_smul hd.ne', nullPoint_lorentzMap]

end Piece

/-- A controlled map stays controlled on the intersection with a closed set of null frontier. -/
theorem Controlled.inter {K : ℝ} {f F : OnePoint ℂ → OnePoint ℂ} {C D : Set (OnePoint ℂ)}
    (h : Controlled K f C) (hD : IsClosed D)
    (hfr : volume (frontier ((↑) ⁻¹' D : Set ℂ)) = 0) (hF : EqOn F f (C ∩ D)) :
    Controlled K F (C ∩ D) where
  isClosed := h.isClosed.inter hD
  continuousOn := (h.continuousOn.mono inter_subset_left).congr hF
  null_frontier := measure_mono_null ((frontier_inter_subset _ _).trans
    (union_subset_union inter_subset_left inter_subset_right))
    (measure_union_null h.null_frontier hfr)
  exists_factor := by
    obtain ⟨μ, hc, hp, hb⟩ := h.exists_factor
    refine ⟨μ, hc.mono fun z hz => ⟨hz.1.1, by rw [← hF hz.1]; exact hz.2⟩,
      fun z hz hz' => hp z hz.1 (hF hz ▸ hz'), fun z w hz hz' hw hw' => ?_⟩
    rw [hF hz, hF hw]
    exact hb z w hz.1 (hF hz ▸ hz') hw.1 (hF hw ▸ hw')
  jacobian_nonneg := h.jacobian_nonneg.mono fun z hz hint hfin hd => by
    have hev : (fun x : ℂ => conj ((F x).getD 0)) =ᶠ[𝓝 z] fun x : ℂ => conj ((f x).getD 0) := by
      filter_upwards [mem_interior_iff_mem_nhds.1 hint] with x hx
      rw [hF hx]
    rw [hev.fderiv_eq]
    exact hz (interior_mono (preimage_mono inter_subset_left) hint)
      (hF (mem_preimage.1 (interior_subset hint)) ▸ hfin) (hev.differentiableAt_iff.1 hd)

/-- The points where finitely many linear forms are nonnegative on the null vectors form a closed
set with null frontier. -/
theorem isClosed_setOf_unitLift {σ : Type*} [Finite σ] (φ : σ → (Fin 4 → ℝ) →ₗ[ℝ] ℝ)
    (hφ : ∀ i, φ i ≠ 0) :
    IsClosed {w | ∀ i, 0 ≤ φ i (unitLift w)} ∧
      volume (frontier ((↑) ⁻¹' {w | ∀ i, 0 ≤ φ i (unitLift w)} : Set ℂ)) = 0 := by
  refine ⟨?_, ?_⟩
  · simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const
      ((φ i).continuous_of_finiteDimensional.comp continuous_unitLift)
  · rw [show ((↑) ⁻¹' {w | ∀ i, 0 ≤ φ i (unitLift w)} : Set ℂ) =
        {z : ℂ | ∀ i, 0 ≤ φ i (nullLift (z : OnePoint ℂ))} from ?_]
    · exact volume_frontier_setOf_forall_nullLift φ hφ
    ext z
    obtain ⟨c, hc, e⟩ := unitLift_eq_smul (z : OnePoint ℂ)
    simp [e, mul_nonneg_iff_of_pos_left hc, -nullLift_coe]

namespace IsMatched

variable {P P' : RightAngledWalls ι} {A : Set ι} {S : Set (Finset V)}
  {pos pos' : V → Fin 4 → ℝ}

/-- **The map over one face of a cell.** A closed set holds every point of the domain with foot on
the face and components along its planes; off the domain it only has null vertices; the
map, conjugated by isometries, is controlled on its translate within any closed set with null
frontier, with a factor depending only on the comparison of the cell. -/
theorem exists_controlled_of_pair (h : IsMatched P P' A S pos pos') (hv : IsPosed P S pos)
    (hv' : IsPosed P' S pos') {L : ℝ}
    (hL : ∀ c ∈ S, Comparable L (cellForm pos) (cellForm pos') (coords {c})) {s : Finset V}
    {T : Finset ι} (hp : IsPair P S pos s T) (hp' : IsPair P' S pos' s T)
    (hrev : IsReversedPair P P' pos pos' s T) :
    ∃ C₀ : Set (OnePoint ℂ),
      C₀ ⊆ chamberDomain P A ∪
        nullPoint '' (pos '' {v | v ∈ s ∧ lorentz (pos v) (pos v) = 0}) ∧
      (∀ x ∈ chamberDomain P A, ∀ k : V →₀ ℝ, (∀ v, 0 ≤ k v) → k.support ⊆ s →
        point pos k = P.capFoot A (unitLift x) →
        Function.support (P.capWeight A (unitLift x)) ⊆ T → x ∈ C₀) ∧
      ∀ g g₁ : UpperHalfSpace ≃ᵢ UpperHalfSpace,
        0 < LinearMap.det (lorentzMap g : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) *
          LinearMap.det (lorentzMap g₁ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) →
        ∀ (F : OnePoint ℂ → OnePoint ℂ) (D : Set (OnePoint ℂ)), IsClosed D →
        volume (frontier ((↑) ⁻¹' D : Set ℂ)) = 0 →
        (∀ w ∈ C₀, Hyperbolic.sphereMap g w ∈ D → F (Hyperbolic.sphereMap g w) =
          Hyperbolic.sphereMap g₁ (pairMap P P' A S pos pos' w)) →
        Controlled (3 * L ^ 2) F (Hyperbolic.sphereMap g '' C₀ ∩ D) := by
  classical
  obtain ⟨c, hc, hsc⟩ := hp.exists_cell
  obtain ⟨e, he, heL, hval⟩ := hp.exists_chart h.left
  obtain ⟨e', he', heL', -⟩ := hp'.exists_chart h.right
  have hfut : ∀ {Q : RightAngledWalls ι} {q : V → Fin 4 → ℝ}, IsPosed Q S q →
      ∀ a : s → ℝ, (∀ v, 0 ≤ a v) → a ≠ 0 → 0 < point q (weights s a) 0 := fun hQ a ha hne => by
    obtain ⟨v, hv⟩ := Function.ne_iff.1 hne
    rw [point_weights, Finset.sum_apply]
    exact Finset.sum_pos' (fun w _ => mul_nonneg (ha w) (hQ.future c hc w (hsc w.2)).1.le)
      ⟨v, Finset.mem_univ v, mul_pos ((ha v).lt_of_ne' hv) (hQ.future c hc v (hsc v.2)).1⟩
  let Q : Piece (s → ℝ) T :=
    { chart := e
      chart' := e'
      form := (cellForm pos).compl₁₂ (weights s) (weights s)
      form' := (cellForm pos').compl₁₂ (weights s) (weights s)
      lorentz_chart := heL
      lorentz_chart' := heL'
      cone := {k | ∀ v, 0 ≤ k v}
      isClosed_cone := by
        simp only [ofPred_forall]
        exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
      smul_mem := fun a ha r hr v => mul_nonneg hr (ha v)
      L := L
      comparable := (hL c hc).comp (weights s) fun a ha => weights_mem_coords hsc ha
      future := fun a ha hne => by rw [he]; simpa using hfut hv a ha hne
      future' := fun a ha hne => by rw [he']; simpa using hfut hv' a ha hne }
  set H : Set (OnePoint ℂ) :=
    {w | ∀ i : {i : T // (i : ι) ∉ A}, 0 ≤ lorentz (P.wall i.1).normalVector (unitLift w)}
  have hmem : ∀ w ∈ Q.sphereSource ∩ H, ∃ (k : s → ℝ) (t : T → ℝ), (∀ v, 0 ≤ k v) ∧
      (∀ i, 0 ≤ t i) ∧ (∀ i : T, (i : ι) ∉ A → t i = 0) ∧
      e.symm (unitLift w) = (k, t) ∧
      unitLift w = point pos (weights s k) - ∑ i : T, t i • (P.wall i).normalVector := by
    rintro w ⟨⟨hk, ht, -⟩, hH⟩
    refine ⟨_, _, hk, ht, fun i hi => le_antisymm ?_ (ht i), (Prod.mk.eta).symm, ?_⟩
    · have h1 := hval (e.symm (unitLift w)) i
      rw [LinearEquiv.apply_symm_apply] at h1
      linarith [hH ⟨i, hi⟩]
    · rw [← he, Prod.mk.eta]
      exact (e.apply_symm_apply _).symm
  have hpos : ∀ k : s → ℝ, (∀ v, 0 ≤ k v) → ∀ i,
      0 ≤ lorentz (P.wall i).normalVector (point pos (weights s k)) := fun k hk i => by
    rw [point_weights, map_sum]
    exact Finset.sum_nonneg fun v _ => by
      rw [map_smul]; exact mul_nonneg (hk v) (hv.nonneg c hc v (hsc v.2) i)
  have hnull : ∀ w : OnePoint ℂ, lorentz (unitLift w) (unitLift w) = 0 ∧ 0 < unitLift w 0 :=
    fun w => by
      obtain ⟨r, hr, er⟩ := unitLift_eq_smul w
      rw [er]
      exact ⟨by simp [lorentz_nullLift_self], mul_pos hr (nullLift_zero_pos w)⟩
  have heq : EqOn (pairMap P P' A S pos pos') Q.sphereMap (Q.sphereSource ∩ H) := by
    intro w hw
    obtain ⟨k, t, hk, ht, htA, hsy, hX⟩ := hmem w hw
    set d : ι → ℝ := fun i => if hi : i ∈ T then -t ⟨i, hi⟩ else 0
    have hd : ∀ i : T, d i = -t i := fun i => by simp [d]
    have hd0 : ∀ i, i ∉ T.filter (· ∈ A) → d i = 0 := fun i hi => by
      rcases em (i ∈ T) with hiT | hiT
      · exact (hd ⟨i, hiT⟩).trans (neg_eq_zero.2 (htA ⟨i, hiT⟩ fun hiA =>
          hi (Finset.mem_filter.2 ⟨hiT, hiA⟩)))
      · simp [d, hiT]
    have hsum : ∀ f : ι → Fin 4 → ℝ,
        ∑ i ∈ T.filter (· ∈ A), d i • f i = -∑ i : T, t i • f i := fun f => by
      rw [Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => by rw [hd0 i hi, zero_smul],
        ← Finset.sum_coe_sort T fun i => d i • f i, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [hd, neg_smul]
    obtain ⟨hwt, hfoot⟩ := RightAngledWalls.capWeight_eq_of_eq (P := P) (A := A)
      (T := T.filter (· ∈ A)) (d := d) (Y := point pos (weights s k))
      (fun i hi => (Finset.mem_filter.1 (Finset.mem_coe.1 hi)).2)
      (fun i hi => (hd ⟨i, (Finset.mem_filter.1 hi).1⟩).trans_le (neg_nonpos.2 (ht _))) hd0
      (fun i hi j hj => hp.orth i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1)
      (fun i hi => by
        rw [point_weights, map_sum]
        exact Finset.sum_eq_zero fun v _ => by
          rw [map_smul, hp.zero v v.2 i (Finset.mem_filter.1 hi).1, smul_zero])
      (fun i _ => hpos k hk i) (by rw [hsum, ← sub_eq_add_neg]; exact hX) (hnull w).1 (hnull w).2
    have hfeet : feetMap S pos pos' (point pos (weights s k)) = point pos' (weights s k) := by
      have hkc : weights s k ∈ coords S :=
        ⟨(weights_mem_coords hsc hk).1, c, hc, (support_weights s k).trans hsc⟩
      rw [feetMap, h.left.injOn.leftInvOn_invFunOn hkc]
    have hfin : (∑ᶠ i, d i • (P'.wall i).normalVector) =
        -∑ i : T, t i • (P'.wall i).normalVector := by
      rw [finsum_eq_sum_of_support_subset _
        (s := T.filter (· ∈ A)) fun i hi => Finset.mem_coe.2 (by_contra fun hn =>
          hi (by simp [hd0 i hn])), hsum]
    show nullPoint (liftMap P P' A S pos pos' (unitLift w)) = nullPoint (Q.map (unitLift w))
    rw [liftMap, hwt, hfoot, hfeet, hfin, Piece.map,
      show Q.chart.symm (unitLift w) = (k, t) from hsy,
      show Q.chart' = e' from rfl, he']
    simp [Piece.scale, Q, cellForm_apply, neg_div_neg_eq, Finset.smul_sum, smul_smul,
      sub_eq_add_neg]
  refine ⟨Q.sphereSource ∩ H, fun w hw => ?_, fun x hx k hk hks hkY hT => ?_,
    fun g g₁ hdet F D hD hfr hF => ?_⟩
  · obtain ⟨k, t, hk, ht, htA, -, hX⟩ := hmem w hw
    obtain ⟨hn, h0⟩ := hnull w
    have hval' : ∀ i, i ∉ A → 0 ≤ lorentz (P.wall i).normalVector (unitLift w) := fun i hi => by
      rw [hX, map_sub, map_sum]
      refine sub_nonneg.2 ((Finset.sum_nonpos fun j _ => ?_).trans (hpos k hk i))
      rw [map_smul, smul_eq_mul, ← Wall.inner_eq_lorentz]
      rcases eq_or_ne (i : ι) j with hij | hij
      · rw [htA j (hij ▸ hi), zero_mul]
      · refine mul_nonpos_of_nonneg_of_nonpos (ht j) ?_
        rcases P.inner_eq_zero_or_le i j hij with h | h <;> linarith
    have hval'' : ∀ i, i ∉ A → 0 ≤ (P.wall i).idealValue w := fun i hi => not_lt.1 fun hneg =>
      (hval' i hi).not_gt ((lorentz_normalVector_neg_iff hn h0 i).2 (by
        rw [nullPoint_unitLift]; exact hneg))
    by_cases hneg : ∃ i : T, 0 < t i
    · obtain ⟨i, hi⟩ := hneg
      have hiA : (i : ι) ∈ A := by_contra fun hiA => hi.ne' (htA i hiA)
      refine .inl ⟨.inl (mem_iUnion₂.2 ⟨i, hiA, ?_⟩), hval''⟩
      rw [← nullPoint_unitLift w]
      refine (lorentz_normalVector_neg_iff hn h0 (i : ι)).1 ?_
      rw [hX, ← he, hval]
      exact neg_neg_of_pos hi
    · push Not at hneg
      have ht0 : t = 0 := funext fun i => le_antisymm (hneg i) (ht i)
      rw [ht0] at hX
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_zero] at hX
      obtain ⟨v, hv0⟩ : ∃ v, 0 < k v := by
        by_contra! hle
        rw [show k = 0 from funext fun v => le_antisymm (hle v) (hk v)] at hX
        simp [hX] at h0
      have hle : ∀ u : s, k u * lorentz (pos u) (unitLift w) ≤ 0 := fun u =>
        mul_nonpos_of_nonneg_of_nonpos (hk u) (lorentz_nonpos_of_future
          (hv.future c hc u (hsc u.2)).2 (hv.future c hc u (hsc u.2)).1.le hn.le h0.le)
      have hsum : ∑ u : s, k u * lorentz (pos u) (unitLift w) = 0 := by
        conv_rhs => rw [← hn]; enter [1, 2]; rw [hX, point_weights]
        simp [map_sum, LinearMap.sum_apply, -Finset.univ_eq_attach]
      have h1 := (Finset.sum_eq_zero_iff_of_nonpos fun u _ => hle u).1 hsum v (Finset.mem_univ v)
      rw [mul_eq_zero, or_iff_right hv0.ne', lorentz_comm] at h1
      have e := eq_smul_of_lorentz_eq_zero hn.le h0
        (hv.future c hc v (hsc v.2)).2 h1
      refine .inr ⟨pos v, mem_image_of_mem pos ⟨v.2, ?_⟩, ?_⟩
      · rw [e]
        simp [hn]
      rw [e, nullPoint_smul (div_pos (hv.future c hc v (hsc v.2)).1 h0).ne', nullPoint_unitLift]
  · have hX := unitLift_mem_capLifts hx
    set X := unitLift x
    have hrepr : e (fun v => k v, fun i => -P.capWeight A X i) = X := by
      rw [he, weights_coe hks, hkY, RightAngledWalls.capFoot_eq_sum hT,
        ← Finset.sum_coe_sort T fun i => P.capWeight A X i • (P.wall i).normalVector]
      simp [neg_smul, -Finset.univ_eq_attach]
    have hQ : Q.chart.symm X = (fun v : s => k v, fun i : T => -P.capWeight A X i) :=
      (LinearEquiv.symm_apply_eq e).2 hrepr.symm
    refine ⟨⟨?_, fun i => ?_, hX.1.1⟩, fun i => nonneg_of_mem_capLifts hX i.2⟩
    · show (Q.chart.symm X).1 ∈ Q.cone
      rw [hQ]
      exact fun v => hk v
    · show 0 ≤ (Q.chart.symm X).2 i
      rw [hQ]
      exact neg_nonneg.2 (RightAngledWalls.capWeight_nonpos _)
  · have : Nonempty T := hp.nonempty.to_subtype
    obtain ⟨M, hMdet, hMs, hMT⟩ := hrev
    have hMe : ∀ v : Fin 4 → ℝ, e' (e.symm v) = M v := fun v => by
      obtain ⟨⟨k, t⟩, rfl⟩ := e.surjective v
      rw [LinearEquiv.symm_apply_apply, he', he, map_sub, map_sum, point_weights, point_weights,
        map_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by simp [hMs i i.2]
      · exact Finset.sum_congr rfl fun i _ => by simp [hMT i i.2]
    set Q' := Q.translate g g₁
    have hdet' : LinearMap.det (Q'.chart.symm.trans Q'.chart' :
        (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) < 0 := by
      have e1 : (Q'.chart.symm.trans Q'.chart' : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) =
          (lorentzMap g₁ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)).comp
            (M.comp ((lorentzMap g).symm : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))) :=
        LinearMap.ext fun v => by simp [Q', Piece.translate, Q, hMe]
      have hne := (LinearEquiv.isUnit_det' (lorentzMap g)).ne_zero
      have hinv : LinearMap.det (lorentzMap g : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) *
          LinearMap.det ((lorentzMap g).symm : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) = 1 := by
        rw [← LinearMap.det_comp]; simp
      rw [e1, LinearMap.det_comp, LinearMap.det_comp]
      have hpos' : 0 < LinearMap.det (lorentzMap g₁ : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) *
          LinearMap.det ((lorentzMap g).symm : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) := by
        rw [← eq_inv_of_mul_eq_one_right hinv |>.symm, ← div_eq_mul_inv]
        exact div_pos_iff.2 ((mul_pos_iff.1 hdet).imp (fun h => ⟨h.2, h.1⟩) fun h => ⟨h.2, h.1⟩)
      nlinarith
    have hℓ : ∀ j : s, LinearMap.proj (R := ℝ) (φ := fun _ : s => ℝ) j ≠ 0 := fun j hj => by
      simpa using LinearMap.congr_fun hj (Pi.single j 1)
    have hctrl := Q'.controlled (fun j : s => LinearMap.proj j) rfl hℓ hdet' (f := Q'.sphereMap)
      fun _ _ => rfl
    let φ : {i : T // (i : ι) ∉ A} → (Fin 4 → ℝ) →ₗ[ℝ] ℝ := fun i =>
      lorentz (lorentzMap g (P.wall i.1).normalVector)
    have hφ : ∀ i, φ i ≠ 0 := fun i hi => by
      simpa [φ, lorentz_lorentzMap, Wall.lorentz_normalVector_self] using
        LinearMap.congr_fun hi (lorentzMap g (P.wall i.1).normalVector)
    obtain ⟨hHc, hHfr⟩ := isClosed_setOf_unitLift φ hφ
    set H' := {w | ∀ i, 0 ≤ φ i (unitLift w)}
    have hHiff : ∀ w, Hyperbolic.sphereMap g w ∈ H' ↔ w ∈ H := fun w => by
      obtain ⟨r, hr, er⟩ := exists_nullLift_sphereMap g w
      obtain ⟨a, ha, ea⟩ := unitLift_eq_smul (Hyperbolic.sphereMap g w)
      obtain ⟨b, hb, eb⟩ := unitLift_eq_smul w
      refine forall_congr' fun i => ?_
      have : φ i (nullLift (Hyperbolic.sphereMap g w)) =
          r⁻¹ * lorentz (P.wall i.1).normalVector (nullLift w) := by
        rw [show nullLift (Hyperbolic.sphereMap g w) = r⁻¹ • lorentzMap g (nullLift w) by
          rw [er, smul_smul, inv_mul_cancel₀ hr.ne', one_smul], map_smul, smul_eq_mul]
        simp [φ, lorentz_lorentzMap]
      rw [ea, eb, map_smul, map_smul, smul_eq_mul, smul_eq_mul, this,
        mul_nonneg_iff_of_pos_left ha, mul_nonneg_iff_of_pos_left (inv_pos.2 hr),
        mul_nonneg_iff_of_pos_left hb]
    have himg : Hyperbolic.sphereMap g '' (Q.sphereSource ∩ H) ∩ D =
        Q'.sphereSource ∩ (H' ∩ D) := by
      ext y
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, hyD⟩
        exact ⟨(Q.translate_sphereMap g g₁ w).1.2 hw.1, (hHiff w).2 hw.2, hyD⟩
      · rintro ⟨hy, hyH, hyD⟩
        have hy' : Hyperbolic.sphereMap g (Hyperbolic.sphereMap g⁻¹ y) = y := by
          simpa using Hyperbolic.sphereMap_inv_apply g⁻¹ y
        exact ⟨⟨Hyperbolic.sphereMap g⁻¹ y, ⟨(Q.translate_sphereMap g g₁ _).1.1 (by rwa [hy']),
          (hHiff _).1 (by rwa [hy'])⟩, hy'⟩, hyD⟩
    rw [himg]
    refine hctrl.inter (hHc.inter hD) (measure_mono_null ((frontier_inter_subset _ _).trans
      (union_subset_union inter_subset_left inter_subset_right)) (measure_union_null hHfr hfr)) ?_
    intro y hy
    rw [← himg] at hy
    obtain ⟨⟨w, hw, rfl⟩, hyD⟩ := hy
    rw [hF w hw hyD, heq hw]
    exact ((Q.translate_sphereMap g g₁ w).2 hw.1).symm

end IsMatched

end Kleinian.Gluing.Pairing
