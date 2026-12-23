/-
Lifting against a pair of compact Euclidean neighbourhood retracts.
-/
import Canon.Lemmas.HomotopyFinite.GridComplex
import Canon.Lemmas.RealAlgebraic.NeighbourhoodRetract
import Canon.Lemmas.FoundationalLemmas.FixedPoints.HomotopyLifting

/-!
# Weak equivalences lift against pairs of compact neighbourhood retracts

A weak homotopy equivalence lifts up to homotopy (`LiftsUpToHomotopy`) against the pairs
(cube, boundary).  Attaching one cell at a time gives this for pairs of finite grid complexes.
A pair `A ⊆ B` of
compact neighbourhood retracts in `ι → ℝ` is, after a rescaling, a retract of a pair of complexes
up to the homotopy that moves a point to its retraction, so the property passes to `(B, A)`.

## Main result

* `FoundationalLemmas.FixedPoints.liftsUpToHomotopy_of_isNbhdRetract`: the lifting property for
  `(B, A)`.
-/

open Set Topology HomotopyFinite
open scoped unitInterval Topology.Homotopy

universe u v

noncomputable section

namespace FoundationalLemmas.FixedPoints

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {f : C(X, Y)}

/-- `LiftsUpToHomotopy` for `(P, S)` and for `(Q, P ∩ Q)` gives it for `(P ∪ Q, S)`. -/
theorem liftsUpToHomotopy_union {E : Type v} [TopologicalSpace E] {P Q R S : Set E}
    (hR : R = P ∪ Q) (hP : IsClosed P) (hQ : IsClosed Q) (hSP : S ⊆ P)
    (h₁ : LiftsUpToHomotopy f P {z : P | z.1 ∈ S})
    (h₂ : LiftsUpToHomotopy f Q {z : Q | z.1 ∈ P}) :
    LiftsUpToHomotopy f R {z : R | z.1 ∈ S} := by
  intro a b h h0 h1
  have hPR : P ⊆ R := hR ▸ subset_union_left
  have hQR : Q ⊆ R := hR ▸ subset_union_right
  let ι₁ : C({z : P | z.1 ∈ S}, {z : R | z.1 ∈ S}) :=
    ⟨fun z => ⟨⟨z.1.1, hPR z.1.2⟩, z.2⟩, by fun_prop⟩
  let ι₂ : C({z : Q | z.1 ∈ P}, P) := ⟨fun z => ⟨z.1.1, z.2⟩, by fun_prop⟩
  let bP : C(P, Y) := b.comp ⟨inclusion hPR, continuous_inclusion hPR⟩
  let bQ : C(Q, Y) := b.comp ⟨inclusion hQR, continuous_inclusion hQR⟩
  obtain ⟨c₁, Γ₁, hc₁, hΓ₁0, hΓ₁1, hΓ₁⟩ := h₁ (a.comp ι₁) bP
    (h.comp (ι₁.prodMap (ContinuousMap.id I))) (fun z => h0 (ι₁ z)) (fun z => h1 (ι₁ z))
  obtain ⟨c₂, Γ₂, hc₂, hΓ₂0, hΓ₂1, hΓ₂⟩ := h₂ (c₁.comp ι₂) bQ
    (Γ₁.comp (ι₂.prodMap (ContinuousMap.id I))) (fun z => hΓ₁0 (ι₂ z)) (fun z => hΓ₁1 (ι₂ z))
  have hcov : ∀ z : R, z.1 ∈ P ∨ z.1 ∈ Q := fun z => hR.subset z.2
  have hPc : IsClosed {z : R | z.1 ∈ P} := hP.preimage continuous_subtype_val
  have hQc : IsClosed {z : R | z.1 ∈ Q} := hQ.preimage continuous_subtype_val
  let c₁' : C({z : R | z.1 ∈ P}, X) := ⟨fun z => c₁ ⟨z.1.1, z.2⟩, by fun_prop⟩
  let c₂' : C({z : R | z.1 ∈ Q}, X) := ⟨fun z => c₂ ⟨z.1.1, z.2⟩, by fun_prop⟩
  obtain ⟨c, hcP, hcQ⟩ := DeltaGeneratedQuillen.exists_glue hPc hQc hcov c₁' c₂'
    fun z hz hz' => (hc₂ ⟨⟨z.1, hz'⟩, hz⟩).symm
  let Γ₁' : C({z : R × I | z.1.1 ∈ P}, Y) :=
    ⟨fun z => Γ₁ (⟨z.1.1.1, z.2⟩, z.1.2), by fun_prop⟩
  let Γ₂' : C({z : R × I | z.1.1 ∈ Q}, Y) :=
    ⟨fun z => Γ₂ (⟨z.1.1.1, z.2⟩, z.1.2), by fun_prop⟩
  obtain ⟨Γ, hΓP, hΓQ⟩ := DeltaGeneratedQuillen.exists_glue (hPc.preimage continuous_fst)
    (hQc.preimage continuous_fst) (fun z => hcov z.1) Γ₁' Γ₂'
    fun z hz hz' => (hΓ₂ ⟨⟨z.1.1, hz'⟩, hz⟩ z.2).symm
  refine ⟨c, Γ, fun z => (hcP ⟨z.1, hSP z.2⟩).trans (hc₁ ⟨⟨z.1.1, hSP z.2⟩, z.2⟩), fun k => ?_,
    fun k => ?_, fun z t => (hΓP ⟨(z.1, t), hSP z.2⟩).trans (hΓ₁ ⟨⟨z.1.1, hSP z.2⟩, z.2⟩ t)⟩
  · rcases hcov k with hk | hk
    · rw [hΓP ⟨(k, 0), hk⟩, hcP ⟨k, hk⟩]
      exact hΓ₁0 ⟨k.1, hk⟩
    · rw [hΓQ ⟨(k, 0), hk⟩, hcQ ⟨k, hk⟩]
      exact hΓ₂0 ⟨k.1, hk⟩
  · rcases hcov k with hk | hk
    · exact (hΓP ⟨(k, 1), hk⟩).trans (hΓ₁1 ⟨k.1, hk⟩)
    · exact (hΓQ ⟨(k, 1), hk⟩).trans (hΓ₂1 ⟨k.1, hk⟩)

variable {ι : Type} [DecidableEq ι]

/-- A cell lifts up to homotopy relative to a set that meets it in its boundary. -/
theorem liftsUpToHomotopy_cell (hf : f.IsWeakHomotopyEquiv) (c : GridCell ι) {S : Set (ι → ℝ)}
    (hS : c.carrier ∩ S = c.boundary) :
    LiftsUpToHomotopy f c.carrier {z : c.carrier | z.1 ∈ S} := by
  obtain ⟨φ, hinj, hrange, hbd⟩ := c.exists_param
  let φ' : (Fin c.free.card → I) → c.carrier := fun t => ⟨φ t, hrange ▸ mem_range_self t⟩
  have hφ : Continuous φ' := φ.continuous.subtype_mk _
  have hbij : Function.Bijective φ' := by
    refine ⟨fun s t h => hinj (congrArg Subtype.val h), fun z => ?_⟩
    obtain ⟨t, ht⟩ := hrange.ge z.2
    exact ⟨t, Subtype.ext ht⟩
  let e : (Fin c.free.card → I) ≃ₜ c.carrier :=
    hφ.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ' hbij)
  refine LiftsUpToHomotopy.of_homeomorph e.symm (fun z => ?_) (liftsUpToHomotopy_cube hf _)
  rw [← hbd]
  have hz : φ (e.symm z) = z.1 := congrArg Subtype.val (e.apply_symm_apply z)
  rw [hz, ← hS]
  exact ⟨fun h => ⟨z.2, h⟩, fun h => h.2⟩

/-- A pair of finite grid complexes has `LiftsUpToHomotopy` for a weak homotopy equivalence. -/
theorem liftsUpToHomotopy_support (hf : f.IsWeakHomotopyEquiv) {L K : Finset (GridCell ι)}
    (hL : IsComplex L) (hK : IsComplex K) (hLK : L ⊆ K) :
    LiftsUpToHomotopy f (support K) {z : support K | z.1 ∈ support L} := by
  classical
  refine induction_on_cells hL hK hLK
    (fun K' => LiftsUpToHomotopy f (support K') {z : support K' | z.1 ∈ support L}) ?_ ?_
  · intro a b h h0 h1
    let j : C(support L, {z : support L | z.1 ∈ support L}) :=
      ⟨fun z => ⟨z, z.2⟩, by fun_prop⟩
    exact ⟨a.comp j, h.comp (j.prodMap (ContinuousMap.id I)), fun z => rfl, fun k => h0 (j k),
      fun k => h1 (j k), fun z t => rfl⟩
  · intro K' c hLK' _ _ _ _ _ hinter ih
    exact liftsUpToHomotopy_union ((support_insert c K').trans (union_comm _ _))
      (isClosed_support K')
      c.isClosed_carrier (support_mono hLK') ih (liftsUpToHomotopy_cell hf c hinter)

variable [Fintype ι]

/-- A compact set has, in each scale, a complex around it within the size of a cell. -/
theorem exists_isComplex_near {A : Set (ι → ℝ)} (hA : IsCompact A) {s : ℝ} (hs : 0 < s) :
    ∃ K : Finset (GridCell ι), IsComplex K ∧ (∀ x ∈ A, s • x ∈ support K) ∧
      ∀ y ∈ support K, ∃ x ∈ A, dist (s⁻¹ • y) x ≤ s⁻¹ := by
  classical
  let cellAt : (ι → ℝ) → GridCell ι := fun x => ⟨fun i => ⌊s * x i⌋, Finset.univ⟩
  have hmem : ∀ x, s • x ∈ (cellAt x).carrier := fun x => GridCell.mem_carrier.2 fun i => by
    rw [GridCell.top_of_mem (Finset.mem_univ i)]
    push_cast
    exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  obtain ⟨C, hC⟩ := hA.isBounded.exists_norm_le
  have hfin : (cellAt '' A).Finite := by
    refine (((Finite.pi fun _ : ι => finite_Icc ⌊-(s * C)⌋ ⌊s * C⌋)).image
      fun v => (⟨v, Finset.univ⟩ : GridCell ι)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨_, fun i _ => ?_, rfl⟩
    have hxi : |x i| ≤ C := (norm_le_pi_norm x i).trans (hC x hx)
    constructor <;> apply Int.floor_le_floor <;> nlinarith [abs_le.1 hxi]
  refine ⟨hfin.toFinset.biUnion faces, fun e he d hd => ?_, fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨c, hc, hec⟩ := Finset.mem_biUnion.1 he
    exact Finset.mem_biUnion.2 ⟨c, hc, isComplex_faces c e hec d hd⟩
  · exact mem_support.2 ⟨cellAt x, Finset.mem_biUnion.2
      ⟨cellAt x, hfin.mem_toFinset.2 ⟨x, hx, rfl⟩, mem_faces.2 subset_rfl⟩, hmem x⟩
  · obtain ⟨d, hd, hyd⟩ := mem_support.1 hy
    obtain ⟨c, hc, hdc⟩ := Finset.mem_biUnion.1 hd
    obtain ⟨x, hx, rfl⟩ := hfin.mem_toFinset.1 hc
    have hdist : dist y (s • x) ≤ 1 := (dist_pi_le_iff zero_le_one).2 fun i => by
      have hy' := GridCell.mem_carrier.1 (mem_faces.1 hdc hyd) i
      have hx' := GridCell.mem_carrier.1 (hmem x) i
      rw [GridCell.top_of_mem (Finset.mem_univ i)] at hy' hx'
      push_cast at hy' hx'
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith
    refine ⟨x, hx, ?_⟩
    calc dist (s⁻¹ • y) x = dist (s⁻¹ • y) (s⁻¹ • s • x) := by
          rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
      _ = s⁻¹ * dist y (s • x) := by
          rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.2 hs.le)]
      _ ≤ s⁻¹ * 1 := mul_le_mul_of_nonneg_left hdist (inv_nonneg.2 hs.le)
      _ = s⁻¹ := mul_one _

/-- The point that has moved from `p` by at most `c` in each coordinate towards `q`. -/
def moveTowards (p q : ι → ℝ) (c : ℝ) : ι → ℝ :=
  fun i => p i + max (-c) (min c (q i - p i))

omit [DecidableEq ι] in
/-- A move by at most `c` ends within `c` of the start. -/
theorem dist_moveTowards_le (p q : ι → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    dist (moveTowards p q c) p ≤ c :=
  (dist_pi_le_iff hc).2 fun i => by
    rw [Real.dist_eq, moveTowards, add_sub_cancel_left, abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

omit [DecidableEq ι] in
/-- A move by the distance reaches the goal. -/
theorem moveTowards_dist (p q : ι → ℝ) : moveTowards p q (dist q p) = q := by
  funext i
  have h : |q i - p i| ≤ dist q p := Real.dist_eq (q i) (p i) ▸ dist_le_pi_dist q p i
  rw [moveTowards, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]
  ring

omit [DecidableEq ι] [Fintype ι] in
/-- A move by nothing stays. -/
theorem moveTowards_zero (p q : ι → ℝ) : moveTowards p q 0 = p := by
  funext i
  simp [moveTowards]

/-- **Lifting against a pair of neighbourhood retracts.**  A weak homotopy equivalence has
`LiftsUpToHomotopy` for every pair `A ⊆ B` of compact neighbourhood retracts in `ι → ℝ`. -/
theorem liftsUpToHomotopy_of_isNbhdRetract (hf : f.IsWeakHomotopyEquiv) {B A : Set (ι → ℝ)}
    (hB : IsCompact B) (hA : IsClosed A) (hAB : A ⊆ B)
    (hBr : RealAlgebraic.IsNbhdRetract B) (hAr : RealAlgebraic.IsNbhdRetract A) :
    LiftsUpToHomotopy f B {z : B | z.1 ∈ A} := by
  classical
  intro a b h h0 h1
  obtain ⟨UB, hUB, hBU, rB, hrB, hrBm, hrBid⟩ := hBr
  obtain ⟨UA, hUA, hAU, rA, hrA, hrAm, hrAid⟩ := hAr
  have hAc : IsCompact A := hB.of_isClosed_subset hA hAB
  obtain ⟨ε, hε, hεU⟩ := hAc.exists_thickening_subset_open hUB (hAB.trans hBU)
  let U : Set (ι → ℝ) := UA ∩ {x | dist x (rA x) < ε}
  have hU : IsOpen U :=
    (continuous_dist.comp_continuousOn (continuousOn_id.prodMk hrA)).isOpen_inter_preimage hUA
      isOpen_Iio
  have hAUA : A ⊆ U := fun x hx => ⟨hAU hx, by simp [hrAid hx, hε]⟩
  obtain ⟨δ₁, hδ₁, hδ₁U⟩ := hAc.exists_cthickening_subset_open hU hAUA
  obtain ⟨δ₂, hδ₂, hδ₂U⟩ := hB.exists_cthickening_subset_open hUB hBU
  set δ := min δ₁ δ₂
  have hδ0 : 0 < δ := lt_min hδ₁ hδ₂
  set s := δ⁻¹
  have hs : 0 < s := inv_pos.2 hδ0
  obtain ⟨L, hL, hAL, hLA⟩ := exists_isComplex_near hAc hs
  obtain ⟨M, hM, hBM, hMB⟩ := exists_isComplex_near hB hs
  have hinv : s⁻¹ = δ := inv_inv δ
  have hLU : ∀ y ∈ support L, s⁻¹ • y ∈ U := fun y hy => by
    obtain ⟨x, hx, hxy⟩ := hLA y hy
    exact hδ₁U (Metric.mem_cthickening_of_dist_le _ x δ₁ A hx
      (hxy.trans (hinv.trans_le (min_le_left _ _))))
  have hKU : ∀ y ∈ support (L ∪ M), s⁻¹ • y ∈ UB := fun y hy => by
    obtain ⟨c, hc, hyc⟩ := mem_support.1 hy
    rcases Finset.mem_union.1 hc with hc | hc
    · obtain ⟨x, hx, hxy⟩ := hLA y (mem_support.2 ⟨c, hc, hyc⟩)
      exact hδ₂U (Metric.mem_cthickening_of_dist_le _ x δ₂ B (hAB hx)
        (hxy.trans (hinv.trans_le (min_le_right _ _))))
    · obtain ⟨x, hx, hxy⟩ := hMB y (mem_support.2 ⟨c, hc, hyc⟩)
      exact hδ₂U (Metric.mem_cthickening_of_dist_le _ x δ₂ B hx
        (hxy.trans (hinv.trans_le (min_le_right _ _))))
  let KS : Set (ι → ℝ) := support (L ∪ M)
  let LS : Set KS := {z | z.1 ∈ support L}
  -- the retractions, on the complexes
  let pA : C(LS, {z : B | z.1 ∈ A}) :=
    ⟨fun l => ⟨⟨rA (s⁻¹ • l.1.1), hAB (hrAm (hLU _ l.2).1)⟩, hrAm (hLU _ l.2).1⟩,
      ((hrA.comp_continuous (by fun_prop) fun l : LS => (hLU _ l.2).1).subtype_mk _).subtype_mk
        _⟩
  let pB : C(KS, B) :=
    ⟨fun k => ⟨rB (s⁻¹ • k.1), hrBm (hKU _ k.2)⟩,
      (hrB.comp_continuous (by fun_prop) fun k : KS => hKU _ k.2).subtype_mk _⟩
  let d : C(LS, ℝ) := ⟨fun l => dist (s⁻¹ • l.1.1) (pA l).1.1, by fun_prop⟩
  have hd : ∀ l, d l < ε := fun l => (hLU _ l.2).2
  have hdn : ∀ l, 0 ≤ d l := fun l => dist_nonneg (x := s⁻¹ • l.1.1) (y := (pA l).1.1)
  let w : C(LS × I, ℝ) :=
    ⟨fun p => max 0 (min ((p.2 : ℝ) * (1 + d p.1) - 1) (d p.1)), by fun_prop⟩
  have hq : ∀ p : LS × I, moveTowards (pA p.1).1.1 (s⁻¹ • p.1.1.1) (w p) ∈ UB := fun p =>
    hεU (Metric.mem_thickening_iff.2 ⟨(pA p.1).1.1, (pA p.1).2,
      lt_of_le_of_lt ((dist_moveTowards_le _ _ (le_max_left _ _)).trans
        (max_le (hdn p.1) (min_le_right _ _))) (hd p.1)⟩)
  have hmove : Continuous fun p : LS × I =>
      moveTowards (pA p.1).1.1 (s⁻¹ • p.1.1.1) (w p) := by
    have hp : Continuous fun p : LS × I => (pA p.1).1.1 := continuous_subtype_val.comp
      (continuous_subtype_val.comp (pA.continuous.comp continuous_fst))
    have hx : Continuous fun p : LS × I => s⁻¹ • p.1.1.1 :=
      (continuous_const_smul s⁻¹).comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_fst))
    exact continuous_pi fun i => (continuous_pi_iff.1 hp i).add (w.continuous.neg.max
      (w.continuous.min ((continuous_pi_iff.1 hx i).sub (continuous_pi_iff.1 hp i))))
  let q : C(LS × I, B) :=
    ⟨fun p => ⟨rB (moveTowards (pA p.1).1.1 (s⁻¹ • p.1.1.1) (w p)), hrBm (hq p)⟩,
      (hrB.comp_continuous hmove hq).subtype_mk _⟩
  let g : LS × I → Y := fun p =>
    if (p.2 : ℝ) * (1 + d p.1) ≤ 1 then
      h (pA p.1, projIcc 0 1 zero_le_one ((p.2 : ℝ) * (1 + d p.1)))
    else b (q p)
  have hg : Continuous g := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop) continuous_const
      fun p hp => ?_
    rw [hp, projIcc_right]
    refine (h1 (pA p.1)).trans (congrArg b (Subtype.ext ?_))
    change (pA p.1).1.1 = rB (moveTowards _ _ (w p))
    have hw : w p = 0 := by
      change max 0 (min ((p.2 : ℝ) * (1 + d p.1) - 1) (d p.1)) = 0
      rw [hp, sub_self, min_eq_left (hdn p.1), max_self]
    rw [hw, moveTowards_zero, hrBid (pA p.1).1.2, id_eq]
  obtain ⟨c, Γ, hc, hΓ0, hΓ1, hΓ⟩ := liftsUpToHomotopy_support hf hL (hL.union hM)
    Finset.subset_union_left (a.comp pA) (b.comp pB) ⟨g, hg⟩
    (fun l => by
      change g (l, 0) = _
      simp only [g, Icc.coe_zero, zero_mul, zero_le_one, if_true, projIcc_left]
      exact h0 (pA l))
    (fun l => by
      change g (l, 1) = b (pB l)
      by_cases hl : d l = 0
      · have hx : s⁻¹ • l.1.1 = (pA l).1.1 := dist_eq_zero.1 hl
        simp only [g, Icc.coe_one, one_mul, hl, add_zero, le_refl, if_true, projIcc_right]
        refine (h1 (pA l)).trans (congrArg b (Subtype.ext ?_))
        change (pA l).1.1 = rB (s⁻¹ • l.1.1)
        rw [hx, hrBid (pA l).1.2, id_eq]
      · have hpos : 0 < d l := lt_of_le_of_ne (hdn l) (Ne.symm hl)
        simp only [g, Icc.coe_one, one_mul, if_neg (show ¬ 1 + d l ≤ 1 by linarith)]
        refine congrArg b (Subtype.ext ?_)
        change rB (moveTowards _ _ (w (l, 1))) = rB (s⁻¹ • l.1.1)
        have hw : w (l, 1) = dist (s⁻¹ • l.1.1) (pA l).1.1 := by
          change max 0 (min (((1 : I) : ℝ) * (1 + d l) - 1) (d l)) = d l
          rw [Icc.coe_one, one_mul, add_sub_cancel_left, min_self, max_eq_right hpos.le]
        rw [hw, moveTowards_dist])
  let sc : C(B, KS) :=
    ⟨fun x => ⟨s • x.1, support_mono Finset.subset_union_right (hBM _ x.2)⟩, by fun_prop⟩
  have hunscale : ∀ x : B, s⁻¹ • (sc x).1 = x.1 := fun x => inv_smul_smul₀ hs.ne' x.1
  refine ⟨c.comp sc, Γ.comp (sc.prodMap (ContinuousMap.id I)), fun z => ?_,
    fun k => hΓ0 (sc k), fun k => ?_, fun z t => ?_⟩
  · have hz : pA ⟨sc z.1, hAL _ z.2⟩ = z := Subtype.ext (Subtype.ext (by
      change rA (s⁻¹ • (sc z.1).1) = z.1.1
      rw [hunscale, hrAid z.2, id_eq]))
    exact (hc ⟨sc z.1, hAL _ z.2⟩).trans (congrArg a hz)
  · refine (hΓ1 (sc k)).trans (congrArg b (Subtype.ext ?_))
    change rB (s⁻¹ • (sc k).1) = k.1
    rw [hunscale, hrBid k.2, id_eq]
  · have hz : pA ⟨sc z.1, hAL _ z.2⟩ = z := Subtype.ext (Subtype.ext (by
      change rA (s⁻¹ • (sc z.1).1) = z.1.1
      rw [hunscale, hrAid z.2, id_eq]))
    refine (hΓ ⟨sc z.1, hAL _ z.2⟩ t).trans ?_
    have hd0 : d ⟨sc z.1, hAL _ z.2⟩ = 0 := by
      change dist (s⁻¹ • (sc z.1).1) (pA ⟨sc z.1, hAL _ z.2⟩).1.1 = 0
      rw [hz, hunscale, dist_self]
    change g (⟨sc z.1, hAL _ z.2⟩, t) = _
    simp only [g, hd0, add_zero, mul_one, t.2.2, if_true, projIcc_val, hz]

end FoundationalLemmas.FixedPoints
