/-
The limit of the integrals as sums over decompositions.
-/
import Canon.Lemmas.Jacobi.Ring.Sorted
import Canon.Lemmas.Jacobi.Ring.SumFibre
import Canon.Lemmas.Jacobi.Ring.SumRestrictCount

/-!
# The limit is the sum over decompositions

Almost everywhere the ordered decompositions of a cell are as many as the numberings of their
parts, so the integral of the form on the lines over the cell is the sum of the weights of the
decompositions with its pattern and laps, each divided by that number.  Hence the integrals on thin
rings tend to the sums over placed pieces next to diagrams of one line.

## Main results

* `Jacobi.ThinRing.Decomposition.clustered_pattern`
* `Jacobi.ThinRing.placedSum_eq_sum_patterns`
* `Jacobi.ThinRing.tendsto_knotConfigurationIntegral_circleSum`
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace Jacobi.ThinRing

open Strands TangleDiagram Diagram
open Convergence (Config configBasis)
open Invariance (vertexOf_halfEdgeEquiv)
open NamingOrbits (rotations)

/-- A piece of a list is connected to its first leg. -/
theorem linked_pieceRoot : ∀ {n : ℕ} (Q : List (Piece n)) v,
    (pieceLine Q).graph.Linked v (Sum.inr (pieceRoot Q v))
  | _, [], v => by rcases v with v | l <;> exact Empty.elim ‹_›
  | _, P :: Q, Sum.inl (Sum.inl v) =>
    Diagram.Linked.sum_inl (pieceLine Q).graph (P.connected (Sum.inl v))
  | _, P :: Q, Sum.inl (Sum.inr v) =>
    Diagram.Linked.sum_inr P.graph (linked_pieceRoot Q (Sum.inl v))
  | _, P :: Q, Sum.inr (Sum.inl l) =>
    Diagram.Linked.sum_inl (pieceLine Q).graph (P.connected (Sum.inr l))
  | _, P :: Q, Sum.inr (Sum.inr l) =>
    Diagram.Linked.sum_inr P.graph (linked_pieceRoot Q (Sum.inr l))

variable {R : RingData} {t s : ℕ} {D : Diagram (Fin t) (Fin s)}

/-- The configurations with two given vertices at one point of the base form a null set. -/
theorem volume_knotPosition_eq {v w : Fin t ⊕ Fin s} (hvw : v ≠ w) :
    volume {z : Config t s |
      Diagram.knotPosition R.base z v = Diagram.knotPosition R.base z w} = 0 := by
  have hcl : IsClosed {z : Config t s |
      Diagram.knotPosition R.base z v = Diagram.knotPosition R.base z w} :=
    isClosed_eq (Convergence.continuous_knotPosition R.base_smooth v)
      (Convergence.continuous_knotPosition R.base_smooth w)
  wlog hv : v.isLeft ∨ w.isRight generalizing v w
  · have := this hvw.symm (by simpa [eq_comm] using hcl) (by
      rcases v with v | v <;> rcases w with w | w <;> simp_all)
    simpa [eq_comm] using this
  rcases v with i | a
  · refine Pattern.volume_eq_zero_of_line hcl (0, Pi.single i (EuclideanSpace.single 0 1)) fun y =>
      Subsingleton.countable fun r hr r' hr' => ?_
    have hfix : ∀ r : ℝ, Diagram.knotPosition R.base (y + r • ((0 : Fin s → ℝ),
        Pi.single i (EuclideanSpace.single 0 1))) w = Diagram.knotPosition R.base y w := fun r => by
      rcases w with j | b
      · have : j ≠ i := fun e => hvw (by rw [e])
        simp [Diagram.knotPosition, this]
      · simp [Diagram.knotPosition]
    have h1 := hr.trans (hfix r)
    have h2 := hr'.trans (hfix r')
    simp only [Diagram.knotPosition, Sum.elim_inl, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, Pi.single_eq_same] at h1 h2
    simpa using congrArg (fun z : Space => z 0) (add_left_cancel (h1.trans h2.symm))
  · rcases w with j | b
    · simp at hv
    refine Pattern.volume_eq_zero_of_line hcl (Pattern.legDirection a) fun y =>
      (countable_range fun k : ℤ => k * (2 * Real.pi) - (y.1 a - y.1 b)).mono fun r hr => ?_
    have hba : b ≠ a := fun e => hvw (by rw [e])
    simp [Diagram.knotPosition, Pattern.legDirection, hba] at hr
    obtain ⟨k, hk⟩ := R.base_injective _ _ hr
    exact ⟨k, by simp only; linarith⟩

/-- The pattern of a decomposition of a diagram is clustered in it. -/
theorem Decomposition.clustered_pattern (δ : Decomposition R.laps t s) (h : δ.assembled = D) :
    δ.pattern.Clustered D := by
  have hG : ∀ x, D.pair (halfEdgeEquiv δ.vertexEquiv δ.legEquiv x) =
      halfEdgeEquiv δ.vertexEquiv δ.legEquiv (((pieceLine δ.pieces).graph.sum δ.rest).pair x) := by
    rw [← h]
    exact fun x => ((pieceLine δ.pieces).graph.sum δ.rest).map_pair_apply
      (halfEdgeEquiv δ.vertexEquiv δ.legEquiv) x
  have hv : ∀ x, vertexOf (halfEdgeEquiv δ.vertexEquiv δ.legEquiv x) = δ.vertexIndex (vertexOf x) :=
    vertexOf_halfEdgeEquiv δ.vertexEquiv δ.legEquiv
  refine ⟨fun v hv' => ?_, fun k v hna hk => ?_, fun v => ?_⟩
  · obtain ⟨w, rfl⟩ | ⟨w, rfl⟩ := δ.exists_vertexIndex_eq v
    · exact ⟨_, δ.anchor_pieces w⟩
    · exact absurd (δ.isLone_rest w) hv'
  · obtain ⟨w, rfl⟩ | ⟨w, rfl⟩ := δ.exists_vertexIndex_eq v
    swap
    · exact absurd (δ.anchor_rest w) hna
    obtain ⟨x, rfl⟩ := (halfEdgeEquiv δ.vertexEquiv δ.legEquiv).surjective k
    obtain ⟨y | y, rfl⟩ := (sumEquiv (pieceLine δ.pieces).V (Fin δ.verts) (pieceLine δ.pieces).L
      (Fin δ.legs)).surjective x
    · have e := pieceIndex_adj δ.pieces ((pieceLine δ.pieces).graph.adj_pair y)
      rw [hG, sum_pair_inl, hv, vertexOf_sumEquiv_inl, δ.anchor_pieces]
      rw [hv, vertexOf_sumEquiv_inl, δ.anchor_pieces] at hk
      rwa [← (pieceRoot_eq_iff δ.pieces).2 e]
    · rw [hv, vertexOf_sumEquiv_inr, δ.anchor_rest, δ.anchor_pieces] at hk
      rcases hy : vertexOf y with i | l <;> rw [hy] at hk
      · exact absurd hk Sum.inl_ne_inr
      · exact absurd (δ.legEquiv.injective (Sum.inr_injective hk)) Sum.inr_ne_inl
  · obtain ⟨w, rfl⟩ | ⟨w, rfl⟩ := δ.exists_vertexIndex_eq v
    swap
    · rw [δ.anchor_rest]
    rw [δ.anchor_pieces]
    refine Relation.ReflTransGen.lift (fun w => δ.vertexIndex (Sum.map Sum.inl Sum.inl w))
      (fun a b hab => ?_) _ _ (linked_pieceRoot δ.pieces w)
    obtain ⟨x, rfl, rfl⟩ := hab
    refine ⟨?_, halfEdgeEquiv δ.vertexEquiv δ.legEquiv (sumEquiv _ _ _ _ (Sum.inl x)), ?_, ?_⟩
    · rw [δ.anchor_pieces, δ.anchor_pieces,
        (pieceRoot_eq_iff δ.pieces).2 (pieceIndex_adj δ.pieces ((pieceLine δ.pieces).graph.adj_pair x))]
    · rw [hv, vertexOf_sumEquiv_inl]
    · rw [hG, sum_pair_inl, hv, vertexOf_sumEquiv_inl]

/-- Almost all coordinates are separated. -/
theorem ae_isSeparated (P : Pattern t s R.laps) :
    ∀ᵐ z : Config t s, Decomposition.IsSeparated P z := by
  have h1 : ∀ᵐ z : Config t s, ∀ a b : Fin s, a ≠ b → z.1 a ≠ z.1 b := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
    by_cases hab : a = b
    · exact ae_of_all _ fun z h => absurd hab h
    · refine (ae_iff.2 ?_).mono fun z hz _ => hz
      simp only [ne_eq, not_not]
      exact Pattern.volume_eq_zero_of_line
        (isClosed_eq (Pattern.differentiable_fst_apply a).continuous
          (Pattern.differentiable_fst_apply b).continuous) (Pattern.legDirection a) fun y =>
        Subsingleton.countable fun r hr r' hr' => by
          simp [Pattern.legDirection, Ne.symm hab] at hr hr'
          linarith
  have h2 : ∀ᵐ z : Config t s, ∀ a : Fin s, z.1 a ≠ 0 := ae_all_iff.2 fun a =>
    (ae_iff.2 (by simpa using Pattern.volume_coord_eq (t := t) a 0)).mono fun z hz => hz
  have h3 : ∀ᵐ z : Config t s, ∀ v w : Fin t ⊕ Fin s, v ≠ w →
      Diagram.knotPosition R.base z v ≠ Diagram.knotPosition R.base z w := by
    refine ae_all_iff.2 fun v => ae_all_iff.2 fun w => ?_
    by_cases hvw : v = w
    · exact ae_of_all _ fun z h => absurd hvw h
    refine (ae_iff.2 ?_).mono fun z hz _ => hz
    simp only [ne_eq, not_not]
    exact volume_knotPosition_eq hvw
  filter_upwards [h1, h2, h3] with z g1 g2 g3
  exact ⟨fun a b _ _ e => by_contra fun h => g1 a b h e, g2,
    fun v w _ _ e => by_contra fun h => g3 v w h e⟩

/-- The configurations of an ordered decomposition in the cell. -/
theorem measurableSet_isOrdered (δ : Decomposition R.laps t s) :
    MeasurableSet {z : Config t s | δ.IsOrdered z} := by
  have hm : ∀ i, Measurable fun z : Config t s =>
      parameters (fun P => movingPieceParameter P) δ.pieces (δ.coordinates z).1 i := fun i => by
    unfold parameters movingPieceParameter
    exact (measurable_pi_apply _).comp ((measurable_pi_apply i).comp
      (measurable_fst.comp δ.coordinates.measurable))
  have hk : ∀ l, Measurable fun z : Config t s => (δ.coordinates z).2.1 l := fun l =>
    ((measurable_pi_apply l).comp measurable_fst).comp (measurable_snd.comp δ.coordinates.measurable)
  have e : {z : Config t s | δ.IsOrdered z} =
      ((⋂ (i) (j) (_ : i < j),
          {z | parameters (fun P => movingPieceParameter P) δ.pieces (δ.coordinates z).1 i <
            parameters (fun P => movingPieceParameter P) δ.pieces (δ.coordinates z).1 j}) ∩
        ⋂ (i) (j) (_ : i < j), {z | (δ.coordinates z).2.1 i < (δ.coordinates z).2.1 j}) ∩
      {_z | ∀ l l', pieceIndex δ.pieces (Sum.inr l) = pieceIndex δ.pieces (Sum.inr l') →
        legNumber δ.pieces l < legNumber δ.pieces l' →
          δ.legEquiv (Sum.inl l) < δ.legEquiv (Sum.inl l')} := by
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    exact ⟨fun h => ⟨⟨fun i j hij => h.pieces hij, fun i j hij => h.rest hij⟩, h.legs⟩,
      fun h => ⟨fun i j hij => h.1.1 i j hij, fun i j hij => h.1.2 i j hij, h.2⟩⟩
  rw [e]
  exact ((MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt (hm i) (hm j)).inter (MeasurableSet.iInter fun i => MeasurableSet.iInter
        fun j => MeasurableSet.iInter fun _ => measurableSet_lt (hk i) (hk j))).inter
    (MeasurableSet.const _)

/-- Up to a null set the configurations of a decomposition are those of its cell where it is
ordered. -/
theorem lineSet_ae_eq (δ : Decomposition R.laps t s) :
    δ.lineSet =ᵐ[volume] ({z | δ.IsOrdered z} ∩ δ.pattern.lineDomain δ.legColour : Set (Config t s)) := by
  refine eventuallyEq_set.2 ?_
  filter_upwards [ae_isSeparated δ.pattern] with z hz
  exact δ.mem_lineSet_iff hz

open Classical in
/-- **One cell.**  The weights of the decompositions with a pattern and laps, divided by the numbers
of numberings, add up to the integral over the cell. -/
theorem sum_setIntegral_lineSet {m : ℕ} (hD : D.IsLoopFree) (hl : D.IsLegLinked)
    (hm : t + s = 2 * m) {P : Pattern t s R.laps} (hP : P.Valid) (hC : P.Clustered D)
    {col : Fin s → Fin R.laps} (hcol : P.Fits col) :
    ∑ δ ∈ (decompositions R.laps m D).filter (fun δ => δ.pattern = P ∧ δ.legColour = col),
        δ.multiplicity⁻¹ * ∫ z in δ.lineSet, δ.pattern.lineDensity δ.legColour D z =
      ∫ z in P.lineDomain col, P.lineDensity col D z := by
  set F := (decompositions R.laps m D).filter fun δ => δ.pattern = P ∧ δ.legColour = col
  set S : Decomposition R.laps t s → Set (Config t s) := fun δ =>
    {z | δ.IsOrdered z} ∩ P.lineDomain col
  set L := P.lineDensity col D
  have hint := Pattern.integrableOn_lineDensity hP hcol hD hC
  have hS : ∀ δ ∈ F, ∫ z in δ.lineSet, δ.pattern.lineDensity δ.legColour D z =
      ∫ z in P.lineDomain col, (S δ).indicator L z := fun δ hδ => by
    obtain ⟨-, hp, hc⟩ := Finset.mem_filter.1 hδ
    rw [setIntegral_congr_set (lineSet_ae_eq δ), setIntegral_indicator
      ((measurableSet_isOrdered δ).inter Pattern.measurableSet_lineDomain)]
    rw [hp, hc]
    exact congrArg (fun A : Set (Config t s) => ∫ z in A, L z)
      (inter_eq_right.2 inter_subset_right).symm
  rw [Finset.sum_congr rfl fun δ hδ => by rw [hS δ hδ, ← integral_const_mul],
    ← integral_finsetSum _ fun δ _ => (hint.indicator
      ((measurableSet_isOrdered δ).inter Pattern.measurableSet_lineDomain)).const_mul _]
  refine setIntegral_congr_ae Pattern.measurableSet_lineDomain ?_
  filter_upwards [ae_isSeparated P] with z hz hzD
  set G := F.filter fun δ => δ.IsOrdered z
  have hG : (↑G : Set (Decomposition R.laps t s)) = cellDecompositions P col D z := by
    ext δ
    simp only [G, F, Finset.coe_filter, Finset.mem_filter, mem_decompositions hD hm,
      cellDecompositions, mem_ofPred_eq]
    tauto
  have hmono : ∀ a l l', P.anchor (Sum.inr l) = Sum.inr a → P.anchor (Sum.inr l') = Sum.inr a →
      l ≤ l' → col l ≤ col l' := fun a l l' _ _ h => by
    rcases h.lt_or_eq with h | rfl
    · rcases hzD.2 l l' h with h | h
      exacts [h.le, h.1.le]
    · exact le_rfl
  have hanch : ∀ {a}, a ∈ clusterLegs P → P.IsAnchor (Sum.inr a) := fun h => (mem_clusterLegs.1 h).1
  have hpieces : ∀ a ∈ clusterLegs P, {p | IsClusterPiece P col D a p}.Finite ∧
      {p | IsClusterPiece P col D a p}.ncard =
        (Nat.card {i // P.anchor (Sum.inl i) = Sum.inr a}).factorial := fun a ha =>
    finite_isClusterPiece_and_ncard hP hC hD (hanch ha) (mem_clusterLegs.1 ha).2 (hmono a)
  have hrest : {q | IsLoneRest P D z.1 q}.ncard = (Nat.card {i // P.IsLone (Sum.inl i)}).factorial :=
    (finite_isLoneRest_and_ncard hC hl fun l l' h h' e => hz.param l l'
      (Pattern.isAnchor_of_isLone hP h) (Pattern.isAnchor_of_isLone hP h') e).2
  have hcard : G.card = (∏ a ∈ clusterLegs P,
      (Nat.card {i // P.anchor (Sum.inl i) = Sum.inr a}).factorial) *
        (Nat.card {i // P.IsLone (Sum.inl i)}).factorial := by
    rw [← ncard_coe_finset, hG, ncard_cellDecompositions hP hC hcol
      (fun a ha b hb => hz.param a b (hanch ha) (hanch hb)) (fun a ha => (hpieces a ha).1), hrest,
      Finset.prod_congr rfl fun a ha => (hpieces a ha).2]
  set M : ℕ := (∏ a ∈ clusterLegs P,
    (Nat.card {i // P.anchor (Sum.inl i) = Sum.inr a}).factorial) *
      (Nat.card {i // P.IsLone (Sum.inl i)}).factorial with hM
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero
    (Finset.prod_ne_zero_iff.2 fun a _ => Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  have hval : ∀ δ ∈ F, δ.multiplicity⁻¹ * (S δ).indicator L z =
      if δ.IsOrdered z then (M : ℝ)⁻¹ * L z else 0 := fun δ hδ => by
    by_cases ho : δ.IsOrdered z
    · have hmem : δ ∈ cellDecompositions P col D z :=
        hG ▸ Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hδ, ho⟩)
      rw [if_pos ho, indicator_of_mem (show z ∈ S δ from ⟨ho, hzD⟩),
        multiplicity_of_mem_cellDecompositions hmem, hM]
      push_cast
      rfl
    · rw [if_neg ho, indicator_of_notMem (fun h => ho h.1), mul_zero]
  rw [Finset.sum_congr rfl hval, ← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hMne, one_mul]

open Classical in
/-- **The sum over decompositions is the sum over the patterns.** -/
theorem placedSum_eq_sum_patterns {m : ℕ} (hD : D.IsLoopFree) (hl : D.IsLegLinked)
    (hm : t + s = 2 * m) :
    placedSum (movingPieceDensity (deriv R.base) (lapLine R) (Ioo 0 (2 * Real.pi))) (fun P => movingPieceParameter P) 0 (2 * Real.pi)
        (fun _ _ y => y.1) (baseDensity R.base) increasingSet (List.finRange R.laps) m D =
      ∑ᶠ P ∈ {P : Pattern t s R.laps | P.Valid},
        ∫ y in P.limitDomain ∩ {y | (List.finRange s).Pairwise (P.LimitBefore y)},
          P.density D 0 y := by
  rw [placedSum_eq_sum, finsum_mem_eq_finite_toFinset_sum _ (toFinite _)]
  set V := (toFinite {P : Pattern t s R.laps | P.Valid}).toFinset
  have hV : ∀ {P : Pattern t s R.laps}, P ∈ V ↔ P.Valid := fun {P} => by simp [V]
  have hw : ∀ δ ∈ decompositions R.laps m D,
      δ.multiplicity⁻¹ * δ.weight (movingPieceDensity (deriv R.base) (lapLine R) (Ioo 0 (2 * Real.pi))) (fun P => movingPieceParameter P) 0
          (2 * Real.pi) (fun _ _ y => y.1) (baseDensity R.base) increasingSet
          (List.finRange R.laps) =
        δ.multiplicity⁻¹ * ∫ z in δ.lineSet, δ.pattern.lineDensity δ.legColour D z := fun δ hδ => by
    rw [δ.weight_eq_setIntegral ((mem_decompositions hD hm).1 hδ)]
  have hnull : ∀ δ ∈ decompositions R.laps m D, ¬δ.pattern.Valid →
      δ.multiplicity⁻¹ * ∫ z in δ.lineSet, δ.pattern.lineDensity δ.legColour D z = 0 :=
    fun δ _ hv => by
    have e : {z | δ.IsOrdered z} ∩ δ.pattern.lineDomain δ.legColour = (∅ : Set (Config t s)) :=
      eq_empty_of_forall_notMem fun z h => hv (Decomposition.valid_pattern h.1.legs)
    rw [setIntegral_congr_set (lineSet_ae_eq δ), e, setIntegral_empty, mul_zero]
  rw [Finset.sum_congr rfl hw, ← Finset.sum_filter_of_ne fun δ hδ hne =>
    (show δ.pattern.Valid from by_contra fun h => hne (hnull δ hδ h))]
  refine (Finset.sum_fiberwise_of_maps_to (g := fun δ : Decomposition R.laps t s => δ.pattern) (t := V)
    (fun δ hδ => hV.2 (Finset.mem_filter.1 hδ).2) _).symm.trans ?_
  refine Finset.sum_congr rfl fun P hP => ?_
  have hP := hV.1 hP
  by_cases hC : P.Clustered D
  · rw [Pattern.setIntegral_sorted_eq_sum hP hD hC, ← Finset.sum_fiberwise_of_maps_to
      (g := fun δ => δ.legColour) (t := Finset.univ.filter fun k => P.Fits k) fun δ hδ => ?_]
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [← sum_setIntegral_lineSet hD hl hm hP hC (Finset.mem_filter.1 hk).2]
      refine Finset.sum_congr (Finset.ext fun δ => ?_) fun _ _ => rfl
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1.1, h.1.2, h.2⟩, fun h => ⟨⟨⟨h.1, h.2.1.symm ▸ hP⟩, h.2.1⟩, h.2.2⟩⟩
    · simp only [Finset.mem_filter] at hδ
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hδ.2 ▸ δ.fits_pattern⟩
  · have hA : ¬P.Admissible D := fun h => hC (h.clustered hP)
    rw [Finset.sum_eq_zero fun δ hδ => ?_]
    · exact (Pattern.setIntegral_sorted_eq_zero_of_not_admissible hP D hD hA).symm
    · simp only [Finset.mem_filter] at hδ
      exact absurd (hδ.2 ▸ δ.clustered_pattern ((mem_decompositions hD hm).1 hδ.1.1)) hC

/-- **The integrals on thin rings tend to the sums over placed pieces next to diagrams of one
line.** -/
theorem tendsto_knotConfigurationIntegral_circleSum (R : RingData) {m : ℕ}
    (D : Diagram (Fin t) (Fin s)) (hD : D.IsLoopFree) (hl : D.IsLegLinked)
    (hm : t + s = 2 * m) :
    Tendsto (fun ε => D.knotConfigurationIntegral (ringCurve R ε)) (𝓝[>] 0)
      (𝓝 (circleSum (movingPieceDensity (deriv R.base) (lapLine R) (Ioo 0 (2 * Real.pi))) (fun P => movingPieceParameter P) 0 (2 * Real.pi)
        (fun _ _ y => y.1) (baseDensity R.base) increasingSet (List.finRange R.laps) m D)) := by
  have h := tendsto_knotConfigurationIntegral_turns R D hD
  have e : ∀ r : rotations s,
      placedSum (movingPieceDensity (deriv R.base) (lapLine R) (Ioo 0 (2 * Real.pi))) (fun P => movingPieceParameter P) 0 (2 * Real.pi)
        (fun _ _ y => y.1) (baseDensity R.base) increasingSet (List.finRange R.laps) m
        (D.map (TangleDiagram.halfEdgeEquiv (Equiv.refl _) r.1)) = _ := fun r =>
    placedSum_eq_sum_patterns ((Invariance.isLoopFree_rename_iff _ _ D).2 hD)
      (Invariance.isLegLinked_rename _ r.1 hl) hm
  unfold circleSum
  simp only [e]
  exact h

end Jacobi.ThinRing

end
