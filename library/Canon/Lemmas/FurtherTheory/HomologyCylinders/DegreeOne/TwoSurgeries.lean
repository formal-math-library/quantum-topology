/-
Simultaneous surgery along two Y-graphs and representations in groups of class two.
-/
import Canon.Lemmas.FurtherTheory.HomologyCylinders.DegreeOne.CentralCorrection
import Canon.Lemmas.FurtherTheory.HomologyCylinders.DegreeOne.CentralGluing
import Canon.Lemmas.FurtherTheory.HomologyCylinders.DegreeOne.SurgeryParallels
import Canon.Lemmas.FiniteTypeFoundations.Topology.SurgeryExists

/-!
# Two surgeries

Let `M` be a cobordism with two disjoint Y-graphs.  Path transports in the complements of the two
framed links, which differ from one of `M` by central elements off the Y-graphs and are trivial on
the parallels, add up to a path transport of the result of both surgeries.

## Main results

* `FurtherTheory.HomologyCylinders.exists_transport_of_forall_central`: families of Y-graphs.
* `FurtherTheory.HomologyCylinders.exists_transport_of_pair`: two Y-graphs.
-/

open Set Metric Topology FundamentalGroup Clasper FiniteTypeFoundations
open Cobordism.InteriorPiece
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.HomologyCylinders

/-- A path transport is trivial on the parallels in the chart of a node. -/
theorem toFun_circleLoop_node {X : Type} [TopologicalSpace X] {H : Type*} [Group H]
    (τ : PathTransport X H) (F : C(nodeDomain, X)) (k : Fin 3) {l : C(Circle, X)}
    (hl : ∀ (z : Circle) (h : slotRot k (stdTube ((z : ℂ).arg, 1)) ∈ nodeDomain),
      l z = F ⟨_, h⟩) : τ.toFun (circleLoop l) = 1 := by
  have hmem : ∀ z : Circle, slotRot k (stdTube ((z : ℂ).arg, 1)) ∈ nodeDomain := fun z =>
    slotRot_stdTube_mem_chartDomain_of_norm_le_two (nl := 0) (nd := 0) (nn := 1)
      (Sum.inr (Sum.inr (0, k))) _ (by simp)
  let l' : C(Circle, nodeDomain) := ⟨fun z => ⟨_, hmem z⟩,
    ((contDiff_slotRot _).continuous.comp
      (continuous_stdTube_arg continuous_id continuous_const)).subtype_mk _⟩
  have hz : (0 : ℝ × ℂ) ∈ nodeDomain := Or.inl ⟨by simp, by simp⟩
  have : ContractibleSpace nodeDomain := StarConvex.contractibleSpace (x := (0 : ℝ × ℂ))
    (starConvex_zero_iff.2 fun p hp a h0 h1 => smul_mem_nodeDomain hp h0 h1) ⟨0, hz⟩
  have e : τ.toFun (circleLoop l) = (τ.comap F).toFun (circleLoop l') :=
    τ.toFun_congr _ _ fun s => hl _ (hmem _)
  rw [e, (τ.comap F).map_homotopic (SimplyConnectedSpace.paths_homotopic _ (Path.refl _)),
    PathTransport.map_refl]

variable {g f : ℕ} {M N : Cobordism g f} {P : M.InteriorPiece} {H : Type*} [Group H]

/-- **Simultaneous surgery.**  In the complement of the framed links of disjoint Y-graphs, let a
path transport be central on all parallels and trivial on those in the charts of the nodes.  Then
the result of the surgery on all Y-graphs has a path transport with the same values on the
boundary. -/
theorem exists_transport_of_forall_central {ι : Type} [Finite ι]
    {G : ι → GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    {U : ι → Set P.space.carrier} {κ : ∀ i, Fin (G i).numEdges × Bool → ℝ × ℂ → P.space.carrier}
    (hG : ∀ i, (G i).IsYGraph ∧ (G i).IsSurgeryTube (U i) (κ i))
    (hU : Pairwise fun i j => Disjoint (U i) (U j)) (h : M.IsSurgeryAlong P (Sigma.uncurry κ) N)
    (ρ : PathTransport (P.coreComplement (Sigma.uncurry κ)) H)
    (hcen : ∀ i x (l : C(Circle, P.coreComplement (Sigma.uncurry κ))),
      (∀ z : Circle, (l z : M.carrier) = P.map (κ i x ((z : ℂ).arg, 1))) →
        ρ.toFun (circleLoop l) ∈ Subgroup.center H)
    (hnode : ∀ i (F : C(nodeDomain, P.space.carrier)) (k : Fin 3)
      (l : C(Circle, P.coreComplement (Sigma.uncurry κ))), (∀ p, F p ∈ U i) →
        (∀ (z : Circle) (h : slotRot k (stdTube ((z : ℂ).arg, 1)) ∈ nodeDomain),
          (l z : M.carrier) = P.map (F ⟨_, h⟩)) →
        (∃ x, ∀ z : Circle, (l z : M.carrier) = P.map (κ i x ((z : ℂ).arg, 1))) →
          ρ.toFun (circleLoop l) = 1) :
    ∃ s : PathTransport N.carrier H, ∀ {x y : modelSurface g f} (q : Path x y)
      {x' y' : P.coreComplement (Sigma.uncurry κ)} (q' : Path x' y'),
      (∀ i, (q' i : M.carrier) = M.param (q i)) →
        s.toFun (q.map N.param.continuous) = ρ.toFun q' := by
  classical
  have : IsManifold (𝓡 3) 1 P.space.carrier := IsManifold.of_le (n := ∞) (by simp)
  have : T2Space M.carrier := M.isTopologicalManifold.t2Space
  have hP := P.isOrientedPiece.1
  have hκf := isFramedTubes_sigma (fun i => (hG i).2) hU
  obtain ⟨-, -, φ, ν, hreg, hmφ⟩ := h
  obtain ⟨par, hpar⟩ := exists_parallels hκf
  choose ends twist χ hat hUχ hκχ using fun i => (hG i).2
  have hpar' : ∀ i x (z : Circle), (par ⟨i, ends i x⟩ z : M.carrier) = P.map (χ i (endConstituent x)
      (slotRot (endSlot x) (stdTube ((z : ℂ).arg, 1)))) := fun i x z =>
    (hpar ⟨i, _⟩ z).trans (congrArg P.map (hκχ i x _ 1 (by simp)))
  have hloop : ∀ i x (L : Set P.space.carrier), Disjoint (U i) L →
      ∀ s, (circleLoop (par ⟨i, x⟩) s : M.carrier) ∉ P.map '' L := fun i x L hL s ⟨w, hw, e⟩ =>
    disjoint_left.1 hL ((hG i).2.apply_mem x _ (by simp))
      (hP.injective (e.trans (hpar ⟨i, x⟩ _)) ▸ hw)
  have key : ∀ S : Finset ι, ∃ ρ' : PathTransport (P.coreComplement (Sigma.uncurry κ)) H,
      (∀ {a b : P.coreComplement (Sigma.uncurry κ)} (q : Path a b),
        (∀ i ∈ S, ∀ s, (q s : M.carrier) ∉ P.map '' U i) → ρ'.toFun q = ρ.toFun q) ∧
      ∀ i ∈ S, ∀ x, ρ'.toFun (circleLoop (par ⟨i, x⟩)) = 1 := fun S => by
    induction S using Finset.induction_on with
    | empty => exact ⟨ρ, fun _ _ => rfl, by simp⟩
    | insert i S hi ih =>
      obtain ⟨ρ', h1, h2⟩ := ih
      have hi' : ∀ j ∈ S, i ≠ j := fun j hj e => hi (e ▸ hj)
      have e : ∀ x, ρ'.toFun (circleLoop (par ⟨i, x⟩)) = ρ.toFun (circleLoop (par ⟨i, x⟩)) :=
        fun x => h1 _ fun j hj => hloop i x _ (hU (hi' j hj))
      obtain ⟨ρ'', h3, h4⟩ := (hat i).exists_transport_of_central hP
        ((hat i).connected_incidenceGraph (hG i).1.2.2.2) (hG i).1.2.2.1
        (one_pos.trans_eq (hG i).1.1.symm) (E := P.coreComplement (Sigma.uncurry κ))
        (fun y hy q s e => hy (mem_iUnion.2 ⟨⟨i, ends i (Sum.inr (Sum.inr q))⟩, s,
          (congrArg P.map (hκχ i (Sum.inr (Sum.inr q)) s 0 (by simp))).trans e.symm⟩))
        (fun x => par ⟨i, ends i x⟩) (hpar' i) ρ'
        (fun x => e _ ▸ hcen i _ _ fun z => hpar ⟨i, _⟩ z) fun q => (e _).trans
          (hnode i ⟨fun p => χ i (Sum.inr (Sum.inr q.1)) p,
            ((hat i).1 (Sum.inr (Sum.inr q.1))).continuousOn.comp_continuous continuous_subtype_val
              fun p => p.2⟩ q.2 _
            (fun p => hUχ i ▸ mem_iUnion.2 ⟨Sum.inr (Sum.inr q.1), p, p.2, rfl⟩)
            (fun z h => hpar' i (Sum.inr (Sum.inr q)) z) ⟨_, fun z => hpar ⟨i, _⟩ z⟩)
      have hsup : nodeSupport (χ i) ⊆ U i := (hUχ i).symm ▸ nodeSupport_subset
      refine ⟨ρ'', fun q hq => (h3 q fun s hs => hq i (Finset.mem_insert_self i S) s
        (image_mono hsup hs)).trans (h1 q fun j hj => hq j (Finset.mem_insert_of_mem hj)),
        fun j hj x => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · obtain ⟨y, rfl⟩ := (ends j).surjective x
        exact h4 y
      · exact (h3 _ (hloop j x _ ((hU (hi' j hj).symm).mono_right hsup))).trans (h2 j hj x)
  have := Fintype.ofFinite ι
  obtain ⟨ρ', h1, h2⟩ := key Finset.univ
  obtain ⟨s, hs⟩ := hreg.exists_transport N.isTopologicalManifold (continuousOn_comp hκf)
    (comp_eq_iff hκf) rfl ρ' fun i l hl => by
      rw [show l = par i from ContinuousMap.ext fun z =>
        Subtype.ext ((hl z).trans (hpar _ z).symm)]
      exact h2 i.1 (Finset.mem_univ _) i.2
  exact ⟨s, fun q x' y' q' hq => (hs q' _ fun i => (hmφ _).symm.trans
    (congrArg φ (hq i).symm)).trans (h1 q' fun j _ i => hq i ▸ P.param_notMem_image _ _)⟩

/-- **Two surgeries.**  Let `r 0` and `r 1` be transports in the complements of the framed links of
two disjoint Y-graphs in `M`, trivial on the parallels, which differ from the transport `t` of `M`
by central elements off compact parts of the neighbourhoods of the Y-graphs.  Then the result of
both surgeries has a transport whose values on the boundary are those of `r 0 * t⁻¹ * r 1`. -/
theorem exists_transport_of_pair
    {G : Fin 2 → GraphClasper P.space.orientation (∅ : Set P.space.carrier)}
    {U : Fin 2 → Set P.space.carrier}
    {κ : ∀ i, Fin (G i).numEdges × Bool → ℝ × ℂ → P.space.carrier}
    (hG : ∀ i, (G i).IsYGraph ∧ (G i).IsSurgeryTube (U i) (κ i))
    (hU : Pairwise fun i j => Disjoint (U i) (U j)) (h : M.IsSurgeryAlong P (Sigma.uncurry κ) N)
    (hH : commutator H ≤ Subgroup.center H) (t : PathTransport M.carrier H)
    (r : ∀ i, PathTransport (P.coreComplement (κ i)) H)
    {K : Fin 2 → Set P.space.carrier} (hK : ∀ i, IsCompact (K i)) (hKU : ∀ i, K i ⊆ U i)
    (hr : ∀ i x (l : C(Circle, P.coreComplement (κ i))),
      (∀ z : Circle, (l z : M.carrier) = P.map (κ i x ((z : ℂ).arg, 1))) →
        (r i).toFun (circleLoop l) = 1)
    (hrt : ∀ i {x y : P.coreComplement (κ i)} (q : Path x y),
      (∀ s, (q s : M.carrier) ∉ P.map '' K i) → Abelianization.of ((r i).toFun q) =
        Abelianization.of (t.toFun (q.map continuous_subtype_val)))
    (bd : ∀ i, C(modelSurface g f, P.coreComplement (κ i)))
    (hbd : ∀ i p, (bd i p : M.carrier) = M.param p) :
    ∃ s : PathTransport N.carrier H, ∀ {x y : modelSurface g f} (q : Path x y),
      s.toFun (q.map N.param.continuous) = (r 0).toFun (q.map (bd 0).continuous) *
        (t.toFun (q.map M.param.continuous))⁻¹ * (r 1).toFun (q.map (bd 1).continuous) := by
  have : T2Space M.carrier := M.isTopologicalManifold.t2Space
  have hP := P.isOrientedPiece.1
  have hsub : ∀ (y : P.coreComplement (Sigma.uncurry κ)) i,
      (y : M.carrier) ∈ P.coreComplement (κ i) := fun y i hy => by
    obtain ⟨x, hx⟩ := mem_iUnion.1 hy
    exact y.2 (mem_iUnion.2 ⟨⟨i, x⟩, hx⟩)
  let inc : ∀ i, C(P.coreComplement (Sigma.uncurry κ), P.coreComplement (κ i)) := fun i =>
    ⟨fun y => ⟨y, hsub y i⟩, continuous_subtype_val.subtype_mk _⟩
  let val : C(P.coreComplement (Sigma.uncurry κ), M.carrier) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  have hopen : ∀ i,
      IsOpen {y : P.coreComplement (Sigma.uncurry κ) | (y : M.carrier) ∉ P.map '' K i} := fun i =>
    ((hK i).image hP.continuous).isClosed.isOpen_compl.preimage continuous_subtype_val
  -- the differences from `t` are central off the neighbourhoods
  have hcen : ∀ i {x y : P.coreComplement (Sigma.uncurry κ)} (q : Path x y),
      (∀ s, (q s : M.carrier) ∉ P.map '' K i) →
        ((t.comap val).toFun q)⁻¹ * ((r i).comap (inc i)).toFun q ∈ Subgroup.center H ∧
        ((r i).comap (inc i)).toFun q * ((t.comap val).toFun q)⁻¹ ∈ Subgroup.center H :=
    fun i x y q hq => by
      have e : Abelianization.of (((r i).comap (inc i)).toFun q) =
          Abelianization.of ((t.comap val).toFun q) := hrt i (q.map (inc i).continuous) hq
      constructor
      · refine hH ((QuotientGroup.eq_one_iff _).1 ?_)
        exact (map_mul Abelianization.of _ _).trans
          (by rw [map_inv, e, inv_mul_cancel]; rfl)
      · refine hH ((QuotientGroup.eq_one_iff _).1 ?_)
        exact (map_mul Abelianization.of _ _).trans
          (by rw [map_inv, e, mul_inv_cancel]; rfl)
  obtain ⟨ρ, hρ⟩ := PathTransport.exists_of_central (hopen 1) (hopen 0)
    (eq_univ_of_forall fun y => by
      by_contra hy
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hy
      obtain ⟨⟨w, hw, e⟩, w', hw', e'⟩ := hy
      exact disjoint_left.1 (hU (show (0 : Fin 2) ≠ 1 by decide)) (hKU 0 hw')
        (hP.injective (e'.trans e.symm) ▸ hKU 1 hw))
    ((r 0).comap (inc 0)) ((r 1).comap (inc 1)) (t.comap val)
    (fun q hq => (hcen 1 q hq).1) (fun q hq => (hcen 0 q hq).2)
  -- the parallels of each Y-graph lie off the neighbourhood of the other one
  have hoff : ∀ i j, i ≠ j → ∀ x (l : C(Circle, P.coreComplement (Sigma.uncurry κ))),
      (∀ z : Circle, (l z : M.carrier) = P.map (κ i x ((z : ℂ).arg, 1))) →
        ∀ s, (circleLoop l s : M.carrier) ∉ P.map '' K j := fun i j hij x l hl s ⟨w, hw, e⟩ =>
    disjoint_left.1 (hU hij) ((hG i).2.apply_mem x _ (by simp))
      (hP.injective (e.trans (hl _)) ▸ hKU j hw)
  have hone : ∀ i x (l : C(Circle, P.coreComplement (Sigma.uncurry κ))),
      (∀ z : Circle, (l z : M.carrier) = P.map (κ i x ((z : ℂ).arg, 1))) →
        ((r i).comap (inc i)).toFun (circleLoop l) = 1 := fun i x l hl =>
    ((r i).toFun_congr _ (circleLoop ((inc i).comp l)) fun _ => rfl).trans (hr i x _ hl)
  have hval : ∀ x (l : C(Circle, P.coreComplement (Sigma.uncurry κ))),
      ((∀ z : Circle, (l z : M.carrier) = P.map (κ 0 x ((z : ℂ).arg, 1))) →
        ρ.toFun (circleLoop l) = ((t.comap val).toFun (circleLoop l))⁻¹ *
          ((r 1).comap (inc 1)).toFun (circleLoop l)) := fun x l hl => by
    rw [hρ _ (.inl (hoff 0 1 (by decide) x l hl)), hone 0 x l hl, one_mul]
  have hval' : ∀ x (l : C(Circle, P.coreComplement (Sigma.uncurry κ))),
      ((∀ z : Circle, (l z : M.carrier) = P.map (κ 1 x ((z : ℂ).arg, 1))) →
        ρ.toFun (circleLoop l) = ((r 0).comap (inc 0)).toFun (circleLoop l) *
          ((t.comap val).toFun (circleLoop l))⁻¹) := fun x l hl => by
    rw [hρ _ (.inr (hoff 1 0 (by decide) x l hl)), hone 1 x l hl, mul_one]
  have hnode : ∀ i j, i ≠ j → ∀ (F : C(nodeDomain, P.space.carrier)) (k : Fin 3)
      (l : C(Circle, P.coreComplement (Sigma.uncurry κ))), (∀ p, F p ∈ U i) →
        (∀ (z : Circle) (h : slotRot k (stdTube ((z : ℂ).arg, 1)) ∈ nodeDomain),
          (l z : M.carrier) = P.map (F ⟨_, h⟩)) →
        (t.comap val).toFun (circleLoop l) = 1 ∧
          ((r j).comap (inc j)).toFun (circleLoop l) = 1 := fun i j hij F k l hF hl => by
    have hF' : ∀ p, P.map (F p) ∈ P.coreComplement (κ j) := by
      intro p hm
      obtain ⟨x, s, e⟩ := mem_iUnion.1 hm
      exact disjoint_left.1 (hU hij) (hF p) (hP.injective e ▸ (hG j).2.apply_mem x s (by simp))
    constructor
    · exact (t.toFun_congr _ (circleLoop (val.comp l)) fun _ => rfl).trans
        (toFun_circleLoop_node t ⟨fun p => P.map (F p), hP.continuous.comp F.continuous⟩ k hl)
    · exact ((r j).toFun_congr _ (circleLoop ((inc j).comp l)) fun _ => rfl).trans
        (toFun_circleLoop_node (r j) ⟨fun p => ⟨_, hF' p⟩,
          (hP.continuous.comp F.continuous).subtype_mk _⟩ k fun z h => Subtype.ext (hl z h))
  obtain ⟨s, hs⟩ := exists_transport_of_forall_central hG hU h ρ
    (fun i x l hl => by
      fin_cases i
      · exact hval x l hl ▸ (hcen 1 _ (hoff 0 1 (by decide) x l hl)).1
      · exact hval' x l hl ▸ (hcen 0 _ (hoff 1 0 (by decide) x l hl)).2)
    fun i F k l hF hl ⟨x, hx⟩ => by
      fin_cases i
      · have h := hnode 0 1 (by decide) F k l hF hl
        rw [hval x l hx, h.1, h.2, inv_one, one_mul]
      · have h := hnode 1 0 (by decide) F k l hF hl
        rw [hval' x l hx, h.1, h.2, inv_one, one_mul]
  let bdE : C(modelSurface g f, P.coreComplement (Sigma.uncurry κ)) :=
    ⟨fun y => ⟨M.param y, h.2.1 y⟩, M.param.continuous.subtype_mk _⟩
  refine ⟨s, fun q => (hs q (q.map bdE.continuous) fun _ => rfl).trans
    ((hρ _ (.inl fun i => P.param_notMem_image _ _)).trans ?_)⟩
  refine congrArg₂ _ (congrArg₂ _ ?_ rfl) ?_
  · exact (r 0).toFun_congr _ _ fun i => Subtype.ext (hbd 0 _).symm
  · exact (r 1).toFun_congr _ _ fun i => Subtype.ext (hbd 1 _).symm

end FurtherTheory.HomologyCylinders

end
