/-
The string with the vacuum label on a loop of the Walker–Wang model.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.Assembly
import Canon.Lemmas.FusionTheory.WalkerWang.VertexIdentities
import Canon.Lemmas.FusionTheory.WalkerWang.VisitUnitary

/-!
# The string with the vacuum label

At each visit of a loop the vacuum string changes nothing, so on the configurations that are
admissible at the vertices of the loop it is the identity, and it vanishes on all others.

## Main results

* `FusionTheory.walkerWangLoopOp_one`: `B_p^1` is the projection onto the configurations that are
  admissible along the loop.
-/

-- the sums over configurations need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FusionTheory

open CombinatorialMapB

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {T : FusionTheory M} {Γ : CombinatorialMapB D V E F}
  {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*} {L : Γ.PlaquetteSystem P}
  (B : T.Braiding) (hΓ : Γ.IsTrivalent)
include hΓ

omit hΓ [DecidableEq V] [Fintype V] [Fintype E] in
/-- A dart of an edge of the loop is the entry or the exit of a visit. -/
theorem exists_visit_of_edge_mem {p : P} {d : D} (h : Γ.edge d ∈ loopEdges Γ L p) :
    ∃ i, i < L.visitCount p ∧
      (d = (L.entryPoint p i).1 ∨ d = (L.exitPoint (L.entryPoint p i)).1) := by
  obtain ⟨x, hx, hx0, he⟩ := exists_of_mem_loopEdges h
  obtain ⟨i, hi, rfl⟩ := L.exists_entryPoint_eq hx hx0
  rcases (Γ.edge_eq_iff _ _).1 he with hd | hd
  · exact ⟨i, hi, Or.inl hd⟩
  obtain ⟨n, hn⟩ : ∃ n, L.visitCount p = n + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (L.visitCount_pos p)).symm⟩
  obtain ⟨k, hk⟩ : ∃ k : Fin (n + 1), k + 1 = ⟨i, hn ▸ hi⟩ := ⟨_, sub_add_cancel _ 1⟩
  refine ⟨k, hn.symm ▸ k.isLt, Or.inr ?_⟩
  have h' := edge_exitPoint_entryPoint (L := L) hn k
  rw [hk] at h'
  rcases (Γ.edge_eq_iff _ _).1 h'.symm with e | e
  · exact absurd e.symm (L.dart_ne_exitPoint_dart hx (L.entryPoint_mem_loop p _) hx0
      (L.entryPoint_side p _))
  · exact hd.trans e.symm

omit [Fintype V] [Fintype E] in
/-- The loop runs along the edges of two darts at a vertex that it passes. -/
theorem edge_mem_loopEdges_iff {p : P} {i : ℕ} (hi : i < L.visitCount p) {d : D}
    (hd : Γ.vert d = Γ.vert (L.entryPoint p i).1) :
    Γ.edge d ∈ loopEdges Γ L p ↔
      d = (L.entryPoint p i).1 ∨ d = (L.exitPoint (L.entryPoint p i)).1 := by
  constructor
  · intro h
    obtain ⟨k, hk, hdk⟩ := exists_visit_of_edge_mem h
    have hv : Γ.vert (L.entryPoint p k).1 = Γ.vert (L.entryPoint p i).1 := by
      rcases hdk with rfl | rfl
      · exact hd
      · rwa [L.vert_exitPoint (L.entryPoint_side p k)] at hd
    obtain rfl : k = i :=
      (existsUnique_visit hΓ (vert_entryPoint_mem p i)).unique ⟨hk, hv⟩ ⟨hi, rfl⟩
    exact hdk
  · rintro (rfl | rfl)
    · exact edge_mem_loopEdges (L.entryPoint_mem_loop p i) (L.entryPoint_side p i)
    · rw [← L.edge_nextEntry (L.entryPoint_side p i)]
      exact edge_mem_loopEdges (L.nextEntry_mem_loop (L.entryPoint_mem_loop p i))
        (L.visitLength_spec (L.entryPoint_side p i)).2

omit hΓ [Fintype V] [Fintype E] in
/-- The loop runs along no edge at a vertex that it does not pass. -/
theorem edge_notMem_loopEdges {p : P} {d : D} (hd : Γ.vert d ∉ plaquetteVertices Γ L p) :
    Γ.edge d ∉ loopEdges Γ L p := fun h => by
  obtain ⟨i, -, rfl | rfl⟩ := exists_visit_of_edge_mem h
  · exact hd (vert_entryPoint_mem p i)
  · exact hd (by rw [L.vert_exitPoint (L.entryPoint_side p i)]; exact vert_entryPoint_mem p i)

omit hΓ in
/-- The junctions of the vacuum string along the loop in a configuration. -/
noncomputable def vacuumBonds (c : (x : E ⊕ V) → T.SiteBasis Γ x) (p : P) (e : E) :
    Option (Σ a b c, T.V a b c) :=
  if e ∈ loopEdges Γ L p then some (T.unitJunction (T.dartLabel Γ c (b.1 e))) else none

omit [Fintype V] [Fintype E] in
/-- The local tensor of the vacuum string at the bonds of a configuration. -/
theorem loopTensor_one_vacuumBonds {p : P} {c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (hc : ∀ v ∈ plaquetteVertices Γ L p, T.IsAdmissibleAt Γ b.1 c v) (v : V) :
    T.loopTensor B Γ b L p T.one v (localConfig Γ b.1 c v) (localConfig Γ b.1 c v)
      (fun d => vacuumBonds (b := b) (L := L) c p (Γ.edge d.1)) = 1 := by
  by_cases hv : v ∈ plaquetteVertices Γ L p
  · obtain ⟨i, ⟨hi, rfl⟩, -⟩ := existsUnique_visit hΓ hv
    set x := L.entryPoint p i
    have hx := L.entryPoint_mem_loop p i
    have hx0 := L.entryPoint_side p i
    obtain ⟨y, hy⟩ := (isAdmissibleAt_iff_exists_stateConfig b.2 hΓ c _).1 (hc _ hv)
    have hlab : ∀ (d : D), Γ.vert d = Γ.vert x.1 →
        T.dartLabel Γ c (b.1 (Γ.edge d)) = stateLabel Γ b.1 y d :=
      fun d hd => congrFun (congrArg Prod.fst hy) ⟨d, hd⟩
    rw [loopTensor_vert_entryPoint hΓ hi, visitTensor_apply hx hx0 _ _ _ _
      (j' := T.unitJunction (stateLabel Γ b.1 y (L.exitPoint x).1))
      (j := T.unitJunction (stateLabel Γ b.1 y x.1)) fun d => ?_]
    · rw [Finset.sum_eq_single y, Finset.sum_eq_single y]
      · rw [if_pos ⟨hy.symm, hy.symm⟩, isTrivialForVacuum hΓ p x hx hx0, if_pos ⟨rfl, rfl, rfl⟩]
      · exact fun z _ hz => if_neg fun h => hz (stateConfig_injective b.2 hΓ _ (h.2.trans hy))
      · simp
      · exact fun z _ hz => Finset.sum_eq_zero fun w _ => if_neg fun h =>
          hz (stateConfig_injective b.2 hΓ _ (h.1.trans hy))
      · simp
    · unfold vacuumBonds visitBond
      by_cases ha : d.1 = x.1
      · rw [if_pos ha, if_pos ((edge_mem_loopEdges_iff hΓ hi d.2).2 (Or.inl ha)), ha, hlab _ rfl]
      by_cases hz : d.1 = (L.exitPoint x).1
      · rw [if_neg ha, if_pos hz, if_pos ((edge_mem_loopEdges_iff hΓ hi d.2).2 (Or.inr hz)), hz,
          hlab _ (L.vert_exitPoint hx0)]
      · rw [if_neg ha, if_neg hz,
          if_neg fun h => ((edge_mem_loopEdges_iff hΓ hi d.2).1 h).elim ha hz]
  · rw [loopTensor, if_neg hv, if_pos ⟨rfl, fun d =>
      if_neg (edge_notMem_loopEdges fun h => hv (by rwa [d.2] at h))⟩]

/-- The diagonal entry of the vacuum string at a configuration admissible along the loop. -/
theorem walkerWangLoopOp_one_entry_self {p : P} {c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (hc : ∀ v ∈ plaquetteVertices Γ L p, T.IsAdmissibleAt Γ b.1 c v) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (T.walkerWangLoopOp B Γ b L p T.one) c c = 1 := by
  classical
  rw [walkerWangLoopOp_eq_tensorNetwork hΓ, tensorNetwork, StarAlgEquiv.symm_apply_apply,
    Matrix.of_apply, Finset.sum_eq_single (vacuumBonds (b := b) (L := L) c p)]
  · exact Finset.prod_eq_one fun v _ => loopTensor_one_vacuumBonds B hΓ hc v
  · intro g _ hg
    by_contra hne
    refine hg (funext fun e => ?_)
    obtain ⟨d, rfl⟩ := Γ.edge_surjective e
    rcases loopTensor_ne_zero (Finset.prod_ne_zero_iff.1 hne (Γ.vert d) (Finset.mem_univ _)) with
      ⟨hv, -, hn⟩ | ⟨i, hi, hiv, y', y, j', j, -, hy, hb, hK⟩
    · rw [show g (Γ.edge d) = none from hn ⟨d, rfl⟩, vacuumBonds,
        if_neg (edge_notMem_loopEdges hv)]
    · rw [isTrivialForVacuum hΓ p _ (L.entryPoint_mem_loop p i) (L.entryPoint_side p i)] at hK
      obtain ⟨rfl, rfl, rfl⟩ := (ite_ne_right_iff.1 hK).1
      have hlab : T.dartLabel Γ c (b.1 (Γ.edge d)) = stateLabel Γ b.1 y' d :=
        (congrFun (congrArg Prod.fst hy) ⟨d, rfl⟩).symm
      rw [show g (Γ.edge d) = _ from hb ⟨d, rfl⟩, vacuumBonds, visitBond, hlab]
      by_cases ha : d = (L.entryPoint p i).1
      · rw [if_pos ha, if_pos ((edge_mem_loopEdges_iff hΓ hi hiv.symm).2 (Or.inl ha)), ha]
      by_cases hz : d = (L.exitPoint (L.entryPoint p i)).1
      · rw [if_neg ha, if_pos hz,
          if_pos ((edge_mem_loopEdges_iff hΓ hi hiv.symm).2 (Or.inr hz)), hz]
      · rw [if_neg ha, if_neg hz,
          if_neg fun h => ((edge_mem_loopEdges_iff hΓ hi hiv.symm).1 h).elim ha hz]
  · simp

/-- The vacuum string is an orthogonal projection. -/
theorem isStarProjection_walkerWangLoopOp_one (p : P) :
    IsStarProjection (T.walkerWangLoopOp B Γ b L p T.one) := by
  have h1 : T.dual T.one = T.one := (T.eq_dual_of_V_one (T.unitL T.one)).symm
  refine ⟨?_, ?_⟩
  · change _ * _ = _
    rw [walkerWangLoopOp_mul_of_local hΓ (isBondGauge_bondGauge B) (fusesAtVisits B hΓ L),
      Finset.sum_eq_single T.one (fun u _ hu => ?_) (by simp)]
    · rw [Fintype.card_eq_one_iff.2 ⟨T.unitR T.one, T.unitR_unique T.one⟩, Nat.cast_one, one_smul]
    · have : IsEmpty (T.V T.one T.one u) := ⟨fun x => hu (T.vacuum_left T.one u x).symm⟩
      rw [Fintype.card_eq_zero]
      refine ContinuousLinearMap.ext fun x => ?_
      simp
  · have h := star_walkerWangLoopOp_of_local (isBondGauge_bondGauge B) hΓ (fusesAtVisits B hΓ L)
      (isUnitaryAtVisits hΓ) (isTrivialForVacuum hΓ) (b := b) p T.one
    rwa [h1] at h

open scoped Classical in
/-- **The string with the vacuum label is the identity**: `B_p^1` fixes the configurations that
are admissible at the vertices of the loop and vanishes on the others. -/
theorem walkerWangLoopOp_one (p : P) :
    T.walkerWangLoopOp B Γ b L p T.one = Matrix.toEuclideanCLM (𝕜 := ℂ)
      (Matrix.diagonal fun c : (x : E ⊕ V) → T.SiteBasis Γ x =>
        if ∀ v ∈ plaquetteVertices Γ L p, T.IsAdmissibleAt Γ b.1 c v then (1 : ℂ) else 0) := by
  obtain ⟨hidem, hsa⟩ := isStarProjection_walkerWangLoopOp_one (b := b) (L := L) B hΓ p
  refine EquivLike.injective (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm ?_
  rw [StarAlgEquiv.symm_apply_apply]
  set W := (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (T.walkerWangLoopOp B Γ b L p T.one) with hW
  have hWW : W * W = W := by rw [hW, ← map_mul, hidem.eq]
  have hWs : W.conjTranspose = W :=
    ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm.map_star' _).symm.trans (congrArg _ hsa.star_eq)
  refine Matrix.ext fun c' c => ?_
  rw [Matrix.diagonal_apply]
  by_cases hc : ∀ v ∈ plaquetteVertices Γ L p, T.IsAdmissibleAt Γ b.1 c v
  · have hcol : (W.conjTranspose * W) c c = 1 := by
      rw [hWs, hWW]
      exact walkerWangLoopOp_one_entry_self B hΓ hc
    rw [column_eq_ite hcol (walkerWangLoopOp_one_entry_self B hΓ hc) c']
    by_cases h : c' = c
    · rw [if_pos h, if_pos h, h, if_pos hc]
    · rw [if_neg h, if_neg h]
  · have h0 : W c' c = 0 := by
      by_contra hne
      refine hc fun v hv => ?_
      rw [hW, walkerWangLoopOp_eq_tensorNetwork hΓ, tensorNetwork, StarAlgEquiv.symm_apply_apply,
        Matrix.of_apply] at hne
      obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rcases loopTensor_ne_zero (Finset.prod_ne_zero_iff.1 hg v (Finset.mem_univ _)) with
        ⟨hn, -⟩ | ⟨i, -, -, y', y, j', j, -, hy, -⟩
      · exact absurd hv hn
      · exact (isAdmissibleAt_iff_exists_stateConfig b.2 hΓ c v).2 ⟨y, hy.symm⟩
    rw [h0]
    split_ifs with h hh <;> first | rfl | exact absurd (h ▸ hh) hc

end FusionTheory
