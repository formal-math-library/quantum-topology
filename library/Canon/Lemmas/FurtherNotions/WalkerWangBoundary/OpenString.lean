/-
Open strings on the surface of a Walker–Wang model.
-/
import Canon.HigherFusion.WalkerWang.BoundaryAnyons.Statements.SurfaceString
import Canon.Lemmas.LatticeConjectures.WalkerWangExamples.RegularSystems
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.ClosedString
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.EmptyEnds
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.StringSteps
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.StringViolation
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.Subsystem

/-!
# Open strings on the surface

The operator of a string on the surface commutes with the terms of the Hamiltonian away from its
ends, and for a label other than the unit it violates the vertex terms at both ends. For the unit
label it is the projection onto the configurations that are admissible along the string.

## Main results

* `FurtherNotions.WalkerWang.SurfaceString.op_eq_tensorNetwork`: the operator of an open string is a
  network of local tensors.
* `FurtherNotions.WalkerWang.SurfaceString.commute_op_vertexProj`,
  `FurtherNotions.WalkerWang.SurfaceString.commute_op_plaquetteOp`: it commutes with the other terms.
* `FurtherNotions.WalkerWang.SurfaceString.vertexProj_op_ne`: it violates the terms at its ends.
* `FurtherNotions.WalkerWang.SurfaceString.op_one`: the string with the unit label.
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FurtherNotions.WalkerWang.SurfaceString

open CombinatorialMapB FusionTheory LatticeConjectures

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {P : Type*} {L : PlaquetteCurves Γ P} (C : SurfaceString L)

/-- The curves of the two-cells and that of the string as a plaquette system. -/
abbrev system : Γ.PlaquetteSystem (Option P) :=
  { C.curves with
    once := fun p m n h₁ h₂ h₃ => C.once p _ (C.curves.mem_loop_iff_iterate.2 ⟨m, rfl⟩) _
      (C.curves.mem_loop_iff_iterate.2 ⟨n, rfl⟩) h₁ h₂ h₃ }

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- An open string consists of the first visits of its curve, at least one and not all of them. -/
theorem exists_entryPoint_eq_stop (hC : C.stop ≠ C.curves.start none) :
    ∃ m, 0 < m ∧ m < C.system.visitCount none ∧ C.system.entryPoint none m = C.stop := by
  obtain ⟨m, hm, h⟩ := C.system.exists_entryPoint_eq (p := none) C.stop_mem C.stop_mid
  refine ⟨m, Nat.pos_of_ne_zero ?_, hm, h⟩
  rintro rfl
  exact hC h.symm

variable (T : FusionTheory M) (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir})

variable {C} in
omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- An open string follows its curve from the start up to the point at which it stops. -/
theorem points_eq_takeWhile (hC : C.stop ≠ C.curves.start none) :
    C.points = (C.curves.loop none).takeWhile fun x => x ≠ C.stop := by
  obtain ⟨n, hn⟩ : ∃ n, Function.minimalPeriod C.curves.next (C.curves.start none) = n + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (C.curves.minimalPeriod_next_pos _)).symm⟩
  rw [points, PlaquetteCurves.loop, hn, List.iterate, List.tail_cons,
    List.takeWhile_cons_of_pos (by simpa using hC.symm)]

variable {C} in
omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The points of an open string are those of its visits. -/
theorem points_eq (hC : C.stop ≠ C.curves.start none) {m : ℕ} (hm : m < C.system.visitCount none)
    (h : C.system.entryPoint none m = C.stop) :
    C.points = ((List.range m).map (C.system.entryPoint none)).flatMap C.system.visitPoints := by
  rw [points_eq_takeWhile hC, ← takeWhile_loop hm, h]
  rfl

variable {C} in
omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The vertices of an open string are those of its visits. -/
theorem vertices_eq (hC : C.stop ≠ C.curves.start none) {m : ℕ}
    (hm : m < C.system.visitCount none) (h : C.system.entryPoint none m = C.stop) :
    C.vertices = stringVertices C.system none m := by
  ext v
  simp only [vertices, points_eq hC hm h, List.mem_toFinset, List.mem_map, List.mem_flatMap,
    List.mem_range, stringVertices, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨x, ⟨_, ⟨i, hi, rfl⟩, hx⟩, rfl⟩
    exact ⟨i, hi, (C.system.vert_of_mem_visitPoints hx).symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, ⟨_, ⟨i, hi, rfl⟩, List.mem_iterate.2 ⟨0, (C.system.visitLength_spec
      (C.system.entryPoint_side none i)).1, rfl⟩⟩, rfl⟩

variable {C} in
omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- The edges along which an open string runs are those of its visits and the one at which it
stops. -/
theorem exists_edge_eq_iff (hC : C.stop ≠ C.curves.start none) {m : ℕ}
    (hm : m < C.system.visitCount none) (h : C.system.entryPoint none m = C.stop) (e : E) :
    (∃ x ∈ C.stop :: C.points, x.2.1 = false ∧ Γ.edge x.1 = e) ↔
      ∃ i ≤ m, Γ.edge (C.system.entryPoint none i).1 = e := by
  rw [points_eq hC hm h, ← h]
  simp only [List.mem_cons, exists_eq_or_imp, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨-, he⟩ | ⟨x, ⟨_, ⟨i, hi, rfl⟩, hx⟩, hx0, he⟩)
    · exact ⟨m, le_rfl, he⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_iterate.1 hx
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact ⟨i, hi.le, he⟩
      · rw [C.system.side_iterate_of_lt hj0 hj] at hx0
        exact absurd hx0 (by simp)
  · rintro ⟨i, hi, he⟩
    rcases hi.eq_or_lt with rfl | hi
    · exact Or.inl ⟨C.system.entryPoint_side none _, he⟩
    · exact Or.inr ⟨_, ⟨_, ⟨i, hi, rfl⟩, List.mem_iterate.2 ⟨0, (C.system.visitLength_spec
        (C.system.entryPoint_side none i)).1, rfl⟩⟩, C.system.entryPoint_side none _, he⟩

/-- The operator of an open string is a network of local tensors. -/
theorem op_eq_tensorNetwork (hC : C.stop ≠ C.curves.start none) {m : ℕ} (hm0 : 0 < m)
    (hm : m < C.system.visitCount none) (h : C.system.entryPoint none m = C.stop) (s : M) :
    C.op T B b s = tensorNetwork Γ b (stringTensor B b C.system none m s) := by
  classical
  have hp := points_eq hC hm h
  have hv := vertices_eq hC hm h
  have hedge : ∀ e, (∀ x ∈ C.stop :: C.points, x.2.1 = false → Γ.edge x.1 ≠ e) ↔
      ∀ i ≤ m, Γ.edge (C.system.entryPoint none i).1 ≠ e := fun e => by
    simpa only [not_exists, not_and] using not_congr (exists_edge_eq_iff hC hm h e)
  have hsteps : (C.points.flatMap fun x => C.curves.chordSteps b x (C.curves.chord x)) =
      ((((List.range m).map (C.system.entryPoint none)).flatMap C.system.visitPoints).flatMap
        fun x => FusionTheory.chordSteps Γ b C.system x (C.system.chord x)).map Sum.inl := by
    rw [hp, List.map_flatMap]
    refine List.flatMap_congr fun x hx => RegularModel.chordSteps_ofSystem C.system b none ?_
    rw [← hp, points_eq_takeWhile hC] at hx
    exact (List.takeWhile_sublist _).subset hx
  rw [tensorNetwork_stringTensor hm0 hm, op, hsteps]
  simp only [hedge]
  unfold stepMatrix
  generalize C.vertices = W at hv ⊢
  subst hv
  refine congrArg _ (congrArg _ (funext fun c' => funext fun c => if_congr Iff.rfl ?_ rfl))
  rw [← sum_stringTransfer hm]
  refine Finset.sum_congr rfl fun X' _ => Finset.sum_congr rfl fun X _ =>
    if_congr Iff.rfl (Finset.sum_congr rfl fun ψ' _ => Finset.sum_congr rfl fun ψ _ => ?_) rfl
  rw [if_pos fun h => absurd h hC, List.map_map, prod_steps_eq_stringTransfer]
  rintro ⟨w, hw⟩ (d | ⟨d, top, back⟩) hσ
  · obtain rfl : Γ.vert d = w := hσ d rfl
    ext Y' Y
    simp only [Function.comp_apply, liftAt, localStep, Matrix.of_apply, dif_pos hw]
  · ext Y' Y
    simp only [Function.comp_apply, liftAt, localStep, Matrix.of_apply]
    by_cases h : Y'.1 = Y.1
    · simp [h]
    · rw [if_neg h]
      split_ifs with h1 h2
      · exact absurd (funext fun u => if hu : u = ⟨w, hw⟩ then hu ▸ h2 else h1 u hu) h
      all_goals rfl

omit [Fintype V] [Fintype E] in
/-- The string has an end at its source and at its target alone. -/
theorem mem_stringVertices_or {m : ℕ} (hm0 : 0 < m)
    (h : C.system.entryPoint none m = C.stop) {v : V} (hs : v ≠ C.source) (ht : v ≠ C.target) :
    v ∈ stringVertices C.system none m ∨
      ∀ d, Γ.vert d = v → Γ.edge d ∉ endEdges C.system none m := by
  by_contra! hne
  obtain ⟨hv, d, rfl, hd⟩ := hne
  simp only [endEdges, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with hd | hd
  · rcases (Γ.edge_eq_iff _ _).1 hd.symm with e | e
    · exact hv (e ▸ vert_mem_stringVertices hm0)
    · exact hs (by rw [e, C.source_eq])
  · rcases (Γ.edge_eq_iff _ _).1 hd.symm with e | e
    · exact ht (by rw [e, C.target_eq, ← h])
    · obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
      rw [C.system.entryPoint_succ, C.system.nextEntry_dart (C.system.entryPoint_side none i),
        Γ.flip_flip] at e
      refine hv (e ▸ ?_)
      rw [C.system.vert_exitPoint (C.system.entryPoint_side none i)]
      exact vert_mem_stringVertices (by omega)

/-- A string commutes with the vertex terms away from its ends. -/
theorem commute_op_vertexProj (s : M) {v : V} (hs : v ≠ C.source) (ht : v ≠ C.target) :
    Commute (C.op T B b s) (T.vertexProj Γ b v) := by
  by_cases hC : C.stop = C.curves.start none
  · have hS : C.op T B b s = _ := (C.op_eq_loopOp T B b hC s).trans
      (RegularModel.loopOp_ofSystem C.system T B b none s)
    rw [hS]
    exact (commute_vertexProj_walkerWangLoopOp C.system.trivalent v none s).symm
  · obtain ⟨m, hm0, hm, h⟩ := C.exists_entryPoint_eq_stop hC
    rw [C.op_eq_tensorNetwork T B b hC hm0 hm h]
    exact (commute_vertexProj_stringTensor (C.mem_stringVertices_or hm0 h hs ht)).symm

/-- A string commutes with the terms of the two-cells that pass neither of its ends. -/
theorem commute_op_plaquetteOp (s : M) {p : P} (hs : p ∉ C.sourceCells) (ht : p ∉ C.targetCells) :
    Commute (C.op T B b s) (L.plaquetteOp T B b p) := by
  obtain ⟨f, hchord, hjoin, hstart⟩ := C.isSubsystem
  rw [C.mem_sourceCells] at hs
  rw [C.mem_targetCells] at ht
  have hL := plaquetteOp_subsystem hchord hjoin hstart T B b p
  have hv := plaquetteVertices_subsystem hchord hjoin hstart p
  rw [← hL, PlaquetteCurves.plaquetteOp]
  refine commute_smul_right (Commute.sum_right _ _ _ fun t _ => commute_smul_right ?_ _) _
  have hS : ∀ q t, C.curves.loopOp T B b q t = _ :=
    RegularModel.loopOp_ofSystem C.system T B b
  rw [hS]
  by_cases hC : C.stop = C.curves.start none
  · have hΓ := C.system.trivalent
    rw [C.op_eq_loopOp T B b hC, hS]
    exact commute_walkerWangLoopOp_of_local hΓ (isBondGauge_bondGauge B) (fusesAtVisits B hΓ _)
      (isUnitaryAtVisits hΓ) (isTrivialForVacuum hΓ) (exchangesAtEqualDarts B hΓ (by simp) s t)
      (exchangesAtOppositeDarts B hΓ (by simp) s (T.dual t))
  · obtain ⟨m, hm0, hm, h⟩ := C.exists_entryPoint_eq_stop hC
    rw [C.op_eq_tensorNetwork T B b hC hm0 hm h]
    refine commute_stringTensor_walkerWangLoopOp (by simp) s t fun v hvp =>
      C.mem_stringVertices_or hm0 h ?_ ?_
    · rintro rfl
      exact hs (hv ▸ hvp)
    · rintro rfl
      exact ht (hv ▸ hvp)

variable {T B b} in
/-- **The ends of a string are excitations.** If no two-cell passes both ends of a string, then,
with a label other than the unit, it takes a ground state to a state that violates the vertex terms
at its source and at its target. -/
theorem vertexProj_op_ne (hL : ∀ d, L.HasPassage d) (hd : Disjoint C.sourceCells C.targetCells)
    {s : M} (hs : s ≠ T.one)
    {Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} (hΩ : Ω ∈ L.groundSpace T B b)
    (h0 : Ω ≠ 0) : T.vertexProj Γ b C.source (C.op T B b s Ω) ≠ C.op T B b s Ω ∧
      T.vertexProj Γ b C.target (C.op T B b s Ω) ≠ C.op T B b s Ω := by
  obtain ⟨f, hchord, hjoin, hstart⟩ := C.isSubsystem
  have honce : ∀ q, ∀ x ∈ L.loop q, ∀ y ∈ L.loop q, x.2.1 = false → y.2.1 = false →
      Γ.edge x.1 = Γ.edge y.1 → x = y := fun q x hx y hy hx0 hy0 he => by
    have hl := loop_subsystem hchord hjoin hstart q
    exact mapPoint_injective f (C.once (some q) _ (hl ▸ List.mem_map_of_mem hx) _
      (hl ▸ List.mem_map_of_mem hy) hx0 hy0 he)
  have hapart : ∀ p, C.source ∉ L.plaquetteVertices p ∨ C.target ∉ L.plaquetteVertices p :=
    fun p => by
      rw [← C.mem_sourceCells, ← C.mem_targetCells, ← not_and_or]
      exact fun h => Set.disjoint_left.1 hd h.1 h.2
  -- a closed string has a two-cell at both ends, that of the edge at which it starts
  have hC : C.stop ≠ C.curves.start none := fun hC => by
    obtain ⟨p, y, hy, hy0, he⟩ := exists_mem_loop_edge_eq hL (C.curves.start none).1
    refine (hapart p).elim (fun h => h ?_) fun h => h ?_
    · rw [C.source_eq]
      exact vert_mem_plaquetteVertices_of_edge_eq hy hy0 ((Γ.edge_flip_apply _).trans he.symm)
    · rw [C.target_eq, hC]
      exact vert_mem_plaquetteVertices_of_edge_eq hy hy0 he.symm
  obtain ⟨m, hm0, hm, h⟩ := C.exists_entryPoint_eq_stop hC
  obtain ⟨c, hc⟩ := not_forall.1 fun h =>
    emptyPart_emptyPart_ne_zero B b hL honce hapart hΩ h0 (PiLp.ext h)
  rw [emptyPart_apply, emptyPart_apply] at hc
  obtain ⟨hcs, hc⟩ := ite_ne_right_iff.1 hc
  obtain ⟨hct, hc⟩ := ite_ne_right_iff.1 hc
  have hviol : ∀ (w : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) v c, w c ≠ 0 →
      ¬ T.IsAdmissibleAt Γ b.1 c v → T.vertexProj Γ b v w ≠ w := by
    intro w v c hw hc h
    have h := congrArg (fun f => f c) h
    simp [vertexProj, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, hc] at h
    exact hw h.symm
  have hne : C.source ≠ C.target := fun hst => by
    obtain ⟨d, hd⟩ := Γ.vert_surjective C.source
    obtain ⟨p, y, hy, hy0, he⟩ := exists_mem_loop_edge_eq hL d
    have hp := vert_mem_plaquetteVertices_of_edge_eq hy hy0 he.symm
    rw [hd] at hp
    exact (hapart p).elim (· hp) (· (hst ▸ hp))
  have hadm : ∀ c, Ω c ≠ 0 → ∀ v, T.IsAdmissibleAt Γ b.1 c v := fun c hc v => by
    by_contra hn
    refine hviol Ω v c hc hn ?_
    simp only [PlaquetteCurves.groundSpace, Submodule.mem_inf, Submodule.mem_iInf,
      LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero,
      ContinuousLinearMap.coe_coe] at hΩ
    exact hΩ.1 v
  rw [C.source_eq] at hne hcs ⊢
  rw [C.target_eq, ← h] at hne hct ⊢
  obtain ⟨c', hc', h1, h2⟩ := exists_stringTensor_apply_ne_zero (B := B) hm0 hm hs hne hadm hc
    fun d hd => dartLabel_dir_eq_one_iff.2 (hd.elim (hcs d) (hct d))
  rw [C.op_eq_tensorNetwork T B b hC hm0 hm h]
  exact ⟨hviol _ _ c' hc' h1, hviol _ _ c' hc' h2⟩

variable {T B b} in
/-- The contribution of the vacuum string along the first visits: it is one for equal
configurations that are admissible there, and zero otherwise. -/
theorem sum_visitProduct_one {S : Γ.PlaquetteSystem P} {p : P} {m : ℕ} (hm0 : 0 < m)
    (c' c : (x : E ⊕ V) → T.SiteBasis Γ x) :
    (open scoped Classical in
      if AgreeOff b S p m c' c then ∑ h : Fin (m + 1) → Σ a b c, T.V a b c,
        visitProduct B b S p T.one c' c h else 0) =
      open scoped Classical in
      if c' = c ∧ ∀ v ∈ stringVertices S p m, T.IsAdmissibleAt Γ b.1 c v then (1 : ℂ) else 0 := by
  classical
  have hΓ := S.trivalent
  have htriv := isTrivialForVacuum (B := B) (b := b) (L := S) hΓ p
  have hlab : ∀ {v : V} {y : Σ a b c, T.V a b c}, stateConfig Γ b.1 v y = localConfig Γ b.1 c v →
      ∀ d, Γ.vert d = v → stateLabel Γ b.1 y d = T.dartLabel Γ c (b.1 (Γ.edge d)) :=
    fun h d hd => congrFun (congrArg Prod.fst h) ⟨d, hd⟩
  let h₀ : Fin (m + 1) → Σ a b c, T.V a b c := fun k =>
    T.unitJunction (T.dartLabel Γ c (b.1 (Γ.edge (S.entryPoint p k).1)))
  have hne : ∀ h, visitProduct B b S p T.one c' c h ≠ 0 → ∀ i : Fin m, ∃ y,
      stateConfig Γ b.1 (Γ.vert (S.entryPoint p i).1) y = localConfig Γ b.1 c' _ ∧
      stateConfig Γ b.1 (Γ.vert (S.entryPoint p i).1) y = localConfig Γ b.1 c _ ∧
      h i.castSucc = h₀ i.castSucc ∧ h i.succ = h₀ i.succ := by
    intro h hh i
    obtain ⟨y', -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (Finset.prod_ne_zero_iff.1 hh i (Finset.mem_univ _))
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    obtain ⟨hc, hy⟩ := ite_ne_right_iff.1 hy
    rw [htriv _ (S.entryPoint_mem_loop p i) (S.entryPoint_side p i)] at hy
    obtain ⟨rfl, h1, h2⟩ := (ite_ne_right_iff.1 hy).1
    refine ⟨y', hc.1, hc.2, ?_, ?_⟩
    · rw [h1, hlab hc.2 _ rfl]
      rfl
    · rw [h2, hlab hc.2 _ (S.vert_exitPoint (S.entryPoint_side p i)), edge_exitPoint_eq]
      rfl
  by_cases hcc : c' = c ∧ ∀ v ∈ stringVertices S p m, T.IsAdmissibleAt Γ b.1 c v
  · obtain ⟨rfl, hadm⟩ := hcc
    rw [if_pos ⟨fun _ _ => rfl, fun _ _ => rfl⟩, if_pos ⟨rfl, hadm⟩, Finset.sum_eq_single h₀]
    · refine Finset.prod_eq_one fun i _ => ?_
      obtain ⟨y, hy⟩ := (isAdmissibleAt_iff_exists_stateConfig b.2 hΓ c' _).1
        (hadm _ (vert_mem_stringVertices i.isLt))
      rw [Finset.sum_eq_single y, Finset.sum_eq_single y]
      · rw [if_pos ⟨hy.symm, hy.symm⟩, htriv _ (S.entryPoint_mem_loop p i) (S.entryPoint_side p i),
          if_pos]
        refine ⟨rfl, ?_, ?_⟩
        · rw [hlab hy.symm _ rfl]
          rfl
        · rw [hlab hy.symm _ (S.vert_exitPoint (S.entryPoint_side p i)), edge_exitPoint_eq]
          rfl
      · exact fun z _ hz => if_neg fun h => hz (stateConfig_injective b.2 hΓ _ (h.2.trans hy))
      · simp
      · exact fun z _ hz => Finset.sum_eq_zero fun w _ => if_neg fun h =>
          hz (stateConfig_injective b.2 hΓ _ (h.1.trans hy))
      · simp
    · refine fun h _ hh => by_contra fun hn => hh (funext fun k => ?_)
      refine Fin.cases ?_ (fun i => ?_) k
      · obtain ⟨-, -, -, h1, -⟩ := hne h hn ⟨0, hm0⟩
        exact h1
      · obtain ⟨-, -, -, -, h2⟩ := hne h hn i
        exact h2
    · simp
  · rw [if_neg hcc]
    split_ifs with ha
    · refine Finset.sum_eq_zero fun h _ => by_contra fun hn => hcc ?_
      have hv : ∀ v ∈ stringVertices S p m, localConfig Γ b.1 c' v = localConfig Γ b.1 c v ∧
          T.IsAdmissibleAt Γ b.1 c v := by
        intro v hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
        obtain ⟨y, h1, h2, -⟩ := hne h hn ⟨i, Finset.mem_range.1 hi⟩
        exact ⟨h1.symm.trans h2, (isAdmissibleAt_iff_exists_stateConfig b.2 hΓ c _).2 ⟨y, h2.symm⟩⟩
      refine ⟨localConfig_injective b.2 (funext fun v => ?_), fun v hvm => (hv v hvm).2⟩
      by_cases hvm : v ∈ stringVertices S p m
      · exact (hv v hvm).1
      refine Prod.ext (funext fun d => ?_) (ha.2 v hvm)
      by_cases he : ∀ k ≤ m, Γ.edge (S.entryPoint p k).1 ≠ Γ.edge d.1
      · exact ha.1 _ he
      push Not at he
      obtain ⟨k, hk, he⟩ := he
      change T.dartLabel Γ c' (b.1 (Γ.edge d.1)) = T.dartLabel Γ c (b.1 (Γ.edge d.1))
      rw [← he]
      rcases hk.lt_or_eq with hk | rfl
      · exact congrFun (congrArg Prod.fst (hv _ (vert_mem_stringVertices hk)).1) ⟨_, rfl⟩
      · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
        rw [← edge_exitPoint_eq]
        exact congrFun (congrArg Prod.fst (hv _ (vert_mem_stringVertices (Nat.lt_succ_self i))).1)
          ⟨_, S.vert_exitPoint (S.entryPoint_side p i)⟩
    · rfl

open scoped Classical in
/-- **The string with the unit label does nothing**: it fixes the configurations that are admissible
at the vertices of the string and vanishes on the others. -/
theorem op_one : C.op T B b T.one = Matrix.toEuclideanCLM (𝕜 := ℂ)
    (Matrix.diagonal fun c : (x : E ⊕ V) → T.SiteBasis Γ x =>
      if ∀ v ∈ C.vertices, T.IsAdmissibleAt Γ b.1 c v then (1 : ℂ) else 0) := by
  by_cases hC : C.stop = C.curves.start none
  · have hv : C.vertices = plaquetteVertices Γ C.system none := by
      rw [vertices, C.points_eq_loop hC]
      rfl
    rw [hv]
    exact (C.op_eq_loopOp T B b hC T.one).trans ((RegularModel.loopOp_ofSystem C.system T B b none
      T.one).trans (walkerWangLoopOp_one B C.system.trivalent none))
  · obtain ⟨m, hm0, hm, h⟩ := C.exists_entryPoint_eq_stop hC
    rw [C.op_eq_tensorNetwork T B b hC hm0 hm h, tensorNetwork_stringTensor hm0 hm,
      vertices_eq hC hm h]
    refine congrArg _ (Matrix.ext fun c' c => ?_)
    rw [Matrix.of_apply, sum_visitProduct_one hm0, Matrix.diagonal_apply]
    by_cases hcc : c' = c
    · simp [hcc]
    · simp [hcc]

end FurtherNotions.WalkerWang.SurfaceString
