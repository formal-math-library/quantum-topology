/-
Open strings as parts of closed ones.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.ClosingCurve
import Canon.Lemmas.FurtherTheorems.WalkerWang.LaidIsometry
import Canon.Lemmas.FurtherTheorems.WalkerWang.StringFusion

/-!
# Open strings as parts of closed ones

Let a curve close up an open path along one more edge, which is empty. The string of the curve then
is the string of the path, joined at both ends to the string that now lies on this edge: the
junctions from which the ends of the open string hang become the states of its source and target.

## Main definitions

* `FurtherNotions.BoundaryStrings.StringPath.hang`: a string that hangs from the ends of a path.

## Main results

* `FurtherNotions.BoundaryStrings.StringPath.IsClosedUpBy.loopOp_single_eq_sum`: the string of the curve
  by the strings of the path with given junctions.
* `FurtherNotions.BoundaryStrings.StringPath.IsClosedUpBy.op_single_apply`: the amplitudes of the open
  string by those of the closed one.
-/

-- the matrices of the steps need a larger search for instances
set_option synthInstance.maxSize 1024

open CombinatorialMapB FusionTheory LatticeConjectures LatticeConjectures.PlaquetteCurves
  FurtherTheorems.WalkerWang

universe u

namespace FurtherNotions.BoundaryStrings

/-- A sum over junctions of which only those with given labels count. -/
theorem sum_junction_of_labels {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}
    {s d u : M} {A : Type*} [AddCommMonoid A] {f : Junction T s → A}
    (hf : ∀ ψ, f ψ ≠ 0 → ψ.1 = d ∧ ψ.2.1 = u) : ∑ ψ, f ψ = ∑ j : T.V s d u, f ⟨d, u, j⟩ := by
  rw [Fintype.sum_sigma, Fintype.sum_eq_single d, Fintype.sum_sigma, Fintype.sum_eq_single u]
  · exact fun x hx => Finset.sum_eq_zero fun j _ => by_contra fun h => hx (hf _ h).2
  · exact fun x hx => Finset.sum_eq_zero fun j _ => by_contra fun h => hx (hf _ h).1

namespace StringPath

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  [DecidableEq V] [DecidableEq E] {Γ : CombinatorialMapB D V E F} {P : Type*}
  {L : PlaquetteCurves Γ P} {T : FusionTheory M} {B : T.Braiding}
  {b : {dir : E → D // Γ.IsBranching dir}} {p : P} {C : StringPath L} {s : M}

/-- A configuration with a string of label `s` on the edge `e`, joined to the lattice by the
junction `ψ` at the source of the path and by `ψ'` at its target. -/
noncomputable def hang (C : StringPath L) (b : {dir : E → D // Γ.IsBranching dir}) (e : E)
    (ψ' ψ : Junction T s) (c : (x : E ⊕ V) → T.SiteBasis Γ x) : (x : E ⊕ V) → T.SiteBasis Γ x
  | Sum.inl e' => ⟨fun d => if e' = e then if b.1 e' = d.1 then s else T.dual s else
      (c (Sum.inl e')).1 d, by
      rintro ⟨d, rfl⟩
      dsimp only
      split_ifs with h₁ h₂ h₃ h₃
      · exact absurd (h₂.symm.trans h₃) (Γ.flip_ne d)
      · exact (T.dual_dual s).symm
      · rfl
      · exact absurd (b.2.dir_edge_eq_flip h₃) h₂
      · exact (c (Sum.inl (Γ.edge d))).2 ⟨d, rfl⟩⟩
  | Sum.inr v => if v = C.source then stateSite ⟨s, ψ⟩ else if v = C.target then stateSite ⟨s, ψ'⟩
      else c (Sum.inr v)

/-- The configurations `c'` and `c` agree off the path, and the junctions `ψ` at its start and `ψ'`
at its end show the labels that the edges of these ends have in both. -/
def FitsEnds (C : StringPath L) (b : {dir : E → D // Γ.IsBranching dir}) (ψ' ψ : Junction T s)
    (c' c : (x : E ⊕ V) → T.SiteBasis Γ x) : Prop :=
  C.AgreeOff b c' c ∧
    (T.dartLabel Γ c (b.1 (Γ.edge C.start.1)) = ψ.2.1 ∧
      T.dartLabel Γ c' (b.1 (Γ.edge C.start.1)) = ψ.1) ∧
    T.dartLabel Γ c (b.1 (Γ.edge C.stop.1)) = ψ'.2.1 ∧
      T.dartLabel Γ c' (b.1 (Γ.edge C.stop.1)) = ψ'.1

/-- The labels along the branching when a string hangs from the ends of a path. -/
theorem dartLabel_hang (e : E) (ψ' ψ : Junction T s) (c : (x : E ⊕ V) → T.SiteBasis Γ x) (d : D) :
    T.dartLabel Γ (C.hang b e ψ' ψ c) (b.1 (Γ.edge d)) =
      if Γ.edge d = e then s else T.dartLabel Γ c (b.1 (Γ.edge d)) := by
  have h : ∀ d, b.1 (Γ.edge d) = d → T.dartLabel Γ (C.hang b e ψ' ψ c) d =
      if Γ.edge d = e then s else T.dartLabel Γ c d := fun d hd =>
    if_congr Iff.rfl (if_pos hd) rfl
  have h₁ := h (b.1 (Γ.edge d)) (congrArg b.1 (b.2.1 _))
  rwa [b.2.1] at h₁

/-- A hanging string is not seen at the vertices away from it. -/
theorem localConfig_hang {e : E} (ψ' ψ : Junction T s) (c : (x : E ⊕ V) → T.SiteBasis Γ x) {v : V}
    (hs : v ≠ C.source) (ht : v ≠ C.target) (he : ∀ d, Γ.vert d = v → Γ.edge d ≠ e) :
    localConfig Γ b.1 (C.hang b e ψ' ψ c) v = localConfig Γ b.1 c v := by
  refine Prod.ext (funext fun d => ?_) ((if_neg hs).trans (if_neg ht))
  exact (dartLabel_hang (C := C) e ψ' ψ c d.1).trans (if_neg (he d.1 d.2))

/-- Without fusion multiplicities a string hangs from the ends of a path in one way. -/
theorem hang_congr [∀ a b c, Subsingleton (T.V a b c)] (e : E) (ψ' ψ φ' φ : Junction T s)
    (c : (x : E ⊕ V) → T.SiteBasis Γ x) : C.hang b e ψ' ψ c = C.hang b e φ' φ c := by
  have h : ∀ x : Σ a b c, T.V a b c, stateSite x = none := fun x =>
    dif_neg (Fintype.card_le_one_iff_subsingleton.2 inferInstance).not_gt
  funext x
  rcases x with e' | v
  · rfl
  · simp only [hang, h]

namespace IsClosedUpBy

variable (h : C.IsClosedUpBy b p)
include h

omit [DecidableEq V] [DecidableEq E] in
/-- The state at the source if the first edge of the curve is empty. -/
theorem localConfig_source {c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (he : T.dartLabel Γ c (b.1 (Γ.edge (L.start p).1)) = T.one)
    (hc : T.IsAdmissibleAt Γ b.1 c C.source) {u : M}
    (hu : T.dartLabel Γ c (b.1 (Γ.edge C.start.1)) = u) :
    localConfig Γ b.1 c C.source = stateConfig Γ b.1 C.source ⟨T.one, u, u, T.unitR u⟩ := by
  obtain ⟨⟨a, e, u', η⟩, hy⟩ := (isAdmissibleAt_iff_exists_stateConfig b.2 L.trivalent c _).1 hc
  rw [h.source_eq] at hy ⊢
  rw [hy]
  obtain ⟨⟨h₁, h₂, -⟩, -⟩ := (localConfig_eq_iff_of_rot L.trivalent h.rot_source).1 hy
  rw [if_neg h.branching_loop] at h₁ h₂
  rw [h.chord_start.2, Γ.edge_flip_apply, hu] at h₂
  rw [he] at h₁
  subst h₁ h₂
  obtain rfl := T.vacuum_left _ _ η
  rw [T.unitR_unique _ η]

omit [DecidableEq V] [DecidableEq E] in
/-- The state at the target if the first edge of the curve is empty. -/
theorem localConfig_target {c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (he : T.dartLabel Γ c (b.1 (Γ.edge (L.start p).1)) = T.one)
    (hc : T.IsAdmissibleAt Γ b.1 c C.target) {u : M}
    (hu : T.dartLabel Γ c (b.1 (Γ.edge C.stop.1)) = u) :
    localConfig Γ b.1 c C.target = stateConfig Γ b.1 C.target ⟨T.one, u, u, T.unitR u⟩ := by
  obtain ⟨⟨a, e, u', η⟩, hy⟩ := (isAdmissibleAt_iff_exists_stateConfig b.2 L.trivalent c _).1 hc
  rw [C.target_eq] at hy ⊢
  rw [hy]
  obtain ⟨⟨h₁, h₂, -⟩, -⟩ := (localConfig_eq_iff_of_rot L.trivalent h.rot_target).1 hy
  rw [if_pos h.branching_stop] at h₁ h₂
  rw [h.chord_stop.2, Γ.edge_flip_apply, he] at h₂
  rw [hu] at h₁
  subst h₁ h₂
  obtain rfl := T.vacuum_left _ _ η
  rw [T.unitR_unique _ η]

/-- The state at the source when a string hangs from the ends of the path. -/
theorem localConfig_hang_source {c' c : (x : E ⊕ V) → T.SiteBasis Γ x} (hoff : C.AgreeOff b c' c)
    {ψ' ψ : Junction T s} (hc : localConfig Γ b.1 c C.source =
      stateConfig Γ b.1 C.source ⟨T.one, ψ.2.1, ψ.2.1, T.unitR ψ.2.1⟩)
    (hψ : T.dartLabel Γ c' (b.1 (Γ.edge C.start.1)) = ψ.1) :
    localConfig Γ b.1 (C.hang b (Γ.edge (L.start p).1) ψ' ψ c') C.source =
      stateConfig Γ b.1 C.source ⟨s, ψ⟩ := by
  have hsite : C.hang b (Γ.edge (L.start p).1) ψ' ψ c' (Sum.inr C.source) =
    stateSite ⟨s, ψ⟩ := if_pos rfl
  have hmem := (ends_notMem_vertices h.stop_ne_start).1
  rw [← C.source_eq] at hmem
  have hne := h.source_ne_target
  rw [h.source_eq] at hc hsite hmem hne ⊢
  have h₃ := ((localConfig_eq_iff_of_rot L.trivalent h.rot_source).1 hc).1.2.2
  have hv : Γ.vert (Γ.rot (Γ.rot (L.start p).1)) = Γ.vert (L.start p).1 := by
    rw [Γ.vert_rot_apply, Γ.vert_rot_apply]
  refine (localConfig_eq_iff_of_rot L.trivalent h.rot_source).2 ⟨⟨?_, ?_, ?_⟩, hsite⟩
  · rw [dartLabel_hang, if_pos rfl, if_neg h.branching_loop]
  · rw [dartLabel_hang, if_neg h.branching_loop, h.chord_start.2, Γ.edge_flip_apply,
      if_neg (h.edge_ne List.mem_cons_self).symm, hψ]
  · rw [dartLabel_hang, if_neg, ← h₃]
    · refine hoff.1 _ fun x hx hx0 => C.edge_ne (hv ▸ hmem) (fun h' => ?_) (fun h' => ?_) hx hx0
      · exact L.trivalent.rot_ne _ (h'.trans h.chord_start.2.symm)
      · exact hne (by rw [← hv, h', C.target_eq])
    · intro he
      rcases (Γ.edge_eq_iff _ _).1 he with h' | h'
      · exact L.trivalent.rot_rot_ne _ h'.symm
      · refine hne (hv.symm.trans ((congrArg Γ.vert ?_).trans h.target_eq.symm))
        exact Γ.flip.injective (h'.symm.trans (Γ.flip_flip _).symm)

/-- The state at the target when a string hangs from the ends of the path. -/
theorem localConfig_hang_target {c' c : (x : E ⊕ V) → T.SiteBasis Γ x} (hoff : C.AgreeOff b c' c)
    {ψ' ψ : Junction T s} (hc : localConfig Γ b.1 c C.target =
      stateConfig Γ b.1 C.target ⟨T.one, ψ'.2.1, ψ'.2.1, T.unitR ψ'.2.1⟩)
    (hψ : T.dartLabel Γ c' (b.1 (Γ.edge C.stop.1)) = ψ'.1) :
    localConfig Γ b.1 (C.hang b (Γ.edge (L.start p).1) ψ' ψ c') C.target =
      stateConfig Γ b.1 C.target ⟨s, ψ'⟩ := by
  have hsite : C.hang b (Γ.edge (L.start p).1) ψ' ψ c' (Sum.inr C.target) =
    stateSite ⟨s, ψ'⟩ := (if_neg h.source_ne_target.symm).trans (if_pos rfl)
  have hmem := (ends_notMem_vertices h.stop_ne_start).2
  have hne := h.source_ne_target
  rw [C.target_eq] at hc hsite hne ⊢
  have h₃ := ((localConfig_eq_iff_of_rot L.trivalent h.rot_target).1 hc).1.2.2
  have hv : Γ.vert (Γ.rot (Γ.rot C.stop.1)) = Γ.vert C.stop.1 := by
    rw [Γ.vert_rot_apply, Γ.vert_rot_apply]
  refine (localConfig_eq_iff_of_rot L.trivalent h.rot_target).2 ⟨⟨?_, ?_, ?_⟩, hsite⟩
  · rw [dartLabel_hang, if_pos h.branching_stop, if_neg (h.edge_ne (by simp)).symm, hψ]
  · rw [dartLabel_hang, if_pos h.branching_stop, h.chord_stop.2, Γ.edge_flip_apply, if_pos rfl]
  · rw [dartLabel_hang, if_neg, ← h₃]
    · refine hoff.1 _ fun x hx hx0 => C.edge_ne (hv ▸ hmem) (fun h' => ?_) (fun h' => ?_) hx hx0
      · exact hne (by rw [C.source_eq, ← h', hv])
      · exact L.trivalent.rot_rot_ne _ h'
    · intro he
      rcases (Γ.edge_eq_iff _ _).1 he with h' | h'
      · exact hne (by rw [h.source_eq, h', hv])
      · refine L.trivalent.rot_ne _ (Eq.trans ?_ h.chord_stop.2.symm)
        exact Γ.flip.injective (h'.symm.trans (Γ.flip_flip _).symm)

/-- A configuration that differs along the path, with a string hanging from its ends, differs along
the curve. -/
theorem agreeOff_hang {c' c : (x : E ⊕ V) → T.SiteBasis Γ x} (hoff : C.AgreeOff b c' c)
    (ψ' ψ : Junction T s) : (ofLoop h.pairwise_loop).AgreeOff b
      (C.hang b (Γ.edge (L.start p).1) ψ' ψ c') c := by
  refine ⟨fun e he => ?_, fun v hv => ?_⟩
  · obtain ⟨d, rfl⟩ := Γ.edge_surjective e
    have hloop : ∀ x ∈ L.loop p, x.2.1 = false → Γ.edge x.1 ≠ Γ.edge d := fun x hx =>
      he x (List.mem_cons_of_mem _ ((loop_eq_cons L p) ▸ hx))
    rw [h.loop_eq] at hloop
    rw [dartLabel_hang, if_neg (hloop _ List.mem_cons_self (L.start_mid p)).symm]
    refine hoff.1 _ fun x hx => hloop x (List.mem_cons_of_mem _ ?_)
    rw [← List.cons_append, List.mem_append, List.mem_singleton]
    exact (List.mem_cons.1 hx).symm
  · rw [h.mem_vertices_ofLoop, not_or, not_or] at hv
    exact ((if_neg hv.1).trans (if_neg hv.2.1)).trans (hoff.2 v hv.2.2)

/-- A string that hangs from the ends of the path is not seen at its vertices. -/
theorem localConfig_hang_of_mem (c : (x : E ⊕ V) → T.SiteBasis Γ x) (ψ' ψ : Junction T s) {v : V}
    (hv : v ∈ C.vertices) : localConfig Γ b.1 (C.hang b (Γ.edge (L.start p).1) ψ' ψ c) v =
      localConfig Γ b.1 c v := by
  obtain ⟨hs, ht⟩ := ends_notMem_vertices h.stop_ne_start
  rw [← C.source_eq] at hs
  rw [← C.target_eq] at ht
  refine localConfig_hang ψ' ψ c (fun h' => hs (h' ▸ hv)) (fun h' => ht (h' ▸ hv)) ?_
  rintro d rfl he
  rcases (Γ.edge_eq_iff _ _).1 he with h' | h'
  · exact hs (by rwa [h.source_eq, h'])
  · exact ht (by rwa [h.target_eq, h', Γ.flip_flip])

/-- The junctions and the configuration away from the string can be read off when it hangs from the
ends of the path. -/
theorem hang_injective {c c₁ c₂ : (x : E ⊕ V) → T.SiteBasis Γ x} {ψ₁' ψ₁ ψ₂' ψ₂ : Junction T s}
    (he : T.dartLabel Γ c (b.1 (Γ.edge (L.start p).1)) = T.one)
    (hs : T.IsAdmissibleAt Γ b.1 c C.source) (ht : T.IsAdmissibleAt Γ b.1 c C.target)
    (h₁ : C.FitsEnds b ψ₁' ψ₁ c₁ c) (h₂ : C.FitsEnds b ψ₂' ψ₂ c₂ c)
    (heq : C.hang b (Γ.edge (L.start p).1) ψ₁' ψ₁ c₁ =
      C.hang b (Γ.edge (L.start p).1) ψ₂' ψ₂ c₂) : ψ₁' = ψ₂' ∧ ψ₁ = ψ₂ ∧ c₁ = c₂ := by
  obtain ⟨f₁, ⟨k₁, k₂⟩, k₃, k₄⟩ := h₁
  obtain ⟨f₂, ⟨l₁, l₂⟩, l₃, l₄⟩ := h₂
  have hS := h.localConfig_hang_source (ψ' := ψ₁') f₁ (h.localConfig_source he hs k₁) k₂
  have hT := h.localConfig_hang_target (ψ := ψ₁) f₁ (h.localConfig_target he ht k₃) k₄
  rw [heq, h.localConfig_hang_source f₂ (h.localConfig_source he hs l₁) l₂] at hS
  rw [heq, h.localConfig_hang_target f₂ (h.localConfig_target he ht l₃) l₄] at hT
  refine ⟨?_, ?_, (f₁.trans f₂.symm).eq fun w => ?_⟩
  · exact (eq_of_heq (Sigma.mk.inj (stateConfig_injective b.2 L.trivalent _ hT)).2).symm
  · exact (eq_of_heq (Sigma.mk.inj (stateConfig_injective b.2 L.trivalent _ hS)).2).symm
  · rw [← h.localConfig_hang_of_mem c₁ ψ₁' ψ₁ w.2, heq, h.localConfig_hang_of_mem c₂ ψ₂' ψ₂ w.2]

variable [Fintype V] [Fintype E]

/-- The junctions fit in an amplitude of a string along the path. -/
theorem fitsEnds_of_endOp_ne_zero {c' c : (x : E ⊕ V) → T.SiteBasis Γ x} {ψ' ψ : Junction T s}
    (hne : C.endOp T B b s ψ' ψ (EuclideanSpace.single c 1) c' ≠ 0) :
    C.FitsEnds b ψ' ψ c' c := by
  obtain ⟨c₁, hc₁, hoff, -, ⟨-, h₁, h₂⟩, -, h₃, h₄⟩ := exists_of_layOp_apply_ne_zero
    h.stop_ne_start (ψ' := ⟨s, ψ'⟩) (ψ := ⟨s, ψ⟩) hne
  obtain rfl : c₁ = c := by_contra fun h' => hc₁ (by simp [h'])
  simp only [sideOfEnd, innerLabel, outerLabel, h.branching_start, h.branching_stop, decide_true,
    Bool.or_true, if_true] at h₁ h₂ h₃ h₄
  rw [FitsEnds, h.branching_start, h.branching_stop]
  exact ⟨hoff, ⟨h₁.symm, h₂.symm⟩, h₃.symm, h₄.symm⟩

/-- An amplitude of the string along the curve, by the states at its vertices. -/
theorem loopOp_single_apply {c' c : (x : E ⊕ V) → T.SiteBasis Γ x} {u u' : M}
    (hoff : (ofLoop h.pairwise_loop).AgreeOff b c' c) {Y' Y : V → Σ a b c, T.V a b c}
    (hY' : ∀ w ∈ (ofLoop h.pairwise_loop).vertices,
      localConfig Γ b.1 c' w = stateConfig Γ b.1 w (Y' w))
    (hY : ∀ w ∈ (ofLoop h.pairwise_loop).vertices,
      localConfig Γ b.1 c w = stateConfig Γ b.1 w (Y w))
    (hs : Y C.source = ⟨T.one, u, u, T.unitR u⟩) (ht : Y C.target = ⟨T.one, u', u', T.unitR u'⟩) :
    L.loopOp T B b p s (EuclideanSpace.single c 1) c' =
      if ((Y' C.source).1 = s ∧ (Y' C.source).2.2.1 = u) ∧
          (Y' C.target).1 = s ∧ (Y' C.target).2.2.1 = u' then
        ((Real.sqrt (T.qdim (Y' C.source).2.1 / (T.qdim s * T.qdim u)) : ℝ) : ℂ) *
          C.transferMatrix T B b s (fun w => Y' w, Y' C.target) (fun w => Y w, Y' C.source)
      else 0 := by
  have hC : (ofLoop h.pairwise_loop).stop = (ofLoop h.pairwise_loop).start := rfl
  rw [← h.sum_transferMatrix B hs ht, ← op_eq_loopOp (ofLoop h.pairwise_loop) hC
    (loop_eq_cons L p), op_eq_sum_layOp, if_pos hC]
  simp only [sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun ψ _ => layOp_single_apply hoff (fun w => hY' w w.2)
    fun w => hY w w.2

/-- An amplitude of the string along the curve where the path has one with given junctions. -/
theorem loopOp_single_hang_of_ne_zero {c' c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (he : T.dartLabel Γ c (b.1 (Γ.edge (L.start p).1)) = T.one)
    (hs : T.IsAdmissibleAt Γ b.1 c C.source) (ht : T.IsAdmissibleAt Γ b.1 c C.target)
    {ψ' ψ : Junction T s} (hne : C.endOp T B b s ψ' ψ (EuclideanSpace.single c 1) c' ≠ 0) :
    L.loopOp T B b p s (EuclideanSpace.single c 1) (C.hang b (Γ.edge (L.start p).1) ψ' ψ c') =
      ((Real.sqrt (T.qdim ψ.1 / (T.qdim s * T.qdim ψ.2.1)) : ℝ) : ℂ) *
        C.endOp T B b s ψ' ψ (EuclideanSpace.single c 1) c' := by
  obtain ⟨hoff, ⟨h₁, h₂⟩, h₃, h₄⟩ := h.fitsEnds_of_endOp_ne_zero hne
  obtain ⟨-, X', X, hX', hX⟩ := exists_of_layOp_single_apply_ne_zero (ψ' := ⟨s, ψ'⟩)
    (ψ := ⟨s, ψ⟩) hne
  have hs' := h.localConfig_source he hs h₁
  have ht' := h.localConfig_target he ht h₃
  have hmem := ends_notMem_vertices h.stop_ne_start
  rw [← C.source_eq, ← C.target_eq] at hmem
  let Y' : V → Σ a b c, T.V a b c := fun w => if hw : w ∈ C.vertices then X' ⟨w, hw⟩ else
    if w = C.source then ⟨s, ψ⟩ else ⟨s, ψ'⟩
  let Y : V → Σ a b c, T.V a b c := fun w => if hw : w ∈ C.vertices then X ⟨w, hw⟩ else
    if w = C.source then ⟨T.one, ψ.2.1, ψ.2.1, T.unitR _⟩ else ⟨T.one, ψ'.2.1, ψ'.2.1, T.unitR _⟩
  have e₁ : Y' C.source = ⟨s, ψ⟩ := by simp [Y', hmem]
  have e₂ : Y' C.target = ⟨s, ψ'⟩ := by simp [Y', hmem, h.source_ne_target.symm]
  have e₃ : Y C.source = ⟨T.one, ψ.2.1, ψ.2.1, T.unitR _⟩ := by simp [Y, hmem]
  have e₄ : Y C.target = ⟨T.one, ψ'.2.1, ψ'.2.1, T.unitR _⟩ := by
    simp [Y, hmem, h.source_ne_target.symm]
  have e₅ : (fun w : C.vertices => Y' w) = X' := funext fun w => dif_pos w.2
  have e₆ : (fun w : C.vertices => Y w) = X := funext fun w => dif_pos w.2
  rw [h.loopOp_single_apply (h.agreeOff_hang hoff ψ' ψ) (Y' := Y') (Y := Y) ?_ ?_ e₃ e₄, e₁, e₂,
    if_pos ⟨⟨rfl, rfl⟩, rfl, rfl⟩, e₅, e₆]
  · exact congrArg _ (layOp_single_apply hoff hX' hX).symm
  · intro w hw
    rcases h.mem_vertices_ofLoop.1 hw with rfl | rfl | hw
    · rw [e₁]
      exact h.localConfig_hang_source hoff hs' h₂
    · rw [e₂]
      exact h.localConfig_hang_target hoff ht' h₄
    · rw [h.localConfig_hang_of_mem c' ψ' ψ hw, hX' ⟨w, hw⟩]
      exact congrArg _ (congrFun e₅ ⟨w, hw⟩).symm
  · intro w hw
    rcases h.mem_vertices_ofLoop.1 hw with rfl | rfl | hw
    · rw [e₃, hs']
    · rw [e₄, ht']
    · rw [hX ⟨w, hw⟩]
      exact congrArg _ (congrFun e₆ ⟨w, hw⟩).symm

/-- Wherever the string along the curve has an amplitude, it hangs from the ends of the path. -/
theorem exists_hang_eq {c₁ c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (he : T.dartLabel Γ c (b.1 (Γ.edge (L.start p).1)) = T.one)
    (hne : L.loopOp T B b p s (EuclideanSpace.single c 1) c₁ ≠ 0) :
    ∃ (ψ' ψ : Junction T s) (c' : (x : E ⊕ V) → T.SiteBasis Γ x),
      C.endOp T B b s ψ' ψ (EuclideanSpace.single c 1) c' ≠ 0 ∧
        C.hang b (Γ.edge (L.start p).1) ψ' ψ c' = c₁ := by
  have hC : (ofLoop h.pairwise_loop).stop = (ofLoop h.pairwise_loop).start := rfl
  obtain ⟨hoff, X₁, X, hX₁, hX⟩ : (ofLoop h.pairwise_loop).AgreeOff b c₁ c ∧
      ∃ X' X : (ofLoop h.pairwise_loop).vertices → Σ a b c, T.V a b c,
        (∀ w : (ofLoop h.pairwise_loop).vertices,
          localConfig Γ b.1 c₁ w = stateConfig Γ b.1 w (X' w)) ∧
        ∀ w : (ofLoop h.pairwise_loop).vertices,
          localConfig Γ b.1 c w = stateConfig Γ b.1 w (X w) := by
    have hne' := hne
    rw [← op_eq_loopOp (ofLoop h.pairwise_loop) hC (loop_eq_cons L p), op_eq_sum_layOp, if_pos hC]
      at hne'
    simp only [sum_apply, WithLp.ofLp_sum, Finset.sum_apply] at hne'
    obtain ⟨ψ, -, hψ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
    exact exists_of_layOp_single_apply_ne_zero hψ
  let Y' : V → Σ a b c, T.V a b c := fun w => if hw : w ∈ (ofLoop h.pairwise_loop).vertices then
    X₁ ⟨w, hw⟩ else ⟨T.one, T.one, T.one, T.unitL _⟩
  let Y : V → Σ a b c, T.V a b c := fun w => if hw : w ∈ (ofLoop h.pairwise_loop).vertices then
    X ⟨w, hw⟩ else ⟨T.one, T.one, T.one, T.unitL _⟩
  have hY' : ∀ w ∈ (ofLoop h.pairwise_loop).vertices,
      localConfig Γ b.1 c₁ w = stateConfig Γ b.1 w (Y' w) := fun w hw => by
    simp only [Y', dif_pos hw, hX₁ ⟨w, hw⟩]
  have hY : ∀ w ∈ (ofLoop h.pairwise_loop).vertices,
      localConfig Γ b.1 c w = stateConfig Γ b.1 w (Y w) := fun w hw => by
    simp only [Y, dif_pos hw, hX ⟨w, hw⟩]
  have hs := h.mem_vertices_ofLoop.2 (Or.inl rfl)
  have ht := h.mem_vertices_ofLoop.2 (Or.inr (Or.inl rfl))
  have hadm := fun w hw => (isAdmissibleAt_iff_exists_stateConfig b.2 L.trivalent c w).2
    ⟨_, hY w hw⟩
  have e₁ := stateConfig_injective b.2 L.trivalent _
    ((hY _ hs).symm.trans (h.localConfig_source he (hadm _ hs) rfl))
  have e₂ := stateConfig_injective b.2 L.trivalent _
    ((hY _ ht).symm.trans (h.localConfig_target he (hadm _ ht) rfl))
  rw [h.loopOp_single_apply hoff hY' hY e₁ e₂] at hne
  obtain ⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, h₀⟩ := ite_ne_right_iff.1 hne
  have h₀ := right_ne_zero_of_mul h₀
  have hXC : ∀ w : C.vertices, localConfig Γ b.1 c w = stateConfig Γ b.1 w (Y w) := fun w =>
    hY _ (h.mem_vertices_ofLoop.2 (Or.inr (Or.inr w.2)))
  obtain ⟨c', g₁, g₂, g₃, g₄⟩ := exists_config h.stop_ne_start
    ((isLaid_stop h.stop_ne_start hXC (fits_start h.stop_ne_start h₀)).2 _ h₀)
  have hy : ∀ y : Σ a b c, T.V a b c, y.1 = s → ∃ ψ : Junction T s, y = ⟨s, ψ⟩ := by
    rintro ⟨_, ψ⟩ rfl
    exact ⟨ψ, rfl⟩
  obtain ⟨ψ, hψ⟩ := hy _ h₁
  obtain ⟨ψ', hψ'⟩ := hy _ h₃
  have hne' : C.endOp T B b s ψ' ψ (EuclideanSpace.single c 1) c' ≠ 0 := by
    refine (layOp_single_apply g₁ g₂ hXC).trans_ne ?_
    rwa [← hψ, ← hψ']
  obtain ⟨-, ⟨k₁, k₂⟩, k₃, k₄⟩ := h.fitsEnds_of_endOp_ne_zero hne'
  refine ⟨ψ', ψ, c', hne', ((h.agreeOff_hang g₁ ψ' ψ).trans hoff.symm).eq fun w => ?_⟩
  rw [hY' w w.2]
  rcases h.mem_vertices_ofLoop.1 w.2 with hw | hw | hw
  · rw [hw, hψ]
    exact h.localConfig_hang_source g₁ (h.localConfig_source he (hadm _ hs) k₁) k₂
  · rw [hw, hψ']
    exact h.localConfig_hang_target g₁ (h.localConfig_target he (hadm _ ht) k₃) k₄
  · rw [h.localConfig_hang_of_mem c' ψ' ψ hw]
    exact g₂ ⟨w, hw⟩

/-- **The string along the curve, where the path has a string with given junctions.** The string of
the curve hangs from these junctions on its first edge, which was empty. -/
theorem loopOp_single_hang {c' c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (he : T.dartLabel Γ c (b.1 (Γ.edge (L.start p).1)) = T.one)
    (hs : T.IsAdmissibleAt Γ b.1 c C.source) (ht : T.IsAdmissibleAt Γ b.1 c C.target)
    {ψ' ψ : Junction T s} (hfit : C.FitsEnds b ψ' ψ c' c) :
    L.loopOp T B b p s (EuclideanSpace.single c 1) (C.hang b (Γ.edge (L.start p).1) ψ' ψ c') =
      ((Real.sqrt (T.qdim ψ.1 / (T.qdim s * T.qdim ψ.2.1)) : ℝ) : ℂ) *
        C.endOp T B b s ψ' ψ (EuclideanSpace.single c 1) c' := by
  by_cases hne : C.endOp T B b s ψ' ψ (EuclideanSpace.single c 1) c' = 0
  · rw [hne, mul_zero]
    by_contra h₀
    obtain ⟨φ', φ, c₁, h₁, h₂⟩ := h.exists_hang_eq he h₀
    obtain ⟨rfl, rfl, rfl⟩ := h.hang_injective he hs ht (h.fitsEnds_of_endOp_ne_zero h₁) hfit h₂
    exact h₁ hne
  · exact h.loopOp_single_hang_of_ne_zero he hs ht hne

/-- A sum over the amplitudes of the string along the curve. -/
theorem sum_loopOp_smul {c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (he : T.dartLabel Γ c (b.1 (Γ.edge (L.start p).1)) = T.one)
    (hs : T.IsAdmissibleAt Γ b.1 c C.source) (ht : T.IsAdmissibleAt Γ b.1 c C.target)
    {W : Type*} [AddCommGroup W] [Module ℂ W] (g : ((x : E ⊕ V) → T.SiteBasis Γ x) → W) :
    ∑ c', L.loopOp T B b p s (EuclideanSpace.single c 1) c' • g c' =
      ∑ ψ' : Junction T s, ∑ ψ : Junction T s, ∑ c',
        (((Real.sqrt (T.qdim ψ.1 / (T.qdim s * T.qdim ψ.2.1)) : ℝ) : ℂ) *
          C.endOp T B b s ψ' ψ (EuclideanSpace.single c 1) c') •
            g (C.hang b (Γ.edge (L.start p).1) ψ' ψ c') := by
  simp only [← Fintype.sum_prod_type']
  symm
  refine Finset.sum_bij_ne_zero (fun x _ _ => C.hang b (Γ.edge (L.start p).1) x.1 x.2.1 x.2.2)
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · rintro x - hx y - hy hxy
    obtain ⟨h₁, h₂, h₃⟩ := h.hang_injective he hs ht
      (h.fitsEnds_of_endOp_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_smul hx)))
      (h.fitsEnds_of_endOp_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_smul hy))) hxy
    exact Prod.ext h₁ (Prod.ext h₂ h₃)
  · intro c₁ _ hc₁
    obtain ⟨ψ', ψ, c', h₁, rfl⟩ := h.exists_hang_eq he (left_ne_zero_of_smul hc₁)
    exact ⟨(ψ', ψ, c'), Finset.mem_univ _, by
      rwa [h.loopOp_single_hang_of_ne_zero he hs ht h₁] at hc₁, rfl⟩
  · intro x _ hx
    rw [h.loopOp_single_hang_of_ne_zero he hs ht
      (right_ne_zero_of_mul (left_ne_zero_of_smul hx))]

/-- **The string along a curve that closes up the path across an empty edge** is the string along
the path, joined at its ends to the string that the edge carries now. -/
theorem loopOp_single_eq_sum {c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (he : T.dartLabel Γ c (b.1 (Γ.edge (L.start p).1)) = T.one)
    (hs : T.IsAdmissibleAt Γ b.1 c C.source) (ht : T.IsAdmissibleAt Γ b.1 c C.target) :
    L.loopOp T B b p s (EuclideanSpace.single c 1) =
      ∑ ψ' : Junction T s, ∑ ψ : Junction T s, ∑ c',
        (((Real.sqrt (T.qdim ψ.1 / (T.qdim s * T.qdim ψ.2.1)) : ℝ) : ℂ) *
          C.endOp T B b s ψ' ψ (EuclideanSpace.single c 1) c') •
            EuclideanSpace.single (C.hang b (Γ.edge (L.start p).1) ψ' ψ c') 1 := by
  rw [← h.sum_loopOp_smul he hs ht fun c' => EuclideanSpace.single c' (1 : ℂ)]
  generalize L.loopOp T B b p s (EuclideanSpace.single c 1) = v
  simpa using ((EuclideanSpace.basisFun _ ℂ).sum_repr v).symm

/-- **An amplitude of the string along an open path** is, up to the weight of its first junction,
the sum over the junctions that fit at its ends of the amplitudes of the closed string. -/
theorem op_single_apply {c' c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (he : T.dartLabel Γ c (b.1 (Γ.edge (L.start p).1)) = T.one)
    (hs : T.IsAdmissibleAt Γ b.1 c C.source) (ht : T.IsAdmissibleAt Γ b.1 c C.target)
    (hoff : C.AgreeOff b c' c) {d u d' u' : M}
    (hu : T.dartLabel Γ c (b.1 (Γ.edge C.start.1)) = u)
    (hd : T.dartLabel Γ c' (b.1 (Γ.edge C.start.1)) = d)
    (hu' : T.dartLabel Γ c (b.1 (Γ.edge C.stop.1)) = u')
    (hd' : T.dartLabel Γ c' (b.1 (Γ.edge C.stop.1)) = d') :
    C.op T B b s (EuclideanSpace.single c 1) c' =
      ((Real.sqrt (T.qdim s * T.qdim u / T.qdim d) : ℝ) : ℂ) *
        ∑ j' : T.V s d' u', ∑ j : T.V s d u, L.loopOp T B b p s (EuclideanSpace.single c 1)
          (C.hang b (Γ.edge (L.start p).1) ⟨d', u', j'⟩ ⟨d, u, j⟩ c') := by
  have hC : C.op T B b s (EuclideanSpace.single c 1) c' = ∑ ψ' : Junction T s, ∑ ψ : Junction T s,
      C.endOp T B b s ψ' ψ (EuclideanSpace.single c 1) c' := by
    rw [StringPath.op, if_neg h.stop_ne_start]
    simp only [sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  have hfit : ∀ ψ' ψ, C.endOp T B b s ψ' ψ (EuclideanSpace.single c 1) c' ≠ 0 →
      (ψ'.1 = d' ∧ ψ'.2.1 = u') ∧ ψ.1 = d ∧ ψ.2.1 = u := fun ψ' ψ hne => by
    obtain ⟨-, ⟨h₁, h₂⟩, h₃, h₄⟩ := h.fitsEnds_of_endOp_ne_zero hne
    exact ⟨⟨h₄.symm.trans hd', h₃.symm.trans hu'⟩, h₂.symm.trans hd, h₁.symm.trans hu⟩
  rw [hC, sum_junction_of_labels (d := d') (u := u') fun ψ' hψ' => ?_, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun j' _ => ?_
    rw [sum_junction_of_labels (d := d) (u := u) fun ψ hψ => (hfit _ ψ hψ).2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hw : 0 < T.qdim s * T.qdim u / T.qdim d :=
      div_pos (mul_pos (T.qdim_pos s) (T.qdim_pos u)) (T.qdim_pos d)
    rw [h.loopOp_single_hang he hs ht ⟨hoff, ⟨hu, hd⟩, hu', hd'⟩, ← mul_assoc, ← Complex.ofReal_mul,
      ← inv_div (T.qdim s * T.qdim u), Real.sqrt_inv, mul_inv_cancel₀ (Real.sqrt_pos.2 hw).ne',
      Complex.ofReal_one, one_mul]
  · obtain ⟨ψ, -, hψ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hψ'
    exact (hfit ψ' ψ hψ).1

/-- Without fusion multiplicities the amplitudes of the string along the curve are those of the
string along the path, up to the weight of its first junction. -/
theorem sum_loopOp_smul_eq_sum_op [∀ a b c, Subsingleton (T.V a b c)]
    {c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (he : T.dartLabel Γ c (b.1 (Γ.edge (L.start p).1)) = T.one)
    (hs : T.IsAdmissibleAt Γ b.1 c C.source) (ht : T.IsAdmissibleAt Γ b.1 c C.target)
    {W : Type*} [AddCommGroup W] [Module ℂ W] (g : ((x : E ⊕ V) → T.SiteBasis Γ x) → W)
    (ψ' ψ : Junction T s) :
    ∑ c', L.loopOp T B b p s (EuclideanSpace.single c 1) c' • g c' =
      ∑ c', (((Real.sqrt (T.qdim (T.dartLabel Γ c' (b.1 (Γ.edge C.start.1))) /
        (T.qdim s * T.qdim (T.dartLabel Γ c (b.1 (Γ.edge C.start.1))))) : ℝ) : ℂ) *
          C.op T B b s (EuclideanSpace.single c 1) c') •
            g (C.hang b (Γ.edge (L.start p).1) ψ' ψ c') := by
  rw [h.sum_loopOp_smul he hs ht, StringPath.op, if_neg h.stop_ne_start]
  simp only [sum_apply, WithLp.ofLp_sum, Finset.sum_apply, Finset.mul_sum, Finset.sum_smul]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun φ' _ =>
    Finset.sum_congr rfl fun φ _ => ?_
  by_cases hne : C.endOp T B b s φ' φ (EuclideanSpace.single c 1) c' = 0
  · simp only [hne, mul_zero, zero_smul]
  · obtain ⟨-, ⟨h₁, h₂⟩, -⟩ := h.fitsEnds_of_endOp_ne_zero hne
    rw [h₁, h₂, hang_congr _ φ' φ ψ' ψ]

end IsClosedUpBy

end StringPath

end FurtherNotions.BoundaryStrings
