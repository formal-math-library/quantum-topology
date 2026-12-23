/-
The excitations at the ends of a string.
-/
import Canon.Lemmas.FurtherTheorems.WalkerWang.LaidIsometry
import Canon.Lemmas.FurtherTheorems.WalkerWang.StringFusion

/-!
# The excitations at the ends of a string

A string other than the vacuum changes the labels of the edges on which its two ends stand. A ground
state has configurations in which the edges at the source are empty, and others in which those at
the target are. There the string leaves one edge that is not empty, which is not allowed.

At the target the amplitudes of these configurations do not vanish since laying a string is an
isometry. At the source all junctions are summed at the end of the string. They do not cancel:
otherwise they would cancel when a second string goes back along the path, but this string leaves
one of the junctions at the end, bent, and bent junctions are orthogonal.

## Main results

* `FurtherNotions.BoundaryStrings.StringPath.exists_op_apply_ne_zero_target`,
  `FurtherNotions.BoundaryStrings.StringPath.exists_op_apply_ne_zero_source`: a string takes a state
  with empty edges at an end to one with a configuration that is not admissible there.
* `FurtherNotions.BoundaryStrings.StringPath.emptyPart_op`: at its ends it leaves no configuration with
  empty edges.
* `FurtherNotions.BoundaryStrings.StringPath.vertexProj_source_op_ne`,
  `FurtherNotions.BoundaryStrings.StringPath.vertexProj_target_op_ne`: a string other than the vacuum
  violates the vertex terms at its ends.
* `FurtherNotions.BoundaryStrings.StringPath.vertexProj_op_ne_of_ne`: ground states.
-/

set_option synthInstance.maxSize 1024

open CombinatorialMapB FusionTheory LatticeConjectures FurtherNotions.WalkerWang FurtherTheorems.WalkerWang

namespace FurtherNotions.BoundaryStrings.StringPath

universe u

section

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

variable (T) in
/-- On an edge with any label there is a junction of any string. -/
theorem exists_junctionOld_eq (o : Bool) (s x : M) :
    ∃ j : Σ a b c, T.V a b c, j.1 = s ∧ junctionOld o j = x := by
  have hpos := mul_pos (T.qdim_pos s) (T.qdim_pos x)
  cases o
  · rw [← T.sum_card_V_middle_mul_qdim] at hpos
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    obtain ⟨v⟩ := Fintype.card_pos_iff.1
      (Nat.pos_of_ne_zero (Nat.cast_ne_zero.1 (left_ne_zero_of_mul hy)))
    exact ⟨⟨s, y, x, v⟩, rfl, rfl⟩
  · rw [← T.sum_card_V_mul_qdim] at hpos
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    obtain ⟨v⟩ := Fintype.card_pos_iff.1
      (Nat.pos_of_ne_zero (Nat.cast_ne_zero.1 (left_ne_zero_of_mul hy)))
    exact ⟨⟨s, x, y, v⟩, rfl, rfl⟩

/-- A junction of the vacuum string is determined by the label of its edge. -/
theorem eq_unitJunction (o : Bool) {j : Σ a b c, T.V a b c} (h : j.1 = T.one) :
    j = T.unitJunction (junctionOld o j) ∧ junctionNew o j = junctionOld o j := by
  obtain ⟨a, x, y, v⟩ := j
  obtain rfl : a = T.one := h
  obtain rfl := T.vacuum_left _ _ v
  obtain rfl := T.unitR_unique _ v
  cases o <;> exact ⟨rfl, rfl⟩

end

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F P Q : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {T : FusionTheory M} {B : T.Braiding} {Γ : CombinatorialMapB D V E F}
  {L : PlaquetteCurves Γ P} {K : PlaquetteCurves Γ Q} {C : StringPath K}
  {b : {dir : E → D // Γ.IsBranching dir}} {s : M}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- In the middle of an edge a junction shows the string, the old label of the edge and the new
one. -/
theorem labels_junction {x : Γ.SidePoint K.mid K.corner} (hx : x.2.1 = false)
    (j : Σ a b c, T.V a b c) :
    T.stringLabel Γ b (x.1, K.sideOfEnd b x) j = j.1 ∧
      T.innerLabel Γ b (x.1, K.sideOfEnd b x) j = junctionOld (runsAlong Γ b true x.1) j ∧
      T.outerLabel Γ b (x.1, K.sideOfEnd b x) j = junctionNew (runsAlong Γ b true x.1) j := by
  by_cases ho : b.1 (Γ.edge x.1) = x.1 <;>
    simp [PlaquetteCurves.sideOfEnd, stringLabel, innerLabel, outerLabel, runsAlong, junctionOld,
      junctionNew, hx, ho]

/-- A string laid on a configuration `c` of a state has an amplitude in common with the string laid
on the state. -/
theorem exists_amplitude (hC : C.stop ≠ C.start) {c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (hc : ∀ w ∈ C.vertices, T.IsAdmissibleAt Γ b.1 c w) {ψ : Σ a b c, T.V a b c} (h₁ : ψ.1 = s)
    (h₂ : junctionOld (runsAlong Γ b true C.start.1) ψ = T.dartLabel Γ c (b.1 (Γ.edge C.start.1)))
    {u : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} (hu : u c ≠ 0)
    (J : Finset (Σ a b c, T.V a b c)) (hJ : ψ ∈ J) :
    ∃ ψ' c', (∑ j ∈ J, C.layOp T B b s ψ' j u) c' ≠ 0 ∧ C.AgreeOff b c' c ∧ ψ'.1 = s ∧
      junctionOld (runsAlong Γ b true C.stop.1) ψ' = T.dartLabel Γ c (b.1 (Γ.edge C.stop.1)) ∧
      junctionNew (runsAlong Γ b true C.stop.1) ψ' = T.dartLabel Γ c' (b.1 (Γ.edge C.stop.1)) := by
  classical
  have hl := fun ψ => labels_junction (T := T) (b := b) C.ends_mid.1 ψ
  have hsum : ∑ ψ', Inner.inner ℂ (C.layOp T B b s ψ' ψ (EuclideanSpace.single c 1))
      (∑ j ∈ J, C.layOp T B b s ψ' j u) = u c := by
    simp only [inner_sum]
    rw [Finset.sum_comm]
    simp only [sum_inner_layOp hC hc ((hl ψ).1.trans h₁) ((hl ψ).2.1.trans h₂)]
    simp [hJ]
  obtain ⟨ψ', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum ▸ hu)
  rw [PiLp.inner_apply] at h
  obtain ⟨c', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [RCLike.inner_apply'] at h
  obtain ⟨c₁, hc₁, hoff, -, -, h₃, h₄, h₅⟩ := exists_of_layOp_apply_ne_zero hC
    (star_ne_zero.1 (left_ne_zero_of_mul h))
  obtain rfl : c₁ = c := by_contra fun h => hc₁ (by simp [h])
  obtain ⟨l₁, l₂, l₃⟩ := labels_junction (T := T) (b := b) C.ends_mid.2 ψ'
  exact ⟨ψ', c', right_ne_zero_of_mul h, hoff, l₁.symm.trans h₃, l₂.symm.trans h₄, l₃.symm.trans h₅⟩

/-- The junctions of the end of a string on an edge do not cancel when they are bent. -/
theorem exists_sum_bondGauge_ne_zero (B : T.Braiding) (s : M) (o top : Bool) (x : M) :
    ∃ κ, ∑ ψ, bondGauge B s (T.dual s) o top (κ, ψ) (⟨T.one, T.cupRev s⟩, T.unitJunction x) ≠
      0 := by
  classical
  by_contra! h0
  obtain ⟨ψ₀, hψ, hx⟩ := exists_junctionOld_eq T o (T.dual s) x
  have hcol : ∑ ψ, ∑ κ, star ((bondGauge B).bend s o top κ ψ₀) * (bondGauge B).bend s o top κ ψ /
      (bondWeight T s o top κ : ℂ) = 1 := by
    rw [Finset.sum_eq_single ψ₀ (fun ψ _ hne => ?_) (by simp),
      sum_bend_bondGauge_col B s o top _ _ hψ hψ, if_pos rfl]
    by_cases h : ψ.1 = T.dual s
    · rw [sum_bend_bondGauge_col B s o top _ _ hψ h, if_neg hne.symm]
    · refine Finset.sum_eq_zero fun κ _ => ?_
      have h' : (bondGauge B).bend s o top κ ψ = 0 :=
        not_not.1 fun h' => h (labels_bondGauge B h').2.1
      rw [h', mul_zero, zero_div]
  rw [Finset.sum_comm] at hcol
  refine one_ne_zero (hcol.symm.trans (Finset.sum_eq_zero fun κ _ => ?_))
  by_cases h : (bondGauge B).bend s o top κ ψ₀ = 0
  · simp [h]
  · have hκ : junctionNew o κ = x := by
      rw [← hx]
      obtain ⟨y, z, v, v', rfl, rfl⟩ := exists_of_bend_bondGauge_ne_zero B h
      cases o <;> rfl
    rw [← Finset.sum_div, ← Finset.mul_sum]
    refine div_eq_zero_iff.2 (Or.inl (mul_eq_zero_of_right _ ?_))
    simp only [BondGauge.bend, hκ, h0]

/-- **The end of a string on a state.** Let the edge at which an open path starts be empty in a
configuration of a state. If a string is laid from there on the state and all junctions are summed
at its end, the result does not vanish. -/
theorem sum_layOp_dual_ne_zero (hC : C.stop ≠ C.start) {c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (hc : ∀ w ∈ C.vertices, T.IsAdmissibleAt Γ b.1 c w)
    (hstart : T.dartLabel Γ c (b.1 (Γ.edge C.start.1)) = T.one) {ψ : Σ a b c, T.V a b c}
    (h₁ : ψ.1 = T.dual s) (h₂ : junctionOld (runsAlong Γ b true C.start.1) ψ = T.one)
    {u : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} (hu : u c ≠ 0) :
    ∑ ψ', C.layOp T B b (T.dual s) ψ' ψ u ≠ 0 := by
  classical
  intro h0
  -- a junction at the start of the string `s` that leaves the vacuum
  obtain ⟨φ, hφ⟩ : ∃ φ, (bondGauge B).bend s (runsAlong Γ b true C.start.1) C.start.2.2.1 φ ψ ≠
      0 := by
    by_contra! h
    simpa [h] using
      sum_bend_bondGauge_col B s (runsAlong Γ b true C.start.1) C.start.2.2.1 ψ ψ h₁ h₁
  have hφ₁ : junctionNew (runsAlong Γ b true C.start.1) φ = T.one := by
    rw [← h₂, ← (labels_bondGauge B hφ).2.2.2.2.2, junctionOld_unitJunction]
  have hchan : ∀ i l, bondGauge B s (T.dual s) (runsAlong Γ b true C.start.1) C.start.2.2.1 (φ, ψ)
      (i, l) ≠ 0 → i = ⟨T.one, T.cupRev s⟩ ∧ l = T.unitJunction T.one := by
    intro i l h
    obtain ⟨-, -, h₃, -, h₄, h₅⟩ := labels_bondGauge B h
    have hl : l.1 = T.one := by
      obtain ⟨a, y, z, v⟩ := l
      rw [hφ₁] at h₄
      rw [h₂] at h₅
      generalize runsAlong Γ b true C.start.1 = o at h₄ h₅
      cases o <;> obtain rfl := h₄ <;> obtain rfl := h₅ <;> exact T.vacuum_right _ _ v
    refine ⟨?_, by rw [(eq_unitJunction _ hl).1, h₅, h₂]⟩
    obtain ⟨a, v⟩ := i
    obtain rfl : a = T.one := h₃.symm.trans hl
    have := T.subsingleton_V_one (T.dual s) s
    rw [Subsingleton.elim v]
  -- the vacuum string that is left over
  obtain ⟨l₁, c', hne, -, hl₁, -, hnew⟩ := exists_amplitude (B := B) (s := T.one) hC hc
    (ψ := T.unitJunction T.one) rfl ((junctionOld_unitJunction _ _).trans hstart.symm) hu
    {T.unitJunction T.one} (Finset.mem_singleton_self _)
  rw [Finset.sum_singleton] at hne
  obtain ⟨κ, hκ⟩ := exists_sum_bondGauge_ne_zero B s (runsAlong Γ b true C.stop.1) C.stop.2.2.1
    (junctionOld (runsAlong Γ b true C.stop.1) l₁)
  have h := congrArg (fun v => C.layOp T B b s κ φ v c') h0
  simp only [map_sum, map_zero, PiLp.zero_apply, WithLp.ofLp_sum, Finset.sum_apply] at h
  have hmul : ∀ ψ', C.layOp T B b s κ φ (C.layOp T B b (T.dual s) ψ' ψ u) c' =
      star (bondGauge B s (T.dual s) (runsAlong Γ b true C.stop.1) C.stop.2.2.1 (κ, ψ')
        (⟨T.one, T.cupRev s⟩, l₁)) * (bondGauge B s (T.dual s) (runsAlong Γ b true C.start.1)
          C.start.2.2.1 (φ, ψ) (⟨T.one, T.cupRev s⟩, T.unitJunction T.one) *
            C.layOp T B b T.one l₁ (T.unitJunction T.one) u c') := by
    intro ψ'
    have h := congrArg (fun f => f u c') (layOp_mul_layOp (B := B) (b := b) (s := s)
      (t := T.dual s) hC (κ, ψ') (φ, ψ))
    refine h.trans ?_
    simp only [sum_apply, smul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single ⟨T.one, T.cupRev s⟩, Finset.sum_eq_single l₁,
      Finset.sum_eq_single (T.unitJunction T.one), mul_assoc]
    · exact fun l _ hl => mul_eq_zero_of_left (mul_eq_zero_of_right _
        (not_not.1 fun h => hl (hchan _ _ h).2)) _
    · simp
    · intro l' _ hl'
      refine Finset.sum_eq_zero fun l _ => by_contra fun h => hl' ?_
      obtain ⟨-, -, -, -, -, h₃, -, h₄⟩ := exists_of_layOp_apply_ne_zero hC (right_ne_zero_of_mul h)
      obtain ⟨l₁', -, l₃'⟩ := labels_junction (T := T) (b := b) C.ends_mid.2 l'
      have hn := (l₃'.symm.trans h₄).trans hnew.symm
      have e := eq_unitJunction (runsAlong Γ b true C.stop.1) (l₁'.symm.trans h₃)
      have e₁ := eq_unitJunction (runsAlong Γ b true C.stop.1) hl₁
      rw [e.1, e₁.1, ← e.2, ← e₁.2, hn]
    · simp
    · exact fun i _ hi => Finset.sum_eq_zero fun l' _ => Finset.sum_eq_zero fun l _ =>
        mul_eq_zero_of_left (mul_eq_zero_of_right _ (not_not.1 fun h => hi (hchan _ _ h).1)) _
    · simp
  rw [← (eq_unitJunction (runsAlong Γ b true C.stop.1) hl₁).1] at hκ
  have hg := hφ
  rw [BondGauge.bend, hφ₁] at hg
  refine mul_ne_zero (star_ne_zero.2 hκ) (mul_ne_zero hg hne) ?_
  rw [star_sum, Finset.sum_mul]
  simp only [← hmul]
  exact h

/-- Let a state be admissible at every vertex, and let the edges at the target of an open path be
empty in one of its configurations. Then a string other than the vacuum takes the state to one with
a configuration that differs from this one only along the path and is not admissible at the
target. -/
theorem exists_op_apply_ne_zero_target (hC : C.stop ≠ C.start) (hs : s ≠ T.one)
    (hne : C.source ≠ C.target) {Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
    (hΩ : ∀ c, Ω c ≠ 0 → ∀ v, T.IsAdmissibleAt Γ b.1 c v)
    {c₀ : (x : E ⊕ V) → T.SiteBasis Γ x} (hc₀ : Ω c₀ ≠ 0)
    (hempty : ∀ d, Γ.vert d = C.target → T.dartLabel Γ c₀ (b.1 (Γ.edge d)) = T.one) :
    ∃ c', C.op T B b s Ω c' ≠ 0 ∧ C.AgreeOff b c' c₀ ∧ ¬ T.IsAdmissibleAt Γ b.1 c' C.target := by
  classical
  have htgt := (ends_notMem_vertices hC).2
  rw [C.source_eq, C.target_eq] at hne
  rw [C.target_eq] at hempty ⊢
  have hgood : ∀ c, C.AgreeOff b c c₀ → T.IsAdmissibleAt Γ b.1 c (Γ.vert C.stop.1) →
      T.dartLabel Γ c (b.1 (Γ.edge C.stop.1)) = T.one := by
    refine fun c hc h => FurtherNotions.WalkerWang.dartLabel_eq_one_of_forall K.trivalent h
      fun d hd hd' => ?_
    rw [hc.1 _ fun x => C.edge_ne (hd ▸ htgt) (fun h => hne (by rw [← hd, h])) hd']
    exact hempty d hd
  let u : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) :=
    WithLp.toLp 2 fun c => if C.AgreeOff b c c₀ then Ω c else 0
  have hu : u c₀ ≠ 0 := by rwa [show u c₀ = Ω c₀ from if_pos ⟨fun _ _ => rfl, fun _ _ => rfl⟩]
  obtain ⟨ψB, hB, -, -, hB₃⟩ := exists_junction T b C.ends_mid.2 s
  obtain ⟨ψ, hψ, hψ'⟩ := exists_junctionOld_eq T (runsAlong Γ b true C.start.1) s
    (T.dartLabel Γ c₀ (b.1 (Γ.edge C.start.1)))
  obtain ⟨ψ', c', h, hoff, h₁, h₂, h₃⟩ := exists_amplitude (B := B) hC (fun w _ => hΩ c₀ hc₀ w) hψ
    hψ' hu Finset.univ (Finset.mem_univ _)
  obtain ⟨l₁, l₂, l₃⟩ := labels_junction (T := T) (b := b) C.ends_mid.2 ψ'
  obtain rfl := hB ψ' (l₁.trans h₁) ((l₂.trans h₂).trans (hempty _ rfl))
  refine ⟨c', ?_, hoff, fun h => hB₃ hs ((l₃.trans h₃).trans (hgood c' hoff h))⟩
  rw [op_eq_sum_layOp, if_neg hC]
  simp only [sum_apply, WithLp.ofLp_sum, Finset.sum_apply] at h ⊢
  rw [Finset.sum_eq_single ψ' (fun ψ'' _ hne => Finset.sum_eq_zero fun ψ _ => by_contra fun h =>
    hne ?_) (by simp)]
  · exact (Finset.sum_congr rfl fun ψ _ => layOp_congr fun c hc =>
      (if_pos (hc.symm.trans hoff)).symm).trans_ne h
  · obtain ⟨c, hc, hc', -, -, h₁, h₂, -⟩ := exists_of_layOp_apply_ne_zero hC h
    exact hB _ h₁ (h₂.trans (hgood c (hc'.symm.trans hoff) (hΩ c hc _)))

/-- Let a state be admissible at every vertex, and let the edges at the source of an open path be
empty in one of its configurations. Then a string other than the vacuum takes the state to one with
a configuration that differs from this one only along the path and is not admissible at the
source. -/
theorem exists_op_apply_ne_zero_source (hC : C.stop ≠ C.start) (hs : s ≠ T.one)
    (hne : C.source ≠ C.target) {Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
    (hΩ : ∀ c, Ω c ≠ 0 → ∀ v, T.IsAdmissibleAt Γ b.1 c v)
    {c₀ : (x : E ⊕ V) → T.SiteBasis Γ x} (hc₀ : Ω c₀ ≠ 0)
    (hempty : ∀ d, Γ.vert d = C.source → T.dartLabel Γ c₀ (b.1 (Γ.edge d)) = T.one) :
    ∃ c', C.op T B b s Ω c' ≠ 0 ∧ C.AgreeOff b c' c₀ ∧ ¬ T.IsAdmissibleAt Γ b.1 c' C.source := by
  classical
  have hsrc := (ends_notMem_vertices hC).1
  rw [C.source_eq, C.target_eq] at hne
  rw [C.source_eq] at hempty ⊢
  have hgood : ∀ c, C.AgreeOff b c c₀ → T.IsAdmissibleAt Γ b.1 c (Γ.vert (Γ.flip C.start.1)) →
      T.dartLabel Γ c (b.1 (Γ.edge C.start.1)) = T.one := by
    intro c hc h
    rw [← Γ.edge_flip_apply]
    refine FurtherNotions.WalkerWang.dartLabel_eq_one_of_forall K.trivalent h fun d hd hd' => ?_
    rw [hc.1 _ fun x => C.edge_ne (hd ▸ hsrc) hd' fun h => hne (by rw [← hd, h])]
    exact hempty d hd
  let u : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) :=
    WithLp.toLp 2 fun c => if C.AgreeOff b c c₀ then Ω c else 0
  have hu : u c₀ ≠ 0 := by rwa [show u c₀ = Ω c₀ from if_pos ⟨fun _ _ => rfl, fun _ _ => rfl⟩]
  obtain ⟨ψA, hA, hA₁, hA₂, hA₃⟩ := exists_junction T b C.ends_mid.1 s
  obtain ⟨l₁, l₂, -⟩ := labels_junction (T := T) (b := b) C.ends_mid.1 ψA
  have hz := sum_layOp_dual_ne_zero (B := B) (s := T.dual s) hC (fun w _ => hΩ c₀ hc₀ w)
    (by rw [← Γ.edge_flip_apply]; exact hempty _ rfl)
    ((l₁.symm.trans hA₁).trans (T.dual_dual s).symm) (l₂.symm.trans hA₂) hu
  rw [T.dual_dual] at hz
  obtain ⟨c', hc'⟩ := not_forall.1 fun h => hz (PiLp.ext h)
  simp only [PiLp.zero_apply, WithLp.ofLp_sum, Finset.sum_apply] at hc'
  obtain ⟨ψ', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc'
  obtain ⟨c, hc, hoff, -, ⟨-, -, h₃⟩, -⟩ := exists_of_layOp_apply_ne_zero hC h
  replace hoff := hoff.trans (ite_ne_right_iff.1 hc).1
  refine ⟨c', ?_, hoff, fun h => hA₃ hs (h₃.trans (hgood c' hoff h))⟩
  rw [op_eq_sum_layOp, if_neg hC]
  simp only [sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  refine (Finset.sum_congr rfl fun ψ' _ => ?_).trans_ne hc'
  refine (Finset.sum_eq_single ψA (fun ψ _ hne => by_contra fun h => hne ?_) (by simp)).trans
    (layOp_congr fun c hc => (if_pos (hc.symm.trans hoff)).symm)
  obtain ⟨c, hc, hc', -, ⟨h₁, h₂, -⟩, -⟩ := exists_of_layOp_apply_ne_zero hC h
  exact hA _ h₁ (h₂.trans (hgood c (hc'.symm.trans hoff) (hΩ c hc _)))

/-- A state with an amplitude at a configuration that is not admissible at a vertex violates the
vertex term there. -/
theorem vertexProj_apply_ne {w : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} {v : V}
    {c : (x : E ⊕ V) → T.SiteBasis Γ x} (hw : w c ≠ 0) (hc : ¬ T.IsAdmissibleAt Γ b.1 c v) :
    T.vertexProj Γ b v w ≠ w := by
  intro h
  have h := congrArg (fun f => f c) h
  simp [vertexProj, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal, hc] at h
  exact hw h.symm

/-- If the part of a state with an empty vertex does not vanish, then the edges at the vertex are
empty in a configuration of the state. -/
theorem exists_forall_dartLabel_eq_one {w : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
    {v : V} (hv : emptyPart Γ T v w ≠ 0) :
    ∃ c, w c ≠ 0 ∧ ∀ d, Γ.vert d = v → T.dartLabel Γ c (b.1 (Γ.edge d)) = T.one := by
  obtain ⟨c, hc⟩ := not_forall.1 fun h => hv (PiLp.ext h)
  rw [emptyPart_apply] at hc
  obtain ⟨hv, hc⟩ := ite_ne_right_iff.1 hc
  exact ⟨c, hc, fun d hd => dartLabel_dir_eq_one_iff.2 (hv d hd)⟩

/-- **A string ends on an edge that is not empty.** Along an open path between different vertices a
string other than the vacuum takes an admissible state to one without configurations in which all
edges at an end are empty. -/
theorem emptyPart_op (hC : C.stop ≠ C.start) (hne : C.source ≠ C.target) (hs : s ≠ T.one)
    {Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} (hΩ : ∀ v, T.vertexProj Γ b v Ω = Ω)
    {w : V} (hw : w = C.source ∨ w = C.target) : emptyPart Γ T w (C.op T B b s Ω) = 0 := by
  classical
  obtain ⟨hsrc, htgt⟩ := ends_notMem_vertices hC
  rw [C.source_eq, C.target_eq] at hw hne
  have key {x : Γ.SidePoint K.mid K.corner} (hx : x.2.1 = false) {ψ : Σ a b c, T.V a b c}
      (h₁ : T.stringLabel Γ b (x.1, K.sideOfEnd b x) ψ = s)
      (h₂ : T.innerLabel Γ b (x.1, K.sideOfEnd b x) ψ = T.one) :
      T.outerLabel Γ b (x.1, K.sideOfEnd b x) ψ ≠ T.one := by
    obtain ⟨φ, hφ, -, -, h⟩ := exists_junction T b hx s
    exact hφ ψ h₁ h₂ ▸ h hs
  refine PiLp.ext fun c' => ?_
  rw [emptyPart_apply]
  refine ite_eq_right_iff.2 fun he => by_contra fun h => ?_
  rw [op_eq_sum_layOp, if_neg hC] at h
  simp only [sum_apply, WithLp.ofLp_sum, Finset.sum_apply] at h
  obtain ⟨ψ', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨ψ, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨c, hc, hoff, -, ⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩ := exists_of_layOp_apply_ne_zero hC h
  have hadm v : T.IsAdmissibleAt Γ b.1 c v :=
    not_not.1 fun h => vertexProj_apply_ne hc h (hΩ v)
  have he' d (hd : Γ.vert d = w) : T.dartLabel Γ c' (b.1 (Γ.edge d)) = T.one :=
    dartLabel_dir_eq_one_iff.2 (he d hd)
  obtain rfl | rfl := hw
  · refine key C.ends_mid.1 h₁ (h₂.trans ?_) (h₃.trans ?_) <;> rw [← Γ.edge_flip_apply]
    · refine FurtherNotions.WalkerWang.dartLabel_eq_one_of_forall K.trivalent (hadm _)
        fun d hd hd' => ?_
      rw [← hoff.1 _ fun x => C.edge_ne (hd ▸ hsrc) hd' fun h => hne (by rw [← hd, h])]
      exact he' d hd
    · exact he' _ rfl
  · refine key C.ends_mid.2 h₄ (h₅.trans ?_) (h₆.trans (he' _ rfl))
    refine FurtherNotions.WalkerWang.dartLabel_eq_one_of_forall K.trivalent (hadm _) fun d hd hd' => ?_
    rw [← hoff.1 _ fun x => C.edge_ne (hd ▸ htgt) (fun h => hne (by rw [← hd, h])) hd']
    exact he' d hd

variable (C)

/-- **The source of a string.** Along an open path between different vertices a string other than
the vacuum takes an admissible state to one that violates the vertex term at the source, if the part
of the state with an empty source does not vanish. -/
theorem vertexProj_source_op_ne (hC : C.stop ≠ C.start) (hne : C.source ≠ C.target)
    (hs : s ≠ T.one) {Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
    (hΩ : ∀ v, T.vertexProj Γ b v Ω = Ω) (h : emptyPart Γ T C.source Ω ≠ 0) :
    T.vertexProj Γ b C.source (C.op T B b s Ω) ≠ C.op T B b s Ω := by
  obtain ⟨c, hc, hv⟩ := exists_forall_dartLabel_eq_one (b := b) h
  obtain ⟨a, ha, -, h⟩ := exists_op_apply_ne_zero_source (B := B) hC hs hne
    (fun c hc v => not_not.1 fun h => vertexProj_apply_ne hc h (hΩ v)) hc hv
  exact vertexProj_apply_ne ha h

/-- **The target of a string.** Along an open path between different vertices a string other than
the vacuum takes an admissible state to one that violates the vertex term at the target, if the part
of the state with an empty target does not vanish. -/
theorem vertexProj_target_op_ne (hC : C.stop ≠ C.start) (hne : C.source ≠ C.target)
    (hs : s ≠ T.one) {Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)}
    (hΩ : ∀ v, T.vertexProj Γ b v Ω = Ω) (h : emptyPart Γ T C.target Ω ≠ 0) :
    T.vertexProj Γ b C.target (C.op T B b s Ω) ≠ C.op T B b s Ω := by
  obtain ⟨c, hc, hv⟩ := exists_forall_dartLabel_eq_one (b := b) h
  obtain ⟨a, ha, -, h⟩ := exists_op_apply_ne_zero_target (B := B) hC hs hne
    (fun c hc v => not_not.1 fun h => vertexProj_apply_ne hc h (hΩ v)) hc hv
  exact vertexProj_apply_ne ha h

/-- **The ends of a string are excitations.** Along an open path between different vertices a string
other than the vacuum takes a ground state to a state that violates the vertex terms at its source
and at its target. -/
theorem vertexProj_op_ne_of_ne (hL : ∀ d, L.HasPassage d)
    (once : ∀ p, ∀ x ∈ L.loop p, ∀ y ∈ L.loop p, x.2.1 = false → y.2.1 = false →
      Γ.edge x.1 = Γ.edge y.1 → x = y)
    (hC : C.stop ≠ C.start) (hne : C.source ≠ C.target) (hs : s ≠ T.one)
    {Ω : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} (hΩ : Ω ∈ L.groundSpace T B b)
    (h0 : Ω ≠ 0) :
    T.vertexProj Γ b C.source (C.op T B b s Ω) ≠ C.op T B b s Ω ∧
      T.vertexProj Γ b C.target (C.op T B b s Ω) ≠ C.op T B b s Ω := by
  simp only [PlaquetteCurves.groundSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero, ContinuousLinearMap.coe_coe] at hΩ
  have h : ∀ v, emptyPart Γ T v Ω ≠ 0 := fun v =>
    emptyPart_ne_zero B b hL once hΩ.1 (fun p _ => hΩ.2 p) h0
  exact ⟨C.vertexProj_source_op_ne hC hne hs hΩ.1 (h _),
    C.vertexProj_target_op_ne hC hne hs hΩ.1 (h _)⟩

end FurtherNotions.BoundaryStrings.StringPath
