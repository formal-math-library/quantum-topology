import Canon.Lemmas.Khovanov.Mutation.DiscMutation
import Canon.Lemmas.CombinatorialMap.CutCircle
import Canon.Lemmas.Diagram.CablePlanar
import Canon.Lemmas.LinkPoly.Mutation.BracketGroups

/-!
# The cable cut along the circle of a mutation

The circle of a mutation of a planar diagram of a knot crosses the cable with `N` copies in `4 N`
points.  The strands of a state of the cable pair the points without crossing
(`Diagram.PD.DiscMutation.groupDart_not_interlaced`).
-/

namespace Diagram

namespace PD

open StateCircles Equiv

variable {D : PD}

/-- The crossings of a knot diagram are all joined by arcs. -/
theorem reflTransGen_edge_of_numComponents_eq_one (h1 : D.numComponentsB = 1)
    (c c' : D.Crossing) :
    Relation.ReflTransGen (fun x y : D.Crossing => ∃ i, (D.edge (x, i)).1 = y) c c' := by
  obtain ⟨o⟩ := D.nonempty_orientation
  set P := Cable.baseStrandPerm D.isBase
  set r := fun x y : D.Crossing => ∃ i, (D.edge (x, i)).1 = y
  have hstep : ∀ d : D.Dart, r d.1 (P d).1 := fun d => ⟨d.2, by
    simp only [P, Cable.baseStrandPerm_apply, D.smooth_fst]⟩
  have hpow : ∀ (n : ℕ) (d : D.Dart), Relation.ReflTransGen r d.1 ((P ^ n) d).1 := by
    intro n d
    induction n with
    | zero => exact Relation.ReflTransGen.refl
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ih.tail (hstep _)
  set d : D.Dart := (c, 0)
  set d' : D.Dart := (c', 0)
  by_cases h : o.out d = o.out d'
  · obtain ⟨n, hn⟩ := (D.sameCycle_baseStrandPerm o h1 d d' h).exists_nat_pow_eq
    have := hpow n d
    rwa [hn] at this
  · obtain ⟨n, hn⟩ := (D.sameCycle_baseStrandPerm o h1 d (D.edge d') (by
      rw [o.out_edge]
      cases hd : o.out d <;> cases hd' : o.out d' <;> simp_all)).exists_nat_pow_eq
    have := hpow n d
    rw [hn] at this
    exact this.tail ⟨(D.edge d').2, by simp only [Prod.eta, D.edge_edge]; rfl⟩

/-- The darts of a knot diagram form one connected piece. -/
theorem connSetoid_of_numComponents_eq_one (h1 : D.numComponentsB = 1) (d d' : D.Dart) :
    connSetoid D.edge (D.smooth fun _ => false) (D.smooth fun _ => true) d d' := by
  obtain ⟨o⟩ := D.nonempty_orientation
  set S := connSetoid D.edge (D.smooth fun _ => false) (D.smooth fun _ => true)
  set P := Cable.baseStrandPerm D.isBase
  have hedge : ∀ x, S x (D.edge x) := fun x => Relation.EqvGen.rel _ _ (Or.inl rfl)
  have hstep : ∀ x, S x (P x) := fun x => Setoid.trans' _ (hedge x) (Setoid.trans' _
    (Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))) (Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))))
  have hpow : ∀ (n : ℕ) x, S x ((P ^ n) x) := by
    intro n x
    induction n with
    | zero => exact Setoid.refl' _ _
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact Setoid.trans' _ ih (hstep _)
  by_cases h : o.out d = o.out d'
  · obtain ⟨n, hn⟩ := (D.sameCycle_baseStrandPerm o h1 d d' h).exists_nat_pow_eq
    exact hn ▸ hpow n d
  · obtain ⟨n, hn⟩ := (D.sameCycle_baseStrandPerm o h1 d (D.edge d') (by
      rw [o.out_edge]
      cases hd : o.out d <;> cases hd' : o.out d' <;> simp_all)).exists_nat_pow_eq
    exact Setoid.trans' _ (hn ▸ hpow n d) (Setoid.symm' _ (hedge d'))

/-- The `4 N` points on the circle, numbered group by group. -/
def circlePoint (N : ℕ) : ZMod 4 × Fin N ≃ Fin (4 * N) := finProdFinEquiv

/-- The number of a point on the circle. -/
theorem val_circlePoint {N : ℕ} (k : ZMod 4) (p : Fin N) :
    (circlePoint N (k, p) : ℕ) = k.val * N + p := by
  show (p : ℕ) + N * k.val = _
  rw [Nat.mul_comm, Nat.add_comm]

/-- The next point is the next copy at one point, or the first at the next. -/
theorem finRotate_circlePoint {N : ℕ} (k : ZMod 4) (p : Fin N) :
    finRotate (4 * N) (circlePoint N (k, p)) =
      circlePoint N (if h : (p : ℕ) + 1 < N then (k, ⟨p + 1, h⟩) else (k + 1, ⟨0, p.pos⟩)) := by
  have hp := p.isLt
  have hval : ∀ i : Fin (4 * N), ((finRotate (4 * N) i : Fin _) : ℕ) = ((i : ℕ) + 1) % (4 * N) := by
    intro i
    have : NeZero (4 * N) := ⟨by omega⟩
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  have hnext : (k + 1).val = (k.val + 1) % 4 := by revert k; decide
  have hk : k.val < 4 := k.val_lt
  refine Fin.ext ?_
  rw [hval, val_circlePoint]
  split_ifs with h
  · rw [val_circlePoint, Nat.mod_eq_of_lt] <;>
      rcases (show k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 by omega) with e | e | e | e <;>
      simp only [e] <;> omega
  · rw [val_circlePoint, hnext]
    rcases (show k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 by omega) with e | e | e | e <;>
      simp only [e]
    iterate 3 rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [show 3 * N + (p : ℕ) + 1 = 4 * N by omega, Nat.mod_self]
    simp

namespace DiscMutation

variable {D' : PD} (M : DiscMutation D D') {N : ℕ}

/-- An arc through the circle has its other end outside. -/
theorem edge_innerEnd_ne (k l : ZMod 4) : D.edge (M.innerEnd k) ≠ M.innerEnd l := fun h => by
  have h₁ := M.inside_outerEnd k
  rw [← M.edge_innerEnd, h, M.inside_innerEnd] at h₁
  exact Bool.false_ne_true h₁.symm

/-- The quarter turn at an end of a group. -/
theorem rot_groupDart (k : ZMod 4) (x : Fin N ⊕ Fin N) :
    ((Cable.rot (D.smooth fun _ => false) (D.smooth fun _ => true) (fun d => !D.isOver d) N
      (D.groupDart M.innerEnd N (k, x))).2.2 : ℕ) =
      Sum.elim (fun p : Fin N => (p.rev : ℕ)) (fun p : Fin N => (p : ℕ)) x := by
  rcases x with p | p <;> simp only [Cable.rot, groupDart, Sum.elim_inl, Sum.elim_inr]
  · rcases Bool.eq_false_or_eq_true (D.isOver (M.innerEnd k)) with h | h <;>
      simp [Cable.pairA, Cable.pairB, h]
  · rcases Bool.eq_false_or_eq_true (D.isOver (D.edge (M.innerEnd k))) with h | h <;>
      simp [Cable.pairA, Cable.pairB, h]

/-- Two face steps along a segment between neighbouring copies. -/
theorem facePerm_facePerm_groupDart (k : ZMod 4) (p q : Fin N) (hpq : (q : ℕ) = p + 1) :
    Cable.facePerm D.isBase N (Cable.facePerm D.isBase N
      (D.groupDart M.innerEnd N (k, Sum.inr p))) = D.groupDart M.innerEnd N (k, Sum.inl q) := by
  have hq := q.isLt
  have h₁ : Cable.facePerm D.isBase N (D.groupDart M.innerEnd N (k, Sum.inr p)) =
      Cable.rot (D.smooth fun _ => false) (D.smooth fun _ => true) (fun d => !D.isOver d) N
        (D.groupDart M.innerEnd N (k, Sum.inl p)) := by
    rw [Cable.facePerm_apply]
    exact congrArg _ (D.gridEdge_groupDart M.innerEnd N k (Sum.inr p))
  rw [h₁]
  simp only [Cable.rot, groupDart, Sum.elim_inl]
  rcases (Bool.eq_false_or_eq_true (D.isOver (M.innerEnd k))).symm with h | h
  · simp only [h, Bool.not_false, if_true, Bool.false_eq_true, if_false, Cable.pairA]
    rw [Cable.facePerm_of_ne_zero_of_false _ _ _ _ _ (by rw [Fin.val_rev]; omega)
      (by rw [D.isBase.t_a, h]; rfl), D.isBase.a_a]
    refine Prod.ext rfl (Prod.ext (Fin.ext ?_) rfl)
    simp only [Fin.val_rev]
    omega
  · simp only [h, Bool.not_true, Bool.false_eq_true, if_false, if_true, Cable.pairB]
    rw [Cable.facePerm_of_ne_zero_of_true _ _ _ _ _ (by rw [Fin.val_rev]; omega)
      (by rw [D.isBase.t_b, h]; rfl), D.isBase.b_b]
    refine Prod.ext rfl (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
    · simp only [Fin.val_rev]
      omega
    · simp only [Fin.val_rev]
      omega

/-- The last copy outside is the corner at the outer end, the first inside that at the inner
end. -/
theorem groupDart_eq_corner (k : ZMod 4) (p : Fin N) :
    ((p : ℕ) + 1 = N → D.groupDart M.innerEnd N (k, Sum.inr p) =
      Cable.corner (fun d => !D.isOver d) N p.pos (M.outerEnd k)) ∧
    ((p : ℕ) = 0 → D.groupDart M.innerEnd N (k, Sum.inl p) =
      Cable.corner (fun d => !D.isOver d) N p.pos (M.innerEnd k)) := by
  constructor <;> intro hp <;>
    simp only [groupDart, Sum.elim_inl, Sum.elim_inr, Cable.corner, M.edge_innerEnd]
  · rcases Bool.eq_false_or_eq_true (D.isOver (M.outerEnd k)) with h | h <;>
      simp [h, Fin.ext_iff, Fin.val_rev] <;> omega
  · rcases Bool.eq_false_or_eq_true (D.isOver (M.innerEnd k)) with h | h <;>
      simp [h, Fin.ext_iff, Fin.val_rev] <;> omega

/-- The neighbouring points of the circle lie on one face of the base diagram. -/
theorem sameCycle_baseFacePerm (h1 : D.numComponentsB = 1) (k : ZMod 4) :
    (Cable.baseFacePerm D.isBase).SameCycle (M.outerEnd k) (M.innerEnd (k + 1)) := by
  have he : Cable.baseFacePerm D.isBase = D.rotPerm * D.edgePerm := Equiv.ext fun d => by
    rw [Cable.baseFacePerm_apply]
    show _ = D.rot (D.edge d)
    rw [rot_eq_ite_smooth]
    unfold Cable.baseRot
    cases h : D.isOver (D.edge d) <;> simp [h]
  rw [he]
  exact (M.sameFace k).resolve_right
    (not_not.2 (reflTransGen_edge_of_numComponents_eq_one h1 _ _))

/-- A face of the cable through a segment between two neighbouring copies at one point of the
circle meets no further segment. -/
theorem eq_of_sameCycle_outer (k l : ZMod 4) (p q : Fin N) (hp : (p : ℕ) + 1 < N)
    (h : (Cable.facePerm D.isBase N).SameCycle (D.groupDart M.innerEnd N (k, Sum.inr p))
      (D.groupDart M.innerEnd N (l, Sum.inr q))) : k = l ∧ p = q := by
  set φ := Cable.facePerm D.isBase N
  set x := D.groupDart M.innerEnd N (k, Sum.inr p)
  have hinj := D.groupDart_injective M.innerEnd_injective M.edge_innerEnd_ne N
  have h2 : φ (φ x) = D.groupDart M.innerEnd N (k, Sum.inl ⟨p + 1, hp⟩) :=
    M.facePerm_facePerm_groupDart k p _ rfl
  have hrot : ∀ z, ((φ (D.groupDart M.innerEnd N z)).2.2 : ℕ) =
      Sum.elim (fun r : Fin N => (r.rev : ℕ)) (fun r : Fin N => (r : ℕ)) z.2.swap := fun z => by
    rw [Cable.facePerm_apply]
    exact (congrArg (fun y : D.Dart × Fin N × Fin N => ((Cable.rot (D.smooth fun _ => false)
      (D.smooth fun _ => true) (fun d => !D.isOver d) N y).2.2 : ℕ))
      (D.gridEdge_groupDart M.innerEnd N z.1 z.2)).trans (M.rot_groupDart z.1 z.2.swap)
  have hx1 : ((φ x).2.2 : ℕ) ≠ 0 := by
    rw [hrot]
    simp only [Sum.swap_inr, Sum.elim_inl, Fin.val_rev]
    omega
  have hx3 : ((φ (φ (φ x))).2.2 : ℕ) ≠ 0 := by
    rw [h2, hrot]
    simp
  have h4 : (φ ^ 4) x = x := by
    have h := Cable.facePerm_pow_four D.isBase N p.pos (φ x) (by
      rintro ⟨d, hd⟩
      exact hx1 (hd ▸ rfl))
    apply φ.injective
    rw [← Perm.mul_apply, ← pow_succ', pow_succ, Perm.mul_apply]
    exact h
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  rw [← Nat.mod_add_div n 4, pow_add, Perm.mul_apply, pow_mul,
    Function.IsFixedPt.perm_pow h4 (n / 4)] at hn
  have hz : ((D.groupDart M.innerEnd N (l, Sum.inr q)).2.2 : ℕ) = 0 := rfl
  have := Nat.mod_lt n (show 4 > 0 by omega)
  interval_cases hn4 : n % 4
  · have e := hinj (show x = _ from hn)
    exact ⟨congrArg Prod.fst e, Sum.inr_injective (congrArg Prod.snd e)⟩
  · exact absurd (hn ▸ hz) hx1
  · have e := hinj (h2.symm.trans hn)
    exact absurd (congrArg Prod.snd e) Sum.inl_ne_inr
  · exact absurd (hn ▸ hz) hx3

/-- The corners at the outer ends lie on one face of the base diagram only when alternate. -/
theorem not_three_corners (h1 : D.numComponentsB = 1) {i j k : ZMod 4} (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (hi : (Cable.baseFacePerm D.isBase).SameCycle (M.outerEnd i) (M.outerEnd j))
    (hj : (Cable.baseFacePerm D.isBase).SameCycle (M.outerEnd j) (M.outerEnd k)) : False := by
  obtain ⟨χ, h1', h2'⟩ := (D.isPlanar).exists_checkerboard
  have hinv : ∀ d, χ (Cable.baseFacePerm D.isBase d) = χ d := fun d => by
    rw [Cable.baseFacePerm_apply]
    unfold Cable.baseRot
    split <;> rw [D.checkerboard_smooth h1' h2', h2', Bool.not_not]
  have halt : ∀ l, χ (M.outerEnd (l + 1)) = !χ (M.outerEnd l) := fun l => by
    rw [← M.edge_innerEnd (l + 1), h2',
      ← (M.sameCycle_baseFacePerm h1 l).apply_eq_of_invariant hinv]
  have e₁ := hi.apply_eq_of_invariant hinv
  have e₂ := hj.apply_eq_of_invariant hinv
  have hadj : ∀ a b c : ZMod 4, a ≠ b → b ≠ c → a ≠ c →
      b = a + 1 ∨ a = b + 1 ∨ c = b + 1 ∨ b = c + 1 ∨ c = a + 1 ∨ a = c + 1 := by decide
  have hne : ∀ l, χ (M.outerEnd (l + 1)) ≠ χ (M.outerEnd l) := fun l => by simp [halt l]
  rcases hadj i j k hij hjk hik with h | h | h | h | h | h
  · exact hne i (h ▸ e₁.symm)
  · exact hne j (h ▸ e₁)
  · exact hne j (h ▸ e₂.symm)
  · exact hne k (h ▸ e₂)
  · exact hne i (h ▸ (e₁.trans e₂).symm)
  · exact hne k (h ▸ e₁.trans e₂)

/-- The circle of the mutation on the cable with `N` copies, with the points numbered group by
group. -/
noncomputable def cableCut (h1 : D.numComponentsB = 1) (N : ℕ) :
    CombinatorialMapB.CircleCut (Cable.rotPerm D.isBase N) (Cable.edgePerm D.isBase N) (4 * N) where
  inside x := M.inside x.1.1
  innerEnd i :=
    D.groupDart M.innerEnd N (((circlePoint N).symm i).1, Sum.inl ((circlePoint N).symm i).2)
  innerEnd_injective i j h := by
    have e := D.groupDart_injective M.innerEnd_injective M.edge_innerEnd_ne N h
    simp only [Prod.mk.injEq, Sum.inl.injEq] at e
    exact (circlePoint N).symm.injective (Prod.ext e.1 e.2)
  inside_rot x := by
    show M.inside (Cable.rot _ _ _ _ x).1.1 = _
    unfold Cable.rot
    split <;> simp only [Cable.pairA, Cable.pairB, D.smooth_fst]
  inside_innerEnd i := M.inside_innerEnd _
  inside_edge_innerEnd i := by
    show M.inside (D.gridEdge N _).1.1 = false
    rw [D.gridEdge_groupDart]
    show M.inside (D.edge _).1 = false
    rw [M.edge_innerEnd, M.inside_outerEnd]
  edge_crossing x hx := by
    obtain ⟨d, r, s⟩ := x
    have hx : M.inside (D.gridEdge N (d, r, s)).1.1 ≠ M.inside d.1 := hx
    by_cases hs : (s : ℕ) = 0
    · rw [show D.gridEdge N (d, r, s) = _ from dif_pos hs] at hx
      obtain ⟨k, hk⟩ := M.edge_crossing d hx
      obtain rfl : s = ⟨0, r.pos⟩ := Fin.ext hs
      rcases hk with rfl | rfl
      · obtain ⟨p, hp⟩ : ∃ p, D.groupDart M.innerEnd N (k, Sum.inl p) =
            (M.innerEnd k, r, ⟨0, r.pos⟩) := by
          refine ⟨if D.isOver (M.innerEnd k) then r else r.rev, ?_⟩
          simp only [groupDart, Sum.elim_inl]
          split <;> simp
        refine ⟨circlePoint N (k, p), Or.inl ?_⟩
        rw [← hp, Equiv.symm_apply_apply]
      · obtain ⟨p, hp⟩ : ∃ p, D.groupDart M.innerEnd N (k, Sum.inr p) =
            (M.outerEnd k, r, ⟨0, r.pos⟩) := by
          refine ⟨if D.isOver (M.outerEnd k) then r.rev else r, ?_⟩
          simp only [groupDart, Sum.elim_inr, M.edge_innerEnd]
          split <;> simp
        refine ⟨circlePoint N (k, p), Or.inr ?_⟩
        rw [Equiv.symm_apply_apply, ← hp]
        exact (D.gridEdge_groupDart M.innerEnd N k (Sum.inl p)).symm
    · rw [show D.gridEdge N (d, r, s) = _ from dif_neg hs] at hx
      simp only [D.smooth_fst] at hx
      exact absurd rfl hx
  sameFace i := by
    obtain ⟨⟨k, p⟩, rfl⟩ := (circlePoint N).surjective i
    rw [finRotate_circlePoint k p, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      show Cable.edgePerm D.isBase N (D.groupDart M.innerEnd N (k, Sum.inl p)) =
        D.groupDart M.innerEnd N (k, Sum.inr p) from
          D.gridEdge_groupDart M.innerEnd N k (Sum.inl p)]
    show (Cable.facePerm D.isBase N).SameCycle _ _
    by_cases hp : (p : ℕ) + 1 < N
    · rw [dif_pos hp]
      refine ⟨((2 : ℕ) : ℤ), ?_⟩
      rw [zpow_natCast, pow_two, Perm.mul_apply]
      exact M.facePerm_facePerm_groupDart k p _ rfl
    · rw [dif_neg hp]
      show (Cable.facePerm D.isBase N).SameCycle (D.groupDart _ _ (k, Sum.inr p))
        (D.groupDart _ _ ((k + 1 : ZMod 4), Sum.inl ⟨0, p.pos⟩))
      rw [(M.groupDart_eq_corner k p).1 (by omega),
        (M.groupDart_eq_corner (k + 1) ⟨0, p.pos⟩).2 rfl]
      obtain ⟨n, hn⟩ := (M.sameCycle_baseFacePerm h1 k).exists_nat_pow_eq
      refine ⟨(n : ℤ), ?_⟩
      rw [zpow_natCast, ← hn]
      clear hn
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Perm.mul_apply, ih, Cable.facePerm_corner, ← Perm.mul_apply,
          ← pow_succ']
  not_three i j l hij hjl hil := by
    obtain ⟨⟨a, p⟩, rfl⟩ := (circlePoint N).surjective i
    obtain ⟨⟨b, q⟩, rfl⟩ := (circlePoint N).surjective j
    obtain ⟨⟨c, r⟩, rfl⟩ := (circlePoint N).surjective l
    intro h h'
    have hα : ∀ (u : ZMod 4) (s : Fin N), Cable.edgePerm D.isBase N
        (D.groupDart M.innerEnd N (u, Sum.inl s)) = D.groupDart M.innerEnd N (u, Sum.inr s) :=
      fun u s => D.gridEdge_groupDart M.innerEnd N u (Sum.inl s)
    simp only [Equiv.symm_apply_apply, hα] at h h'
    have hlast : ∀ (u v : ZMod 4) (s t : Fin N), (u, s) ≠ (v, t) →
        (Cable.facePerm D.isBase N).SameCycle (D.groupDart M.innerEnd N (u, Sum.inr s))
          (D.groupDart M.innerEnd N (v, Sum.inr t)) → (s : ℕ) + 1 = N := by
      intro u v s t hne hc
      by_contra hs
      have := s.isLt
      obtain ⟨e₁, e₂⟩ := M.eq_of_sameCycle_outer u v s t (by omega) hc
      exact hne (Prod.ext e₁ e₂)
    have hne : ∀ {u v : ZMod 4 × Fin N}, circlePoint N u ≠ circlePoint N v → u ≠ v :=
      fun h e => h (e ▸ rfl)
    have hp := hlast a b p q (hne hij) h
    have hq := hlast b c q r (hne hjl) h'
    have hr := hlast c b r q (hne hjl).symm h'.symm
    obtain rfl : p = q := Fin.ext (by omega)
    obtain rfl : p = r := Fin.ext (by omega)
    rw [(M.groupDart_eq_corner a p).1 hp, (M.groupDart_eq_corner b p).1 hp] at h
    rw [(M.groupDart_eq_corner b p).1 hp, (M.groupDart_eq_corner c p).1 hp] at h'
    have hdown : ∀ d d', (Cable.facePerm D.isBase N).SameCycle
        (Cable.corner (fun x => !D.isOver x) N p.pos d)
        (Cable.corner (fun x => !D.isOver x) N p.pos d') →
        (Cable.baseFacePerm D.isBase).SameCycle d d' := by
      intro d d' hd
      obtain ⟨n, hn⟩ := hd.exists_nat_pow_eq
      have e : ∀ m,
          (Cable.facePerm D.isBase N ^ m) (Cable.corner (fun x => !D.isOver x) N p.pos d) =
          Cable.corner (fun x => !D.isOver x) N p.pos ((Cable.baseFacePerm D.isBase ^ m) d) := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => rw [pow_succ', Perm.mul_apply, ih, Cable.facePerm_corner, ← Perm.mul_apply,
            ← pow_succ']
      rw [e] at hn
      exact ⟨n, by rw [zpow_natCast]; exact Cable.corner_injective N p.pos hn⟩
    exact M.not_three_corners h1 (fun e => hne hij (Prod.ext e rfl))
      (fun e => hne hjl (Prod.ext e rfl)) (fun e => hne hil (Prod.ext e rfl))
      (hdown _ _ h) (hdown _ _ h')

open CombinatorialMapB in
/-- **The pairing of the points on the circle by a state of the cable is crossingless.**  Two
strands inside the circle do not join the points at interlaced places. -/
theorem groupDart_not_interlaced (h1 : D.numComponentsB = 1)
    (g : (D.cable fun _ => N).Crossing → Fin 3) (hg : ∀ c, g c ≠ 2) {a a' b b' : ZMod 4}
    {p p' q q' : Fin N}
    (hab : a.val * N + p < b.val * N + q)
    (hba : b.val * N + q < a'.val * N + p')
    (hab' : a'.val * N + p' < b'.val * N + q')
    (ha : StateCircles.circleSetoid (rewire (D.gridEdge N) (D.groupDart M.innerEnd N) id)
      (triPairing (Cable.pairA (D.smooth fun _ => false) N) (Cable.pairB (D.smooth fun _ => true) N)
        (fun y => ((D.cableEquiv N).symm y).1) g)
      (D.groupDart M.innerEnd N (a, Sum.inl p)) (D.groupDart M.innerEnd N (a', Sum.inl p'))) :
    ¬ StateCircles.circleSetoid (rewire (D.gridEdge N) (D.groupDart M.innerEnd N) id)
      (triPairing (Cable.pairA (D.smooth fun _ => false) N) (Cable.pairB (D.smooth fun _ => true) N)
        (fun y => ((D.cableEquiv N).symm y).1) g)
      (D.groupDart M.innerEnd N (b, Sum.inl q)) (D.groupDart M.innerEnd N (b', Sum.inl q')) := by
  classical
  have hN : 0 < N := p.pos
  set cr := fun y : D.Dart × Fin N × Fin N => ((D.cableEquiv N).symm y).1 with hcr₀
  set A := Cable.pairA (D.smooth fun _ => false) N
  set B := Cable.pairB (D.smooth fun _ => true) N
  let σ := Cable.rotPerm D.isBase N
  let α := Cable.edgePerm D.isBase N
  let K : CircleCut σ α (4 * N) := M.cableCut h1 N
  have hrot : ∀ x, σ x = if !D.isOver x.1 then A x else B x := fun _ => rfl
  have hS : IsSmoothingPair (D.gridEdge N) A B cr := D.isSmoothingPair_cableEquiv N
  have hσ : ∀ x, cr (σ x) = cr x := fun x => by
    rw [hrot]
    split
    · exact hS.cr_a x
    · exact hS.cr_b x
  have hpair : ∀ x, (A x = σ x ∨ σ (A x) = x) ∧ (B x = σ x ∨ σ (B x) = x) := by
    intro x
    have e₁ : ∀ y, D.isOver y.1 = false → σ y = A y := fun y hy => if_pos (by simp [hy])
    have e₂ : ∀ y, D.isOver y.1 = true → σ y = B y := fun y hy => if_neg (by simp [hy])
    have hA : D.isOver (A x).1 = !D.isOver x.1 :=
      Bool.not_inj ((D.isBase.t_a x.1).trans rfl)
    have hB : D.isOver (B x).1 = !D.isOver x.1 :=
      Bool.not_inj ((D.isBase.t_b x.1).trans rfl)
    cases hx : D.isOver x.1 <;> rw [hx] at hA hB
    · exact ⟨Or.inl (e₁ x hx).symm, Or.inr ((e₂ _ hB).trans (hS.b_b x))⟩
    · exact ⟨Or.inr ((e₁ _ hA).trans (hS.a_a x)), Or.inl (e₂ x hx).symm⟩
  set τ := triPairing A B cr g with hτdef
  have hτσ : ∀ x, τ x = σ x ∨ σ (τ x) = x := fun x => by
    rcases (show g (cr x) = 0 ∨ g (cr x) = 1 by
      have := hg (cr x); revert this; generalize g (cr x) = u; fin_cases u <;> simp) with h | h
    · rw [hτdef, triPairing_zero h]
      exact (hpair x).1
    · rw [hτdef, triPairing_one h]
      exact (hpair x).2
  -- one piece
  obtain ⟨χ₀, hχ1, hχ2⟩ := (D.isPlanar).exists_checkerboard
  have hone : Nat.card (Quotient (connSetoid D.edge (D.smooth fun _ => false)
      (D.smooth fun _ => true))) ≤ 1 := by
    have : Subsingleton (Quotient (connSetoid D.edge (D.smooth fun _ => false)
        (D.smooth fun _ => true))) :=
      ⟨fun u v => Quotient.inductionOn₂ u v fun d d' =>
        Quotient.sound (connSetoid_of_numComponents_eq_one h1 d d')⟩
    exact Finite.card_le_one_iff_subsingleton.2 this
  have hsub : Subsingleton (Quotient (connSetoid (D.gridEdge N) B A)) :=
    Finite.card_le_one_iff_subsingleton.1 ((Cable.card_connSetoid_le D.isBase N hN).trans hone)
  have hne : Nonempty (Quotient (connSetoid (D.gridEdge N) B A)) :=
    ⟨Quotient.mk _ (D.groupDart M.innerEnd N (a, Sum.inl p))⟩
  have hconn : ∀ d d', Relation.EqvGen (fun x y => y = σ x ∨ y = α x) d d' := by
    intro d d'
    have h : connSetoid (D.gridEdge N) B A d d' := Quotient.exact (Subsingleton.elim _ _)
    have hle : connSetoid (D.gridEdge N) B A ≤
        Relation.EqvGen.setoid fun x y => y = σ x ∨ y = α x := by
      refine Setoid.eqvGen_le ?_
      rintro x y (rfl | rfl | rfl)
      · exact Relation.EqvGen.rel _ _ (Or.inr rfl)
      · rcases (hpair x).2 with e | e
        · exact Relation.EqvGen.rel _ _ (Or.inl e)
        · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl e.symm))
      · rcases (hpair x).1 with e | e
        · exact Relation.EqvGen.rel _ _ (Or.inl e)
        · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inl e.symm))
    exact hle h
  -- Euler's formula
  have hC : 4 * Fintype.card (D.cable fun _ => N).Crossing = Nat.card D.Dart * (N * N) := by
    rw [Fintype.card_fin, D.numCrossings_cable_const, Nat.card_eq_fintype_card, D.fintype_card_dart]
    ring
  have hfaces := Cable.card_cycles_facePerm_of_genus_zero D.isBase N hχ2
    (D.checkerboard_smooth hχ1 hχ2 _) (D.checkerboard_smooth hχ1 hχ2 _) hS.symm hN
    (D.isPlanar).card_cycles_baseFacePerm hC
  rw [Nat.card_eq_one_iff_unique.2 ⟨hsub, hne⟩] at hfaces
  have hV : numOrbits ({σ} : Set (Perm (D.Dart × Fin N × Fin N))) =
      Nat.card (D.cable fun _ => N).Crossing := by
    refine numOrbits_singleton_eq_card_of_classifier σ cr hσ
      (D.surjective_cableEquiv_symm_fst N) fun x y hxy => ?_
    have hA : ∀ z, σ.SameCycle z (A z) := fun z => by
      rcases (hpair z).1 with e | e
      · exact ⟨1, by rw [zpow_one, e]⟩
      · exact Perm.SameCycle.symm ⟨1, by rw [zpow_one, e]⟩
    have hB : ∀ z, σ.SameCycle z (B z) := fun z => by
      rcases (hpair z).2 with e | e
      · exact ⟨1, by rw [zpow_one, e]⟩
      · exact Perm.SameCycle.symm ⟨1, by rw [zpow_one, e]⟩
    rcases hS.fibre x y hxy.symm with rfl | rfl | rfl | rfl
    · exact Perm.SameCycle.refl _ _
    · exact hA x
    · exact hB x
    · exact (hB x).trans (hA _)
  have hα' : ∀ d, α d ≠ d := hS.α_ne
  have hE : numOrbits ({σ} : Set (Perm (D.Dart × Fin N × Fin N))) +
      numOrbits ({σ * α} : Set (Perm (D.Dart × Fin N × Fin N))) =
      numOrbits ({α} : Set (Perm (D.Dart × Fin N × Fin N))) + 2 := by
    have hcard := card_eq_two_mul_numOrbits (α := α) hS.α_α hα'
    have hF : numOrbits ({σ * α} : Set (Perm (D.Dart × Fin N × Fin N))) = _ :=
      (numOrbits_singleton _).trans hfaces
    rw [hV, hF, Nat.card_eq_fintype_card]
    have e : Fintype.card (D.Dart × Fin N × Fin N) =
        4 * Fintype.card (D.cable fun _ => N).Crossing := by
      rw [hC, Nat.card_eq_fintype_card]
      simp [Fintype.card_prod]
    rw [e] at hcard
    omega
  have hχα := Cable.oE_edge D.isBase N hχ2 (D.checkerboard_smooth hχ1 hχ2 _)
    (D.checkerboard_smooth hχ1 hχ2 _)
  have hχσ : ∀ x, Cable.oE (fun d => !D.isOver d) N χ₀ (σ x) =
      !Cable.oE (fun d => !D.isOver d) N χ₀ x := fun x => by
    rw [hrot]
    split
    · exact Cable.oE_pairA D.isBase N (D.checkerboard_smooth hχ1 hχ2 _) x
    · exact Cable.oE_pairB D.isBase N (D.checkerboard_smooth hχ1 hχ2 _) x
  have hχ : ∀ x, Cable.oE (fun d => !D.isOver d) N χ₀ (σ (α x)) =
      Cable.oE (fun d => !D.isOver d) N χ₀ x := fun x => by
    rw [hχσ, show α x = D.gridEdge N x from rfl, hχα, Bool.not_not]
  have hτA : ∀ x, τ (τ x) = x := hS.triPairing_triPairing g
  have hτne : ∀ x, τ x ≠ x := hS.triPairing_ne (Cable.pairA_ne_pairB D.isBase N) g
  -- the same cut
  have hinj := D.groupDart_injective M.innerEnd_injective M.edge_innerEnd_ne N
  have hrew : rewire (D.gridEdge N) (D.groupDart M.innerEnd N) id = rewire (⇑α) K.ends id := by
    have hin : ∀ k r, K.innerEnd (circlePoint N (k, r)) =
        D.groupDart M.innerEnd N (k, Sum.inl r) := fun k r => by
      simp only [K, cableCut, Equiv.symm_apply_apply]
    have hends : ∀ (u : Bool) k r, K.ends (u, circlePoint N (k, r)) =
        D.groupDart M.innerEnd N (k, if u then Sum.inl r else Sum.inr r) := fun u k r => by
      cases u
      · exact (congrArg α (hin k r)).trans (D.gridEdge_groupDart M.innerEnd N k (Sum.inl r))
      · exact hin k r
    funext x
    by_cases h : ∃ z, D.groupDart M.innerEnd N z = x
    · obtain ⟨⟨k, z⟩, rfl⟩ := h
      rw [rewire_att _ hinj]
      obtain ⟨qq, hqq⟩ : ∃ qq, K.ends qq = D.groupDart M.innerEnd N (k, z) := by
        rcases z with r | r
        · exact ⟨(true, circlePoint N (k, r)), hends true k r⟩
        · exact ⟨(false, circlePoint N (k, r)), hends false k r⟩
      rw [← hqq, rewire_att _ K.ends_injective]
      exact hqq.symm
    · rw [rewire_of_forall_ne _ _ fun z hz => h ⟨z, hz⟩, rewire_of_forall_ne]
      · rfl
      rintro ⟨u, i⟩ hi
      obtain ⟨⟨k, r⟩, rfl⟩ := (circlePoint N).surjective i
      exact h ⟨_, (hends u k r).symm.trans hi⟩
  rw [hrew] at ha ⊢
  have key := K.not_interlaced hS.α_α hα' hconn hE hχ hχα hτA hτne hτσ
    (x := circlePoint N (a, p)) (y := circlePoint N (b, q))
    (x' := circlePoint N (a', p')) (y' := circlePoint N (b', q'))
    (by rw [Fin.lt_def, val_circlePoint, val_circlePoint]; exact hab)
    (by rw [Fin.lt_def, val_circlePoint, val_circlePoint]; exact hba)
    (by rw [Fin.lt_def, val_circlePoint, val_circlePoint]; exact hab')
  simp only [K, cableCut, Equiv.symm_apply_apply] at key
  exact key ha

end DiscMutation

end PD

end Diagram
