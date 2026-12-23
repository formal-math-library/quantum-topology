import Canon.Lemmas.Combinatorics.FourGroupPairing
import Canon.Lemmas.Khovanov.Mutation.TurnedCode
import Canon.Lemmas.LinkPoly.Mutation.BracketInsert
import Canon.Lemmas.LinkPoly.Mutation.BracketPlanar
import Canon.Lemmas.StateCircles.GlueWeight
import Canon.Lemmas.StateCircles.StateSumEquiv

/-!
# The cabled brackets of a knot and its mutant

With projector weights at the four groups of copies of the arcs through the circle of a mutation,
a state of the cable has a value unless the points inside are joined across the groups; then their
pairing is fixed by the turn.  Hence a diagram of a knot and its mutant have the same multi-bracket
with every Chebyshev polynomial `S N`
(`Diagram.PD.DiscMutation.multiBracket_chebyshevS_eq`).
-/

namespace Diagram

namespace PD

open StateCircles TemperleyLiebB LinkPoly

namespace DiscMutation

variable {D D' : PD} (M : DiscMutation D D') {N : ℕ}

/-- The inner ends of the turned code, by the point of the circle at which they now lie. -/
def turnedEnd (k : ZMod 4) : D'.Dart := M.dart (M.innerEnd (M.perm k))

/-- The other ends are the outer ends. -/
theorem edge_turnedEnd (k : ZMod 4) : D'.edge (M.turnedEnd k) = M.dart (M.outerEnd k) := by
  rw [turnedEnd, M.edge_dart_innerEnd, M.perm_perm]

/-- The turn of the ends of the groups: inside the groups are permuted, and the copies too when
the plane is reversed. -/
def turnPoint (p : ZMod 4 × (Fin N ⊕ Fin N)) : ZMod 4 × (Fin N ⊕ Fin N) :=
  Sum.elim (fun i => (M.perm p.1, Sum.inl (if M.reverses then i.rev else i)))
    (fun i => (p.1, Sum.inr i)) p.2

/-- Turning twice gives the ends back. -/
theorem turnPoint_turnPoint (p : ZMod 4 × (Fin N ⊕ Fin N)) : M.turnPoint (M.turnPoint p) = p := by
  obtain ⟨k, i | i⟩ := p
  · simp only [turnPoint, Sum.elim_inl, M.perm_perm]
    cases M.reverses <;> simp
  · rfl

/-- The darts of the cable of the turned code. -/
def cableDart (N : ℕ) : D.Dart × Fin N × Fin N ≃ D'.Dart × Fin N × Fin N :=
  M.dart.prodCongr (Equiv.refl _)

/-- The ends of the groups of the turned code. -/
theorem cableDart_groupDart (p : ZMod 4 × (Fin N ⊕ Fin N)) :
    M.cableDart N (D.groupDart M.innerEnd N (M.turnPoint p)) = D'.groupDart M.turnedEnd N p := by
  obtain ⟨k, i | i⟩ := p
  · refine Prod.ext rfl (Prod.ext ?_ rfl)
    simp only [cableDart, groupDart, turnPoint, turnedEnd, Sum.elim_inl, Equiv.prodCongr_apply,
      Prod.map_snd, Equiv.refl_apply, M.isOver_dart, M.inside_innerEnd, Bool.true_and]
    rcases Bool.eq_false_or_eq_true (D.isOver (M.innerEnd (M.perm k))) with h | h <;>
      cases M.reverses <;> simp [h]
  · simp only [cableDart, groupDart, turnPoint, Sum.elim_inr, Equiv.prodCongr_apply, Prod.map,
      Equiv.refl_apply, M.edge_turnedEnd, M.edge_innerEnd, M.isOver_dart, M.inside_outerEnd,
      Bool.false_and, Bool.bne_false]

/-- The smoothings of the cable correspond. -/
theorem cableDart_pair (x : D.Dart × Fin N × Fin N) :
    M.cableDart N (Cable.pairA (D.smooth fun _ => false) N x) =
        Cable.pairA (D'.smooth fun _ => false) N (M.cableDart N x) ∧
      M.cableDart N (Cable.pairB (D.smooth fun _ => true) N x) =
        Cable.pairB (D'.smooth fun _ => true) N (M.cableDart N x) := by
  have h : ∀ (v : Bool) d, M.dart (D.smooth (fun _ => v) d) =
      D'.smooth (fun _ => v) (M.dart d) := by
    intro v d
    rw [← M.smooth_dart]
    congr 1
  exact ⟨Prod.ext (h false x.1) rfl, Prod.ext (h true x.1) rfl⟩

/-- A dart at which an arc of the cable crosses the circle is an end of a group. -/
theorem inside_gridEdge {x : D.Dart × Fin N × Fin N}
    (hx : ∀ p, D.groupDart M.innerEnd N p ≠ x) :
    M.inside (D.gridEdge N x).1.1 = M.inside x.1.1 ∧
      ((x.2.2 : ℕ) = 0 → M.inside (D.edge x.1).1 = M.inside x.1.1) := by
  obtain ⟨d, r, s⟩ := x
  have h0 : (s : ℕ) = 0 → M.inside (D.edge d).1 = M.inside d.1 := fun hs => by
    by_contra hne
    obtain ⟨k, hk⟩ := M.edge_crossing d hne
    obtain ⟨z, hz⟩ := exists_groupDart_eq (D := D) (e := M.innerEnd) k
      (hk.imp_right fun h => h.trans (M.edge_innerEnd k).symm) r
    exact hx (k, z) (hz.trans (Prod.ext rfl (Prod.ext rfl (Fin.ext hs.symm))))
  refine ⟨?_, h0⟩
  by_cases hs : (s : ℕ) = 0
  · rw [show D.gridEdge N (d, r, s) = _ from dif_pos hs]
    exact h0 hs
  · rw [show D.gridEdge N (d, r, s) = _ from dif_neg hs]
    simp only [D.smooth_fst]

/-- The arcs of the cable off the groups correspond. -/
theorem cableDart_gridEdge {x : D.Dart × Fin N × Fin N}
    (hx : ∀ p, D.groupDart M.innerEnd N p ≠ x) :
    M.cableDart N (D.gridEdge N x) = D'.gridEdge N (M.cableDart N x) := by
  have hin := (M.inside_gridEdge hx).2
  obtain ⟨d, r, s⟩ := x
  by_cases hs : (s : ℕ) = 0
  · have he := M.edge_dart d (hin hs)
    rw [show D.gridEdge N (d, r, s) = _ from dif_pos hs,
      show D'.gridEdge N (M.cableDart N (d, r, s)) = _ from dif_pos hs]
    refine Prod.ext he.symm (Prod.ext ?_ rfl)
    simp only [cableDart, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply]
    unfold Cable.flip
    simp only [he, M.isOver_dart, hin hs]
    rcases Bool.eq_false_or_eq_true (D.isOver d) with h | h <;>
      rcases Bool.eq_false_or_eq_true (D.isOver (D.edge d)) with h' | h' <;>
      rcases Bool.eq_false_or_eq_true (M.inside d.1 && M.reverses) with h'' | h'' <;>
      simp [h, h', h'']
  · rw [show D.gridEdge N (d, r, s) = _ from dif_neg hs,
      show D'.gridEdge N (M.cableDart N (d, r, s)) = _ from dif_neg hs]
    refine Prod.ext ?_ rfl
    have h := (M.cableDart_pair (D.smooth (fun _ => true) d, r, s)).1
    have h' := (M.cableDart_pair (d, r, s)).2
    exact (congrArg Prod.fst h).trans (congrArg (D'.smooth fun _ => false) (congrArg Prod.fst h'))

/-- **The turned cable is the cable with the ends inside turned.** -/
theorem cableSum_turned {R : Type*} [CommRing R] (A : Rˣ)
    (κs : ZMod 4 → Fin N ⊕ Fin N → Fin N ⊕ Fin N) :
    D'.cableSum A M.turnedEnd N κs =
      stateSumAt A (rewire (D.gridEdge N) (D.groupDart M.innerEnd N)
          (M.turnPoint ∘ glueCuts κs ∘ M.turnPoint))
        (Cable.pairA (D.smooth fun _ => false) N) (Cable.pairB (D.smooth fun _ => true) N)
        (fun y => ((D.cableEquiv N).symm y).1) (fun _ => 0) Finset.univ := by
  have hinj := D.groupDart_injective M.innerEnd_injective M.edge_innerEnd_ne N
  have hinj' : Function.Injective (D'.groupDart M.turnedEnd N) := fun p q h => by
    rw [← M.cableDart_groupDart, ← M.cableDart_groupDart] at h
    have := congrArg M.turnPoint (hinj ((M.cableDart N).injective h))
    rwa [M.turnPoint_turnPoint, M.turnPoint_turnPoint] at this
  refine (stateSumAt_univ_eq_of_equiv A (M.cableDart N) (D.isSmoothingPair_cableEquiv N)
    (D'.isSmoothingPair_cableEquiv N) (D.surjective_cableEquiv_symm_fst N)
    (D'.surjective_cableEquiv_symm_fst N) (fun x => ?_) (fun x => (M.cableDart_pair x).1)
    fun x => (M.cableDart_pair x).2).symm
  by_cases hx : ∃ p, D.groupDart M.innerEnd N p = x
  · obtain ⟨p, rfl⟩ := hx
    rw [rewire_att _ hinj, Function.comp_apply, Function.comp_apply, M.cableDart_groupDart,
      ← M.turnPoint_turnPoint p, M.cableDart_groupDart, rewire_att _ hinj',
      M.turnPoint_turnPoint]
  · have hx' : ∀ p, D.groupDart M.innerEnd N p ≠ x := fun p hp => hx ⟨p, hp⟩
    rw [rewire_of_forall_ne _ _ hx', rewire_of_forall_ne, M.cableDart_gridEdge hx']
    intro p hp
    rw [← M.cableDart_groupDart] at hp
    exact hx' _ ((M.cableDart N).injective hp)

/-- **Projector weights at the four groups do not see the turn.** -/
theorem sum_prod_weight_mul_cableSum_turned (h1 : D.numComponentsB = 1) {R : Type*} [CommRing R]
    (A : Rˣ) {w : (Fin N ⊕ Fin N → Fin N ⊕ Fin N) → R}
    (hw : IsProjectorWeight (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) w) :
    ∑ κs, (∏ k, w (κs k)) * D'.cableSum A M.turnedEnd N κs =
      ∑ κs, (∏ k, w (κs k)) * D.cableSum A M.innerEnd N κs := by
  classical
  simp_rw [M.cableSum_turned A]
  unfold cableSum stateSumAt
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  set δ : R := -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2
  set att := D.groupDart M.innerEnd N with hatt₀
  set live := liveState (fun _ => (0 : Fin 3))
    (Finset.univ : Finset (D.cable fun _ => N).Crossing) T
    with hlive
  set τ := triPairing (Cable.pairA (D.smooth fun _ => false) N)
    (Cable.pairB (D.smooth fun _ => true) N) (fun y => ((D.cableEquiv N).symm y).1) live with hτdef
  have hg : ∀ c, live c ≠ 2 := fun c => by
    rw [hlive]
    by_cases hc : c ∈ T
    · rw [liveState_of_mem (Finset.mem_univ c) hc]
      decide
    · rw [liveState_of_notMem (Finset.mem_univ c) hc]
      decide
  have hS := D.isSmoothingPair_cableEquiv N
  have hinj : Function.Injective att :=
    D.groupDart_injective M.innerEnd_injective M.edge_innerEnd_ne N
  obtain ⟨π, hπne, hππ, hπ, -⟩ := exists_rewirePartner (α := D.gridEdge N) (τ := τ) (att := att)
    hS.α_α hS.α_ne (hS.triPairing_triPairing live)
    (hS.triPairing_ne (Cable.pairA_ne_pairB D.isBase N) live) hinj
    fun p => ⟨(p.1, p.2.swap), D.gridEdge_groupDart M.innerEnd N p.1 p.2⟩
  obtain ⟨c, hc⟩ := exists_numCircles_rewire hinj hπ
  set σ : ZMod 4 × (Fin N ⊕ Fin N) → ZMod 4 × (Fin N ⊕ Fin N) := M.turnPoint
  have hσ : ∀ p, σ (σ p) = p := M.turnPoint_turnPoint
  have hturn : ∀ G : ZMod 4 × (Fin N ⊕ Fin N) → ZMod 4 × (Fin N ⊕ Fin N),
      StateCircles.numCircles (σ ∘ G ∘ σ) π = StateCircles.numCircles G (σ ∘ π ∘ σ) := fun G =>
    numCircles_eq_of_equiv (Function.Involutive.toPerm σ hσ) (α := G) (τ := σ ∘ π ∘ σ)
      (fun p => show σ (σ (G (σ p))) = G (σ p) by rw [hσ])
      fun p => show σ (π p) = σ (π (σ (σ p))) by rw [hσ]
  suffices hΩ : ∑ κs : ZMod 4 → (Fin N ⊕ Fin N → Fin N ⊕ Fin N),
      (∏ k, w (κs k)) * δ ^ StateCircles.numCircles (glueCuts κs) (σ ∘ π ∘ σ) =
      ∑ κs, (∏ k, w (κs k)) * δ ^ StateCircles.numCircles (glueCuts κs) π by
    set m := (A : R) ^ T.card * ((A⁻¹ : Rˣ) : R) ^
      ((Finset.univ : Finset (D.cable fun _ => N).Crossing).card - T.card) * δ ^ c
    calc _ = m * ∑ κs : ZMod 4 → (Fin N ⊕ Fin N → Fin N ⊕ Fin N),
          (∏ k, w (κs k)) * δ ^ StateCircles.numCircles (glueCuts κs) (σ ∘ π ∘ σ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun κs _ => ?_
          rw [hc, hturn, pow_add]
          ring
      _ = _ := by
          rw [hΩ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun κs _ => ?_
          rw [hc, pow_add]
          ring
  -- the strands stay inside or outside
  have hside : ∀ p, (π p).2.isLeft = p.2.isLeft := by
    have hin : ∀ q, M.inside (att q).1.1 = q.2.isLeft := by
      rintro ⟨k, i | i⟩
      · exact M.inside_innerEnd k
      · show M.inside (D.edge _).1 = _
        rw [M.edge_innerEnd]
        exact M.inside_outerEnd k
    intro p
    have hle : StateCircles.circleSetoid (rewire (D.gridEdge N) att id) τ ≤
        Setoid.ker fun x => M.inside x.1.1 := circleSetoid_le (fun x => by
          show M.inside x.1.1 = M.inside _
          by_cases h : ∃ q, att q = x
          · obtain ⟨q, rfl⟩ := h
            rw [rewire_att _ hinj]
            rfl
          · have h' : ∀ q, att q ≠ x := fun q hq => h ⟨q, hq⟩
            rw [rewire_of_forall_ne _ id h', (M.inside_gridEdge h').1]) fun x => by
          show M.inside x.1.1 = M.inside (τ x).1.1
          rcases (show live _ = 0 ∨ live _ = 1 from by
            have := hg ((D.cableEquiv N).symm x).1
            revert this
            generalize live ((D.cableEquiv N).symm x).1 = u
            fin_cases u <;> simp) with h | h
          · rw [hτdef, triPairing_zero (cr := fun y => ((D.cableEquiv N).symm y).1) h]
            exact congrArg M.inside (D.smooth_fst _ _).symm
          · rw [hτdef, triPairing_one (cr := fun y => ((D.cableEquiv N).symm y).1) h]
            exact congrArg M.inside (D.smooth_fst _ _).symm
    rw [← hin, ← hin]
    exact (hle ((hπ p (π p)).2 (Or.inr rfl))).symm
  have hinner : ∀ z : ZMod 4 × Fin N, ∃ z' : ZMod 4 × Fin N,
      π (z.1, Sum.inl z.2) = (z'.1, Sum.inl z'.2) := fun z => by
    rcases hz : π (z.1, Sum.inl z.2) with ⟨k', i | i⟩
    · exact ⟨(k', i), rfl⟩
    · have := hside (z.1, Sum.inl z.2)
      rw [hz] at this
      exact absurd this Bool.false_ne_true
  choose ι hι using hinner
  have hιι : ∀ z, ι (ι z) = z := fun z => by
    have h := hππ (z.1, Sum.inl z.2)
    rw [hι, hι] at h
    simp only [Prod.mk.injEq, Sum.inl.injEq] at h
    exact Prod.ext h.1 h.2
  have hιne : ∀ z, ι z ≠ z := fun z e => hπne (z.1, Sum.inl z.2) (by rw [hι, e])
  have hcl : FourGroups.Crossingless ι := fun x y hxy hyx hxy' => by
    refine M.groupDart_not_interlaced h1 live hg hxy hyx hxy' ?_ ?_
    · exact (hπ (x.1, Sum.inl x.2) _).2 (Or.inr (hι x).symm)
    · exact (hπ (y.1, Sum.inl y.2) _).2 (Or.inr (hι y).symm)
  by_cases hgrp : ∀ z, (ι z).1 ≠ z.1
  · -- no turn-back: the pairing is fixed by the turn
    have hfix : ∀ z : ZMod 4 × Fin N, ι (M.perm z.1, if M.reverses then z.2.rev else z.2) =
        (M.perm (ι z).1, if M.reverses then (ι z).2.rev else (ι z).2) := fun z => by
      rcases M.axis with ⟨hr, hp⟩ | ⟨hr, hp | hp⟩ <;> rw [hr, hp]
      · exact FourGroups.apply_halfTurn hιι hcl hgrp z
      · exact FourGroups.apply_flipTurn hιι hcl hgrp (Or.inl rfl) z
      · exact FourGroups.apply_flipTurn hιι hcl hgrp (Or.inr rfl) z
    have hcomm : σ ∘ π ∘ σ = π := funext fun p => by
      obtain ⟨k, i | i⟩ := p
      · show σ (π (σ (k, Sum.inl i))) = _
        simp only [σ, turnPoint, Sum.elim_inl]
        rw [hι (M.perm k, if M.reverses then i.rev else i), hfix (k, i), hι (k, i)]
        simp only [Sum.elim_inl, M.perm_perm]
        cases M.reverses <;> simp
      · show σ (π (k, Sum.inr i)) = _
        rcases hz : π (k, Sum.inr i) with ⟨k', j | j⟩
        · have := hside (k, Sum.inr i)
          rw [hz] at this
          exact absurd this.symm Bool.false_ne_true
        · rfl
    rw [hcomm]
  · -- a turn-back: both sides vanish
    push Not at hgrp
    obtain ⟨z, hz⟩ := hgrp
    obtain ⟨g, p, q, hpq, hgpq⟩ := FourGroups.exists_neighbours hιι hιne hcl hz
    have h₀ : π (g, Sum.inl p) = (g, Sum.inl q) := by rw [hι (g, p), hgpq]
    have hzero := sum_prod_weight_mul_pow_numCircles_eq_zero hw hππ hπne
      (show IsTurnback (Sum.inl p) (Sum.inl q) from ⟨p, q, Or.inl hpq, Or.inl ⟨rfl, rfl⟩⟩) h₀
    have hzero' := sum_prod_weight_mul_pow_numCircles_eq_zero hw (π := σ ∘ π ∘ σ)
      (fun v => by simp [hσ, hππ])
      (fun v hv => hπne (σ v) (by
        have := congrArg σ (show σ (π (σ v)) = v from hv)
        rwa [hσ] at this))
      (g := M.perm g) (x := Sum.inl (if M.reverses then p.rev else p))
      (y := Sum.inl (if M.reverses then q.rev else q))
      ⟨_, _, by
        have := p.isLt
        have := q.isLt
        cases M.reverses <;> simp [Fin.val_rev] <;> omega, Or.inl ⟨rfl, rfl⟩⟩
      (by
        show σ (π (σ _)) = _
        have e : σ (M.perm g, Sum.inl (if M.reverses then p.rev else p)) = (g, Sum.inl p) := by
          simp only [σ, turnPoint, Sum.elim_inl, M.perm_perm]
          cases M.reverses <;> simp
        rw [e, h₀]
        rfl)
    rw [hzero', hzero]

open LaurentPolynomial in
include M in
/-- **Cabled brackets under mutation.**  A planar diagram of a knot and the diagram with a disc
turned over have the same multi-bracket with the Chebyshev polynomial `S N`. -/
theorem multiBracket_chebyshevS_eq (h1 : D.numComponentsB = 1) (h1' : D'.numComponentsB = 1)
    (N : ℕ) :
    multiBracket D (fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) =
      multiBracket D' (fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) := by
  classical
  set φ := algebraMap ℤ[T;T⁻¹] (FractionRing ℤ[T;T⁻¹])
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  set A := Units.map (φ : ℤ[T;T⁻¹] →* FractionRing ℤ[T;T⁻¹]) (isUnit_T (R := ℤ) 1).unit
  have hδ : -(A : FractionRing ℤ[T;T⁻¹]) ^ 2 -
      ((A⁻¹ : (FractionRing ℤ[T;T⁻¹])ˣ) : FractionRing ℤ[T;T⁻¹]) ^ 2 = φ StateSum.loopValue := by
    rw [← neg_unit_T_sq_sub_inv_sq, map_sub, map_neg, map_pow, map_pow]
    rfl
  have heval : ∀ j : ℕ,
      (Polynomial.Chebyshev.S (FractionRing ℤ[T;T⁻¹]) j).eval (φ StateSum.loopValue) ≠ 0 :=
    fun j => by
    rw [← Polynomial.Chebyshev.map_S φ, Polynomial.eval_map, Polynomial.eval₂_at_apply,
      ← map_zero φ]
    exact fun h => eval_chebyshevS_loop_ne_zero j (hφ h)
  have hloop : φ StateSum.loopValue ≠ 0 := by
    have h := heval 1
    simpa using h
  obtain ⟨w, hw, hclose⟩ := exists_projectorWeight (φ StateSum.loopValue) hloop N
    fun j _ => (heval j).isUnit
  have hw' : IsProjectorWeight (-(A : FractionRing ℤ[T;T⁻¹]) ^ 2 -
      ((A⁻¹ : (FractionRing ℤ[T;T⁻¹])ˣ) : FractionRing ℤ[T;T⁻¹]) ^ 2) w := hδ ▸ hw
  have he' : ∀ k l, D'.edge (M.turnedEnd k) ≠ M.turnedEnd l := fun k l h => by
    rw [M.edge_turnedEnd] at h
    have h₂ := congrArg (fun d : D.Dart => M.inside d.1) (M.dart.injective h)
    simp [M.inside_outerEnd, M.inside_innerEnd] at h₂
  have hinj' : Function.Injective M.turnedEnd := fun k l h =>
    (M.perm_perm k).symm.trans
      ((congrArg M.perm (M.innerEnd_injective (M.dart.injective h))).trans (M.perm_perm l))
  apply hφ
  rw [multiBracket_eq_sum_weight_mul_cableSum D.isPlanar h1 M.innerEnd_injective
      M.edge_innerEnd_ne N φ hw hclose 0,
    multiBracket_eq_sum_weight_mul_cableSum D'.isPlanar h1' hinj' he' N φ hw hclose 0,
    sum_weight_mul_cableSum_eq_sum_prod h1 M.innerEnd_injective M.edge_innerEnd_ne A hw' 0,
    sum_weight_mul_cableSum_eq_sum_prod h1' hinj' he' A hw' 0,
    M.sum_prod_weight_mul_cableSum_turned h1 A hw']

end DiscMutation

end PD

end Diagram
