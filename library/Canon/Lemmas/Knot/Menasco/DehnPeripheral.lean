/-
Abelian subgroups of the Dehn group of a prime alternating code that is no necklace of bigons.
-/
import Canon.Lemmas.Diagram.GroupPotential
import Canon.Lemmas.Knot.Menasco.DehnCover
import Canon.Lemmas.Knot.Menasco.Flat
import Canon.Diagram.Reduced
import Mathlib.Algebra.BigOperators.Fin

/-!
# Abelian subgroups commute with meridians

The square complex of a connected reduced prime alternating code has the pairing of its corners
along the arcs and, the code being planar, every closed curve through four regions separates.
So, unless the regions of one colour are all bigons, an abelian subgroup of the Dehn group
without involutions that does not embed in the integers commutes with a conjugate of a meridian.

## Main results

* `Knot.DehnGroup.exists_commute_meridian`: such a subgroup commutes with a conjugate meridian.
-/

namespace Knot

open Diagram

namespace Menasco

variable (D : PD)

/-- The sum over the four darts at a crossing, from any of them. -/
theorem sum_rot {M : Type*} [AddCommMonoid M] (f : D.Dart → M) (d : D.Dart) :
    f d + f (D.rot d) + f (D.rot (D.rot d)) + f (D.rot (D.rot (D.rot d))) =
      ∑ i : ZMod 4, f (d.1, i) := by
  obtain ⟨c, i⟩ := d
  simp only [PD.rot]
  obtain rfl | rfl | rfl | rfl :=
    (by decide : ∀ a : ZMod 4, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) i
  all_goals
    rw [show ∑ i : ZMod 4, f (c, i) = f (c, 0) + f (c, 1) + f (c, 2) + f (c, 3) from
      Fin.sum_univ_four fun i : Fin 4 => f (c, i)]
    simp only [show (0 : ZMod 4) + 1 = 1 by decide, show (1 : ZMod 4) + 1 = 2 by decide,
      show (2 : ZMod 4) + 1 = 3 by decide, show (3 : ZMod 4) + 1 = 0 by decide]
    try abel

variable (hc : D.IsConnected) (hr : D.IsReduced) (ha : D.IsAlternating) (hp : D.IsPrime)

include hr in
/-- Opposite corners at a crossing lie in different regions. -/
theorem region_ne {c : D.Crossing} {i j : ZMod 4} (h : i ≠ j) :
    (⟦(c, i)⟧ : Region D) ≠ ⟦(c, j)⟧ := fun e =>
  hr c ⟨i, j, h, Quotient.exact e⟩

/-- The corner at the far end of an arc has the same two regions. -/
theorem region_edge (d : D.Dart) :
    (⟦D.edge d⟧ : Region D) = ⟦D.rot d⟧ ∧ (⟦D.rot (D.edge d)⟧ : Region D) = ⟦d⟧ := by
  have key : ∀ e : D.Dart, (⟦e⟧ : Region D) = ⟦D.nextCorner e⟧ := fun e =>
    Quotient.sound ⟨1, by rw [zpow_one]⟩
  refine ⟨(key _).trans ?_, ((key d).trans ?_).symm⟩
  · rw [PD.nextCorner_edge]
  · rw [PD.nextCorner_apply]

/-- The steps of a walk round a region, on the corners of one colour. -/
theorem reflTransGen_of_sameCycle {r : D.Dart → D.Dart → Prop} {o : Bool}
    (h : ∀ d, D.isOver d = o → r d (D.edge d) ∧ r (D.edge d) (D.rot (D.edge d)))
    (ha : D.IsAlternating) {d d' : D.Dart} (hd : D.isOver d = o)
    (hs : D.nextCorner.SameCycle d d') : Relation.ReflTransGen r d d' := by
  obtain ⟨k, -, rfl⟩ := hs.exists_pow_eq'
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨h1, h2⟩ := h _ ((ha.isOver_nextCorner_pow d k).trans hd)
    rw [pow_succ', Equiv.Perm.mul_apply, PD.nextCorner_apply]
    exact ((ih ⟨(k : ℤ), by rw [zpow_natCast]⟩).tail h1).tail h2

/-- The walk across a crossing. -/
theorem reflTransGen_crossing (e e' : D.Dart) (he : e.1 = e'.1) :
    Relation.ReflTransGen
      (fun x y => y = (squareData D hp).nb x ∨ y = (squareData D hp).nw x ∨ y = D.edge x) e e' := by
  have step : ∀ x : D.Dart, Relation.ReflTransGen
      (fun x y => y = (squareData D hp).nb x ∨ y = (squareData D hp).nw x ∨ y = D.edge x)
      x (D.rot x) := fun x => .single <| by
    cases hx : D.isOver x <;> simp [squareData, hx]
  obtain ⟨c, i⟩ := e
  obtain ⟨c', j⟩ := e'
  obtain rfl : c = c' := he
  have key : ∀ n : ℕ, Relation.ReflTransGen
      (fun x y => y = (squareData D hp).nb x ∨ y = (squareData D hp).nw x ∨ y = D.edge x)
      (c, i) (c, i + n) := fun n => by
    induction n with
    | zero => simpa using Relation.ReflTransGen.refl
    | succ n ih => exact ih.trans (by simpa [PD.rot, add_assoc] using step (c, i + n))
  simpa using key (j - i).val

/-- The square complex of a connected reduced prime alternating code with its arcs. -/
noncomputable def arcData (d₀ : D.Dart) : ArcData (Region D) (Region D) D.Dart where
  toSquareData := squareData D hp
  mate := D.edge
  mate_mate := D.edge_edge
  side_mate := ha
  wh_mate d := by
    have h := region_edge D d
    cases hd : D.isOver d <;> simp [squareData, ha d, hd, h.1, h.2]
  bl_mate d := by
    have h := region_edge D d
    cases hd : D.isOver d <;> simp [squareData, ha d, hd, h.1, h.2]
  wh_nb_ne d := by
    obtain ⟨c, i⟩ := d
    cases hd : D.isOver (c, i) <;>
      simp only [squareData, hd, D.isOver_rot, D.isOver_sub_one, PD.rot, Bool.not_false,
        Bool.not_true, Bool.false_eq_true, if_false, if_true]
    · exact region_ne D hr ((by decide : ∀ j : ZMod 4, j - 1 ≠ j + 1) i)
    · exact region_ne D hr ((by decide : ∀ j : ZMod 4, j + 1 + 1 ≠ j) i)
  bl_nw_ne d := by
    obtain ⟨c, i⟩ := d
    cases hd : D.isOver (c, i) <;>
      simp only [squareData, hd, D.isOver_rot, D.isOver_sub_one, PD.rot, Bool.not_false,
        Bool.not_true, Bool.false_eq_true, if_false, if_true]
    · exact region_ne D hr ((by decide : ∀ j : ZMod 4, j + 1 + 1 ≠ j) i)
    · exact region_ne D hr ((by decide : ∀ j : ZMod 4, j - 1 ≠ j + 1) i)
  walk_wh k k' h := by
    have hwalk : ∀ {d d' : D.Dart}, D.isOver d = true → D.nextCorner.SameCycle d d' →
        Relation.ReflTransGen (fun x y => y = (squareData D hp).nw x ∨ y = D.edge x) d d' :=
      fun hd hs => reflTransGen_of_sameCycle D
        (fun d hd => ⟨.inr rfl, .inl (by simp [squareData, ha d, hd])⟩) ha hd hs
    -- an over dart at either corner
    have hover : ∀ x, ∃ y, D.isOver y = true ∧ (squareData D hp).wh x = ⟦y⟧ ∧
        Relation.ReflTransGen (fun x y => y = (squareData D hp).nw x ∨ y = D.edge x) x y ∧
        Relation.ReflTransGen (fun x y => y = (squareData D hp).nw x ∨ y = D.edge x) y x := by
      intro x
      cases hx : D.isOver x
      · have ho : D.isOver (D.rot x) = true := by rw [PD.isOver_rot_eq_not, hx]; rfl
        exact ⟨D.rot x, ho, by simp [squareData, hx], .single (.inl (by simp [squareData, hx])),
          .single (.inl (by simp [squareData, ho]; simp [PD.rot]))⟩
      · exact ⟨x, hx, by simp [squareData, hx], .refl, .refl⟩
    obtain ⟨y, hy, e, hxy, -⟩ := hover k
    obtain ⟨y', -, e', -, hy'⟩ := hover k'
    exact (hxy.trans (hwalk hy (Quotient.exact (e.symm.trans (h.trans e'))))).trans hy'
  walk_bl k k' h := by
    have hwalk : ∀ {d d' : D.Dart}, D.isOver d = false → D.nextCorner.SameCycle d d' →
        Relation.ReflTransGen (fun x y => y = (squareData D hp).nb x ∨ y = D.edge x) d d' :=
      fun hd hs => reflTransGen_of_sameCycle D
        (fun d hd => ⟨.inr rfl, .inl (by simp [squareData, ha d, hd])⟩) ha hd hs
    have hunder : ∀ x, ∃ y, D.isOver y = false ∧ (squareData D hp).bl x = ⟦y⟧ ∧
        Relation.ReflTransGen (fun x y => y = (squareData D hp).nb x ∨ y = D.edge x) x y ∧
        Relation.ReflTransGen (fun x y => y = (squareData D hp).nb x ∨ y = D.edge x) y x := by
      intro x
      cases hx : D.isOver x
      · exact ⟨x, hx, by simp [squareData, hx], .refl, .refl⟩
      · have ho : D.isOver (D.rot x) = false := by rw [PD.isOver_rot_eq_not, hx]; rfl
        exact ⟨D.rot x, ho, by simp [squareData, hx], .single (.inl (by simp [squareData, hx])),
          .single (.inl (by simp [squareData, ho]; simp [PD.rot]))⟩
    obtain ⟨y, hy, e, hxy, -⟩ := hunder k
    obtain ⟨y', -, e', -, hy'⟩ := hunder k'
    exact (hxy.trans (hwalk hy (Quotient.exact (e.symm.trans (h.trans e'))))).trans hy'
  walk k k' := by
    rcases hc with ⟨h0, -⟩ | ⟨-, hg⟩
    · exact absurd k.1.isLt (by omega)
    obtain ⟨p⟩ := hg.preconnected k.1 k'.1
    suffices H : ∀ {c c' : D.Crossing} (p : SimpleGraph.Walk
        (SimpleGraph.fromRel fun c c' : D.Crossing => ∃ i, (D.edge (c, i)).1 = c') c c')
        (e e' : D.Dart), e.1 = c → e'.1 = c' → Relation.ReflTransGen
          (fun x y => y = (squareData D hp).nb x ∨ y = (squareData D hp).nw x ∨ y = D.edge x) e e'
      from H p k k' rfl rfl
    intro c c' p
    induction p with
    | nil => exact fun e e' he he' => reflTransGen_crossing D hp e e' (he.trans he'.symm)
    | @cons u v w huv _ ih =>
      intro e e' he he'
      rw [SimpleGraph.fromRel_adj] at huv
      rcases huv.2 with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact ((reflTransGen_crossing D hp e (u, i) he).tail (.inr (.inr rfl))).trans
          (ih _ _ hi he')
      · refine ((reflTransGen_crossing D hp e (D.edge (v, i)) (he.trans hi.symm)).tail
          (.inr (.inr rfl))).trans (ih _ _ ?_ he')
        rw [D.edge_edge]
  exists_side c₁ c₂ c₃ c₄ h14 h23 h12 h34 hab hbb := by
    classical
    set S := squareData D hp
    let Sp : D.Dart → Prop := fun k =>
      (S.wh k = S.wh c₁ ∨ S.wh k = S.wh c₂) ∧ (S.bl k = S.bl c₁ ∨ S.bl k = S.bl c₃)
    let χ : D.Dart → ZMod 2 := fun k => if Sp k then 1 else 0
    let R : D.Crossing × ZMod 2 → D.Crossing × ZMod 2 → Prop := fun p q =>
      ∃ d : D.Dart, d.1 = p.1 ∧ q = ((D.edge d).1, p.2 + χ d)
    let Φ : (D.Dart → ZMod 2) → ZMod 2 := fun M => M c₁ + M c₂ + M c₃ + M c₄
    let δ : D.Dart → D.Dart → ZMod 2 := fun d x => if x = d then 1 else 0
    -- an arc meets the four corners as the curve crosses it
    have hsame : ∀ {x d : D.Dart}, S.wh x = S.wh d → S.bl x = S.bl d → x = d ∨ x = D.edge d := by
      intro x d hw hb
      have hwm : S.wh (D.edge d) = S.wh d := by
        have := region_edge D d
        cases hd : D.isOver d <;> simp [S, squareData, ha d, hd, this.1, this.2]
      have hbm : S.bl (D.edge d) = S.bl d := by
        have := region_edge D d
        cases hd : D.isOver d <;> simp [S, squareData, ha d, hd, this.1, this.2]
      by_cases hs : S.side x = S.side d
      · exact .inl (S.ext _ _ hs hw hb)
      · refine .inr (S.ext _ _ ?_ (hw.trans hwm.symm) (hb.trans hbm.symm))
        show D.isOver x = D.isOver (D.edge d)
        rw [ha d]
        exact Bool.eq_not_iff.2 hs
    have hΦ : ∀ d, Φ (fun x => δ d x + δ (D.edge d) x) = χ d := by
      intro d
      have hlab : ∀ x, x = d ∨ x = D.edge d ↔ S.wh x = S.wh d ∧ S.bl x = S.bl d := by
        intro x
        refine ⟨?_, fun h => hsame h.1 h.2⟩
        rintro (rfl | rfl)
        · exact ⟨rfl, rfl⟩
        · have := region_edge D d
          cases hd : D.isOver d <;> simp [S, squareData, ha d, hd, this.1, this.2]
      have hδ : ∀ x, δ d x + δ (D.edge d) x =
          if S.wh x = S.wh d ∧ S.bl x = S.bl d then 1 else 0 := by
        intro x
        have hne := D.edge_ne d
        simp only [δ, ← hlab]
        by_cases h1 : x = d
        · subst h1; simp [Ne.symm hne]
        · simp [h1]
      simp only [Φ, hδ, χ, Sp, ← h14, ← h23, ← h12, ← h34]
      by_cases e1 : S.wh c₁ = S.wh d <;> by_cases e2 : S.wh c₂ = S.wh d <;>
        by_cases e3 : S.bl c₁ = S.bl d <;> by_cases e4 : S.bl c₃ = S.bl d
      all_goals first
        | exact absurd (e1.trans e2.symm) hab
        | exact absurd (e3.trans e4.symm) hbb
        | simp [e1, e2, e3, e4, Ne.symm]
    -- the arcs of a walk
    have inv : ∀ p, Relation.ReflTransGen R (c₁.1, 0) p → ∃ M : D.Dart → ZMod 2,
        (∀ x, M (D.edge x) = M x) ∧
        (∀ e : D.Crossing, ∑ i : ZMod 4, M (e, i) =
          (if e = c₁.1 then 1 else 0) + if e = p.1 then 1 else 0) ∧ Φ M = p.2 := by
      intro p hp'
      induction hp' with
      | refl => exact ⟨fun _ => 0, fun _ => rfl, fun e => by simp [CharTwo.add_self_eq_zero],
          by simp [Φ]⟩
      | tail _ hpq ih =>
        obtain ⟨M, h1, h2, h3⟩ := ih
        obtain ⟨d, hd, rfl⟩ := hpq
        refine ⟨fun x => M x + (δ d x + δ (D.edge d) x), fun x => ?_, fun e => ?_, ?_⟩
        · have e1 : ∀ y, δ y (D.edge x) = δ (D.edge y) x := fun y => by
            simp only [δ]
            refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
            · rw [← h, D.edge_edge]
            · rw [h, D.edge_edge]
          show M (D.edge x) + (δ d (D.edge x) + δ (D.edge d) (D.edge x)) =
            M x + (δ d x + δ (D.edge d) x)
          rw [h1, e1, e1, D.edge_edge, add_comm (δ (D.edge d) x)]
        · have e1 : ∀ y : D.Dart, ∑ i : ZMod 4, δ y (e, i) = if e = y.1 then 1 else 0 := fun y => by
            simp only [δ, Prod.ext_iff]
            by_cases h : e = y.1 <;> simp [h]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h2, e1, e1, hd, ← add_assoc,
            add_assoc (if e = c₁.1 then _ else _), CharTwo.add_self_eq_zero, add_zero]
        · have := hΦ d
          simp only [Φ] at this h3 ⊢
          rw [← this, ← h3]
          abel
    have huniq : ∀ c t t', Relation.ReflTransGen R (c₁.1, 0) (c, t) →
        Relation.ReflTransGen R (c₁.1, 0) (c, t') → t = t' := by
      intro c t t' h h'
      obtain ⟨M, h1, h2, h3⟩ := inv _ h
      obtain ⟨M', h1', h2', h3'⟩ := inv _ h'
      obtain ⟨Y, -, hY, hYM⟩ := PD.exists_groupPotential (D := D) hc
        (fun x => Multiplicative.ofAdd (M x + M' x))
        (fun x => by
          rw [← ofAdd_neg, h1, h1', CharTwo.neg_eq])
        (fun x => by
          rw [← ofAdd_add, ← ofAdd_add, ← ofAdd_add, ← ofAdd_zero,
            sum_rot D (fun x => M x + M' x) x, Finset.sum_add_distrib, h2, h2',
            CharTwo.add_self_eq_zero]) d₀
      let y : Region D → ZMod 2 := Quotient.lift (fun x => (Y x).toAdd) fun x z hxz => by
        obtain ⟨k, -, rfl⟩ := Equiv.Perm.SameCycle.exists_pow_eq' hxz
        induction k with
        | zero => rfl
        | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hY]; exact ih ⟨(k : ℤ), by rw [zpow_natCast]⟩
      have hval : ∀ x, M x + M' x = y (S.wh x) + y (S.bl x) := by
        intro x
        have e : (Y x).toAdd = M x + M' x + (Y (D.rot x)).toAdd := congrArg Multiplicative.toAdd (hYM x)
        cases hx : D.isOver x <;> simp only [S, squareData, hx, Bool.false_eq_true, if_false,
          if_true, y, Quotient.lift_mk, e]
        · rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]
        · rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      have : t + t' = 0 := by
        rw [show t = Φ M from h3.symm, show t' = Φ M' from h3'.symm]
        simp only [Φ]
        rw [show M c₁ + M c₂ + M c₃ + M c₄ + (M' c₁ + M' c₂ + M' c₃ + M' c₄) =
          (M c₁ + M' c₁) + (M c₂ + M' c₂) + (M c₃ + M' c₃) + (M c₄ + M' c₄) by abel,
          hval, hval, hval, hval, ← h14, ← h23, ← h12, ← h34]
        ring_nf
        simp [CharTwo.two_eq_zero]
      exact CharTwo.add_eq_zero.1 this
    have hex : ∀ c, ∃ t, Relation.ReflTransGen R (c₁.1, 0) (c, t) := by
      intro c
      rcases hc with ⟨h0, -⟩ | ⟨-, hg⟩
      · exact absurd c.isLt (by omega)
      have hw := (SimpleGraph.reachable_iff_reflTransGen _ _).1 (hg.preconnected c₁.1 c)
      induction hw with
      | refl => exact ⟨0, .refl⟩
      | tail _ hadj ih =>
        obtain ⟨t, ht⟩ := ih
        rw [SimpleGraph.fromRel_adj] at hadj
        rcases hadj.2 with ⟨i, rfl⟩ | ⟨i, hi⟩
        · exact ⟨_, ht.tail ⟨(_, i), rfl, rfl⟩⟩
        · exact ⟨t + χ (D.edge (_, i)), ht.tail ⟨D.edge (_, i), hi, by rw [D.edge_edge]⟩⟩
    choose t ht using hex
    refine ⟨fun k => decide (t k.1 = 1), fun k => ?_, fun k => ?_, fun k => ?_⟩
    · cases hk : D.isOver k <;> simp [S, squareData, hk, PD.rot]
    · cases hk : D.isOver k <;> simp [S, squareData, hk, PD.rot]
    · have e : t (D.edge k).1 = t k.1 + χ k := huniq _ _ _ (ht _) ((ht k.1).tail ⟨k, rfl, rfl⟩)
      show (decide (t (D.edge k).1 = 1) = decide (t k.1 = 1)) ↔ ¬Sp k
      rw [e]
      simp only [χ]
      generalize t k.1 = z
      by_cases hk : Sp k <;> simp only [hk, if_true, if_false, not_true, not_false_iff] <;>
        revert z <;> decide

end Menasco

namespace DehnGroup

variable {D : PD} {d₀ : D.Dart}

open Menasco in
/-- **Abelian subgroups commute with meridians.**  In the Dehn group of a connected reduced prime
alternating code whose regions of neither colour are all bigons, a commutative subgroup without
involutions that does not embed in the integers commutes with a conjugate of a meridian. -/
theorem exists_commute_meridian (hc : D.IsConnected) (hr : D.IsReduced) (ha : D.IsAlternating)
    (hp : D.IsPrime) (hN : ¬(arcData D hc hr ha hp d₀).IsNecklace)
    (A : Subgroup (DehnGroup D d₀)) [IsMulCommutative A] (hsq : ∀ a ∈ A, a * a = 1 → a = 1)
    (hrank : ∀ τ : A →* Multiplicative ℤ, ¬Function.Injective τ) :
    ∃ (g : DehnGroup D d₀) (d : D.Dart), ∀ a ∈ A, Commute a (g * meridian D d₀ d * g⁻¹) := by
  have : Nonempty (Region D) := ⟨⟦d₀⟧⟩
  let : MulAction (DehnGroup D d₀) (arcData D hc hr ha hp d₀).Vertex :=
    MulAction.compHom (squareData D hp).Vertex (dehnAction D d₀ hp ha)
  obtain ⟨g, k, h⟩ := (arcData D hc hr ha hp d₀).exists_commute_diagonal hN
    (fun g x w => dehnAction_step D d₀ hp ha g x w)
    (fun g e => by
      have := value_dehnAction D d₀ hp ha g (squareData D hp).base
      rw [show dehnAction D d₀ hp ha g (squareData D hp).base = (squareData D hp).base from e]
        at this
      simpa [SquareData.base, SquareData.value] using this.symm)
    (isSquareRelation_regionValue D d₀ hp) (fun g w => value_dehnAction D d₀ hp ha g w) A hsq hrank
  refine ⟨g, k, fun a hA => ?_⟩
  have e := h a hA
  cases hk : D.isOver k
  · have hm : regionValue D d₀ (.inl ((arcData D hc hr ha hp d₀).wh k)) *
        (regionValue D d₀ (.inr ((arcData D hc hr ha hp d₀).bl k)))⁻¹ =
        (meridian D d₀ k)⁻¹ := by
      simp [arcData, squareData, regionValue, hk, meridian]
    rw [hm] at e
    simpa [mul_assoc] using e.inv_right
  · have hm : regionValue D d₀ (.inl ((arcData D hc hr ha hp d₀).wh k)) *
        (regionValue D d₀ (.inr ((arcData D hc hr ha hp d₀).bl k)))⁻¹ = meridian D d₀ k := by
      simp [arcData, squareData, regionValue, hk, meridian]
    rwa [hm] at e

end DehnGroup

end Knot
