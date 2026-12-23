import Canon.FusionTheory.WalkerWang
import Canon.Lemmas.FusionTheory.WalkerWang.LoopProduct
import Canon.Lemmas.FusionTheory.WalkerWang.OppositeExchange
import Canon.Lemmas.FusionTheory.WalkerWang.Plaquette

/-!
# Commuting projections from the identities at one vertex

The global statements about the vertex and plaquette operators follow from identities between the
matrices of the visits at one vertex: fusion, unitarity, triviality of the vacuum string and the
exchange of two strings.

## Main results

* `FusionTheory.walkerWangLoopOp_mul_of_local`
* `FusionTheory.commute_walkerWangLoopOp_of_local`
* `FusionTheory.walkerWang_commuting_projectors_of_local`
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FusionTheory

open CombinatorialMapB

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {T : FusionTheory M} {B : T.Braiding} {Γ : CombinatorialMapB D V E F}
  {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*} {L : Γ.PlaquetteSystem P}
  {A : T.BondGauge} {w : M → Bool → Bool → (Σ a b c, T.V a b c) → ℝ}

omit [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] in
/-- An exchange depends on the exchange of the edge only where both strings are. -/
theorem exchangeSlot_congr {S : Finset E}
    {X Y : D → (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ} {d : D}
    {y : Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c)}
    (h : y.1.isSome → y.2.isSome → X d = Y d)
    (z : Option (Σ a b c, T.V a b c) × Option (Σ a b c, T.V a b c)) :
    exchangeSlot Γ S X d y z = exchangeSlot Γ S Y d y z := by
  rcases y with ⟨_ | k, _ | j⟩
  case some.some => rcases z with ⟨_ | _, _ | _⟩ <;> simp [exchangeSlot, h rfl rfl]
  all_goals rfl

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The slots with a junction are those of entry and exit. -/
theorem dart_eq_of_isSome_visitBond {x : Γ.SidePoint L.mid L.corner} {j' j : Σ a b c, T.V a b c}
    {d : D} (h : (T.visitBond Γ L x j' j d).isSome) : d = x.1 ∨ d = (L.exitPoint x).1 := by
  by_contra hne
  rw [not_or] at hne
  simp [visitBond, hne.1, hne.2] at h

variable (hΓ : Γ.IsTrivalent)
include hΓ

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- The junction at a slot of a non-zero visit shows the labels of its dart. -/
theorem labels_of_visitBond_eq_some {p : P} {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p)
    (hx0 : x.2.1 = false) {s : M} {y' y j' j i : Σ a b c, T.V a b c} {d : D}
    (hK : T.visitMatrix B Γ b L s x (y', j') (y, j) ≠ 0)
    (hi : T.visitBond Γ L x j' j d = some i) :
    i.1 = s ∧ stateLabel Γ b.1 y d = junctionOld (loopAlong Γ b L p (Γ.edge d)) i ∧
      stateLabel Γ b.1 y' d = junctionNew (loopAlong Γ b L p (Γ.edge d)) i := by
  obtain ⟨⟨a1, a2, a3⟩, z1, z2, z3⟩ := labels_of_visitMatrix_ne_zero hΓ hx hx0 hK
  unfold visitBond at hi
  split_ifs at hi with ha hz <;> obtain rfl := Option.some.inj hi
  · subst ha
    rw [loopAlong_entry hx hx0]
    exact ⟨a1, a2, a3⟩
  · subst hz
    rw [loopAlong_exit hx hx0]
    exact ⟨z1, z3, z2⟩

variable (hA : IsBondGauge A w) (hf : FusesAtVisits B Γ b L A)
include hA hf

/-- **The product of two strings on one loop, from the identities at one vertex.** -/
theorem walkerWangLoopOp_mul_of_local (p : P) (s t : M) :
    T.walkerWangLoopOp B Γ b L p s * T.walkerWangLoopOp B Γ b L p t =
      ∑ u, (Fintype.card (T.V s t u) : ℂ) • T.walkerWangLoopOp B Γ b L p u := by
  classical
  let e : (Σ u, T.V s t u) ≃ Σ u, T.V t s u :=
    Equiv.sigmaCongrRight fun u => Fintype.equivOfCardEq (B.card_V_comm s t u)
  let Φ (d : D) (il : (Σ u, T.V s t u) × (Σ a b c, T.V a b c))
      (jk : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) : ℂ :=
    if ∃ x ∈ L.loop p, x.2.1 = false ∧ x.1 = d then
      A s t (loopAlong Γ b L p (Γ.edge d)) (loopSheet Γ L p (Γ.edge d)) jk (e il.1, il.2)
    else star (A s t (loopAlong Γ b L p (Γ.edge d)) (loopSheet Γ L p (Γ.edge d)) jk (e il.1, il.2))
  refine walkerWangLoopOp_mul_of_fuse hΓ T.dual_dual p s t Φ ?_ ?_
  · intro x hx hx0 il il' hl hl'
    simp only [Φ, if_pos (show ∃ y ∈ L.loop p, y.2.1 = false ∧ y.1 = x.1 from ⟨x, hx, hx0, rfl⟩),
      if_neg (not_entry_flip hx hx0), Γ.edge_flip_apply]
    rw [hA.orthonormal s t _ _ (e il.1, il.2) (e il'.1, il'.2) hl hl']
    exact if_congr (by simp [Prod.ext_iff]) rfl rfl
  · intro x hx hx0 y'' y j' j k' k
    rw [hf p x hx hx0, ← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Φ, if_pos (show ∃ y ∈ L.loop p, y.2.1 = false ∧ y.1 = x.1 from ⟨x, hx, hx0, rfl⟩),
      if_neg (not_entry_exit hx hx0), loopAlong_entry hx hx0, loopAlong_exit hx hx0,
      loopSheet_entry hx hx0, loopSheet_exit hx hx0]
    rfl

variable (hu : IsUnitaryAtVisits B Γ b L) (hv : IsTrivialForVacuum B Γ b L)
include hu hv

/-- **Strings on two loops commute, from their exchanges at one vertex at a time.** -/
theorem commute_walkerWangLoopOp_of_local {p q : P} {s t : M}
    (hE : ExchangesAtEqualDarts B b L p q s t)
    (hO : ExchangesAtOppositeDarts B b L p q s (T.dual t)) :
    Commute (T.walkerWangLoopOp B Γ b L p s) (T.walkerWangLoopOp B Γ b L q t) := by
  classical
  obtain ⟨Ye, hYe, hexe⟩ := hE
  obtain ⟨Yo, hYo, hexo⟩ := hO
  let Same (e : E) : Prop := ∃ y ∈ L.loop p, y.2.1 = false ∧ ∃ y' ∈ L.loop q, y'.2.1 = false ∧
    y'.1 = y.1 ∧ Γ.edge y.1 = e
  let X (d : D) : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ :=
    if Same (Γ.edge d) then exchangeDart Γ L p Ye d else bentExchange T Γ b L A w p q t Yo d
  have hopp : ∀ {x x' : Γ.SidePoint L.mid L.corner}, x ∈ L.loop p → x.2.1 = false →
      x' ∈ L.loop q → x'.2.1 = false → x'.1 = Γ.flip x.1 → ¬Same (Γ.edge x.1) := by
    rintro x x' hx hx0 hx' hx'0 hflip ⟨y, hy, hy0, y', hy', hy'0, h, he⟩
    rw [L.eq_of_edge_eq hy' hx' hy'0 hx'0 (by rw [h, he, hflip, Γ.edge_flip_apply]),
      L.eq_of_edge_eq hy hx hy0 hx0 he, hflip] at h
    exact Γ.flip_ne _ h
  refine commute_walkerWangLoopOp_of_exchange hΓ T.dual_dual p q s t X
    (exchangeWeight T Γ b L p q s t) ?_ ?_ ?_
  · intro x hx hx0 hxq y y'
    obtain ⟨x', hx', hx'0, he⟩ := exists_of_mem_loopEdges hxq
    rcases (Γ.edge_eq_iff x.1 x'.1).1 he.symm with h | h
    · have hsame : Same (Γ.edge x.1) := ⟨x, hx, hx0, x', hx', hx'0, h, rfl⟩
      have halong : loopAlong Γ b L q (Γ.edge x.1) = entryAlong Γ b L x := by
        rw [← he, loopAlong_entry hx' hx'0, entryAlong, entryAlong, h]
      simp only [X, Γ.edge_flip_apply, if_pos hsame, exchangeDart_entry hx hx0,
        exchangeDart_flip hx hx0]
      rw [sum_mul_star_of_isExchangeGauge (hYe x hx hx0 x' hx' hx'0 h)]
      simp only [exchangeWeight, halong, loopAlong_entry hx hx0]
    · simp only [X, Γ.edge_flip_apply, if_neg (hopp hx hx0 hx' hx'0 h)]
      exact sum_bentExchange_mul hA hx hx0 hx' hx'0 h (hYo x hx hx0 x' hx' hx'0 h) y y'
  · intro x hx hx0 x' hx' hx'0 hvx y'' y j' j k' k hne d hd i i' hi hi'
    obtain ⟨y', -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨h1, h2, -⟩ := labels_of_visitBond_eq_some hΓ hx' hx'0 (left_ne_zero_of_mul hne) hi
    obtain ⟨h3, -, h4⟩ := labels_of_visitBond_eq_some hΓ hx hx0 (right_ne_zero_of_mul hne) hi'
    exact if_pos ⟨h1, h3, h2.symm.trans h4⟩
  · intro x hx hx0 x' hx' hx'0 hvx y'' y j' j k' k
    by_cases hmix : (L.exitPoint x').1 = x.1 ∨ (L.exitPoint x).1 = x'.1
    · refine exchange_of_opposite hA hΓ hf hu hv hx' hx'0 hvx
        (Y := exchangeDart Γ L p Yo) (hexo x hx hx0 x' hx' hx'0 hvx hmix) ?_ y'' y j' j k' k
      intro d hdq hdp k₁ j j' k
      have hne : ¬Same (Γ.edge d) := by
        rcases hdq with rfl | rfl <;> rcases hdp with h | h
        · rcases hmix with h' | h'
          · exact absurd (h.trans h'.symm) (L.dart_ne_exitPoint_dart hx' hx' hx'0 hx'0)
          · exact absurd (h.symm.trans h'.symm) (L.dart_ne_exitPoint_dart hx hx hx0 hx0)
        · rw [h, ← L.edge_nextEntry hx0]
          refine hopp (L.nextEntry_mem_loop hx) (L.visitLength_spec hx0).2 hx' hx'0 ?_
          rw [L.nextEntry_dart hx0, Γ.flip_flip, h]
        · rw [h]
          exact hopp hx hx0 (L.nextEntry_mem_loop hx') (L.visitLength_spec hx'0).2
            (by rw [L.nextEntry_dart hx'0, h])
        · rcases hmix with h' | h'
          · exact absurd (h'.symm.trans h) (L.dart_ne_exitPoint_dart hx hx hx0 hx0)
          · exact absurd (h'.symm.trans h.symm) (L.dart_ne_exitPoint_dart hx' hx' hx'0 hx'0)
      simp only [X, if_neg hne]
      rfl
    · rw [not_or] at hmix
      rw [hexe x hx hx0 x' hx' hx'0 hvx hmix.1 hmix.2 y'' y j' j k' k]
      refine Finset.sum_congr rfl fun k₁' _ => Finset.sum_congr rfl fun k₁ _ =>
        Finset.sum_congr rfl fun j₁' _ => Finset.sum_congr rfl fun j₁ _ =>
          congrArg _ (Finset.prod_congr rfl fun d _ => exchangeSlot_congr (fun h1 h2 => ?_) _)
      refine (if_pos (?_ : Same (Γ.edge d.1))).symm
      rcases dart_eq_of_isSome_visitBond h1 with hq | hq <;>
        rcases dart_eq_of_isSome_visitBond h2 with hp | hp
      · exact ⟨x, hx, hx0, x', hx', hx'0, hq.symm.trans hp, by rw [hp]⟩
      · exact absurd (hp.symm.trans hq) hmix.2
      · exact absurd (hq.symm.trans hp) hmix.1
      · exact ⟨L.nextEntry x, L.nextEntry_mem_loop hx, (L.visitLength_spec hx0).2, L.nextEntry x',
          L.nextEntry_mem_loop hx', (L.visitLength_spec hx'0).2,
          by rw [L.nextEntry_dart hx0, L.nextEntry_dart hx'0, ← hp, ← hq],
          by rw [L.edge_nextEntry hx0, hp]⟩

/-- **The Walker–Wang Hamiltonian consists of commuting projectors if the strings satisfy the
local identities.** -/
theorem walkerWang_commuting_projectors_of_local [Fintype P]
    (hex : ∀ p q, p ≠ q → ∀ s t,
      ExchangesAtEqualDarts B b L p q s t ∧ ExchangesAtOppositeDarts B b L p q s t) :
    (∀ v, IsStarProjection (T.vertexProj Γ b v)) ∧
      (∀ p, IsStarProjection (T.walkerWangPlaquette B Γ b L p)) ∧
      (∀ v w, Commute (T.vertexProj Γ b v) (T.vertexProj Γ b w)) ∧
      (∀ v p, Commute (T.vertexProj Γ b v) (T.walkerWangPlaquette B Γ b L p)) ∧
      (∀ p q, Commute (T.walkerWangPlaquette B Γ b L p) (T.walkerWangPlaquette B Γ b L q)) ∧
      T.walkerWangHamiltonian B Γ b L =
        -(∑ v, T.vertexProj Γ b v) - ∑ p, T.walkerWangPlaquette B Γ b L p := by
  refine ⟨isStarProjection_vertexProj, fun p => isStarProjection_walkerWangPlaquette_of
    (walkerWangLoopOp_mul_of_local hΓ hA hf p) (star_walkerWangLoopOp_of_local hA hΓ hf hu hv p),
    commute_vertexProj, fun v p => commute_vertexProj_walkerWangPlaquette hΓ v p,
    fun p q => commute_walkerWangPlaquette fun s t => ?_, rfl⟩
  rcases eq_or_ne p q with rfl | hne
  · exact commute_walkerWangLoopOp_self (walkerWangLoopOp_mul_of_local hΓ hA hf p) s t
  · exact commute_walkerWangLoopOp_of_local hΓ hA hf hu hv (hex p q hne s t).1
      (hex p q hne s (T.dual t)).2

end FusionTheory
