/-
Exchanges of two strings of the Walker–Wang model along their curves.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.VertexIdentities

/-!
# Exchanges of two strings along whole curves

Two strings on different curves of a plaquette system exchange at every vertex that both visit,
and the exchanges at the two ends of an edge are inverse to each other. The exchanges are those
that show that two closed strings commute; they are stated here by themselves, so that they serve
for strings with ends.

On an edge that both curves pass the same way the exchange is `FusionTheory.equalExchange`, a pass
of the two junctions; where they run against each other it is the pass of the first string and the
dual of the second one read backwards, bent back.

## Main definitions

* `FurtherNotions.WalkerWang.PassAlike`: both curves pass an edge the same way.
* `FurtherNotions.WalkerWang.commonExchange`: the exchanges on the common edges.

## Main results

* `FurtherNotions.WalkerWang.sum_commonExchange_mul`: they are inverse at the two ends of an edge.
* `FurtherNotions.WalkerWang.sum_visitMatrix_mul_eq_commonExchange`: the exchange at a vertex.
* `FurtherNotions.WalkerWang.exists_exchange`
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FurtherNotions.WalkerWang

open CombinatorialMapB FusionTheory

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {T : FusionTheory M} (B : T.Braiding) {Γ : CombinatorialMapB D V E F}
  (b : {dir : E → D // Γ.IsBranching dir}) {P : Type*} (L : Γ.PlaquetteSystem P)

/-- The curves `p` and `q` pass the edge `e` the same way. -/
def PassAlike (p q : P) (e : E) : Prop :=
  ∃ y ∈ L.loop p, y.2.1 = false ∧ ∃ y' ∈ L.loop q, y'.2.1 = false ∧ y'.1 = y.1 ∧ Γ.edge y.1 = e

/-- The exchange of a string `s` on `p` and a string `t` on `q` at the dart `d` of an edge that
both curves pass. -/
noncomputable def commonExchange (p q : P) (s t : M) (d : D) :
    (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ :=
  open scoped Classical in
  if PassAlike L p q (Γ.edge d) then exchangeDart Γ L p (equalExchange Γ b L B p q s t) d
  else bentExchange T Γ b L (bondGauge B) (bondWeight T) p q t
    (oppositeExchange Γ b L B p q s (T.dual t)) d

variable {b L} {p q : P}

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- Curves that pass an edge in opposite ways do not pass it alike. -/
theorem not_passAlike_of_flip {x x' : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p)
    (hx0 : x.2.1 = false) (hx' : x' ∈ L.loop q) (hx'0 : x'.2.1 = false) (h : x'.1 = Γ.flip x.1) :
    ¬PassAlike L p q (Γ.edge x.1) := by
  rintro ⟨y, hy, hy0, y', hy', hy'0, hyy, he⟩
  rw [L.eq_of_edge_eq hy' hx' hy'0 hx'0 (by rw [hyy, he, h, Γ.edge_flip_apply]),
    L.eq_of_edge_eq hy hx hy0 hx0 he, h] at hyy
  exact Γ.flip_ne _ hyy

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- The exchanges at the two ends of a common edge are inverse to each other. -/
theorem sum_commonExchange_mul (s t : M) {x : Γ.SidePoint L.mid L.corner}
    (hx : x ∈ L.loop p) (hx0 : x.2.1 = false) (hxq : Γ.edge x.1 ∈ loopEdges Γ L q)
    (y y' : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :
    ∑ z, commonExchange B b L p q s t x.1 y z * commonExchange B b L p q s t (Γ.flip x.1) y' z =
      if y = y' then exchangeWeight T Γ b L p q s t (Γ.edge x.1) y else 0 := by
  classical
  obtain ⟨x', hx', hx'0, he⟩ := exists_of_mem_loopEdges hxq
  rcases (Γ.edge_eq_iff x.1 x'.1).1 he.symm with h | h
  · have hsame : PassAlike L p q (Γ.edge x.1) := ⟨x, hx, hx0, x', hx', hx'0, h, rfl⟩
    have halong : loopAlong Γ b L q (Γ.edge x.1) = entryAlong Γ b L x := by
      rw [← he, loopAlong_entry hx' hx'0, entryAlong, entryAlong, h]
    simp only [commonExchange, Γ.edge_flip_apply, if_pos hsame, exchangeDart_entry hx hx0,
      exchangeDart_flip hx hx0]
    rw [sum_mul_star_of_isExchangeGauge (isExchangeGauge_equalExchange B hx hx0)]
    simp only [exchangeWeight, halong, loopAlong_entry hx hx0]
  · simp only [commonExchange, Γ.edge_flip_apply,
      if_neg (not_passAlike_of_flip hx hx0 hx' hx'0 h)]
    exact sum_bentExchange_mul (isBondGauge_bondGauge B) hx hx0 hx' hx'0 h
      (isExchangeGauge_oppositeExchange B hx hx0) y y'

omit [Fintype V] [Fintype E] in
/-- Strings on two curves exchange at a common vertex by `commonExchange` on their common edges. -/
theorem sum_visitMatrix_mul_eq_commonExchange (hpq : p ≠ q) (s t : M)
    {x x' : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p) (hx0 : x.2.1 = false)
    (hx' : x' ∈ L.loop q) (hx'0 : x'.2.1 = false) (hvx : Γ.vert x'.1 = Γ.vert x.1)
    (y'' y j' j k' k : Σ a b c, T.V a b c) :
    ∑ y', T.visitMatrix B Γ b L s x (y'', j') (y', j) *
        T.visitMatrix B Γ b L t x' (y', k') (y, k) =
      ∑ k₁', ∑ k₁, ∑ j₁', ∑ j₁,
        (∑ y', T.visitMatrix B Γ b L t x' (y'', k₁') (y', k₁) *
          T.visitMatrix B Γ b L s x (y', j₁') (y, j₁)) *
        exchangeFactor T L (loopEdges Γ L p ∩ loopEdges Γ L q) (commonExchange B b L p q s t) x x'
          j₁' j₁ k₁' k₁ j' j k' k := by
  classical
  have hΓ := L.trivalent
  obtain ⟨r, ⟨hrv, hr⟩, -⟩ := b.2.existsUnique_isRoot hΓ (Γ.vert x.1)
  by_cases hmix : (L.exitPoint x').1 = x.1 ∨ (L.exitPoint x).1 = x'.1
  · refine exchange_of_opposite (isBondGauge_bondGauge B) hΓ (fusesAtVisits B hΓ L)
      (isUnitaryAtVisits hΓ) (isTrivialForVacuum hΓ) hx' hx'0 hvx
      (Y := exchangeDart Γ L p (oppositeExchange Γ b L B p q s (T.dual t))) ?_ ?_ y'' y j' j k' k
    · by_cases ho : b.1 (Γ.edge r) = r
      · exact sum_visitMatrix_mul_star_eq_exchange_of_fusion hΓ hr ho hx hx0 hrv.symm hx' hx'0
          (hvx.trans hrv.symm) hpq hmix
      · exact exchange_opposite_of_splitting hΓ hr ho hx hx0 hrv.symm hx' hx'0
          (hvx.trans hrv.symm) hpq hmix
    · intro d hdq hdp k₁ j j' k
      have hne : ¬PassAlike L p q (Γ.edge d) := by
        rcases hdq with rfl | rfl <;> rcases hdp with h | h
        · rcases hmix with h' | h'
          · exact absurd (h.trans h'.symm) (L.dart_ne_exitPoint_dart hx' hx' hx'0 hx'0)
          · exact absurd (h.symm.trans h'.symm) (L.dart_ne_exitPoint_dart hx hx hx0 hx0)
        · rw [h, ← L.edge_nextEntry hx0]
          refine not_passAlike_of_flip (L.nextEntry_mem_loop hx) (L.visitLength_spec hx0).2 hx'
            hx'0 ?_
          rw [L.nextEntry_dart hx0, Γ.flip_flip, h]
        · rw [h]
          exact not_passAlike_of_flip hx hx0 (L.nextEntry_mem_loop hx') (L.visitLength_spec hx'0).2
            (by rw [L.nextEntry_dart hx'0, h])
        · rcases hmix with h' | h'
          · exact absurd (h'.symm.trans h) (L.dart_ne_exitPoint_dart hx hx hx0 hx0)
          · exact absurd (h'.symm.trans h.symm) (L.dart_ne_exitPoint_dart hx' hx' hx'0 hx'0)
      simp only [commonExchange, if_neg hne]
      rfl
  · rw [not_or] at hmix
    have key : ∑ y', T.visitMatrix B Γ b L s x (y'', j') (y', j) *
          T.visitMatrix B Γ b L t x' (y', k') (y, k) =
        ∑ k₁', ∑ k₁, ∑ j₁', ∑ j₁,
          (∑ y', T.visitMatrix B Γ b L t x' (y'', k₁') (y', k₁) *
            T.visitMatrix B Γ b L s x (y', j₁') (y, j₁)) *
          exchangeFactor T L (loopEdges Γ L p ∩ loopEdges Γ L q)
            (exchangeDart Γ L p (equalExchange Γ b L B p q s t)) x x'
              j₁' j₁ k₁' k₁ j' j k' k := by
      by_cases ho : b.1 (Γ.edge r) = r
      · exact sum_visitMatrix_mul_eq_exchange_of_fusion hΓ hr ho hx hx0 hrv.symm hx' hx'0
          (hvx.trans hrv.symm) hpq hmix.1 hmix.2 y'' y j' j k' k
      · exact exchange_equal_of_splitting hΓ hr ho hx hx0 hrv.symm hx' hx'0
          (hvx.trans hrv.symm) hpq hmix.1 hmix.2 y'' y j' j k' k
    rw [key]
    refine Finset.sum_congr rfl fun k₁' _ => Finset.sum_congr rfl fun k₁ _ =>
      Finset.sum_congr rfl fun j₁' _ => Finset.sum_congr rfl fun j₁ _ =>
        congrArg _ (Finset.prod_congr rfl fun d _ => exchangeSlot_congr (fun h1 h2 => ?_) _)
    refine (if_pos (?_ : PassAlike L p q (Γ.edge d.1))).symm
    rcases dart_eq_of_isSome_visitBond h1 with hq | hq <;>
      rcases dart_eq_of_isSome_visitBond h2 with hp | hp
    · exact ⟨x, hx, hx0, x', hx', hx'0, hq.symm.trans hp, by rw [hp]⟩
    · exact absurd (hp.symm.trans hq) hmix.2
    · exact absurd (hq.symm.trans hp) hmix.1
    · exact ⟨L.nextEntry x, L.nextEntry_mem_loop hx, (L.visitLength_spec hx0).2, L.nextEntry x',
        L.nextEntry_mem_loop hx', (L.visitLength_spec hx'0).2,
        by rw [L.nextEntry_dart hx0, L.nextEntry_dart hx'0, ← hp, ← hq],
        by rw [L.edge_nextEntry hx0, hp]⟩

variable (b L) in
omit [Fintype V] [Fintype E] in
/-- Strings on two curves exchange at their common vertices by changes `X` of the junctions on
their common edges, which are inverse to each other at the two ends of an edge. -/
theorem exists_exchange (hpq : p ≠ q) (s t : M) :
    ∃ X : D → (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
        (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ,
      (∀ x ∈ L.loop p, x.2.1 = false → Γ.edge x.1 ∈ loopEdges Γ L q → ∀ y y',
        ∑ z, X x.1 y z * X (Γ.flip x.1) y' z =
          if y = y' then exchangeWeight T Γ b L p q s t (Γ.edge x.1) y else 0) ∧
      ∀ x ∈ L.loop p, x.2.1 = false → ∀ x' ∈ L.loop q, x'.2.1 = false →
        Γ.vert x'.1 = Γ.vert x.1 → ∀ y'' y j' j k' k : Σ a b c, T.V a b c,
        ∑ y', T.visitMatrix B Γ b L s x (y'', j') (y', j) *
            T.visitMatrix B Γ b L t x' (y', k') (y, k) =
          ∑ k₁', ∑ k₁, ∑ j₁', ∑ j₁,
            (∑ y', T.visitMatrix B Γ b L t x' (y'', k₁') (y', k₁) *
              T.visitMatrix B Γ b L s x (y', j₁') (y, j₁)) *
            exchangeFactor T L (loopEdges Γ L p ∩ loopEdges Γ L q) X x x'
              j₁' j₁ k₁' k₁ j' j k' k :=
  ⟨commonExchange B b L p q s t,
    fun _ hx hx0 hxq => sum_commonExchange_mul B s t hx hx0 hxq,
    fun _ hx hx0 _ hx' hx'0 hvx =>
      sum_visitMatrix_mul_eq_commonExchange B hpq s t hx hx0 hx' hx'0 hvx⟩

end FurtherNotions.WalkerWang
