/-
Exchanges of two strings at one end of an edge.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.ExchangeFamilies
import Canon.Lemmas.FusionTheory.WalkerWang.FusionMirror
import Canon.Lemmas.FurtherNotions.WalkerWangBoundary.StringExchange

/-!
# Exchanges at one end of an edge

Where two strings run along one edge, their two orders differ by an exchange of their junctions. It
is determined by the directions in which they pass the end of the edge, their sheets and which of
them is further to the right. The exchanges at the two ends of an edge are inverse to each other.

## Main definitions

* `FurtherTheorems.WalkerWang.endExchange`: the exchange from these data.
* `FurtherTheorems.WalkerWang.runsAlong`: whether a string runs along the branching.
* `FurtherTheorems.WalkerWang.pointExchange`: the exchange of strings through two points of an edge.
* `FurtherTheorems.WalkerWang.visitExchange`: the exchanges at the darts of a vertex.

## Main results

* `FurtherTheorems.WalkerWang.sum_pointExchange_mul`: the exchanges at the two ends of an edge.
* `FurtherTheorems.WalkerWang.commonExchange_eq_visitExchange`: on a plaquette system these are the
  exchanges by which closed strings commute.
-/

-- the sums over states and junctions need a larger search for instances
set_option synthInstance.maxSize 1024

namespace FurtherTheorems.WalkerWang

open CombinatorialMapB FusionTheory FurtherNotions.WalkerWang

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)

/-- The bending of a string `t` at one end of an edge, from a junction of the dual string to one of
`t`; `entry` tells whether the string leaves the edge there for the vertex, `along` whether it runs
along the branching, `top` is its sheet. -/
noncomputable def endBend (t : M) (entry along top : Bool) (l j : Σ a b c, T.V a b c) : ℂ :=
  bif entry then star ((bondGauge B).bend t along top j l)
  else (bondGauge B).bend t along top j l / bondWeight T t along top j

/-- The pass of a string `s` and a string `t` that run the same way, at one end of an edge. -/
noncomputable def endPass (s t : M) (entry along σ : Bool)
    (y z : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) : ℂ :=
  bif entry then star (edgeExchange B σ along s t y z) else edgeExchange B σ along s t y z

/-- The exchange of a string `s` and a string `t` at one end of an edge. The first string leaves the
edge there for the vertex if `entry` holds, the second one if `entry'` does. The first one runs
along the branching if `along` holds, `top'` is the sheet of the second and `σ` the sense. -/
noncomputable def endExchange (s t : M) (entry entry' along top' σ : Bool)
    (y z : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) : ℂ :=
  if entry = entry' then endPass B s t entry along σ y z
  else ∑ r, ∑ r', endBend B (T.dual t) entry' (!along) top' y.1 r *
    endBend B (T.dual t) (!entry') (!along) top' z.2 r' *
      endPass B s (T.dual t) entry along σ (r, y.2) (z.1, r')

/-- A pass is an exchange gauge. -/
theorem isExchangeGauge_endPass (s t : M) (entry along σ : Bool) :
    IsExchangeGauge along s t (endPass B s t entry along σ) := by
  cases entry
  · exact isExchangeGauge_edgeExchange B σ along s t
  · exact (isExchangeGauge_edgeExchange B σ along s t).star

/-- The passes at the two ends of an edge are conjugate. -/
theorem endPass_not (s t : M) (entry along σ : Bool)
    (y z : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :
    endPass B s t (!entry) along σ y z = star (endPass B s t entry along σ y z) := by
  cases entry
  · rfl
  · exact (star_star _).symm

/-- The labels of a bending. -/
theorem labels_of_endBend_ne_zero {t : M} {entry along top : Bool} {l j : Σ a b c, T.V a b c}
    (h : endBend B t entry along top l j ≠ 0) :
    j.1 = t ∧ l.1 = T.dual t ∧ junctionOld along j = junctionNew along l ∧
      junctionNew along j = junctionOld along l := by
  cases entry
  · exact labels_of_bend_ne_zero (isBondGauge_bondGauge B) (div_ne_zero_iff.1 h).1
  · exact labels_of_bend_ne_zero (isBondGauge_bondGauge B) (star_ne_zero.1 h)

/-- Bending at the two ends of an edge: the columns are orthonormal. -/
theorem sum_endBend_mul {t : M} (entry along top : Bool) {l l' : Σ a b c, T.V a b c}
    (hl : l.1 = T.dual t) : ∑ j, endBend B t entry along top l j *
      endBend B t (!entry) along top l' j = if l = l' then 1 else 0 := by
  by_cases hl' : l'.1 = T.dual t
  · cases entry
    · rw [if_congr eq_comm rfl rfl,
        ← (isBondGauge_bondGauge B).star_bend_mul t along top l' l hl' hl]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [endBend, cond_false, Bool.not_false, cond_true]
      ring
    · rw [← (isBondGauge_bondGauge B).star_bend_mul t along top l l' hl hl']
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [endBend, cond_false, Bool.not_true, cond_true]
      ring
  · rw [if_neg fun e : l = l' => hl' (e ▸ hl)]
    refine Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ ?_
    by_contra hne
    exact hl' (labels_of_endBend_ne_zero B hne).2.1

/-- Bending at the two ends of an edge: the rows are orthonormal. -/
theorem sum_mul_endBend {t : M} (entry along top : Bool) {j j' : Σ a b c, T.V a b c}
    (hj : j.1 = t) (hj' : j'.1 = t) : ∑ l, endBend B t entry along top l j *
      endBend B t (!entry) along top l j' = if j = j' then 1 else 0 := by
  have hA := isBondGauge_bondGauge B
  have key : ∀ (j j' : Σ a b c, T.V a b c), j.1 = t → j'.1 = t →
      ∑ l, star ((bondGauge B).bend t along top j l) * ((bondGauge B).bend t along top j' l /
        (bondWeight T t along top j' : ℂ)) = if j = j' then 1 else 0 := by
    intro j j' hj hj'
    rw [Finset.sum_congr rfl fun l _ => (mul_div_assoc' _ _ _).trans
      (congrArg (· / (bondWeight T t along top j' : ℂ)) (mul_comm _ _)), ← Finset.sum_div,
      hA.bend_mul_star t along top j' j hj' hj, if_congr eq_comm rfl rfl]
    split_ifs with e
    · exact div_self (Complex.ofReal_ne_zero.2 (hA.weight_pos t along top j' hj').ne')
    · exact zero_div _
  cases entry
  · rw [if_congr eq_comm rfl rfl, ← key j' j hj' hj]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  · exact key j j' hj hj'

/-- **The exchanges at the two ends of an edge are inverse to each other.** -/
theorem sum_endExchange_mul (s t : M) (entry entry' along top' σ : Bool)
    (y y' : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :
    ∑ z, endExchange B s t entry entry' along top' σ y z *
        endExchange B s t (!entry) (!entry') along top' σ y' z =
      if y = y' then (if y.1.1 = t ∧ y.2.1 = s ∧
        junctionOld (along ^^ entry ^^ entry') y.1 = junctionNew along y.2 then 1 else 0)
      else 0 := by
  by_cases he : entry = entry'
  · subst he
    simp only [endExchange, if_true, endPass_not]
    rw [sum_mul_star_of_isExchangeGauge (isExchangeGauge_endPass B s t entry along σ)]
    simp
  obtain rfl : entry' = !entry := by cases entry <;> cases entry' <;> simp_all
  have hx : (along ^^ entry ^^ !entry) = !along := by cases along <;> cases entry <;> rfl
  obtain ⟨k, j⟩ := y
  obtain ⟨K, J⟩ := y'
  have hY := isExchangeGauge_endPass B s (T.dual t) entry along σ
  set G := endBend B (T.dual t) (!entry) (!along) top' with hG
  set G' := endBend B (T.dual t) entry (!along) top' with hG'
  set Y := endPass B s (T.dual t) entry along σ with hYdef
  have hcond : ∀ r, G k r ≠ 0 → r.1 = T.dual t ∧ k.1 = t ∧
      junctionOld along r = junctionOld (!along) k := by
    intro r hr
    obtain ⟨h1, h2, -, h4⟩ := labels_of_endBend_ne_zero B hr
    exact ⟨h1, h2.trans (T.dual_dual t), by rw [← h4, junctionNew_not]⟩
  calc ∑ z, endExchange B s t entry (!entry) along top' σ (k, j) z *
        endExchange B s t (!entry) (!(!entry)) along top' σ (K, J) z
      = ∑ r, ∑ ρ, G k r * G' K ρ * ∑ j', ∑ r', ∑ ρ', Y (r, j) (j', r') * star (Y (ρ, J) (j', ρ')) *
            ∑ k', G' k' r' * G k' ρ' := by
        simp only [endExchange, Bool.not_not, if_neg (Bool.not_ne_self entry).symm,
          if_neg (Bool.not_ne_self entry), endPass_not, ← hG, ← hG', ← hYdef]
        rw [Fintype.sum_prod_type]
        exact sum_bent_mul_bent _ _ _ _ (fun r j' r' => Y (r, j) (j', r'))
          fun ρ j' ρ' => star (Y (ρ, J) (j', ρ'))
    _ = ∑ r, ∑ ρ, G k r * G' K ρ * ∑ z, Y (r, j) z * star (Y (ρ, J) z) := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun ρ _ => congrArg _ ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun r' _ => ?_
        by_cases h : Y (r, j) (j', r') = 0
        · simp [h]
        have hr' := (hY.labels h).2.2.2.2.1
        rw [Finset.sum_eq_single r']
        · rw [sum_mul_endBend B entry (!along) top' hr' hr', if_pos rfl, mul_one]
        · intro ρ' _ hne
          by_cases hρ : Y (ρ, J) (j', ρ') = 0
          · simp [hρ]
          · rw [sum_mul_endBend B entry (!along) top' hr' (hY.labels hρ).2.2.2.2.1,
              if_neg (Ne.symm hne), mul_zero]
        · simp
    _ = ∑ r, G k r * G' K r * (if j = J then (if k.1 = t ∧ j.1 = s ∧
          junctionOld (!along) k = junctionNew along j then 1 else 0) else 0) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_eq_single r]
        · rw [sum_mul_star_of_isExchangeGauge hY]
          by_cases hr : G k r = 0
          · simp [hr]
          obtain ⟨h1, h2, h3⟩ := hcond r hr
          simp only [Prod.mk.injEq, true_and, h1, h2, h3]
        · intro ρ _ hne
          rw [sum_mul_star_of_isExchangeGauge hY, if_neg fun e => hne (Prod.mk.inj e).1.symm,
            mul_zero]
        · simp
    _ = _ := by
        rw [← Finset.sum_mul, hx]
        by_cases hk : k.1 = t
        · have h := sum_endBend_mul B (!entry) (!along) top' (l := k) (l' := K)
            (hk.trans (T.dual_dual t).symm)
          rw [Bool.not_not] at h
          rw [h]
          simp only [Prod.mk.injEq, ite_and, ite_mul, one_mul, zero_mul]
        · simp [hk]

/-- Whether a string runs along the branching, from the dart at which it passes an end of an edge
and whether it leaves the edge there for the vertex. -/
def runsAlong {V E F : Type*} [Finite D] [DecidableEq D] (Γ : CombinatorialMapB D V E F)
    (b : {dir : E → D // Γ.IsBranching dir}) (entry : Bool) (d : D) : Bool :=
  entry ^^ decide (b.1 (Γ.edge d) = d)

variable {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  (b : {dir : E → D // Γ.IsBranching dir}) {mid : E → Bool → ℕ} {corner : D → ℕ}

/-- The exchange of a string `s` through the point `x` and a string `t` through the point `x'` of
one dart. -/
noncomputable def pointExchange (s t : M) (entry entry' : Bool) (x x' : Γ.SidePoint mid corner) :
    (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ :=
  endExchange B s t entry entry' (runsAlong Γ b entry x.1) x'.2.2.1
    (exchangeSense (entry == decide ((x.2.2.2 : ℕ) < x'.2.2.2)) (runsAlong Γ b entry x.1) x.2.2.1
      x'.2.2.1)

/-- The exchanges at the darts of a vertex of a string `s` that comes in at `x` and goes out at `z`
and a string `t` that comes in at `x'` and goes out at `z'`. -/
noncomputable def visitExchange (s t : M) (x z x' z' : Γ.SidePoint mid corner) (d : D) :
    (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) → ℂ :=
  pointExchange B b s t (decide (d = x.1)) (decide (d = x'.1)) (if d = x.1 then x else z)
    (if d = x'.1 then x' else z')

/-- The sense of a string that leaves an edge at a dart is opposite to that of one which enters
there. -/
theorem runsAlong_not (entry : Bool) (d : D) :
    runsAlong Γ b (!entry) d = !runsAlong Γ b entry d := by
  cases entry <;> simp [runsAlong]

/-- The two ends of an edge see the same sense of a string. -/
theorem runsAlong_flip (entry : Bool) (d : D) :
    runsAlong Γ b (!entry) (Γ.flip d) = runsAlong Γ b entry d := by
  rw [runsAlong, runsAlong, Γ.edge_flip_apply]
  by_cases h : b.1 (Γ.edge d) = d
  · rw [decide_eq_true h, decide_eq_false fun e => Γ.flip_ne d (e.symm.trans h)]
    cases entry <;> rfl
  · rw [decide_eq_false h, decide_eq_true (b.2.dir_edge_eq_flip h)]
    cases entry <;> rfl

omit [DecidableEq D] in
/-- Across the middle of an edge the index of a point is reversed. -/
theorem index_joinPoint_of_mid : ∀ {x : Γ.SidePoint mid corner}, x.2.1 = false →
    ((joinPoint x).2.2.2 : ℕ) = mid (Γ.edge x.1) x.2.2.1 - (x.2.2.2 + 1) ∧
      (x.2.2.2 : ℕ) < mid (Γ.edge x.1) x.2.2.1
  | ⟨_, false, _, i⟩, _ => ⟨by simp [joinPoint, Fin.val_rev, sidePoints], i.isLt⟩
  | ⟨_, true, _, _⟩, h => by simp at h

/-- The exchange of two strings at the other end of an edge has the same sense. -/
theorem pointExchange_joinPoint (s t : M) (entry entry' : Bool) {x x' : Γ.SidePoint mid corner}
    (hx : x.2.1 = false) (hx' : x'.2.1 = false) (hd : x.1 = x'.1) (hne : x ≠ x') :
    pointExchange B b s t (!entry) (!entry') (joinPoint x) (joinPoint x') =
      endExchange B s t (!entry) (!entry') (runsAlong Γ b entry x.1) x'.2.2.1
        (exchangeSense (entry == decide ((x.2.2.2 : ℕ) < x'.2.2.2)) (runsAlong Γ b entry x.1)
          x.2.2.1 x'.2.2.1) := by
  have hr : runsAlong Γ b (!entry) (joinPoint x).1 = runsAlong Γ b entry x.1 := by
    rw [joinPoint_dart_of_mid hx, runsAlong_flip]
  simp only [pointExchange, hr, sheet_joinPoint_of_mid hx, sheet_joinPoint_of_mid hx']
  congr 1
  by_cases ht : x.2.2.1 = x'.2.2.1
  · congr 1
    obtain ⟨h1, h2⟩ := index_joinPoint_of_mid hx
    obtain ⟨h1', h2'⟩ := index_joinPoint_of_mid hx'
    have hi : (x.2.2.2 : ℕ) ≠ x'.2.2.2 := fun hi =>
      hne (FusionVertex.sidePoint_ext hd (hx.trans hx'.symm) ht hi)
    have hm := congrArg₂ mid (congrArg Γ.edge hd) ht
    rw [← hm] at h1' h2'
    have h : decide (((joinPoint x).2.2.2 : ℕ) < (joinPoint x').2.2.2) =
        !decide ((x.2.2.2 : ℕ) < x'.2.2.2) := by
      rw [h1, h1', ← decide_not, decide_eq_decide]
      omega
    rw [h]
    cases entry <;> simp
  · exact exchangeSense_of_ne _ _ _ ht

/-- **The exchanges at the two ends of an edge are inverse to each other**, for strings through two
points of the edge. -/
theorem sum_pointExchange_mul (s t : M) (entry entry' : Bool) {x x' : Γ.SidePoint mid corner}
    (hx : x.2.1 = false) (hx' : x'.2.1 = false) (hd : x.1 = x'.1) (hne : x ≠ x')
    (y y' : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :
    ∑ z, pointExchange B b s t entry entry' x x' y z *
        pointExchange B b s t (!entry) (!entry') (joinPoint x) (joinPoint x') y' z =
      if y = y' then (if y.1.1 = t ∧ y.2.1 = s ∧ junctionOld (runsAlong Γ b entry' x'.1) y.1 =
        junctionNew (runsAlong Γ b entry x.1) y.2 then 1 else 0) else 0 := by
  have hr' : runsAlong Γ b entry' x'.1 = (runsAlong Γ b entry x.1 ^^ entry ^^ entry') := by
    rw [← hd, runsAlong, runsAlong]
    cases entry <;> cases entry' <;> simp
  rw [hr', pointExchange_joinPoint B b s t entry entry' hx hx' hd hne]
  exact sum_endExchange_mul B s t entry entry' _ _ _ y y'

section System

variable [DecidableEq E] {P : Type*} {L : Γ.PlaquetteSystem P} {q : P}
  {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop q) (hx0 : x.2.1 = false) (t : M) {d : D}
  (l j : Σ a b c, T.V a b c)
include hx hx0

/-- The bendings at the two ends of the edge by which a visit comes in. -/
theorem bendDart_entry_eq (hd : d = x.1) :
    bendDart T Γ b L (bondGauge B) (bondWeight T) q t d l j =
        endBend B t true (runsAlong Γ b true d) x.2.2.1 l j ∧
      bendDart T Γ b L (bondGauge B) (bondWeight T) q t (Γ.flip d) l j =
        endBend B t false (runsAlong Γ b true d) x.2.2.1 l j := by
  subst hd
  have hr : entryAlong Γ b L x = runsAlong Γ b true x.1 := by simp [entryAlong, runsAlong]
  rw [bendDart_entry hx hx0, bendDart_flip hx hx0, hr]
  exact ⟨rfl, rfl⟩

/-- The bendings at the two ends of the edge by which a visit goes out. -/
theorem bendDart_exit_eq (hd : d = (L.exitPoint x).1) :
    bendDart T Γ b L (bondGauge B) (bondWeight T) q t d l j =
        endBend B t false (runsAlong Γ b false d) (L.exitPoint x).2.2.1 l j ∧
      bendDart T Γ b L (bondGauge B) (bondWeight T) q t (Γ.flip d) l j =
        endBend B t true (runsAlong Γ b false d) (L.exitPoint x).2.2.1 l j := by
  subst hd
  have hr : exitAlong Γ b L x = runsAlong Γ b false (L.exitPoint x).1 := by
    simp [exitAlong, runsAlong]
  rw [bendDart_exit hx hx0, ← L.nextEntry_dart hx0, bendDart_entry (L.nextEntry_mem_loop hx)
    (L.visitLength_spec hx0).2, ← exitAlong_eq_entryAlong_nextEntry hx0, sheet_nextEntry hx0, hr]
  exact ⟨rfl, rfl⟩

end System

/-- **The exchanges of two curves of a plaquette system at the darts of a vertex.** -/
theorem commonExchange_eq_visitExchange [DecidableEq E] {P : Type*} {L : Γ.PlaquetteSystem P}
    {p q : P} (hpq : p ≠ q) (s t : M) {x x' : Γ.SidePoint L.mid L.corner}
    (hx : x ∈ L.loop p) (hx0 : x.2.1 = false) (hx' : x' ∈ L.loop q) (hx'0 : x'.2.1 = false) {d : D}
    (hd : d = x.1 ∨ d = (L.exitPoint x).1) (hd' : d = x'.1 ∨ d = (L.exitPoint x').1)
    (y z : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)) :
    commonExchange B b L p q s t d y z =
      visitExchange B b s t x (L.exitPoint x) x' (L.exitPoint x') d y z := by
  classical
  have hz := L.nextEntry_mem_loop hx
  have hz0 := (L.visitLength_spec hx0).2
  have hz' := L.nextEntry_mem_loop hx'
  have hz'0 := (L.visitLength_spec hx'0).2
  have hne := L.dart_ne_exitPoint_dart hx hx hx0 hx0
  have hne' := L.dart_ne_exitPoint_dart hx' hx' hx'0 hx'0
  have hr : entryAlong Γ b L x = runsAlong Γ b true x.1 := by simp [entryAlong, runsAlong]
  have hr' : exitAlong Γ b L x = runsAlong Γ b false (L.exitPoint x).1 := by
    simp [exitAlong, runsAlong]
  rcases hd with rfl | rfl <;> rcases hd' with h | h
  · have hp : PassAlike L p q (Γ.edge x.1) := ⟨x, hx, hx0, x', hx', hx'0, h.symm, rfl⟩
    rw [commonExchange, if_pos hp, exchangeDart_equalExchange_entry B hx hx0 hx' hx'0 _ _ h, hr,
      visitExchange, decide_eq_true rfl, decide_eq_true h, if_pos rfl, if_pos h]
    simp [pointExchange, endExchange, endPass]
  · have hp : ¬PassAlike L p q (Γ.edge x.1) :=
      not_passAlike_of_flip hx hx0 hz' hz'0 (by rw [L.nextEntry_dart hx'0, h])
    have hxx : x.1 ≠ x'.1 := fun e => hne' (e.symm.trans h)
    rw [commonExchange, if_neg hp, bentExchange, visitExchange, decide_eq_true rfl,
      decide_eq_false hxx, if_pos rfl, if_neg hxx, pointExchange, endExchange, if_neg (by simp)]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
    rw [exchangeDart_oppositeExchange_entry B hx hx0 hx' hx'0 _ _ h,
      (bendDart_exit_eq B b hx' hx'0 _ _ _ h).1, (bendDart_exit_eq B b hx' hx'0 _ _ _ h).2, hr]
    simp [endPass, ← runsAlong_not]
  · have hp : ¬PassAlike L p q (Γ.edge (L.exitPoint x).1) := by
      rw [← L.edge_nextEntry hx0]
      exact not_passAlike_of_flip hz hz0 hx' hx'0 (by rw [L.nextEntry_dart hx0, Γ.flip_flip, h])
    rw [commonExchange, if_neg hp, bentExchange, visitExchange, decide_eq_false hne.symm,
      decide_eq_true h, if_neg hne.symm, if_pos h, pointExchange, endExchange, if_neg (by simp)]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
    rw [exchangeDart_oppositeExchange_exit B hx hx0 hx' hx'0 _ _ hpq h,
      (bendDart_entry_eq B b hx' hx'0 _ _ _ h).1, (bendDart_entry_eq B b hx' hx'0 _ _ _ h).2, hr']
    simp [endPass, ← runsAlong_not]
  · have hp : PassAlike L p q (Γ.edge (L.exitPoint x).1) := ⟨L.nextEntry x, hz, hz0,
      L.nextEntry x', hz', hz'0, by rw [L.nextEntry_dart hx0, L.nextEntry_dart hx'0, h],
      L.edge_nextEntry hx0⟩
    have hxx : (L.exitPoint x).1 ≠ x'.1 := fun e => hne' (e.symm.trans h)
    rw [commonExchange, if_pos hp, exchangeDart_equalExchange_exit B hx hx0 hx' hx'0 _ _ hpq h, hr',
      visitExchange, decide_eq_false hne.symm, decide_eq_false hxx, if_neg hne.symm, if_neg hxx]
    simp [pointExchange, endExchange, endPass]

end FurtherTheorems.WalkerWang
