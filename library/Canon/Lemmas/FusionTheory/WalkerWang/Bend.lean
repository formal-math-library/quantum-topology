import Canon.Lemmas.FusionTheory.Vacuum
import Canon.Lemmas.FusionTheory.WalkerWang.LocalIdentities
import Canon.Lemmas.FusionTheory.WalkerWang.LoopAdjoint

/-!
# Reading a string backwards

A loop has one sense and one sheet on each of its edges. If two strings on one visit fuse, the
matrix of a visit is unitary and the vacuum string does nothing, then the vacuum component of the
bond gauge turns the conjugate of the matrix of a visit, read backwards, into the matrix of the
dual string, and the same bending at the other ends of the two edges turns it back.

## Main definitions

* `FusionTheory.loopAlong`, `FusionTheory.loopSheet`: sense and sheet of a loop on an edge.
* `FusionTheory.bendDart`: the bending at the slot of a dart.

## Main results

* `FusionTheory.star_visitMatrix_eq_bend`, `FusionTheory.visitMatrix_dual_eq_bend`
* `FusionTheory.star_walkerWangLoopOp_of_local`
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

variable (Γ b L) in
/-- Whether the loop of `p` runs along the branching on the edge `e`. -/
noncomputable def loopAlong (p : P) (e : E) : Bool :=
  open scoped Classical in
  decide (∃ x ∈ L.loop p, x.2.1 = false ∧ Γ.edge x.1 = e ∧ entryAlong Γ b L x = true)

variable (Γ L) in
/-- The sheet of the loop of `p` on the edge `e`. -/
noncomputable def loopSheet (p : P) (e : E) : Bool :=
  open scoped Classical in
  decide (∃ x ∈ L.loop p, x.2.1 = false ∧ Γ.edge x.1 = e ∧ x.2.2.1 = true)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- A property of the entry point on an edge of a loop. -/
theorem exists_entry_iff {p : P} {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p)
    (hx0 : x.2.1 = false) (f : Γ.SidePoint L.mid L.corner → Bool) :
    (∃ y ∈ L.loop p, y.2.1 = false ∧ Γ.edge y.1 = Γ.edge x.1 ∧ f y = true) ↔ f x = true :=
  ⟨fun ⟨_, hy, hy0, he, hf⟩ => L.eq_of_edge_eq hy hx hy0 hx0 he ▸ hf,
    fun h => ⟨x, hx, hx0, rfl, h⟩⟩

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- The sense of a loop on the edge of an entry point. -/
theorem loopAlong_entry {p : P} {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p)
    (hx0 : x.2.1 = false) : loopAlong Γ b L p (Γ.edge x.1) = entryAlong Γ b L x := by
  rw [loopAlong, Bool.eq_iff_iff, decide_eq_true_iff]
  exact exists_entry_iff hx hx0 _

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- The sense of a loop on the edge of an exit. -/
theorem loopAlong_exit {p : P} {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p)
    (hx0 : x.2.1 = false) :
    loopAlong Γ b L p (Γ.edge (L.exitPoint x).1) = exitAlong Γ b L x := by
  rw [← L.edge_nextEntry hx0, loopAlong_entry (L.nextEntry_mem_loop hx) (L.visitLength_spec hx0).2,
    exitAlong_eq_entryAlong_nextEntry hx0]

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- The sheet of a loop on the edge of an entry point. -/
theorem loopSheet_entry {p : P} {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p)
    (hx0 : x.2.1 = false) : loopSheet Γ L p (Γ.edge x.1) = x.2.2.1 := by
  rw [loopSheet, Bool.eq_iff_iff, decide_eq_true_iff]
  exact exists_entry_iff hx hx0 fun y => y.2.2.1

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- The sheet of a loop on the edge of an exit. -/
theorem loopSheet_exit {p : P} {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p)
    (hx0 : x.2.1 = false) :
    loopSheet Γ L p (Γ.edge (L.exitPoint x).1) = (L.exitPoint x).2.2.1 := by
  rw [← L.edge_nextEntry hx0, loopSheet_entry (L.nextEntry_mem_loop hx) (L.visitLength_spec hx0).2,
    sheet_nextEntry hx0]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- No entry point of a loop is at an exit of it. -/
theorem not_entry_exit {p : P} {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p)
    (hx0 : x.2.1 = false) :
    ¬∃ y ∈ L.loop p, y.2.1 = false ∧ y.1 = (L.exitPoint x).1 :=
  fun ⟨_, hy, hy0, h⟩ => L.dart_ne_exitPoint_dart hy hx hy0 hx0 h

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- No entry point of a loop is across from one. -/
theorem not_entry_flip {p : P} {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p)
    (hx0 : x.2.1 = false) : ¬∃ y ∈ L.loop p, y.2.1 = false ∧ y.1 = Γ.flip x.1 := by
  rintro ⟨y, hy, hy0, h⟩
  rw [L.eq_of_edge_eq hy hx hy0 hx0 ((congrArg Γ.edge h).trans (Γ.edge_flip_apply _))] at h
  exact Γ.flip_ne _ h.symm

variable (T Γ b L A w) in
/-- The bending at the slot of a dart of the loop of `p`, from a junction of the dual string to
one of `s`: the conjugate vacuum component of the gauge where the loop comes in, the vacuum
component over its weight where it goes out. -/
noncomputable def bendDart (p : P) (s : M) (d : D) (l j : Σ a b c, T.V a b c) : ℂ :=
  open scoped Classical in
  if ∃ x ∈ L.loop p, x.2.1 = false ∧ x.1 = d then
    star (A.bend s (loopAlong Γ b L p (Γ.edge d)) (loopSheet Γ L p (Γ.edge d)) j l)
  else A.bend s (loopAlong Γ b L p (Γ.edge d)) (loopSheet Γ L p (Γ.edge d)) j l /
    w s (loopAlong Γ b L p (Γ.edge d)) (loopSheet Γ L p (Γ.edge d)) j

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- The bending at an entry. -/
theorem bendDart_entry {p : P} {s : M} {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p)
    (hx0 : x.2.1 = false) (l j : Σ a b c, T.V a b c) :
    bendDart T Γ b L A w p s x.1 l j =
      star (A.bend s (entryAlong Γ b L x) x.2.2.1 j l) := by
  rw [bendDart, if_pos ⟨x, hx, hx0, rfl⟩, loopAlong_entry hx hx0, loopSheet_entry hx hx0]

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- The bending at an exit. -/
theorem bendDart_exit {p : P} {s : M} {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p)
    (hx0 : x.2.1 = false) (l j : Σ a b c, T.V a b c) :
    bendDart T Γ b L A w p s (L.exitPoint x).1 l j =
      A.bend s (exitAlong Γ b L x) (L.exitPoint x).2.2.1 j l /
        w s (exitAlong Γ b L x) (L.exitPoint x).2.2.1 j := by
  rw [bendDart, if_neg (not_entry_exit hx hx0), loopAlong_exit hx hx0, loopSheet_exit hx hx0]

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- The bending across from an entry. -/
theorem bendDart_flip {p : P} {s : M} {x : Γ.SidePoint L.mid L.corner} (hx : x ∈ L.loop p)
    (hx0 : x.2.1 = false) (l j : Σ a b c, T.V a b c) :
    bendDart T Γ b L A w p s (Γ.flip x.1) l j =
      A.bend s (entryAlong Γ b L x) x.2.2.1 j l / w s (entryAlong Γ b L x) x.2.2.1 j := by
  rw [bendDart, if_neg (not_entry_flip hx hx0), Γ.edge_flip_apply, loopAlong_entry hx hx0,
    loopSheet_entry hx hx0]

section Gauge

variable (hA : IsBondGauge A w)
include hA

/-- A bending joins a junction of a string to one of the dual string with old and new label
exchanged. -/
theorem labels_of_bend_ne_zero {s : M} {o h : Bool} {j l : Σ a b c, T.V a b c}
    (hne : A.bend s o h j l ≠ 0) :
    j.1 = s ∧ l.1 = T.dual s ∧ junctionOld o j = junctionNew o l ∧
      junctionNew o j = junctionOld o l := by
  obtain ⟨h1, h2, -, h4, -, h6⟩ := hA.labels hne
  exact ⟨h1, h2, h4, (junctionOld_unitJunction o _).symm.trans h6⟩

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- The labels at the bending of a dart. -/
theorem labels_of_bendDart_ne_zero {p : P} {s : M} {d : D} {l j : Σ a b c, T.V a b c}
    (hne : bendDart T Γ b L A w p s d l j ≠ 0) :
    j.1 = s ∧ l.1 = T.dual s ∧
      junctionOld (loopAlong Γ b L p (Γ.edge d)) j = junctionNew (loopAlong Γ b L p (Γ.edge d)) l ∧
      junctionNew (loopAlong Γ b L p (Γ.edge d)) j = junctionOld (loopAlong Γ b L p (Γ.edge d)) l := by
  classical
  rw [bendDart] at hne
  split_ifs at hne
  · exact labels_of_bend_ne_zero hA (star_ne_zero.1 hne)
  · exact labels_of_bend_ne_zero hA (div_ne_zero_iff.1 hne).1

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- Bending at the two ends of an edge: the columns are orthonormal. -/
theorem sum_bendDart_mul {p : P} {s : M} {d : D}
    (hd : ∃ x ∈ L.loop p, x.2.1 = false ∧ (x.1 = d ∨ x.1 = Γ.flip d))
    {l l' : Σ a b c, T.V a b c} (hl : l.1 = T.dual s) :
    ∑ j, bendDart T Γ b L A w p s d l j * bendDart T Γ b L A w p s (Γ.flip d) l' j =
      if l = l' then 1 else 0 := by
  by_cases hl' : l'.1 = T.dual s
  · obtain ⟨x, hx, hx0, h | h⟩ := hd
    · simp only [← h, bendDart_entry hx hx0, bendDart_flip hx hx0, mul_div_assoc']
      exact hA.star_bend_mul s _ _ l l' hl hl'
    · simp only [(show d = Γ.flip x.1 by rw [h, Γ.flip_flip]), Γ.flip_flip,
        bendDart_entry hx hx0, bendDart_flip hx hx0]
      rw [if_congr eq_comm rfl rfl, ← hA.star_bend_mul s _ _ l' l hl' hl]
      exact Finset.sum_congr rfl fun j _ => by ring
  · rw [if_neg fun e : l = l' => hl' (e ▸ hl)]
    refine Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ ?_
    by_contra hne
    exact hl' (labels_of_bendDart_ne_zero hA hne).2.1

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- Bending at the two ends of an edge: the rows are orthonormal. -/
theorem sum_mul_bendDart {p : P} {s : M} {d : D}
    (hd : ∃ x ∈ L.loop p, x.2.1 = false ∧ (x.1 = d ∨ x.1 = Γ.flip d))
    {j j' : Σ a b c, T.V a b c} (hj : j.1 = s) (hj' : j'.1 = s) :
    ∑ l, bendDart T Γ b L A w p s d l j * bendDart T Γ b L A w p s (Γ.flip d) l j' =
      if j = j' then 1 else 0 := by
  have key : ∀ (o h : Bool) (j j' : Σ a b c, T.V a b c), j.1 = s → j'.1 = s →
      ∑ l, star (A.bend s o h j l) * (A.bend s o h j' l / (w s o h j' : ℂ)) =
        if j = j' then 1 else 0 := by
    intro o h j j' hj hj'
    rw [Finset.sum_congr rfl fun l _ => (mul_div_assoc' _ _ _).trans
      (congrArg (· / (w s o h j' : ℂ)) (mul_comm _ _)), ← Finset.sum_div,
      hA.bend_mul_star s o h j' j hj' hj, if_congr eq_comm rfl rfl]
    split_ifs with e
    · exact div_self (Complex.ofReal_ne_zero.2 (hA.weight_pos s o h j' hj').ne')
    · exact zero_div _
  obtain ⟨x, hx, hx0, h | h⟩ := hd
  · simp only [← h, bendDart_entry hx hx0, bendDart_flip hx hx0]
    exact key _ _ j j' hj hj'
  · simp only [(show d = Γ.flip x.1 by rw [h, Γ.flip_flip]), Γ.flip_flip,
      bendDart_entry hx hx0, bendDart_flip hx hx0]
    rw [if_congr eq_comm rfl rfl, ← key _ _ j' j hj' hj]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _

variable (hΓ : Γ.IsTrivalent) (hf : FusesAtVisits B Γ b L A) (hu : IsUnitaryAtVisits B Γ b L)
  (hv : IsTrivialForVacuum B Γ b L)
include hΓ hf hu hv

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- Fusing a string with the dual one into the vacuum moves a bent junction through a visit. -/
theorem sum_star_bend_mul_star_visitMatrix {p : P} {x : Γ.SidePoint L.mid L.corner}
    (hx : x ∈ L.loop p) (hx0 : x.2.1 = false) (s : M) (y y₀ j₀ k' : Σ a b c, T.V a b c) :
    ∑ j', star (A.bend s (exitAlong Γ b L x) (L.exitPoint x).2.2.1 j' k') *
        star (T.visitMatrix B Γ b L s x (y, j') (y₀, j₀)) =
      ∑ k, star (A.bend s (entryAlong Γ b L x) x.2.2.1 j₀ k) *
        T.visitMatrix B Γ b L (T.dual s) x (y₀, k') (y, k) := by
  by_cases hfit : j₀.1 = s ∧ stateLabel Γ b.1 y₀ x.1 = junctionOld (entryAlong Γ b L x) j₀
  swap
  · rw [Finset.sum_eq_zero fun j' _ => ?_, Finset.sum_eq_zero fun k _ => ?_]
    · refine by_contra fun hne => hfit ?_
      obtain ⟨h1, -, h3, -⟩ := labels_of_bend_ne_zero hA (star_ne_zero.1 (left_ne_zero_of_mul hne))
      exact ⟨h1, ((labels_of_visitMatrix_ne_zero hΓ hx hx0
        (right_ne_zero_of_mul hne)).1.2.2).trans h3.symm⟩
    · refine by_contra fun hne => hfit ?_
      have h := (labels_of_visitMatrix_ne_zero hΓ hx hx0
        (star_ne_zero.1 (right_ne_zero_of_mul hne))).1
      exact ⟨h.1, h.2.1⟩
  let a : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ u, T.V (T.dual s) s u) × (Σ a b c, T.V a b c) → ℂ :=
    A s (T.dual s) (entryAlong Γ b L x) x.2.2.1
  let z : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c) →
      (Σ u, T.V (T.dual s) s u) × (Σ a b c, T.V a b c) → ℂ :=
    A s (T.dual s) (exitAlong Γ b L x) (L.exitPoint x).2.2.1
  let i₁ : Σ u, T.V (T.dual s) s u := ⟨T.one, T.cupRev s⟩
  let l₁ : Σ a b c, T.V a b c := T.unitJunction (stateLabel Γ b.1 y x.1)
  let K := T.visitMatrix B Γ b L s x
  let K' := T.visitMatrix B Γ b L (T.dual s) x
  -- the two sides of the fusion, integrated against a column of the first string
  have hcol : ∀ j k, (if j = j₀ then K' (y₀, k') (y, k) else 0) = ∑ Y : (Σ a b c, T.V a b c) ×
      (Σ a b c, T.V a b c), star (K Y (y₀, j₀)) *
        ∑ i : Σ u, T.V (T.dual s) s u, ∑ l', ∑ l, star (z (Y.2, k') (i, l')) * a (j, k) (i, l) *
          T.visitMatrix B Γ b L i.1 x (Y.1, l') (y, l) := by
    intro j k
    calc (if j = j₀ then K' (y₀, k') (y, k) else 0)
        = ∑ y', (if y₀ = y' ∧ j₀ = j then 1 else 0) * K' (y', k') (y, k) := by
          rw [Finset.sum_eq_single y₀ (fun y' _ h => by rw [if_neg fun e => h e.1.symm, zero_mul])
            (by simp)]
          rcases eq_or_ne j j₀ with rfl | h
          · simp
          · rw [if_neg h, if_neg fun e => h e.2.symm, zero_mul]
      _ = ∑ y', ∑ Y, star (K Y (y₀, j₀)) * (K Y (y', j) * K' (y', k') (y, k)) := by
          refine Finset.sum_congr rfl fun y' _ => ?_
          rw [← hu p x hx hx0 s y₀ j₀ y' j hfit.1 hfit.2, Finset.sum_mul]
          exact Finset.sum_congr rfl fun Y _ => mul_assoc _ _ _
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun Y _ => ?_
          rw [← Finset.mul_sum]
          exact congrArg _ (hf p x hx hx0 s (T.dual s) Y.1 y Y.2 j k' k)
  -- the rows of the gauge at the entry select the vacuum channel
  have horth : ∀ (i : Σ u, T.V (T.dual s) s u) (l : Σ a b c, T.V a b c),
      ∑ jk, a jk (i, l) * star (a jk (i₁, l₁)) = if (i, l) = (i₁, l₁) then 1 else 0 := by
    intro i l
    by_cases hil : l.1 = i.1
    · exact hA.orthonormal s _ _ _ _ _ hil rfl
    · rw [if_neg fun e => hil (by obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; rfl)]
      refine Finset.sum_eq_zero fun jk _ => mul_eq_zero_of_left ?_ _
      exact by_contra fun h => hil (hA.labels h).2.2.1
  have hsel : ∑ k, star (a (j₀, k) (i₁, l₁)) * K' (y₀, k') (y, k) =
      ∑ Y : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c), star (K Y (y₀, j₀)) *
        ∑ l', star (z (Y.2, k') (i₁, l')) * T.visitMatrix B Γ b L T.one x (Y.1, l') (y, l₁) := by
    calc ∑ k, star (a (j₀, k) (i₁, l₁)) * K' (y₀, k') (y, k)
        = ∑ jk : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c),
            star (a jk (i₁, l₁)) * if jk.1 = j₀ then K' (y₀, k') (y, jk.2) else 0 := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => by simp
      _ = ∑ Y : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c), star (K Y (y₀, j₀)) *
          ∑ i : Σ u, T.V (T.dual s) s u, ∑ l', ∑ l, star (z (Y.2, k') (i, l')) *
            (∑ jk, a jk (i, l) * star (a jk (i₁, l₁))) *
              T.visitMatrix B Γ b L i.1 x (Y.1, l') (y, l) := by
          rw [Finset.sum_congr rfl fun jk _ => congrArg _ (hcol jk.1 jk.2)]
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun Y _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l' _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun jk _ => by ring
      _ = _ := by
          refine Finset.sum_congr rfl fun Y _ => congrArg _ ?_
          rw [Finset.sum_eq_single i₁ (fun i _ hi => Finset.sum_eq_zero fun l' _ =>
            Finset.sum_eq_zero fun l _ => by
              rw [horth, if_neg fun e => hi (Prod.ext_iff.1 e).1, mul_zero, zero_mul]) (by simp)]
          refine Finset.sum_congr rfl fun l' _ => ?_
          rw [Finset.sum_eq_single l₁ (fun l _ hl => by
              rw [horth, if_neg fun e => hl (Prod.ext_iff.1 e).2, mul_zero, zero_mul]) (by simp),
            horth, if_pos rfl, mul_one]
  calc ∑ j', star (A.bend s (exitAlong Γ b L x) (L.exitPoint x).2.2.1 j' k') *
        star (K (y, j') (y₀, j₀))
      = ∑ j', star (z (j', k') (i₁, T.unitJunction (stateLabel Γ b.1 y (L.exitPoint x).1))) *
          star (K (y, j') (y₀, j₀)) := by
        refine Finset.sum_congr rfl fun j' _ => ?_
        by_cases hK : K (y, j') (y₀, j₀) = 0
        · rw [hK, star_zero, mul_zero, mul_zero]
        · simp only [BondGauge.bend, z, i₁,
            (labels_of_visitMatrix_ne_zero hΓ hx hx0 hK).2.2.1]
    _ = ∑ Y : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c), star (K Y (y₀, j₀)) *
          ∑ l', star (z (Y.2, k') (i₁, l')) * T.visitMatrix B Γ b L T.one x (Y.1, l') (y, l₁) := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single (a := y) (f := fun y'' =>
          ∑ j', star (K (y'', j') (y₀, j₀)) * ∑ l', star (z (j', k') (i₁, l')) *
            T.visitMatrix B Γ b L T.one x (y'', l') (y, l₁)) (fun y'' _ h => ?_) (by simp)]
        · refine Finset.sum_congr rfl fun j' _ => ?_
          rw [Finset.sum_eq_single (T.unitJunction (stateLabel Γ b.1 y (L.exitPoint x).1))
            (fun l' _ h => by rw [hv p x hx hx0, if_neg fun e => h e.2.2, mul_zero]) (by simp),
            hv p x hx hx0, if_pos ⟨rfl, rfl, rfl⟩, mul_one, mul_comm]
        · exact Finset.sum_eq_zero fun j' _ => by
            rw [Finset.sum_eq_zero fun l' _ => by
              rw [hv p x hx hx0, if_neg fun e => h e.1, mul_zero], mul_zero]
    _ = ∑ k, star (a (j₀, k) (i₁, l₁)) * K' (y₀, k') (y, k) := hsel.symm
    _ = ∑ k, star (A.bend s (entryAlong Γ b L x) x.2.2.1 j₀ k) * K' (y₀, k') (y, k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hK : K' (y₀, k') (y, k) = 0
        · rw [hK, mul_zero, mul_zero]
        obtain ⟨-, hold, -⟩ := (labels_of_visitMatrix_ne_zero hΓ hx hx0 hK).1
        by_cases hl : stateLabel Γ b.1 y x.1 = junctionNew (entryAlong Γ b L x) j₀
        · simp only [BondGauge.bend, a, i₁, l₁, hl]
        · rw [show a (j₀, k) (i₁, l₁) = 0 from by_contra fun h => hl
              ((junctionNew_unitJunction _ _).symm.trans (hA.labels h).2.2.2.2.1),
            show A.bend s (entryAlong Γ b L x) x.2.2.1 j₀ k = 0 from by_contra fun h => hl
              (hold.trans (labels_of_bend_ne_zero hA h).2.2.2.symm)]

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- **The conjugate of the matrix of a visit is the matrix of the dual string.** -/
theorem star_visitMatrix_eq_bend {p : P} {x : Γ.SidePoint L.mid L.corner}
    (hx : x ∈ L.loop p) (hx0 : x.2.1 = false) (s : M) (y' y j' j : Σ a b c, T.V a b c) :
    star (T.visitMatrix B Γ b L s x (y, j') (y', j)) = ∑ l', ∑ l,
      bendDart T Γ b L A w p s (L.exitPoint x).1 l' j' * bendDart T Γ b L A w p s x.1 l j *
        T.visitMatrix B Γ b L (T.dual s) x (y', l') (y, l) := by
  simp only [bendDart_exit hx hx0, bendDart_entry hx hx0, mul_assoc, ← Finset.mul_sum,
    ← sum_star_bend_mul_star_visitMatrix hA hΓ hf hu hv hx hx0 s y y' j]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_eq_single j']
  · by_cases hj : j'.1 = s
    · rw [Finset.sum_congr rfl fun l' _ => show A.bend s _ _ j' l' / (_ : ℂ) * (star (A.bend s
          (exitAlong Γ b L x) (L.exitPoint x).2.2.1 j' l') * _) = A.bend s _ _ j' l' *
          star (A.bend s _ _ j' l') * (star (T.visitMatrix B Γ b L s x (y, j') (y', j)) /
            (w s (exitAlong Γ b L x) (L.exitPoint x).2.2.1 j' : ℂ)) by ring,
        ← Finset.sum_mul, hA.bend_mul_star s _ _ j' j' hj hj, if_pos rfl]
      exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (hA.weight_pos s _ _ j' hj).ne')).symm
    · rw [show T.visitMatrix B Γ b L s x (y, j') (y', j) = 0 from by_contra fun h =>
        hj (labels_of_visitMatrix_ne_zero hΓ hx hx0 h).2.1, star_zero]
      simp
  · intro i _ hi
    by_cases hne : j'.1 = s ∧ i.1 = s
    · rw [Finset.sum_congr rfl fun l' _ => show A.bend s _ _ j' l' / (_ : ℂ) * (star (A.bend s
          (exitAlong Γ b L x) (L.exitPoint x).2.2.1 i l') * _) = A.bend s _ _ j' l' *
          star (A.bend s _ _ i l') * (star (T.visitMatrix B Γ b L s x (y, i) (y', j)) /
            (w s (exitAlong Γ b L x) (L.exitPoint x).2.2.1 j' : ℂ)) by ring,
        ← Finset.sum_mul, hA.bend_mul_star s _ _ j' i hne.1 hne.2, if_neg (Ne.symm hi), zero_mul]
    · refine Finset.sum_eq_zero fun l' _ => by_contra fun h => hne ?_
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
      exact ⟨(labels_of_bend_ne_zero hA (div_ne_zero_iff.1 h1).1).1,
        (labels_of_visitMatrix_ne_zero hΓ hx hx0
          (star_ne_zero.1 (right_ne_zero_of_mul h2))).2.1⟩
  · simp

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- **The matrix of the dual string, from the conjugate of the matrix of a visit.** -/
theorem visitMatrix_dual_eq_bend {p : P} {x : Γ.SidePoint L.mid L.corner}
    (hx : x ∈ L.loop p) (hx0 : x.2.1 = false) (s : M) (y' y l' l : Σ a b c, T.V a b c) :
    T.visitMatrix B Γ b L (T.dual s) x (y', l') (y, l) = ∑ j', ∑ j,
      bendDart T Γ b L A w p s (Γ.flip (L.exitPoint x).1) l' j' *
        bendDart T Γ b L A w p s (Γ.flip x.1) l j *
        star (T.visitMatrix B Γ b L s x (y, j') (y', j)) := by
  have hz : ∃ z ∈ L.loop p, z.2.1 = false ∧
      (z.1 = (L.exitPoint x).1 ∨ z.1 = Γ.flip (L.exitPoint x).1) :=
    ⟨_, L.nextEntry_mem_loop hx, (L.visitLength_spec hx0).2, Or.inr (L.nextEntry_dart hx0)⟩
  have ha : ∃ z ∈ L.loop p, z.2.1 = false ∧ (z.1 = x.1 ∨ z.1 = Γ.flip x.1) :=
    ⟨x, hx, hx0, Or.inl rfl⟩
  let G := bendDart T Γ b L A w p s
  let K' := T.visitMatrix B Γ b L (T.dual s) x
  calc K' (y', l') (y, l)
      = ∑ k', ∑ k, (if k' = l' then 1 else 0) * (if k = l then 1 else 0) * K' (y', k') (y, k) := by
        simp
    _ = ∑ k', ∑ k, (∑ j', G (L.exitPoint x).1 k' j' * G (Γ.flip (L.exitPoint x).1) l' j') *
          (∑ j, G x.1 k j * G (Γ.flip x.1) l j) * K' (y', k') (y, k) := by
        refine Finset.sum_congr rfl fun k' _ => Finset.sum_congr rfl fun k _ => ?_
        by_cases hK : K' (y', k') (y, k) = 0
        · rw [hK, mul_zero, mul_zero]
        obtain ⟨⟨h1, -⟩, h2, -⟩ := labels_of_visitMatrix_ne_zero hΓ hx hx0 hK
        rw [sum_bendDart_mul hA hz h2, sum_bendDart_mul hA ha h1]
    _ = _ := by
        simp only [star_visitMatrix_eq_bend hA hΓ hf hu hv hx hx0, Finset.mul_sum, Finset.sum_mul]
        conv_rhs => rw [Finset.sum_comm_cycle]
        refine Finset.sum_congr rfl fun k' _ => ?_
        rw [Finset.sum_comm_cycle]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
        simp only [G, K']
        ring

/-- **The adjoint of `B_p^s`, from the identities at one vertex.** -/
theorem star_walkerWangLoopOp_of_local (p : P) (s : M) :
    star (T.walkerWangLoopOp B Γ b L p s) = T.walkerWangLoopOp B Γ b L p (T.dual s) :=
  star_walkerWangLoopOp_of_bend hΓ p s (bendDart T Γ b L A w p s)
    (fun x hx hx0 _ _ hl _ => sum_bendDart_mul hA ⟨x, hx, hx0, Or.inl rfl⟩ hl)
    fun _ hx hx0 => star_visitMatrix_eq_bend hA hΓ hf hu hv hx hx0 s

end Gauge

end FusionTheory
