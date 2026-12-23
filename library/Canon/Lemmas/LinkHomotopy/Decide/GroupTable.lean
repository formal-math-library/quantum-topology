/-
Finite group tables that separate two orbits of the moves.
-/
import Canon.Lemmas.LinkHomotopy.Decide.Moves
import Canon.Lemmas.LinkHomotopy.Decide.RelationWord

/-!
# Separating tables

A finite group, given by its tables, with images of the chord generators that satisfy the relation
words, with endomorphisms for the retractions and with a set closed under the images of the moves,
shows that one class is not moved to another.  Conversely, two different orbits of the moves are
always separated by such tables.  All conditions are bounded.

## Main definitions and results

* `LinkHomotopy.Table`, `LinkHomotopy.Table.Separates`.
* `LinkHomotopy.Table.Separates.sound`, `LinkHomotopy.exists_table_separates`.
-/

open Set Function
open DiscStringLink (openDisc centres)

noncomputable section

namespace LinkHomotopy

/-- The tables: the order with products and inverses, the images of the generators, and the rows,
retractions and orbit. -/
abbrev Table : Type :=
  (ℕ × List ℕ × List ℕ) × List ℕ × List (List ℕ) × List (List ℕ) × List ℕ

namespace Table

variable (T : Table)

/-- The order of the group; its elements are the smaller numbers, `0` the unit. -/
def order : ℕ := T.1.1

/-- The product in the table. -/
def mul (a b : ℕ) : ℕ := T.1.2.1.getD (a * T.order + b) 0

/-- The inverse in the table. -/
def inv (a : ℕ) : ℕ := T.1.2.2.getD a 0

/-- The image of the generator of `j, k` among `n` strands. -/
def image (n j k : ℕ) : ℕ := T.2.1.getD (j * n + k) 0

/-- The elements spanned by the row of a strand. -/
def row (m : ℕ) : List ℕ := T.2.2.1.getD m []

/-- The retraction of a strand. -/
def retr (i a : ℕ) : ℕ := (T.2.2.2.1.getD i []).getD a 0

/-- The orbit. -/
def orbit : List ℕ := T.2.2.2.2

/-- The value of a word. -/
def value (n : ℕ) (w : List Letter) : ℕ :=
  w.foldr (fun l acc => T.mul
    (if l.2.2 then T.inv (T.image n l.1 l.2.1) else T.image n l.1 l.2.1) acc) 0

/-- The products and inverses form a group with unit `0`. -/
def IsGroupTable : Prop :=
  0 < T.order ∧ (∀ a < T.order, ∀ b < T.order, T.mul a b < T.order) ∧
    (∀ a < T.order, T.inv a < T.order) ∧
    (∀ a < T.order, ∀ b < T.order, ∀ c < T.order, T.mul (T.mul a b) c = T.mul a (T.mul b c)) ∧
    ∀ a < T.order, T.mul 0 a = a ∧ T.mul (T.inv a) a = 0

/-- The images of the generators are elements and satisfy the relations: the listed rows hold
what the rows span, their members commute with their conjugates, and the relation words hold. -/
def IsGenTable (n : ℕ) : Prop :=
  (∀ j < n, ∀ k < n, T.image n j k < T.order) ∧
    (∀ m < n, 0 ∈ T.row m ∧ ∀ r ∈ T.row m, r < T.order ∧ ∀ i < m,
      T.mul r (T.image n m i) ∈ T.row m ∧ T.mul r (T.inv (T.image n m i)) ∈ T.row m ∧
        T.mul (T.image n m i) (T.mul (T.mul r (T.image n m i)) (T.inv r)) =
          T.mul (T.mul (T.mul r (T.image n m i)) (T.inv r)) (T.image n m i)) ∧
    ∀ m < n, ∀ j < m, ∀ k < j, ∀ l < m,
      T.mul (T.mul (T.image n j k) (T.image n m l)) (T.inv (T.image n j k)) =
        T.value n (conjWord j k m l)

/-- The retractions are endomorphisms with the values of the retractions on the generators. -/
def IsRetractTable (n : ℕ) : Prop :=
  ∀ i < n, (∀ a < T.order, T.retr i a < T.order ∧
      ∀ b < T.order, T.retr i (T.mul a b) = T.mul (T.retr i a) (T.retr i b)) ∧
    ∀ j < n, ∀ k < j, T.retr i (T.image n j k) = if i = j ∨ i = k then 0 else T.image n j k

/-- The orbit is closed under conjugations and partial conjugations. -/
def IsOrbit (n : ℕ) : Prop :=
  ∀ a ∈ T.orbit, a < T.order ∧ ∀ g < T.order, T.mul (T.mul g a) (T.inv g) ∈ T.orbit ∧
    ∀ i < n, T.retr i g = 0 →
      T.mul (T.mul (T.mul g (T.mul a (T.inv (T.retr i a)))) (T.inv g)) (T.retr i a) ∈ T.orbit

/-- The tables separate the values of two words. -/
def Separates (n : ℕ) (w w' : List Letter) : Prop :=
  T.IsGroupTable ∧ T.IsGenTable n ∧ T.IsRetractTable n ∧ T.IsOrbit n ∧
    T.value n w ∈ T.orbit ∧ T.value n w' ∉ T.orbit

/-- The elements of the table. -/
abbrev Carrier (_ : T.IsGroupTable) : Type := {a : ℕ // a < T.order}

variable {T}

/-- The table is a group. -/
abbrev group (h : T.IsGroupTable) : Group (T.Carrier h) :=
  letI : Mul (T.Carrier h) := ⟨fun a b => ⟨T.mul a b, h.2.1 a a.2 b b.2⟩⟩
  letI : One (T.Carrier h) := ⟨⟨0, h.1⟩⟩
  letI : Inv (T.Carrier h) := ⟨fun a => ⟨T.inv a, h.2.2.1 a a.2⟩⟩
  Group.ofLeftAxioms (fun a b c => Subtype.ext (h.2.2.2.1 a a.2 b b.2 c c.2))
    (fun a => Subtype.ext (h.2.2.2.2 a a.2).1) (fun a => Subtype.ext (h.2.2.2.2 a a.2).2)

/-- Values in the table are values in its group. -/
theorem value_eq {n : ℕ} (h : T.IsGroupTable) (f : Fin n → Fin n → T.Carrier h)
    (hf : ∀ j k, (f j k : ℕ) = T.image n j k) {w : List Letter} (hw : ValidWord n w) :
    letI := group h
    T.value n w = ((wordValue f w : T.Carrier h) : ℕ) := by
  let := group h
  induction w with
  | nil => rfl
  | cons l w ih =>
    obtain ⟨h1, h2⟩ := hw l (List.mem_cons_self ..)
    have e : ∀ g : T.Carrier h, readAt f l.1 l.2.1 = g → (g : ℕ) = T.image n l.1 l.2.1 := by
      rintro g rfl
      rw [readAt, dif_pos ⟨h2, h1.trans h2⟩, hf]
    show T.mul _ (T.value n w) = T.mul (letterValue f l : T.Carrier h) _
    rw [ih fun x hx => hw x (List.mem_cons_of_mem _ hx)]
    refine congrArg₂ T.mul ?_ rfl
    simp only [letterValue]
    split_ifs
    · show _ = T.inv _
      rw [e _ rfl]
    · rw [e _ rfl]

/-- **Soundness.**  Separating tables show that the values lie in different orbits. -/
theorem Separates.sound {n : ℕ} {w w' : List Letter} (h : T.Separates (n + 1) w w')
    (hw : ValidWord (n + 1) w) (hw' : ValidWord (n + 1) w')
    {π : Equiv.Perm (ConfigClass (stdPoints (n + 1)))}
    (hπ : π ∈ moveGroup (onCircle_stdPoints (n + 1))) :
    π (wordValue (gen (stdPoints (n + 1))) w) ≠ wordValue (gen (stdPoints (n + 1))) w' := by
  obtain ⟨hG, hgen, hret, horb, hin, hout⟩ := h
  let := group hG
  let f : Fin (n + 1) → Fin (n + 1) → T.Carrier hG :=
    fun j k => ⟨T.image (n + 1) j k, hgen.1 j j.2 k k.2⟩
  have hval := fun {v} hv => value_eq hG f (fun j k => rfl) (w := v) hv
  have hcomm : ∀ m i, i < m → ∀ g ∈ Subgroup.closure (f m '' Iio m),
      Commute (f m i) (g * f m i * g⁻¹) := fun m i hi g hg => by
    obtain ⟨h0, hrow⟩ := hgen.2.1 m m.2
    have hmem : (g : ℕ) ∈ T.row m := by
      induction hg using Subgroup.closure_induction_right with
      | one => exact h0
      | mul_right x hx y hy ih =>
        obtain ⟨a, ha, rfl⟩ := hy
        exact ((hrow x ih).2 a ha).1
      | mul_inv_cancel x hx y hy ih =>
        obtain ⟨a, ha, rfl⟩ := hy
        exact ((hrow x ih).2 a ha).2.1
    show f m i * (g * f m i * g⁻¹) = g * f m i * g⁻¹ * f m i
    exact Subtype.ext (((hrow g hmem).2 i hi).2.2 :)
  obtain ⟨φ, hφ⟩ := exists_hom_of_conjWord (f := f) hcomm fun j k m l hk hj hl =>
    Subtype.ext ((hgen.2.2 m m.2 j hj k hk l hl).trans
      (hval (conjWord_spec hk hj hl).1.validWord))
  -- the images of the retractions
  let e : Fin (n + 1) → T.Carrier hG →* T.Carrier hG := fun i =>
    MonoidHom.mk' (fun a => ⟨T.retr i a, ((hret i i.2).1 a a.2).1⟩)
      fun a b => Subtype.ext (((hret i i.2).1 a a.2).2 b b.2)
  have he : ∀ i x, φ (radialRetract (onCircle_stdPoints (n + 1)) i x) = e i (φ x) := fun i => by
    refine DFunLike.congr_fun (f := φ.comp (radialRetract (onCircle_stdPoints (n + 1)) i))
      (g := (e i).comp φ) (MonoidHom.eq_of_eqOn_dense
        (closure_gens_eq_top (onCircle_stdPoints (n + 1))) ?_)
    rintro _ ⟨j, k, hkj, rfl⟩
    simp only [MonoidHom.comp_apply, radialRetract]
    have hek := (hret i i.2).2 j j.2 k hkj
    by_cases hi : i = j ∨ i = k
    · rw [retract_gen_eq_one (onCircle_stdPoints _) hkj.ne' hi, map_one, hφ _ _ hkj]
      exact Subtype.ext (by
        show (0 : ℕ) = T.retr i (T.image (n + 1) j k)
        rw [hek, if_pos (hi.imp (congrArg Fin.val) (congrArg Fin.val))])
    · push Not at hi
      rw [retract_gen (onCircle_stdPoints _) hkj.ne' hi.1 hi.2, hφ _ _ hkj]
      exact Subtype.ext (by
        show T.image (n + 1) j k = T.retr i (T.image (n + 1) j k)
        rw [hek, if_neg (by push Not; exact ⟨Fin.val_ne_of_ne hi.1, Fin.val_ne_of_ne hi.2⟩)])
  have hmove : ∀ σ ∈ moveSet (onCircle_stdPoints (n + 1)), ∀ x,
      (φ x : ℕ) ∈ T.orbit → (φ (σ x) : ℕ) ∈ T.orbit := by
    intro σ hσ x hx
    rcases hσ with ⟨g, hg⟩ | ⟨i, y, hy, rfl⟩
    · rw [hg, map_mul, map_mul, map_inv]
      exact ((horb _ hx).2 _ (φ g).2).1
    · have hy0 : T.retr i (φ y) = 0 := by
        have h1 := he i y
        rw [hy, map_one] at h1
        exact (congrArg Subtype.val h1).symm
      rw [partialConj_apply, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, he]
      exact ((horb _ hx).2 _ (φ y).2).2 i i.2 hy0
  have hall : ∀ x, (φ x : ℕ) ∈ T.orbit → (φ (π x) : ℕ) ∈ T.orbit := by
    induction hπ using Subgroup.closure_induction'' with
    | mem σ hσ => exact hmove σ hσ
    | inv_mem σ hσ => exact hmove _ (inv_mem_moveSet _ hσ)
    | one => exact fun x hx => hx
    | mul σ ρ _ _ h1 h2 => exact fun x hx => h1 _ (h2 x hx)
  have hφw : ∀ {v}, ValidWord (n + 1) v →
      (φ (wordValue (gen (stdPoints (n + 1))) v) : ℕ) = T.value (n + 1) v := fun {v} hv => by
    rw [hval hv, map_wordValue]
    refine congrArg Subtype.val (wordValue_congr _ fun j k ⟨r, hr⟩ => ?_)
    exact hφ j k (hv _ hr).1
  intro hπw
  exact hout (hφw hw' ▸ hπw ▸ hall _ ((hφw hw).symm ▸ hin))

end Table

/-- A tabulated function. -/
theorem getD_map_range {α : Type*} (g : ℕ → α) {N x : ℕ} (hx : x < N) (d : α) :
    ((List.range N).map g).getD x d = g x := by
  rw [List.getD_eq_getElem _ _ (by simpa), List.getElem_map, List.getElem_range]

/-- **Completeness.**  Values in different orbits are separated by tables. -/
theorem exists_table_separates {n : ℕ} {w w' : List Letter} (hw : ValidWord (n + 1) w)
    (hw' : ValidWord (n + 1) w')
    (h : ∀ π ∈ moveGroup (onCircle_stdPoints (n + 1)),
      π (wordValue (gen (stdPoints (n + 1))) w) ≠ wordValue (gen (stdPoints (n + 1))) w') :
    ∃ T : Table, T.Separates (n + 1) w w' := by
  classical
  set hp := onCircle_stdPoints (n + 1)
  set p := stdPoints (n + 1)
  obtain ⟨M, hn, hf, hM, hsep⟩ := exists_separating_congruence hp h
  let Q := ConfigClass p ⧸ M
  have : Fintype Q := Fintype.ofFinite Q
  set φ : ConfigClass p →* Q := QuotientGroup.mk' M
  have hsurj : Surjective φ := QuotientGroup.mk'_surjective M
  set q := Fintype.card Q with hq
  have hqpos : 0 < q := Fintype.card_pos
  let e : Q ≃ Fin q :=
    (Fintype.equivFin Q).trans (Equiv.swap (Fintype.equivFin Q 1) ⟨0, hqpos⟩)
  let ν : Q → ℕ := fun x => e x
  have hν1 : ν 1 = 0 := by simp [ν, e]
  have hνlt : ∀ x, ν x < q := fun x => (e x).2
  have hνinj : Injective ν := Fin.val_injective.comp e.injective
  let inQ : ℕ → Q := fun a => if h : a < q then e.symm ⟨a, h⟩ else 1
  have hνin : ∀ x, inQ (ν x) = x := fun x => by simp [inQ, ν, hνlt]
  have hinν : ∀ a < q, ν (inQ a) = a := fun a ha => by simp [inQ, ν, ha]
  let ev : ℕ → Q := fun x => φ (if hx : x / (n + 1) < n + 1 ∧ x % (n + 1) < n + 1
    then gen p ⟨x / (n + 1), hx.1⟩ ⟨x % (n + 1), hx.2⟩ else 1)
  let ret : ℕ → Q →* Q := fun i => if hi : i < n + 1
    then QuotientGroup.map M M (radialRetract hp ⟨i, hi⟩) (hM _) else 1
  let rowsOf : ℕ → List ℕ := fun m => if hm : m < n + 1
    then (Finset.univ.filter fun x => x ∈ Subgroup.closure
      ((fun i : Fin (n + 1) => φ (gen p ⟨m, hm⟩ i)) '' Iio ⟨m, hm⟩)).toList.map ν else []
  let orb : List ℕ := (Finset.univ.filter fun x => ∃ π ∈ moveGroup hp,
    φ (π (wordValue (gen p) w)) = x).toList.map ν
  let T : Table := ((q, (List.range (q * q)).map fun x => ν (inQ (x / q) * inQ (x % q)),
      (List.range q).map fun x => ν (inQ x)⁻¹),
    (List.range ((n + 1) * (n + 1))).map fun x => ν (ev x),
    (List.range (n + 1)).map rowsOf,
    (List.range (n + 1)).map fun i => (List.range q).map fun x => ν (ret i (inQ x)), orb)
  have hmul : ∀ x y, T.mul (ν x) (ν y) = ν (x * y) := fun x y => by
    show ((List.range (q * q)).map _).getD (ν x * q + ν y) 0 = _
    rw [getD_map_range _ (by nlinarith [hνlt x, hνlt y]),
      show (ν x * q + ν y) / q = ν x by
        rw [mul_comm, Nat.mul_add_div hqpos, Nat.div_eq_of_lt (hνlt y), add_zero],
      show (ν x * q + ν y) % q = ν y by
        rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (hνlt y)], hνin, hνin]
  have hinv : ∀ x, T.inv (ν x) = ν x⁻¹ := fun x => by
    show ((List.range q).map _).getD (ν x) 0 = _
    rw [getD_map_range _ (hνlt x), hνin]
  have himg : ∀ j k : Fin (n + 1), T.image (n + 1) j k = ν (φ (gen p j k)) := fun j k => by
    show ((List.range _).map _).getD ((j : ℕ) * (n + 1) + k) 0 = _
    have e1 : ((j : ℕ) * (n + 1) + k) / (n + 1) = j := by
      rw [mul_comm, Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt k.2, add_zero]
    have e2 : ((j : ℕ) * (n + 1) + k) % (n + 1) = k := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt k.2]
    rw [getD_map_range _ (by nlinarith [j.2, k.2])]
    simp only [ev, e1, e2, j.2, k.2, and_self, dif_pos, Fin.eta]
  have hretr : ∀ (i : Fin (n + 1)) x,
      T.retr i (ν (φ x)) = ν (φ (radialRetract hp i x)) := fun i x => by
    show (((List.range (n + 1)).map _).getD (i : ℕ) []).getD (ν (φ x)) 0 = _
    rw [getD_map_range _ i.2, getD_map_range _ (hνlt _), hνin]
    simp only [ret, i.2, dif_pos, Fin.eta]
    rfl
  have hwv : ∀ v, ValidWord (n + 1) v → T.value (n + 1) v = ν (φ (wordValue (gen p) v)) := by
    intro v hv
    induction v with
    | nil => simp [Table.value, wordValue, hν1]
    | cons l v ih =>
      obtain ⟨h1, h2⟩ := hv l (List.mem_cons_self ..)
      show T.mul (if l.2.2 then T.inv (T.image (n + 1) l.1 l.2.1)
        else T.image (n + 1) l.1 l.2.1) (T.value (n + 1) v) = _
      have hl : T.image (n + 1) l.1 l.2.1 = ν (φ (gen p ⟨l.1, h2⟩ ⟨l.2.1, h1.trans h2⟩)) :=
        himg ⟨l.1, h2⟩ ⟨l.2.1, h1.trans h2⟩
      rw [ih fun x hx => hv x (List.mem_cons_of_mem _ hx), hl, hinv,
        show wordValue (gen p) (l :: v) = letterValue (gen p) l * wordValue (gen p) v from rfl,
        map_mul, ← hmul]
      simp only [letterValue, readAt, h2, h1.trans h2, and_self, dif_pos]
      split_ifs <;> simp only [map_inv]
  have horbmem : ∀ a, a ∈ T.orbit ↔ ∃ π ∈ moveGroup hp, ν (φ (π (wordValue (gen p) w))) = a :=
    fun a => by
      show a ∈ orb ↔ _
      simp only [orb, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨x, ⟨π, hπ, hx⟩, e⟩ => ⟨π, hπ, by rw [hx, e]⟩,
        fun ⟨π, hπ, e⟩ => ⟨_, ⟨π, hπ, rfl⟩, e⟩⟩
  have hrow : ∀ (m : Fin (n + 1)) a, a ∈ T.row m ↔
      ∃ x ∈ Subgroup.closure ((fun i => φ (gen p m i)) '' Iio m), ν x = a := fun m a => by
    show a ∈ ((List.range (n + 1)).map rowsOf).getD (m : ℕ) [] ↔ _
    rw [getD_map_range _ m.2]
    simp [rowsOf, Nat.le_of_lt_succ m.2]
  refine ⟨T, ⟨hqpos, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb
    rw [← hinν a ha, ← hinν b hb, hmul]
    exact hνlt _
  · intro a ha
    rw [← hinν a ha, hinv]
    exact hνlt _
  · intro a ha b hb c hc
    rw [← hinν a ha, ← hinν b hb, ← hinν c hc, hmul, hmul, hmul, hmul, mul_assoc]
  · intro a ha
    rw [← hinν a ha, hinv, ← hν1, hmul, hmul, one_mul, inv_mul_cancel]
    exact ⟨rfl, rfl⟩
  · intro j hj k hk
    rw [himg ⟨j, hj⟩ ⟨k, hk⟩]
    exact hνlt _
  · intro m hm
    refine ⟨(hrow ⟨m, hm⟩ 0).2 ⟨1, one_mem _, hν1⟩, fun r hr => ?_⟩
    obtain ⟨x, hx, rfl⟩ := (hrow ⟨m, hm⟩ r).1 hr
    refine ⟨hνlt _, fun i hi => ?_⟩
    have hmem : φ (gen p ⟨m, hm⟩ ⟨i, hi.trans hm⟩) ∈
        Subgroup.closure ((fun i => φ (gen p ⟨m, hm⟩ i)) '' Iio ⟨m, hm⟩) :=
      Subgroup.subset_closure ⟨_, hi, rfl⟩
    have hc := ((hasRelations_gen hp).map φ).commute ⟨m, hm⟩ ⟨i, hi.trans hm⟩ hi x hx
    rw [himg ⟨m, hm⟩ ⟨i, hi.trans hm⟩]
    simp only [hinv, hmul]
    exact ⟨(hrow ⟨m, hm⟩ _).2 ⟨_, mul_mem hx hmem, rfl⟩,
      (hrow ⟨m, hm⟩ _).2 ⟨_, mul_mem hx (inv_mem hmem), rfl⟩, congrArg ν hc⟩
  · intro m hm j hj k hk l hl
    obtain ⟨hin, hrel⟩ := conjWord_spec (j := (⟨j, hj.trans hm⟩ : Fin (n + 1)))
      (k := ⟨k, hk.trans (hj.trans hm)⟩) (m := ⟨m, hm⟩) (l := ⟨l, hl.trans hm⟩) hk hj hl
    rw [himg ⟨j, hj.trans hm⟩ ⟨k, hk.trans (hj.trans hm)⟩, himg ⟨m, hm⟩ ⟨l, hl.trans hm⟩,
      hwv _ hin.validWord, ← hrel]
    simp only [hinv, hmul, map_mul, map_inv]
    rfl
  · intro i hi
    refine ⟨fun a ha => ?_, fun j hj k hk => ?_⟩
    · obtain ⟨x, hx⟩ := hsurj (inQ a)
      rw [← hinν a ha, ← hx, hretr ⟨i, hi⟩]
      refine ⟨hνlt _, fun b hb => ?_⟩
      obtain ⟨y, hy⟩ := hsurj (inQ b)
      rw [← hinν b hb, ← hy, hmul, ← map_mul, hretr ⟨i, hi⟩, hretr ⟨i, hi⟩, hmul, map_mul, map_mul]
    · rw [himg ⟨j, hj⟩ ⟨k, hk.trans hj⟩, hretr ⟨i, hi⟩]
      have hne : (⟨j, hj⟩ : Fin (n + 1)) ≠ ⟨k, hk.trans hj⟩ := fun e => hk.ne' (congrArg Fin.val e)
      split_ifs with hc
      · rw [radialRetract, retract_gen_eq_one hp hne (hc.imp Fin.ext Fin.ext), map_one, hν1]
      · push Not at hc
        rw [radialRetract, retract_gen hp hne (Fin.ne_of_val_ne hc.1) (Fin.ne_of_val_ne hc.2)]
  · intro a ha
    obtain ⟨π, hπ, rfl⟩ := (horbmem a).1 ha
    refine ⟨hνlt _, fun g hg => ?_⟩
    obtain ⟨y, hy⟩ := hsurj (inQ g)
    rw [← hinν g hg, ← hy]
    refine ⟨(horbmem _).2 ⟨(MulAut.conj y).toEquiv * π,
      mul_mem (Subgroup.subset_closure (Or.inl ⟨y, fun z => MulAut.conj_apply _ z⟩)) hπ, ?_⟩,
      fun i hi h0 => ?_⟩
    · simp only [hinv, hmul, Equiv.Perm.mul_apply, MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv,
        MulAut.conj_apply, map_mul, map_inv]
    · rw [hretr ⟨i, hi⟩, ← hν1] at h0
      have hy' : radialRetract hp ⟨i, hi⟩ (y * (radialRetract hp ⟨i, hi⟩ y)⁻¹) = 1 := by
        rw [map_mul, map_inv, radialRetract, retract_retract, mul_inv_cancel]
      refine (horbmem _).2 ⟨partialConj hp ⟨i, hi⟩ _ hy' * π,
        mul_mem (Subgroup.subset_closure (Or.inr ⟨_, _, hy', rfl⟩)) hπ, ?_⟩
      simp only [hretr ⟨i, hi⟩, hinv, hmul, Equiv.Perm.mul_apply, partialConj_apply, map_mul,
        map_inv, hνinj h0, inv_one, mul_one, mul_inv_rev, one_mul]
  · rw [hwv w hw]
    exact (horbmem _).2 ⟨1, one_mem _, rfl⟩
  · rw [hwv w' hw', horbmem]
    rintro ⟨π, hπ, e⟩
    exact hsep π hπ (QuotientGroup.eq.1 (hνinj e).symm)

end LinkHomotopy

end
