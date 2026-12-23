/-
Bridge between the two descriptions of sign assignments on the toroidal grid: the predicate
`Grid.IsSignAssignment` of `Canon/Topology/Knot/Grid/SignAssignment.lean` and the structure
`Grid.SignAssignment` of `Canon/Grid/SignAssignment.lean`.
-/
import Canon.Topology.Knot.Grid.SignAssignment
import Canon.Lemmas.Grid.LegacyRect
import Canon.Lemmas.Grid.Juxt
import Canon.Lemmas.Grid.Gauge
import Canon.Lemmas.Grid.SpinSign

/-!
# Sign assignments on the toroidal grid: the two descriptions agree

The predicate `Grid.IsSignAssignment` is about functions on the empty rectangles taken with their
two generators, and asks for the rules (V) and (H) on the annuli that are one column or one row
of the grid. The structure `Grid.SignAssignment` is about functions on `Grid.EmptyRectB`, and
asks for these rules on the annuli between any two different circles. A juxtaposition of two
empty rectangles that is an annulus is one column or one row, so the two descriptions agree
(`Grid.Legacy.isSignAssignment_iff`). Existence and uniqueness up to gauge follow for the
predicate (`Grid.Legacy.exists_isSignAssignment`, `Grid.Legacy.IsSignAssignment.exists_gauge`).
-/

namespace Grid

namespace Legacy

variable {n : ℕ}

/-- Every empty rectangle of `Canon/Grid/Rect.lean` comes from an empty rectangle between two
generators. -/
theorem exists_toEmptyRectB_eq (r : EmptyRectB n) :
    ∃ (x y : Equiv.Perm (Fin n)) (a : EmptyRect x y), toEmptyRectB a = r :=
  ⟨r.src, r.tgt, ofEmptyRectB r, rfl⟩

/-- Two empty rectangles, taken with their generators, that give the same empty rectangle of
`Canon/Grid/Rect.lean` are equal. -/
theorem sigma_toEmptyRectB_injective :
    Function.Injective fun a : Σ x y : Equiv.Perm (Fin n), EmptyRect x y => toEmptyRectB a.2.2 := by
  rintro ⟨x, y, a⟩ ⟨x', y', a'⟩ h
  have hx : x = x' := congrArg EmptyRectB.src h
  have hy : y = y' := congrArg EmptyRectB.tgt h
  subst hx hy
  have hr : toRectB a.1 = toRectB a'.1 := congrArg EmptyRectB.rect h
  have ha : a = a' := Subtype.ext (by rw [← ofRectB_toRectB a.1, hr, ofRectB_toRectB])
  rw [ha]

/-- The two-chain of a composite of two empty rectangles is the 2-chain of the juxtaposition of
the corresponding empty rectangles of `Canon/Grid/Rect.lean`. -/
theorem juxt_toEmptyRectB {x y z : Equiv.Perm (Fin n)} (a₁ : EmptyRect x y) (a₂ : EmptyRect y z)
    (q : Fin n × Fin n) :
    juxt (toEmptyRectB a₁) (toEmptyRectB a₂) q = (compositeChain a₁ a₂ q : ℤ) := by
  unfold juxt compositeChain
  rw [Pi.add_apply, toEmptyRectB_rect, toEmptyRectB_rect, chain_toRectB, chain_toRectB]
  push_cast
  rfl

/-- On a grid that has an empty rectangle there are at least two vertical circles. -/
theorem two_le_of_emptyRect {x y : Equiv.Perm (Fin n)} (a : EmptyRect x y) : 2 ≤ n := by
  by_contra h
  exact (isEmpty_emptyRect_of_lt_two (not_le.1 h)).false (toEmptyRectB a)

/-- A juxtaposition of two empty rectangles that returns to its initial state is one column or
one row of the grid. If the two rectangles have the same left side, it is the column to the right
of that side; otherwise it is the row above the lower side of the first rectangle. -/
theorem juxt_of_loop {r₁ r₂ : EmptyRectB n} (h : r₁.tgt = r₂.src) (hz : r₂.tgt = r₁.src) :
    (r₂.rect.left = r₁.rect.left ∧
        ∀ q : Fin n × Fin n, juxt r₁ r₂ q = if q.1 = r₁.rect.left then 1 else 0) ∨
      (r₂.rect.left ≠ r₁.rect.left ∧
        ∀ q : Fin n × Fin n, juxt r₁ r₂ q = if q.2 = r₁.rect.bottom then 1 else 0) := by
  have hn : 2 ≤ n := by
    by_contra hlt
    exact (isEmpty_emptyRect_of_lt_two (not_le.1 hlt)).false r₁
  rcases eq_colPair_or_eq_rowPair hn (q := (r₁, r₂)) h hz with hq | hq
  · have h1 : r₁ = (colPair hn r₁.src r₁.rect.left).1 := congrArg Prod.fst hq
    have h2 : r₂ = (colPair hn r₁.src r₁.rect.left).2 := congrArg Prod.snd hq
    have hl : r₂.rect.left = (colPair hn r₁.src r₁.rect.left).2.rect.left :=
      congrArg (fun r : EmptyRectB n => r.rect.left) h2
    refine Or.inl ⟨hl, fun q => ?_⟩
    have hc := congrFun (juxt_colPair hn r₁.src r₁.rect.left) q
    rw [← h1, ← h2, vAnnulus_finRotate_apply hn] at hc
    exact hc
  · have h1 : r₁ = (rowPair hn r₁.src r₁.rect.bottom).1 := congrArg Prod.fst hq
    have h2 : r₂ = (rowPair hn r₁.src r₁.rect.bottom).2 := congrArg Prod.snd hq
    refine Or.inr ⟨fun hl => ?_, fun q => ?_⟩
    · have h1' : r₁.rect.left = (rowPair hn r₁.src r₁.rect.bottom).1.rect.left :=
        congrArg (fun r : EmptyRectB n => r.rect.left) h1
      have h2' : r₂.rect.left = (rowPair hn r₁.src r₁.rect.bottom).2.rect.left :=
        congrArg (fun r : EmptyRectB n => r.rect.left) h2
      exact symm_ne_symm_finRotate hn r₁.src r₁.rect.bottom (h1'.symm.trans (hl.symm.trans h2'))
    · have hc := congrFun (juxt_rowPair hn r₁.src r₁.rect.bottom) q
      rw [← h1, ← h2, hAnnulus_finRotate_apply hn] at hc
      exact hc

/-- If the juxtaposition of two empty rectangles is a vertical annulus, the second rectangle
ends where the first one starts, and the annulus is the column to the right of the left side of
the first rectangle. -/
theorem of_juxt_eq_vAnnulus {r₁ r₂ : EmptyRectB n} (h : r₁.tgt = r₂.src) {a b : Fin n}
    (hj : juxt r₁ r₂ = vAnnulus a b) :
    r₂.tgt = r₁.src ∧ ∀ q : Fin n × Fin n, juxt r₁ r₂ q = if q.1 = r₁.rect.left then 1 else 0 := by
  obtain ⟨hl, hr⟩ := cols_of_juxt_eq_vAnnulus h hj
  have hz : r₂.tgt = r₁.src := by
    rw [r₂.tgt_eq, ← h, r₁.tgt_eq, hl, hr, mul_assoc, Equiv.swap_mul_self, mul_one]
  rcases juxt_of_loop h hz with ⟨-, hc⟩ | ⟨hne, -⟩
  · exact ⟨hz, hc⟩
  · exact absurd hl hne

/-- If the juxtaposition of two empty rectangles is a horizontal annulus, the second rectangle
ends where the first one starts, and the annulus is the row above the lower side of the first
rectangle. -/
theorem of_juxt_eq_hAnnulus {r₁ r₂ : EmptyRectB n} (h : r₁.tgt = r₂.src) {c d : Fin n}
    (hj : juxt r₁ r₂ = hAnnulus c d) :
    r₂.tgt = r₁.src ∧
      ∀ q : Fin n × Fin n, juxt r₁ r₂ q = if q.2 = r₁.rect.bottom then 1 else 0 := by
  obtain ⟨hl, hr⟩ := cols_of_juxt_eq_hAnnulus hj
  have hz : r₂.tgt = r₁.src := by
    rw [r₂.tgt_eq, ← h, r₁.tgt_eq, hl, hr, mul_assoc, Equiv.swap_comm r₁.rect.right,
      Equiv.swap_mul_self, mul_one]
  rcases juxt_of_loop h hz with ⟨hl', -⟩ | ⟨-, hc⟩
  · exact absurd (hl'.symm.trans hl) r₁.rect.left_ne_right
  · exact ⟨hz, hc⟩

/-- The two-chain of a composite of two empty rectangles that leads from a generator back to
itself is one column or one row of the grid: the column to the right of the common left side of
the two rectangles when they have the same left side, the row above the lower side of the first
rectangle otherwise. -/
theorem compositeChain_of_loop {x y : Equiv.Perm (Fin n)} (a₁ : EmptyRect x y)
    (a₂ : EmptyRect y x) :
    (a₂.1.left = a₁.1.left ∧
        ∀ q : Fin n × Fin n, compositeChain a₁ a₂ q = if q.1 = a₁.1.left then 1 else 0) ∨
      (a₂.1.left ≠ a₁.1.left ∧
        ∀ q : Fin n × Fin n, compositeChain a₁ a₂ q = if q.2 = a₁.1.bottom then 1 else 0) := by
  have key : ∀ (q : Fin n × Fin n) (m : ℕ),
      juxt (toEmptyRectB a₁) (toEmptyRectB a₂) q = (m : ℤ) → compositeChain a₁ a₂ q = m := by
    intro q m hq
    rw [juxt_toEmptyRectB] at hq
    exact_mod_cast hq
  rcases juxt_of_loop (r₁ := toEmptyRectB a₁) (r₂ := toEmptyRectB a₂) rfl rfl with
    ⟨hl, hc⟩ | ⟨hl, hc⟩
  · refine Or.inl ⟨hl, fun q => key q _ ?_⟩
    rw [hc q]
    push_cast
    rfl
  · refine Or.inr ⟨hl, fun q => key q _ ?_⟩
    rw [hc q]
    push_cast
    rfl

/-- Two empty rectangles of `Canon/Grid/Rect.lean`, the second leading from the final state of
the first back to its initial state, come from a composite of two empty rectangles between
generators with the same two-chain. -/
theorem exists_compositeChain_eq_juxt (r₁ r₂ : EmptyRectB n) (h : r₁.tgt = r₂.src)
    (hz : r₂.tgt = r₁.src) :
    ∃ (a₁ : EmptyRect r₁.src r₁.tgt) (a₂ : EmptyRect r₁.tgt r₁.src),
      ∀ q : Fin n × Fin n, (compositeChain a₁ a₂ q : ℤ) = juxt r₁ r₂ q :=
  ⟨ofEmptyRectB r₁, (emptyRectEquiv _ _).symm ⟨r₂, h.symm, hz⟩, fun q =>
    (juxt_toEmptyRectB (ofEmptyRectB r₁) ((emptyRectEquiv _ _).symm ⟨r₂, h.symm, hz⟩) q).symm⟩

/-- On a grid with at least two vertical circles, every column is a vertical annulus from every
generator: the column to the right of the vertical circle `c` is the two-chain of a composite of
two empty rectangles that leads from the generator `x` back to `x`. -/
theorem exists_compositeChain_eq_column (hn : 2 ≤ n) (x : Equiv.Perm (Fin n)) (c : Fin n) :
    ∃ (y : Equiv.Perm (Fin n)) (a₁ : EmptyRect x y) (a₂ : EmptyRect y x),
      ∀ q : Fin n × Fin n, compositeChain a₁ a₂ q = if q.1 = c then 1 else 0 := by
  obtain ⟨a₁, a₂, ha⟩ := exists_compositeChain_eq_juxt (colPair hn x c).1 (colPair hn x c).2 rfl
    (colPair_snd_tgt hn x c)
  refine ⟨(colPair hn x c).1.tgt, a₁, a₂, fun q => ?_⟩
  have hq : ((compositeChain a₁ a₂ q : ℕ) : ℤ) = ((if q.1 = c then 1 else 0 : ℕ) : ℤ) := by
    rw [ha q, juxt_colPair hn x c, vAnnulus_finRotate_apply hn]
    push_cast
    rfl
  exact_mod_cast hq

/-- On a grid with at least two horizontal circles, every row is a horizontal annulus from every
generator: the row above the horizontal circle `c` is the two-chain of a composite of two empty
rectangles that leads from the generator `x` back to `x`. -/
theorem exists_compositeChain_eq_row (hn : 2 ≤ n) (x : Equiv.Perm (Fin n)) (c : Fin n) :
    ∃ (y : Equiv.Perm (Fin n)) (a₁ : EmptyRect x y) (a₂ : EmptyRect y x),
      ∀ q : Fin n × Fin n, compositeChain a₁ a₂ q = if q.2 = c then 1 else 0 := by
  obtain ⟨a₁, a₂, ha⟩ := exists_compositeChain_eq_juxt (rowPair hn x c).1 (rowPair hn x c).2 rfl
    (rowPair_snd_tgt hn x c)
  refine ⟨(rowPair hn x c).1.tgt, a₁, a₂, fun q => ?_⟩
  have hq : ((compositeChain a₁ a₂ q : ℕ) : ℤ) = ((if q.2 = c then 1 else 0 : ℕ) : ℤ) := by
    rw [ha q, juxt_rowPair hn x c, hAnnulus_finRotate_apply hn]
    push_cast
    rfl
  exact_mod_cast hq

/-- **The two descriptions of sign assignments agree.** A function on the empty rectangles taken
with their generators is a sign assignment in the sense of `Grid.IsSignAssignment` exactly when
it is the sign function of a `Grid.SignAssignment`, read through the correspondence of empty
rectangles `Grid.Legacy.toEmptyRectB`. -/
theorem isSignAssignment_iff (S : (Σ x y : Equiv.Perm (Fin n), EmptyRect x y) → ℤˣ) :
    IsSignAssignment S ↔ ∃ T : SignAssignment n,
      ∀ (x y : Equiv.Perm (Fin n)) (a : EmptyRect x y), S ⟨x, y, a⟩ = T.sign (toEmptyRectB a) := by
  constructor
  · intro hS
    refine ⟨⟨fun r => S ⟨r.src, r.tgt, ofEmptyRectB r⟩, ?_, ?_, ?_⟩, fun x y a => rfl⟩
    · intro r₁ r₂ r₁' r₂' h h' hs ht hj hnd
      obtain ⟨x, y, a₁, rfl⟩ := exists_toEmptyRectB_eq r₁
      obtain ⟨y₂, z, a₂, rfl⟩ := exists_toEmptyRectB_eq r₂
      obtain ⟨x', y', a₁', rfl⟩ := exists_toEmptyRectB_eq r₁'
      obtain ⟨y₂', z', a₂', rfl⟩ := exists_toEmptyRectB_eq r₂'
      change y = y₂ at h
      change y' = y₂' at h'
      change x = x' at hs
      change z = z' at ht
      subst h h' hs ht
      refine hS.sq x y y' z a₁ a₂ a₁' a₂' ?_ fun q => ?_
      · exact List.Nodup.of_map
          (fun a : Σ x y : Equiv.Perm (Fin n), EmptyRect x y => toEmptyRectB a.2.2) hnd
      · have hq := congrFun hj q
        rw [juxt_toEmptyRectB, juxt_toEmptyRectB] at hq
        exact_mod_cast hq
    · rintro r₁ r₂ h ⟨a, b, -, hj⟩
      obtain ⟨hz, hc⟩ := of_juxt_eq_vAnnulus h hj
      obtain ⟨x, y, a₁, rfl⟩ := exists_toEmptyRectB_eq r₁
      obtain ⟨y₂, z, a₂, rfl⟩ := exists_toEmptyRectB_eq r₂
      change y = y₂ at h
      change z = x at hz
      subst h hz
      refine hS.vertical z y a₁ a₂ a₁.1.left fun q => ?_
      have hq := hc q
      rw [juxt_toEmptyRectB] at hq
      have hq' : (compositeChain a₁ a₂ q : ℤ) = ((if q.1 = a₁.1.left then 1 else 0 : ℕ) : ℤ) := by
        rw [hq]
        push_cast
        rfl
      exact_mod_cast hq'
    · rintro r₁ r₂ h ⟨c, d, -, hj⟩
      obtain ⟨hz, hc⟩ := of_juxt_eq_hAnnulus h hj
      obtain ⟨x, y, a₁, rfl⟩ := exists_toEmptyRectB_eq r₁
      obtain ⟨y₂, z, a₂, rfl⟩ := exists_toEmptyRectB_eq r₂
      change y = y₂ at h
      change z = x at hz
      subst h hz
      refine hS.horizontal z y a₁ a₂ a₁.1.bottom fun q => ?_
      have hq := hc q
      rw [juxt_toEmptyRectB] at hq
      have hq' : (compositeChain a₁ a₂ q : ℤ) =
          ((if q.2 = a₁.1.bottom then 1 else 0 : ℕ) : ℤ) := by
        rw [hq]
        push_cast
        rfl
      exact_mod_cast hq'
  · rintro ⟨T, hT⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x y y' z a₁ a₂ a₁' a₂' hnd hq
      rw [hT, hT, hT, hT]
      refine T.sq _ _ _ _ rfl rfl rfl rfl (funext fun q => ?_) ?_
      · rw [juxt_toEmptyRectB, juxt_toEmptyRectB, hq q]
      · exact hnd.map sigma_toEmptyRectB_injective
    · intro x y a₁ a₂ c hq
      have hn := two_le_of_emptyRect a₁
      rw [hT, hT]
      refine T.vert _ _ rfl ⟨c, finRotate n c, (finRotate_ne_self hn).symm, funext fun q => ?_⟩
      rw [juxt_toEmptyRectB, hq q, vAnnulus_finRotate_apply hn]
      push_cast
      rfl
    · intro x y a₁ a₂ c hq
      have hn := two_le_of_emptyRect a₁
      rw [hT, hT]
      refine T.horiz _ _ rfl ⟨c, finRotate n c, (finRotate_ne_self hn).symm, funext fun q => ?_⟩
      rw [juxt_toEmptyRectB, hq q, hAnnulus_finRotate_apply hn]
      push_cast
      rfl

/-- **Existence of sign assignments**, for the predicate `Grid.IsSignAssignment`: on the toroidal
grid of every grid number there is a sign assignment. -/
theorem exists_isSignAssignment (n : ℕ) :
    ∃ S : (Σ x y : Equiv.Perm (Fin n), EmptyRect x y) → ℤˣ, IsSignAssignment S := by
  obtain ⟨T⟩ := nonempty_signAssignment n
  exact ⟨fun a => T.sign (toEmptyRectB a.2.2), (isSignAssignment_iff _).2 ⟨T, fun _ _ _ => rfl⟩⟩

/-- **Uniqueness of sign assignments up to gauge**, for the predicate `Grid.IsSignAssignment`:
two sign assignments `S₁`, `S₂` differ by a function `f` from the generators to the signs, in
the sense that `S₁ r = f x * f y * S₂ r` for every empty rectangle `r` from `x` to `y`. -/
theorem IsSignAssignment.exists_gauge {S₁ S₂ : (Σ x y : Equiv.Perm (Fin n), EmptyRect x y) → ℤˣ}
    (h₁ : IsSignAssignment S₁) (h₂ : IsSignAssignment S₂) :
    ∃ f : Equiv.Perm (Fin n) → ℤˣ, ∀ (x y : Equiv.Perm (Fin n)) (a : EmptyRect x y),
      S₁ ⟨x, y, a⟩ = f x * f y * S₂ ⟨x, y, a⟩ := by
  obtain ⟨T₁, hT₁⟩ := (isSignAssignment_iff S₁).1 h₁
  obtain ⟨T₂, hT₂⟩ := (isSignAssignment_iff S₂).1 h₂
  obtain ⟨f, hf⟩ := T₁.exists_gauge T₂
  exact ⟨f, fun x y a => by rw [hT₁, hT₂, hf]; rfl⟩

/-- **The rules (V) and (H) without two-chains.** For a sign assignment, if the empty rectangle
`a₂` leads back from the final generator of the empty rectangle `a₁` to its initial generator,
the product of the two signs is `-1` when the two rectangles have the same left side (they fill
a column) and `1` otherwise (they fill a row). -/
theorem IsSignAssignment.mul_of_loop {S : (Σ x y : Equiv.Perm (Fin n), EmptyRect x y) → ℤˣ}
    (hS : IsSignAssignment S) {x y : Equiv.Perm (Fin n)} (a₁ : EmptyRect x y)
    (a₂ : EmptyRect y x) :
    S ⟨x, y, a₁⟩ * S ⟨y, x, a₂⟩ = if a₂.1.left = a₁.1.left then -1 else 1 := by
  rcases compositeChain_of_loop a₁ a₂ with ⟨hl, hc⟩ | ⟨hl, hc⟩
  · rw [if_pos hl]
    exact hS.vertical x y a₁ a₂ a₁.1.left hc
  · rw [if_neg hl]
    exact hS.horizontal x y a₁ a₂ a₁.1.bottom hc

end Legacy

end Grid
