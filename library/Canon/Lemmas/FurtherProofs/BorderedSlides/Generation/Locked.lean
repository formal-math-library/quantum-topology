/-
Locked strands of diagrams on a pointed matched circle.
-/
import Canon.BorderedFloer.MatchedAlgebra
import Canon.Lemmas.FurtherProofs.BorderedSlides.Generation.LastBelow

/-!
# Locked strands

The strands of a diagram are moved one at a time from a pair to a free one.  Some of them can never
start: those on a set of occupied pairs that contain all points which these strands run over.  The
points under such locked strands are the covered points.  Undoing a crossing unlocks strands but
locks none, and since surgery on the matched circle leaves one circle, some covered point is
matched with a point above which nothing is covered.

## Main definitions and results

* `FurtherProofs.Generation.IsKept Z f D`: the strands on the pairs `D` are locked.
* `FurtherProofs.Generation.locked Z f`, `covered Z f`: the locked pairs and the covered points.
* `FurtherProofs.Generation.covered_subset`: undoing a crossing covers no point.
* `FurtherProofs.Generation.exists_isExit`: the exit.
-/

namespace FurtherProofs.Generation

open BorderedFloer Strand Finset PointedMatchedCircle

variable {k : ℕ} (Z : PointedMatchedCircle k)

/-- The pairs `D` are all occupied at the beginning, and the strands that start on them run over
points of these pairs only. -/
def IsKept (f : Strand (4 * k)) (D : Finset (Fin (2 * k))) : Prop :=
  D ⊆ f.source.image Z.matching ∧
    ∀ i j, f.1 i = some j → Z.matching i ∈ D → ∀ y, i < y → y ≤ j → Z.matching y ∈ D

open Classical in
/-- The pairs with locked strands, including the horizontal ones. -/
noncomputable def locked (f : Strand (4 * k)) : Finset (Fin (2 * k)) :=
  univ.filter fun a => ∃ D, IsKept Z f D ∧ a ∈ D

open Classical in
/-- The points that locked strands run over. -/
noncomputable def covered (f : Strand (4 * k)) : Finset (Fin (4 * k)) :=
  univ.filter fun y => ∃ i j, f.1 i = some j ∧ Z.matching i ∈ locked Z f ∧ i < y ∧ y ≤ j

variable {Z}

theorem mem_covered {f : Strand (4 * k)} {y : Fin (4 * k)} :
    y ∈ covered Z f ↔ ∃ i j, f.1 i = some j ∧ Z.matching i ∈ locked Z f ∧ i < y ∧ y ≤ j := by
  simp [covered]

/-- Kept pairs are locked. -/
theorem IsKept.subset_locked {f : Strand (4 * k)} {D : Finset (Fin (2 * k))} (h : IsKept Z f D) :
    D ⊆ locked Z f := fun a ha => by
  classical
  exact mem_filter.2 ⟨mem_univ a, D, h, ha⟩

variable (Z) in
/-- The locked pairs are kept. -/
theorem isKept_locked (f : Strand (4 * k)) : IsKept Z f (locked Z f) := by
  classical
  refine ⟨fun a ha => ?_, fun i j hij hi y hy hyj => ?_⟩
  · obtain ⟨-, D, hD, haD⟩ := mem_filter.1 ha
    exact hD.1 haD
  · obtain ⟨-, D, hD, hiD⟩ := mem_filter.1 hi
    exact hD.subset_locked (hD.2 i j hij hiD y hy hyj)

/-- Covered points are on locked pairs. -/
theorem matching_mem_locked {f : Strand (4 * k)} {y : Fin (4 * k)} (hy : y ∈ covered Z f) :
    Z.matching y ∈ locked Z f := by
  obtain ⟨i, j, hij, hi, h₁, h₂⟩ := mem_covered.1 hy
  exact (isKept_locked Z f).2 i j hij hi y h₁ h₂

/-- Which pairs are kept depends on the moving strands and the initial pairs only. -/
theorem isKept_congr {f g : Strand (4 * k)} (hm : f.moving = g.moving)
    (hs : f.source.image Z.matching = g.source.image Z.matching) (D : Finset (Fin (2 * k))) :
    IsKept Z f D ↔ IsKept Z g D := by
  have key : ∀ f g : Strand (4 * k), f.moving = g.moving →
      f.source.image Z.matching = g.source.image Z.matching → IsKept Z f D → IsKept Z g D := by
    intro f g hm hs h
    refine ⟨hs ▸ h.1, fun i j hij hi y hy hyj => h.2 i j ?_ hi y hy hyj⟩
    have : (i, j) ∈ g.moving := mem_moving.2 ⟨hij, (hy.trans_le hyj).ne⟩
    exact (mem_moving.1 (hm ▸ this)).1
  exact ⟨key f g hm hs, key g f hm.symm hs.symm⟩

/-- The covered points depend on the moving strands and the initial pairs only. -/
theorem covered_congr {f g : Strand (4 * k)} (hm : f.moving = g.moving)
    (hs : f.source.image Z.matching = g.source.image Z.matching) : covered Z f = covered Z g := by
  classical
  have hl : locked Z f = locked Z g := by simp only [locked, isKept_congr hm hs]
  ext y
  simp only [mem_covered, hl]
  have hmov : ∀ i j, i < j → (f.1 i = some j ↔ g.1 i = some j) := fun i j hij => by
    simpa [mem_moving, hij.ne] using congrArg (fun S => (i, j) ∈ S) hm
  refine exists_congr fun i => exists_congr fun j => ⟨fun ⟨a, b, c, d⟩ => ⟨?_, b, c, d⟩,
    fun ⟨a, b, c, d⟩ => ⟨?_, b, c, d⟩⟩
  · exact (hmov i j (c.trans_le d)).1 a
  · exact (hmov i j (c.trans_le d)).2 a

/-- A strand that ends on a kept pair starts on one. -/
theorem IsKept.mem_iff {f : Strand (4 * k)} (hf : Z.IsSection f) {D : Finset (Fin (2 * k))}
    (h : IsKept Z f D) {i j : Fin (4 * k)} (hij : f.1 i = some j) :
    Z.matching i ∈ D ↔ Z.matching j ∈ D := by
  classical
  have fwd : ∀ {i j}, f.1 i = some j → Z.matching i ∈ D → Z.matching j ∈ D := by
    intro i j hij hi
    rcases (f.le hij).eq_or_lt with rfl | hlt
    · exact hi
    · exact h.2 i j hij hi j hlt le_rfl
  refine ⟨fwd hij, fun hj => ?_⟩
  -- the ends of the strands on `D` fill `D`
  have hstart : ∀ a : D, ∃ i j, f.1 i = some j ∧ Z.matching i = a := fun a => by
    obtain ⟨i, hi, e⟩ := mem_image.1 (h.1 a.2)
    obtain ⟨j, hj⟩ := mem_source.1 hi
    exact ⟨i, j, hj, e⟩
  choose s t hst hs using hstart
  have hinj : Function.Injective fun a : D => (⟨Z.matching (t a), fwd (hst a) (by
      rw [hs]; exact a.2)⟩ : D) := fun a b e => by
    have e' : t a = t b := hf.2 (mem_target.2 ⟨_, hst a⟩) (mem_target.2 ⟨_, hst b⟩)
      (congrArg Subtype.val e)
    have e'' : s a = s b := f.inj (hst a) (e' ▸ hst b)
    exact Subtype.ext (by rw [← hs a, ← hs b, e''])
  obtain ⟨a, ha⟩ := (Finite.surjective_of_injective hinj) ⟨_, hj⟩
  have e : t a = j := hf.2 (mem_target.2 ⟨_, hst a⟩) (mem_target.2 ⟨_, hij⟩)
    (congrArg Subtype.val ha)
  have e' : s a = i := f.inj (hst a) (e ▸ hij)
  rw [← e', hs]
  exact a.2

section Smooth

variable {f h : Strand (4 * k)} {σ : Fin (4 * k) × Fin (4 * k)}

/-- The values after undoing an inversion. -/
theorem smooth_values (hσ : σ ∈ inversions f.value)
    (hf : (fun m => f.1 (Equiv.swap σ.1 σ.2 m)) = h.1) :
    ∃ m₁ m₂, f.1 σ.1 = some m₁ ∧ f.1 σ.2 = some m₂ ∧ h.1 σ.1 = some m₂ ∧ h.1 σ.2 = some m₁ ∧
      σ.1 < σ.2 ∧ σ.2 ≤ m₂ ∧ m₂ < m₁ ∧ ∀ m, m ≠ σ.1 → m ≠ σ.2 → h.1 m = f.1 m := by
  obtain ⟨m₂, m₁, e₁, e₂, hσ₁₂, hle, hm⟩ := exists_of_mem_inversions hσ
  refine ⟨m₁, m₂, e₁, e₂, ?_, ?_, hσ₁₂, hle, hm, fun m hm₁ hm₂ => ?_⟩
  · rw [← hf]; simpa using e₂
  · rw [← hf]; simpa using e₁
  · rw [← hf]
    simp only
    rw [Equiv.swap_apply_of_ne_of_ne hm₁ hm₂]

/-- Undoing an inversion keeps the two ends. -/
theorem source_target_eq (hσ : σ ∈ inversions f.value)
    (hf : (fun m => f.1 (Equiv.swap σ.1 σ.2 m)) = h.1) :
    h.source = f.source ∧ h.target = f.target := by
  have e : f.smooth σ hσ = h := Subtype.ext hf
  exact e ▸ smooth_source_target f hσ

/-- Undoing an inversion gives a section exactly from a section. -/
theorem isSection_iff (hσ : σ ∈ inversions f.value)
    (hf : (fun m => f.1 (Equiv.swap σ.1 σ.2 m)) = h.1) : Z.IsSection h ↔ Z.IsSection f := by
  rw [IsSection, IsSection, (source_target_eq hσ hf).1, (source_target_eq hσ hf).2]

/-- Undoing an inversion locks no strand. -/
theorem IsKept.of_smooth (hσ : σ ∈ inversions f.value)
    (hf : (fun m => f.1 (Equiv.swap σ.1 σ.2 m)) = h.1) {D : Finset (Fin (2 * k))}
    (hD : IsKept Z h D) : IsKept Z f D := by
  obtain ⟨m₁, m₂, f₁, f₂, h₁, h₂, hσ₁₂, hle, hm, hother⟩ := smooth_values hσ hf
  refine ⟨(source_target_eq hσ hf).1 ▸ hD.1, fun i j hij hi y hy hyj => ?_⟩
  by_cases e₁ : i = σ.1
  · subst e₁
    obtain rfl := Option.some.inj (f₁.symm.trans hij)
    by_cases hy₂ : y ≤ m₂
    · exact hD.2 _ _ h₁ hi y hy hy₂
    · exact hD.2 _ _ h₂ (hD.2 _ _ h₁ hi _ hσ₁₂ hle) y (hle.trans_lt (not_le.1 hy₂)) hyj
  by_cases e₂ : i = σ.2
  · subst e₂
    obtain rfl := Option.some.inj (f₂.symm.trans hij)
    exact hD.2 _ _ h₂ hi y hy (hyj.trans hm.le)
  · exact hD.2 i j ((hother i e₁ e₂).trans hij) hi y hy hyj

/-- Undoing an inversion covers no point. -/
theorem covered_subset (hs : Z.IsSection f) (hσ : σ ∈ inversions f.value)
    (hf : (fun m => f.1 (Equiv.swap σ.1 σ.2 m)) = h.1) : covered Z h ⊆ covered Z f := by
  obtain ⟨m₁, m₂, f₁, f₂, h₁, h₂, hσ₁₂, hle, hm, hother⟩ := smooth_values hσ hf
  have hk := isKept_locked Z h
  have hl := (hk.of_smooth hσ hf).subset_locked
  intro y hy
  obtain ⟨i, j, hij, hi, hy₁, hy₂⟩ := mem_covered.1 hy
  refine mem_covered.2 ?_
  by_cases e₁ : i = σ.1
  · subst e₁
    obtain rfl := Option.some.inj (h₁.symm.trans hij)
    exact ⟨_, _, f₁, hl hi, hy₁, hy₂.trans hm.le⟩
  by_cases e₂ : i = σ.2
  · subst e₂
    obtain rfl := Option.some.inj (h₂.symm.trans hij)
    refine ⟨_, _, f₁, hl ?_, hσ₁₂.trans hy₁, hy₂⟩
    refine (hk.mem_iff ((isSection_iff hσ hf).2 hs) h₁).2 ?_
    rcases hle.eq_or_lt with e | hlt
    · exact e ▸ hi
    · exact hk.2 _ _ h₂ hi _ hlt hm.le
  · exact ⟨i, j, (hother i e₁ e₂).symm.trans hij, hl hi, hy₁, hy₂⟩

/-- Undoing an inversion of two locked strands covers the same points. -/
theorem covered_eq (hs : Z.IsSection f) (hσ : σ ∈ inversions f.value)
    (hf : (fun m => f.1 (Equiv.swap σ.1 σ.2 m)) = h.1) (hl : Z.matching σ.1 ∈ locked Z f) :
    covered Z h = covered Z f := by
  refine (covered_subset hs hσ hf).antisymm ?_
  obtain ⟨m₁, m₂, f₁, f₂, h₁, h₂, hσ₁₂, hle, hm, hother⟩ := smooth_values hσ hf
  have hk := isKept_locked Z f
  have hk' : IsKept Z h (locked Z f) := by
    refine ⟨(source_target_eq hσ hf).1 ▸ hk.1, fun i j hij hi y hy hyj => ?_⟩
    by_cases e₁ : i = σ.1
    · subst e₁
      obtain rfl := Option.some.inj (h₁.symm.trans hij)
      exact hk.2 _ _ f₁ hi y hy (hyj.trans hm.le)
    by_cases e₂ : i = σ.2
    · subst e₂
      obtain rfl := Option.some.inj (h₂.symm.trans hij)
      exact hk.2 _ _ f₁ hl y (hσ₁₂.trans hy) hyj
    · exact hk.2 i j ((hother i e₁ e₂).symm.trans hij) hi y hy hyj
  have hsub := hk'.subset_locked
  intro y hy
  obtain ⟨i, j, hij, hi, hy₁, hy₂⟩ := mem_covered.1 hy
  refine mem_covered.2 ?_
  have hl₂ : Z.matching σ.2 ∈ locked Z f := hk.2 _ _ f₁ hl _ hσ₁₂ (hle.trans hm.le)
  by_cases e₁ : i = σ.1
  · subst e₁
    obtain rfl := Option.some.inj (f₁.symm.trans hij)
    by_cases hy₃ : y ≤ m₂
    · exact ⟨_, _, h₁, hsub hl, hy₁, hy₃⟩
    · exact ⟨_, _, h₂, hsub hl₂, hle.trans_lt (not_le.1 hy₃), hy₂⟩
  by_cases e₂ : i = σ.2
  · subst e₂
    obtain rfl := Option.some.inj (f₂.symm.trans hij)
    exact ⟨_, _, h₂, hsub hl₂, hy₁, hy₂.trans hm.le⟩
  · exact ⟨i, j, (hother i e₁ e₂).trans hij, hsub hi, hy₁, hy₂⟩

end Smooth

section Exit

/-- The rotation goes to the next point. -/
theorem val_finRotate {n : ℕ} (i : Fin n) (h : (i : ℕ) + 1 < n) :
    ((finRotate n i : Fin n) : ℕ) = i + 1 := by
  cases n with
  | zero => exact i.elim0
  | succ m => exact coe_finRotate_of_ne_last fun e => by simp [e] at h

variable (Z) in
/-- The first point of `S` such that the point after its partner is not in `S`. -/
def IsExit (S : Finset (Fin (4 * k))) (x : Fin (4 * k)) : Prop :=
  x ∈ S ∧ finRotate _ (Z.partner x) ∉ S ∧ ∀ y ∈ S, finRotate _ (Z.partner y) ∉ S → x ≤ y

/-- There is one exit at most. -/
theorem IsExit.unique {S : Finset (Fin (4 * k))} {x y : Fin (4 * k)} (hx : IsExit Z S x)
    (hy : IsExit Z S y) : x = y :=
  le_antisymm (hx.2.2 y hy.1 hy.2.1) (hy.2.2 x hx.1 hx.2.1)

/-- **The covered points have an exit**, since surgery along the pairs leaves one circle. -/
theorem exists_isExit {f : Strand (4 * k)} (h : (covered Z f).Nonempty) :
    ∃ x, IsExit Z (covered Z f) x := by
  classical
  obtain ⟨y, hy⟩ := h
  set S := covered Z f with hS
  have hex : ((S.filter fun x => finRotate _ (Z.partner x) ∉ S)).Nonempty := by
    by_contra hno
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hno
    let o : Fin (4 * k) := ⟨0, (Nat.zero_le _).trans_lt y.2⟩
    have ho : o ∉ S := fun ho => by
      obtain ⟨i, j, -, -, hi, -⟩ := mem_covered.1 ho
      exact Nat.not_lt_zero _ hi
    obtain ⟨j, hj⟩ := Z.connected ((finRotate _).symm y) ((finRotate _).symm o)
    have hall : ∀ j, finRotate _ ((surgeryNext Z.matching)^[j] ((finRotate _).symm y)) ∈ S := by
      intro j
      induction j with
      | zero => rwa [Function.iterate_zero, id, Equiv.apply_symm_apply]
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact not_not.1 (hno ih)
    refine ho ?_
    have := hall j
    rwa [hj, Equiv.apply_symm_apply] at this
  obtain ⟨h₁, h₂⟩ := mem_filter.1 (min'_mem _ hex)
  exact ⟨_, h₁, h₂, fun y hy hy' => min'_le _ _ (mem_filter.2 ⟨hy, hy'⟩)⟩

/-- A section can be chosen to start at the exit. -/
theorem IsExit.exists_section {f : Strand (4 * k)} (hf : Z.IsSection f) {x : Fin (4 * k)}
    (hx : IsExit Z (covered Z f) x) : ∃ g : Strand (4 * k), Z.IsSection g ∧ g.moving = f.moving ∧
      g.source.image Z.matching = f.source.image Z.matching ∧ x ∈ g.source := by
  obtain ⟨i, hi, e⟩ := mem_image.1 ((isKept_locked Z f).1 (matching_mem_locked hx.1))
  rcases Z.eq_or_eq_partner e with rfl | rfl
  · exact ⟨f, hf, rfl, rfl, hi⟩
  obtain ⟨j, hj⟩ := mem_source.1 hi
  rcases (f.le hj).eq_or_lt with e' | hlt
  · rw [← e'] at hj
    obtain ⟨-, -, -, hs, -⟩ := exchange_spec hj (hf.partner_notMem hj).1 (hf.partner_notMem hj).2
    refine ⟨_, hf.exchange hj, MatchedAlgebra.moving_exchange hf hj,
      MatchedAlgebra.image_exchange hf hj, ?_⟩
    rw [hs, Z.partner_partner]
    exact mem_insert_self _ _
  · refine absurd (mem_covered.2 ⟨_, j, hj, ?_, ?_, ?_⟩) hx.2.1
    · rw [Z.matching_partner]
      exact matching_mem_locked hx.1
    all_goals
      have := j.2
      rw [Fin.lt_def] at hlt
      simp only [Fin.lt_def, Fin.le_def, val_finRotate (Z.partner x) (by omega)]
      omega

end Exit

end FurtherProofs.Generation
