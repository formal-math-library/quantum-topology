/-
The last strand of a tangle is peeled off with the skein relations.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.LastStrand
import Canon.Lemmas.FurtherTheorems.SLnInjective.LayersSkein
import Canon.Lemmas.FurtherTheorems.SLnInjective.PutInduction

/-!
# Peeling off the last strand

The values of a function that satisfies the skein relations, for framed tangles without upper ends,
are combinations of its values for tangles in which the last strand is an arc in front of all
others.  For closed tangles they are multiples of the value for the empty tangle.

## Main definitions

* `FurtherTheorems.SLnInjective.IsLayered`: composites of a bounded number of cups, caps and crossings.
* `FurtherTheorems.SLnInjective.arcSpan`: the span of the values for tangles in which the last strand
  is an arc in front of all others.

## Main results

* `FurtherTheorems.SLnInjective.mem_span_arc`: the last strand is peeled off.
* `FurtherTheorems.SLnInjective.mem_span_closed`: closed tangles.
-/

open CategoryTheory MonoidalCategory TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

attribute [local instance] FT.strandPairing FT.strandPairing'

variable {R Q : Type*} [CommRing R] [AddCommGroup Q] [Module R Q] {p : Rˣ} {ζ κ δ : R} {x z : Bool}
  {a b c d m r s t u v w : List Bool}

/-! ### Layers -/

/-- Cups, caps, and crossings of parallel strands. -/
inductive IsPiece : ∀ {c d : List Bool}, (FT.of c ⟶ FT.of d) → Prop
  /-- A cup. -/
  | cup (x : Bool) : IsPiece (cupOf x)
  /-- A cap. -/
  | cap (x : Bool) : IsPiece (capOf x)
  /-- A crossing. -/
  | front (x : Bool) : IsPiece (front [x] [x])
  /-- The other crossing. -/
  | back (x : Bool) : IsPiece (back [x] [x])

/-- Composites of at most `n` cups, caps and crossings of parallel strands, between vertical
strands. -/
inductive IsLayered : ℕ → ∀ {s : List Bool}, (FT.of s ⟶ FT.of []) → Prop
  /-- Nothing. -/
  | id (n : ℕ) : IsLayered n (𝟙 (FT.of []))
  /-- One more piece. -/
  | comp {n : ℕ} {a b c d s t : List Bool} {k : FT.of c ⟶ FT.of d} (hk : IsPiece k)
      (hs : s = a ++ c ++ b) (ht : t = a ++ d ++ b) {f : FT.of t ⟶ FT.of []} (hf : IsLayered n f) :
      IsLayered (n + 1) (put k a b hs ht ≫ f)

/-- One more layer is allowed. -/
theorem IsLayered.succ {n : ℕ} {f : FT.of s ⟶ FT.of []} (h : IsLayered n f) :
    IsLayered (n + 1) f := by
  induction h with
  | id n => exact .id _
  | comp hk hs ht _ ih => exact .comp hk hs ht ih

/-- The submodule spanned by the values of tangles in which the last strand is an arc in front of
all others. -/
def arcSpan (R : Type*) {Q : Type*} [CommRing R] [AddCommGroup Q] [Module R Q] (z : Bool) (n : ℕ)
    (l : (FT.of s ⟶ FT.of []) → Q) : Submodule R Q :=
  Submodule.span R {q | ∃ (b₁ b₂ : List Bool) (h : s = b₁ ++ [z] ++ b₂ ++ [!z])
    (g : FT.of (b₁ ++ b₂) ⟶ FT.of []), IsLayered n g ∧
      l (arc (d := [z]) (e := [!z]) (capOf z) b₁ b₂ h rfl ≫ g) = q}

/-- The value of a tangle in which the last strand is an arc in front of all others. -/
theorem mem_arcSpan {n : ℕ} (l : (FT.of s ⟶ FT.of []) → Q) {b₁ b₂ : List Bool}
    (h : s = b₁ ++ [z] ++ b₂ ++ [!z]) (ht : t = b₁ ++ b₂) {g : FT.of t ⟶ FT.of []}
    (hg : IsLayered n g) :
    l (arc (d := [z]) (e := [!z]) (capOf z) b₁ b₂ h ht ≫ g) ∈ arcSpan R z n l := by
  subst ht
  exact Submodule.subset_span ⟨b₁, b₂, h, g, hg, rfl⟩

/-- More layers. -/
theorem arcSpan_le_succ (n : ℕ) (l : (FT.of s ⟶ FT.of []) → Q) :
    arcSpan R z n l ≤ arcSpan R z (n + 1) l :=
  Submodule.span_mono fun _ ⟨b₁, b₂, h, g, hg, e⟩ => ⟨b₁, b₂, h, g, hg.succ, e⟩

/-- A letter of a word in three parts. -/
theorem append_eq_append_three {α : Type*} {a d b u v : List α} {y : α}
    (h : a ++ d ++ b = u ++ [y] ++ v) :
    (∃ w, a = u ++ [y] ++ w ∧ v = w ++ d ++ b) ∨ (∃ w, b = w ++ [y] ++ v ∧ u = a ++ d ++ w) ∨
      ∃ d₁ d₂, d = d₁ ++ [y] ++ d₂ ∧ u = a ++ d₁ ∧ v = d₂ ++ b := by
  rw [List.append_assoc, List.append_assoc u, List.append_eq_append_iff] at h
  obtain ⟨w, rfl, h⟩ | ⟨_ | ⟨_, w⟩, rfl, h⟩ := h
  · obtain ⟨w, rfl, rfl⟩ | ⟨_ | ⟨_, d₂⟩, rfl, h'⟩ := List.append_eq_append_iff.mp h
    · exact .inr (.inl ⟨w, by simp, by simp⟩)
    · exact .inr (.inl ⟨[], h'.symm, by simp⟩)
    · obtain ⟨rfl, rfl⟩ := List.cons.inj h'
      exact .inr (.inr ⟨w, d₂, by simp, rfl, rfl⟩)
  · obtain _ | ⟨_, d₂⟩ := d
    · exact .inr (.inl ⟨[], h.symm, by simp⟩)
    · obtain ⟨rfl, rfl⟩ := List.cons.inj h
      exact .inr (.inr ⟨[], d₂, by simp, by simp, rfl⟩)
  · obtain ⟨rfl, rfl⟩ := List.cons.inj h
    exact .inl ⟨w, by simp, by simp⟩

/-- A letter of a word of two letters. -/
theorem pair_eq_append {α : Type*} {x y z : α} {d₁ d₂ : List α} (h : [x, y] = d₁ ++ [z] ++ d₂) :
    x = z ∧ d₁ = [] ∧ d₂ = [y] ∨ y = z ∧ d₁ = [x] ∧ d₂ = [] := by
  rcases d₁ with _ | ⟨_, _ | ⟨_, d₁⟩⟩ <;> simp_all

/-- A crossing before an arc. -/
theorem put_crossing_mem_arcSpan {n : ℕ} (l : (FT.of s ⟶ FT.of []) → Q)
    (hl : IsSkeinFunctional (FT.of [z]) (FT.of [!z]) p ζ κ δ l)
    {k : FT.of [z, z] ⟶ FT.of [z, z]} (hk : k = front [z] [z] ∨ k = back [z] [z])
    {b' : List Bool} (hs : s = a ++ [z, z] ++ b') (hb' : b' = b ++ [!z]) {g : FT.of r ⟶ FT.of []}
    (hg : IsLayered n g) {b₁ b₂ : List Bool} (h : s = b₁ ++ [z] ++ b₂ ++ [!z]) (hr : r = b₁ ++ b₂)
    (hb : b₁ = a ∧ b₂ = [z] ++ b ∨ b₁ = a ++ [z] ∧ b₂ = b) :
    l (put k a b' hs hs ≫ arc (d := [z]) (e := [!z]) (capOf z) b₁ b₂ h hr ≫ g) ∈
      arcSpan R z n l := by
  have h₁ : s = a ++ [z] ++ [z] ++ b ++ [!z] := by simp [hs, hb']
  have h₂ : s = a ++ [z] ++ ([z] ++ b) ++ [!z] := by simp [hs, hb']
  have h₃ : r = a ++ [z] ++ b := by obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hb <;> simp [hr]
  have h₄ : r = a ++ ([z] ++ b) := by simp [h₃]
  have e := put_front_arc (d := [z]) (e := [!z]) (capOf z) [z] (b₁ := a) (a := a ++ [z]) (b₂ := b)
    (b := [z] ++ b) (hs := hs) (hm := hs) (hm' := h₁) (ht := h₃) (hs' := h₂) (ht' := h₄) rfl rfl hb'
  have e' := put_back_front (a := a) (b := b') [z] [z] hs hs hs
  rw [eqToHom_refl] at e'
  have hX := mem_arcSpan (R := R) (z := z) l h₁ h₃ hg
  have hY := mem_arcSpan (R := R) (z := z) l h₂ h₄ hg
  have hc {f : FT.of s ⟶ FT.of []} (hf : l f ∈ arcSpan R z n l) := hl.front_mem_iff (𝟙 _) hs f
    ((Category.id_comp f).symm ▸ hf)
  simp only [Category.id_comp] at hc
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hb
  · have hY' : l (put (back [z] [z]) b₁ b' hs hs ≫
        arc (d := [z]) (e := [!z]) (capOf z) b₁ ([z] ++ b) h₂ h₄ ≫ g) ∈ arcSpan R z n l := by
      rwa [← e, Category.assoc, ← Category.assoc, e', Category.id_comp]
    obtain rfl | rfl := hk
    · exact (hc hY).mpr hY'
    · exact hY'
  · have hX' : l (put (front [z] [z]) a b' hs hs ≫
        arc (d := [z]) (e := [!z]) (capOf z) (a ++ [z]) b₂ h₁ h₃ ≫ g) ∈ arcSpan R z n l := by
      rwa [← Category.assoc, e]
    obtain rfl | rfl := hk
    · exact hX'
    · exact (hc hX).mp hX'

/-- A piece before an arc. -/
theorem put_mem_arcSpan {n : ℕ}
    (ih : ∀ {s t u v : List Bool} (hs : s = u ++ v ++ [!z]) (ht : t = u ++ [!z] ++ v)
      (l : (FT.of s ⟶ FT.of []) → Q), (∀ x, IsSkeinFunctional (FT.of [x]) (FT.of [!x]) p ζ κ δ l) →
      ∀ f : FT.of t ⟶ FT.of [], IsLayered n f → l (toLeft (!z) u v hs ht ≫ f) ∈ arcSpan R z n l)
    {k : FT.of c ⟶ FT.of d} (hk : IsPiece k) (l : (FT.of s ⟶ FT.of []) → Q)
    (hl : ∀ x, IsSkeinFunctional (FT.of [x]) (FT.of [!x]) p ζ κ δ l) {b' : List Bool}
    (hs : s = a ++ c ++ b') (ht : t = a ++ d ++ b') (hb' : b' = b ++ [!z]) :
    arcSpan R z n (fun f => l (put k a b' hs ht ≫ f)) ≤ arcSpan R z (n + 1) l := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨b₁, b₂, h, g, hg, rfl⟩
  have h₁ : a ++ d ++ b = b₁ ++ [z] ++ b₂ := by
    have := ht.symm.trans h
    rw [hb', ← List.append_assoc] at this
    exact (List.append_inj' this rfl).1
  obtain ⟨w, ha, hb₂⟩ | ⟨w, hb, hb₁⟩ | ⟨d₁, d₂, hd, hb₁, hb₂⟩ := append_eq_append_three h₁
  · have h₂ := put_arc_right (d := [z]) (e := [!z]) (capOf z) k w b (a' := a) (a₁ := b₁ ++ w)
      (b' := b') (b₁ := b₁) (b₂ := w ++ c ++ b) (b₂' := b₂) (hs := hs) (ht := ht) (ht' := h)
      (hr := rfl) (hs' := by simp [hs, ha, hb']) (hm := rfl) (hm' := by simp)
      (hr' := by simp [hb₂]) rfl hb₂ ha hb' rfl
    change l (put k a b' hs ht ≫ arc (d := [z]) (e := [!z]) (capOf z) b₁ b₂ h rfl ≫ g) ∈ _
    rw [← Category.assoc, h₂, Category.assoc]
    exact mem_arcSpan l _ _ (.comp hk _ _ hg)
  · have h₂ := put_arc_left (d := [z]) (e := [!z]) (capOf z) k a w (b' := b') (b₁ := a ++ c ++ w)
      (b₁' := b₁) (b₂ := b₂) (b₂' := w ++ b₂) (hs := hs) (ht := ht) (ht' := h) (hr := rfl)
      (hs' := by simp [hs, hb, hb']) (hm := rfl) (hm' := by simp) (hr' := by simp [hb₁]) rfl hb₁
      (by simp [hb, hb']) rfl
    change l (put k a b' hs ht ≫ arc (d := [z]) (e := [!z]) (capOf z) b₁ b₂ h rfl ≫ g) ∈ _
    rw [← Category.assoc, h₂, Category.assoc]
    exact mem_arcSpan l _ _ (.comp hk _ _ hg)
  · have hc (x : Bool) (hd : [x, x] = d₁ ++ [z] ++ d₂) :
        x = z ∧ (b₁ = a ∧ b₂ = [z] ++ b ∨ b₁ = a ++ [z] ∧ b₂ = b) := by
      obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ := pair_eq_append hd <;> simp [hb₁, hb₂]
    change l (put k a b' hs ht ≫ arc (d := [z]) (e := [!z]) (capOf z) b₁ b₂ h rfl ≫ g) ∈ _
    rw [← Category.assoc]
    cases hk with
    | cup x =>
      refine arcSpan_le_succ n l ?_
      obtain ⟨rfl, rfl, rfl⟩ | ⟨hz, rfl, rfl⟩ := pair_eq_append hd
      · obtain rfl : b₁ = a := by simpa using hb₁
        have h₂ : b₁ ++ b₂ = b₁ ++ [] ++ b₂ := by simp
        have h₃ : b₁ ++ [x, !x] ++ b₂ = b₁ ++ [x] ++ [!x, !x] ++ b := by simp [hb₂]
        have h₄ := ih (t := b₁ ++ b₂) (u := b₁) (v := b) (by simp [hs, hb']) (by simp [hb₂]) l hl g
          hg
        have h₅ := (hl x).circle_put (toLeft (!x) b₁ b (by simp [hs, hb'] : s = _)
          (by simp [hb₂])) h₂ rfl g
        have h₆ := (hl !x).curl_put (toLeft (!x) b₁ b (by simp [hs, hb'] : s = _)
          (by simp [hb₂])) (a := b₁) (b := b) (by simp [hb₂]) g
        rw [← put_curl x (u := b₁ ++ [x]) (hs := h₂) (hm := rfl) (hm' := h₃) (ht := h₂) hb₂ rfl,
          Category.assoc, Category.assoc] at h₆
        have h₇ := ((hl !x).front_mem_iff (toLeft (!x) b₁ b (by simp [hs, hb'] : s = _)
          (by simp [hb₂]) ≫ put (cupOf x) b₁ b₂ h₂ rfl) h₃ (put (capOf x) b₁ b₂ rfl h₂ ≫ g)
            (V := arcSpan R x n l) (by
              simpa only [Category.assoc, h₅] using Submodule.smul_mem _ _ h₄)).mp (by
              simpa only [Category.assoc, h₆] using Submodule.smul_mem _ _ h₄)
        rw [put_cup_arc' x (a := b₁) (v := b) (u := b₁ ++ [x]) (m := b₁ ++ b₂)
          (e := b₁ ++ [x, !x] ++ b₂) (hs' := by simp [hs, hb']) (hm := by simp [hb₂]) (hm' := h₂)
          (he := rfl) (he' := h₃) (hr' := h₂) hb' hb₂ rfl]
        simpa only [Category.assoc] using h₇
      · obtain rfl : x = !z := by rw [← hz, Bool.not_not]
        rw [put_cup_arc z (a := a) (v := b₂) (hs' := by simp [hs, hb', hb₂])
          (hr' := by simp [hb₁]) (by simp [hb', hb₂]) hb₁]
        exact ih _ _ l hl g hg
    | cap x => simp at hd
    | front x =>
      obtain rfl : s = t := hs.trans ht.symm
      obtain ⟨rfl, hb⟩ := hc x hd
      rw [Category.assoc]
      exact arcSpan_le_succ n l (put_crossing_mem_arcSpan l (hl x) (.inl rfl) hs hb' hg h rfl hb)
    | back x =>
      obtain rfl : s = t := hs.trans ht.symm
      obtain ⟨rfl, hb⟩ := hc x hd
      rw [Category.assoc]
      exact arcSpan_le_succ n l (put_crossing_mem_arcSpan l (hl x) (.inr rfl) hs hb' hg h rfl hb)

/-- A crossing with the last strand, after this strand has passed to the left. -/
theorem toLeft_comp_crossing_mem (l : (FT.of s ⟶ FT.of r) → Q)
    (hl : IsSkeinFunctional (FT.of [x]) (FT.of [!x]) p ζ κ δ l)
    {k : FT.of [x, x] ⟶ FT.of [x, x]} (hk : k = front [x] [x] ∨ k = back [x] [x])
    (hm : m = a ++ [x, x] ++ b) {f : FT.of m ⟶ FT.of r} {V : Submodule R Q}
    (hV : ∀ u v (hs : s = u ++ v ++ [x]) (ht : m = u ++ [x] ++ v), l (toLeft x u v hs ht ≫ f) ∈ V)
    (hs : s = u ++ v ++ [x]) (ht : m = u ++ [x] ++ v)
    (h : u = a ∧ v = [x] ++ b ∨ u = a ++ [x] ∧ v = b) :
    l (toLeft x u v hs ht ≫ put k a b hm hm ≫ f) ∈ V := by
  have h₁ : s = a ++ ([x] ++ b) ++ [x] := by obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h <;> simp [hs]
  have h₂ : s = a ++ [x] ++ b ++ [x] := by simp [h₁]
  have h₃ : m = a ++ [x] ++ ([x] ++ b) := by simp [hm]
  have h₄ : m = a ++ [x] ++ [x] ++ b := by simp [hm]
  have e := toLeft_cons x x (u := a) (v := [x] ++ b) (u' := a ++ [x]) (v' := b) (hs := h₁)
    (ht := h₃) (hs' := h₂) (hm := h₄) (hm' := hm) (ht' := hm) rfl rfl
  have e₁ := put_back_front (a := a) (b := b) [x] [x] hm hm hm
  rw [eqToHom_refl] at e₁
  have hX := hV _ _ h₂ h₄
  have hY := hV _ _ h₁ h₃
  have hX' : l (toLeft x (a ++ [x]) b h₂ h₄ ≫ put (back [x] [x]) a b hm hm ≫ f) ∈ V := by
    rwa [← Category.assoc, ← e]
  have hY' : l (toLeft x a ([x] ++ b) h₁ h₃ ≫ put (front [x] [x]) a b hm hm ≫ f) ∈ V := by
    rwa [e, Category.assoc, ← Category.assoc (put (back [x] [x]) _ _ _ _), e₁, Category.id_comp]
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h <;> obtain rfl | rfl := hk
  · exact hY'
  · exact (hl.front_mem_iff _ hm f hY).mp hY'
  · exact (hl.front_mem_iff _ hm f hX).mpr hX'
  · exact hX'

/-- The values of a function that satisfies the skein relations, for tangles in which the last
strand begins in front of others, are combinations of its values for tangles in which the last
strand is an arc in front of all others. -/
theorem toLeft_mem_arcSpan (n : ℕ) (hs : s = u ++ v ++ [!z]) (ht : t = u ++ [!z] ++ v)
    (l : (FT.of s ⟶ FT.of []) → Q)
    (hl : ∀ x, IsSkeinFunctional (FT.of [x]) (FT.of [!x]) p ζ κ δ l) (f : FT.of t ⟶ FT.of [])
    (hf : IsLayered n f) : l (toLeft (!z) u v hs ht ≫ f) ∈ arcSpan R z n l := by
  induction n generalizing s t u v with
  | zero =>
    cases hf
    simp at ht
  | succ n ih =>
    cases hf with
    | id => simp at ht
    | @comp _ a b c d _ r k hk hs' ht' f hf =>
      have hl' {m : List Bool} (k : FT.of s ⟶ FT.of m) (x : Bool) :
          IsSkeinFunctional (FT.of [x]) (FT.of [!x]) p ζ κ δ fun f => l (k ≫ f) := by
        simpa using (hl x).comp k (𝟙 _)
      obtain ⟨w, ha, hv⟩ | ⟨w, hb, hu⟩ | ⟨d₁, d₂, hc, hu, hv⟩ :=
        append_eq_append_three (hs'.symm.trans ht)
      · have h₁ := put_toLeft_of_right k (!z) (a := u ++ w) (a' := a) (b := b) (b' := b ++ [!z])
          (u := u) (v := v) (v' := w ++ d ++ b) (s := s) (m := t) (r := r)
          (t := u ++ w ++ d ++ (b ++ [!z])) (hs := by simp [hs, hv]) (ht := rfl)
          (ht' := by simp) (hr := by simp [ht', ha]) (hs' := hs) (hm := ht) (hm' := hs')
          (hr' := ht') w rfl ha rfl hv rfl
        rw [← Category.assoc, ← h₁, Category.assoc]
        exact put_mem_arcSpan (fun hs ht l hl f hf => ih hs ht l hl f hf) hk l hl _ _ rfl
          (ih _ _ _ (hl' _) f hf)
      · have h₁ := put_toLeft_of_left k (!z) (a := a) (b := b) (b' := w ++ v ++ [!z])
          (u := u) (u' := a ++ d ++ w) (v := v) (s := s) (m := t) (r := r)
          (t := a ++ d ++ (w ++ v ++ [!z])) (hs := by simp [hs, hu]) (ht := rfl)
          (ht' := by simp) (hr := by simp [ht', hb]) (hs' := hs) (hm := ht) (hm' := hs')
          (hr' := ht') w rfl hb hu rfl
        rw [← Category.assoc, ← h₁, Category.assoc]
        exact put_mem_arcSpan (fun hs ht l hl f hf => ih hs ht l hl f hf) hk l hl _ _ rfl
          (ih _ _ _ (hl' _) f hf)
      · refine arcSpan_le_succ n l ?_
        have hx (x : Bool) (hc : [x, x] = d₁ ++ [!z] ++ d₂) :
            x = (!z) ∧ (u = a ∧ v = [!z] ++ b ∨ u = a ++ [!z] ∧ v = b) := by
          obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ := pair_eq_append hc <;> simp [hu, hv]
        cases hk with
        | cup x => simp at hc
        | cap x =>
          rw [← Category.assoc]
          obtain ⟨rfl, rfl, rfl⟩ | ⟨hz, rfl, rfl⟩ := pair_eq_append hc
          · obtain rfl : u = a := by simpa using hu
            have hv' : v = [z] ++ b := by simp [hv]
            rw [toLeft_comp_capOf z (u := u ++ [z]) (b := b) (m := u ++ [z] ++ [!z] ++ b)
              (hs' := by simp [hs, hv']) (hm := rfl) (hm' := by simp) hv' rfl, Category.assoc,
              Category.assoc, (hl !z).curl_put]
            refine Submodule.smul_mem _ _ ?_
            have h₁ := mem_arcSpan (R := R) (z := z) l (b₁ := u) (b₂ := b) (by simp [hs, hv'])
              (by simp [ht']) hf
            rwa [← toLeft_comp_put_capOf z (u := u ++ [z]) (m := u ++ [z] ++ [!z] ++ b)
              (hs' := by simp [hs, hv']) (hm := rfl) (hm' := by simp) (ht' := ht') rfl,
              Category.assoc] at h₁
          · obtain rfl : x = z := by simpa using hz
            obtain rfl : v = b := hv
            rw [toLeft_comp_put_capOf x (hs := by simp [hs, hu]) (ht := by simp [ht']) hu]
            exact mem_arcSpan l _ _ hf
        | front x =>
          obtain rfl : t = _ := hs'.trans ht'.symm
          obtain ⟨rfl, h⟩ := hx x hc
          exact toLeft_comp_crossing_mem l (hl _) (.inl rfl) hs'
            (fun _ _ hs ht => ih hs ht l hl f hf) hs ht h
        | back x =>
          obtain rfl : t = _ := hs'.trans ht'.symm
          obtain ⟨rfl, h⟩ := hx x hc
          exact toLeft_comp_crossing_mem l (hl _) (.inr rfl) hs'
            (fun _ _ hs ht => ih hs ht l hl f hf) hs ht h

/-- Every tangle without upper ends is a composite of pieces between vertical strands. -/
theorem exists_isLayered (f : FT.of s ⟶ FT.of []) : ∃ n, IsLayered n f := by
  have hk {c d s t : List Bool} {k : FT.of c ⟶ FT.of d} (hk : IsPiece k) (a b : List Bool)
      (hs : s = a ++ c ++ b) (ht : t = a ++ d ++ b) (f : FT.of t ⟶ FT.of [])
      (hf : ∃ n, IsLayered n f) : ∃ n, IsLayered n (put k a b hs ht ≫ f) :=
    hf.elim fun n hf => ⟨n + 1, .comp hk hs ht hf⟩
  have h := put_induction (P := fun {s t} f => ∀ g : FT.of t ⟶ FT.of [], (∃ n, IsLayered n g) →
    ∃ n, IsLayered n (f ≫ g)) (fun s g hg => by rwa [Category.id_comp])
      (fun f f' hf hf' g hg => by simpa only [Category.assoc] using hf _ (hf' g hg))
      (fun a b x hs ht g hg => hk (.cup x) a b hs ht g hg)
      (fun a b x hs ht g hg => hk (.cap x) a b hs ht g hg)
      (fun a b x y hs ht g hg => by
        obtain rfl | rfl : y = x ∨ y = !x := by cases x <;> cases y <;> simp
        · exact hk (.front y) a b hs ht g hg
        · rw [put_front_dual x (hs' := by simp [hs]) (hm := rfl) (hm' := by simp) (he := by simp)
            (ht' := by simp [ht]) rfl rfl, Category.assoc, Category.assoc]
          exact hk (.cup _) _ _ _ _ _ (hk (.back _) _ _ _ _ _ (hk (.cap _) _ _ _ _ _ hg)))
      (fun a b x y hs ht g hg => by
        obtain rfl | rfl : y = x ∨ y = !x := by cases x <;> cases y <;> simp
        · exact hk (.back y) a b hs ht g hg
        · rw [put_back_dual x (hs' := by simp [hs]) (hm := rfl) (hm' := by simp) (he := by simp)
            (ht' := by simp [ht]) rfl rfl, Category.assoc, Category.assoc]
          exact hk (.cup _) _ _ _ _ _ (hk (.front _) _ _ _ _ _ (hk (.cap _) _ _ _ _ _ hg)))
      f (𝟙 _) ⟨0, .id 0⟩
  rwa [Category.comp_id] at h

/-- The last strand stays where it is. -/
theorem toLeft_nil (x : Bool) (hs : s = u ++ [] ++ [x]) (ht : s = u ++ [x] ++ []) :
    toLeft x u [] hs ht = 𝟙 (FT.of s) := by
  have h : back [x] [] = 𝟙 (FT.of [x]) := by
    have := front_back [x] []
    rwa [front_nil [x] rfl, eqToHom_refl, Category.id_comp] at this
  have h₁ := put_id u [] (c := [x]) (s := s) (t := s) (by simp [hs]) (by simp [hs])
  rw [eqToHom_refl, ← h] at h₁
  exact h₁

/-- **Peeling off the last strand.** The values of a function that satisfies the skein relations are
combinations of its values for tangles in which the last strand is an arc in front of all others. -/
theorem mem_span_arc (z : Bool) (l : (FT.of (w ++ [!z]) ⟶ FT.of []) → Q)
    (hl : ∀ x, IsSkeinFunctional (FT.of [x]) (FT.of [!x]) p ζ κ δ l)
    (f : FT.of (w ++ [!z]) ⟶ FT.of []) :
    l f ∈ Submodule.span R {q | ∃ (b₁ b₂ : List Bool) (h : w = b₁ ++ [z] ++ b₂)
      (g : FT.of (b₁ ++ b₂) ⟶ FT.of []),
        q = l (arc (d := [z]) (e := [!z]) (capOf z) b₁ b₂ (by rw [h]) rfl ≫ g)} := by
  obtain ⟨n, hf⟩ := exists_isLayered f
  have h := toLeft_mem_arcSpan n (u := w) (v := []) (z := z) (by simp) (by simp) l hl f hf
  rw [toLeft_nil, Category.id_comp] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨b₁, b₂, h, g, -, rfl⟩
  exact ⟨b₁, b₂, (List.append_inj' h rfl).1, g, rfl⟩

/-- **Closed tangles.** The values of a function that satisfies the skein relations, for tangles
without ends, are multiples of its value for the empty tangle. -/
theorem mem_span_closed (l : (FT.of [] ⟶ FT.of []) → Q)
    (hl : ∀ x, IsSkeinFunctional (FT.of [x]) (FT.of [!x]) p ζ κ δ l) (f : FT.of [] ⟶ FT.of []) :
    l f ∈ R ∙ l (𝟙 _) := by
  obtain ⟨n, hf⟩ := exists_isLayered f
  induction n generalizing f with
  | zero =>
    cases hf
    exact Submodule.mem_span_singleton_self _
  | succ n ih =>
    cases hf with
    | id => exact Submodule.mem_span_singleton_self _
    | @comp _ a b c d _ t k hk hs ht f hf =>
      obtain ⟨rfl, rfl, rfl⟩ : a = [] ∧ c = [] ∧ b = [] := by simpa [and_assoc] using hs.symm
      cases hk with
      | cup x =>
        subst ht
        have h := toLeft_mem_arcSpan (R := R) n (z := x) (u := [x]) (v := []) rfl rfl
          (fun f => l (put (cupOf x) [] [] hs rfl ≫ f))
          (fun y => by simpa using (hl y).comp (put (cupOf x) [] [] hs rfl) (𝟙 _)) f hf
        rw [toLeft_nil, Category.id_comp] at h
        refine Submodule.span_le.mpr ?_ h
        rintro _ ⟨b₁, b₂, h, g, hg, rfl⟩
        obtain ⟨rfl, rfl⟩ : b₁ = [] ∧ b₂ = [] := by
          have := congrArg List.length h
          simp only [List.length_append, List.length_cons, List.length_nil] at this
          exact ⟨List.length_eq_zero_iff.mp (by omega), List.length_eq_zero_iff.mp (by omega)⟩
        have h₁ := (hl x).circle_put (a := []) (b := []) (𝟙 _) rfl rfl g
        have h₂ : arc (d := [x]) (e := [!x]) (capOf x) [] [] h rfl =
            put (capOf x) [] [] rfl rfl := by
          rw [← toLeft_comp_put_capOf x (u := [x]) (hs' := rfl) (hm := rfl) (hm' := rfl)
            (ht' := rfl) rfl, toLeft_nil, Category.id_comp]
        change l (put (cupOf x) [] [] hs rfl ≫
          arc (d := [x]) (e := [!x]) (capOf x) [] [] h rfl ≫ g) ∈ _
        rw [h₂, ← Category.id_comp (put _ _ _ _ _ ≫ _)]
        refine h₁ ▸ Submodule.smul_mem _ _ ?_
        rw [Category.id_comp]
        exact ih g hg

end FurtherTheorems.SLnInjective
