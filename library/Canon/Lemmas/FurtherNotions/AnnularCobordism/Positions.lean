import Canon.Lemmas.FoamCategories.Kirby.DottedTLMoves

/-!
# Caps, cups and dots at given places

The generators of the dotted Temperley–Lieb category on the strands `a` and `a + 1`, with their
relations, and the induction over composites of generators.

## Main definitions

* `FurtherNotions.AnnularCob.capAt`, `cupAt`, `dotAt`: the generators at the place `a`.

## Main results

* `FurtherNotions.AnnularCob.hom_induction`: morphisms are combinations of composites of generators.
* `FurtherNotions.AnnularCob.turnback_eq`: the turnbacks are composites of caps and cups.
-/

noncomputable section

namespace FurtherNotions.AnnularCob

open CategoryTheory PresentedBicategory FoamCat FoamCat.DottedTL

variable {k : Type} [CommRing k]

/-- A property of morphisms that holds for identities and is closed under linear combinations
and under a generator before, holds for all morphisms. -/
theorem hom_induction {P : ∀ n m : ℕ, (obj k n ⟶ obj k m) → Prop}
    (id : ∀ n, P n n (𝟙 _)) (zero : ∀ n m, P n m 0)
    (add : ∀ n m f g, P n m f → P n m g → P n m (f + g))
    (smul : ∀ n m (c : k) f, P n m f → P n m (c • f))
    (gen : ∀ n n' m (g : DottedTLGen) (a b : ℕ) (hn : a + g.dom + b = n)
      (hn' : a + g.cod + b = n') (f : obj k n' ⟶ obj k m),
      P n' m f → P n m (gen g a b hn hn' ≫ f))
    {n m : ℕ} (f : obj k n ⟶ obj k m) : P n m f := by
  have diag : ∀ (d : List (Layer Unit DottedTLGen)) (n : ℕ)
      (hd : IsDiag (fun (_ _ : Unit) => ()) (fun (_ : DottedTLGen) => ()) source
        target () (word n) (word m) d), P n m (hom d hd) := by
    intro d
    induction d with
    | nil =>
      intro n hd
      obtain rfl : n = m := by
        have := congrArg List.length (show word n = word m from hd)
        simpa [word] using this
      exact id n
    | cons l d ih =>
      obtain ⟨u, g, v⟩ := l
      intro n hd
      obtain ⟨h₁, h₂, hx, hrest⟩ := hd
      have hu : u = word u.length := eq_of_length_eq (by simp [word])
      have hv : v = word v.length := eq_of_length_eq (by simp [word])
      have hn : u.length + g.dom + v.length = n := by
        simpa [source, word, Nat.add_assoc] using (congrArg List.length hx).symm
      have hw : u ++ target g ++ v = word (u.length + g.cod + v.length) :=
        eq_of_length_eq (by simp [target, word, Nat.add_assoc])
      have hrest' : IsDiag (fun (_ _ : Unit) => ()) (fun (_ : DottedTLGen) => ())
          source target () (word (u.length + g.cod + v.length)) (word m) d := hw ▸ hrest
      have hval : hom (k := k) (n := n) (m := m) ((u, g, v) :: d) ⟨h₁, h₂, hx, hrest⟩ =
          DottedTL.gen g u.length v.length hn rfl ≫ hom d hrest' := by
        rw [DottedTL.gen, DottedTL.hom_comp]
        refine cell_congr (congrArg (diagram k) ?_)
        change (u, g, v) :: d = (word u.length, g, word v.length) :: d
        rw [← hu, ← hv]
      rw [hval]
      exact gen n _ m g u.length v.length hn rfl _ (ih _ hrest')
  obtain ⟨c, hc, rfl⟩ := exists_cell f
  induction hc using Submodule.span_induction with
  | zero => exact (cell_zero (obj k n) (obj k m)).symm ▸ zero n m
  | add a b ha hb iha ihb => exact (cell_add ha hb).symm ▸ add n m _ _ iha ihb
  | smul r a ha iha => exact (cell_smul r ha).symm ▸ smul n m r _ iha
  | mem c hc =>
    obtain ⟨d, hd, rfl⟩ := hc
    exact diag d n hd

open DottedTLGen

/-- The cap on the strands `a` and `a + 1` of `n + 2`. -/
def capAt (k : Type) [CommRing k] (a n : ℕ) (h : a ≤ n) : obj k (n + 2) ⟶ obj k n :=
  gen .cap a (n - a) (by simp [dom]; omega) (by simp [cod]; omega)

/-- The cup on the new strands `a` and `a + 1` of `n + 2`. -/
def cupAt (k : Type) [CommRing k] (a n : ℕ) (h : a ≤ n) : obj k n ⟶ obj k (n + 2) :=
  gen .cup a (n - a) (by simp [dom]; omega) (by simp [cod]; omega)

/-- The dot on the strand `a` of `n + 1`. -/
def dotAt (k : Type) [CommRing k] (a n : ℕ) (h : a ≤ n) : obj k (n + 1) ⟶ obj k (n + 1) :=
  gen .dot a (n - a) (by simp [dom]; omega) (by simp [cod]; omega)

/-- A circle has the value two. -/
theorem cupAt_capAt_self (a n : ℕ) (h : a ≤ n) :
    cupAt k a n h ≫ capAt k a n h = (2 : k) • 𝟙 _ :=
  cup_cap_self rfl rfl _ _ _ _

/-- A cap on the right of a cup straightens. -/
theorem cupAt_capAt_succ (a n : ℕ) (h : a ≤ n) (h' : a + 1 ≤ n) :
    cupAt k a n h ≫ capAt k (a + 1) n h' = 𝟙 _ :=
  cup_cap_left rfl (by omega) _ _ _ _

/-- A cap on the left of a cup straightens. -/
theorem cupAt_succ_capAt (a n : ℕ) (h : a ≤ n) (h' : a + 1 ≤ n) :
    cupAt k (a + 1) n h' ≫ capAt k a n h = 𝟙 _ :=
  cup_cap_right rfl (by omega) _ _ _ _

/-- A cup passes a cap on its right. -/
theorem cupAt_capAt_of_lt (a b n : ℕ) (h : a ≤ n + 2) (h' : b + 2 ≤ n + 2) (hab : a ≤ b) :
    cupAt k a (n + 2) h ≫ capAt k (b + 2) (n + 2) h' =
      capAt k b n (by omega) ≫ cupAt k a n (by omega) :=
  gen_interchange .cup .cap (b - a) (n - b) (by simp [dom]; omega) (by simp [cod]; omega)
    (by omega) (by simp [dom]; omega) rfl rfl (by simp [cod]; omega) _ _ _ _ _ _ _ _

/-- A cup passes a cap on its left. -/
theorem cupAt_capAt_of_gt (a b n : ℕ) (h : a + 2 ≤ n + 2) (h' : b ≤ n + 2) (hab : b ≤ a) :
    cupAt k (a + 2) (n + 2) h ≫ capAt k b (n + 2) h' =
      capAt k b n (by omega) ≫ cupAt k a n (by omega) :=
  (gen_interchange .cap .cup (a - b) (n - a) (by simp [dom]; omega) (by simp [cod]; omega)
    (by omega) (by simp [dom]; omega) (by omega) rfl (by simp [cod]; omega)
    _ _ _ _ _ _ _ _).symm

/-- A dot passes a cap on its right. -/
theorem dotAt_capAt_of_lt (a b n : ℕ) (h : a ≤ n + 2) (h' : b ≤ n + 1) (hab : a < b) :
    dotAt k a (n + 2) h ≫ capAt k b (n + 1) h' =
      capAt k b (n + 1) h' ≫ dotAt k a n (by omega) :=
  gen_interchange .dot .cap (b - a - 1) (n + 1 - b) (by simp [dom]; omega) (by simp [cod]; omega)
    (by omega) (by simp [dom]; omega) rfl rfl (by simp [cod]; omega) _ _ _ _ _ _ _ _

/-- A dot passes a cap on its left. -/
theorem dotAt_capAt_of_gt (a b n : ℕ) (h : a + 2 ≤ n + 2) (h' : b ≤ n + 1) (hab : b ≤ a) :
    dotAt k (a + 2) (n + 2) h ≫ capAt k b (n + 1) h' =
      capAt k b (n + 1) h' ≫ dotAt k a n (by omega) :=
  (gen_interchange .cap .dot (a - b) (n - a) (by simp [dom]; omega) (by simp [cod]; omega)
    (by omega) (by simp [dom]; omega) (by omega) rfl (by simp [cod]; omega)
    _ _ _ _ _ _ _ _).symm

/-- A dot slides along a cap. -/
theorem dotAt_capAt_self (b n : ℕ) (h : b ≤ n) :
    dotAt k b (n + 1) (by omega) ≫ capAt k b n h =
      dotAt k (b + 1) (n + 1) (by omega) ≫ capAt k b n h :=
  dot_slide_cap rfl (by omega) rfl (by omega) _ _ _ _ _ _

/-- A dot passes a cup on its right. -/
theorem cupAt_dotAt_of_lt (a b n : ℕ) (h : a ≤ n + 2) (h' : b ≤ n + 1) (hab : a < b) :
    cupAt k b (n + 1) h' ≫ dotAt k a (n + 2) h =
      dotAt k a n (by omega) ≫ cupAt k b (n + 1) h' :=
  (gen_interchange .dot .cup (b - a - 1) (n + 1 - b) (by simp [dom]; omega) (by simp [cod]; omega)
    (by omega) (by simp [dom]; omega) rfl rfl (by simp [cod]; omega) _ _ _ _ _ _ _ _).symm

/-- Two dots on one strand vanish. -/
theorem dotAt_dotAt_self (a n : ℕ) (h : a ≤ n) : dotAt k a n h ≫ dotAt k a n h = 0 :=
  dot_dot_self _ _

/-- Dots commute. -/
theorem dotAt_comm (a b n : ℕ) (h : a ≤ n) (h' : b ≤ n) :
    dotAt k a n h ≫ dotAt k b n h' = dotAt k b n h' ≫ dotAt k a n h := by
  have key : ∀ (a b n : ℕ) (h : a ≤ n) (h' : b ≤ n), a < b →
      dotAt k a n h ≫ dotAt k b n h' = dotAt k b n h' ≫ dotAt k a n h := fun a b n h h' hab =>
    gen_interchange .dot .dot (b - a - 1) (n - b) (by simp [dom]; omega) (by simp [cod]; omega)
      (by omega) (by simp [dom]; omega) rfl rfl (by simp [cod]; omega) _ _ _ _ _ _ _ _
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact key a b n h h' hab
  · rfl
  · exact (key b a n h' h hab).symm

/-- The dots on two neighbouring strands add up to the two dotted turnbacks. -/
theorem dotAt_add_dotAt (a n : ℕ) (h : a ≤ n) :
    dotAt k a (n + 1) (by omega) + dotAt k (a + 1) (n + 1) (by omega) =
      dotAt k a (n + 1) (by omega) ≫ capAt k a n h ≫ cupAt k a n h +
        capAt k a n h ≫ cupAt k a n h ≫ dotAt k a (n + 1) (by omega) :=
  neck_cut rfl (by omega) rfl (by omega) _ _ _ _ _ _ _ _

/-- Two caps side by side commute. -/
theorem capAt_capAt (a b n : ℕ) (h : a ≤ n + 2) (h' : b ≤ n) (hab : a ≤ b) :
    capAt k a (n + 2) h ≫ capAt k b n h' =
      capAt k (b + 2) (n + 2) (by omega) ≫ capAt k a n (by omega) :=
  gen_interchange .cap .cap (b - a) (n - b) (by simp [dom]; omega) (by simp [cod]; omega)
    (by omega) (by simp [dom]; omega) (by omega) rfl (by simp [cod]; omega)
    _ _ _ _ _ _ _ _

/-- The turnback on the strands `i` and `i + 1` as a cap below a cup. -/
theorem turnback_eq {n : ℕ} (i : Fin (n + 1)) :
    turnback i = capAt k i n (by omega) ≫ cupAt k i n (by omega) :=
  congrArg₂ (· ≫ ·) (gen_congr rfl (by omega) _ _ _ _) (gen_congr rfl (by omega) _ _ _ _)

end FurtherNotions.AnnularCob
