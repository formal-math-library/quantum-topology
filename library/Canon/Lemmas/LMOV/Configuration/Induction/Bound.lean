/-
The divisibility of the cumulants of configurations.
-/
import Canon.Lemmas.LMOV.Configuration.Flip
import Canon.Lemmas.LMOV.Configuration.Induction.Descent
import Canon.Lemmas.LMOV.Configuration.Markov
import Mathlib.Tactic.Ring

/-!
# The divisibility of the cumulants

With `e = s ^ n - s ^ (-n)`, the cumulant over classes of which `r` are marked is a multiple of
`e ^ (2 r)` when one of them is ordinary, and of `e ^ (2 (r - 1))` when all of them are marked.
Changing a sign gives the smaller configurations of the local identities, and a word that uses
its last letter at most once loses a position.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Configuration.Config.dvd_khat_of_ordinary`: the bound with an ordinary class.
-/

noncomputable section

namespace LMOV.Configuration

open Congruence Cable HeckeAlgebraB

namespace Config

variable {C : Config} {A : Finset ℕ} {a b : ℕ}

/-- All are marked exactly when their number is that of all. -/
theorem markedCount_eq_card (h : ∀ c ∈ A, C.marked c = true) : C.markedCount A = A.card := by
  rw [markedCount, Finset.filter_true_of_mem h]

/-- A marked class counts. -/
theorem markedCount_pos (ha : a ∈ A) (h : C.marked a = true) : 0 < C.markedCount A :=
  Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨ha, h⟩⟩

/-- Two marked classes count twice. -/
theorem two_le_markedCount (ha : a ∈ A) (hb : b ∈ A) (hma : C.marked a = true)
    (hmb : C.marked b = true) (hab : a ≠ b) : 2 ≤ C.markedCount A :=
  Finset.one_lt_card.2 ⟨a, Finset.mem_filter.2 ⟨ha, hma⟩, b, Finset.mem_filter.2 ⟨hb, hmb⟩, hab⟩

/-- The count only sees the marks of the classes. -/
theorem markedCount_congr {C' : Config} (h : ∀ c ∈ A, C'.marked c = C.marked c) :
    C'.markedCount A = C.markedCount A := by
  rw [markedCount, markedCount, Finset.filter_congr fun c hc => by rw [h c hc]]

/-- The count after inserting a marked class. -/
theorem markedCount_insert {c : ℕ} (hc : c ∉ A) (h : C.marked c = true) :
    C.markedCount (insert c A) = C.markedCount A + 1 := by
  rw [markedCount, Finset.filter_insert, if_pos h,
    Finset.card_insert_of_notMem fun h' => hc (Finset.mem_filter.1 h').1, markedCount]

/-- The count after removing a marked class. -/
theorem markedCount_erase (ha : a ∈ A) (h : C.marked a = true) :
    C.markedCount (A.erase a) = C.markedCount A - 1 := by
  rw [markedCount, Finset.filter_erase, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨ha, h⟩),
    markedCount]

/-- The count after removing an ordinary class. -/
theorem markedCount_erase_of_eq_false (h : C.marked a = false) :
    C.markedCount (A.erase a) = C.markedCount A := by
  rw [markedCount, Finset.filter_erase, Finset.erase_eq_of_notMem fun h' => ?_, markedCount]
  rw [(Finset.mem_filter.1 h').2] at h
  exact Bool.noConfusion h

/-- The marks of a merged configuration. -/
theorem merge_marked {u v : List (ℕ × Bool)} {m : Bool} (h : C.marked a = m) (c : ℕ) :
    (C.merge u v a b m).marked c = C.marked c := by
  show (if c = a then m else C.marked c) = C.marked c
  split_ifs with hc
  · rw [hc, h]
  · rfl

/-- The marks of a split configuration. -/
theorem split_marked {u v : List (ℕ × Bool)} {j d c : ℕ} (h : c ≠ d) :
    (C.split u v j d).marked c = C.marked c := if_neg h

/-- The new class of a split configuration. -/
theorem split_marked_self {u v : List (ℕ × Bool)} {j d : ℕ} :
    (C.split u v j d).marked d = C.marked (C.lab j) := if_pos rfl

/-- The class at the last position is left out only by the sets that avoid it. -/
theorem subset_classes_dropTop {m : ℕ} (hk : C.k = m + 1) (hA : A ⊆ C.classes)
    (h : C.lab m ∉ A ∨ ∃ p < m, C.lab p = C.lab m) (w : List (ℕ × Bool)) :
    A ⊆ (C.dropTop w).classes := by
  intro c hc
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (hA hc)
  rw [Finset.mem_range, hk] at hp
  refine (mem_classes_dropTop hk w).2 ?_
  rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp' | rfl
  · exact ⟨p, hp', rfl⟩
  · exact h.resolve_left fun h' => h' hc

variable {R : Type*} [CommRing R] {P : Setting R} {ys ym : Hk P.s (P.n + P.n)}
  {ya ya' : Hk P.s (P.n + 1)} {yf yf' : Hk P.s P.n} {N : ℕ}

/-- The two bounds for a configuration. -/
def IsBounded (P : Setting R) (N : ℕ) (C : Config) : Prop :=
  ∀ A ⊆ C.classes,
    ((∃ c ∈ A, C.marked c = false) → skeinE P.s P.n ^ (2 * C.markedCount A) ∣ C.khat P N A) ∧
      (A.Nonempty → skeinE P.s P.n ^ (2 * (C.markedCount A - 1)) ∣ C.khat P N A)

/-- An error term is as divisible as its order says. -/
theorem IsErrorTerm.dvd {r : ℕ} {x : R} (hx : C.IsErrorTerm P N r x)
    (IH : ∀ C' : Config, C'.IsValid → C'.strands P.n C'.classes ≤ N → C'.Smaller C →
      IsBounded P N C') :
    skeinE P.s P.n ^ (2 * r) ∣ x := by
  refine Submodule.span_induction ?_ (dvd_zero _) (fun _ _ _ _ => dvd_add)
    (fun c _ _ h => h.mul_left c) hx
  rintro _ ⟨C', A, hC', hlt, hN', hA, hord, rfl, rfl⟩
  exact ((IH C' hC' hN' (Or.inl hlt)) A hA).1 hord

/-- The two divisibilities by powers of the same element add. -/
private theorem dvd_pred {e x : R} {r : ℕ} (h : e ^ (2 * r) ∣ x) :
    e ^ (2 * (r - 1)) ∣ x :=
  (pow_dvd_pow e (by omega)).trans h

/-- A change of a positive sign keeps the bounds. -/
theorem flip_dvd (hL : P.HasLocal ys ym ya ya' yf yf') (hC : C.IsValid)
    (hN : C.strands P.n C.classes ≤ N) {u v : List (ℕ × Bool)} {i : ℕ}
    (hw : C.word = u ++ (i, true) :: v)
    (IH : ∀ C' : Config, C'.IsValid → C'.strands P.n C'.classes ≤ N → C'.Smaller C →
      IsBounded P N C')
    (hA : A ⊆ C.classes) :
    ((∃ c ∈ A, C.marked c = false) → skeinE P.s P.n ^ (2 * C.markedCount A) ∣
        C.khat P N A - (C.withWord (u ++ (i, false) :: v)).khat P N A) ∧
      skeinE P.s P.n ^ (2 * (C.markedCount A - 1)) ∣
        C.khat P N A - (C.withWord (u ++ (i, false) :: v)).khat P N A := by
  obtain ⟨a, ha⟩ : ∃ a, sizesAfter u C.lab i = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, sizesAfter u C.lab (i + 1) = b := ⟨_, rfl⟩
  by_cases hab : a ∈ A ∧ b ∈ A
  swap
  · rw [khat_flip_of_notMem hC hN hw (by rw [ha, hb]; exact hab), sub_self]
    exact ⟨fun _ => dvd_zero _, dvd_zero _⟩
  obtain ⟨haA, hbA⟩ := hab
  have hlen : (u ++ v).length < C.word.length := by simp [hw]
  cases hma : C.marked a <;> cases hmb : C.marked b
  · -- two ordinary classes
    rw [khat_flip_ordinary hC hN hw ha hb haA hbA hma hmb]
    obtain ⟨hv, hcl, hst, hmp⟩ := hC.merge hw ha hb (Or.inr rfl) ⟨hma, hmb⟩
    have hA' : (if a = b then A else A.erase b) ⊆ (C.merge u v a b false).classes := by
      rw [hcl]
      split_ifs
      · exact hA
      · exact Finset.erase_subset_erase _ hA
    have hcount : (C.merge u v a b false).markedCount (if a = b then A else A.erase b) =
        C.markedCount A := by
      rw [markedCount_congr fun c _ => merge_marked hma c]
      split_ifs
      · rfl
      · exact markedCount_erase_of_eq_false hmb
    have hmem : a ∈ (if a = b then A else A.erase b) := by
      split_ifs with h
      · exact haA
      · exact Finset.mem_erase.2 ⟨h, haA⟩
    have := ((IH _ hv (by rw [hst]; exact hN)
      (Or.inr ⟨hmp.le, Or.inr ⟨le_rfl, hlen⟩⟩)) _ hA').1
        ⟨a, hmem, (merge_marked hma a).trans hma⟩
    rw [hcount] at this
    exact ⟨fun _ => this.mul_left _, dvd_pred (this.mul_left _)⟩
  · -- an ordinary and a marked class
    obtain ⟨E, hE, -, hΔ⟩ := khat_flip_arc hL hC hN hA hw ha hb haA hbA
      (by rw [hma, hmb]; decide)
    have hm := markedCount_pos hbA hmb
    have key : skeinE P.s P.n ^ (2 * C.markedCount A) ∣ skeinE P.s P.n ^ 2 * E := by
      rw [show 2 * C.markedCount A = 2 + 2 * (C.markedCount A - 1) by omega, pow_add]
      exact mul_dvd_mul_left _ (hE.dvd IH)
    rw [hΔ]
    exact ⟨fun _ => key, dvd_pred key⟩
  · -- a marked and an ordinary class
    obtain ⟨E, hE, -, hΔ⟩ := khat_flip_arc hL hC hN hA hw ha hb haA hbA
      (by rw [hma, hmb]; decide)
    have hm := markedCount_pos haA hma
    have key : skeinE P.s P.n ^ (2 * C.markedCount A) ∣ skeinE P.s P.n ^ 2 * E := by
      rw [show 2 * C.markedCount A = 2 + 2 * (C.markedCount A - 1) by omega, pow_add]
      exact mul_dvd_mul_left _ (hE.dvd IH)
    rw [hΔ]
    exact ⟨fun _ => key, dvd_pred key⟩
  rcases eq_or_ne a b with rfl | hne
  · -- a self-crossing
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset C.classes
    obtain ⟨E, hE, -, hΔ⟩ := khat_flip_self hL hC hN hA hw ha hb haA hma hc
    obtain ⟨hv, hcl, hst, hmp⟩ := hC.split hw ha hb hma hc
    have hIH := IH _ hv (by rw [hst]; exact hN) (Or.inr ⟨hmp.le, Or.inr ⟨le_rfl, hlen⟩⟩)
    generalize hC₀ : C.split u v (wordPerm u (i + 1)) c = C₀ at hΔ hcl hIH
    have hmc : ∀ d ∈ A, C₀.marked d = C.marked d := fun d hd => by
      rw [← hC₀]
      exact split_marked fun h => hc (h ▸ hA hd)
    have hcc : C₀.marked c = true := by
      rw [← hC₀, split_marked_self, show C.lab (wordPerm u (i + 1)) = a by
        rw [← hb, sizesAfter_eq]; rfl, hma]
    have hcA : c ∉ A := fun h => hc (hA h)
    have hm := markedCount_pos haA hma
    have hE' : skeinE P.s P.n ^ (2 * C.markedCount A) ∣ skeinE P.s P.n ^ 2 * E := by
      rw [show 2 * C.markedCount A = 2 + 2 * (C.markedCount A - 1) by omega, pow_add]
      exact mul_dvd_mul_left _ (hE.dvd IH)
    have hfirst : skeinE P.s P.n ^ (2 * C.markedCount A) ∣ C₀.khat P N (insert c A) := by
      have := (hIH (insert c A) (by rw [hcl]; exact Finset.insert_subset_insert _ hA)).2
        (Finset.insert_nonempty _ _)
      rwa [markedCount_insert hcA hcc, markedCount_congr hmc, Nat.add_sub_cancel] at this
    have hprod : ∀ T ∈ (A.erase a).powerset,
        ((∃ d ∈ A, C.marked d = false) → skeinE P.s P.n ^ (2 * C.markedCount A) ∣
          C₀.khat P N (insert a T) * C₀.khat P N (insert c (A.erase a \ T))) ∧
        skeinE P.s P.n ^ (2 * (C.markedCount A - 1)) ∣
          C₀.khat P N (insert a T) * C₀.khat P N (insert c (A.erase a \ T)) := by
      intro T hT
      rw [Finset.mem_powerset] at hT
      have haT : a ∉ T := fun h => Finset.notMem_erase a A (hT h)
      have hcT : c ∉ A.erase a \ T := fun h =>
        hcA (Finset.mem_of_mem_erase (Finset.mem_sdiff.1 h).1)
      have hTA : T ⊆ A := hT.trans (Finset.erase_subset _ _)
      have hDA : A.erase a \ T ⊆ A := Finset.sdiff_subset.trans (Finset.erase_subset _ _)
      have hs1 : insert a T ⊆ C₀.classes := by
        rw [hcl]
        exact (Finset.insert_subset haA hTA).trans (hA.trans (Finset.subset_insert _ _))
      have hs2 : insert c (A.erase a \ T) ⊆ C₀.classes := by
        rw [hcl]
        exact Finset.insert_subset_insert _ (hDA.trans hA)
      obtain ⟨h1o, h1⟩ := hIH _ hs1
      obtain ⟨h2o, h2⟩ := hIH _ hs2
      have c1 : C₀.markedCount (insert a T) = C.markedCount T + 1 := by
        rw [markedCount_insert haT ((hmc a haA).trans hma),
          markedCount_congr fun d hd => hmc d (hTA hd)]
      have c2 : C₀.markedCount (insert c (A.erase a \ T)) =
          C.markedCount (A.erase a \ T) + 1 := by
        rw [markedCount_insert hcT hcc, markedCount_congr fun d hd => hmc d (hDA hd)]
      have c3 : C.markedCount T + C.markedCount (A.erase a \ T) = C.markedCount A - 1 := by
        rw [← markedCount_erase haA hma, markedCount, markedCount, markedCount,
          ← Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono
            (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
          ← Finset.filter_union, Finset.union_sdiff_of_subset hT]
      rw [c1, Nat.add_sub_cancel] at h1
      rw [c2, Nat.add_sub_cancel] at h2
      have b1 := h1 (Finset.insert_nonempty _ _)
      have b2 := h2 (Finset.insert_nonempty _ _)
      refine ⟨fun ⟨d, hd, hd'⟩ => ?_, ?_⟩
      · have hda : d ≠ a := fun h => by rw [h, hma] at hd'; exact Bool.noConfusion hd'
        rw [show 2 * C.markedCount A =
          2 * (C.markedCount T + C.markedCount (A.erase a \ T) + 1) by omega]
        by_cases hdT : d ∈ T
        · rw [c1] at h1o
          have := mul_dvd_mul (h1o ⟨d, Finset.mem_insert_of_mem hdT,
            (hmc d hd).trans hd'⟩) b2
          rwa [← pow_add, show 2 * (C.markedCount T + 1) + 2 * C.markedCount (A.erase a \ T) =
            2 * (C.markedCount T + C.markedCount (A.erase a \ T) + 1) by omega] at this
        · rw [c2] at h2o
          have := mul_dvd_mul b1 (h2o ⟨d, Finset.mem_insert_of_mem (Finset.mem_sdiff.2
            ⟨Finset.mem_erase.2 ⟨hda, hd⟩, hdT⟩), (hmc d hd).trans hd'⟩)
          rwa [← pow_add, show 2 * C.markedCount T + 2 * (C.markedCount (A.erase a \ T) + 1) =
            2 * (C.markedCount T + C.markedCount (A.erase a \ T) + 1) by omega] at this
      · rw [← c3, mul_add, pow_add]
        exact mul_dvd_mul b1 b2
    rw [hΔ]
    exact ⟨fun ho => dvd_add (dvd_add hfirst (Finset.dvd_sum fun T hT => (hprod T hT).1 ho)) hE',
      dvd_add (dvd_add (dvd_pred hfirst) (Finset.dvd_sum fun T hT => (hprod T hT).2))
        (dvd_pred hE')⟩
  · -- a crossing of two marked classes
    obtain ⟨E, hE, -, hΔ⟩ := khat_flip_mixed hL hC hN hA hw ha hb haA hbA hma hmb hne
    obtain ⟨hv, hcl, hst, hmp⟩ := hC.merge hw ha hb (Or.inl hne) ⟨hma, hmb⟩
    rw [if_neg hne] at hcl
    obtain ⟨hmo, hmp'⟩ := (IH _ hv (by rw [hst]; exact hN)
      (Or.inr ⟨hmp.le, Or.inr ⟨le_rfl, hlen⟩⟩)) (A.erase b)
        (by rw [hcl]; exact Finset.erase_subset_erase _ hA)
    rw [markedCount_congr fun c _ => merge_marked hma c, markedCount_erase hbA hmb] at hmo hmp'
    have hm := two_le_markedCount haA hbA hma hmb hne
    have hE' : skeinE P.s P.n ^ (2 * C.markedCount A) ∣ skeinE P.s P.n ^ 4 * E := by
      rw [show 2 * C.markedCount A = 4 + 2 * (C.markedCount A - 2) by omega, pow_add]
      exact mul_dvd_mul_left _ (hE.dvd IH)
    rw [hΔ, mul_assoc (P.n : R)]
    refine ⟨fun ⟨d, hd, hd'⟩ => dvd_add (dvd_mul_of_dvd_right ?_ _) hE',
      dvd_add (dvd_mul_of_dvd_right ?_ _) (dvd_pred hE')⟩
    · rw [show 2 * C.markedCount A = 2 + 2 * (C.markedCount A - 1) by omega, pow_add]
      refine mul_dvd_mul_left _ (hmo ⟨d, Finset.mem_erase.2 ⟨fun h => ?_, hd⟩, ?_⟩)
      · rw [h, hmb] at hd'
        exact Bool.noConfusion hd'
      · exact (merge_marked hma d).trans hd'
    · rw [show 2 * (C.markedCount A - 1) = 2 + 2 * (C.markedCount A - 1 - 1) by omega, pow_add]
      exact mul_dvd_mul_left _ (hmp' ⟨a, Finset.mem_erase.2 ⟨hne, haA⟩⟩)

/-- The bounds of all configurations. -/
theorem isBounded (hP : P.IsStandard) (hL : P.HasLocal ys ym ya ya' yf yf') :
    ∀ C : Config, C.IsValid → C.strands P.n C.classes ≤ N → IsBounded P N C := by
  refine descent_induction ?_ ?_ ?_ ?_ ?_
  · intro C hk A hA
    have : A = ∅ := Finset.subset_empty.1 (hA.trans (by simp [classes, hk]))
    subst this
    exact ⟨fun ⟨_, h, _⟩ => absurd h (Finset.notMem_empty _),
      fun h => absurd h Finset.not_nonempty_empty⟩
  · intro C w hC hN h ih A hA
    rw [← khat_withWord_move P hC h hN A]
    exact ih A hA
  · intro C u v i σ hC hN hw IH ih A hA
    obtain ⟨ho, hp⟩ := ih A hA
    cases σ
    · have hC' : (C.withWord (u ++ (i, true) :: v)).IsValid :=
        hC.withWord_flip (hw ▸ .flip u v i false)
      have := flip_dvd (C := C.withWord (u ++ (i, true) :: v)) hL hC' hN rfl
        (fun C' hC'' hN'' h => IH C' hC'' hN'' (h.imp_right (And.imp_right (Or.imp_right
          (And.imp_right fun h => by simpa [withWord, hw] using h))))) hA
      rw [show (C.withWord (u ++ (i, true) :: v)).withWord (u ++ (i, false) :: v) = C by
        rw [← hw]; rfl] at this
      exact ⟨fun h => (dvd_sub_right (ho h)).1 (this.1 h),
        fun h => (dvd_sub_right (hp h)).1 this.2⟩
    · have := flip_dvd hL hC hN hw IH hA
      exact ⟨fun h => (dvd_sub_left (ho h)).1 (this.1 h),
        fun h => (dvd_sub_left (hp h)).1 this.2⟩
  · intro C m u v σ hC hN hk hw hu hv IH A hA
    obtain ⟨hval, hcl⟩ := hC.dropTop_once hk hw hu hv
    obtain ⟨ho, hp⟩ := IH _ hval ((C.strands_dropTop_le _ _).trans hN) (smaller_dropTop hk _) A
      (hcl ▸ hA)
    by_cases ha : C.lab m ∈ A
    swap
    · rw [khat_kink_of_notMem hP hC hk hN hw hu hv ha]
      exact ⟨ho, hp⟩
    cases hm : C.marked (C.lab m)
    · rw [khat_kink_ordinary hP hC hk hN hw hu hv ha hm]
      exact ⟨fun h => (ho h).mul_left _, fun h => (hp h).mul_left _⟩
    · obtain ⟨E, hE, -, hk'⟩ := khat_kink_marked hP hL hC hk hN hA hw hu hv ha hm
      have hpos := markedCount_pos ha hm
      have hE' : skeinE P.s P.n ^ (2 * C.markedCount A) ∣ skeinE P.s P.n ^ 2 * E := by
        rw [show 2 * C.markedCount A = 2 + 2 * (C.markedCount A - 1) by omega, pow_add]
        exact mul_dvd_mul_left _ (hE.dvd IH)
      rw [hk']
      exact ⟨fun h => (dvd_add (ho h) hE').mul_left _,
        fun h => (dvd_add (hp h) (dvd_pred hE')).mul_left _⟩
  · intro C m hC hN hk hw IH A hA
    have hrec := IH _ (hC.dropTop hk hw) ((C.strands_dropTop_le _ _).trans hN)
      (smaller_dropTop hk _) A
    by_cases ha : C.lab m ∈ A
    swap
    · rw [khat_free_of_notMem hk hN hw ha]
      exact hrec (subset_classes_dropTop hk hA (Or.inl ha) _)
    by_cases hp : ∃ p < m, C.lab p = C.lab m
    · obtain ⟨p, hp1, hp2⟩ := hp
      obtain ⟨ho, hp'⟩ := hrec (subset_classes_dropTop hk hA (Or.inr ⟨p, hp1, hp2⟩) _)
      rw [khat_free_mul hC hk hw ha hp1 hp2]
      exact ⟨fun h => (ho h).mul_left _, fun h => (hp' h).mul_left _⟩
    push Not at hp
    rcases eq_or_ne A {C.lab m} with rfl | hne
    · refine ⟨fun ⟨c, hc, hc'⟩ => ?_, fun _ => ?_⟩
      · rw [Finset.mem_singleton] at hc
        subst hc
        have : C.markedCount {C.lab m} = 0 := by
          simp [markedCount, Finset.filter_singleton, hc']
        rw [this, mul_zero, pow_zero]
        exact one_dvd _
      · have : C.markedCount {C.lab m} ≤ 1 :=
          (Finset.card_filter_le _ _).trans (Finset.card_singleton _).le
        rw [show 2 * (C.markedCount {C.lab m} - 1) = 0 by omega, pow_zero]
        exact one_dvd _
    · rw [khat_free_of_forall_ne hk hN hw ha hp hne]
      exact ⟨fun _ => dvd_zero _, fun _ => dvd_zero _⟩

/-- **With an ordinary class among them the cumulant of `r` marked classes is a multiple of
`e ^ (2 r)`.** -/
theorem dvd_khat_of_ordinary (hP : P.IsStandard) (hL : P.HasLocal ys ym ya ya' yf yf')
    (hC : C.IsValid) (hN : C.strands P.n C.classes ≤ N) (hA : A ⊆ C.classes)
    (h : ∃ c ∈ A, C.marked c = false) :
    skeinE P.s P.n ^ (2 * C.markedCount A) ∣ C.khat P N A :=
  (isBounded hP hL C hC hN A hA).1 h

end Config

end LMOV.Configuration
