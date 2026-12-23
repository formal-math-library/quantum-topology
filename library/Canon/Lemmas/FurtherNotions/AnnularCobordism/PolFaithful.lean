import Canon.Lemmas.FoamCategories.Kirby.PolValues
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Positions

/-!
# The polynomial representation of the dotted Temperley–Lieb category is faithful

Over a field of characteristic zero a morphism of the dotted Temperley–Lieb category is determined
by its action on the tensor powers of the two-dimensional space. The proof folds a morphism until
no strand is left above it. Such a morphism is a combination of caps on top of other morphisms and
of a row of dotted caps. The caps are seen by the cups below them, by induction on the number of
strands, and the symmetriser, which kills all caps, separates the row of dotted caps.

## Main results

* `FurtherNotions.AnnularCob.isCapped`: a morphism without strands above it is a combination of caps
  and of the row of dotted caps.
* `FurtherNotions.AnnularCob.eq_zero_of_ideal`: an ideal without multiples of the rows is zero.
* `FurtherNotions.AnnularCob.eq_zero_of_pol_map_eq_zero`, `FurtherNotions.AnnularCob.pol_faithful`: the
  representation is faithful.
-/

noncomputable section

namespace FurtherNotions.AnnularCob

open CategoryTheory PresentedBicategory FoamCat FoamCat.DottedTL

variable {k : Type} [CommRing k]

/-- One more strand on the left. -/
theorem word_succ (n : ℕ) : word 1 ++ word n ++ [] = word (n + 1) :=
  List.append_nil _

/-- One more strand on the left of a morphism. -/
def beside {n m : ℕ} (f : obj k n ⟶ obj k m) : obj k (n + 1) ⟶ obj k (m + 1) :=
  Hom₂.whisker (word 1) [] rfl (word_succ n) (word_succ m) f

/-- A generator beside one more strand on the left. -/
theorem beside_gen {n m : ℕ} (g : DottedTLGen) (a b : ℕ) (hn : a + g.dom + b = n)
    (hm : a + g.cod + b = m) (hn' : a + 1 + g.dom + b = n + 1) (hm' : a + 1 + g.cod + b = m + 1) :
    beside (gen (k := k) g a b hn hm) = gen g (a + 1) b hn' hm' := by
  refine (Hom₂.whisker_mk (word 1) [] rfl (word_succ n) (word_succ m) _).trans (Hom₂.mk_congr ?_)
  rw [diagram, whisk_prod]
  simp [diagram, layer, word, List.replicate_succ]

/-- A strand beside a composite. -/
theorem beside_comp {n m p : ℕ} (f : obj k n ⟶ obj k m) (g : obj k m ⟶ obj k p) :
    beside (f ≫ g) = beside f ≫ beside g :=
  Hom₂.whisker_comp (word 1) [] rfl (word_succ n) (word_succ m) (word_succ p) f g

/-- A strand beside parallel strands. -/
theorem beside_id (n : ℕ) : beside (𝟙 (obj k n)) = 𝟙 (obj k (n + 1)) :=
  (Hom₂.whisker_mk (word 1) [] rfl (word_succ n) (word_succ n) _).trans (Hom₂.mk_congr (map_one _))

/-- A strand beside a sum. -/
theorem beside_add {n m : ℕ} (f g : obj k n ⟶ obj k m) : beside (f + g) = beside f + beside g :=
  Hom₂.whisker_add (word 1) [] rfl (word_succ n) (word_succ m) f g

/-- A strand beside a multiple. -/
theorem beside_smul {n m : ℕ} (c : k) (f : obj k n ⟶ obj k m) : beside (c • f) = c • beside f :=
  Hom₂.whisker_smul (word 1) [] rfl (word_succ n) (word_succ m) c f

/-- A strand beside the zero morphism. -/
theorem beside_zero (n m : ℕ) : beside (0 : obj k n ⟶ obj k m) = 0 := by
  rw [← zero_smul k (0 : obj k n ⟶ obj k m), beside_smul, zero_smul]

/-- The polynomial representation of a morphism with one more strand on its left acts on both
parts of a vector. -/
theorem slice_beside {n m : ℕ} (f : obj k n ⟶ obj k m) (F : (pol k).obj (obj k (n + 1)))
    (s : Bool) : slice ((pol k).map (beside f) F) s = (pol k).map f (slice F s) := by
  induction f using hom_induction with
  | id n => rw [beside_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]; rfl
  | zero n m => rw [beside_zero, Functor.map_zero, Functor.map_zero]; rfl
  | add n m f g hf hg =>
    rw [beside_add, Functor.map_add, Functor.map_add]
    exact congrArg₂ (· + ·) (hf F) (hg F)
  | smul n m c f hf =>
    rw [beside_smul, Functor.map_smul, Functor.map_smul]
    exact congrArg (c • ·) (hf F)
  | gen n n' m g a b hn hn' f hf =>
    rw [beside_comp, beside_gen g a b hn hn' (by omega) (by omega), Functor.map_comp,
      Functor.map_comp, ConcreteCategory.comp_apply, hf, slice_gen_succ g a b hn hn',
      ConcreteCategory.comp_apply]

section Positions

open DottedTLGen

/-- A row of dotted caps on neighbouring strands; zero for an odd number of strands. -/
def dottedRow (k : Type) [CommRing k] : ∀ n : ℕ, obj k n ⟶ obj k 0
  | 0 => 𝟙 _
  | 1 => 0
  | n + 2 => dotAt k 0 (n + 1) (Nat.zero_le _) ≫ capAt k 0 n (Nat.zero_le n) ≫ dottedRow k n

/-- Dots kill the row of dotted caps. -/
theorem dotAt_dottedRow (a n : ℕ) (h : a ≤ n) : dotAt k a n h ≫ dottedRow k (n + 1) = 0 := by
  induction n using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    match n, a with
    | 0, _ => exact Limits.comp_zero
    | n + 1, 0 =>
      rw [dottedRow, reassoc_of% dotAt_dotAt_self (k := k), Limits.zero_comp]
    | n + 1, 1 =>
      rw [dottedRow, reassoc_of% dotAt_comm (k := k) 1 0, ← reassoc_of% dotAt_capAt_self (k := k) 0,
        reassoc_of% dotAt_dotAt_self (k := k), Limits.zero_comp]
    | 1, a + 2 => omega
    | n + 2, a + 2 =>
      rw [dottedRow, reassoc_of% dotAt_comm (k := k) (a + 2) 0,
        reassoc_of% dotAt_capAt_of_gt (k := k) a 0 n (by omega) (Nat.zero_le _) (Nat.zero_le _),
        ih n (by omega), Limits.comp_zero, Limits.comp_zero]

/-- Combinations of the row of dotted caps and of morphisms that start with a cap. -/
inductive IsCapped : ∀ n : ℕ, (obj k n ⟶ obj k 0) → Prop
  /-- The row of dotted caps. -/
  | row (n : ℕ) : IsCapped n (dottedRow k n)
  /-- One more cap. -/
  | cap {n : ℕ} (a : ℕ) (h : a ≤ n) {f : obj k n ⟶ obj k 0} (hf : IsCapped n f) :
    IsCapped (n + 2) (capAt k a n h ≫ f)
  /-- Sums. -/
  | add {n : ℕ} {f g : obj k n ⟶ obj k 0} (hf : IsCapped n f) (hg : IsCapped n g) :
    IsCapped n (f + g)
  /-- Multiples. -/
  | smul {n : ℕ} (c : k) {f : obj k n ⟶ obj k 0} (hf : IsCapped n f) : IsCapped n (c • f)

/-- The zero morphism is such a combination. -/
theorem IsCapped.zero (n : ℕ) : IsCapped n (0 : obj k n ⟶ obj k 0) := by
  rw [← zero_smul k (dottedRow k n)]
  exact (row n).smul 0

/-- A dotted cap on the first two strands. -/
theorem IsCapped.dottedCap {n : ℕ} {f : obj k n ⟶ obj k 0} (hf : IsCapped n f) :
    IsCapped (n + 2) (dotAt k 0 (n + 1) (Nat.zero_le _) ≫ capAt k 0 n (Nat.zero_le n) ≫ f) := by
  induction hf with
  | row n => exact row (n + 2)
  | @cap n a h f hf ih =>
    rw [reassoc_of% capAt_capAt (k := k) 0 a n (Nat.zero_le _) h (Nat.zero_le a),
      reassoc_of% dotAt_capAt_of_lt (k := k) 0 (a + 2) (n + 1) (Nat.zero_le _) (by omega)
        (by omega)]
    exact ih.cap (a + 2) (by omega)
  | add hf hg ihf ihg =>
    rw [Preadditive.comp_add, Preadditive.comp_add]
    exact ihf.add ihg
  | smul c hf ih =>
    rw [Linear.comp_smul, Linear.comp_smul]
    exact ih.smul c

/-- The difference of two combinations. -/
theorem IsCapped.sub {n : ℕ} {f g : obj k n ⟶ obj k 0} (hf : IsCapped n f) (hg : IsCapped n g) :
    IsCapped n (f - g) := by
  rw [sub_eq_add_neg, ← neg_one_smul k g]
  exact hf.add (hg.smul _)

/-- A dotted cap on any two neighbouring strands. -/
theorem IsCapped.dottedCapAt {n : ℕ} {f : obj k n ⟶ obj k 0} (hf : IsCapped n f)
    (hdot : ∀ (a b : ℕ) (h₁ : a + DottedTLGen.dot.dom + b = n)
      (h₂ : a + DottedTLGen.dot.cod + b = n), IsCapped n (gen .dot a b h₁ h₂ ≫ f))
    (a : ℕ) (h : a ≤ n) : IsCapped (n + 2) (dotAt k a (n + 1) (by omega) ≫ capAt k a n h ≫ f) := by
  induction a with
  | zero => exact hf.dottedCap
  | succ a ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hd : IsCapped (m + 1) (dotAt k a m (by omega) ≫ f) := hdot _ _ _ _
    have key := congrArg (· ≫ capAt k (a + 1) (m + 1) h ≫ f)
      (dotAt_add_dotAt (k := k) a (m + 1) (by omega))
    simp only [Preadditive.add_comp, Category.assoc] at key
    rw [reassoc_of% cupAt_capAt_succ (k := k) a (m + 1) (by omega) h,
      reassoc_of% dotAt_capAt_of_lt (k := k) a (a + 1) m (by omega) h (by omega),
      reassoc_of% cupAt_capAt_succ (k := k) a (m + 1) (by omega) h, ← eq_sub_iff_add_eq'] at key
    rw [key]
    exact ((ih (by omega)).add (hd.cap a (by omega))).sub (hd.cap (a + 1) h)

/-- **Dots keep the combinations of caps and of the row of dotted caps.** -/
theorem IsCapped.dot {n : ℕ} {f : obj k n ⟶ obj k 0} (hf : IsCapped n f) :
    ∀ (a b : ℕ) (h₁ : a + DottedTLGen.dot.dom + b = n)
      (h₂ : a + DottedTLGen.dot.cod + b = n), IsCapped n (gen .dot a b h₁ h₂ ≫ f) := by
  induction hf with
  | row n =>
    intro a b h₁ h₂
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp [dom] at h₁; omega⟩
    rw [show gen .dot a b h₁ h₂ = dotAt k a m (by simp [dom] at h₁; omega) from
      gen_congr rfl (by simp [dom] at h₁; omega) _ _ _ _, dotAt_dottedRow]
    exact zero _
  | @cap n c h f hf ih =>
    intro a b h₁ h₂
    have ha : a ≤ n + 1 := by simp [dom] at h₁; omega
    rw [show gen .dot a b h₁ h₂ = dotAt k a (n + 1) ha from
      gen_congr rfl (by simp [dom] at h₁; omega) _ _ _ _]
    rcases lt_or_ge a c with hac | hac
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [reassoc_of% dotAt_capAt_of_lt (k := k) a c m (by omega) h hac]
      exact (ih _ _ _ _).cap c h
    rcases Nat.lt_or_ge a (c + 2) with hac' | hac'
    · obtain rfl | rfl : a = c ∨ a = c + 1 := by omega
      · exact hf.dottedCapAt ih a h
      · rw [← reassoc_of% dotAt_capAt_self (k := k) c n h]
        exact hf.dottedCapAt ih c h
    · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [reassoc_of% dotAt_capAt_of_gt (k := k) a c m (by omega) h (by omega)]
      exact (ih _ _ _ _).cap c h
  | add hf hg ihf ihg =>
    intro a b h₁ h₂
    rw [Preadditive.comp_add]
    exact (ihf a b h₁ h₂).add (ihg a b h₁ h₂)
  | smul c hf ih =>
    intro a b h₁ h₂
    rw [Linear.comp_smul]
    exact (ih a b h₁ h₂).smul c

end Positions

section Field

variable {k : Type} [Field k] [CharZero k]

/-- A dotted circle vanishes. -/
theorem cupAt_dotAt_capAt (a n : ℕ) (h : a ≤ n) :
    cupAt k a n h ≫ dotAt k a (n + 1) (by omega) ≫ capAt k a n h = 0 := by
  have key := congrArg (fun f => cupAt k a n h ≫ f ≫ capAt k a n h)
    (dotAt_add_dotAt (k := k) a n h)
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
    ← dotAt_capAt_self (k := k) a n h] at key
  rw [cupAt_capAt_self, reassoc_of% cupAt_capAt_self (k := k) a n h] at key
  simp only [Linear.comp_smul, Category.comp_id, Linear.smul_comp, Category.id_comp] at key
  rw [← two_smul k, ← two_smul k ((2 : k) • _), smul_smul, ← sub_eq_zero, ← sub_smul,
    smul_eq_zero] at key
  exact key.resolve_left (by norm_num)

/-- **Cups kill the row of dotted caps.** -/
theorem cupAt_dottedRow (a n : ℕ) (h : a ≤ n) : cupAt k a n h ≫ dottedRow k (n + 2) = 0 := by
  induction n using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    rw [dottedRow]
    match n, a with
    | n, 0 =>
      rw [reassoc_of% cupAt_dotAt_capAt (k := k) 0 n h, Limits.zero_comp]
    | 0, a + 1 => omega
    | n + 1, 1 =>
      rw [reassoc_of% cupAt_dotAt_of_lt (k := k) 0 1 n (Nat.zero_le _) h one_pos,
        reassoc_of% cupAt_succ_capAt (k := k) 0 (n + 1) (Nat.zero_le _) h, dotAt_dottedRow]
    | 1, a + 2 => omega
    | n + 2, a + 2 =>
      rw [reassoc_of% cupAt_dotAt_of_lt (k := k) 0 (a + 2) (n + 1) (Nat.zero_le _) h (by omega),
        reassoc_of% cupAt_capAt_of_gt (k := k) a 0 n (by omega) (Nat.zero_le _) (Nat.zero_le _),
        ih n (by omega), Limits.comp_zero, Limits.comp_zero]

/-- **Cups keep the combinations of caps and of the row of dotted caps.** -/
theorem IsCapped.cup {n : ℕ} {f : obj k n ⟶ obj k 0} (hf : IsCapped n f) :
    ∀ (m a b : ℕ) (h₁ : a + DottedTLGen.cup.dom + b = m)
      (h₂ : a + DottedTLGen.cup.cod + b = n), IsCapped m (gen .cup a b h₁ h₂ ≫ f) := by
  induction hf with
  | row n =>
    intro m a b h₁ h₂
    obtain rfl : n = m + 2 := by simp [DottedTLGen.dom, DottedTLGen.cod] at h₁ h₂; omega
    rw [show gen .cup a b h₁ h₂ = cupAt k a m (by simp [DottedTLGen.dom] at h₁; omega) from
      gen_congr rfl (by simp [DottedTLGen.dom] at h₁; omega) _ _ _ _, cupAt_dottedRow]
    exact .zero _
  | @cap n c h f hf ih =>
    intro m a b h₁ h₂
    obtain rfl : n = m := by simp [DottedTLGen.dom, DottedTLGen.cod] at h₁ h₂; omega
    have ha : a ≤ n := by simp [DottedTLGen.dom] at h₁; omega
    rw [show gen .cup a b h₁ h₂ = cupAt k a n ha from
      gen_congr rfl (by simp [DottedTLGen.dom] at h₁; omega) _ _ _ _]
    rcases lt_trichotomy a c with hac | rfl | hac
    · obtain rfl | hac : c = a + 1 ∨ a + 2 ≤ c := by omega
      · rw [reassoc_of% cupAt_capAt_succ (k := k) a n ha h]
        exact hf
      · obtain ⟨c, rfl⟩ : ∃ c', c = c' + 2 := ⟨c - 2, by omega⟩
        obtain ⟨n, rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
        rw [reassoc_of% cupAt_capAt_of_lt (k := k) a c n ha h (by omega)]
        exact (ih _ _ _ _ _).cap c _
    · rw [reassoc_of% cupAt_capAt_self (k := k) a n h, Linear.smul_comp, Category.id_comp]
      exact hf.smul _
    · obtain rfl | hac : a = c + 1 ∨ c + 2 ≤ a := by omega
      · rw [reassoc_of% cupAt_succ_capAt (k := k) c n h ha]
        exact hf
      · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
        obtain ⟨n, rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
        rw [reassoc_of% cupAt_capAt_of_gt (k := k) a c n ha h (by omega)]
        exact (ih _ _ _ _ _).cap c _
  | add hf hg ihf ihg =>
    intro m a b h₁ h₂
    rw [Preadditive.comp_add]
    exact (ihf m a b h₁ h₂).add (ihg m a b h₁ h₂)
  | smul c hf ih =>
    intro m a b h₁ h₂
    rw [Linear.comp_smul]
    exact (ih m a b h₁ h₂).smul c

/-- **Every morphism without strands above it is a combination of caps and of the row of dotted
caps.** -/
theorem isCapped {n : ℕ} (f : obj k n ⟶ obj k 0) : IsCapped n f := by
  have key : ∀ {n m : ℕ} (f : obj k n ⟶ obj k m) (h : m = 0),
      IsCapped n (f ≫ eqToHom (congrArg (obj k) h)) := by
    intro n m f
    induction f using hom_induction with
    | id n =>
      rintro rfl
      rw [eqToHom_refl, Category.comp_id]
      exact .row 0
    | zero n m =>
      intro h
      rw [Limits.zero_comp]
      exact .zero n
    | add n m f g hf hg =>
      intro h
      rw [Preadditive.add_comp]
      exact (hf h).add (hg h)
    | smul n m c f hf =>
      intro h
      rw [Linear.smul_comp]
      exact (hf h).smul c
    | gen n n' m g a b hn hn' f hf =>
      intro h
      rw [Category.assoc]
      rcases g with _ | _ | _
      · obtain rfl : n = n' := hn.symm.trans hn'
        exact (hf h).dot a b hn hn'
      · exact (hf h).cup n a b hn hn'
      · obtain rfl : n = n' + 2 := by simp [DottedTLGen.dom, DottedTLGen.cod] at hn hn'; omega
        rw [show gen .cap a b hn hn' = capAt k a n' (by simp [DottedTLGen.cod] at hn'; omega) from
          gen_congr rfl (by simp [DottedTLGen.cod] at hn'; omega) _ _ _ _]
        exact (hf h).cap a _
  have := key f rfl
  rwa [eqToHom_refl, Category.comp_id] at this

/-- Killing all caps leaves a multiple of the row of dotted caps. -/
theorem exists_comp_eq_smul {n : ℕ} (f : obj k n ⟶ obj k 0) :
    ∃ c : k, ∀ p : obj k n ⟶ obj k n,
      (∀ (m a b : ℕ) (h₁ : a + DottedTLGen.cap.dom + b = n) (h₂ : a + DottedTLGen.cap.cod + b = m),
        p ≫ gen .cap a b h₁ h₂ = 0) → p ≫ f = c • (p ≫ dottedRow k n) := by
  induction isCapped f with
  | row n => exact ⟨1, fun p _ => (one_smul k _).symm⟩
  | @cap n a h f hf ih =>
    refine ⟨0, fun p hp => ?_⟩
    rw [reassoc_of% show p ≫ capAt k a n h = 0 from hp _ _ _ _ _, Limits.zero_comp, zero_smul]
  | add hf hg ihf ihg =>
    obtain ⟨c, hc⟩ := ihf
    obtain ⟨d, hd⟩ := ihg
    exact ⟨c + d, fun p hp => by rw [Preadditive.comp_add, hc p hp, hd p hp, add_smul]⟩
  | smul c hf ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨c * d, fun p hp => by rw [Linear.comp_smul, hd p hp, smul_smul]⟩

/-- A morphism that all cups kill absorbs the symmetriser. -/
theorem symmetrizer_comp {n : ℕ} (f : obj k (n + 2) ⟶ obj k 0)
    (hf : ∀ (a : ℕ) (h : a ≤ n), cupAt k a n h ≫ f = 0) :
    ((dottedTLTwo k (n + 1)).symmetrizer k : End (obj k (n + 2))) ≫ f = f := by
  have inv : ∀ w : Equiv.Perm (Fin (n + 2)),
      ((dottedTLTwo k (n + 1)).toTLElements.permHom w : End (obj k (n + 2))) ≫ f = f := by
    intro w
    have hw : w ∈ Submonoid.closure
        (Set.range fun i : Fin (n + 1) => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top w
    induction hw using Submonoid.closure_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      rw [Kirby.TLElements.permHom_swap, End.one_def, turnback_eq, Preadditive.sub_comp,
        Category.id_comp, Category.assoc, hf, Limits.comp_zero, sub_zero]
    | one => rw [map_one, End.one_def, Category.id_comp]
    | mul u v _ _ hu hv => rw [map_mul, End.mul_def, Category.assoc, hu, hv]
  have hne : (Nat.factorial (n + 1 + 1) : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hsum : (∑ w, ((dottedTLTwo k (n + 1)).toTLElements.permHom w : End (obj k (n + 2)))) ≫ f =
      (Nat.factorial (n + 1 + 1) : k) • f := by
    refine (Preadditive.sum_comp (C := DottedTL k) _ _ _).trans ?_
    rw [Finset.sum_congr rfl fun w _ => inv w, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  refine (Linear.smul_comp (C := DottedTL k) _ _ _ _ _ _).trans ((congrArg _ hsum).trans ?_)
  rw [smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- The symmetriser kills all caps. -/
theorem symmetrizer_comp_capAt {n : ℕ} (a : ℕ) (h : a ≤ n) :
    ((dottedTLTwo k (n + 1)).symmetrizer k : End (obj k (n + 2))) ≫ capAt k a n h = 0 := by
  have h0 := (dottedTLTwo k (n + 1)).toTLElements.e_mul_symmetrizer k ⟨a, by omega⟩
  rw [End.mul_def, turnback_eq] at h0
  have h1 : (2 : k) • (((dottedTLTwo k (n + 1)).symmetrizer k : End (obj k (n + 2))) ≫
      capAt k a n h) = 0 := by
    refine (Linear.comp_smul (C := DottedTL k) _ _ _ _ _ _).symm.trans ?_
    refine (congrArg _ ((Linear.comp_smul _ _ _ _ _ _).trans
      (congrArg _ (Category.comp_id _))).symm).trans ?_
    rw [← cupAt_capAt_self a n h]
    refine (congrArg _ (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans ?_)
    exact (congrArg (· ≫ capAt k a n h) h0).trans Limits.zero_comp
  exact (smul_eq_zero.1 h1).resolve_left two_ne_zero

omit [CharZero k] in
/-- A cup left of all strands commutes with a morphism. -/
theorem cupAt_beside {n m : ℕ} (f : obj k n ⟶ obj k m) :
    cupAt k 0 n (Nat.zero_le n) ≫ beside (beside f) = f ≫ cupAt k 0 m (Nat.zero_le m) := by
  induction f using hom_induction with
  | id n => rw [beside_id, beside_id, Category.comp_id, Category.id_comp]
  | zero n m => rw [beside_zero, beside_zero, Limits.comp_zero, Limits.zero_comp]
  | add n m f g hf hg =>
    rw [beside_add, beside_add, Preadditive.comp_add, Preadditive.add_comp, hf, hg]
  | smul n m c f hf => rw [beside_smul, beside_smul, Linear.comp_smul, Linear.smul_comp, hf]
  | gen n n' m g a b hn hn' f hf =>
    rw [beside_comp, beside_comp, Category.assoc, ← hf,
      beside_gen g a b hn hn' (by omega) (by omega),
      beside_gen g (a + 1) b (by omega) (by omega) (by omega) (by omega), ← Category.assoc,
      ← Category.assoc]
    congr 1
    exact gen_interchange .cup g a b (by omega) (by simp [DottedTLGen.cod]; omega) rfl
      (by simp [DottedTLGen.dom]) rfl rfl (by omega) _ _ _ _ _ _ _ _

/-- **Ideals.**  A property of morphisms that is stable under compositions and under one more
strand on the left, and that no multiple of a row of dotted caps has except zero, holds for the
zero morphisms only. -/
theorem eq_zero_of_ideal {Z : ∀ {n m : ℕ}, (obj k n ⟶ obj k m) → Prop}
    (hl : ∀ {n m p : ℕ} (f : obj k n ⟶ obj k m) {g : obj k m ⟶ obj k p}, Z g → Z (f ≫ g))
    (hr : ∀ {n m p : ℕ} {f : obj k n ⟶ obj k m} (g : obj k m ⟶ obj k p), Z f → Z (f ≫ g))
    (hb : ∀ {n m : ℕ} {f : obj k n ⟶ obj k m}, Z f → Z (beside f))
    (hrow : ∀ (n : ℕ) (c : k), Z (c • dottedRow k n) → c • dottedRow k n = 0) {n m : ℕ}
    {f : obj k n ⟶ obj k m} (hf : Z f) : f = 0 := by
  induction m generalizing n with
  | zero =>
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      obtain ⟨c, hc⟩ := exists_comp_eq_smul f
      have key : f = c • dottedRow k n := by
        match n with
        | 0 =>
          have := hc (𝟙 _) fun m a b h₁ _ => by simp [DottedTLGen.dom] at h₁
          rwa [Category.id_comp, Category.id_comp] at this
        | 1 =>
          have := hc (𝟙 _) fun m a b h₁ _ => by simp [DottedTLGen.dom] at h₁; omega
          rwa [Category.id_comp, Category.id_comp] at this
        | n + 2 =>
          have := hc ((dottedTLTwo k (n + 1)).symmetrizer k : End (obj k (n + 2)))
            fun m a b h₁ h₂ => by
              obtain rfl : m = n := by simp [DottedTLGen.dom, DottedTLGen.cod] at h₁ h₂; omega
              rw [show gen .cap a b h₁ h₂ = capAt k a m (by simp [DottedTLGen.dom] at h₁; omega)
                from gen_congr rfl (by simp [DottedTLGen.dom] at h₁; omega) _ _ _ _]
              exact symmetrizer_comp_capAt a _
          rwa [symmetrizer_comp f fun a h => ih n (by omega) (hl _ hf),
            symmetrizer_comp _ fun a h => cupAt_dottedRow a n h] at this
      rw [key] at hf ⊢
      exact hrow n c hf
  | succ m ih =>
    have h0 := ih (hr (capAt k 0 m (Nat.zero_le m)) (hb hf))
    calc f = f ≫ cupAt k 0 (m + 1) (Nat.zero_le _) ≫ capAt k 1 (m + 1) (by omega) := by
          rw [cupAt_capAt_succ, Category.comp_id]
      _ = cupAt k 0 n (Nat.zero_le n) ≫ beside (beside f ≫ capAt k 0 m (Nat.zero_le m)) := by
          rw [← reassoc_of% cupAt_beside f, beside_comp]
          exact congrArg (_ ≫ _ ≫ ·) (beside_gen _ _ _ _ _ _ _).symm
      _ = 0 := by rw [h0, beside_zero, Limits.comp_zero]

omit [CharZero k] in
/-- The value of a multiple of the row of dotted caps determines it. -/
theorem smul_dottedRow_eq_zero (c : k) : ∀ n : ℕ,
    (pol k).map (c • dottedRow k n) = 0 → c • dottedRow k n = 0
  | 0, h => by
    have h1 := congrArg (fun f : (pol k).obj (obj k 0) ⟶ (pol k).obj (obj k 0) =>
      f.hom (1 : k)) h
    rw [dottedRow, Functor.map_smul, CategoryTheory.Functor.map_id] at h1
    have h2 : c * 1 = 0 := h1
    rw [mul_one] at h2
    rw [h2, zero_smul]
  | 1, _ => smul_zero c
  | n + 2, h => by
    have h1 : c • dottedRow k n = 0 := smul_dottedRow_eq_zero c n <| by
      refine ModuleCat.hom_ext (LinearMap.ext fun F => ?_)
      let G : (pol k).obj (obj k (n + 2)) := fun _ : Bool => fun _ : Bool => F
      have hG : (pol k).map (capAt k 0 n (Nat.zero_le n))
          ((pol k).map (dotAt k 0 (n + 1) (Nat.zero_le _)) G) = F := by
        refine (pol_cap_zero n (by simp [DottedTLGen.dom]; omega) (Nat.zero_add n) _).trans ?_
        have hs := slice_dot_zero (k := k) (n := n + 1) (n + 1) (by simp [DottedTLGen.dom]; omega)
          (by simp [DottedTLGen.cod]; omega) G
        refine (congrArg₂ (slice · false + slice · true) (hs true) (hs false)).trans ?_
        exact add_zero F
      rw [dottedRow, ← Linear.comp_smul, ← Linear.comp_smul, Functor.map_comp,
        Functor.map_comp] at h
      have := congrArg (fun f => f.hom G) h
      change ((pol k).map (c • dottedRow k n)).hom ((pol k).map (capAt k 0 n (Nat.zero_le n))
          ((pol k).map (dotAt k 0 (n + 1) (Nat.zero_le _)) G)) = 0 at this
      rwa [hG] at this
    rw [dottedRow, ← Linear.comp_smul, ← Linear.comp_smul, h1, Limits.comp_zero, Limits.comp_zero]

/-- **The polynomial representation of the dotted Temperley–Lieb category is faithful.** -/
theorem eq_zero_of_pol_map_eq_zero {n m : ℕ} (f : obj k n ⟶ obj k m)
    (hf : (pol k).map f = 0) : f = 0 := by
  refine eq_zero_of_ideal (Z := fun f => (pol k).map f = 0) (fun f g hg => ?_)
    (fun {_ _ _ f} g hf => ?_) (fun {_ _ f} hf => ?_) (fun n c => smul_dottedRow_eq_zero c n) hf
  · rw [Functor.map_comp, hg, Limits.comp_zero]
  · rw [Functor.map_comp, hf, Limits.zero_comp]
  · refine ModuleCat.hom_ext (LinearMap.ext fun F => slice_ext fun s => ?_)
    refine (slice_beside f F s).trans ?_
    rw [hf]
    rfl

/-- The polynomial representation of the dotted Temperley–Lieb category is faithful. -/
instance pol_faithful : (pol k).Faithful where
  map_injective {X Y} f g h := by
    obtain ⟨n, rfl⟩ : ∃ n, X = obj k n :=
      ⟨X.1.length, Subtype.ext (eq_of_length_eq List.length_replicate.symm)⟩
    obtain ⟨m, rfl⟩ : ∃ m, Y = obj k m :=
      ⟨Y.1.length, Subtype.ext (eq_of_length_eq List.length_replicate.symm)⟩
    exact sub_eq_zero.1 (eq_zero_of_pol_map_eq_zero _ (by rw [Functor.map_sub, h, sub_self]))

end Field

end FurtherNotions.AnnularCob
