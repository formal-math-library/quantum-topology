/-
Signs for the chords of thin knots with which the two strips of a chord have opposite signs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Family
import Canon.Lemmas.FurtherProofs.KnotContact.Windows.Relative

/-!
# Signs of the chords of a family of thin knots

A change of the signs of the generators is an isomorphism of differential graded algebras.  The
differentials of a family of thin knots keep their properties if the signs depend on the letters at
the ends of the chords alone.  The two strips from a chord at a wide slice to its neighbours have
the same signs at all slices.  The number of slices is even, so signs that stay or change from each
slice to the next one make the first strip positive and the second one negative.

## Main definitions

* `KnotContact.changeSigns S d`: the differential `d` after a change of signs.
* `KnotContact.Thin.IsLocalSign S`: signs that depend on the letters at the ends of the chords.

## Main results

* `KnotContact.isStableTameIsomorphic_changeSigns`: the two differentials are isomorphic.
* `KnotContact.Thin.isThinFamily_changeSigns`: families of thin knots after a change of signs.
* `KnotContact.Thin.IsThinFamily.exists_changeSigns`: the signs of the chords.
-/

noncomputable section

namespace KnotContact

open NgDGA Windows

/-- The values `d` for the generators with the signs `S`. -/
def changeSigns {X : Type*} (S : X → ℤˣ) (d : X → FreeAlgebra Coefficient X) (x : X) :
    FreeAlgebra Coefficient X :=
  (S x : ℤ) • FreeAlgebra.lift Coefficient (fun y => (S y : ℤ) • FreeAlgebra.ι Coefficient y) (d x)

section

variable {X : Type*} (S : X → ℤˣ)

/-- The change of signs on the algebra. -/
private abbrev signHom : FreeAlgebra Coefficient X →ₐ[Coefficient] FreeAlgebra Coefficient X :=
  FreeAlgebra.lift Coefficient fun y => (S y : ℤ) • FreeAlgebra.ι Coefficient y

/-- A change of signs multiplies a word by the signs of its letters. -/
private theorem wordCount_signHom (w : List X) (a : Fin 3 → ℤ) (p : FreeAlgebra Coefficient X) :
    wordCount w a (signHom S p) = (w.map S).prod * wordCount w a p := by
  let b := FreeAlgebra.basisFreeMonoid Coefficient X
  have h1 (u : FreeMonoid X) : signHom S (b u) = ((u.toList.map S).prod : ℤ) • b u := by
    rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_apply]
    induction u.toList with
    | nil => simp
    | cons y u ih =>
      rw [List.map_cons, List.prod_cons, map_mul, ih, FreeAlgebra.lift_ι_apply,
        smul_mul_smul_comm, List.map_cons, List.prod_cons, Units.val_mul]
  have h2 : Finsupp.lapply (.ofList w) ∘ₗ b.repr.toLinearMap ∘ₗ (signHom S).toLinearMap =
      ((w.map S).prod : ℤ) • Finsupp.lapply (.ofList w) ∘ₗ b.repr.toLinearMap := by
    refine b.ext fun u => ?_
    by_cases h : u = .ofList w <;> simp [h1, h, -zsmul_eq_mul]
  exact congrArg (fun r : Coefficient => r.coeff (Finsupp.equivFunOnFinite.symm a))
    (DFunLike.congr_fun h2 p)

theorem wordCount_changeSigns (d : X → FreeAlgebra Coefficient X) (w : List X)
    (a : Fin 3 → ℤ) (x : X) :
    wordCount w a (changeSigns S d x) = (S x * (w.map S).prod : ℤˣ) * wordCount w a (d x) := by
  rw [changeSigns, map_zsmul, wordCount_signHom, smul_eq_mul, Units.val_mul, mul_assoc]

private theorem signHom_mem_homog {M : Type*} [AddCommMonoid M] (deg : X → M) (y : X) :
    signHom S (FreeAlgebra.ι Coefficient y) ∈ homog Coefficient deg (deg y) := by
  rw [FreeAlgebra.lift_ι_apply]
  exact zsmul_mem (ι_mem_homog deg y) _

private theorem changeSigns_mem_homog {M : Type*} [AddCommMonoid M] {deg : X → M} {k : M}
    {d : X → FreeAlgebra Coefficient X} {x : X} (h : d x ∈ homog Coefficient deg k) :
    changeSigns S d x ∈ homog Coefficient deg k :=
  zsmul_mem (map_mem_homog (signHom_mem_homog S deg) h) _

private theorem signHom_mul_self : signHom S * signHom S = 1 := by
  ext y
  simp [-zsmul_eq_mul, smul_smul, ← Units.val_mul]

private theorem conjugate_signHom (deg : X → ℕ) (d : X → FreeAlgebra Coefficient X) :
    conjugate deg d (signHom S) (signHom S) = changeSigns S d := by
  funext x
  simp [conjugate, changeSigns, -zsmul_eq_mul]

private theorem isSemifree_changeSigns {deg : X → ℕ} {d : X → FreeAlgebra Coefficient X}
    (hd : IsSemifree deg d) : IsSemifree deg (changeSigns S d) where
  mem_homog x := changeSigns_mem_homog S (hd.mem_homog x)
  eq_zero x hx := by simp [changeSigns, hd.eq_zero x hx]
  signedDer_eq_zero x := by
    rw [← conjugate_signHom S deg, signedDer_conjugate (signHom_mem_homog S deg)
      (signHom_mul_self S), conjugate, ← AlgHom.mul_apply, signHom_mul_self, AlgHom.one_apply,
      hd.signedDer_signedDer, map_zero]

end

/-- The parts of a differential change their signs alike. -/
private theorem changeSigns_add_add {X : Type*} (S : X → ℤˣ)
    (d₀ d₁ d₂ : X → FreeAlgebra Coefficient X) : (changeSigns S fun x => d₀ x + d₁ x + d₂ x) =
      fun x => changeSigns S d₀ x + changeSigns S d₁ x + changeSigns S d₂ x :=
  funext fun x => by simp only [changeSigns, map_add, zsmul_add]

/-- The two differentials are isomorphic. -/
theorem isStableTameIsomorphic_changeSigns {X : Type} [Finite X] {deg : X → ℕ}
    {d₀ d₁ d₂ : X → FreeAlgebra Coefficient X}
    (hd : Windows.IsSemifree deg fun x => d₀ x + d₁ x + d₂ x) (S : X → ℤˣ) :
    IsStableTameIsomorphic deg (fun x => d₀ x + d₁ x + d₂ x) deg fun x =>
      changeSigns S d₀ x + changeSigns S d₁ x + changeSigns S d₂ x := by
  have h : signHom S ∈ tame Coefficient deg := by
    refine mem_tame_of_triangular (fun _ => 0) (signHom_mem_homog S deg) fun y =>
      ⟨Units.map (Int.castRingHom Coefficient) (S y), ?_⟩
    rw [FreeAlgebra.lift_ι_apply, ← Int.cast_smul_eq_zsmul Coefficient]
    simp
  have h1 := (hd.change h h (signHom_mul_self S) (signHom_mul_self S)).2
  rw [conjugate_signHom, changeSigns_add_add] at h1
  exact h1.stableEquiv.isStableTameIsomorphic

/-- Signs that agree on a generator and on the words of its differential. -/
private theorem changeSigns_congr {X : Type*} {S S' : X → ℤˣ} {d d' : X → FreeAlgebra Coefficient X}
    {x : X} (hd : d x = d' x) (hx : S x = S' x)
    (h : ∀ w a, wordCount w a (d x) ≠ 0 → ∀ y ∈ w, S y = S' y) :
    changeSigns S d x = changeSigns S' d' x := ext_wordCount fun w a => by
  rw [wordCount_changeSigns, wordCount_changeSigns, ← hd, hx]
  by_cases h0 : wordCount w a (d x) = 0
  · rw [h0, mul_zero, mul_zero]
  · rw [List.map_congr_left (h w a h0)]

namespace Thin

section

variable {n M q : ℕ}
  {flat : Blocks n → SlicedChord n (M * q) → FreeAlgebra Coefficient (SlicedChord n (M * q))}
  {half : Blocks n → ℤˣ → SlicedChord n (M * q) → FreeAlgebra Coefficient (SlicedChord n (M * q))}
  {S : Blocks n → SlicedChord n (M * q) → ℤˣ}

variable (S) in
/-- Signs for the chords of a family of thin knots: those of the short chords are the same for all
blocks, and those of a long chord depend on the letters at its ends. -/
structure IsLocalSign : Prop where
  /-- The signs of the short chords. -/
  short : ∀ β β', β.IsClosed M → β'.IsClosed M → ∀ x : SlicedChord n (M * q), ¬ x.IsLong →
    S β x = S β' x
  /-- The signs of the long chords. -/
  long : ∀ β β', β.IsClosed M → β'.IsClosed M → ∀ s : ZMod (2 * (M * q)),
    β.letter q s = β'.letter q s → β.letter q (opposite s) = β'.letter q (opposite s) →
      ∀ i j, ∀ y ∈ β.besideLong q s i j, S β y = S β' y

/-- The letters of a flat word are short, or beside the long chord. -/
private theorem Blocks.FlatWord.not_isLong_or {β : Blocks n} {m : ℕ} {l : SlicedChord n m → ℝ}
    {x y : SlicedChord n m} {w : List (SlicedChord n m)} (h : β.FlatWord q l x w) (hy : y ∈ w) :
    ¬ y.IsLong ∨ y = x ∨ ∃ s i j i' j', x = .e s i j ∧ y ∈ β.besideLong q s i' j' := by
  have h1 {s p} {y : SlicedChord n m} (hy : y ∈ β.beside q s p) : ¬ y.IsLong := by
    rcases hy with rfl | rfl | rfl <;> exact id
  cases h with
  | refl => exact .inr (.inl (List.mem_singleton.1 hy))
  | short mem => exact .inl (List.mem_singleton.1 hy ▸ h1 mem)
  | split _ _ _ _ mem =>
    obtain ⟨_, _, h⟩ := mem y hy
    exact .inl (h1 h)
  | long mem => exact .inr (.inr ⟨_, _, _, _, _, rfl, List.mem_singleton.1 hy ▸ mem⟩)
  | finish _ mem mem' =>
    obtain rfl | hy := List.mem_cons.1 hy
    exacts [.inl (h1 mem), .inr (.inr ⟨_, _, _, _, _, rfl, List.mem_singleton.1 hy ▸ mem'⟩)]
  | start _ mem mem' =>
    obtain rfl | hy := List.mem_cons.1 hy
    exacts [.inr (.inr ⟨_, _, _, _, _, rfl, mem⟩), .inl (List.mem_singleton.1 hy ▸ h1 mem')]

/-- **A family of thin knots after a change of signs.** -/
theorem isThinFamily_changeSigns {ε : Option (OffDiag (Fin n)) → Bool → ℤˣ}
    (hw : HasFamilyWords flat half) (hl : IsFamilyLocal flat half)
    (hd : ∀ β, β.IsClosed M →
      IsSemifree SlicedChord.degree fun x => flat β x + half β 1 x + half β (-1) x)
    (hS : IsLocalSign S) (hs : HasFamilyStrips (fun β => changeSigns (S β) (flat β))
      (fun β σ => changeSigns (S β) (half β σ)) ε) :
    IsThinFamily (fun β => changeSigns (S β) (flat β)) (fun β σ => changeSigns (S β) (half β σ))
      ε := by
  have hne {β : Blocks n}
      {d : SlicedChord n (M * q) → FreeAlgebra Coefficient (SlicedChord n (M * q))} {w a x}
      (h : wordCount w a (changeSigns (S β) d x) ≠ 0) : wordCount w a (d x) ≠ 0 :=
    right_ne_zero_of_mul (wordCount_changeSigns (S β) d w a x ▸ h)
  refine { hs with
    flat_word := fun β hβ => ?_
    half_word := fun β hβ σ x w a h => hw.half_word β hβ σ x w a (hne h)
    rest_word := fun β hβ σ i j w a h => hw.rest_word β hβ σ i j w a (hne h)
    turns := fun β hβ => ?_
    flat_b := fun β β' hβ hβ' s p hs he => ?_
    flat_e := fun β β' hβ hβ' s i j hs hs' he he' => ?_
    half_c := fun β β' hβ hβ' σ i j => ?_
    isSemifree := fun β hβ => ?_ }
  · obtain ⟨l, h⟩ := hw.flat_word β hβ
    exact ⟨l, fun x w a h' => h x w a (hne h')⟩
  · obtain ⟨g, hg⟩ := hw.turns β hβ
    exact ⟨g, fun x => ⟨changeSigns_mem_homog _ (hg x).1, fun σ =>
      changeSigns_mem_homog _ ((hg x).2 σ)⟩⟩
  · obtain ⟨l, h⟩ := hw.flat_word β hβ
    refine changeSigns_congr (hl.flat_b β β' hβ hβ' s p hs he) (hS.short β β' hβ hβ' _ id)
      fun w a h0 y hy => hS.short β β' hβ hβ' _ ?_
    obtain h1 | rfl | ⟨_, _, _, _, _, h1, -⟩ := (h _ w a h0).1.not_isLong_or hy
    exacts [h1, id, nomatch h1]
  · obtain ⟨l, h⟩ := hw.flat_word β hβ
    have h2 := hS.long β β' hβ hβ' s he he'
    refine changeSigns_congr (hl.flat_e β β' hβ hβ' s i j hs hs' he he')
      (h2 i j _ (.inr (.inl rfl))) fun w a h0 y hy => ?_
    obtain h1 | rfl | ⟨_, _, _, _, _, h1, h3⟩ := (h _ w a h0).1.not_isLong_or hy
    · exact hS.short β β' hβ hβ' _ h1
    · exact h2 i j _ (.inr (.inl rfl))
    · cases h1
      exact h2 _ _ _ h3
  · have h1 {s : ZMod (2 * (M * q))} (hs : s = 0 ∨ s = (M * q : ℕ)) {β : Blocks n}
        (hβ : β.IsClosed M) : β.letter q s = none := by
      obtain h0 | h0 := Nat.eq_zero_or_pos (M * q)
      · obtain rfl : s = 0 := hs.elim id fun h => by rw [h, h0, Nat.cast_zero]
        rw [Blocks.letter, ZMod.val_zero, Nat.zero_div, hβ.first]
      obtain rfl | rfl := hs
      · rw [Blocks.letter, ZMod.val_zero, Nat.zero_div, hβ.first]
      · rw [Blocks.letter, ZMod.val_natCast_of_lt (by omega),
          Nat.mul_div_cancel _ (Nat.pos_of_mul_pos_left h0)]
        exact List.getD_eq_default _ _ hβ.length_eq.le
    have h2 : restSlice (M * q) σ = 0 ∨ restSlice (M * q) σ = (M * q : ℕ) := by
      rw [restSlice]
      split_ifs
      exacts [.inl rfl, .inr rfl]
    have h3 : opposite (restSlice (M * q) σ) = 0 ∨
        opposite (restSlice (M * q) σ) = (M * q : ℕ) := by
      obtain h | h := h2
      · exact .inr (by rw [h, opposite, zero_add])
      · exact .inl (by rw [h, opposite, ← Nat.cast_add, ← two_mul, ZMod.natCast_self])
    refine changeSigns_congr (hl.half_c β β' hβ hβ' σ i j)
      (hS.long β β' hβ hβ' _ ((h1 h2 hβ).trans (h1 h2 hβ').symm)
        ((h1 h3 hβ).trans (h1 h3 hβ').symm) i j _ (.inl rfl)) fun w a h0 y hy => ?_
    obtain ⟨_, -, ⟨-, rfl⟩ | ⟨s, p, -, rfl, -⟩⟩ := hw.rest_word β hβ σ i j w a h0
    · cases hy
    · exact hS.short β β' hβ hβ' _ (List.mem_singleton.1 hy ▸ id)
  · exact changeSigns_add_add (S β) _ _ _ ▸ isSemifree_changeSigns (S β) (hd β hβ)

end

variable {n m : ℕ} (ε : Option (OffDiag (Fin n)) → Bool → ℤˣ)

/-- The signs of the chords. -/
private def sign : SlicedChord n m → ℤˣ
  | .a s p => (-(ε (some p) false * ε (some p) true)) ^ s.val
  | .b s p => ε (some p) false * (-(ε (some p) false * ε (some p) true)) ^ s.val
  | .c s _ _ => (-(ε none false * ε none true)) ^ s.val
  | .e s _ _ => ε none false * (-(ε none false * ε none true)) ^ s.val

/-- They stay or change from each slice to the next one. -/
private theorem pow_val_add_one (hm : m ≠ 0) (u : ℤˣ) (s : ZMod (2 * m)) :
    u ^ (s + 1).val = u * u ^ s.val := by
  have : NeZero (2 * m) := ⟨by omega⟩
  rw [← pow_succ', Int.units_pow_eq_pow_mod_two, Int.units_pow_eq_pow_mod_two u (s.val + 1),
    ZMod.val_add, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 m), Nat.add_mod, ZMod.val_one_eq_one_mod,
    Nat.mod_mod_of_dvd _ (dvd_mul_right 2 m), ← Nat.add_mod]

private theorem sign_mul_short (hm : m ≠ 0) {β : Blocks n} {q : ℕ} {s : ZMod (2 * m)}
    (hs : β.letter q s = none) (p : OffDiag (Fin n)) (v : Bool) :
    sign ε (.b s p) * sign ε (β.short q s (p, v)) = (if v then -1 else 1) * ε (some p) v := by
  have hp : pairMap (β.renumber q s) p = p := by simp [Blocks.renumber, hs, pairMap]
  cases v
  · simp only [sign, Blocks.short]
    generalize (-(ε (some p) false * ε (some p) true)) ^ s.val = z
    generalize ε (some p) false = x
    decide +revert
  · simp only [sign, Blocks.short, hp, pow_val_add_one hm]
    generalize (-(ε (some p) false * ε (some p) true)) ^ s.val = z
    generalize ε (some p) false = x, ε (some p) true = y
    decide +revert

private theorem sign_mul_long (hm : m ≠ 0) (β : Blocks n) (q : ℕ) (s : ZMod (2 * m))
    (i j i' j' : Fin n) (v : Bool) :
    sign ε (.e s i j) * sign ε (β.long q s i' j' v) = (if v then -1 else 1) * ε none v := by
  cases v
  · simp only [sign, Blocks.long]
    generalize (-(ε none false * ε none true)) ^ s.val = z
    generalize ε none false = x
    decide +revert
  · simp only [sign, Blocks.long, pow_val_add_one hm]
    generalize (-(ε none false * ε none true)) ^ s.val = z
    generalize ε none false = x, ε none true = y
    decide +revert

/-- **Signs of the chords** with which the two strips of a chord have opposite signs. -/
theorem IsThinFamily.exists_changeSigns {n M q : ℕ}
    {flat : Blocks n → SlicedChord n (M * q) → FreeAlgebra Coefficient (SlicedChord n (M * q))}
    {half : Blocks n → ℤˣ → SlicedChord n (M * q) →
      FreeAlgebra Coefficient (SlicedChord n (M * q))}
    {ε : Option (OffDiag (Fin n)) → Bool → ℤˣ} (h : IsThinFamily flat half ε)
    (hm : Even (M * q)) (hm0 : M * q ≠ 0) :
    ∃ S : SlicedChord n (M * q) → ℤˣ, IsThinFamily (fun β => changeSigns S (flat β))
      (fun β σ => changeSigns S (half β σ)) fun _ v => if v then -1 else 1 := by
  refine ⟨sign ε, isThinFamily_changeSigns h.toHasFamilyWords h.toIsFamilyLocal h.isSemifree
    ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
    ⟨fun β hβ s p v hs => ?_, fun β hβ s g p v hs => ?_, fun β hβ s i j v => ?_, ?_⟩⟩
  · rw [wordCount_changeSigns, h.strip_rest β hβ s p v hs, List.map_singleton, List.prod_singleton,
      ← Units.val_mul, sign_mul_short ε hm0 hs, mul_assoc, Int.units_mul_self, mul_one]
  · rw [wordCount_changeSigns]
    exact (Units.isUnit _).mul (h.strip_letter β hβ s g p v hs)
  · rw [wordCount_changeSigns, h.strip_long β hβ s i j v, List.map_singleton, List.prod_singleton,
      ← Units.val_mul, sign_mul_long ε hm0, mul_assoc, Int.units_mul_self, mul_one]
  · obtain ⟨N, hN⟩ := h.turn
    refine ⟨N, fun β hβ σ δ i => ?_⟩
    have h1 (u : ℤˣ) : u ^ (restSlice (M * q) σ).val = 1 := by
      unfold restSlice
      split_ifs
      · rw [ZMod.val_zero, pow_zero]
      · obtain ⟨k, hk⟩ := hm
        rw [ZMod.val_natCast_of_lt (by omega), hk, pow_add, Int.units_mul_self]
    rw [wordCount_changeSigns, hN β hβ σ δ i, sign, h1]
    simp

end Thin

end KnotContact

end
