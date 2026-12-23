/-
The strips and the half turns of thin knots are direct.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.DirectWords
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ListedDiscs

/-!
# Direct words of thin knots

For the structure of the quadric buildings lead directly from the wide chords of thin knots to those
beside them at narrow slices, and from the long chords at narrow slices to the empty word.

## Main result

* `KnotContact.Thin.KnotFamily.eventually_isDirect`
-/

open Filter Set
open Multiplicative (ofAdd)
open scoped ContDiff Topology

noncomputable section

namespace KnotContact

open Compactness (Chord stripCylinder)

section Letters

variable {ι W : Type*} [Monoid W] (κ : Multiplicative (Fin 3 → ℤ) →* W) (letter : ι → W)

/-- The word `v` has the letters `l`, with classes between them. -/
private def HasLetters (v : W) (l : List ι) : Prop :=
  ∃ (a : Fin 3 → ℤ) (l' : List (ι × (Fin 3 → ℤ))), l'.map Prod.fst = l ∧
    v = κ (ofAdd a) * (l'.map fun x => letter x.1 * κ (ofAdd x.2)).prod

variable {κ letter}

private theorem hasLetters_class (a : Fin 3 → ℤ) : HasLetters κ letter (κ (ofAdd a)) [] :=
  ⟨a, [], rfl, by simp⟩

private theorem hasLetters_letter (x : ι) : HasLetters κ letter (letter x) [x] :=
  ⟨0, [(x, 0)], rfl, by simp⟩

private theorem HasLetters.mul {v v' : W} {l l' : List ι} (h : HasLetters κ letter v l)
    (h' : HasLetters κ letter v' l') : HasLetters κ letter (v * v') (l ++ l') := by
  obtain ⟨a, m, rfl, rfl⟩ := h
  induction m generalizing a with
  | nil =>
    obtain ⟨b, m', rfl, rfl⟩ := h'
    exact ⟨a + b, m', rfl, by simp [mul_assoc]⟩
  | cons x m ih =>
    obtain ⟨b, m', h1, h2⟩ := ih x.2
    refine ⟨a, (x.1, b) :: m', by simp [h1], ?_⟩
    simp only [List.map_cons, List.prod_cons, mul_assoc] at h2 ⊢
    rw [h2]

private theorem hasLetters_prod {k : ℕ} {v : Fin k → W} {l : Fin k → List ι}
    (h : ∀ i, HasLetters κ letter (v i) (l i)) :
    HasLetters κ letter (List.ofFn v).prod (List.ofFn l).flatten := by
  induction k with
  | zero => simpa using hasLetters_class (κ := κ) (letter := letter) 0
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.flatten_cons]
    exact (h 0).mul (ih fun i => h i.succ)

private theorem HasLetters.exists_arcWord {v : W} {k : ℕ} {b : Fin k → ι}
    (h : HasLetters κ letter v (List.ofFn b)) :
    ∃ A : Fin (k + 1) → Fin 3 → ℤ, v = arcWord κ A fun i => letter (b i) := by
  obtain ⟨a, m, hm, rfl⟩ := h
  have hk : m.length = k := by simpa using congrArg List.length hm
  refine ⟨Fin.cons a fun i => (m.get (i.cast hk.symm)).2, ?_⟩
  simp only [arcWord, Fin.cons_zero, Fin.cons_succ]
  congr 2
  refine List.ext_getElem (by simp [hk]) fun i h1 h2 => ?_
  have h3 : (m.map Prod.fst)[i]? = (List.ofFn b)[i]? := by rw [hm]
  rw [List.getElem?_eq_getElem (by simpa using h1),
    List.getElem?_eq_getElem (by simpa using h2)] at h3
  simp at h3 ⊢
  rw [h3]

end Letters

/-- The words of buildings with the classes of the arcs. -/
theorem HasBuilding.exists_isBuildingWord {K : SpaceKnot} {p : Space}
    {J : Phase → Phase →L[ℝ] Phase} {S : LinkCoordinates K p}
    {F : Chord (conormalCone K) → S.FramedChord}
    (hF : ∀ c, (F c).IsOver (stripCylinder (c, false))) {c : ReebChord K} {k : ℕ}
    {b : Fin k → ReebChord K} (h : HasBuilding J c (List.ofFn b)) : ∃ A : Fin (k + 1) → Fin 3 → ℤ,
      IsBuildingWord (wordClass _) (fun x => (chordLetter x, 1)) (S.IsDiscClass J F)
        (.ofReebChord c)
        (arcWord (wordClass _) A fun i => (chordLetter (.ofReebChord (b i)), 1)) := by
  suffices h : ∀ c (v : FreeMonoid (ReebChord K)), HasBuilding J c v.toList → ∃ W,
      IsBuildingWord (wordClass _) (fun x => (chordLetter x, 1)) (S.IsDiscClass J F)
        (.ofReebChord c) W ∧
      HasLetters (wordClass _) (fun x : ReebChord K => (chordLetter (.ofReebChord x), 1)) W
        v.toList by
    obtain ⟨W, h1, h2⟩ := h c (.ofList _) ‹_›
    obtain ⟨A, rfl⟩ := h2.exists_arcWord
    exact ⟨A, h1⟩
  intro c v h
  replace h : IsBuildingWord _ _ _ c v := h
  induction h with
  | letter c => exact ⟨_, .letter _, hasLetters_letter _⟩
  | @disc c k e A v mem word ih =>
    obtain ⟨x, u, hu⟩ := mem
    have h1 := ({ hu with boundary := fun t ht => .inl (hu.boundary t ht) } :
      IsDisc (conormalCone K ∪ fibreCone p) _ _ _ _ _).isFramedDisc (hF _) fun i => hF _
    obtain ⟨B, hB⟩ := h1.exists_hasClasses hu.strictMono
    choose W h2 h3 using ih
    refine ⟨_, .disc ⟨x, u, hu, hB⟩ h2, ?_⟩
    rw [toList_arcWord]
    simpa [arcWord] using (hasLetters_class (κ := wordClass _) (B 0)).mul (hasLetters_prod fun i =>
      (h3 i).mul (hasLetters_class (B i.succ)))

/-- Directness in the names of the chords. -/
private theorem isDirect_map {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {X : Type*}
    {N : X → ReebChord K} (hN : Function.Bijective N) {x : X} {w : List X}
    (h : ∀ v u, HasBuilding J (N x) (v.map N) →
      List.Forall₂ (fun y u => HasBuilding J (N y) (u.map N)) v u → u.flatten = w →
        v = [x] ∨ v = w) : IsDirect J (N x) (w.map N) := by
  intro v u hv hu huw
  obtain ⟨v, rfl⟩ := List.map_surjective_iff.2 hN.surjective v
  obtain ⟨u, rfl⟩ := List.map_surjective_iff.2 (List.map_surjective_iff.2 hN.surjective) u
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff] at hu
  rw [← List.map_flatten] at huw
  obtain rfl | rfl := h v u hv hu (List.map_injective_iff.2 hN.injective huw)
  exacts [.inl rfl, .inr rfl]

namespace Thin

open NgDGA

variable {n m M q : ℕ}

namespace Blocks

variable {β : Blocks n} {B : SlicedChord n m → List (SlicedChord n m) → Prop}

private theorem not_isLong_of_mem_beside {s : ZMod (2 * m)} {p : OffDiag (Fin n)}
    {y : SlicedChord n m} (h : y ∈ β.beside q s p) : ¬ y.IsLong := by
  rcases h with rfl | rfl | rfl <;> exact id

/-- Words over short chords have letters, and they are short. -/
private theorem FlatWord.short_of_short {length : SlicedChord n m → ℝ} {x : SlicedChord n m}
    {w : List (SlicedChord n m)} (h : β.FlatWord q length x w) (hx : ¬ x.IsLong) :
    w ≠ [] ∧ ∀ y ∈ w, ¬ y.IsLong := by
  rcases h with _ | h | ⟨-, -, -, h2, h⟩ | h | ⟨-, h, h'⟩ | ⟨-, h, h'⟩
  · simpa using hx
  · simpa using not_isLong_of_mem_beside h
  · refine ⟨fun h3 => by simp [h3] at h2, fun y hy => ?_⟩
    obtain ⟨p', -, hy'⟩ := h y hy
    exact not_isLong_of_mem_beside hy'
  all_goals exact absurd trivial hx

section Direct

variable (hB : ∀ x w, B x w → (∃ l, β.FlatWord q l x w) ∨ x.IsLong ∧ ∀ y ∈ w, ¬ y.IsLong)
  {s : ZMod (2 * m)} {v : List (SlicedChord n m)} {u : List (List (SlicedChord n m))}
  (h : List.Forall₂ B v u)
include hB h

/-- Over a short letter of a word there is a short letter. -/
private theorem exists_mem_flatten {y : SlicedChord n m} (hy : y ∈ v) (hy' : ¬ y.IsLong) :
    ∃ z ∈ u.flatten, ¬ z.IsLong := by
  induction h with
  | nil => simp at hy
  | @cons x u₀ v u h h' ih =>
    rw [List.flatten_cons]
    obtain rfl | hy := List.mem_cons.1 hy
    · obtain ⟨l, hl⟩ := (hB _ _ h).resolve_right fun h1 => hy' h1.1
      obtain ⟨h1, h2⟩ := hl.short_of_short hy'
      obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ h1
      exact ⟨z, List.mem_append_left _ hz, h2 z hz⟩
    · obtain ⟨z, hz, hz'⟩ := ih hy
      exact ⟨z, List.mem_append_right _ hz, hz'⟩

/-- The short chords lead directly to each short chord. -/
private theorem eq_or_eq_of_short {p : OffDiag (Fin n)} {z : SlicedChord n m}
    (hv : B (.b s p) v) (hu : u.flatten = [z]) : v = [.b s p] ∨ v = [z] := by
  obtain ⟨l, hl⟩ := (hB _ _ hv).resolve_right fun h1 => h1.1
  have hne {y u₀} (hy : y ∈ v) (h1 : B y u₀) : u₀ ≠ [] := by
    have h2 := (hl.short_of_short id).2 y hy
    obtain ⟨l', hl'⟩ := (hB _ _ h1).resolve_right fun h3 => h2 h3.1
    exact (hl'.short_of_short h2).1
  rcases h with _ | @⟨y, u₀, v, u, h1, _ | @⟨y', u₁, v, u, h2, h⟩⟩
  · simp at hu
  · obtain rfl : u₀ = [z] := by simpa using hu
    rcases hl with _ | h3 | ⟨-, -, -, h3, -⟩
    · exact .inl rfl
    · have h4 {t p'} (h : y = .a t p') : [y] = [z] := by
        subst h
        obtain ⟨l', hl'⟩ := (hB _ _ h1).resolve_right fun h3 => h3.1
        cases hl'
        rfl
      rcases h3 with h3 | rfl | h3
      exacts [.inr (h4 h3), .inl rfl, .inr (h4 h3)]
    · simp at h3
  · have h3 := congrArg List.length hu
    have h4 := List.length_pos_iff.2 (hne (by simp) h1)
    have h5 := List.length_pos_iff.2 (hne (by simp) h2)
    simp only [List.flatten_cons, List.length_append, List.length_singleton] at h3
    omega

/-- The long chords lead directly to each long chord. -/
private theorem eq_or_eq_of_long {i j : Fin n} {z : SlicedChord n m} (hz : z.IsLong)
    (hv : B (.e s i j) v) (hu : u.flatten = [z]) : v = [.e s i j] ∨ v = [z] := by
  have hlong y (hy : y ∈ v) : y.IsLong := by
    by_contra hy'
    obtain ⟨z', hz', h1⟩ := exists_mem_flatten hB h hy hy'
    rw [hu, List.mem_singleton] at hz'
    exact h1 (hz' ▸ hz)
  obtain ⟨l, hl⟩ := (hB _ _ hv).resolve_right fun h1 => by
    obtain rfl : v = [] := List.eq_nil_iff_forall_not_mem.2 fun y hy => h1.2 y hy (hlong y hy)
    cases h
    simp at hu
  rcases hl with _ | _ | _ | @⟨_, _, _, y, h3⟩ | ⟨-, h3, -⟩ | ⟨-, -, h3⟩
  · exact .inl rfl
  · have h4 {t i' j'} (h5 : y = .c t i' j') : [y] = [z] := by
      subst h5
      rcases h with _ | @⟨_, u₀, _, _, h1, _ | _⟩
      obtain rfl : u₀ = [z] := by simpa using hu
      obtain ⟨l', hl'⟩ := (hB _ _ h1).resolve_right fun h3 => h3.2 z (by simp) hz
      cases hl'
      rfl
    rcases h3 with h3 | rfl | h3
    exacts [.inr (h4 h3), .inl rfl, .inr (h4 h3)]
  · exact absurd (hlong _ (by simp)) (not_isLong_of_mem_beside h3)
  · exact absurd (hlong _ (by simp)) (not_isLong_of_mem_beside h3)

/-- The long chords at narrow slices lead directly to the empty word. -/
private theorem eq_or_eq_of_turn {i j : Fin n} (hv : B (.c s i j) v) (hu : u.flatten = []) :
    v = [.c s i j] ∨ v = [] := by
  rcases hB _ _ hv with ⟨l, hl⟩ | ⟨-, h1⟩
  · cases hl
    exact .inl rfl
  · refine .inr (List.eq_nil_iff_forall_not_mem.2 fun y hy => ?_)
    obtain ⟨z, hz, -⟩ := exists_mem_flatten hB h hy (h1 y hy)
    simp [hu] at hz

end Direct

end Blocks

namespace KnotFamily

/-- **The strips and the half turns of thin knots are direct.** -/
theorem eventually_isDirect (n : ℕ) {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ : δ ∈ Icc (1 / 2) (3 / 2))
    (b : ℝ) : ∀ᶠ q : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ T : KnotFamily n M q, T.IsThin δ b ε →
      ∀ β : Blocks n, β.IsClosed M → ∀ s,
        (∀ p v, IsDirect modelStructure (T.name β (.b s p)) [T.name β (β.short q s (p, v))]) ∧
        ∀ i j, (∀ v, IsDirect modelStructure (T.name β (.e s i j)) [T.name β (β.long q s i j v)]) ∧
          IsDirect modelStructure (T.name β (.c s i j)) [] := by
  filter_upwards [Blocks.eventually_words n hM hδ b] with q hwords
  have hfin : {β : Blocks n | β.length = M}.Finite := List.finite_length_eq _ M
  suffices h : ∀ β ∈ {β : Blocks n | β.length = M}, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ T : KnotFamily n M q,
      T.IsThin δ b ε → β.IsClosed M → ∀ x w,
        HasBuilding modelStructure (T.name β x) (w.map (T.name β)) →
          (∃ l, β.FlatWord q l x w) ∨ x.IsLong ∧ ∀ y ∈ w, ¬ y.IsLong by
    filter_upwards [(eventually_all_finite hfin).2 h] with ε hε T hT β hβ s
    have hB := hε β hβ.length_eq T hT hβ
    have hN := (hT.isNaming β hβ).bijective
    refine ⟨fun p v => ?_, fun i j => ⟨fun v => ?_, ?_⟩⟩
    · exact isDirect_map hN (w := [_]) fun _ _ h h' => Blocks.eq_or_eq_of_short hB h' h
    · refine isDirect_map hN (w := [_]) fun _ _ h h' => Blocks.eq_or_eq_of_long hB h' ?_ h
      cases v <;> trivial
    · exact isDirect_map hN (w := []) fun _ _ h h' => Blocks.eq_or_eq_of_turn hB h' h
  intro β hβM
  by_cases hsl : IsSliced (M * q) (β.slot M) (ripple (M * q) b (b ^ 2) (β.radius δ))
    (ripple (M * q) b 0 (β.height δ))
  swap
  · exact .of_forall fun ε T hT hβ => absurd (hT.isSliced β hβ) hsl
  have hk : ContDiff ℝ ∞ fun a : ℝ => Real.smoothTransition (5 - a) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hk₀ (a : ℝ) : Real.smoothTransition (5 - a) ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  filter_upwards [hwords β _ _ hβM rfl rfl hsl hk hk₀ fun a ha =>
    Real.smoothTransition.one_of_one_le (by linarith)] with ε hwords T hT hβ x w hw
  obtain ⟨Θ, γ, hΘ, hΘ', -⟩ := hT.isCutFraming β hβ
  have hF (c : Chord (conormalCone (T.knot β))) :
    ((T.path β c.toReebChord).framedChord (T.coordinates β)).IsOver (stripCylinder (c, false)) :=
    isOver_framedChord _
  rw [← List.ofFn_get w, List.map_ofFn] at hw
  obtain ⟨A, hA⟩ := hw.exists_isBuildingWord hF
  obtain ⟨h1, h2⟩ := hwords _ _ _ (hT.knot_eq β hβ) _ (hT.isNaming β hβ) _ Θ hΘ hΘ' _ hF x _ w.get
    A hA
  rw [List.ofFn_get] at h1
  by_cases hlong : x.IsLong → ∃ i, (w.get i).IsLong
  · exact .inl ⟨_, (h1 hlong).2.2⟩
  · push Not at hlong
    refine .inr ⟨hlong.1, fun y hy => ?_⟩
    obtain ⟨i, rfl⟩ := List.get_of_mem hy
    exact hlong.2 i

end KnotFamily

end Thin

end KnotContact

end
