import Canon.Lemmas.GeometricCanonicalBasis.FlagSchemeBasic
import Canon.Lemmas.GeometricCanonicalBasis.ImageMapSmooth

/-!
# Refining one step of the stable flags

Replace some consecutive steps of a stable flag by one step. `exists_hom_merge` shows that the
morphism between the schemes of stable flags that does this is, locally on the target, a base change
of the scheme of the stable flags of a subquotient. So it has the properties of `flagMap` that are
local on the target and stable under base change.

The proof does this first for the last steps and then for the first steps (`exists_hom_unionStep`):
locally on the target, a representation with a stable subspace is an extension of two others
(`exists_section_imageMap`), and a flag through the subspace is a pair of flags
(`exists_isPullback_coarsening`).
-/

universe u

open CategoryTheory AlgebraicGeometry Limits

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {m m' c c' : ℕ}

/-- In an exact sequence of vector bundles, keep some steps of the flags of the two ends and the
corresponding steps of the flag of the middle term. -/
theorem IsFlagExtension.of_step {S : Scheme.{u}} {n t w : ℕ} {μ : Fin m → ℕ} {μ' : Fin m' → ℕ}
    {η : Fin c → ℕ} {η' : Fin c' → ℕ} {κ : Fin (m + m') → ℕ} {κ' : Fin (c + c') → ℕ}
    {A : Matrix (Fin n) (Fin w) Γ(S, ⊤)} {B : Matrix (Fin t) (Fin n) Γ(S, ⊤)}
    {V'' : BundleFlag t μ S} {V' : BundleFlag w μ' S} {V : BundleFlag n κ S}
    (h : IsFlagExtension A B V'' V' V) {U'' : BundleFlag t η S} {U' : BundleFlag w η' S}
    {U : BundleFlag n κ' S} {s : Fin (c + 1) → Fin (m + 1)} {s' : Fin (c' + 1) → Fin (m' + 1)}
    (h'' : ∀ x r, U''.sub x r = V''.sub x (s r)) (h' : ∀ x r, U'.sub x r = V'.sub x (s' r))
    (h₁ : ∀ x (r : Fin (c + 1)), U.sub x ⟨r, by omega⟩ = V.sub x ⟨s r, by omega⟩)
    (h₂ : ∀ x (r : Fin (c' + 1)), U.sub x ⟨c + r, by omega⟩ = V.sub x ⟨m + s' r, by omega⟩) :
    IsFlagExtension A B U'' U' U where
  map_sub x r := by rw [h₁, h.map_sub, h'']
  sub_add x r := by rw [h₂, h.sub_add, h']

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {t w : I → ℕ}
  {ν : Fin m → I → ℕ} {ν' : Fin m' → I → ℕ} {η : Fin c → I → ℕ} {η' : Fin c' → I → ℕ}

variable (Q : MorphismProperty Scheme.{u}) [Q.IsStableUnderBaseChange] [IsZariskiLocalAtTarget Q]

/-- A property of morphisms that is local on the target and stable under base change may be checked
after base change along `imageMap`, which has sections locally. -/
theorem prop_of_isPullback_imageMap {X Y P P' : Scheme.{u}} {u : P ⟶ P'} {e : P ⟶ X} {e' : P' ⟶ Y}
    {f : X ⟶ Y} (h : IsPullback u e e' f) {ρ : Y ⟶ flagScheme out inn k (t + w) ![t, w]}
    {q : P' ⟶ sequenceScheme out inn k t w} (h' : IsPullback e' q ρ (imageMap out inn k t w))
    (hu : Q u) : Q f := by
  obtain ⟨s, hs, cover⟩ := exists_section_imageMap out inn k t w
  have := fun σ => (hs σ).1
  let 𝒰 : (flagScheme out inn k (t + w) ![t, w]).OpenCover :=
    .mkOfCovers _ _ (fun σ => s σ ≫ imageMap out inn k t w) cover
  refine IsZariskiLocalAtTarget.of_openCover (𝒰.pullback₁ ρ) fun σ => ?_
  let z := h'.lift ((𝒰.pullback₁ ρ).f σ) (pullback.snd ρ (s σ ≫ imageMap out inn k t w) ≫ s σ)
    (pullback.condition.trans (Category.assoc _ _ _).symm)
  have hz : z ≫ e' = (𝒰.pullback₁ ρ).f σ := h'.lift_fst _ _ _
  have h₁ : IsPullback (pullback.fst f ((𝒰.pullback₁ ρ).f σ))
      (pullback.snd f ((𝒰.pullback₁ ρ).f σ)) f (z ≫ e') := by
    rw [hz]
    exact .of_hasPullback _ _
  exact Q.of_isPullback (IsPullback.of_right' h₁ h.flip) hu

/-- Let `f` be the morphism that keeps some steps of the flags of representations on `T ⊕ W`, one of
them being `W`, and `gT` and `gW` the corresponding morphisms for the flags of representations on
`T` and on `W`. Then `f` has a property that is local on the target and stable under base change if
all base changes of the product of `gT` and `gW` have it. -/
theorem prop_of_step (hη : ∑ r, η r = t) (hη' : ∑ r, η' r = w)
    {gT : flagScheme out inn k t ν ⟶ flagScheme out inn k t η}
    (hT : gT ≫ flagMap out inn k t η = flagMap out inn k t ν) {s : Fin (c + 1) → Fin (m + 1)}
    (hT' : ∀ ⦃T : Scheme.{u}⦄ (g : T ⟶ flagScheme out inn k t ν) i x r,
      (flagPoint (g ≫ gT) i).sub x r = (flagPoint g i).sub x (s r))
    {gW : flagScheme out inn k w ν' ⟶ flagScheme out inn k w η'}
    (hW : gW ≫ flagMap out inn k w η' = flagMap out inn k w ν') {s' : Fin (c' + 1) → Fin (m' + 1)}
    (hs' : s' 0 = 0)
    (hW' : ∀ ⦃T : Scheme.{u}⦄ (g : T ⟶ flagScheme out inn k w ν') i x r,
      (flagPoint (g ≫ gW) i).sub x r = (flagPoint g i).sub x (s' r))
    {f : flagScheme out inn k (t + w) (Fin.append ν ν') ⟶
      flagScheme out inn k (t + w) (Fin.append η η')}
    (hf : f ≫ flagMap out inn k (t + w) (Fin.append η η') =
      flagMap out inn k (t + w) (Fin.append ν ν'))
    (hf₁ : ∀ ⦃T : Scheme.{u}⦄ (g : T ⟶ flagScheme out inn k (t + w) (Fin.append ν ν')) i x
      (r : Fin (c + 1)), (flagPoint (g ≫ f) i).sub x ⟨r, by omega⟩ =
        (flagPoint g i).sub x ⟨s r, by omega⟩)
    (hf₂ : ∀ ⦃T : Scheme.{u}⦄ (g : T ⟶ flagScheme out inn k (t + w) (Fin.append ν ν')) i x
      (r : Fin (c' + 1)), (flagPoint (g ≫ f) i).sub x ⟨c + r, by omega⟩ =
        (flagPoint g i).sub x ⟨m + s' r, by omega⟩)
    (h : ∀ ⦃P' : Scheme.{u}⦄ (α' : P' ⟶ flagScheme out inn k t η)
      (β' : P' ⟶ flagScheme out inn k w η'), ∃ (P : Scheme.{u}) (u : P ⟶ P')
        (α : P ⟶ flagScheme out inn k t ν) (β : P ⟶ flagScheme out inn k w ν'), Q u ∧
        α ≫ gT = u ≫ α' ∧ β ≫ gW = u ≫ β' ∧
          ∀ ⦃T : Scheme.{u}⦄ (x : T ⟶ flagScheme out inn k t ν) (y : T ⟶ flagScheme out inn k w ν')
            (z : T ⟶ P'), x ≫ gT = z ≫ α' → y ≫ gW = z ≫ β' →
              ∃! l : T ⟶ P, l ≫ α = x ∧ l ≫ β = y ∧ l ≫ u = z) : Q f := by
  obtain ⟨ρ, hρ, hρ'⟩ := exists_coarsening (out := out) (inn := inn) (k := k) hη hη'
  have h₁ := IsPullback.of_hasPullback (flagMap out inn k t η) (quotMap out inn k t w)
  have h₂ := IsPullback.of_hasPullback (flagMap out inn k w η') (subMap out inn k t w)
  have h₃ := IsPullback.of_hasPullback
    (pullback.snd (flagMap out inn k t η) (quotMap out inn k t w))
    (pullback.snd (flagMap out inn k w η') (subMap out inn k t w))
  obtain ⟨P', α', β', q', hα', hβ', hP'⟩ : ∃ (P' : Scheme.{u}) (α' : P' ⟶ flagScheme out inn k t η)
      (β' : P' ⟶ flagScheme out inn k w η') (q' : P' ⟶ sequenceScheme out inn k t w),
      α' ≫ flagMap out inn k t η = q' ≫ quotMap out inn k t w ∧
      β' ≫ flagMap out inn k w η' = q' ≫ subMap out inn k t w ∧
      ∀ ⦃T : Scheme.{u}⦄ (x : T ⟶ flagScheme out inn k t η) (y : T ⟶ flagScheme out inn k w η')
        (z : T ⟶ sequenceScheme out inn k t w),
        x ≫ flagMap out inn k t η = z ≫ quotMap out inn k t w →
          y ≫ flagMap out inn k w η' = z ≫ subMap out inn k t w →
            ∃! l : T ⟶ P', l ≫ α' = x ∧ l ≫ β' = y ∧ l ≫ q' = z := by
    refine ⟨_, _, _, _, ?_, ?_, fun T x y z => existsUnique_of_isPullback h₁ h₂ h₃⟩
    · rw [Category.assoc, h₁.w, Category.assoc]
    · rw [Category.assoc, h₂.w, Category.assoc, h₃.w_assoc]
  obtain ⟨e', he', h'⟩ := exists_isPullback_coarsening hα' hβ' hP' hρ hρ'
  obtain ⟨P, u, α, β, hu, hα, hβ, hP⟩ := h α' β'
  have hP'' ⦃T : Scheme.{u}⦄ (x : T ⟶ flagScheme out inn k t ν) (y : T ⟶ flagScheme out inn k w ν')
      (z : T ⟶ sequenceScheme out inn k t w)
      (hx : x ≫ flagMap out inn k t ν = z ≫ quotMap out inn k t w)
      (hy : y ≫ flagMap out inn k w ν' = z ≫ subMap out inn k t w) :
      ∃! l : T ⟶ P, l ≫ α = x ∧ l ≫ β = y ∧ l ≫ u ≫ q' = z := by
    obtain ⟨l', ⟨h₁, h₂, h₃⟩, hl'⟩ := hP' (x ≫ gT) (y ≫ gW) z (by rw [Category.assoc, hT, hx])
      (by rw [Category.assoc, hW, hy])
    obtain ⟨l, ⟨h₄, h₅, h₆⟩, hl⟩ := hP x y l' h₁.symm h₂.symm
    refine ⟨l, ⟨h₄, h₅, by rw [← Category.assoc, h₆, h₃]⟩, fun v ⟨h₇, h₈, h₉⟩ =>
      hl v ⟨h₇, h₈, hl' _ ⟨?_, ?_, ?_⟩⟩⟩
    · rw [Category.assoc, ← hα, ← Category.assoc, h₇]
    · rw [Category.assoc, ← hβ, ← Category.assoc, h₈]
    · rw [Category.assoc, h₉]
  obtain ⟨e, he, h''⟩ := exists_isPullback_coarsening (α := α) (β := β) (q := u ≫ q') (ρ := f ≫ ρ)
    (by rw [← hT, ← Category.assoc, hα, Category.assoc, hα', Category.assoc])
    (by rw [← hW, ← Category.assoc, hβ, Category.assoc, hβ', Category.assoc]) hP''
    (by rw [Category.assoc, hρ, hf]) fun T g i x => by
      rw [← Category.assoc, hρ']
      exact (hf₂ g i x 0).trans (congrArg _ (Fin.ext (by simp [hs'])))
  have hf' : u ≫ e' = e ≫ f := by
    refine hom_flagScheme_ext ?_ fun i => ?_
    · have h₃ := h''.w
      rw [Category.assoc, ← Category.assoc] at h₃
      rw [Category.assoc, ← hρ, ← Category.assoc e', h'.w, ← Category.assoc (e ≫ f), h₃]
      simp only [Category.assoc]
    · have h₃ := (he' i).pullback u
      rw [← flagPoint_comp, ← flagPoint_comp, ← flagPoint_comp, ← hα, ← hβ] at h₃
      have h₄ := (he i).of_step (hT' α i) (hW' β i) (hf₁ e i) (hf₂ e i)
      rw [RepSequence.pullback_comp] at h₄
      exact h₃.eq h₄ (((universalSequence out inn k t w).pullback _).pullback u |>.isExactPair i)
        rfl
  exact prop_of_isPullback_imageMap Q (.of_right h''.flip hf' h'.flip) h' hu

/-- The selection of steps of a flag of a direct sum that corresponds to selections `s` and `s'` of
steps of the flags of the two summands. -/
def unionStep (s : Fin (c + 1) → Fin (m + 1)) (s' : Fin (c' + 1) → Fin (m' + 1))
    (r : Fin (c + c' + 1)) : Fin (m + m' + 1) :=
  if h : r.1 < c then ⟨s ⟨r.1, by omega⟩, by omega⟩ else ⟨m + s' ⟨r.1 - c, by omega⟩, by omega⟩

/-- The map between the numbers of blocks that corresponds to `unionStep`. -/
def unionBlock (π : Fin m → Fin c) (π' : Fin m' → Fin c') : Fin (m + m') → Fin (c + c') :=
  Fin.append (Fin.castAdd c' ∘ π) (Fin.natAdd c ∘ π')

variable {s : Fin (c + 1) → Fin (m + 1)} {s' : Fin (c' + 1) → Fin (m' + 1)} {π : Fin m → Fin c}
  {π' : Fin m' → Fin c'}

/-- If `s`, `s'` select the steps where the blocks of `π`, `π'` begin, then `unionStep s s'` does so
for `unionBlock π π'`. -/
theorem unionStep_le_iff (hs : ∀ r j, (s r).1 ≤ j.1 ↔ r.1 ≤ (π j).1)
    (hs' : ∀ r j, (s' r).1 ≤ j.1 ↔ r.1 ≤ (π' j).1) (r : Fin (c + c' + 1)) (j : Fin (m + m')) :
    (unionStep s s' r).1 ≤ j.1 ↔ r.1 ≤ (unionBlock π π' j).1 := by
  unfold unionStep unionBlock
  induction j using Fin.addCases with
  | left j =>
    have := hs ⟨r.1 ⊓ c, by omega⟩ j
    split_ifs with h
    · simpa [h.le] using this
    · simp; omega
  | right j =>
    split_ifs with h
    · simp; omega
    · have := hs' ⟨r.1 - c, by omega⟩ j
      simp at this ⊢
      omega

omit [Finite I] in
/-- The dimensions of the blocks of a direct sum are those of the blocks of the two summands. -/
theorem sum_unionBlock (h : ∀ r', ∑ r with π r = r', ν r = η r')
    (h' : ∀ r', ∑ r with π' r = r', ν' r = η' r') (r : Fin (c + c')) :
    ∑ j with unionBlock π π' j = r, Fin.append ν ν' j = Fin.append η η' r := by
  have h₁ (i : Fin c) (j : Fin c') : Fin.castAdd c' i ≠ Fin.natAdd c j := by
    simp [Fin.ext_iff]; omega
  simp only [Finset.sum_filter] at h h'
  rw [Finset.sum_filter, Fin.sum_univ_add]
  simp only [unionBlock, Fin.append_left, Fin.append_right, Function.comp_apply]
  induction r using Fin.addCases with
  | left r => simp [(h₁ _ _).symm, h]
  | right r => simp [h₁, h']

section Union

variable (hs : ∀ r j, (s r).1 ≤ j.1 ↔ r.1 ≤ (π j).1)
  (hs' : ∀ r j, (s' r).1 ≤ j.1 ↔ r.1 ≤ (π' j).1) (h : ∀ r', ∑ r with π r = r', ν r = η r')
  (h' : ∀ r', ∑ r with π' r = r', ν' r = η' r') (hη : ∑ r, η r = t) (hη' : ∑ r, η' r = w)
  {gT : flagScheme out inn k t ν ⟶ flagScheme out inn k t η}
  (hT : gT ≫ flagMap out inn k t η = flagMap out inn k t ν)
  (hT' : ∀ ⦃T : Scheme.{u}⦄ (g : T ⟶ flagScheme out inn k t ν) i x r,
    (flagPoint (g ≫ gT) i).sub x r = (flagPoint g i).sub x (s r))
  {gW : flagScheme out inn k w ν' ⟶ flagScheme out inn k w η'}
  (hW : gW ≫ flagMap out inn k w η' = flagMap out inn k w ν')
  (hW' : ∀ ⦃T : Scheme.{u}⦄ (g : T ⟶ flagScheme out inn k w ν') i x r,
    (flagPoint (g ≫ gW) i).sub x r = (flagPoint g i).sub x (s' r))

include hs hs' h h' hη hη' hT hT' hW hW' in
/-- Two maps that coarsen the flags of the summands give the one that coarsens the flags of the
direct sum. It has every local property that is stable under base change and that the two maps have
together. -/
theorem exists_hom_unionStep :
    ∃ f : flagScheme out inn k (t + w) (Fin.append ν ν') ⟶
        flagScheme out inn k (t + w) (Fin.append η η'),
      f ≫ flagMap out inn k (t + w) (Fin.append η η') =
        flagMap out inn k (t + w) (Fin.append ν ν') ∧
      (∀ ⦃T : Scheme.{u}⦄ (g : T ⟶ flagScheme out inn k (t + w) (Fin.append ν ν')) i x r,
        (flagPoint (g ≫ f) i).sub x r = (flagPoint g i).sub x (unionStep s s' r)) ∧
      ∀ (Q : MorphismProperty Scheme.{u}) [Q.IsStableUnderBaseChange] [IsZariskiLocalAtTarget Q],
        (∀ ⦃P' : Scheme.{u}⦄ (α' : P' ⟶ flagScheme out inn k t η)
          (β' : P' ⟶ flagScheme out inn k w η'), ∃ (P : Scheme.{u}) (u : P ⟶ P')
            (α : P ⟶ flagScheme out inn k t ν) (β : P ⟶ flagScheme out inn k w ν'), Q u ∧
            α ≫ gT = u ≫ α' ∧ β ≫ gW = u ≫ β' ∧
              ∀ ⦃T : Scheme.{u}⦄ (x : T ⟶ flagScheme out inn k t ν)
                (y : T ⟶ flagScheme out inn k w ν') (z : T ⟶ P'), x ≫ gT = z ≫ α' →
                  y ≫ gW = z ≫ β' → ∃! l : T ⟶ P, l ≫ α = x ∧ l ≫ β = y ∧ l ≫ u = z) → Q f := by
  obtain ⟨f, hf, hf'⟩ := exists_hom_flagScheme_of_step (out := out) (inn := inn) (k := k)
    (d := t + w) (sum_unionBlock h h') (unionStep_le_iff hs hs')
  have h₁ : s (Fin.last c) = Fin.last m := by
    by_contra hne
    have := hs (Fin.last c) ⟨s (Fin.last c), Fin.val_lt_last hne⟩
    simp at this
    omega
  have h₂ : s' 0 = 0 := by
    by_contra hne
    have := hs' 0 ⟨0, by have := (s' 0).2; have := Fin.pos_iff_ne_zero.2 hne; omega⟩
    simp at this
    exact hne this
  refine ⟨f, hf, hf', fun Q _ _ => prop_of_step Q hη hη' hT hT' hW h₂ hW' hf (fun T g i x r => ?_)
    fun T g i x r => ?_⟩
  · rw [hf']
    congr 1
    unfold unionStep
    split_ifs with hr
    · rfl
    · obtain rfl : r = Fin.last c := Fin.ext (by have := r.2; simp at hr ⊢; omega)
      simp [h₁, h₂]
  · rw [hf']
    congr 1
    simp [unionStep]

end Union

omit [IsZariskiLocalAtTarget Q] in
/-- The fibre product of a morphism `g` with an identity, over `α'` and `β'`. -/
theorem exists_fibreProduct_id {X X' Y P' : Scheme.{u}} {g : X ⟶ X'} (hg : Q g) (α' : P' ⟶ X')
    (β' : P' ⟶ Y) : ∃ (P : Scheme.{u}) (u : P ⟶ P') (α : P ⟶ X) (β : P ⟶ Y), Q u ∧
      α ≫ g = u ≫ α' ∧ β = u ≫ β' ∧ ∀ ⦃T : Scheme.{u}⦄ (x : T ⟶ X) (y : T ⟶ Y) (z : T ⟶ P'),
        x ≫ g = z ≫ α' → y = z ≫ β' → ∃! l : T ⟶ P, l ≫ α = x ∧ l ≫ β = y ∧ l ≫ u = z := by
  refine ⟨pullback g α', pullback.snd _ _, pullback.fst _ _, _,
    Q.of_isPullback (.of_hasPullback g α') hg, pullback.condition, rfl, fun T x y z hx hy =>
      ⟨pullback.lift x z hx, ⟨pullback.lift_fst _ _ _, ?_, pullback.lift_snd _ _ _⟩,
        fun l ⟨h₁, _, h₃⟩ => pullback.hom_ext ?_ ?_⟩⟩
  · rw [← Category.assoc, pullback.lift_snd, hy]
  · rw [h₁, pullback.lift_fst]
  · rw [h₃, pullback.lift_snd]

omit [Q.IsStableUnderBaseChange] in
/-- A property that is local on the target holds for morphisms to an empty scheme. -/
theorem prop_of_isEmpty {X Y : Scheme.{u}} [IsEmpty Y] (f : X ⟶ Y) : Q f :=
  IsZariskiLocalAtTarget.of_iSup_eq_top (fun i : PEmpty.{u + 1} => i.elim)
    (TopologicalSpace.Opens.ext (Subsingleton.elim _ _)) fun i => i.elim

variable (out inn k) in
/-- **Refining one step of a flag.** Let `κ` be a type of flags on the graded vector space of
dimension `c`. The morphism that replaces the steps of type `κ` of a flag by one step is, locally on
the target, a base change of the scheme of stable flags of type `κ`. -/
theorem exists_hom_merge {a p b : ℕ} (d : I → ℕ) (ν₁ : Fin a → I → ℕ) {κ : Fin p → I → ℕ}
    (ν₂ : Fin b → I → ℕ) {c : I → ℕ} (hκ : ∑ r, κ r = c) :
    ∃ f : flagScheme out inn k d (Fin.append ν₁ (Fin.append κ ν₂)) ⟶
        flagScheme out inn k d (Fin.append ν₁ (Fin.append ![c] ν₂)),
      f ≫ flagMap out inn k d _ = flagMap out inn k d _ ∧
      ∀ (Q : MorphismProperty Scheme.{u}) [Q.IsStableUnderBaseChange] [IsZariskiLocalAtTarget Q],
        Q (flagMap out inn k c κ) → Q f := by
  by_cases hd : ∑ r, ν₁ r + (c + ∑ r, ν₂ r) = d
  · subst hd
    let s : Fin 2 → Fin (p + 1) := ![0, Fin.last p]
    have hs (r : Fin 2) (j : Fin p) : (s r).1 ≤ j.1 ↔ r.1 ≤ ((fun _ => 0 : Fin p → Fin 1) j).1 := by
      fin_cases r <;> simp [s]
    have h (r' : Fin 1) : ∑ r with (fun _ => 0 : Fin p → Fin 1) r = r', κ r = ![c] r' := by
      simp [Subsingleton.elim r' 0, hκ]
    have hid {n : ℕ} (μ : Fin n → I → ℕ) (r : Fin n) : ∑ j with id j = r, μ j = μ r := by
      simp [Finset.sum_filter]
    obtain ⟨g, hg, hg'⟩ := exists_hom_flagScheme_of_step (out := out) (inn := inn) (k := k)
      (d := c) h hs
    obtain ⟨g₂, hg₂, hg₂', H₂⟩ := exists_hom_unionStep (out := out) (inn := inn) (k := k)
      (s' := id) (π' := id) hs (fun _ _ => Iff.rfl) h (hid ν₂) (by simp) rfl hg hg'
      (Category.id_comp _) (fun T g i x r => by rw [Category.comp_id]; rfl)
    have hc : ∑ r, Fin.append ![c] ν₂ r = c + ∑ r, ν₂ r := by
      rw [Fin.sum_univ_add]
      simp
    obtain ⟨f, hf, -, H⟩ := exists_hom_unionStep (out := out) (inn := inn) (k := k)
      (s := id) (π := id) (fun _ _ => Iff.rfl) (unionStep_le_iff hs fun _ _ => Iff.rfl) (hid ν₁)
      (sum_unionBlock h (hid ν₂)) rfl hc (Category.id_comp _)
      (fun T g i x r => by rw [Category.comp_id]; rfl) hg₂ hg₂'
    refine ⟨f, hf, fun Q _ _ hQ => H Q fun P' α' β' => ?_⟩
    have := isIso_flagMap out inn k c ![c] rfl
    have hQg : Q g := by
      rwa [← hg, Q.cancel_right_of_respectsIso] at hQ
    have hQg₂ : Q g₂ := H₂ Q fun P' α' β' => by
      simpa only [Category.comp_id] using exists_fibreProduct_id Q hQg α' β'
    obtain ⟨P, u, β, α, hu, hβ, hα, hP⟩ := exists_fibreProduct_id Q hQg₂ β' α'
    refine ⟨P, u, α, β, hu, by rw [Category.comp_id, hα], hβ, fun T x y z hx hy => ?_⟩
    rw [Category.comp_id] at hx
    simpa only [and_left_comm] using hP y x z hy hx
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hd
    have h₁ := isEmpty_flagScheme out inn k d (Fin.append ν₁ (Fin.append κ ν₂)) (i := i) <| by
      simpa [Fin.sum_univ_add, ← hκ] using hi
    have h₂ := isEmpty_flagScheme out inn k d (Fin.append ν₁ (Fin.append ![c] ν₂)) (i := i) <| by
      simpa [Fin.sum_univ_add] using hi
    exact ⟨(isInitialOfIsEmpty).to _, isInitialOfIsEmpty.hom_ext _ _, fun Q _ _ _ =>
      prop_of_isEmpty Q _⟩

end ComparisonTheorems.GeometricCanonicalBasis
