import Canon.Lemmas.InfinityCat.CommutativeModules.Pieces
import Mathlib.Data.Finset.Max

/-!
# Pieces with a single class of points

A pure map is single if all its points lie in the image or if it is null with at most one point.
A labelled map `a` has basic single pieces: one for each free point at its label, the image at the
position of `a`, and the empty ones.  All are inert and keep the labels, the first two kinds
partition the points of `a`, and among the basic pieces through which a single piece factors
there is a last one.

## Main definitions and results

* `InfinityCat.LabelledSemiInert.BasicIndex`, `InfinityCat.LabelledSemiInert.basicArrow`
* `InfinityCat.LabelledSemiInert.existsUnique_kept`: the partition.
* `InfinityCat.LabelledSemiInert.exists_last_basicArrow`
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat.LabelledSemiInert

variable {n : ℕ} {σ : ComposableArrows FinPtd.{u} n} {a p : LabelledSemiInert σ}

/-- All points lie in the image, or the map is null with at most one point. -/
def IsSingle (p : LabelledSemiInert σ) : Prop :=
  (∀ q, ∃ i, p.base.obj.hom i = some q) ∨
    (SemiInertOver.IsNull p.base ∧ ∀ q q' : Fin p.base.obj.right.card, q = q')

/-- The basic pieces: a free point, the image of a map that is not null, and the empty pieces. -/
inductive BasicIndex (a : LabelledSemiInert σ) : Type
  /-- A free point. -/
  | point (z : {z // IsFree a z})
  /-- The image. -/
  | image (h : ¬ SemiInertOver.IsNull a.base)
  /-- The empty piece at a position. -/
  | zero (l : {l // SemiInertOver.lev a.base ≤ l})

/-- Not one of the empty pieces. -/
def BasicIndex.IsKept : BasicIndex a → Prop
  | .zero _ => False
  | _ => True

/-- The position of a basic piece. -/
def BasicIndex.pos : BasicIndex a → Fin (n + 1)
  | .point z => a.label z
  | .image _ => SemiInertOver.lev a.base
  | .zero l => l.1

/-- A basic piece is not before the map. -/
theorem BasicIndex.lev_le_pos : ∀ c : BasicIndex a, SemiInertOver.lev a.base ≤ c.pos
  | .point z => a.lev_le_label z
  | .image _ => le_rfl
  | .zero l => l.2

/-- The free point of a basic piece. -/
def BasicIndex.Keeps : BasicIndex a → Fin a.base.obj.right.card → Prop
  | .point z, w => w = z
  | _, _ => False

/-- The map on the points of the position of a basic piece, before the numbering. -/
def BasicIndex.baseMap : ∀ c : BasicIndex a, σ.obj c.pos ⟶ a.base.obj.right
  | .image _ => a.base.obj.hom
  | _ => fun _ ↦ none

theorem exists_basic (c : BasicIndex a) :
    ∃ (R : FinPtd.{u}) (γ : σ.obj c.pos ⟶ R) (hγ : FinPtd.IsSemiInert γ)
      (f : a ⟶ (ofSemiInert σ).obj
        (⟨{ left := c.pos, right := R, hom := γ }, hγ⟩ : SemiInertOver σ)), IsPiece f ∧
      (∀ i, γ i = none ↔ c.baseMap i = none) ∧
      ∀ z, IsFree a z → (f.toHom.hom.right z = none ↔ ¬ c.Keeps z) := by
  cases c with
  | image h =>
    obtain ⟨R, γ, hγ, f, hf, h₁, h₂⟩ := exists_piece a le_rfl a.base.obj.hom a.base.property
      (fun i hi ↦ by
        change (σ.map (𝟙 a.base.obj.left) i).bind a.base.obj.hom = none
        rw [σ.map_id]
        exact hi) (fun _ ↦ False) fun _ h ↦ h.elim
    exact ⟨R, γ, hγ, f, hf, h₁, h₂⟩
  | point z =>
    obtain ⟨R, γ, hγ, f, hf, h₁, h₂⟩ := exists_piece a (a.lev_le_label z.1)
      (T := a.base.obj.right) (fun _ ↦ none) (FinPtd.IsNull.isSemiInert fun _ ↦ rfl)
      (fun i _ ↦ by cases σ.map (homOfLE (a.lev_le_label z.1)) i <;> rfl) (· = z.1)
      fun w hw ↦ hw.symm ▸ ⟨z.2, le_rfl⟩
    exact ⟨R, γ, hγ, f, hf, h₁, h₂⟩
  | zero l =>
    obtain ⟨R, γ, hγ, f, hf, h₁, h₂⟩ := exists_piece a l.2
      (T := a.base.obj.right) (fun _ ↦ none) (FinPtd.IsNull.isSemiInert fun _ ↦ rfl)
      (fun i _ ↦ by cases σ.map (homOfLE l.2) i <;> rfl) (fun _ ↦ False) fun _ h ↦ h.elim
    exact ⟨R, γ, hγ, f, hf, h₁, h₂⟩

/-- The target of a basic piece. -/
noncomputable def basicObj (c : BasicIndex a) : LabelledSemiInert σ :=
  (ofSemiInert σ).obj
    (⟨{ left := c.pos, right := (exists_basic c).choose, hom := (exists_basic c).choose_spec.choose },
      (exists_basic c).choose_spec.choose_spec.choose⟩ : SemiInertOver σ)

/-- A basic piece. -/
noncomputable def basicArrow (c : BasicIndex a) : a ⟶ basicObj c :=
  (exists_basic c).choose_spec.choose_spec.choose_spec.choose

theorem isPiece_basicArrow (c : BasicIndex a) : IsPiece (basicArrow c) :=
  (exists_basic c).choose_spec.choose_spec.choose_spec.choose_spec.1

theorem basicObj_hom_eq_none_iff (c : BasicIndex a) (i : Fin (σ.obj c.pos).card) :
    (basicObj c).base.obj.hom i = none ↔ c.baseMap i = none :=
  (exists_basic c).choose_spec.choose_spec.choose_spec.choose_spec.2.1 i

theorem basicArrow_eq_none_iff (c : BasicIndex a) {z : Fin a.base.obj.right.card}
    (hz : IsFree a z) : (basicArrow c).toHom.hom.right z = none ↔ ¬ c.Keeps z :=
  (exists_basic c).choose_spec.choose_spec.choose_spec.choose_spec.2.2 z hz

/-- Only the piece of the image is not null. -/
theorem isNull_basicObj {c : BasicIndex a} (hc : ∀ h, c ≠ .image h) :
    SemiInertOver.IsNull (basicObj c).base := fun i ↦ by
  rcases c with z | h | l
  · exact (basicObj_hom_eq_none_iff (.point z) i).2 rfl
  · exact absurd rfl (hc h)
  · exact (basicObj_hom_eq_none_iff (.zero l) i).2 rfl

/-- A point of the image survives only in the piece of the image. -/
theorem basicArrow_eq_none_of_image {c : BasicIndex a} (hc : ∀ h, c ≠ .image h) {i z}
    (hi : a.base.obj.hom i = some z) : (basicArrow c).toHom.hom.right z = none := by
  have h := bind_hom (basicArrow c) i
  rw [hi] at h
  refine h.symm.trans ?_
  cases σ.map (basicArrow c).toHom.hom.left i with
  | none => rfl
  | some j => exact isNull_basicObj hc j

/-- The piece of the image on a point of the image. -/
theorem basicArrow_image_apply (h : ¬ SemiInertOver.IsNull a.base) {i z}
    (hi : a.base.obj.hom i = some z) :
    (basicArrow (.image h)).toHom.hom.right z = (basicObj (.image h)).base.obj.hom i := by
  refine ((bind_hom (basicArrow (.image h)) i).trans (by rw [hi]; rfl)).symm.trans ?_
  change (σ.map (𝟙 a.base.obj.left) i).bind _ = _
  exact congrArg (fun o : Option (Fin (σ.obj a.base.obj.left).card) ↦ o.bind
    (basicObj (.image h)).base.obj.hom) (congrFun (σ.map_id a.base.obj.left) i)

/-- A point of the image survives in the piece of the image. -/
theorem basicArrow_image_ne_none (h : ¬ SemiInertOver.IsNull a.base) {i z}
    (hi : a.base.obj.hom i = some z) : (basicArrow (.image h)).toHom.hom.right z ≠ none := by
  intro hn
  have hnone := (basicObj_hom_eq_none_iff (.image h) i).1
    ((basicArrow_image_apply h hi).symm.trans hn)
  exact absurd (hi.symm.trans hnone) (by simp)

/-- A surviving free point has its own piece. -/
theorem eq_point_of_ne_none {c : BasicIndex a} {z : Fin a.base.obj.right.card} (hz : IsFree a z)
    (h : (basicArrow c).toHom.hom.right z ≠ none) : c = .point ⟨z, hz⟩ := by
  rw [ne_eq, basicArrow_eq_none_iff c hz, not_not] at h
  rcases c with w | _ | _
  · exact congrArg BasicIndex.point (Subtype.ext h.symm)
  · exact h.elim
  · exact h.elim

/-- A surviving point of the image has the piece of the image. -/
theorem eq_image_of_ne_none {c : BasicIndex a} {i z} (hi : a.base.obj.hom i = some z)
    (h : (basicArrow c).toHom.hom.right z ≠ none) :
    c = .image (fun hN ↦ absurd ((hN i).symm.trans hi) (by simp)) :=
  by_contra fun hc ↦ h (basicArrow_eq_none_of_image (fun _ e ↦ hc e) hi)

/-- **The kept basic pieces partition the points.** -/
theorem existsUnique_kept (z : Fin a.base.obj.right.card) :
    ∃! c : BasicIndex a, (basicArrow c).toHom.hom.right z ≠ none := by
  by_cases hz : IsFree a z
  · refine ⟨.point ⟨z, hz⟩, fun h ↦ ?_, fun c hc ↦ eq_point_of_ne_none hz hc⟩
    exact (basicArrow_eq_none_iff _ hz).1 h rfl
  · obtain ⟨i, hi⟩ := not_forall_not.1 hz
    exact ⟨_, basicArrow_image_ne_none _ hi, fun c hc ↦ eq_image_of_ne_none hi hc⟩

/-- A piece is kept exactly if some point survives in it. -/
theorem isKept_iff {c : BasicIndex a} :
    c.IsKept ↔ ∃ z, (basicArrow c).toHom.hom.right z ≠ none := by
  rcases c with z | h | l
  · exact iff_of_true trivial ⟨z.1, fun e ↦ (basicArrow_eq_none_iff _ z.2).1 e rfl⟩
  · obtain ⟨i, hi⟩ := not_forall.1 h
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hi
    exact iff_of_true trivial ⟨z, basicArrow_image_ne_none h hz⟩
  · refine iff_of_false id fun ⟨z, hz⟩ ↦ ?_
    by_cases hf : IsFree a z
    · cases eq_point_of_ne_none hf hz
    · obtain ⟨i, hi⟩ := not_forall_not.1 hf
      cases eq_image_of_ne_none hi hz

/-- The targets of basic pieces are single. -/
theorem isSingle_basicObj (c : BasicIndex a) : IsSingle (basicObj c) := by
  have hkeep : ∀ q, (∀ i, (basicObj c).base.obj.hom i ≠ some q) →
      ∃ z, c.Keeps z ∧ IsFree a z ∧ (basicArrow c).toHom.hom.right z = some q := fun q hq ↦ by
    rcases (isPiece_basicArrow c).exists_preimage q with ⟨i, hi⟩ | ⟨z, hz, hzq⟩
    · exact absurd hi (hq i)
    · refine ⟨z, ?_, hz, hzq⟩
      by_contra h
      exact absurd (hzq.symm.trans ((basicArrow_eq_none_iff c hz).2 h)) (by simp)
  rcases c with w | h | l
  · refine Or.inr ⟨isNull_basicObj (fun _ e ↦ by cases e), fun q q' ↦ ?_⟩
    have hn : ∀ r i, (basicObj (BasicIndex.point w)).base.obj.hom i ≠ some r := fun r i e ↦
      absurd (e.symm.trans (isNull_basicObj (fun _ e ↦ by cases e) i)) (by simp)
    obtain ⟨z, rfl, -, hzq⟩ := hkeep q (hn q)
    obtain ⟨z', rfl, -, hz'q⟩ := hkeep q' (hn q')
    exact Option.some.inj (hzq.symm.trans hz'q)
  all_goals
    refine Or.inl fun q ↦ by_contra fun hq ↦ ?_
    obtain ⟨z, hz, -⟩ := hkeep q (not_exists.1 hq)
    exact hz

/-- **Basic pieces are inert and keep the labels.** -/
theorem isInertHom_basicArrow (c : BasicIndex a) : IsInertHom (basicArrow c) := by
  have hf := isPiece_basicArrow c
  refine ⟨fun q ↦ ?_, fun z q hz ↦ ?_, ?_⟩
  · obtain ⟨z, hzq⟩ : ∃ z, (basicArrow c).toHom.hom.right z = some q := by
      rcases hf.exists_preimage q with ⟨i, hi⟩ | ⟨z, -, hz⟩
      · rcases c with w | h | l
        · exact absurd (hi.symm.trans (isNull_basicObj (fun _ e ↦ by cases e) i)) (by simp)
        · obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 fun e ↦
            absurd (hi.symm.trans ((basicObj_hom_eq_none_iff (.image h) i).2 e)) (by simp)
          exact ⟨z, (basicArrow_image_apply h hz).trans hi⟩
        · exact absurd (hi.symm.trans (isNull_basicObj (fun _ e ↦ by cases e) i)) (by simp)
      · exact ⟨z, hz⟩
    refine ⟨z, hzq, fun z' hz' ↦ ?_⟩
    have hne : (basicArrow c).toHom.hom.right z ≠ none := by rw [hzq]; simp
    have hne' : (basicArrow c).toHom.hom.right z' ≠ none := by rw [hz']; simp
    by_cases h : IsFree a z
    · by_cases h' : IsFree a z'
      · exact hf.eq_of_eq h' h hz' hzq
      · obtain ⟨i, hi⟩ := not_forall_not.1 h'
        cases (eq_point_of_ne_none h hne).symm.trans (eq_image_of_ne_none hi hne')
    · obtain ⟨i, hi⟩ := not_forall_not.1 h
      by_cases h' : IsFree a z'
      · cases (eq_point_of_ne_none h' hne').symm.trans (eq_image_of_ne_none hi hne)
      · obtain ⟨i', hi'⟩ := not_forall_not.1 h'
        have e := eq_image_of_ne_none hi hne
        subst e
        have hN : ¬ SemiInertOver.IsNull a.base := fun hN ↦
          absurd ((hN i).symm.trans hi) (by simp)
        have w := basicArrow_image_apply hN hi
        have w' := basicArrow_image_apply hN hi'
        obtain rfl := (basicObj (.image hN)).base.property i' i
          ((w'.symm.trans hz').trans (w.symm.trans hzq).symm) (fun e ↦ hne' (w'.trans e))
        exact Option.some.inj (hi'.symm.trans hi)
  · have hne : (basicArrow c).toHom.hom.right z ≠ none := by rw [hz]; simp
    by_cases h : IsFree a z
    · obtain rfl := eq_point_of_ne_none h hne
      rfl
    · obtain ⟨i, hi⟩ := not_forall_not.1 h
      obtain rfl := eq_image_of_ne_none hi hne
      exact a.label_eq_of_mem_image i z hi
  · by_cases h : ∀ hN, c ≠ .image hN
    · exact Or.inr (isNull_basicObj h)
    · obtain ⟨hN, hc⟩ := not_forall.1 h
      obtain rfl := not_not.1 hc
      exact Or.inl rfl

/-- **The last basic piece through which a single piece factors.** -/
theorem exists_last_basicArrow {f : a ⟶ p} (hf : IsPiece f) (hp : IsSingle p) :
    ∃ c, (∃ t, basicArrow c ≫ t = f) ∧
      ∀ c', (∃ t, basicArrow c' ≫ t = f) → ∃ s, basicArrow c' ≫ s = basicArrow c := by
  classical
  have hkill : ∀ (c : BasicIndex a) (t : basicObj c ⟶ p), basicArrow c ≫ t = f → ∀ z,
      f.toHom.hom.right z ≠ none → (basicArrow c).toHom.hom.right z ≠ none := fun c t ht z hz hn ↦ by
    refine hz ?_
    rw [← ht]
    change ((basicArrow c).toHom.hom.right z).bind t.toHom.hom.right = none
    rw [hn]
    rfl
  by_cases hall : ∀ q, ∃ i, p.base.obj.hom i = some q
  swap
  · obtain ⟨q, hq⟩ := not_forall.1 hall
    obtain ⟨hN, hsub⟩ := hp.resolve_left hall
    obtain ⟨z, hz, hzq⟩ := (hf.exists_preimage q).resolve_left hq
    refine ⟨.point ⟨z, hz⟩, ?_, fun c' ⟨t, ht⟩ ↦ ?_⟩
    · refine (isPiece_basicArrow _).exists_fac f hf.isPure
        ((f.label_le z q hzq).trans (hf.isPure q).le) (fun w hw hn ↦ ?_) fun i _ ↦ ?_
      · by_contra h
        obtain ⟨q', hq'⟩ := Option.ne_none_iff_exists'.1 h
        exact (basicArrow_eq_none_iff _ hw).1 hn
          (hf.eq_of_eq hw hz hq' (hsub q q' ▸ hzq))
      · generalize σ.map _ i = o
        cases o with
        | none => rfl
        | some j => exact hN j
    · obtain rfl := eq_point_of_ne_none hz (hkill c' t ht z (by rw [hzq]; simp))
      exact ⟨𝟙 _, Category.comp_id _⟩
  have hfree : ∀ w, IsFree a w → f.toHom.hom.right w = none := fun w hw ↦ by
    by_contra h
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 h
    obtain ⟨i, hi⟩ := hall q
    exact hf.isFree_of_eq hw hq i hi
  by_cases hsome : ∃ w, f.toHom.hom.right w ≠ none
  · obtain ⟨w, hw⟩ := hsome
    obtain ⟨i, hi⟩ := not_forall_not.1 fun h ↦ hw (hfree w h)
    have hN : ¬ SemiInertOver.IsNull a.base := fun hN ↦ absurd ((hN i).symm.trans hi) (by simp)
    refine ⟨.image hN, ?_, fun c' ⟨t, ht⟩ ↦ ?_⟩
    · refine (isPiece_basicArrow _).exists_fac f hf.isPure (leOfHom f.toHom.hom.left)
        (fun w hw _ ↦ hfree w hw) fun j hj ↦ ?_
      refine (bind_hom f j).trans ?_
      rw [show a.base.obj.hom j = none from (basicObj_hom_eq_none_iff (.image hN) j).1 hj]
      rfl
    · obtain rfl := eq_image_of_ne_none hi (hkill c' t ht w hw)
      exact ⟨𝟙 _, Category.comp_id _⟩
  push Not at hsome
  let L : Finset (Fin (n + 1)) := Finset.univ.filter fun l ↦ SemiInertOver.lev a.base ≤ l ∧
    ∃ h : l ≤ SemiInertOver.lev p.base, ∀ i, (σ.map (homOfLE h) i).bind p.base.obj.hom = none
  have hmem : SemiInertOver.lev a.base ∈ L := Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl,
    leOfHom f.toHom.hom.left, fun i ↦ (bind_hom f i).trans (by
      cases a.base.obj.hom i with
      | none => rfl
      | some w => exact hsome w)⟩
  obtain ⟨-, hla, hlp, hl⟩ := Finset.mem_filter.1 (L.max'_mem ⟨_, hmem⟩)
  refine ⟨.zero ⟨L.max' ⟨_, hmem⟩, hla⟩, ?_, fun c' ⟨t, ht⟩ ↦ ?_⟩
  · exact (isPiece_basicArrow _).exists_fac f hf.isPure hlp (fun w _ _ ↦ hsome w) fun i _ ↦ hl i
  refine (isPiece_basicArrow c').exists_fac _ (fun _ ↦ rfl) (L.le_max' _ ?_) (fun w hw _ ↦ ?_)
    fun i _ ↦ ?_
  · rcases c' with z | h | l
    case image => exact hmem
    all_goals
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, BasicIndex.lev_le_pos _,
        leOfHom t.toHom.hom.left, fun i ↦ (bind_hom t i).trans ?_⟩
      rw [isNull_basicObj (fun _ e ↦ by cases e) i]
      rfl
  · exact (basicArrow_eq_none_iff _ hw).2 id
  · generalize σ.map _ i = o
    cases o with
    | none => rfl
    | some j =>
      exact isNull_basicObj (c := .zero ⟨L.max' ⟨_, hmem⟩, hla⟩) (fun _ e ↦ by cases e) j

end InfinityCat.LabelledSemiInert
