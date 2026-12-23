import Canon.Lemmas.InfinityCat.CommutativeModules.Labelled
import Mathlib.Data.Finite.Sum
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Pieces of a labelled semi-inert map

A piece of a labelled map `a` is an arrow to a pure one `p` such that each point of `p` comes
either from exactly one point of the position of `p` or from exactly one point of `a` outside the
image.  Arrows out of a piece are determined by their composite with it, and among the pieces
through which an arrow to a pure map factors there is a last one.  These are the combinatorics of
the right Kan extension in the proof of Lurie, *Higher algebra*, Theorem 3.4.4.3.

## Main definitions and results

* `InfinityCat.LabelledSemiInert.IsPiece`
* `InfinityCat.LabelledSemiInert.IsPiece.exists_fac`, `InfinityCat.LabelledSemiInert.IsPiece.hom_ext`
* `InfinityCat.LabelledSemiInert.exists_piece_factor`: the last piece of an arrow.
-/

universe u

open CategoryTheory SSet Simplicial

namespace InfinityCat.LabelledSemiInert

variable {n : ℕ} {σ : ComposableArrows FinPtd.{u} n} {a p y : LabelledSemiInert σ}

/-- A point outside the image. -/
def IsFree (a : LabelledSemiInert σ) (z : Fin a.base.obj.right.card) : Prop :=
  ∀ i, a.base.obj.hom i ≠ some z

/-- An arrow to a pure map each of whose points comes from one point of its position or from one
free point of the source. -/
structure IsPiece (f : a ⟶ p) : Prop where
  /-- The target is pure. -/
  isPure : IsPure p
  /-- A free point is not sent into the image. -/
  isFree_of_eq : ∀ {z q}, IsFree a z → f.toHom.hom.right z = some q → IsFree p q
  /-- Free points are not identified. -/
  eq_of_eq : ∀ {z z' q}, IsFree a z → IsFree a z' → f.toHom.hom.right z = some q →
    f.toHom.hom.right z' = some q → z = z'
  /-- Every point is in the image or comes from a free point. -/
  exists_preimage : ∀ q, (∃ i, p.base.obj.hom i = some q) ∨
    ∃ z, IsFree a z ∧ f.toHom.hom.right z = some q

/-- The compatibility of an arrow with the semi-inert maps, at a point. -/
theorem bind_hom (g : a ⟶ y) (i : Fin (σ.obj a.base.obj.left).card) :
    (σ.map g.toHom.hom.left i).bind y.base.obj.hom =
      (a.base.obj.hom i).bind g.toHom.hom.right :=
  congrFun g.toHom.hom.w i

/-- The steps of the chain compose. -/
theorem bind_map {i j l : Fin (n + 1)} (h : i ⟶ j) (h' : j ⟶ l) (x : Fin (σ.obj i).card) :
    (σ.map h x).bind (σ.map h') = σ.map (h ≫ h') x :=
  (congrFun (σ.map_comp h h') x).symm

/-- Arrows out of a piece are determined by their composites with it. -/
theorem IsPiece.hom_ext {f : a ⟶ p} (hf : IsPiece f) {t t' : p ⟶ y} (h : f ≫ t = f ≫ t') :
    t = t' := by
  refine LabelledSemiInert.hom_ext (ObjectProperty.hom_ext _
    (CommaMorphism.ext (Subsingleton.elim _ _) (funext fun q ↦ ?_)))
  rcases hf.exists_preimage q with ⟨i, hi⟩ | ⟨z, -, hz⟩
  · have e := bind_hom t i
    have e' := bind_hom t' i
    rw [Subsingleton.elim t'.toHom.hom.left t.toHom.hom.left, e] at e'
    rw [hi] at e'
    exact e'
  · have e : (f.toHom.hom.right z).bind t.toHom.hom.right =
        (f.toHom.hom.right z).bind t'.toHom.hom.right :=
      congrArg (fun g : a ⟶ y ↦ g.toHom.hom.right z) h
    rw [hz] at e
    exact e

/-- An arrow to a pure map factors through a piece at an earlier position if it forgets what the
piece forgets. -/
theorem IsPiece.exists_fac {f : a ⟶ p} (hf : IsPiece f) (g : a ⟶ y) (hy : IsPure y)
    (hl : SemiInertOver.lev p.base ≤ SemiInertOver.lev y.base)
    (hfree : ∀ z, IsFree a z → f.toHom.hom.right z = none → g.toHom.hom.right z = none)
    (himage : ∀ i, p.base.obj.hom i = none → (σ.map (homOfLE hl) i).bind y.base.obj.hom = none) :
    ∃ t : p ⟶ y, f ≫ t = g := by
  have hval : ∀ q, ∃ v,
      (∀ i, p.base.obj.hom i = some q → (σ.map (homOfLE hl) i).bind y.base.obj.hom = v) ∧
        ∀ z, IsFree a z → f.toHom.hom.right z = some q → g.toHom.hom.right z = v := fun q ↦ by
    rcases hf.exists_preimage q with ⟨i, hi⟩ | ⟨z, hz, hzq⟩
    · refine ⟨(σ.map (homOfLE hl) i).bind y.base.obj.hom, fun i' hi' ↦ ?_,
        fun z hz hzq ↦ absurd hi (hf.isFree_of_eq hz hzq i)⟩
      rw [p.base.property i' i (hi'.trans hi.symm) (by rw [hi']; simp)]
    · exact ⟨g.toHom.hom.right z, fun i hi ↦ absurd hi (hf.isFree_of_eq hz hzq i),
        fun z' hz' hz'q ↦ congrArg g.toHom.hom.right (hf.eq_of_eq hz' hz hz'q hzq)⟩
  choose t ht₁ ht₂ using hval
  refine ⟨⟨ObjectProperty.homMk
    { left := homOfLE hl
      right := t
      w := funext fun i ↦ ?_ }, fun q q' _ ↦ ?_⟩, ?_⟩
  · change (σ.map (homOfLE hl) i).bind y.base.obj.hom = (p.base.obj.hom i).bind t
    cases hi : p.base.obj.hom i with
    | none => exact himage i hi
    | some q => exact ht₁ q i hi
  · rw [hf.isPure q, hy q']
    exact hl
  refine LabelledSemiInert.hom_ext (ObjectProperty.hom_ext _
    (CommaMorphism.ext (Subsingleton.elim _ _) (funext fun z ↦ ?_)))
  change (f.toHom.hom.right z).bind t = g.toHom.hom.right z
  by_cases hz : IsFree a z
  · cases hfz : f.toHom.hom.right z with
    | none => exact (hfree z hz hfz).symm
    | some q => exact (ht₂ q z hz hfz).symm
  obtain ⟨i, hi⟩ := not_forall_not.1 hz
  have ef := bind_hom f i
  have eg := bind_hom g i
  simp only [hi, Option.bind_some] at ef eg
  rw [← ef, ← eg, Subsingleton.elim g.toHom.hom.left (f.toHom.hom.left ≫ homOfLE hl), ← bind_map]
  cases σ.map f.toHom.hom.left i with
  | none => rfl
  | some j =>
    simp only [Option.bind_some]
    cases hj : p.base.obj.hom j with
    | none => exact (himage j hj).symm
    | some q => exact (ht₁ q j hj).symm

/-- Pieces with given images of the points of a position and of the free points exist. -/
theorem exists_piece (a : LabelledSemiInert σ) {j : Fin (n + 1)}
    (hj : SemiInertOver.lev a.base ≤ j) {T : FinPtd.{u}} (β : σ.obj j ⟶ T)
    (hβ : FinPtd.IsSemiInert β)
    (hw : ∀ i, a.base.obj.hom i = none → (σ.map (homOfLE hj) i).bind β = none)
    (S : Fin a.base.obj.right.card → Prop) (hS : ∀ z, S z → IsFree a z ∧ a.label z ≤ j) :
    ∃ (R : FinPtd.{u}) (γ : σ.obj j ⟶ R) (hγ : FinPtd.IsSemiInert γ) (f : a ⟶ (ofSemiInert σ).obj
        (⟨{ left := j, right := R, hom := γ }, hγ⟩ : SemiInertOver σ)),
      IsPiece f ∧ (∀ i, γ i = none ↔ β i = none) ∧
        ∀ z, IsFree a z → (f.toHom.hom.right z = none ↔ ¬ S z) := by
  classical
  let Pt : Type := {q : Fin T.card // ∃ i, β i = some q} ⊕ {z // S z}
  let R : FinPtd.{u} := FinPtd.of (Nat.card Pt)
  let e : Pt ≃ Fin R.card := Finite.equivFin _
  let γ : σ.obj j ⟶ R := fun i ↦
    if h : β i = none then none
    else some (e (.inl ⟨(β i).get (Option.isSome_iff_ne_none.2 h), i, (Option.some_get _).symm⟩))
  have hγ : ∀ i, γ i = none ↔ β i = none := fun i ↦ by by_cases h : β i = none <;> simp [γ, h]
  have hγ' : ∀ i i', γ i = γ i' → β i = β i' := fun i i' h ↦ by
    by_cases h₁ : β i = none
    · rw [(hγ i).2 h₁, eq_comm, hγ] at h
      rw [h₁, h]
    by_cases h₂ : β i' = none
    · rw [(hγ i').2 h₂, hγ] at h
      exact absurd h h₁
    simp only [γ, dif_neg h₁, dif_neg h₂] at h
    have := congrArg Subtype.val (Sum.inl_injective (e.injective (Option.some.inj h)))
    exact (Option.some_get _).symm.trans ((congrArg some this).trans (Option.some_get _))
  let p : SemiInertOver σ := ⟨{ left := j, right := R, hom := γ }, fun i i' h hi ↦
    hβ i i' (hγ' i i' h) fun h' ↦ hi ((hγ i).2 h')⟩
  let φ : a.base.obj.right ⟶ R := fun z ↦
    if hz : IsFree a z then (if h : S z then some (e (.inr ⟨z, h⟩)) else none)
    else (σ.map (homOfLE hj) (not_forall_not.1 hz).choose).bind γ
  have hφ : ∀ i z, a.base.obj.hom i = some z → φ z = (σ.map (homOfLE hj) i).bind γ := fun i z h ↦ by
    have hz : ¬ IsFree a z := fun hz ↦ hz i h
    have e := (not_forall_not.1 hz).choose_spec
    simp only [φ, dif_neg hz]
    rw [a.base.property _ i (e.trans h.symm) (by rw [e]; simp)]
  have hφfree : ∀ z, IsFree a z → ∀ q, φ z = some q → ∃ h : S z, e (.inr ⟨z, h⟩) = q := fun z hz q h ↦ by
    by_cases hS : S z
    · simp only [φ, dif_pos hz, dif_pos hS, Option.some.injEq] at h
      exact ⟨hS, h⟩
    · simp [φ, dif_pos hz, dif_neg hS] at h
  let f : a ⟶ (ofSemiInert σ).obj p :=
    { toHom := ObjectProperty.homMk
        { left := homOfLE hj
          right := φ
          w := funext fun i ↦ by
            change (σ.map (homOfLE hj) i).bind γ = (a.base.obj.hom i).bind φ
            cases hi : a.base.obj.hom i with
            | some z => exact (hφ i z hi).symm
            | none =>
              have := hw i hi
              cases hk : σ.map (homOfLE hj) i with
              | none => rfl
              | some k => rw [hk] at this; exact (hγ k).2 this }
      label_le := fun z q h ↦ by
        change a.label z ≤ j
        change φ z = some q at h
        by_cases hz : IsFree a z
        · exact (hS z (hφfree z hz q h).1).2
        · obtain ⟨i, hi⟩ := not_forall_not.1 hz
          exact (a.label_eq_of_mem_image i z hi).le.trans hj }
  refine ⟨R, γ, p.property, f,
    ⟨fun _ ↦ rfl, fun {z q} hz hq i hi ↦ ?_, fun {z z' q} hz hz' h h' ↦ ?_, fun q ↦ ?_⟩,
    fun i ↦ hγ i, fun z hz ↦ ?_⟩
  · obtain ⟨h, rfl⟩ := hφfree z hz q hq
    change γ i = _ at hi
    by_cases hβi : β i = none
    · rw [(hγ i).2 hβi] at hi; exact absurd hi (by simp)
    · simp only [γ, dif_neg hβi] at hi
      exact absurd (e.injective (Option.some.inj hi)) (by simp)
  · obtain ⟨hS₁, h₁⟩ := hφfree z hz q h
    obtain ⟨hS₂, h₂⟩ := hφfree z' hz' q h'
    exact congrArg Subtype.val (Sum.inr_injective (e.injective (h₁.trans h₂.symm)))
  · obtain ⟨x | x, rfl⟩ := e.surjective q
    · obtain ⟨t, i, hi⟩ := x
      refine Or.inl ⟨i, ?_⟩
      change γ i = _
      simp only [γ, dif_neg (show ¬ β i = none by rw [hi]; simp)]
      exact congrArg (fun t ↦ some (e (.inl t))) (Subtype.ext (Option.some.inj
        ((Option.some_get _).trans hi)))
    · refine Or.inr ⟨x.1, (hS _ x.2).1, ?_⟩
      change φ x.1 = _
      simp only [φ, dif_pos (hS _ x.2).1, dif_pos x.2]
      rfl
  · change φ z = none ↔ _
    by_cases h : S z <;> simp [φ, dif_pos hz, h]

/-- **The last piece of an arrow to a pure map.** -/
theorem exists_piece_factor (g : a ⟶ y) (hy : IsPure y) :
    ∃ (p : LabelledSemiInert σ) (f : a ⟶ p) (t : p ⟶ y), IsPiece f ∧ f ≫ t = g ∧
      SemiInertOver.lev p.base = SemiInertOver.lev y.base ∧
      (SemiInertOver.IsNull y.base → SemiInertOver.IsNull p.base) ∧
      ∀ {p' : LabelledSemiInert σ} (f' : a ⟶ p') (t' : p' ⟶ y), IsPiece f' → f' ≫ t' = g →
        ∃ s : p' ⟶ p, f' ≫ s = f := by
  have hw : ∀ i, a.base.obj.hom i = none →
      (σ.map (homOfLE (leOfHom g.toHom.hom.left)) i).bind y.base.obj.hom = none := fun i hi ↦
    (bind_hom g i).trans (by rw [hi]; rfl)
  obtain ⟨R, γ, hγ, f, hf, hnone, hfree⟩ := exists_piece a (leOfHom g.toHom.hom.left)
    y.base.obj.hom y.base.property hw (fun z ↦ IsFree a z ∧ g.toHom.hom.right z ≠ none)
    fun z hz ↦ ⟨hz.1, by
      obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 hz.2
      exact (g.label_le z q hq).trans (hy q).le⟩
  obtain ⟨t, ht⟩ := hf.exists_fac g hy le_rfl (fun z hz h ↦ by
    have := (hfree z hz).1 h
    simpa [hz] using this) (fun i hi ↦ by
    have := (hnone i).1 hi
    change (σ.map (𝟙 y.base.obj.left) i).bind y.base.obj.hom = none
    rw [σ.map_id]
    exact this)
  refine ⟨_, f, t, hf, ht, rfl, fun h i ↦ (hnone i).2 (h _), fun {p'} f' t' hf' ht' ↦ ?_⟩
  refine hf'.exists_fac f (fun _ ↦ rfl) (leOfHom t'.toHom.hom.left) (fun z hz h ↦ ?_) fun i hi ↦ ?_
  · refine (hfree z hz).2 fun hg ↦ hg.2 ?_
    rw [← ht']
    change (f'.toHom.hom.right z).bind t'.toHom.hom.right = none
    rw [h]
    rfl
  · have := bind_hom t' i
    rw [hi] at this
    change (σ.map t'.toHom.hom.left i).bind γ = none
    cases hk : σ.map t'.toHom.hom.left i with
    | none => rfl
    | some k =>
      rw [hk] at this
      exact (hnone k).2 this

/-- Composing with a piece, an arrow is a piece if and only if it is one. -/
theorem IsPiece.comp_iff {f : a ⟶ p} (hf : IsPiece f) (t : p ⟶ y) :
    IsPiece (f ≫ t) ↔ IsPiece t := by
  have key : ∀ {z r}, (f ≫ t).toHom.hom.right z = some r ↔
      ∃ q, f.toHom.hom.right z = some q ∧ t.toHom.hom.right q = some r := fun {z r} ↦
    Option.bind_eq_some_iff
  constructor <;> intro h
  · refine ⟨h.isPure, fun {q r} hq hr ↦ ?_, fun {q q' r} hq hq' hr hr' ↦ ?_, fun r ↦ ?_⟩
    · rcases hf.exists_preimage q with ⟨i, hi⟩ | ⟨z, hz, hzq⟩
      · exact absurd hi (hq i)
      · exact h.isFree_of_eq hz (key.2 ⟨q, hzq, hr⟩)
    · rcases hf.exists_preimage q with ⟨i, hi⟩ | ⟨z, hz, hzq⟩
      · exact absurd hi (hq i)
      rcases hf.exists_preimage q' with ⟨i, hi⟩ | ⟨z', hz', hz'q⟩
      · exact absurd hi (hq' i)
      obtain rfl := h.eq_of_eq hz hz' (key.2 ⟨q, hzq, hr⟩) (key.2 ⟨q', hz'q, hr'⟩)
      exact Option.some.inj (hzq.symm.trans hz'q)
    · rcases h.exists_preimage r with hr | ⟨z, hz, hzr⟩
      · exact Or.inl hr
      · obtain ⟨q, hq, hqr⟩ := key.1 hzr
        exact Or.inr ⟨q, hf.isFree_of_eq hz hq, hqr⟩
  · refine ⟨h.isPure, fun {z r} hz hr ↦ ?_, fun {z z' r} hz hz' hr hr' ↦ ?_, fun r ↦ ?_⟩
    · obtain ⟨q, hq, hqr⟩ := key.1 hr
      exact h.isFree_of_eq (hf.isFree_of_eq hz hq) hqr
    · obtain ⟨q, hq, hqr⟩ := key.1 hr
      obtain ⟨q', hq', hqr'⟩ := key.1 hr'
      obtain rfl := h.eq_of_eq (hf.isFree_of_eq hz hq) (hf.isFree_of_eq hz' hq') hqr hqr'
      exact hf.eq_of_eq hz hz' hq hq'
    · rcases h.exists_preimage r with hr | ⟨q, hq, hqr⟩
      · exact Or.inl hr
      · rcases hf.exists_preimage q with ⟨i, hi⟩ | ⟨z, hz, hzq⟩
        · exact absurd hi (hq i)
        · exact Or.inr ⟨z, hz, key.2 ⟨q, hzq, hqr⟩⟩

end InfinityCat.LabelledSemiInert
