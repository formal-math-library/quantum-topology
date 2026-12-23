import Canon.Lemmas.InfinityCat.LeftClasses.Basic
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Gluing
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Cocones with a given restriction, piece by piece

Let a shape `L` be obtained from `A` by attaching pieces `M j ⟶ N j` and let `σ` be a section over
`C` of the slice under the restriction to `A` of a diagram on `L`.  The cocones that restrict to
`σ` on `A` are the families over one vertex of cocones on the pieces that restrict to `σ` on
`M j`, and in a quasicategory with pushouts there is a universal one on each piece.

## Main definitions and results

* `InfinityCat.relativeCocones`: the cocones with restriction given by a section.
* `InfinityCat.relativeCocones.exists_isStronglyInitial`: the universal one.
* `InfinityCat.relativeCocones.exists_glue_pieces`, `InfinityCat.relativeCocones.pieces_ext`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet Limits MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

open altSlice

/-- Equality of restrictions does not depend on the name of the restricted diagram. -/
theorem altSlice.comp_restrictTo_eq {C K L Z : SSet.{u}} {p : K ⟶ C} (i : L ⟶ K) {p' p'' : L ⟶ C}
    (h : i ≫ p = p') (h' : i ≫ p = p'') {x y : Z ⟶ altSlice p}
    (e : x ≫ restrictTo i h = y ≫ restrictTo i h) :
    x ≫ restrictTo i h' = y ≫ restrictTo i h' := by
  subst h h'
  exact e

variable {C A L : SSet.{u}}

/-- The cocones under `p` whose restriction along `r` is given by the section `σ`. -/
noncomputable abbrev relativeCocones (r : A ⟶ L) {p : L ⟶ C} {p' : A ⟶ C} (h : r ≫ p = p')
    (σ : C ⟶ altSlice p') : SSet.{u} :=
  pullback σ (restrictTo r h)

namespace relativeCocones

variable (r : A ⟶ L) {p : L ⟶ C} {p' : A ⟶ C} (h : r ≫ p = p') (σ : C ⟶ altSlice p')

/-- The vertex of a relative cocone. -/
noncomputable abbrev proj : relativeCocones r h σ ⟶ C :=
  pullback.fst _ _

/-- The cocone of a relative cocone. -/
noncomputable abbrev cocone : relativeCocones r h σ ⟶ altSlice p :=
  pullback.snd _ _

variable {r h σ}

/-- The cocone of a relative cocone lies over its vertex. -/
@[reassoc]
theorem cocone_forget (hσ : σ ≫ forget p' = 𝟙 C) :
    cocone r h σ ≫ forget p = proj r h σ := by
  rw [← restrictTo_forget r h, ← reassoc_of% pullback.condition (f := σ) (g := restrictTo r h),
    hσ, Category.comp_id]

variable [Quasicategory C]

/-- Relative cocones are left fibred over their vertices. -/
theorem leftFibrations_proj [Mono r] : leftFibrations (proj r h σ) :=
  MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (IsPullback.of_hasPullback σ (restrictTo r h)).flip (leftFibrations_restrictTo r h)

/-- With pushouts and an initial object there is a universal relative cocone. -/
theorem exists_isStronglyInitial [Mono r]
    (hpush : ∀ τ : pushout intervalZero.{u} intervalZero.{u} ⟶ C,
      ∃ c : (altSlice τ) _⦋0⦌, IsStronglyInitial c)
    {o : C _⦋0⦌} (ho : IsStronglyInitial o) (hσ : σ ≫ forget p' = 𝟙 C)
    {a : (altSlice p') _⦋0⦌} (ha : IsStronglyInitial a) {c : (altSlice p) _⦋0⦌}
    (hc : IsStronglyInitial c) :
    ∃ q : (relativeCocones r h σ) _⦋0⦌, IsStronglyInitial q :=
  exists_isStronglyInitial_of_isPullback hpush (fun _ _ _ _ => inferInstance)
    (leftFibrations_forget _) (leftFibrations_forget _) hσ (restrictTo_forget _ _)
    (leftFibrations_restrictTo r h) ho ha hc (IsPullback.of_hasPullback _ _)

end relativeCocones

namespace relativeCocones

variable {J : Type u} {M N : J → SSet.{u}} {l : ∀ j, M j ⟶ N j} {t : ∐ M ⟶ A} {r : A ⟶ L}
  {b : ∐ N ⟶ L} (sq : IsPushout t (Limits.Sigma.map l) r b) (p : L ⟶ C)
  (σ : C ⟶ altSlice (r ≫ p))

include sq in
/-- The boundary of a piece lies in `A`. -/
theorem piece_comm (j : J) :
    l j ≫ Limits.Sigma.ι N j ≫ b = (Limits.Sigma.ι M j ≫ t) ≫ r := by
  rw [← Limits.Sigma.ι_map_assoc, ← sq.w, Category.assoc]

/-- The relative cocones on one piece. -/
noncomputable abbrev piece (j : J) : SSet.{u} :=
  relativeCocones (l j) (p := (Limits.Sigma.ι N j ≫ b) ≫ p)
    (p' := (Limits.Sigma.ι M j ≫ t) ≫ r ≫ p)
    (by rw [← Category.assoc, piece_comm sq j, Category.assoc])
    (σ ≫ restrictTo (Limits.Sigma.ι M j ≫ t) rfl)

/-- Restriction of a relative cocone to a piece. -/
noncomputable def toPiece (j : J) : relativeCocones r (rfl : r ≫ p = _) σ ⟶ piece sq p σ j :=
  pullback.lift (proj r rfl σ)
    (cocone r rfl σ ≫ restrictTo (Limits.Sigma.ι N j ≫ b) rfl)
    (((pullback.condition_assoc _).trans (congrArg (cocone r rfl σ ≫ ·)
      ((restrictTo_comp _ _ _ _).trans ((restrictTo_congr (piece_comm sq j).symm _).trans
        (restrictTo_comp _ _ _ _).symm)))).trans (Category.assoc _ _ _).symm)

/-- Restriction to a piece keeps the vertex. -/
@[reassoc (attr := simp)]
theorem toPiece_proj (j : J) : toPiece sq p σ j ≫ proj _ _ _ = proj r rfl σ :=
  pullback.lift_fst _ _ _

/-- Restriction to a piece restricts the cocone. -/
@[reassoc (attr := simp)]
theorem toPiece_cocone (j : J) : toPiece sq p σ j ≫ cocone _ _ _ =
    cocone r rfl σ ≫ restrictTo (Limits.Sigma.ι N j ≫ b) rfl :=
  pullback.lift_snd _ _ _

variable {σ} (hσ : σ ≫ forget (r ≫ p) = 𝟙 C)

include hσ in
/-- Families of relative cocones on the pieces over one map to `C` glue. -/
theorem exists_glue_pieces {Z : SSet.{u}} (v : Z ⟶ C) (x : ∀ j, Z ⟶ piece sq p σ j)
    (hx : ∀ j, x j ≫ proj _ _ _ = v) :
    ∃ e : Z ⟶ relativeCocones r (rfl : r ≫ p = _) σ,
      e ≫ proj r rfl σ = v ∧ ∀ j, e ≫ toPiece sq p σ j = x j := by
  have hσj : ∀ j, (σ ≫ restrictTo (Limits.Sigma.ι M j ≫ t) rfl) ≫
      forget ((Limits.Sigma.ι M j ≫ t) ≫ r ≫ p) = 𝟙 C := fun j => by
    rw [Category.assoc, restrictTo_forget, hσ]
  have hN : ∀ j, Limits.Sigma.ι N j ≫ b ≫ p = (Limits.Sigma.ι N j ≫ b) ≫ p :=
    fun j => (Category.assoc _ _ _).symm
  obtain ⟨g, hg, hgj⟩ := altSlice.exists_glue (coproductIsCoproduct N) (b ≫ p) v
    (fun i => (x i.as ≫ cocone _ _ _) ≫ restrictTo (𝟙 _) (by rw [Category.id_comp]; exact hN i.as))
    (fun i => by
      rw [Category.assoc, restrictTo_forget, Category.assoc, cocone_forget (hσj i.as)]
      exact hx i.as)
    (by
      rintro ⟨i⟩ ⟨j⟩ f
      obtain rfl : i = j := Discrete.eq_of_hom f
      obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
      exact (congrArg _ (restrictTo_eq_id ((Discrete.functor N).map_id _) _)).trans
        (Category.comp_id _))
  have hgN : ∀ j, g ≫ restrictTo (Limits.Sigma.ι N j) (hN j) = x j ≫ cocone _ _ _ := fun j => by
    have h := congrArg (· ≫ restrictTo (𝟙 _)
      (show 𝟙 _ ≫ Limits.Sigma.ι N j ≫ b ≫ p = (Limits.Sigma.ι N j ≫ b) ≫ p by
        rw [Category.id_comp, hN])) (hgj ⟨j⟩)
    simp only [Category.assoc, restrictTo_comp] at h
    erw [restrictTo_congr (Category.id_comp _), restrictTo_eq_id (Category.id_comp _),
      Category.comp_id] at h
    exact h
  have hB : Limits.Sigma.map l ≫ b ≫ p = t ≫ r ≫ p := by rw [← sq.w_assoc]
  have sqE := isPullback_restrictTo sq (p := p) (rfl : r ≫ p = _) (rfl : b ≫ p = _)
    (rfl : t ≫ r ≫ p = _) hB
  have hgt : (v ≫ σ) ≫ restrictTo t rfl = g ≫ restrictTo (Limits.Sigma.map l) hB := by
    refine altSlice.glue_ext (coproductIsCoproduct M) (t ≫ r ≫ p) _ _ ?_ fun ⟨j⟩ => ?_
    · rw [Category.assoc, restrictTo_forget, Category.assoc v, hσ, Category.comp_id,
        Category.assoc, restrictTo_forget, hg]
    · have hM : Limits.Sigma.ι M j ≫ t ≫ r ≫ p = (Limits.Sigma.ι M j ≫ t) ≫ r ≫ p :=
        (Category.assoc _ _ _).symm
      have hmap : l j ≫ Limits.Sigma.ι N j = Limits.Sigma.ι M j ≫ Limits.Sigma.map l :=
        (Limits.Sigma.ι_map l j).symm
      have hl : l j ≫ (Limits.Sigma.ι N j ≫ b) ≫ p = (Limits.Sigma.ι M j ≫ t) ≫ r ≫ p :=
        (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ p) (piece_comm sq j)).trans (Category.assoc _ _ _))
      refine comp_restrictTo_eq (Limits.Sigma.ι M j) hM _ ?_
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine (congrArg ((v ≫ σ) ≫ ·) (restrictTo_comp _ _ _ _)).trans (Eq.trans ?_
        (congrArg (g ≫ ·) ((restrictTo_comp _ _ _ _).trans ((restrictTo_congr hmap.symm _).trans
          (restrictTo_comp (Limits.Sigma.ι N j) (l j) (hN j) hl).symm))).symm)
      rw [← Category.assoc g, hgN j]
      refine Eq.trans ?_ (((congrArg (x j ≫ ·)
        (pullback.condition (f := σ ≫ restrictTo (Limits.Sigma.ι M j ≫ t) rfl)
          (g := restrictTo (l j) hl))).trans (Category.assoc _ _ _).symm))
      rw [← Category.assoc (x j), hx j]
      exact Category.assoc _ _ _
  refine ⟨pullback.lift v (sqE.lift (v ≫ σ) g hgt) (sqE.lift_fst _ _ _).symm,
    pullback.lift_fst _ _ _, fun j => ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, toPiece_proj, pullback.lift_fst]
    exact (hx j).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (toPiece_cocone sq p σ j)).trans ?_)
    rw [pullback.lift_snd_assoc]
    refine (congrArg (_ ≫ ·)
      (restrictTo_comp b (Limits.Sigma.ι N j) (rfl : b ≫ p = _) (hN j)).symm).trans ?_
    rw [sqE.lift_snd_assoc]
    exact hgN j

include hσ in
/-- A relative cocone is determined by its pieces. -/
theorem pieces_ext {Z : SSet.{u}} (e e' : Z ⟶ relativeCocones r (rfl : r ≫ p = _) σ)
    (h₁ : e ≫ proj r rfl σ = e' ≫ proj r rfl σ)
    (h₂ : ∀ j, e ≫ toPiece sq p σ j = e' ≫ toPiece sq p σ j) : e = e' := by
  have hB : Limits.Sigma.map l ≫ b ≫ p = t ≫ r ≫ p := by rw [← sq.w_assoc]
  have sqE := isPullback_restrictTo sq (p := p) (rfl : r ≫ p = _) (rfl : b ≫ p = _)
    (rfl : t ≫ r ≫ p = _) hB
  refine pullback.hom_ext h₁ (sqE.hom_ext ?_ ?_)
  · rw [Category.assoc, ← pullback.condition, Category.assoc, ← pullback.condition,
      ← Category.assoc, ← Category.assoc e']
    exact congrArg (· ≫ σ) h₁
  · refine altSlice.glue_ext (coproductIsCoproduct N) (b ≫ p) _ _ ?_ fun ⟨j⟩ => ?_
    · simp only [Category.assoc, restrictTo_forget, cocone_forget hσ]
      exact h₁
    · have hN : Limits.Sigma.ι N j ≫ b ≫ p = (Limits.Sigma.ι N j ≫ b) ≫ p :=
        (Category.assoc _ _ _).symm
      refine comp_restrictTo_eq (Limits.Sigma.ι N j) hN _ ?_
      have hR := restrictTo_comp b (Limits.Sigma.ι N j) (rfl : b ≫ p = _) hN
      have h := congrArg (· ≫ cocone _ _ _) (h₂ j)
      simp only [Category.assoc] at h
      erw [toPiece_cocone] at h
      simp only [Category.assoc] at h ⊢
      erw [hR]
      exact h

end relativeCocones

end InfinityCat
