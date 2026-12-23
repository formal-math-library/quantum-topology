import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations
import Canon.Lemmas.InfinityCat.MappingSpaces.FibrePassage
import Canon.Lemmas.SSet.CoconeSpaceAltSlice
import Canon.Lemmas.SSet.CompactIso

/-!
# Comma objects: cylinders, base change and retracts

A map to a comma object is a map to the product of the two sources with a cylinder between the two
images.  Comma objects base change along maps of a source, and a retract up to homotopy over the
base keeps the property that the base change along a map is a weak equivalence.

## Main results

* `SSet.commaCylinder`: the cylinder of a map to a comma object, with
  `SSet.exists_commaCylinder_eq` and `SSet.comma_hom_ext`.
* `SSet.exists_isPullback_comma_precomp`: base change of a comma object.
* `SSet.IsWeakEquivalence.of_retract`: weak equivalences are closed under retracts up to
  homotopy.
* `SSet.isWeakEquivalence_fst_of_retract_over`: the same for base changes of retracts over a base.
-/

universe u

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial

namespace SSet

variable {E F B T T' : SSet.{u}} {p : E ⟶ B} {q : F ⟶ B}

/-- The cylinder of a map to a comma object, from the first image to the second. -/
noncomputable def commaCylinder (f : T ⟶ comma p q) : T ⊗ Δ[1] ⟶ B :=
  lift (snd T Δ[1]) (fst T Δ[1]) ≫ uncurry (f ≫ comma.toArrow p q)

/-- The condition on a cylinder to define, with a map to the product, a map to a comma object. -/
theorem comma_condition_iff (G : (Δ[1] : SSet.{u}) ⊗ T ⟶ B) (e : T ⟶ E ⊗ F) :
    curry G ≫ lift (B.evVertex 0) (B.evVertex 1) =
        e ≫ ((p ≫ B.toEHomStdSimplexZero) ⊗ₘ (q ≫ B.toEHomStdSimplexZero)) ↔
      ((const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ T ≫ G =
          snd Δ[0] T ≫ e ≫ fst E F ≫ p) ∧
        ((const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ T ≫ G =
          snd Δ[0] T ≫ e ≫ snd E F ≫ q) := by
  have hp : e ≫ fst E F ≫ p ≫ B.toEHomStdSimplexZero =
      curry (snd Δ[0] T ≫ e ≫ fst E F ≫ p) := by
    simpa only [Category.assoc] using comp_toEHomStdSimplexZero (e ≫ fst E F ≫ p)
  have hq : e ≫ snd E F ≫ q ≫ B.toEHomStdSimplexZero =
      curry (snd Δ[0] T ≫ e ≫ snd E F ≫ q) := by
    simpa only [Category.assoc] using comp_toEHomStdSimplexZero (e ≫ snd E F ≫ q)
  have hi : ∀ i : Fin 2, curry G ≫ B.evVertex i =
      curry ((const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ T ≫ G) :=
    fun i => curry_comp_eHomWhiskerRight _ _
  constructor
  · intro h
    have h0 := congrArg (· ≫ fst _ _) h
    have h1 := congrArg (· ≫ snd _ _) h
    simp only [Category.assoc, lift_fst, lift_snd, tensorHom_fst, tensorHom_snd] at h0 h1
    exact ⟨curry_injective ((hi 0).symm.trans (h0.trans hp)),
      curry_injective ((hi 1).symm.trans (h1.trans hq))⟩
  · rintro ⟨h0, h1⟩
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst, tensorHom_fst]
      exact (hi 0).trans ((congrArg curry h0).trans hp.symm)
    · simp only [Category.assoc, lift_snd, tensorHom_snd]
      exact (hi 1).trans ((congrArg curry h1).trans hq.symm)

/-- The arrow of a map to a comma object has the two images as ends. -/
theorem uncurry_toArrow_ends (f : T ⟶ comma p q) :
    ((const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ T ≫
        uncurry (f ≫ comma.toArrow p q) = snd Δ[0] T ≫ (f ≫ comma.toProd p q) ≫ fst E F ≫ p) ∧
      ((const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ T ≫
        uncurry (f ≫ comma.toArrow p q) = snd Δ[0] T ≫ (f ≫ comma.toProd p q) ≫ snd E F ≫ q) := by
  refine (comma_condition_iff _ _).1 ?_
  rw [curry_uncurry]
  exact (Category.assoc _ _ _).trans ((f ≫= pullback.condition).trans (Category.assoc _ _ _).symm)

/-- The cylinder of a map to a comma object starts at the first image. -/
theorem ι₀_commaCylinder (f : T ⟶ comma p q) :
    ι₀ ≫ commaCylinder f = f ≫ comma.toProd p q ≫ fst E F ≫ p := by
  have e : (ι₀ : T ⟶ T ⊗ Δ[1]) ≫ lift (snd T Δ[1]) (fst T Δ[1]) =
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ T := by
    ext n x <;> rfl
  rw [commaCylinder, ← Category.assoc, e, Category.assoc, (uncurry_toArrow_ends f).1,
    lift_snd_assoc, Category.id_comp, Category.assoc]

/-- The cylinder of a map to a comma object ends at the second image. -/
theorem ι₁_commaCylinder (f : T ⟶ comma p q) :
    ι₁ ≫ commaCylinder f = f ≫ comma.toProd p q ≫ snd E F ≫ q := by
  have e : (ι₁ : T ⟶ T ⊗ Δ[1]) ≫ lift (snd T Δ[1]) (fst T Δ[1]) =
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
        (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ T := by
    ext n x <;> rfl
  rw [commaCylinder, ← Category.assoc, e, Category.assoc, (uncurry_toArrow_ends f).2,
    lift_snd_assoc, Category.id_comp, Category.assoc]

/-- The cylinder of a restricted map. -/
theorem commaCylinder_comp (j : T' ⟶ T) (f : T ⟶ comma p q) :
    commaCylinder (j ≫ f) = (j ▷ Δ[1]) ≫ commaCylinder f := by
  have e : lift (snd T' Δ[1]) (fst T' Δ[1]) ≫ Δ[1] ◁ j =
      (j ▷ Δ[1]) ≫ lift (snd T Δ[1]) (fst T Δ[1]) := by
    ext n x <;> rfl
  have e' : uncurry ((j ≫ f) ≫ comma.toArrow p q) = Δ[1] ◁ j ≫ uncurry (f ≫ comma.toArrow p q) :=
    (congrArg uncurry (Category.assoc j f _)).trans (uncurry_natural_left _ _)
  exact (congrArg (lift (snd T' Δ[1]) (fst T' Δ[1]) ≫ ·) e').trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans (Category.assoc _ _ _)))

/-- A map to a comma object is determined by its cylinder and its map to the product. -/
theorem comma_hom_ext {f f' : T ⟶ comma p q} (hc : commaCylinder f = commaCylinder f')
    (he : f ≫ comma.toProd p q = f' ≫ comma.toProd p q) : f = f' :=
  pullback.hom_ext (uncurry_injective (eq_of_lift_snd_fst_comp_eq hc)) he

/-- A map to the product and a cylinder between its two images give a map to the comma object. -/
theorem exists_commaCylinder_eq (e : T ⟶ E ⊗ F) (h : T ⊗ Δ[1] ⟶ B)
    (h₀ : ι₀ ≫ h = e ≫ fst E F ≫ p) (h₁ : ι₁ ≫ h = e ≫ snd E F ≫ q) :
    ∃ f : T ⟶ comma p q, commaCylinder f = h ∧ f ≫ comma.toProd p q = e := by
  have c := (comma_condition_iff (p := p) (q := q)
    (lift (snd Δ[1] T) (fst Δ[1] T) ≫ h) e).2 ⟨by
      rw [← Category.assoc, whiskerRight_const_comp_lift_snd_fst, Category.assoc]
      exact congrArg (snd Δ[0] T ≫ ·) h₀, by
      rw [← Category.assoc, whiskerRight_const_comp_lift_snd_fst, Category.assoc]
      exact congrArg (snd Δ[0] T ≫ ·) h₁⟩
  refine ⟨pullback.lift _ e c, ?_, pullback.lift_snd _ _ _⟩
  exact (congrArg (lift (snd T Δ[1]) (fst T Δ[1]) ≫ ·)
    ((congrArg uncurry (pullback.lift_fst _ _ _)).trans (uncurry_curry _))).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ h) (lift_snd_fst_comp_lift_snd_fst_eq_id _ _)).trans (Category.id_comp h)))

/-- A comma object along a composite is the base change of the comma object along the last
map. -/
theorem exists_isPullback_comma_precomp {F' : SSet.{u}} (p : E ⟶ B) (q : F ⟶ B) (h : F' ⟶ F)
    {q' : F' ⟶ B} (hq : h ≫ q = q') :
    ∃ r : comma p q' ⟶ comma p q,
      IsPullback r (comma.toProd p q') (comma.toProd p q) (E ◁ h) := by
  subst hq
  have hw : (p ≫ B.toEHomStdSimplexZero) ⊗ₘ ((h ≫ q) ≫ B.toEHomStdSimplexZero) =
      E ◁ h ≫ ((p ≫ B.toEHomStdSimplexZero) ⊗ₘ (q ≫ B.toEHomStdSimplexZero)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, tensorHom_fst, whiskerLeft_fst_assoc]
    · simp only [Category.assoc, tensorHom_snd, whiskerLeft_snd_assoc]
  have outer : IsPullback (comma.toArrow p (h ≫ q)) (comma.toProd p (h ≫ q))
      (lift (B.evVertex 0) (B.evVertex 1))
      (E ◁ h ≫ ((p ≫ B.toEHomStdSimplexZero) ⊗ₘ (q ≫ B.toEHomStdSimplexZero))) :=
    hw ▸ IsPullback.of_hasPullback _ _
  have right : IsPullback (comma.toArrow p q) (comma.toProd p q)
      (lift (B.evVertex 0) (B.evVertex 1))
      ((p ≫ B.toEHomStdSimplexZero) ⊗ₘ (q ≫ B.toEHomStdSimplexZero)) :=
    IsPullback.of_hasPullback _ _
  have w : comma.toArrow p (h ≫ q) ≫ lift (B.evVertex 0) (B.evVertex 1) =
      (comma.toProd p (h ≫ q) ≫ E ◁ h) ≫
        ((p ≫ B.toEHomStdSimplexZero) ⊗ₘ (q ≫ B.toEHomStdSimplexZero)) :=
    outer.w.trans (Category.assoc _ _ _).symm
  refine ⟨right.lift _ _ w, IsPullback.of_right ?_ (right.lift_snd _ _ w) right⟩
  rw [right.lift_fst]
  exact outer

/-- The equivalence relation generated by homotopy contains the composites of a homotopy. -/
theorem eqvGen_homotopy_comp_of_cylinder {X Y L : SSet.{u}} {f g : X ⟶ Y} (H : X ⊗ Δ[1] ⟶ Y)
    (h₀ : ι₀ ≫ H = f) (h₁ : ι₁ ≫ H = g) (k : Y ⟶ L) :
    Relation.EqvGen (fun a b : X ⟶ L ↦ Nonempty (Homotopy a b)) (f ≫ k) (g ≫ k) :=
  .rel _ _ ⟨InfinityCat.homotopyOfCylinder (H ≫ k) (by rw [← Category.assoc, h₀])
    (by rw [← Category.assoc, h₁])⟩

/-- A map that is a retract up to homotopy of a weak equivalence is a weak equivalence. -/
theorem IsWeakEquivalence.of_retract {A₀ A₁ M₀ M₁ : SSet.{u}} {j : A₀ ⟶ A₁} {k : M₀ ⟶ M₁}
    (hk : IsWeakEquivalence k) (φ₀ : A₀ ⟶ M₀) (φ₁ : A₁ ⟶ M₁) (ψ₀ : M₀ ⟶ A₀) (ψ₁ : M₁ ⟶ A₁)
    (hφ : φ₀ ≫ k = j ≫ φ₁) (hψ : ψ₀ ≫ j = k ≫ ψ₁)
    (H₀ : A₀ ⊗ Δ[1] ⟶ A₀) (a₀ : ι₀ ≫ H₀ = φ₀ ≫ ψ₀) (b₀ : ι₁ ≫ H₀ = 𝟙 A₀)
    (H₁ : A₁ ⊗ Δ[1] ⟶ A₁) (a₁ : ι₀ ≫ H₁ = φ₁ ≫ ψ₁) (b₁ : ι₁ ≫ H₁ = 𝟙 A₁) :
    IsWeakEquivalence j := by
  intro L _
  refine ⟨fun g => ?_, fun a b hab => ?_⟩
  · obtain ⟨l, hl⟩ := (hk L).1 (ψ₀ ≫ g)
    refine ⟨φ₁ ≫ l, ?_⟩
    have e₁ := eqvGen_homotopy_precomp φ₀ hl
    rw [← Category.assoc φ₀ k, hφ, Category.assoc] at e₁
    refine .trans _ _ _ e₁ ?_
    have e₂ := eqvGen_homotopy_comp_of_cylinder H₀ a₀ b₀ g
    rwa [Category.id_comp, Category.assoc] at e₂
  · have e₁ := eqvGen_homotopy_precomp ψ₀ hab
    rw [← Category.assoc ψ₀ j a, ← Category.assoc ψ₀ j b, hψ, Category.assoc,
      Category.assoc] at e₁
    have e₂ := eqvGen_homotopy_precomp φ₁ ((hk L).2 _ _ e₁)
    have ea := eqvGen_homotopy_comp_of_cylinder H₁ a₁ b₁ a
    have eb := eqvGen_homotopy_comp_of_cylinder H₁ a₁ b₁ b
    rw [Category.id_comp, Category.assoc] at ea eb
    exact .trans _ _ _ (.symm _ _ ea) (.trans _ _ _ e₂ eb)

/-- If `A` is a retract of `M` up to homotopy over a base and the base change of `M` along
`ι : G ⟶ Q` is a weak equivalence, so is that of `A`. -/
theorem isWeakEquivalence_fst_of_retract_over {S A M G Q A' M' : SSet.{u}} {a : A ⟶ S}
    {m : M ⟶ S} {g : Q ⟶ S} {aA : A' ⟶ A} {a' : A' ⟶ Q} {mM : M' ⟶ M} {m' : M' ⟶ Q}
    (hA : IsPullback aA a' a g) (hM : IsPullback mM m' m g) (ι : G ⟶ Q)
    (Φ : A ⟶ M) (hΦ : Φ ≫ m = a) (Ψ : M ⟶ A) (hΨ : Ψ ≫ a = m)
    (H : A ⊗ Δ[1] ⟶ A) (h₀ : ι₀ ≫ H = Φ ≫ Ψ) (h₁ : ι₁ ≫ H = 𝟙 A)
    (hH : H ≫ a = fst _ _ ≫ a) (hw : IsWeakEquivalence (pullback.fst m' ι)) :
    IsWeakEquivalence (pullback.fst a' ι) := by
  let φ : A' ⟶ M' := hM.lift (aA ≫ Φ) a' (by rw [Category.assoc, hΦ, hA.w])
  let ψ : M' ⟶ A' := hA.lift (mM ≫ Ψ) m' (by rw [Category.assoc, hΨ, hM.w])
  let K : A' ⊗ Δ[1] ⟶ A' := hA.lift ((aA ▷ Δ[1]) ≫ H) (fst _ _ ≫ a')
    (by rw [Category.assoc, hH, whiskerRight_fst_assoc, hA.w, Category.assoc])
  have hφ : φ ≫ m' = a' := hM.lift_snd _ _ _
  have hψ : ψ ≫ a' = m' := hA.lift_snd _ _ _
  have hφ' : φ ≫ mM = aA ≫ Φ := hM.lift_fst _ _ _
  have hψ' : ψ ≫ aA = mM ≫ Ψ := hA.lift_fst _ _ _
  have hK : K ≫ a' = fst _ _ ≫ a' := hA.lift_snd _ _ _
  have K₀ : ι₀ ≫ K = φ ≫ ψ := by
    refine hA.hom_ext ?_ ?_
    · rw [Category.assoc, hA.lift_fst, ι₀_comp_assoc, h₀, Category.assoc, hψ',
        ← Category.assoc φ, hφ', Category.assoc]
    · rw [Category.assoc, hK, ι₀_fst_assoc, Category.assoc, hψ, hφ]
  have K₁ : ι₁ ≫ K = 𝟙 A' := by
    refine hA.hom_ext ?_ ?_
    · rw [Category.assoc, hA.lift_fst, ι₁_comp_assoc, h₁, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, hK, ι₁_fst_assoc, Category.id_comp]
  let φ₀ : pullback a' ι ⟶ pullback m' ι := pullback.lift (pullback.fst _ _ ≫ φ)
    (pullback.snd _ _) (by rw [Category.assoc, hφ, pullback.condition])
  let ψ₀ : pullback m' ι ⟶ pullback a' ι := pullback.lift (pullback.fst _ _ ≫ ψ)
    (pullback.snd _ _) (by rw [Category.assoc, hψ, pullback.condition])
  let K' : pullback a' ι ⊗ Δ[1] ⟶ pullback a' ι :=
    pullback.lift ((pullback.fst _ _ ▷ Δ[1]) ≫ K) (fst _ _ ≫ pullback.snd _ _)
      (by rw [Category.assoc, hK, whiskerRight_fst_assoc, pullback.condition, Category.assoc])
  refine hw.of_retract φ₀ φ ψ₀ ψ (pullback.lift_fst _ _ _) (pullback.lift_fst _ _ _) K' ?_ ?_
    K K₀ K₁
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, ι₀_comp_assoc, K₀, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc, Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, ι₀_fst_assoc, Category.assoc, pullback.lift_snd,
        pullback.lift_snd]
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, ι₁_comp_assoc, K₁, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, ι₁_fst_assoc, Category.id_comp]

end SSet
