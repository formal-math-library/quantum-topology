import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.InfinityCat.CoCartesianSectionsInitial
import Canon.Lemmas.InfinityCat.CoCartesianSectionsRestriction
import Canon.Lemmas.InfinityCat.Segal.PullbackEdges

/-!
# The fibres of coCartesian sections over a slice of the base

Let `(a, b) : X ⟶ S × T` be a coCartesian fibration, `t` a vertex of `T` and `f : K ⟶ S`.  The
coCartesian sections along `K` over `f × T` have as fibre over `t` the coCartesian sections along
`K` of the slice `fibre b t ⟶ S` over `f`, also after an isomorphic change of `K`, and the
restrictions along a map into `K` correspond.

## Main results

* `InfinityCat.isPullback_fibre_slice_snd`: the slice is a base change.
* `InfinityCat.exists_sectionsSlice_iso`: the comparison of coCartesian sections.
* `InfinityCat.sectionsSlice_iso_comp_restrict`: compatibility with restriction.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X S T K K₁ : SSet.{u}} (a : X ⟶ S) (b : X ⟶ T) (t : T _⦋0⦌)

/-- The fibre over a vertex of the second factor is the pullback along the slice at it. -/
theorem isPullback_fibre_slice_snd :
    IsPullback (fibre b t).ι ((fibre b t).ι ≫ a) (lift a b) (lift (𝟙 S) (SSet.const t)) := by
  have w : (fibre b t).ι ≫ lift a b = ((fibre b t).ι ≫ a) ≫ lift (𝟙 S) (SSet.const t) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, Category.assoc, lift_fst, Category.comp_id]
    · rw [Category.assoc, lift_snd, Category.assoc, lift_snd, fibre_ι_comp, comp_const]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk w
    (fun c => Subcomplex.lift c.fst (range_le_fibre b t _ ?_)) ?_ ?_ ?_)
  · have := c.condition =≫ snd S T
    rwa [Category.assoc, Category.assoc, lift_snd, lift_snd, comp_const] at this
  · intro c
    exact Subcomplex.lift_ι _ _
  · intro c
    have := c.condition =≫ fst S T
    rw [Category.assoc, Category.assoc, lift_fst, lift_fst, Category.comp_id] at this
    rw [Subcomplex.lift_ι_assoc]
    exact this
  · intro c m h _
    rw [← cancel_mono (fibre b t).ι, Subcomplex.lift_ι]
    exact h

variable {a b t}

/-- The coCartesian sections of the slice are the fibre of the coCartesian sections, by reading a
family of objects of the slice as one of the whole. -/
theorem exists_sectionsSlice_iso [Quasicategory S] [Quasicategory (S ⊗ T)]
    (hq : IsCoCartesianFibration (lift a b)) {f : K ⟶ S} {g : K ⊗ T ⟶ S ⊗ T} (hg : g = f ▷ T)
    (φ : K₁ ≅ K) {g₁ : K₁ ⊗ Δ[0] ⟶ S} (hg₁ : g₁ = fst _ _ ≫ φ.hom ≫ f) :
    ∃ E : (coCartesianSections ((fibre b t).ι ≫ a) g₁ : SSet.{u}) ≅
        fibre (coCartesianSectionsProj (lift a b) g) t,
      MonoidalClosed.uncurry ((E.hom ≫ (fibre (coCartesianSectionsProj (lift a b) g) t).ι) ≫
          (coCartesianSections (lift a b) g).ι ≫ fst _ _) =
        φ.inv ▷ _ ≫
          MonoidalClosed.uncurry ((coCartesianSections ((fibre b t).ι ≫ a) g₁).ι ≫ fst _ _) ≫
            (fibre b t).ι := by
  subst hg hg₁
  have sq := isPullback_fibre_slice_snd a b t
  let q₁ := (fibre b t).ι ≫ a
  let g₁ := fst K₁ Δ[0] ≫ φ.hom ≫ f
  let A := (coCartesianSections q₁ g₁ : SSet.{u})
  let p := coCartesianSectionsProj (lift a b) (f ▷ T)
  let u₁ : K₁ ⊗ A ⟶ _ := MonoidalClosed.uncurry ((coCartesianSections q₁ g₁).ι ≫ fst _ _)
  have hu₁ : u₁ ≫ q₁ = fst _ _ ≫ φ.hom ≫ f := by
    have h := uncurry_coCartesianFamilies_comp (𝟙 A)
    rw [Category.id_comp, Category.id_comp, whiskerLeft_fst_assoc] at h
    exact h
  obtain ⟨h, hh, hht⟩ := exists_hom_coCartesianFamilies (q := lift a b) (g := f ▷ T)
    (φ.inv ▷ A ≫ u₁ ≫ (fibre b t).ι) (SSet.const t : A ⟶ T) (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, lift_fst, whiskerRight_fst, whiskerLeft_fst_assoc]
        refine (congrArg (φ.inv ▷ A ≫ ·) hu₁).trans ?_
        rw [whiskerRight_fst_assoc, Iso.inv_hom_id_assoc]
      · simp only [Category.assoc, lift_snd, whiskerRight_snd, whiskerLeft_snd, fibre_ι_comp,
          comp_const])
    fun e y => hq.isCoCartesianEdge_app_of_isPullback sq (by
      have := isCoCartesianEdge_uncurry_coCartesianFamilies (𝟙 A) (φ.inv.app _ e) y
      rwa [Category.id_comp] at this)
  let F := (fibre p t : SSet.{u})
  let u : K ⊗ F ⟶ X :=
    MonoidalClosed.uncurry ((fibre p t).ι ≫ (coCartesianSections (lift a b) (f ▷ T)).ι ≫ fst _ _)
  have hu : u ≫ lift a b = K ◁ (SSet.const t) ≫ f ▷ T := by
    refine (uncurry_coCartesianFamilies_comp (fibre p t).ι).trans ?_
    exact congrArg (fun c => K ◁ c ≫ f ▷ T) (fibre_ι_comp p t)
  have hub : (φ.hom ▷ F ≫ u) ≫ b = SSet.const t := by
    have := hu =≫ snd S T
    rw [Category.assoc, lift_snd, Category.assoc, whiskerRight_snd, whiskerLeft_snd,
      comp_const] at this
    rw [Category.assoc, this, comp_const]
  obtain ⟨h', hh', -⟩ := exists_hom_coCartesianFamilies (q := q₁) (g := g₁)
    (Subcomplex.lift (φ.hom ▷ F ≫ u) (range_le_fibre b t _ hub))
    (SSet.const (stdSimplex.obj₀Equiv.symm 0) : F ⟶ Δ[0]) (by
      rw [Subcomplex.lift_ι_assoc, whiskerLeft_fst_assoc, Category.assoc]
      have := hu =≫ fst S T
      rw [Category.assoc, lift_fst, Category.assoc, whiskerRight_fst, whiskerLeft_fst_assoc] at this
      rw [this, whiskerRight_fst_assoc])
    fun e y => IsCoCartesianEdge.of_isPullback sq
      (isCoCartesianEdge_uncurry_coCartesianFamilies (fibre p t).ι (φ.hom.app _ e) y)
  let i : A ⟶ F := Subcomplex.lift h (range_le_fibre p t _ hht)
  have hi : i ≫ (fibre p t).ι = h := Subcomplex.lift_ι _ _
  refine ⟨⟨i, h', ?_, ?_⟩, by rw [hi]; exact hh⟩
  · refine coCartesianFamilies_hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, MonoidalClosed.uncurry_natural_left, hh', Category.id_comp,
      ← cancel_mono (fibre b t).ι, Category.assoc, Subcomplex.lift_ι]
    rw [whisker_exchange_assoc, ← MonoidalClosed.uncurry_natural_left,
      reassoc_of% hi, hh, ← comp_whiskerRight_assoc, φ.hom_inv_id, id_whiskerRight, Category.id_comp]
  · rw [← cancel_mono (fibre p t).ι, Category.assoc, Category.id_comp, hi]
    refine coCartesianFamilies_hom_ext ?_ ?_
    · rw [Category.assoc h' h, MonoidalClosed.uncurry_natural_left, hh, ← Category.assoc,
        whisker_exchange, Category.assoc, ← Category.assoc (K₁ ◁ h') u₁,
        ← MonoidalClosed.uncurry_natural_left, hh', Subcomplex.lift_ι, ← comp_whiskerRight_assoc,
        φ.inv_hom_id, id_whiskerRight, Category.id_comp]
    · rw [Category.assoc, hht, comp_const]
      exact (fibre_ι_comp p t).symm

/-- The comparisons with the slice commute with restriction. -/
theorem sectionsSlice_iso_comp_restrict {K' K₁' : SSet.{u}} {g : K ⊗ T ⟶ S ⊗ T} {j : K' ⟶ K}
    {φ : K₁ ≅ K} {φ' : K₁' ≅ K'} {j₁ : K₁' ⟶ K₁} (hj : j₁ ≫ φ.hom = φ'.hom ≫ j)
    {g₁ : K₁ ⊗ Δ[0] ⟶ S} {g₁' : K₁' ⊗ Δ[0] ⟶ S}
    {i : (coCartesianSections ((fibre b t).ι ≫ a) g₁ : SSet.{u}) ⟶
      fibre (coCartesianSectionsProj (lift a b) g) t}
    (hi : MonoidalClosed.uncurry ((i ≫ (fibre (coCartesianSectionsProj (lift a b) g) t).ι) ≫
          (coCartesianSections (lift a b) g).ι ≫ fst _ _) =
        φ.inv ▷ _ ≫
          MonoidalClosed.uncurry ((coCartesianSections ((fibre b t).ι ≫ a) g₁).ι ≫ fst _ _) ≫
            (fibre b t).ι)
    {i' : (coCartesianSections ((fibre b t).ι ≫ a) g₁' : SSet.{u}) ⟶
      fibre (coCartesianSectionsProj (lift a b) (j ▷ T ≫ g)) t}
    (hi' : MonoidalClosed.uncurry
          ((i' ≫ (fibre (coCartesianSectionsProj (lift a b) (j ▷ T ≫ g)) t).ι) ≫
            (coCartesianSections (lift a b) (j ▷ T ≫ g)).ι ≫ fst _ _) =
        φ'.inv ▷ _ ≫
          MonoidalClosed.uncurry ((coCartesianSections ((fibre b t).ι ≫ a) g₁').ι ≫ fst _ _) ≫
            (fibre b t).ι)
    {r : (coCartesianSections ((fibre b t).ι ≫ a) g₁ : SSet.{u}) ⟶
      (coCartesianSections ((fibre b t).ι ≫ a) g₁' : SSet.{u})}
    (hr : MonoidalClosed.uncurry (r ≫ (coCartesianSections _ g₁').ι ≫ fst _ _) =
      j₁ ▷ _ ≫ MonoidalClosed.uncurry ((coCartesianSections ((fibre b t).ι ≫ a) g₁).ι ≫ fst _ _)) :
    i ≫ fibreMap (coCartesianSectionsRestrict (lift a b) g j)
        (coCartesianSectionsRestrict_proj (lift a b) g j) t = r ≫ i' := by
  have hj' : j ≫ φ.inv = φ'.inv ≫ j₁ := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← hj, Category.assoc, φ.hom_inv_id, Category.comp_id]
  have hres : ∀ {L : SSet.{u}} (h : L ⟶ (coCartesianSections (lift a b) g : SSet.{u})),
      MonoidalClosed.uncurry ((h ≫ coCartesianSectionsRestrict (lift a b) g j) ≫
          (coCartesianSections (lift a b) (j ▷ T ≫ g)).ι ≫ fst _ _) =
        j ▷ L ≫ MonoidalClosed.uncurry (h ≫ (coCartesianSections (lift a b) g).ι ≫ fst _ _) :=
    fun h => uncurry_comp_coCartesianSectionsRestrict j h
  rw [← cancel_mono (fibre (coCartesianSectionsProj (lift a b) (j ▷ T ≫ g)) t).ι, Category.assoc,
    fibreMap, Subcomplex.lift_ι, Category.assoc]
  refine coCartesianFamilies_hom_ext ?_ ?_
  · rw [← Category.assoc i, hres, hi, Category.assoc r (_ ≫ _), MonoidalClosed.uncurry_natural_left r, hi',
      ← comp_whiskerRight_assoc, hj', comp_whiskerRight, Category.assoc, ← reassoc_of% hr,
      MonoidalClosed.uncurry_natural_left r, Category.assoc, whisker_exchange_assoc]
  · simp only [Category.assoc]
    change i ≫ (fibre _ t).ι ≫ coCartesianSectionsRestrict (lift a b) g j ≫
        coCartesianSectionsProj (lift a b) (j ▷ T ≫ g) =
      r ≫ i' ≫ (fibre _ t).ι ≫ coCartesianSectionsProj (lift a b) (j ▷ T ≫ g)
    rw [coCartesianSectionsRestrict_proj, fibre_ι_comp, fibre_ι_comp, comp_const, comp_const,
      comp_const]

end InfinityCat
