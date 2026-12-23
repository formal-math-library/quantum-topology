import Canon.Lemmas.InfinityCat.CommaAdjoint
import Canon.Lemmas.InfinityCat.PrLDuality.CylinderMaps

/-!
# Arrows into the values of a map

For a map `g : Z ⟶ C` the simplicial set `arrowsTo g` of arrows of `C` into values of `g`, with
the object of `Z`, contains the identity arrows, and contracts onto them over `Z`.

## Main definitions and results

* `InfinityCat.arrowsTo`, with `arrowsTo.base`, `arrowsTo.source`, `arrowsTo.idArrow` and
  the functoriality `arrowsTo.map`.
* `InfinityCat.arrowsTo.exists_contraction`: the contraction.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

variable {A A' C Z Z' Z'' : SSet.{u}}

/-- The simplicial set of arrows of `C` into values of `g`, with the object of `Z`. -/
noncomputable abbrev arrowsTo (g : Z ⟶ C) : SSet.{u} :=
  Limits.pullback g (arrowEnd C 1)

namespace arrowsTo

variable {g : Z ⟶ C}

/-- The object of `Z` of an arrow into a value of `g`. -/
noncomputable def base (g : Z ⟶ C) : arrowsTo g ⟶ Z := Limits.pullback.fst _ _

/-- The family of arrows of a map to `arrowsTo g`, as a homotopy. -/
noncomputable def homotopy (f : A ⟶ arrowsTo g) : A ⊗ Δ[1] ⟶ C :=
  lift (snd A Δ[1]) (fst A Δ[1]) ≫ uncurry (f ≫ Limits.pullback.snd g (arrowEnd C 1))

/-- The homotopy of a map ends at the values of `g`. -/
theorem ι₁_homotopy (f : A ⟶ arrowsTo g) : ι₁ ≫ homotopy f = (f ≫ base g) ≫ g := by
  have h := arrowsFrom.comp_arrowEnd (homotopy f) 1
  rw [homotopy, ← Category.assoc (lift (snd Δ[1] A) _), comp_lift, lift_fst, lift_snd,
    lift_fst_snd, Category.id_comp, curry_uncurry] at h
  rw [Category.assoc, base, Limits.pullback.condition, ← Category.assoc, h]
  rfl

/-- The map to `arrowsTo g` of a map to `Z` and a homotopy to its image. -/
noncomputable def mk (z : A ⟶ Z) (H : A ⊗ Δ[1] ⟶ C) (h : ι₁ ≫ H = z ≫ g) : A ⟶ arrowsTo g :=
  Limits.pullback.lift z (curry (lift (snd Δ[1] A) (fst Δ[1] A) ≫ H))
    ((arrowsFrom.comp_arrowEnd H 1).trans h).symm

/-- The object of `Z` of the map of a pair. -/
theorem mk_base (z : A ⟶ Z) (H : A ⊗ Δ[1] ⟶ C) (h : ι₁ ≫ H = z ≫ g) : mk z H h ≫ base g = z :=
  Limits.pullback.lift_fst _ _ _

/-- The homotopy of the map of a pair. -/
theorem homotopy_mk (z : A ⟶ Z) (H : A ⊗ Δ[1] ⟶ C) (h : ι₁ ≫ H = z ≫ g) :
    homotopy (mk z H h) = H := by
  rw [homotopy, mk, Limits.pullback.lift_snd, uncurry_curry, ← Category.assoc, comp_lift,
    lift_fst, lift_snd, lift_fst_snd, Category.id_comp]

/-- The homotopy of a restricted map is the restricted homotopy. -/
theorem homotopy_comp (i : A' ⟶ A) (f : A ⟶ arrowsTo g) :
    homotopy (i ≫ f) = (i ▷ Δ[1]) ≫ homotopy f := by
  rw [homotopy, homotopy, Category.assoc, uncurry_natural_left, ← Category.assoc,
    ← Category.assoc]
  rfl

/-- A map is determined by its map to `Z` and its homotopy. -/
theorem hom_ext {f f' : A ⟶ arrowsTo g} (h : f ≫ base g = f' ≫ base g)
    (h' : homotopy f = homotopy f') : f = f' := by
  refine Limits.pullback.hom_ext h (uncurry_injective ?_)
  have := congrArg (lift (snd Δ[1] A) (fst Δ[1] A) ≫ ·) h'
  simpa only [homotopy, ← Category.assoc, comp_lift, lift_fst, lift_snd, lift_fst_snd,
    Category.id_comp] using this

/-- The source of an arrow into a value of `g`. -/
noncomputable def source (g : Z ⟶ C) : arrowsTo g ⟶ C := ι₀ ≫ homotopy (𝟙 _)

/-- The sources of the arrows of a map are the beginning of its homotopy. -/
theorem comp_source (f : A ⟶ arrowsTo g) : f ≫ source g = ι₀ ≫ homotopy f := by
  rw [← Category.comp_id f, homotopy_comp, ι₀_comp_assoc, Category.comp_id, source]

/-- The identity arrows on the values of `g`. -/
noncomputable def idArrow (g : Z ⟶ C) : Z ⟶ arrowsTo g :=
  mk (𝟙 Z) (fst _ _ ≫ g) (by rw [ι₁_fst_assoc, Category.id_comp])

/-- An identity arrow lies at its object of `Z`. -/
theorem idArrow_base : idArrow g ≫ base g = 𝟙 Z :=
  mk_base _ _ _

/-- An identity arrow has constant homotopy. -/
theorem homotopy_idArrow : homotopy (idArrow g) = fst _ _ ≫ g :=
  homotopy_mk _ _ _

/-- An identity arrow starts at the value of `g`. -/
theorem idArrow_source : idArrow g ≫ source g = g := by
  rw [comp_source, homotopy_idArrow, ι₀_fst_assoc]

/-- The map of arrows along a map of the objects. -/
noncomputable def map (i : Z' ⟶ Z) {g' : Z' ⟶ C} (h : i ≫ g = g') :
    arrowsTo g' ⟶ arrowsTo g :=
  mk (base g' ≫ i) (homotopy (𝟙 _)) (by
    rw [ι₁_homotopy, Category.id_comp, Category.assoc, h])

/-- The objects of the map of arrows. -/
theorem map_base (i : Z' ⟶ Z) {g' : Z' ⟶ C} (h : i ≫ g = g') :
    map i h ≫ base g = base g' ≫ i :=
  mk_base _ _ _

/-- The map of arrows keeps the homotopies. -/
theorem homotopy_comp_map (i : Z' ⟶ Z) {g' : Z' ⟶ C} (h : i ≫ g = g')
    (f : A ⟶ arrowsTo g') : homotopy (f ≫ map i h) = homotopy f := by
  rw [homotopy_comp, map, homotopy_mk, ← homotopy_comp, Category.comp_id]

/-- The map of arrows keeps the sources. -/
theorem map_source (i : Z' ⟶ Z) {g' : Z' ⟶ C} (h : i ≫ g = g') :
    map i h ≫ source g = source g' := by
  rw [comp_source, ← Category.id_comp (map i h), homotopy_comp_map, source]

/-- The map of arrows keeps identity arrows. -/
theorem idArrow_map (i : Z' ⟶ Z) {g' : Z' ⟶ C} (h : i ≫ g = g') :
    idArrow g' ≫ map i h = i ≫ idArrow g := by
  refine hom_ext ?_ ?_
  · rw [Category.assoc, map_base, ← Category.assoc, idArrow_base, Category.id_comp,
      Category.assoc, idArrow_base, Category.comp_id]
  · rw [homotopy_comp_map, homotopy_idArrow, homotopy_comp, homotopy_idArrow,
      whiskerRight_fst_assoc, h]

/-- The map of arrows along an identity is the identity. -/
theorem map_id (h : 𝟙 Z ≫ g = g) : map (𝟙 Z) h = 𝟙 (arrowsTo g) :=
  hom_ext (by rw [map_base, Category.id_comp, Category.comp_id])
    (by rw [← Category.id_comp (map (𝟙 Z) h), homotopy_comp_map])

/-- The maps of arrows compose. -/
theorem map_comp_map (i : Z' ⟶ Z) (j : Z'' ⟶ Z') {g' : Z' ⟶ C} {g'' : Z'' ⟶ C}
    (h : i ≫ g = g') (h' : j ≫ g' = g'') (h'' : (j ≫ i) ≫ g = g'') :
    map j h' ≫ map i h = map (j ≫ i) h'' := by
  refine hom_ext ?_ ?_
  · rw [Category.assoc, map_base, ← Category.assoc, map_base, map_base, Category.assoc]
  · rw [homotopy_comp_map, ← Category.id_comp (map j h'), homotopy_comp_map,
      ← Category.id_comp (map (j ≫ i) h''), homotopy_comp_map]

/-- The arrows into values contract onto the identity arrows over the objects. -/
theorem exists_contraction (g : Z ⟶ C) :
    ∃ H : Δ[1] ⊗ arrowsTo g ⟶ arrowsTo g, H ≫ base g = snd _ _ ≫ base g ∧
      Δ[1] ◁ idArrow g ≫ H = snd _ _ ≫ idArrow g ∧
      H ≫ source g = lift (snd _ _) (fst _ _) ≫ homotopy (𝟙 _) ∧
      HomInitial.endMap 0 _ ≫ H = 𝟙 _ ∧ HomInitial.endMap 1 _ ≫ H = base g ≫ idArrow g := by
  let P : (Δ[1] ⊗ arrowsTo g) ⊗ (Δ[1] : SSet.{u}) ⟶ arrowsTo g ⊗ Δ[1] :=
    lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫
      mapOfPair ⟨fun x => max x.1 x.2, fun _ _ h => max_le_max h.1 h.2⟩)
  let R : (Δ[1] ⊗ arrowsTo g) ⊗ Δ[1] ⟶ C := P ≫ homotopy (𝟙 _)
  have hP : P ≫ fst _ _ = fst _ _ ≫ snd _ _ := lift_fst _ _
  have hP₁ : ι₁ ≫ P = snd _ _ ≫ ι₁ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, hP, ι₁_fst_assoc, Category.assoc, ι₁_fst, Category.comp_id]
    ext ⟨⟨q⟩⟩ ⟨s, a⟩ l
    exact congrArg Fin.val (max_eq_right (Fin.le_last (s l)))
  have hR : ι₁ ≫ R = (snd _ _ ≫ base g) ≫ g := by
    rw [← Category.assoc, hP₁, Category.assoc, ι₁_homotopy, Category.id_comp, Category.assoc]
  refine ⟨mk (snd _ _ ≫ base g) R hR, mk_base _ _ _, ?_, ?_, ?_, ?_⟩
  · refine hom_ext ?_ ?_
    · rw [Category.assoc, mk_base, Category.assoc]
      rfl
    · rw [homotopy_comp, homotopy_mk, homotopy_comp, homotopy_idArrow]
      have h : ((Δ[1] ◁ idArrow g) ▷ Δ[1]) ≫ P =
          lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫
            mapOfPair ⟨fun x => max x.1 x.2, fun _ _ h => max_le_max h.1 h.2⟩) ≫
              (idArrow g ▷ Δ[1]) := rfl
      rw [← Category.assoc, h, Category.assoc, ← homotopy_comp, Category.comp_id,
        homotopy_idArrow]
      rfl
  · rw [comp_source, homotopy_mk, ← Category.assoc]
    refine congrArg (· ≫ homotopy (𝟙 _)) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · rw [Category.assoc, hP, ι₀_fst_assoc, lift_fst]
    ext ⟨⟨q⟩⟩ ⟨a, t⟩ l
    exact congrArg Fin.val (max_eq_left (Fin.zero_le (a l)))
  · refine hom_ext ?_ ?_
    · rw [Category.assoc, mk_base, Category.id_comp]
      rfl
    · rw [homotopy_comp, homotopy_mk, ← Category.assoc]
      refine Eq.trans (congrArg (· ≫ homotopy (𝟙 _)) ?_) (Category.id_comp _)
      refine CartesianMonoidalCategory.hom_ext _ _ rfl ?_
      ext ⟨⟨q⟩⟩ ⟨a, t⟩ l
      exact congrArg Fin.val (max_eq_right (Fin.zero_le (t l)))
  · refine hom_ext ?_ ?_
    · rw [Category.assoc, mk_base, Category.assoc, idArrow_base, Category.comp_id]
      rfl
    · rw [homotopy_comp, homotopy_mk, homotopy_comp, homotopy_idArrow, whiskerRight_fst_assoc,
        ← Category.assoc]
      refine Eq.trans (congrArg (· ≫ homotopy (𝟙 _))
        (show _ = fst _ _ ≫ ι₁ from ?_)) ?_
      · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · rw [Category.assoc, hP, whiskerRight_fst_assoc, HomInitial.endMap, lift_snd,
            Category.assoc, ι₁_fst]
        ext ⟨⟨q⟩⟩ ⟨a, t⟩ l
        exact congrArg Fin.val (max_eq_left (Fin.le_last (t l)))
      · rw [Category.assoc, ι₁_homotopy, Category.id_comp]

end arrowsTo

end InfinityCat
