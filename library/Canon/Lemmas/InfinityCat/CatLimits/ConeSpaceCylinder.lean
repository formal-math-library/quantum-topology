import Canon.Lemmas.SSet.CoconeSpaceAltSlice
import Canon.Lemmas.Quasicategory.ShapeIso

/-!
# Maps into the space of cones as cylinders

A map `Z ⟶ coneSpace p` is an apex map `v : Z ⟶ X` with legs, a map `(Z ⊗ K) ⊗ Δ[1] ⟶ X` from `v`
on `Z` to `p` on `K`. Restriction of cones along `j : K' ⟶ K` restricts the legs and keeps the
apex.

## Main results

* `SSet.coneSpaceCylinder`, `SSet.coneSpace_hom_ext_cylinder`, `SSet.exists_coneSpaceCylinder_eq`
* `SSet.coneSpaceCylinder_comp`, `SSet.coneSpaceCylinder_comp_coneSpaceMap`
-/

universe u

namespace SSet

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial

variable {K X Z : SSet.{u}} {p : K ⟶ X}

/-- The condition for a pair `(curry (curry H), a)` to define a map to the cone space: the end of
`H : Δ¹ ⊗ (K ⊗ Z) ⟶ X` at `0` is `a` and the end at `1` is `p`. -/
theorem coneSpace_condition_iff (p : K ⟶ X) (H : (Δ[1] : SSet.{u}) ⊗ (K ⊗ Z) ⟶ X) (a : Z ⟶ X) :
    curry (curry H) ≫ lift ((ihom K).map (X.evVertex 0)) ((ihom K).map (X.evVertex 1)) =
        a ≫ lift (curry (snd K X ≫ X.toEHomStdSimplexZero))
          (const (diagramVertex (p ≫ X.toEHomStdSimplexZero))) ↔
      ((const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Z) ≫ H =
          snd Δ[0] (K ⊗ Z) ≫ snd K Z ≫ a) ∧
        ((const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Z) ≫ H =
          snd Δ[0] (K ⊗ Z) ≫ fst K Z ≫ p) := by
  have e1 : (const (diagramVertex (p ≫ X.toEHomStdSimplexZero)) :
      Z ⟶ (ihom K).obj (sHom Δ[0] X)) = curry (curry (snd Δ[0] (K ⊗ Z) ≫ fst K Z ≫ p)) := by
    rw [const_diagramVertex, comp_toEHomStdSimplexZero]
    erw [← curry_natural_left]
    rw [whiskerLeft_snd_assoc]
    rfl
  have e0 : a ≫ curry (snd K X ≫ X.toEHomStdSimplexZero) =
      curry (curry (snd Δ[0] (K ⊗ Z) ≫ snd K Z ≫ a)) := by
    rw [← curry_natural_left, whiskerLeft_snd_assoc, comp_toEHomStdSimplexZero]
    erw [← curry_natural_left]
    rw [whiskerLeft_snd_assoc]
    rfl
  constructor
  · intro h
    have h0 := congrArg (· ≫ fst _ _) h
    have h1 := congrArg (· ≫ snd _ _) h
    simp only [Category.assoc, lift_fst, lift_snd, comp_const] at h0 h1
    rw [curry_curry_comp_evVertex, e0] at h0
    rw [curry_curry_comp_evVertex, e1] at h1
    exact ⟨curry_injective (curry_injective h0), curry_injective (curry_injective h1)⟩
  · rintro ⟨h0, h1⟩
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, lift_fst]
      rw [curry_curry_comp_evVertex, e0, h0]
    · simp only [Category.assoc, lift_snd, comp_const]
      rw [curry_curry_comp_evVertex, e1, h1]

/-- The order of factors of the legs of a family of cones, as a map. -/
noncomputable abbrev coneShuffle (K Z : SSet.{u}) :
    (Z ⊗ K) ⊗ (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ (K ⊗ Z) :=
  lift (snd _ _) (fst _ _ ≫ lift (snd _ _) (fst _ _))

/-- The inverse of `SSet.coneShuffle`. -/
noncomputable abbrev coneUnshuffle (K Z : SSet.{u}) :
    (Δ[1] : SSet.{u}) ⊗ (K ⊗ Z) ⟶ (Z ⊗ K) ⊗ Δ[1] :=
  lift (snd _ _ ≫ lift (snd _ _) (fst _ _)) (fst _ _)

/-- The legs of a family of cones `f : Z ⟶ coneSpace p`, as a map `(Z ⊗ K) ⊗ Δ[1] ⟶ X`: over the
vertex `0` of `Δ[1]` it is the apex map on `Z`, over the vertex `1` it is `p` on `K`. -/
noncomputable def coneSpaceCylinder (f : Z ⟶ coneSpace p) : (Z ⊗ K) ⊗ Δ[1] ⟶ X :=
  coneShuffle K Z ≫ uncurry (uncurry (f ≫ pullback.fst _ _))

/-- The two ends of the doubly uncurried legs of a family of cones. -/
theorem uncurry_uncurry_coneSpace_ends (f : Z ⟶ coneSpace p) :
    ((const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Z) ≫
        uncurry (uncurry (f ≫ pullback.fst _ _)) =
          snd Δ[0] (K ⊗ Z) ≫ snd K Z ≫ f ≫ pullback.snd _ _) ∧
      ((const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Z) ≫
        uncurry (uncurry (f ≫ pullback.fst _ _)) = snd Δ[0] (K ⊗ Z) ≫ fst K Z ≫ p) := by
  refine (coneSpace_condition_iff p _ (f ≫ pullback.snd _ _)).1 ?_
  rw [curry_uncurry, curry_uncurry]
  exact (Category.assoc _ _ _).trans
    ((f ≫= pullback.condition).trans (Category.assoc _ _ _).symm)

/-- The legs of a family of cones start at the apex map. -/
theorem ι₀_coneSpaceCylinder (f : Z ⟶ coneSpace p) :
    ι₀ ≫ coneSpaceCylinder f = fst Z K ≫ f ≫ pullback.snd _ _ := by
  have e : (ι₀ : Z ⊗ K ⟶ (Z ⊗ K) ⊗ Δ[1]) ≫ coneShuffle K Z =
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (lift (snd _ _) (fst _ _)) ≫
        (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Z) := by
    ext n x <;> rfl
  rw [coneSpaceCylinder, ← Category.assoc, e, Category.assoc,
    (uncurry_uncurry_coneSpace_ends f).1, lift_snd_assoc, lift_snd_assoc]

/-- The legs of a family of cones end at the diagram. -/
theorem ι₁_coneSpaceCylinder (f : Z ⟶ coneSpace p) :
    ι₁ ≫ coneSpaceCylinder f = snd Z K ≫ p := by
  have e : (ι₁ : Z ⊗ K ⟶ (Z ⊗ K) ⊗ Δ[1]) ≫ coneShuffle K Z =
      lift (const (stdSimplex.obj₀Equiv.symm 0)) (lift (snd _ _) (fst _ _)) ≫
        (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ (K ⊗ Z) := by
    ext n x <;> rfl
  rw [coneSpaceCylinder, ← Category.assoc, e, Category.assoc,
    (uncurry_uncurry_coneSpace_ends f).2, lift_snd_assoc, lift_fst_assoc]

/-- The legs of a restricted family of cones. -/
theorem coneSpaceCylinder_comp {Z' : SSet.{u}} (j : Z' ⟶ Z) (f : Z ⟶ coneSpace p) :
    coneSpaceCylinder (j ≫ f) = ((j ▷ K) ▷ Δ[1]) ≫ coneSpaceCylinder f := by
  have e : coneShuffle K Z' ≫ Δ[1] ◁ (K ◁ j) = ((j ▷ K) ▷ Δ[1]) ≫ coneShuffle K Z := by
    ext n x <;> rfl
  have e' : uncurry (uncurry ((j ≫ f) ≫ pullback.fst _ _)) =
      Δ[1] ◁ (K ◁ j) ≫ uncurry (uncurry (f ≫ pullback.fst _ _)) :=
    (congrArg (fun t => uncurry (uncurry t)) (Category.assoc j f _)).trans
      ((congrArg uncurry (uncurry_natural_left _ _)).trans (uncurry_natural_left _ _))
  exact (congrArg (coneShuffle K Z' ≫ ·) e').trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans (Category.assoc _ _ _)))

/-- The legs of a family of cones restricted along a map of shapes. -/
theorem coneSpaceCylinder_comp_coneSpaceMap {K' : SSet.{u}} (j : K' ⟶ K) (f : Z ⟶ coneSpace p) :
    coneSpaceCylinder (f ≫ ShapeIso.coneSpaceMap j p) =
      ((Z ◁ j) ▷ Δ[1]) ≫ coneSpaceCylinder f := by
  have e : coneShuffle K' Z ≫ Δ[1] ◁ (j ▷ Z) = ((Z ◁ j) ▷ Δ[1]) ≫ coneShuffle K Z := by
    ext n x <;> rfl
  have h : (f ≫ ShapeIso.coneSpaceMap j p) ≫ pullback.fst _ _ =
      (f ≫ pullback.fst _ _) ≫ (pre j).app _ :=
    (Category.assoc _ _ _).trans
      ((f ≫= pullback.lift_fst _ _ _).trans (Category.assoc _ _ _).symm)
  have e' : uncurry (uncurry ((f ≫ ShapeIso.coneSpaceMap j p) ≫ pullback.fst _ _)) =
      Δ[1] ◁ (j ▷ Z) ≫ uncurry (uncurry (f ≫ pullback.fst _ _)) :=
    (congrArg (fun t => uncurry (uncurry t)) h).trans
      ((congrArg uncurry (uncurry_pre_app _ _ _)).trans (uncurry_natural_left _ _))
  exact (congrArg (coneShuffle K' Z ≫ ·) e').trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans (Category.assoc _ _ _)))

/-- Restriction of cones along a map of shapes keeps the apex. -/
theorem coneSpaceMap_comp_snd {K' : SSet.{u}} (j : K' ⟶ K) (p : K ⟶ X) :
    ShapeIso.coneSpaceMap j p ≫ pullback.snd _ _ = pullback.snd _ _ :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

/-- A map to the cone space is determined by its legs and its apex map. -/
theorem coneSpace_hom_ext_cylinder {f f' : Z ⟶ coneSpace p}
    (hc : coneSpaceCylinder f = coneSpaceCylinder f')
    (ha : f ≫ pullback.snd _ _ = f' ≫ pullback.snd _ _) : f = f' := by
  refine pullback.hom_ext (uncurry_injective (uncurry_injective ?_)) ha
  have e : coneUnshuffle K Z ≫ coneShuffle K Z = 𝟙 _ := by
    ext n x <;> rfl
  have h := congrArg (coneUnshuffle K Z ≫ ·) hc
  simp only [coneSpaceCylinder, reassoc_of% e] at h
  exact h

/-- Every pair of an apex map `v : Z ⟶ X` and a map `(Z ⊗ K) ⊗ Δ[1] ⟶ X` from `v` on `Z` to `p`
on `K` is the pair of a map to the cone space. -/
theorem exists_coneSpaceCylinder_eq (G : (Z ⊗ K) ⊗ Δ[1] ⟶ X) (v : Z ⟶ X)
    (h₀ : ι₀ ≫ G = fst Z K ≫ v) (h₁ : ι₁ ≫ G = snd Z K ≫ p) :
    ∃ f : Z ⟶ coneSpace p, coneSpaceCylinder f = G ∧ f ≫ pullback.snd _ _ = v := by
  have hend : ∀ i : Fin 2, (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷
      (K ⊗ Z) ≫ coneUnshuffle K Z = snd Δ[0] (K ⊗ Z) ≫ lift (snd K Z) (fst K Z) ≫
        lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm i)) := fun i => by
    ext n x <;> rfl
  have c := (coneSpace_condition_iff p (coneUnshuffle K Z ≫ G) v).2
    ⟨by
      rw [reassoc_of% (hend 0)]
      refine congrArg (snd Δ[0] (K ⊗ Z) ≫ ·) ?_
      exact (congrArg (lift (snd K Z) (fst K Z) ≫ ·) h₀).trans (lift_fst_assoc _ _ _),
    by
      rw [reassoc_of% (hend 1)]
      refine congrArg (snd Δ[0] (K ⊗ Z) ≫ ·) ?_
      exact (congrArg (lift (snd K Z) (fst K Z) ≫ ·) h₁).trans (lift_snd_assoc _ _ _)⟩
  refine ⟨pullback.lift _ v c, ?_, pullback.lift_snd _ _ _⟩
  have e : coneShuffle K Z ≫ coneUnshuffle K Z = 𝟙 _ := by
    ext n x <;> rfl
  have e' : uncurry (uncurry (pullback.lift _ v c ≫ pullback.fst _ _)) =
      coneUnshuffle K Z ≫ G :=
    (congrArg (fun t => uncurry (uncurry t)) (pullback.lift_fst _ _ _)).trans
      ((congrArg uncurry (uncurry_curry _)).trans (uncurry_curry _))
  exact (congrArg (coneShuffle K Z ≫ ·) e').trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G) e).trans (Category.id_comp G)))

end SSet
