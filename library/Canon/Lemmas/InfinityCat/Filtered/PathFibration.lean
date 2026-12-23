import Canon.Lemmas.InfinityCat.Filtered.Eventual

/-!
# Paths in a left fibration over a cylinder

For a map `z : Z ⟶ T ⊗ Δ[1]` the simplicial set of paths of `Z` over the segments `{t} × Δ[1]`
projects to the two ends of `Z`. If `z` is a left fibration the projection to the end `0` is a
trivial fibration, the one to the end `1` a left fibration, and the end `1` is a deformation
retract of `Z`.

## Main definitions

* `SSet.Eventual.pathSpace z`: the paths, with `pathEval`, `pathBase`, `pathMk`.

## Main results

* `SSet.Eventual.rlp_pathStart`: the projection to the end `0` is a trivial fibration.
* `SSet.Eventual.leftFibrations_pathEnd`: the projection to the end `1` is a left fibration.
* `SSet.Eventual.exists_retraction_end`: the end `1` is a deformation retract.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits

namespace SSet.Eventual

variable {Z T A : SSet.{u}} (z : Z ⟶ T ⊗ Δ[1])

/-- The paths of `Z` over the segments of `T ⊗ Δ[1]`. -/
noncomputable abbrev pathSpace : SSet.{u} :=
  pullback ((ihom Δ[1]).map z) (curry (β_ Δ[1] T).hom)

/-- The point of `T` below a path. -/
noncomputable def pathBase : pathSpace z ⟶ T :=
  pullback.snd _ _

variable {z}

/-- The homotopy in `Z` that a family of paths is. -/
noncomputable def pathEval (f : A ⟶ pathSpace z) : A ⊗ Δ[1] ⟶ Z :=
  (β_ A Δ[1]).hom ≫ uncurry (f ≫ pullback.fst _ _)

/-- A family of paths lies over its segments. -/
lemma pathEval_comp (f : A ⟶ pathSpace z) :
    pathEval f ≫ z = (f ≫ pathBase z) ▷ Δ[1] := by
  have h : uncurry (f ≫ pullback.fst _ _) ≫ z =
      Δ[1] ◁ (f ≫ pathBase z) ≫ (β_ Δ[1] T).hom := by
    rw [← uncurry_natural_right, Category.assoc, pullback.condition, ← Category.assoc,
      uncurry_natural_left, uncurry_curry]
    rfl
  rw [pathEval, Category.assoc, h, ← BraidedCategory.braiding_naturality_left_assoc,
    SymmetricCategory.symmetry, Category.comp_id]

/-- Evaluation is natural. -/
@[reassoc]
lemma pathEval_naturality {A' : SSet.{u}} (g : A' ⟶ A) (f : A ⟶ pathSpace z) :
    g ▷ Δ[1] ≫ pathEval f = pathEval (g ≫ f) := by
  rw [pathEval, pathEval, BraidedCategory.braiding_naturality_left_assoc, Category.assoc,
    ← uncurry_natural_left]

/-- The family of paths given by a homotopy over segments. -/
noncomputable def pathMk (H : A ⊗ Δ[1] ⟶ Z) (t : A ⟶ T) (h : H ≫ z = t ▷ Δ[1]) :
    A ⟶ pathSpace z :=
  pullback.lift (curry ((β_ Δ[1] A).hom ≫ H)) t (by
    rw [← curry_natural_right, ← curry_natural_left, Category.assoc, h,
      BraidedCategory.braiding_naturality_right])

/-- A family of paths built from a homotopy evaluates to it. -/
@[simp]
lemma pathEval_pathMk (H : A ⊗ Δ[1] ⟶ Z) (t : A ⟶ T) (h : H ≫ z = t ▷ Δ[1]) :
    pathEval (pathMk H t h) = H := by
  rw [pathEval, pathMk, pullback.lift_fst, uncurry_curry, SymmetricCategory.symmetry_assoc]

/-- A family of paths built from a homotopy lies over the given points. -/
@[simp]
lemma pathMk_base (H : A ⊗ Δ[1] ⟶ Z) (t : A ⟶ T) (h : H ≫ z = t ▷ Δ[1]) :
    pathMk H t h ≫ pathBase z = t :=
  pullback.lift_snd _ _ _

/-- Families of paths agree if their homotopies and base points do. -/
lemma path_hom_ext {f g : A ⟶ pathSpace z} (h : pathEval f = pathEval g)
    (h' : f ≫ pathBase z = g ≫ pathBase z) : f = g :=
  pullback.hom_ext (uncurry_injective ((cancel_epi (β_ A Δ[1]).hom).1 h)) h'

variable (z)

/-- The start of a path. -/
noncomputable def pathStart : pathSpace z ⟶ pullback z (ι₀ : T ⟶ T ⊗ Δ[1]) :=
  pullback.lift (ι₀ ≫ pathEval (𝟙 _)) (pathBase z) (by
    rw [Category.assoc, pathEval_comp, Category.id_comp, ι₀_comp])

variable {z} in
/-- The start of a family of paths. -/
@[reassoc]
lemma pathStart_fst (f : A ⟶ pathSpace z) :
    f ≫ pathStart z ≫ pullback.fst _ _ = ι₀ ≫ pathEval f := by
  rw [pathStart, pullback.lift_fst, ← ι₀_comp_assoc, pathEval_naturality, Category.comp_id]

variable {z} in
/-- The start of a family of paths lies over its base point. -/
@[reassoc]
lemma pathStart_snd : pathStart z ≫ pullback.snd _ _ = pathBase z :=
  pullback.lift_snd _ _ _

variable {z} in
/-- For a left fibration the start of paths is a trivial fibration. -/
theorem rlp_pathStart (hz : leftFibrations z) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (pathStart z) := by
  intro M N i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq ↦ ⟨⟨?_⟩⟩⟩
  refine Classical.choice ?_
  have hbase : a ≫ pathBase z = i ≫ b ≫ pullback.snd _ _ := by
    rw [← pathStart_snd, ← Category.assoc, sq.w, Category.assoc]
  obtain ⟨L, hL, hLu, hL₀⟩ := hz.exists_homotopy_lift i ((b ≫ pullback.snd _ _) ▷ Δ[1])
    (pathEval a) (b ≫ pullback.fst _ _)
    (by rw [pathEval_comp, hbase, comp_whiskerRight])
    (by rw [Category.assoc, pullback.condition, ι₀_comp, Category.assoc])
    (by rw [← pathStart_fst, ← Category.assoc a, sq.w, Category.assoc])
  refine ⟨⟨pathMk L (b ≫ pullback.snd _ _) hL, path_hom_ext ?_ ?_, pullback.hom_ext ?_ ?_⟩⟩
  · rw [← pathEval_naturality, pathEval_pathMk, hLu]
  · rw [Category.assoc, pathMk_base, hbase]
  · rw [Category.assoc, pathStart_fst, pathEval_pathMk, hL₀]
  · rw [Category.assoc, pathStart_snd, pathMk_base]

variable {E : SSet.{u}} {e : E ⟶ Z} {g : E ⟶ T} (sq : IsPullback e g z ι₁)

/-- The end of a path, as a point of the end `1` of `Z`. -/
noncomputable def pathEnd : pathSpace z ⟶ E :=
  sq.lift (ι₁ ≫ pathEval (𝟙 _)) (pathBase z) (by
    rw [Category.assoc, pathEval_comp, Category.id_comp, ι₁_comp])

variable {z}

/-- The end of a family of paths. -/
@[reassoc]
lemma pathEnd_comp (f : A ⟶ pathSpace z) : f ≫ pathEnd z sq ≫ e = ι₁ ≫ pathEval f := by
  rw [pathEnd, sq.lift_fst, ← ι₁_comp_assoc, pathEval_naturality, Category.comp_id]

/-- The end of a family of paths lies over its base point. -/
@[reassoc]
lemma pathEnd_base : pathEnd z sq ≫ g = pathBase z :=
  sq.lift_snd _ _ _

/-- For a left fibration the end of paths is a left fibration. -/
theorem leftFibrations_pathEnd (hz : leftFibrations z) : leftFibrations (pathEnd z sq) := by
  intro A A' j hj
  refine ⟨fun {a b} sq' ↦ ⟨⟨?_⟩⟩⟩
  refine Classical.choice ?_
  let v₁ : Δ[0] ⟶ (Δ[1] : SSet.{u}) := const (stdSimplex.obj₀Equiv.symm 1)
  have : Mono v₁ := mono_of_mono_fac (show v₁ ≫ stdSimplex.isTerminalObj₀.from _ = 𝟙 _ from
    stdSimplex.isTerminalObj₀.hom_ext _ _)
  have ev : ∀ S : SSet.{u}, S ◁ v₁ = fst _ _ ≫ ι₁ := fun S ↦ by
    apply CartesianMonoidalCategory.hom_ext
    · rw [whiskerLeft_fst, Category.assoc, ι₁_fst, Category.comp_id]
    · rw [whiskerLeft_snd, Category.assoc, ι₁_snd, comp_const, comp_const]
  have hbase : a ≫ pathBase z = j ≫ b ≫ g := by
    rw [← pathEnd_base sq, ← Category.assoc, sq'.w, Category.assoc]
  obtain ⟨L, hL, hLu, hL₁⟩ := hz.exists_lift_pushoutProduct j v₁
    (leftAnodyne_pushoutObjObjι' _ (leftHornInclusions_le_leftAnodyne _ hj))
    ((b ≫ g) ▷ Δ[1]) (pathEval a) (fst _ _ ≫ b ≫ e)
    (by rw [pathEval_comp, hbase, comp_whiskerRight])
    (by rw [ev, Category.assoc, Category.assoc, Category.assoc, sq.w, ι₁_comp, Category.assoc])
    (by rw [ev, whiskerRight_fst_assoc, Category.assoc, ← pathEnd_comp sq,
      ← Category.assoc a, sq'.w, Category.assoc])
  have hL₁' : ι₁ ≫ L = b ≫ e := by
    have h := congrArg (lift (𝟙 A') (stdSimplex.isTerminalObj₀.from A') ≫ ·) hL₁
    rwa [ev, Category.assoc, lift_fst_assoc, Category.id_comp, lift_fst_assoc,
      Category.id_comp] at h
  refine ⟨⟨pathMk L (b ≫ g) hL, path_hom_ext ?_ ?_, sq.hom_ext ?_ ?_⟩⟩
  · rw [← pathEval_naturality, pathEval_pathMk, hLu]
  · rw [Category.assoc, pathMk_base, hbase]
  · rw [Category.assoc, pathEnd_comp, pathEval_pathMk, hL₁']
  · rw [Category.assoc, pathEnd_base, pathMk_base]

/-- The greater of two points of `Δ[1]`. -/
noncomputable def intervalMax : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app n := ↾fun s ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i ↦ max (stdSimplex.asOrderHom s.1 i) (stdSimplex.asOrderHom s.2 i),
      fun _ _ hij ↦ max_le_max ((stdSimplex.asOrderHom s.1).monotone hij)
        ((stdSimplex.asOrderHom s.2).monotone hij)⟩)
  naturality _ _ _ := rfl

/-- For a left fibration the end `1` is a deformation retract. -/
theorem exists_retraction_end (hz : leftFibrations z) (sq : IsPullback e g z ι₁) :
    ∃ r : Z ⟶ E, e ≫ r = 𝟙 E ∧ ∃ H : Z ⊗ Δ[1] ⟶ Z, ι₀ ≫ H = 𝟙 Z ∧ ι₁ ≫ H = r ≫ e := by
  have : Mono (ι₁ : T ⟶ T ⊗ Δ[1]) := mono_of_mono_fac (ι₁_fst T)
  have : Mono e := MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms SSet.{u})
    sq.flip (MorphismProperty.monomorphisms.infer_property _)
  let c : Z ⊗ Δ[1] ⟶ T ⊗ Δ[1] :=
    lift (fst _ _ ≫ z ≫ fst _ _) (((z ≫ snd _ _) ▷ Δ[1]) ≫ intervalMax)
  have hc₁ : ι₁ ≫ c = z ≫ fst _ _ ≫ ι₁ := by
    refine SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    refine Prod.ext rfl ?_
    refine stdSimplex.objEquiv.injective ?_
    ext i : 3
    exact max_eq_right (Fin.le_last _)
  have hc₀ : ι₀ ≫ c = z := by
    refine SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    refine Prod.ext rfl ?_
    refine stdSimplex.objEquiv.injective ?_
    ext i : 3
    exact max_eq_left (Fin.zero_le _)
  have hce : e ▷ Δ[1] ≫ c = fst _ _ ≫ e ≫ z := by
    refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun ⟨x, s⟩ ↦ ?_
    have hx : z.app n (e.app n x) = (ι₁ : T ⟶ _).app n (g.app n x) :=
      congrArg (fun φ : E ⟶ T ⊗ Δ[1] ↦ φ.app n x) sq.w
    refine Prod.ext rfl (stdSimplex.objEquiv.injective ?_)
    ext i : 3
    change max (stdSimplex.asOrderHom (z.app n (e.app n x)).2 i) _ =
      stdSimplex.asOrderHom (z.app n (e.app n x)).2 i
    rw [hx]
    exact max_eq_left (Fin.le_last _)
  obtain ⟨L, hL, hLe, hL₀⟩ := hz.exists_homotopy_lift e c (fst _ _ ≫ e) (𝟙 Z)
    (by rw [hce, Category.assoc]) (by rw [hc₀, Category.id_comp])
    (by rw [Category.comp_id, ι₀_fst_assoc])
  let r : Z ⟶ E := sq.lift (ι₁ ≫ L) (z ≫ fst _ _) (by
    rw [Category.assoc, hL, hc₁, Category.assoc])
  refine ⟨r, ?_, L, hL₀, (sq.lift_fst _ _ _).symm⟩
  rw [← cancel_mono e, Category.assoc, sq.lift_fst, ← ι₁_comp_assoc, hLe, ι₁_fst_assoc,
    Category.id_comp]

end SSet.Eventual
