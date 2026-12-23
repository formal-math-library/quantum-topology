import Canon.Lemmas.InfinityCat.CompactObjects.FiniteFactor
import Canon.Lemmas.InfinityCat.CompactObjects.SquareLinks
import Canon.Lemmas.InfinityCat.Filtered.CylinderSolvable

/-!
# Paths of arrows out of an object, over a cocone

For an object `a` of a quasicategory and a cocone `h` with apex `y` the arrows out of `a` to the
values of `h` form a left fibration over `K × Δ¹`.  Its paths, with their ends, are the families
of path squares; compactness of `a` says that the part over `K × {0}` is the whole up to weak
equivalence.

## Main definitions and results

* `InfinityCat.legArrows`, `InfinityCat.apexArrows`, `InfinityCat.apexIncl`: the fibration and
  its end.
* `InfinityCat.pathSquare`, `InfinityCat.exists_pathEnd_of_isPathSquare`: the dictionary.
* `InfinityCat.isWeakEquivalence_legArrows_iff`: the link with compactness.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet

namespace InfinityCat

variable {C K : SSet.{u}} (a : C _⦋0⦌) (h : K ⊗ Δ[1] ⟶ C) (y : C _⦋0⦌)

/-- The cocone over the product with a point. -/
noncomputable abbrev legMap : ((Δ[0] : SSet.{u}) ⊗ K) ⊗ Δ[1] ⟶ C :=
  snd _ _ ▷ Δ[1] ≫ h

/-- The arrows out of `a` to the values of the cocone. -/
noncomputable abbrev legArrows : SSet.{u} :=
  comma (const (X := (Δ[0] : SSet.{u})) a) (legMap h)

/-- Their projection to `K × Δ¹`. -/
noncomputable abbrev legProj : legArrows a h ⟶ ((Δ[0] : SSet.{u}) ⊗ K) ⊗ Δ[1] :=
  comma.toProd _ _ ≫ snd _ _

/-- The arrows out of `a` to the apex. -/
noncomputable abbrev apexArrows : SSet.{u} :=
  comma (const (X := (Δ[0] : SSet.{u})) a) (const (X := (Δ[0] : SSet.{u})) y)

/-- Their projection to the point. -/
noncomputable abbrev apexProj : apexArrows a y ⟶ (Δ[0] : SSet.{u}) :=
  comma.toProd _ _ ≫ snd _ _

variable {h y} (hy : ι₁ ≫ h = const y)

include hy in
/-- The product of the arrows to the apex and `K` maps to the arrows to the cocone. -/
theorem exists_apexIncl : ∃ e : apexArrows a y ⊗ K ⟶ legArrows a h,
    commaCylinder e = fst _ K ▷ Δ[1] ≫ commaCylinder (𝟙 (apexArrows a y)) ∧
      e ≫ legProj a h = apexProj a y ▷ K ≫ ι₁ := by
  obtain ⟨e, he, hep⟩ := exists_commaCylinder_eq (p := (const a : (Δ[0] : SSet.{u}) ⟶ C))
    (q := legMap h) (lift (stdSimplex.isTerminalObj₀.from _) (apexProj a y ▷ K ≫ ι₁))
    (fst _ K ▷ Δ[1] ≫ commaCylinder (𝟙 (apexArrows a y)))
    (by rw [ι₀_comp_assoc, ι₀_commaCylinder]; simp)
    (by
      rw [ι₁_comp_assoc, ι₁_commaCylinder]
      simp [legMap, ι₁_comp_assoc, hy])
  exact ⟨e, he, by rw [reassoc_of% hep, lift_snd]⟩

/-- The inclusion of the arrows to the apex, times `K`. -/
noncomputable def apexIncl : apexArrows a y ⊗ K ⟶ legArrows a h :=
  (exists_apexIncl a hy).choose

/-- The cylinder of the inclusion. -/
theorem commaCylinder_apexIncl :
    commaCylinder (apexIncl a hy) = fst _ K ▷ Δ[1] ≫ commaCylinder (𝟙 (apexArrows a y)) :=
  (exists_apexIncl a hy).choose_spec.1

/-- The arrows to the apex are the end `1` of the arrows to the cocone. -/
theorem isPullback_apexIncl :
    IsPullback (apexIncl a hy) (apexProj a y ▷ K) (legProj a h) ι₁ := by
  have hw : apexIncl a hy ≫ legProj a h = apexProj a y ▷ K ≫ ι₁ :=
    (exists_apexIncl a hy).choose_spec.2
  have key : ∀ (s : PullbackCone (legProj a h) (ι₁ : (Δ[0] : SSet.{u}) ⊗ K ⟶ _)),
      ∃ l : s.pt ⟶ apexArrows a y, commaCylinder l = commaCylinder s.fst := fun s => by
    obtain ⟨l, hl, -⟩ := exists_commaCylinder_eq (p := (const a : (Δ[0] : SSet.{u}) ⟶ C))
      (q := (const y : (Δ[0] : SSet.{u}) ⟶ C))
      (lift (stdSimplex.isTerminalObj₀.from s.pt) (stdSimplex.isTerminalObj₀.from s.pt))
      (commaCylinder s.fst) (by rw [ι₀_commaCylinder]; simp)
      (by
        rw [ι₁_commaCylinder]
        have e := congrArg (· ≫ legMap h) s.condition
        simp only [legProj, Category.assoc] at e
        rw [e]
        simp [legMap, ι₁_comp_assoc, hy])
    exact ⟨l, hl⟩
  choose l hl using key
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ lift (l s) (s.snd ≫ snd _ _)) (fun s ↦ ?_)
    (fun s ↦ ?_) (fun s m h₁ h₂ ↦ ?_)⟩⟩
  · apply comma_hom_ext
    · rw [commaCylinder_comp, commaCylinder_apexIncl, ← comp_whiskerRight_assoc, lift_fst,
        ← commaCylinder_comp, Category.comp_id, hl]
    · apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · have e : s.fst ≫ comma.toProd _ _ ≫ snd _ _ = s.snd ≫ ι₁ := s.condition
        simp only [Category.assoc]
        rw [e, show apexIncl a hy ≫ comma.toProd _ _ ≫ snd _ _ = apexProj a y ▷ K ≫ ι₁ from hw,
          ← Category.assoc]
        congr 1
        exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
          (by simp)
  · exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
  · apply CartesianMonoidalCategory.hom_ext
    · apply comma_hom_ext
      · rw [lift_fst, hl, ← h₁, commaCylinder_comp m (apexIncl a hy), commaCylinder_apexIncl,
          commaCylinder_comp m (fst _ K)]
        conv_lhs => rw [← Category.comp_id (fst _ K), commaCylinder_comp]
      · exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
          (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · rw [lift_snd, ← h₂]
      simp

/-- The edge of an arrow to the apex. -/
noncomputable def apexEdge (b : (apexArrows a y) _⦋0⦌) : Δ[1] ⟶ C :=
  lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
    commaCylinder (const b : (Δ[0] : SSet.{u}) ⟶ apexArrows a y)

/-- A constant family of arrows to the apex has a constant edge. -/
theorem commaCylinder_const (T : SSet.{u}) (b : (apexArrows a y) _⦋0⦌) :
    commaCylinder (const b : T ⟶ apexArrows a y) = snd _ _ ≫ apexEdge a b := by
  rw [apexEdge, show (const b : T ⟶ apexArrows a y) = stdSimplex.isTerminalObj₀.from T ≫ const b
    from (comp_const _ _).symm, commaCylinder_comp, ← Category.assoc]
  congr 1

variable {a} in
/-- Every edge from `a` to `y` is the edge of an arrow to the apex. -/
theorem exists_apexEdge_eq (φ : Δ[1] ⟶ C)
    (h₀ : φ.app _ (stdSimplex.obj₀Equiv.symm 0) = a)
    (h₁ : φ.app _ (stdSimplex.obj₀Equiv.symm 1) = y) :
    ∃ b : (apexArrows a y) _⦋0⦌, apexEdge a b = φ := by
  obtain ⟨f, hf, -⟩ := exists_commaCylinder_eq (p := (const a : (Δ[0] : SSet.{u}) ⟶ C))
    (q := (const y : (Δ[0] : SSet.{u}) ⟶ C)) (lift (𝟙 Δ[0]) (𝟙 Δ[0])) (snd _ _ ≫ φ)
    (by rw [ι₀_snd_assoc, const_comp, h₀]; simp)
    (by rw [ι₁_snd_assoc, const_comp, h₁]; simp)
  refine ⟨yonedaEquiv f, ?_⟩
  have e : (const (yonedaEquiv f) : (Δ[0] : SSet.{u}) ⟶ apexArrows a y) = f :=
    yonedaEquiv.injective (yonedaEquiv_const _)
  rw [apexEdge, e, hf, lift_snd_assoc, Category.id_comp]

/-- The ends of the edge of an arrow to the apex. -/
theorem apexEdge_app (b : (apexArrows a y) _⦋0⦌) :
    (apexEdge a b).app _ (stdSimplex.obj₀Equiv.symm 0) = a ∧
      (apexEdge a b).app _ (stdSimplex.obj₀Equiv.symm 1) = y := by
  have key : ∀ i : Fin 2, ∀ x : C _⦋0⦌,
      lift (𝟙 Δ[0]) (const (stdSimplex.obj₀Equiv.symm i)) ≫
        commaCylinder (const b : (Δ[0] : SSet.{u}) ⟶ apexArrows a y) = const x →
      (apexEdge a b).app _ (stdSimplex.obj₀Equiv.symm i) = x := fun i x e => by
    rw [commaCylinder_const, lift_snd_assoc, const_comp] at e
    exact yonedaEquiv_const ((apexEdge a b).app _ (stdSimplex.obj₀Equiv.symm i)) ▸
      (congrArg yonedaEquiv e).trans (yonedaEquiv_const x)
  refine ⟨key 0 a ?_, key 1 y ?_⟩
  · refine Eq.trans ?_ ((ι₀_commaCylinder (const b)).trans (by simp))
    rfl
  · refine Eq.trans ?_ ((ι₁_commaCylinder (const b)).trans (by simp))
    rfl

variable {T : SSet.{u}}

/-- The family of path squares of a family of paths. -/
noncomputable def pathSquare (w : T ⟶ Eventual.pathSpace (legProj a h)) :
    (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ C :=
  commaCylinder (Eventual.pathEval w)

/-- Path squares are natural. -/
theorem pathSquare_comp {T' : SSet.{u}} (j : T' ⟶ T)
    (w : T ⟶ Eventual.pathSpace (legProj a h)) :
    pathSquare a (j ≫ w) = (j ▷ _) ▷ _ ≫ pathSquare a w := by
  rw [pathSquare, pathSquare, ← Eventual.pathEval_naturality, commaCylinder_comp]

/-- The base of paths with given end. -/
theorem pathBase_of_pathEnd {w : T ⟶ Eventual.pathSpace (legProj a h)}
    {v : T ⟶ apexArrows a y} {c : T ⟶ K}
    (hw : w ≫ Eventual.pathEnd (legProj a h) (isPullback_apexIncl a hy) = lift v c) :
    w ≫ Eventual.pathBase (legProj a h) = lift (stdSimplex.isTerminalObj₀.from T) c := by
  rw [← Eventual.pathEnd_base (isPullback_apexIncl a hy), reassoc_of% hw, lift_whiskerRight]
  exact congrArg (lift · c) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Paths with a constant end give path squares. -/
theorem isPathSquare_pathSquare {w : T ⟶ Eventual.pathSpace (legProj a h)}
    {b : (apexArrows a y) _⦋0⦌} {c : T ⟶ K}
    (hw : w ≫ Eventual.pathEnd (legProj a h) (isPullback_apexIncl a hy) = lift (const b) c) :
    IsPathSquare (apexEdge a b) (c ▷ Δ[1] ≫ h) (pathSquare a w) where
  side₀ := by
    rw [pathSquare, ι₀_commaCylinder, (apexEdge_app a b).1]
    simp
  side₁ := by
    have e : Eventual.pathEval w ≫ legProj a h = _ := Eventual.pathEval_comp w
    rw [pathBase_of_pathEnd a hy hw] at e
    rw [pathSquare, ι₁_commaCylinder, reassoc_of% e, legMap, ← comp_whiskerRight_assoc, lift_snd]
  far := by
    have e := Eventual.pathEnd_comp (isPullback_apexIncl a hy) w
    rw [reassoc_of% hw] at e
    rw [pathSquare, ← commaCylinder_comp, ← e, commaCylinder_comp, commaCylinder_apexIncl,
      ← comp_whiskerRight_assoc, lift_fst, ← commaCylinder_comp, Category.comp_id,
      commaCylinder_const]

/-- Every path square comes from paths with constant end. -/
theorem exists_pathEnd_of_isPathSquare {b : (apexArrows a y) _⦋0⦌} {c : T ⟶ K}
    {W : (T ⊗ Δ[1]) ⊗ Δ[1] ⟶ C} (hW : IsPathSquare (apexEdge a b) (c ▷ Δ[1] ≫ h) W) :
    ∃ w : T ⟶ Eventual.pathSpace (legProj a h), pathSquare a w = W ∧
      w ≫ Eventual.pathEnd (legProj a h) (isPullback_apexIncl a hy) = lift (const b) c := by
  let t : T ⟶ (Δ[0] : SSet.{u}) ⊗ K := lift (stdSimplex.isTerminalObj₀.from T) c
  obtain ⟨H, hH, hHp⟩ := exists_commaCylinder_eq (p := (const a : (Δ[0] : SSet.{u}) ⟶ C))
    (q := legMap h) (lift (stdSimplex.isTerminalObj₀.from _) (t ▷ Δ[1])) W
    (by rw [hW.side₀, (apexEdge_app a b).1]; simp)
    (by rw [hW.side₁, lift_snd_assoc, legMap, ← comp_whiskerRight_assoc, lift_snd])
  refine ⟨Eventual.pathMk H t (by rw [legProj, reassoc_of% hHp, lift_snd]), ?_, ?_⟩
  · rw [pathSquare, Eventual.pathEval_pathMk, hH]
  · refine (isPullback_apexIncl a hy).hom_ext ?_ ?_
    · rw [Category.assoc, Eventual.pathEnd_comp, Eventual.pathEval_pathMk]
      apply comma_hom_ext
      · rw [commaCylinder_comp, hH, hW.far, commaCylinder_comp (lift (const b) c),
          commaCylinder_apexIncl, ← comp_whiskerRight_assoc, lift_fst, ← commaCylinder_comp,
          Category.comp_id, commaCylinder_const]
      · apply CartesianMonoidalCategory.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · simp only [Category.assoc]
          rw [reassoc_of% hHp, lift_snd, ι₁_comp,
            show apexIncl a hy ≫ comma.toProd _ _ ≫ snd _ _ = apexProj a y ▷ K ≫ ι₁ from
              (exists_apexIncl a hy).choose_spec.2, lift_whiskerRight_assoc]
          congr 1
          exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
            (by simp [t])
    · rw [Category.assoc, Eventual.pathEnd_base, Eventual.pathMk_base, lift_whiskerRight]
      exact congrArg (lift · c) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- Families of paths with the same path squares and the same end are equal. -/
theorem path_ext {w w' : T ⟶ Eventual.pathSpace (legProj a h)} {v v' : T ⟶ apexArrows a y}
    {c : T ⟶ K} (hw : w ≫ Eventual.pathEnd (legProj a h) (isPullback_apexIncl a hy) = lift v c)
    (hw' : w' ≫ Eventual.pathEnd (legProj a h) (isPullback_apexIncl a hy) = lift v' c)
    (e : pathSquare a w = pathSquare a w') : w = w' := by
  have hb := (pathBase_of_pathEnd a hy hw).trans (pathBase_of_pathEnd a hy hw').symm
  refine Eventual.path_hom_ext (comma_hom_ext e ?_) hb
  refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  simp only [Category.assoc]
  rw [show Eventual.pathEval w ≫ comma.toProd _ _ ≫ snd _ _ = _ from Eventual.pathEval_comp w,
    show Eventual.pathEval w' ≫ comma.toProd _ _ ≫ snd _ _ = _ from Eventual.pathEval_comp w', hb]

variable (h) in
/-- The compactness map of a cocone is a weak equivalence exactly when the part of the arrows
over `K × {0}` is the whole up to weak equivalence. -/
theorem isWeakEquivalence_legArrows_iff (c : (coconeSpace (ι₀ ≫ h)) _⦋0⦌)
    (hc : coconeCylinder c = h) :
    SSet.IsWeakEquivalence (pullback.fst (comma.toProd (const (X := (Δ[0] : SSet.{u})) a)
        (coconeHomotopy c))
        ((Δ[0] : SSet.{u}) ◁ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K))) ↔
      HigherCat.IsWeakEquivalence (pullback.fst (legProj a h) ι₀) := by
  let T₀ : SSet.{u} := Δ[0] ⊗ K
  let T' : SSet.{u} := T₀ ⊗ Δ[1]
  let σ : T' ⟶ (Δ[1] : SSet.{u}) ⊗ K := lift (snd _ _) (fst _ _ ≫ snd _ _)
  have : IsIso σ := ⟨lift (lift (stdSimplex.isTerminalObj₀.from _) (snd _ _)) (fst _ _), by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [σ]
    · simp [σ], by apply CartesianMonoidalCategory.hom_ext <;> simp [σ]⟩
  have hQ : σ ≫ coconeHomotopy c = legMap h := by
    ext n ⟨⟨o, k⟩, t⟩
    exact (coconeHomotopy_app c t k).trans (congrArg (fun φ : K ⊗ Δ[1] ⟶ C => φ.app n (k, t)) hc)
  obtain ⟨r, sqr⟩ := exists_isPullback_comma_precomp (const (X := (Δ[0] : SSet.{u})) a)
    (coconeHomotopy c) σ (q' := legMap h) hQ
  have : IsIso r := sqr.isIso_fst_of_isIso
  let u₀ : T₀ ⟶ (Δ[0] : SSet.{u}) ⊗ T' := lift (stdSimplex.isTerminalObj₀.from _) ι₀
  have sq₁ : IsPullback (pullback.fst (legProj a h) (ι₀ : T₀ ⟶ T'))
      (pullback.snd (legProj a h) ι₀) (comma.toProd _ _) u₀ := by
    have sqs : IsPullback u₀ (𝟙 T₀) (snd (Δ[0] : SSet.{u}) T') (ι₀ : T₀ ⟶ T') := by
      have : IsIso (snd (Δ[0] : SSet.{u}) T') :=
        ⟨lift (stdSimplex.isTerminalObj₀.from T') (𝟙 T'),
          CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp),
          lift_snd _ _⟩
      exact IsPullback.of_vert_isIso ⟨by simp [u₀]⟩
    refine IsPullback.of_bot ?_ ?_ sqs
    · rw [Category.comp_id]
      exact IsPullback.of_hasPullback (legProj a h) ι₀
    · apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp only [u₀, Category.assoc, lift_snd]
        exact pullback.condition (f := legProj a h) (g := (ι₀ : T₀ ⟶ T'))
  have e : u₀ ≫ (Δ[0] : SSet.{u}) ◁ σ =
      (Δ[0] : SSet.{u}) ◁ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K) := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp only [u₀, σ, Category.assoc, whiskerLeft_snd, lift_snd_assoc, comp_lift,
        ι₀_snd, ι₀_fst_assoc, comp_const, Category.comp_id]
  have sq₂ := sq₁.paste_horiz sqr
  rw [e] at sq₂
  let i := sq₂.isoPullback
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · have hi : pullback.fst (legProj a h) (ι₀ : T₀ ⟶ T') =
        i.hom ≫ pullback.fst _ _ ≫ (asIso r).symm.hom := by
      rw [reassoc_of% sq₂.isoPullback_hom_fst]
      simp
    rw [hi]
    exact (Ulift.isWeakEquivalence_iff_higherCat _).1
      (IsWeakEquivalence.of_iso_comp_iso hw i (asIso r).symm)
  · have hi : pullback.fst (comma.toProd (const (X := (Δ[0] : SSet.{u})) a) (coconeHomotopy c))
        ((Δ[0] : SSet.{u}) ◁ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)) =
        i.symm.hom ≫ pullback.fst (legProj a h) (ι₀ : T₀ ⟶ T') ≫ (asIso r).hom := by
      rw [Iso.symm_hom, ← Iso.cancel_iso_hom_left i, Iso.hom_inv_id_assoc,
        sq₂.isoPullback_hom_fst]
      rfl
    rw [hi]
    exact IsWeakEquivalence.of_iso_comp_iso ((Ulift.isWeakEquivalence_iff_higherCat _).2 hw)
      i.symm (asIso r)

end InfinityCat
