import Canon.Lemmas.InfinityCat.ModuleUnit.GluedCylinder
import Canon.Lemmas.InfinityCat.ModuleUnit.MinMapEnds
import Canon.Lemmas.InfinityCat.ModuleUnit.RetractionBase

/-!
# The square in the algebra under the retraction

For a section of the lifts of pairs and a unit square, a family of squares in the algebra over the
cube under the retraction: it joins the unit with the starts of the edges of the section, on one
side, to the image of those edges, on the other.

## Main results

* `InfinityCat.IsUnitSquare.exists_retractionSquare`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- The inclusion at a vertex of a second factor is natural. -/
theorem lift_const_whiskerRight {X Y T : SSet.{u}} (f : X ⟶ Y) (y : T _⦋0⦌) :
    lift (𝟙 X) (SSet.const y) ≫ f ▷ T = f ≫ lift (𝟙 Y) (SSet.const y) :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

namespace IsUnitSquare

variable {l : (M ⊗ Δ[1]) ⊗ Δ[1] ⟶ V}

/-- The squares under the retraction. -/
theorem exists_retractionSquare (h : IsCommutativeModule q s r) (hl : IsUnitSquare q s r l)
    {σ : selfDomain q s r ⟶ promotedLifts s} (hσ : σ ≫ promotedLifts.toDomain h = 𝟙 _) :
    ∃ E : (selfDomain q s r ⊗ Δ[1]) ⊗ Δ[1] ⟶ V,
      E ≫ q = (selfDomain.toBase q s r ▷ Δ[1] ≫ nerveHomotopy MarkedFin.promotedToFirst ≫
        NMarked.relabel NMarked.keepFst) ▷ Δ[1] ≫ nerveHomotopy MarkedFin.forgetMarked ∧
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ▷ Δ[1] ≫ E =
        (σ ≫ ι₀ ≫ promotedLifts.homotopy s) ▷ Δ[1] ≫ ι₁ ≫ l ∧
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ▷ Δ[1] ≫ E =
        σ ▷ Δ[1] ≫ promotedLifts.homotopy s ≫ r ∧
      ι₁ ≫ E = σ ▷ Δ[1] ≫ promotedLifts.homotopy s ≫ r ∧
      (∀ k : (selfDomain q s r ⊗ Δ[1] : SSet.{u}) _⦋0⦌,
        IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ E))) ∧
      ∀ x : (selfDomain q s r) _⦋0⦌,
        IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ ι₀ ≫ E)) := by
  classical
  have hq := h.isSymmetricMonoidal.isCoCartesianFibration
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  let B := selfDomain q s r
  let b := selfDomain.toBase q s r
  have hb : σ ≫ promotedLifts.toBase s = b := IsSelfAction.section_toBase hσ
  let Λ : B ⊗ Δ[1] ⟶ V := σ ▷ Δ[1] ≫ promotedLifts.homotopy s ≫ r
  let L : B ⟶ M := σ ≫ ι₀ ≫ promotedLifts.homotopy s
  have hΛ₀ : ι₀ ≫ Λ = L ≫ r := by simp [Λ, L, ι₀_comp_assoc]
  have hΛq : Λ ≫ q = b ▷ Δ[1] ≫ nerveHomotopy MarkedFin.promotedForget := by
    simp only [Λ, Category.assoc, h.comp_eq]
    rw [← Category.assoc (promotedLifts.homotopy s), promotedLifts.homotopy_comp]
    refine (congrArg (σ ▷ Δ[1] ≫ ·) (Category.assoc _ _ _)).trans ?_
    refine (comp_whiskerRight_assoc _ _ _ _).symm.trans ?_
    rw [hb]
    exact congrArg (b ▷ Δ[1] ≫ ·) nerveHomotopy_promotedForget
  have hLs : L ≫ s = b ≫ nerveMap MarkedFin.promote := by
    simp only [L, Category.assoc, promotedLifts.homotopy_comp]
    refine (congrArg (σ ≫ ·) ((ι₀_comp_assoc _ _).trans
      (congrArg (_ ≫ ·) (ι₀_nerveHomotopy MarkedFin.forgetPromoted)))).trans ?_
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hb)
  let mm : (B ⊗ Δ[1]) ⊗ Δ[1] ⟶ B ⊗ Δ[1] :=
    lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ minMap)
  let a : (B ⊗ Δ[1]) ⊗ Δ[1] ⟶ V := mm ≫ Λ
  let S : ((B ⊗ Δ[1]) ⊗ Δ[1]) ⊗ Δ[1] ⟶ NFin.{u} := b ▷ Δ[1] ▷ Δ[1] ▷ Δ[1] ≫ retractionCube
  let j₀ : B ⊗ Δ[1] ⟶ (B ⊗ Δ[1]) ⊗ Δ[1] :=
    lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ▷ Δ[1]
  let j₁ : B ⊗ Δ[1] ⟶ (B ⊗ Δ[1]) ⊗ Δ[1] :=
    lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ▷ Δ[1]
  let j₂ : B ⊗ Δ[1] ⟶ (B ⊗ Δ[1]) ⊗ Δ[1] := ι₁
  have hj₀m : j₀ ≫ mm = fst _ _ ≫ lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [j₀, mm])
      (by
      simp only [j₀, mm, Category.assoc, lift_snd, comp_lift_assoc, comp_const, whiskerRight_fst_assoc,
        whiskerRight_snd, lift_zero_minMap])
  have hj₁m : j₁ ≫ mm = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [j₁, mm])
      (by
      simp only [j₁, mm, Category.assoc, lift_snd, comp_lift_assoc, comp_const,
        whiskerRight_fst_assoc, whiskerRight_snd, lift_one_minMap, Category.id_comp])
  have hj₂m : j₂ ≫ mm = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp [j₂, mm])
      (by
      simp only [j₂, mm, Category.assoc, lift_snd, comp_lift_assoc, ι₁_fst_assoc, ι₁_snd,
        lift_minMap_one, Category.id_comp])
  have hj₀a : j₀ ≫ a = fst _ _ ≫ L ≫ r := by
    rw [reassoc_of% hj₀m]
    exact congrArg (fst _ _ ≫ ·) hΛ₀
  have hj₁a : j₁ ≫ a = Λ := by rw [reassoc_of% hj₁m]
  have hj₂a : j₂ ≫ a = Λ := by rw [reassoc_of% hj₂m]
  -- the two prescribed families
  let F₀ : ((B ⊗ Δ[1]) ⊗ Δ[1]) ⊗ Δ[1] ⟶ V :=
    lift (fst _ _ ≫ fst _ _) (snd _ _) ▷ Δ[1] ≫ L ▷ Δ[1] ▷ Δ[1] ≫ l
  let F₁ : ((B ⊗ Δ[1]) ⊗ Δ[1]) ⊗ Δ[1] ⟶ V := fst _ _ ≫ a
  have hj₀F : j₀ ▷ Δ[1] ≫ F₀ = L ▷ Δ[1] ▷ Δ[1] ≫ l := by
    rw [← comp_whiskerRight_assoc,
      show j₀ ≫ lift (fst _ _ ≫ fst _ _) (snd _ _) = 𝟙 _ from
        CartesianMonoidalCategory.hom_ext _ _ (by simp [j₀]) (by simp [j₀]),
      id_whiskerRight, Category.id_comp]
  let j₀₂ : B ⟶ (B ⊗ Δ[1]) ⊗ Δ[1] := lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ ι₁
  have h₀₂ : j₀₂ ▷ Δ[1] ≫ F₀ = j₀₂ ▷ Δ[1] ≫ F₁ := by
    have e : j₀₂ = ι₁ ≫ j₀ := (ι₁_comp _).symm
    rw [whiskerRight_fst_assoc,
      show j₀₂ ≫ a = L ≫ r from (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hj₂a).trans hΛ₀), e,
      comp_whiskerRight_assoc, hj₀F, ← comp_whiskerRight_assoc, ι₁_comp, comp_whiskerRight_assoc]
    refine (congrArg (L ▷ Δ[1] ≫ ·) hl.2.2.1).trans ?_
    exact whiskerRight_fst_assoc _ _ _
  let T₁ := SSet.Subcomplex.range j₁ ⊔ SSet.Subcomplex.range j₂
  obtain ⟨g, hg₀, hg₁⟩ := SSet.Subcomplex.exists_glue_tensor (SSet.Subcomplex.range j₀) T₁
    F₀ F₁ (by
      rintro d x ⟨y, rfl⟩ (⟨y', hy⟩ | ⟨y', hy⟩) t
      · have := congrArg (fun z => (stdSimplex.objEquiv z.1.2).toOrderHom 0) hy
        exact absurd (show (1 : Fin 2) = 0 from this) (by decide)
      · rw [show j₀.app d y = j₀₂.app d y.1 from Prod.ext rfl
          (show y.2 = _ from (congrArg (fun z => z.2) hy).symm)]
        exact congrArg (fun φ : B ⊗ Δ[1] ⟶ V => φ.app d (y.1, t)) h₀₂)
  let T := SSet.Subcomplex.range j₀ ⊔ T₁
  have hgq : g ≫ q = T.ι ▷ Δ[1] ≫ S := by
    have e₀ : j₀ ▷ Δ[1] ≫ F₀ ≫ q = j₀ ▷ Δ[1] ≫ S := by
      simp only [S, j₀, ← comp_whiskerRight_assoc, ← comp_whiskerRight, lift_const_whiskerRight]
      rw [reassoc_of% hj₀F, hl.1, ← comp_whiskerRight_assoc (L ▷ Δ[1]), ← comp_whiskerRight, hLs]
      refine Eq.trans ?_ (congrArg (b ▷ Δ[1] ▷ Δ[1] ≫ ·) fstZero_retractionCube).symm
      exact (congrArg (· ≫ forgetAddedSquare ≫ NMarked.collapse)
        ((congrArg (· ▷ Δ[1]) (comp_whiskerRight _ _ _)).trans (comp_whiskerRight _ _ _))).trans
          (Category.assoc _ _ _)
    have e₁ : j₁ ▷ Δ[1] ≫ F₁ ≫ q = j₁ ▷ Δ[1] ≫ S := by
      simp only [F₁, Category.assoc]
      rw [whiskerRight_fst_assoc, reassoc_of% hj₁a, hΛq]
      simp only [S, j₁, ← comp_whiskerRight_assoc, ← comp_whiskerRight, lift_const_whiskerRight]
      rw [comp_whiskerRight, comp_whiskerRight_assoc]
      refine Eq.trans ?_ (congrArg (b ▷ Δ[1] ▷ Δ[1] ≫ ·) fstOne_retractionCube).symm
      exact (whiskerRight_fst_assoc _ _ _).symm
    have e₂ : j₂ ▷ Δ[1] ≫ F₁ ≫ q = j₂ ▷ Δ[1] ≫ S := by
      simp only [F₁, Category.assoc]
      rw [whiskerRight_fst_assoc, reassoc_of% hj₂a, hΛq]
      simp only [S, j₂, ι₁, ← comp_whiskerRight_assoc, lift_const_whiskerRight]
      rw [comp_whiskerRight_assoc]
      refine Eq.trans ?_ (congrArg (b ▷ Δ[1] ▷ Δ[1] ≫ ·) one_retractionCube).symm
      exact (whiskerRight_fst_assoc _ _ _).symm
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨x, hx⟩, t⟩ => ?_
    rcases hx with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact (congrArg (q.app d) (hg₀ d _ _ t ⟨y, rfl⟩)).trans
        (congrArg (fun φ : (B ⊗ Δ[1]) ⊗ Δ[1] ⟶ NFin.{u} => φ.app d (y, t)) e₀)
    · exact (congrArg (q.app d) (hg₁ d _ _ t (Or.inl ⟨y, rfl⟩))).trans
        (congrArg (fun φ : (B ⊗ Δ[1]) ⊗ Δ[1] ⟶ NFin.{u} => φ.app d (y, t)) e₁)
    · exact (congrArg (q.app d) (hg₁ d _ _ t (Or.inr ⟨y, rfl⟩))).trans
        (congrArg (fun φ : (B ⊗ Δ[1]) ⊗ Δ[1] ⟶ NFin.{u} => φ.app d (y, t)) e₂)
  have hga : ι₀ ≫ g = T.ι ≫ a := by
    have e₀ : j₀ ≫ ι₀ ≫ F₀ = j₀ ≫ a := by
      rw [← ι₀_comp_assoc, hj₀F, ι₀_comp_assoc, hl.2.1, hj₀a]
      exact whiskerRight_fst_assoc _ _ _
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨x, hx⟩ => ?_
    by_cases hx₀ : x ∈ (SSet.Subcomplex.range j₀).obj d
    · obtain ⟨y, rfl⟩ := hx₀
      exact (hg₀ d _ hx _ ⟨y, rfl⟩).trans
        (congrArg (fun φ : B ⊗ Δ[1] ⟶ V => φ.app d y) e₀)
    · exact hg₁ d _ hx _ (hx.resolve_left hx₀)
  have hgc : ∀ k : (T : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ g)) := fun ⟨k, hk⟩ => by
    by_cases hk₀ : k ∈ (SSet.Subcomplex.range j₀).obj _
    · rw [show lift (SSet.const (⟨k, hk⟩ : (T : SSet.{u}) _⦋0⦌)) (𝟙 Δ[1]) ≫ g = lift (SSet.const k) (𝟙 Δ[1]) ≫ F₀ from
        SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z =>
          hg₀ d _ _ _ ((SSet.Subcomplex.range j₀).map _ hk₀)]
      obtain ⟨y, rfl⟩ := hk₀
      rw [← const_comp, ← lift_whiskerRight_assoc, hj₀F, lift_whiskerRight_assoc, const_comp]
      exact hl.2.2.2 _
    · rw [show lift (SSet.const (⟨k, hk⟩ : (T : SSet.{u}) _⦋0⦌)) (𝟙 Δ[1]) ≫ g = lift (SSet.const k) (𝟙 Δ[1]) ≫ F₁ from
        SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z =>
          hg₁ d _ _ _ (T₁.map _ (hk.resolve_left hk₀))]
      rw [component_fst_comp]
      exact isCoCartesianEdge_σ hq.1 _
  obtain ⟨G, hGq, hGg, hG₀, hGc⟩ := hq.exists_coCartesian_homotopy_of_mono T.ι a S g
    (by
      rw [ι₀_comp_assoc, ι₀_retractionCube, Category.assoc, hΛq]
      refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
      exact congrArg (· ≫ nerveHomotopy MarkedFin.promotedForget)
        (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl))
    hgq hga hgc
  -- the values on the three faces
  have hG : ∀ (j : B ⊗ Δ[1] ⟶ (B ⊗ Δ[1]) ⊗ Δ[1]) (F : ((B ⊗ Δ[1]) ⊗ Δ[1]) ⊗ Δ[1] ⟶ V),
      (∀ d y, j.app d y ∈ T.obj d) →
      (∀ d y hx t, g.app d (⟨j.app d y, hx⟩, t) = F.app d (j.app d y, t)) →
      j ▷ Δ[1] ≫ G = j ▷ Δ[1] ≫ F := fun j F hj hF =>
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨y, t⟩ =>
      (congrArg (fun φ : (T : SSet.{u}) ⊗ Δ[1] ⟶ V => φ.app d (⟨j.app d y, hj d y⟩, t)) hGg).trans
        (hF d y _ t)
  have hG₀' : j₀ ▷ Δ[1] ≫ G = L ▷ Δ[1] ▷ Δ[1] ≫ l :=
    (hG j₀ F₀ (fun d y => Or.inl ⟨y, rfl⟩) fun d y hx t => hg₀ d _ hx t ⟨y, rfl⟩).trans hj₀F
  have hG₁' : j₁ ▷ Δ[1] ≫ G = fst _ _ ≫ Λ := by
    rw [hG j₁ F₁ (fun d y => Or.inr (Or.inl ⟨y, rfl⟩))
      fun d y hx t => hg₁ d _ hx t (Or.inl ⟨y, rfl⟩), whiskerRight_fst_assoc, hj₁a]
  have hG₂' : j₂ ▷ Δ[1] ≫ G = fst _ _ ≫ Λ := by
    rw [hG j₂ F₁ (fun d y => Or.inr (Or.inr ⟨y, rfl⟩))
      fun d y hx t => hg₁ d _ hx t (Or.inr ⟨y, rfl⟩), whiskerRight_fst_assoc, hj₂a]
  have hE₀ : j₀ ≫ ι₁ ≫ G = L ▷ Δ[1] ≫ ι₁ ≫ l := by
    rw [← ι₁_comp_assoc, hG₀', ι₁_comp_assoc]
  have hE₁ : j₁ ≫ ι₁ ≫ G = Λ := by rw [← ι₁_comp_assoc, hG₁', ι₁_fst_assoc]
  have hE₂ : ι₁ ≫ ι₁ ≫ G = Λ := by rw [← ι₁_comp_assoc j₂, hG₂', ι₁_fst_assoc]
  refine ⟨ι₁ ≫ G, ?_, hE₀, hE₁, hE₂, fun k => ?_, fun x => ?_⟩
  · rw [Category.assoc, hGq, ι₁_comp_assoc, ι₁_retractionCube]
    exact (comp_whiskerRight_assoc _ _ _ _).symm
  · obtain ⟨x, t⟩ := k
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    rw [show ((x, stdSimplex.obj₀Equiv.symm j) : (B ⊗ Δ[1] : SSet.{u}) _⦋0⦌) =
        (lift (𝟙 B) (SSet.const (stdSimplex.obj₀Equiv.symm j))).app _ x from
        Prod.ext rfl (const_app_zero _ _).symm, ← const_comp, ← lift_whiskerRight_assoc]
    fin_cases j
    · refine (congrArg (fun φ => IsCoCartesianEdge q (SSet.yonedaEquiv (_ ≫ φ))) hE₀).mpr ?_
      rw [lift_whiskerRight_assoc, const_comp]
      exact hl.isCoCartesianEdge_end h _
    · refine (congrArg (fun φ => IsCoCartesianEdge q (SSet.yonedaEquiv (_ ≫ φ))) hE₁).mpr ?_
      rw [lift_whiskerRight_assoc, const_comp, ← Category.assoc, SSet.yonedaEquiv_comp]
      exact h.isCoCartesianEdge_map _ (TransformationArrows.isCoCartesianEdge_homotopy s _ _)
  · rw [← Category.assoc, SSet.yonedaEquiv_comp, NatTrans.comp_app, ConcreteCategory.comp_apply]
    refine isCoCartesianEdge_app_end hq.1 G _ ?_ hGc
    rw [hG₀, ← SSet.yonedaEquiv_comp, Category.assoc,
      show ι₀ ≫ a = fst B Δ[1] ≫ L ≫ r by
        refine Eq.trans ?_ (congrArg (fst B Δ[1] ≫ ·) hΛ₀)
        rw [← Category.assoc, ← Category.assoc _ ι₀]
        refine congrArg (· ≫ Λ) (CartesianMonoidalCategory.hom_ext _ _ (by simp [mm]) ?_)
        simp only [mm, Category.assoc, lift_snd, comp_lift_assoc, comp_const, ι₀_fst_assoc, ι₀_snd,
          lift_minMap_zero],
      component_fst_comp]
    exact isCoCartesianEdge_σ hq.1 _

end IsUnitSquare

end InfinityCat
