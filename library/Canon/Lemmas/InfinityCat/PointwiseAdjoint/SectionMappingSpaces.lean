import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionClasses
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PairsClasses
import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# Mapping spaces of coCartesian sections as spaces of sections of arrows

A family over `L` of morphisms between two coCartesian sections `a`, `b` over `K` is the same as a
family over `K × L` of vertical arrows from the values of `a` to those of `b` at the same point.
So the mapping space of `a` and `b` is the space of sections of the arrows between them.

## Main definitions and results

* `InfinityCat.sectionsAt.IsFamilyOf`: the correspondence, with existence on both sides.
* `InfinityCat.sectionsAt.exists_mapSpace_iso`: the isomorphism.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {K B E T L L' : SSet.{u}} {q : E ⟶ B} {G : K ⊗ T ⟶ B} {t : T _⦋0⦌}

namespace sectionsAt

/-- The variables of a family of arrows, read as a point of `K` and of a cylinder. -/
abbrev spread (K L : SSet.{u}) : (Δ[1] : SSet.{u}) ⊗ (K ⊗ L) ⟶ K ⊗ (L ⊗ (Δ[1] : SSet.{u})) :=
  lift (snd _ _ ≫ fst _ _) (lift (snd _ _ ≫ snd _ _) (fst _ _))

/-- The variables of a cylinder on a family, read as those of a family of arrows. -/
abbrev collect (K L : SSet.{u}) : K ⊗ (L ⊗ (Δ[1] : SSet.{u})) ⟶ (Δ[1] : SSet.{u}) ⊗ (K ⊗ L) :=
  lift (snd _ _ ≫ snd _ _) (lift (fst _ _) (snd _ _ ≫ fst _ _))

theorem spread_collect : spread K L ≫ collect K L = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

theorem collect_spread : collect K L ≫ spread K L = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

/-- The ends of the spread cylinder. -/
theorem endIncl_spread (i : Fin 2) :
    endIncl i (K ⊗ L) ≫ spread K L =
      K ◁ lift (𝟙 L) (SSet.const (stdSimplex.obj₀Equiv.symm i)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [comp_const])

theorem spread_naturality (χ : L' ⟶ L) :
    (Δ[1] : SSet.{u}) ◁ (K ◁ χ) ≫ spread K L = spread K L' ≫ K ◁ (χ ▷ (Δ[1] : SSet.{u})) := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

/-- The family of a constant map to the sections is the section. -/
theorem whiskerLeft_const_family (c : (sectionsAt q G t : SSet.{u}) _⦋0⦌) (L : SSet.{u}) :
    K ◁ (SSet.const c : L ⟶ _) ≫ family q G t = fst K L ≫ value q G t c := by
  rw [value, ← Category.assoc (fst K L)]
  refine congrArg (· ≫ family q G t) ?_
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [comp_const])

variable {a b : (sectionsAt q G t : SSet.{u}) _⦋0⦌}

/-- The family of arrows `n` over `K × L` is that of the map `φ` to the mapping space. -/
abbrev IsFamilyOf (n : K ⊗ L ⟶ sectionArrows q (value q G t a) (value q G t b))
    (φ : L ⟶ SSet.mapSpace (sectionsAt q G t : SSet.{u}) a b) : Prop :=
  n ≫ sectionArrows.proj q _ _ = fst K L ∧
    sectionArrows.arrow n = spread K L ≫ K ◁ MapSpace.family φ ≫ family q G t

/-- Families of morphisms of sections are families of arrows. -/
theorem exists_isFamilyOf (φ : L ⟶ SSet.mapSpace (sectionsAt q G t : SSet.{u}) a b) :
    ∃ n, IsFamilyOf n φ := by
  obtain ⟨n, hn, hn'⟩ := sectionArrows.exists_lift (q := q) (a := value q G t a)
    (b := value q G t b) (fst K L) (spread K L ≫ K ◁ MapSpace.family φ ≫ family q G t)
    (by
      rw [← Category.assoc, endIncl_spread, ← MonoidalCategory.whiskerLeft_comp_assoc]
      change K ◁ (ι₀ ≫ MapSpace.family φ) ≫ _ = _
      rw [MapSpace.ι₀_family, whiskerLeft_const_family])
    (by
      rw [← Category.assoc, endIncl_spread, ← MonoidalCategory.whiskerLeft_comp_assoc]
      change K ◁ (ι₁ ≫ MapSpace.family φ) ≫ _ = _
      rw [MapSpace.ι₁_family, whiskerLeft_const_family])
    (by
      rw [Category.assoc, Category.assoc, family_comp, whiskerLeft_fst_assoc, value_comp,
        lift_fst_assoc, Category.assoc])
  exact ⟨n, hn, hn'⟩

/-- Families of arrows are families of morphisms of sections. -/
theorem exists_isFamilyOf_map (n : K ⊗ L ⟶ sectionArrows q (value q G t a) (value q G t b))
    (hn : n ≫ sectionArrows.proj q _ _ = fst K L) : ∃ φ, IsFamilyOf n φ := by
  let l : K ⊗ (L ⊗ (Δ[1] : SSet.{u})) ⟶ E := collect K L ≫ sectionArrows.arrow n
  have hl : spread K L ≫ l = sectionArrows.arrow n := by
    rw [← Category.assoc, spread_collect, Category.id_comp]
  have hend : ∀ i : Fin 2, K ◁ lift (𝟙 L) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ l =
      endIncl i (K ⊗ L) ≫ sectionArrows.arrow n := fun i => by
    rw [← endIncl_spread, Category.assoc, hl]
  obtain ⟨h, hh⟩ := exists_lift (q := q) (G := G) (t := t) l
    (by
      rw [Category.assoc, sectionArrows.arrow_comp_proj, reassoc_of% hn, value_comp,
        lift_snd_assoc, lift_fst_assoc])
    (fun y e => by
      obtain ⟨v, i, rfl⟩ : ∃ v i, y = ((v, stdSimplex.obj₀Equiv.symm i) :
          (L ⊗ (Δ[1] : SSet.{u})) _⦋0⦌) :=
        ⟨y.1, stdSimplex.obj₀Equiv y.2, Prod.ext rfl
          (stdSimplex.obj₀Equiv.symm_apply_apply _).symm⟩
      have hs : lift (𝟙 K) (SSet.const ((v, stdSimplex.obj₀Equiv.symm i) :
            (L ⊗ (Δ[1] : SSet.{u})) _⦋0⦌)) ≫ l =
          lift (𝟙 K) (SSet.const v) ≫
            K ◁ lift (𝟙 L) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ l := by
        rw [lift_whiskerLeft_assoc]
        refine congrArg (fun c => lift (𝟙 K) c ≫ l) ?_
        rw [comp_lift, Category.comp_id, comp_const]
        rfl
      rw [hs, hend]
      match i with
      | 0 =>
        rw [sectionArrows.endIncl_zero_arrow, reassoc_of% hn, lift_fst_assoc, Category.id_comp]
        exact isCoCartesianEdge_value a e
      | 1 =>
        rw [sectionArrows.endIncl_one_arrow, reassoc_of% hn, lift_fst_assoc, Category.id_comp]
        exact isCoCartesianEdge_value b e)
  have hconst : ∀ (i : Fin 2) (c : (sectionsAt q G t : SSet.{u}) _⦋0⦌),
      endIncl i (K ⊗ L) ≫ sectionArrows.arrow n = fst K L ≫ value q G t c →
        lift (𝟙 L) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ h = SSet.const c :=
    fun i c hc => hom_ext (by
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hh, hend, hc,
        whiskerLeft_const_family])
  obtain ⟨φ, hφ⟩ := MapSpace.exists_family_eq (a := a) (b := b) h
    (hconst 0 a (by rw [sectionArrows.endIncl_zero_arrow, reassoc_of% hn]))
    (hconst 1 b (by rw [sectionArrows.endIncl_one_arrow, reassoc_of% hn]))
  exact ⟨φ, hn, by rw [hφ, hh, hl]⟩

/-- A map to the mapping space is determined by its family of arrows. -/
theorem IsFamilyOf.map_unique {n : K ⊗ L ⟶ sectionArrows q (value q G t a) (value q G t b)}
    {φ φ' : L ⟶ SSet.mapSpace (sectionsAt q G t : SSet.{u}) a b} (h : IsFamilyOf n φ)
    (h' : IsFamilyOf n φ') : φ = φ' := by
  have : IsIso (spread K L) := ⟨collect K L, spread_collect, collect_spread⟩
  refine MapSpace.hom_ext_family (hom_ext ?_)
  rw [← cancel_epi (spread K L)]
  exact h.2.symm.trans h'.2

/-- The family of arrows of a map to the mapping space is unique. -/
theorem IsFamilyOf.unique {n n' : K ⊗ L ⟶ sectionArrows q (value q G t a) (value q G t b)}
    {φ : L ⟶ SSet.mapSpace (sectionsAt q G t : SSet.{u}) a b} (h : IsFamilyOf n φ)
    (h' : IsFamilyOf n' φ) : n = n' :=
  sectionArrows.hom_ext (h.1.trans h'.1.symm) (h.2.trans h'.2.symm)

/-- The correspondence is natural in the parameters. -/
theorem IsFamilyOf.precomp {n : K ⊗ L ⟶ sectionArrows q (value q G t a) (value q G t b)}
    {φ : L ⟶ SSet.mapSpace (sectionsAt q G t : SSet.{u}) a b} (h : IsFamilyOf n φ) (χ : L' ⟶ L) :
    IsFamilyOf (K ◁ χ ≫ n) (χ ≫ φ) := by
  refine ⟨by rw [Category.assoc, h.1, whiskerLeft_fst], ?_⟩
  rw [sectionArrows.arrow_comp, h.2, reassoc_of% spread_naturality, MapSpace.family_comp,
    MonoidalCategory.whiskerLeft_comp_assoc]

/-- **The mapping space of two sections is the space of sections of the arrows between them.** -/
theorem exists_mapSpace_iso (a b : (sectionsAt q G t : SSet.{u}) _⦋0⦌) :
    ∃ Φ : SSet.mapSpace (sectionsAt q G t : SSet.{u}) a b ⟶
        mapOver (𝟙 K) (sectionArrows.proj q (value q G t a) (value q G t b)),
      IsIso Φ ∧ IsFamilyOf (K ◁ Φ ≫ mapOver.ev _ _) (𝟙 _) := by
  obtain ⟨n, hn⟩ := exists_isFamilyOf (𝟙 (SSet.mapSpace (sectionsAt q G t : SSet.{u}) a b))
  obtain ⟨ψ, hψ⟩ := exists_isFamilyOf_map
    (mapOver.ev (𝟙 K) (sectionArrows.proj q (value q G t a) (value q G t b)))
    ((mapOver.ev_comp _ _).trans (Category.comp_id _))
  let Φ := mapOver.curry (𝟙 K) (sectionArrows.proj q _ _) n
    (hn.1.trans (Category.comp_id _).symm)
  have hΦ : K ◁ Φ ≫ mapOver.ev _ _ = n := mapOver.whiskerLeft_curry_ev _ _ _ _
  refine ⟨Φ, ⟨ψ, ?_, mapOver.hom_ext _ _ ?_⟩, hΦ.symm ▸ hn⟩
  · have h := hψ.precomp Φ
    rw [hΦ] at h
    exact h.map_unique hn
  · rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, hΦ]
    have h := hn.precomp ψ
    rw [Category.comp_id] at h
    exact h.unique hψ

end sectionsAt

end InfinityCat
