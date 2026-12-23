import Canon.Lemmas.InfinityCat.CoCartesianSections
import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionArrows
import Canon.Lemmas.IntegralTransform.BaseChange.Sections
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# Morphisms of coCartesian sections as sections of arrows

For `q : E ⟶ B`, a family `G : K ⊗ T ⟶ B` and a vertex `t` of `T`, the coCartesian sections over
`t` have as edges from `a` to `b` the sections over `K` of the arrows between the values of the
two sections, and two edges have the same class in the homotopy category exactly when the
sections are joined by a path of sections.

## Main definitions and results

* `InfinityCat.sectionsAt`, `InfinityCat.sectionsAt.family`: the coCartesian sections over a
  vertex and their family, with `exists_lift` and `hom_ext`.
* `InfinityCat.sectionsAt.exists_section`, `InfinityCat.sectionsAt.exists_edge`: edges and
  sections of arrows correspond.
* `InfinityCat.sectionsAt.homMk_eq_of_homotopy`, `InfinityCat.sectionsAt.exists_homotopy`:
  classes and paths correspond.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {K B E T L L' : SSet.{u}} (q : E ⟶ B) (G : K ⊗ T ⟶ B) (t : T _⦋0⦌)

/-- The coCartesian sections over a vertex of the parameters. -/
abbrev sectionsAt : (coCartesianSections q G : SSet.{u}).Subcomplex :=
  fibre (coCartesianSectionsProj q G) t

namespace sectionsAt

/-- The map to the base over which the sections lie. -/
abbrev base : K ⟶ B := lift (𝟙 K) (SSet.const t) ≫ G

/-- The family of the sections. -/
abbrev family : K ⊗ (sectionsAt q G t : SSet.{u}) ⟶ E :=
  K ◁ (sectionsAt q G t).ι ≫ sectionFamily q G

/-- The map that a section is. -/
abbrev value (a : (sectionsAt q G t : SSet.{u}) _⦋0⦌) : K ⟶ E :=
  lift (𝟙 K) (SSet.const a) ≫ family q G t

variable {q G t}

/-- The family lies over the base. -/
theorem family_comp : family q G t ≫ q = fst _ _ ≫ base G t := by
  rw [family, Category.assoc, sectionFamily_comp, ← MonoidalCategory.whiskerLeft_comp_assoc,
    fibre_ι_comp, base, ← Category.assoc (fst _ _)]
  congr 1

/-- A section lies over the base. -/
theorem value_comp (a : (sectionsAt q G t : SSet.{u}) _⦋0⦌) : value q G t a ≫ q = base G t := by
  rw [value, Category.assoc, family_comp, lift_fst_assoc, Category.id_comp]

/-- A section sends edges to coCartesian edges. -/
theorem isCoCartesianEdge_value (a : (sectionsAt q G t : SSet.{u}) _⦋0⦌) (e : K _⦋1⦌) :
    IsCoCartesianEdge q ((value q G t a).app _ e) := by
  have h : value q G t a = lift (𝟙 K) (SSet.const a.1) ≫ sectionFamily q G := by
    rw [value, family, lift_whiskerLeft_assoc, const_comp]
    rfl
  rw [h, NatTrans.comp_app_apply, lift_id_const_app_one]
  exact isCoCartesianEdge_sectionFamily e a.1

/-- Maps to the sections are determined by their families. -/
theorem hom_ext {h h' : L ⟶ (sectionsAt q G t : SSet.{u})}
    (e : K ◁ h ≫ family q G t = K ◁ h' ≫ family q G t) : h = h' := by
  rw [← cancel_mono (sectionsAt q G t).ι]
  refine sectionFamily_hom_ext ?_ ?_
  · simpa [MonoidalCategory.whiskerLeft_comp] using e
  · simp only [Category.assoc, fibre_ι_comp, comp_const]

/-- A map of two variables over the base with coCartesian edges along `K` at the vertices gives a
map to the sections. -/
theorem exists_lift (l : K ⊗ L ⟶ E) (hlq : l ≫ q = fst _ _ ≫ base G t)
    (hle : ∀ (y : L _⦋0⦌) (e : K _⦋1⦌),
      IsCoCartesianEdge q ((lift (𝟙 K) (SSet.const y) ≫ l).app _ e)) :
    ∃ h : L ⟶ (sectionsAt q G t : SSet.{u}), K ◁ h ≫ family q G t = l := by
  obtain ⟨h, h₁, h₂⟩ := exists_hom_coCartesianSections (q := q) (g := G) l (SSet.const t)
    (by
      rw [hlq, base, ← Category.assoc]
      congr 1)
    (fun e y => by
      have h := hle y e
      rwa [NatTrans.comp_app_apply, lift_id_const_app_one] at h)
  refine ⟨Subcomplex.lift h (range_le_fibre _ _ _ h₂), ?_⟩
  rw [family, ← MonoidalCategory.whiskerLeft_comp_assoc, Subcomplex.lift_ι, ← h₁,
    MonoidalClosed.uncurry_natural_left]

variable {a b : (sectionsAt q G t : SSet.{u}) _⦋0⦌}

/-- The cylinder of an edge of sections. -/
abbrev cylinder (e : Edge a b) : K ⊗ Δ[1] ⟶ E :=
  K ◁ yonedaEquiv.symm e.edge ≫ family q G t

/-- The cylinder starts at the source. -/
theorem ι₀_cylinder (e : Edge a b) : ι₀ ≫ cylinder e = value q G t a := by
  rw [SSet.ι₀, cylinder, lift_whiskerLeft_assoc, const_comp, yonedaEquiv_symm_app_vertex_zero,
    e.src_eq]

/-- The cylinder ends at the target. -/
theorem ι₁_cylinder (e : Edge a b) : ι₁ ≫ cylinder e = value q G t b := by
  rw [SSet.ι₁, cylinder, lift_whiskerLeft_assoc, const_comp, yonedaEquiv_symm_app_vertex_one,
    e.tgt_eq]

/-- The cylinder is vertical. -/
theorem cylinder_comp (e : Edge a b) : cylinder e ≫ q = fst _ _ ≫ base G t := by
  rw [cylinder, Category.assoc, family_comp, whiskerLeft_fst_assoc]

/-- The sections of the arrows that are the cylinder of `e`. -/
abbrev IsSectionOf (m : K ⟶ sectionArrows q (value q G t a) (value q G t b)) (e : Edge a b) :
    Prop :=
  m ≫ sectionArrows.proj q _ _ = 𝟙 K ∧ sectionArrows.arrow m = (β_ Δ[1] K).hom ≫ cylinder e

/-- The composite of an end of a cylinder with the symmetry. -/
theorem endIncl_braiding (i : Fin 2) (M : SSet.{u}) :
    endIncl i M ≫ (β_ Δ[1] M).hom = lift (𝟙 M) (SSet.const (stdSimplex.obj₀Equiv.symm i)) :=
  lift_braiding_hom _ _

/-- **Edges of sections are sections of arrows.** -/
theorem exists_section (e : Edge a b) : ∃ m, IsSectionOf m e := by
  obtain ⟨m, hm, hm'⟩ := sectionArrows.exists_lift (q := q) (a := value q G t a)
    (b := value q G t b) (𝟙 K) ((β_ Δ[1] K).hom ≫ cylinder e)
    (by rw [← Category.assoc, endIncl_braiding, Category.id_comp]; exact ι₀_cylinder e)
    (by rw [← Category.assoc, endIncl_braiding, Category.id_comp]; exact ι₁_cylinder e)
    (by rw [Category.assoc, cylinder_comp, braiding_hom_fst_assoc, Category.id_comp, value_comp])
  exact ⟨m, hm, hm'⟩

/-- **Sections of arrows are edges of sections.** -/
theorem exists_edge (m : K ⟶ sectionArrows q (value q G t a) (value q G t b))
    (hm : m ≫ sectionArrows.proj q _ _ = 𝟙 K) : ∃ e : Edge a b, IsSectionOf m e := by
  let l : K ⊗ Δ[1] ⟶ E := (β_ K Δ[1]).hom ≫ sectionArrows.arrow m
  have hl₀ : lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ l = value q G t a := by
    rw [← Category.assoc, lift_braiding_hom, sectionArrows.endIncl_zero_arrow, reassoc_of% hm]
  have hl₁ : lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ l = value q G t b := by
    rw [← Category.assoc, lift_braiding_hom, sectionArrows.endIncl_one_arrow, reassoc_of% hm]
  obtain ⟨h, hh⟩ := exists_lift (q := q) (G := G) (t := t) l
    (by rw [Category.assoc, sectionArrows.arrow_comp_proj, reassoc_of% hm, value_comp,
      braiding_hom_snd_assoc])
    (fun y e => by
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
      match i with
      | 0 => rw [hl₀]; exact isCoCartesianEdge_value a e
      | 1 => rw [hl₁]; exact isCoCartesianEdge_value b e)
  have hend : ∀ (i : Fin 2) (c : (sectionsAt q G t : SSet.{u}) _⦋0⦌),
      lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ l = value q G t c →
        h.app _ (stdSimplex.obj₀Equiv.symm i) = c := fun i c hc => by
    have e₀ : (SSet.const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1]) ≫ h = SSet.const c := by
      refine hom_ext ?_
      have hs : ∀ (X : SSet.{u}) (x : X _⦋0⦌), K ◁ (SSet.const x : Δ[0] ⟶ X) =
          fst K Δ[0] ≫ lift (𝟙 K) (SSet.const x) := fun X x =>
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [comp_const])
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hh, hs, hs, Category.assoc, hc,
        Category.assoc]
    rw [const_comp] at e₀
    simpa only [yonedaEquiv_const] using congrArg SSet.yonedaEquiv e₀
  let e : Edge a b := Edge.mk (SSet.yonedaEquiv h)
    (by rw [← yonedaEquiv_symm_app_vertex_zero, Equiv.symm_apply_apply]; exact hend 0 a hl₀)
    (by rw [← yonedaEquiv_symm_app_vertex_one, Equiv.symm_apply_apply]; exact hend 1 b hl₁)
  refine ⟨e, hm, ?_⟩
  simp only [e, cylinder, Edge.mk_edge, Equiv.symm_apply_apply, hh, l,
    SymmetricCategory.symmetry_assoc]

/-- An edge of sections is determined by its cylinder. -/
theorem edge_eq {h : Δ[1] ⟶ (sectionsAt q G t : SSet.{u})} (e : Edge a b)
    (he : K ◁ h ≫ family q G t = cylinder e) : SSet.yonedaEquiv h = e.edge := by
  rw [← SSet.yonedaEquiv.eq_symm_apply]
  exact hom_ext he

/-- The square variables, read as a point of `K` and a point of the square. -/
abbrev squareSwap (K : SSet.{u}) :
    K ⊗ (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) ⊗ (K ⊗ (Δ[1] : SSet.{u})) :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))

variable [Quasicategory (sectionsAt q G t : SSet.{u})]

/-- **Paths of sections of arrows give equal classes.** -/
theorem homMk_eq_of_homotopy {e e' : Edge a b}
    {m m' : K ⟶ sectionArrows q (value q G t a) (value q G t b)} (hm : IsSectionOf m e)
    (hm' : IsSectionOf m' e') (H : K ⊗ Δ[1] ⟶ sectionArrows q (value q G t a) (value q G t b))
    (hH : H ≫ sectionArrows.proj q _ _ = fst _ _) (h₀ : ι₀ ≫ H = m) (h₁ : ι₁ ≫ H = m') :
    Truncated.HomotopyCategory.homMk e.toTruncated =
      Truncated.HomotopyCategory.homMk e'.toTruncated := by
  let l : K ⊗ (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ E := squareSwap K ≫ sectionArrows.arrow H
  have hside : ∀ (i : Fin 2) {n : K ⟶ sectionArrows q (value q G t a) (value q G t b)}
      {d : Edge a b}, IsSectionOf n d →
      lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H = n →
      K ◁ lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ l = cylinder d := by
    intro i n d hd hn
    rw [← (cancel_epi (β_ Δ[1] K).hom), ← hd.2, ← hn, sectionArrows.arrow_comp]
    simp only [l, ← Category.assoc]
    refine congrArg (· ≫ sectionArrows.arrow H) ?_
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · apply CartesianMonoidalCategory.hom_ext <;> simp [comp_const]
  have hl₀ : K ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ l =
      fst _ _ ≫ value q G t a := by
    have h : K ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ squareSwap K =
        endIncl 0 (K ⊗ Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [comp_const]
      · apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, h, sectionArrows.endIncl_zero_arrow, reassoc_of% hH]
  have hl₁ : K ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ l =
      fst _ _ ≫ value q G t b := by
    have h : K ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ squareSwap K =
        endIncl 1 (K ⊗ Δ[1]) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [comp_const]
      · apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, h, sectionArrows.endIncl_one_arrow, reassoc_of% hH]
  obtain ⟨φ, hφ⟩ := exists_lift (q := q) (G := G) (t := t) l
    (by
      rw [Category.assoc, sectionArrows.arrow_comp_proj, reassoc_of% hH, value_comp,
        ← Category.assoc, lift_snd, lift_fst_assoc])
    (fun y e₁ => by
      obtain ⟨i, j, rfl⟩ : ∃ i j, y = ((stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j) :
          (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :=
        ⟨stdSimplex.obj₀Equiv y.1, stdSimplex.obj₀Equiv y.2,
          Prod.ext (stdSimplex.obj₀Equiv.symm_apply_apply _).symm
            (stdSimplex.obj₀Equiv.symm_apply_apply _).symm⟩
      have hc : (SSet.const ((stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j) :
          (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌) : K ⟶ Δ[1] ⊗ Δ[1]) =
          SSet.const (stdSimplex.obj₀Equiv.symm j) ≫
            lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) := rfl
      have hs : lift (𝟙 K) (SSet.const ((stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j) :
          (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌)) ≫ l =
          lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫
            K ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1]) ≫ l := by
        rw [hc, ← Category.assoc _ (K ◁ _), lift_whiskerLeft]
      rw [hs]
      match i with
      | 0 => rw [hl₀, lift_fst_assoc, Category.id_comp]; exact isCoCartesianEdge_value a e₁
      | 1 => rw [hl₁, lift_fst_assoc, Category.id_comp]; exact isCoCartesianEdge_value b e₁)
  have hedge : ∀ (θ : Δ[1] ⟶ Δ[1] ⊗ Δ[1]) (d : Edge a b), K ◁ θ ≫ l = cylinder d →
      φ.app _ (SSet.yonedaEquiv θ) = d.edge := fun θ d hd => by
    rw [← SSet.yonedaEquiv_comp]
    exact edge_eq d (by rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hφ, hd])
  have hconst : ∀ (θ : Δ[1] ⟶ Δ[1] ⊗ Δ[1]) (c : (sectionsAt q G t : SSet.{u}) _⦋0⦌),
      K ◁ θ ≫ l = fst _ _ ≫ value q G t c →
        φ.app _ (SSet.yonedaEquiv θ) = (Edge.id c).edge := fun θ c hc => by
    rw [← SSet.yonedaEquiv_comp]
    refine Eq.trans (congrArg SSet.yonedaEquiv (?_ : θ ≫ φ = SSet.const c)) ?_
    · refine hom_ext ?_
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hφ, hc, value, ← Category.assoc]
      congr 1
    · exact const_app_edge c (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
  let p : SSet.Edge (X := (Δ[1] : SSet.{u})) ((Δ[1] : SSet.{u}).δ 1 (SSet.yonedaEquiv (𝟙 _)))
      ((Δ[1] : SSet.{u}).δ 0 (SSet.yonedaEquiv (𝟙 _))) :=
    SSet.Edge.mk (SSet.yonedaEquiv (𝟙 _)) rfl rfl
  have htop : φ.app _ (LocalizationExistence.pairEdge p
      (Edge.id ((Δ[1] : SSet.{u}).δ 1 (SSet.yonedaEquiv (𝟙 _))))).edge = e.edge :=
    (congrArg (φ.app _) (show (LocalizationExistence.pairEdge p (Edge.id _)).edge =
        SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 0))) from
      Prod.ext rfl (stdSimplex.objEquiv.injective (by ext (i : Fin 2); fin_cases i <;> rfl)))).trans
      (hedge _ e (hside 0 hm h₀))
  have hright : φ.app _ (LocalizationExistence.pairEdge
      (Edge.id ((Δ[1] : SSet.{u}).δ 0 (SSet.yonedaEquiv (𝟙 _)))) p).edge = (Edge.id b).edge :=
    (congrArg (φ.app _) (show (LocalizationExistence.pairEdge (Edge.id _) p).edge =
        SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1])) from
      Prod.ext (stdSimplex.objEquiv.injective (by ext (i : Fin 2); fin_cases i <;> rfl)) rfl)).trans
      (hconst _ b hl₁)
  have hleft : φ.app _ (LocalizationExistence.pairEdge
      (Edge.id ((Δ[1] : SSet.{u}).δ 1 (SSet.yonedaEquiv (𝟙 _)))) p).edge = (Edge.id a).edge :=
    (congrArg (φ.app _) (show (LocalizationExistence.pairEdge (Edge.id _) p).edge =
        SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1])) from
      Prod.ext (stdSimplex.objEquiv.injective (by ext (i : Fin 2); fin_cases i <;> rfl)) rfl)).trans
      (hconst _ a hl₀)
  have hbot : φ.app _ (LocalizationExistence.pairEdge p
      (Edge.id ((Δ[1] : SSet.{u}).δ 0 (SSet.yonedaEquiv (𝟙 _))))).edge = e'.edge :=
    (congrArg (φ.app _) (show (LocalizationExistence.pairEdge p (Edge.id _)).edge =
        SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1))) from
      Prod.ext rfl (stdSimplex.objEquiv.injective (by ext (i : Fin 2); fin_cases i <;> rfl)))).trans
      (hedge _ e' (hside 1 hm' h₁))
  have key := HoCat.square_congr (a' := e) (b' := Edge.id b) (c' := Edge.id a) (d' := e')
    (LocalizationExistence.homMk_square φ p p) htop hright hleft hbot
  have hb : Truncated.HomotopyCategory.homMk (Edge.id b).toTruncated = 𝟙 _ :=
    Truncated.HomotopyCategory.homMk_id _
  have ha : Truncated.HomotopyCategory.homMk (Edge.id a).toTruncated = 𝟙 _ :=
    Truncated.HomotopyCategory.homMk_id _
  rw [hb, ha] at key
  exact (Category.comp_id _).symm.trans (key.trans (Category.id_comp _))

/-- **Equal classes give paths of sections of arrows.** -/
theorem exists_homotopy {e e' : Edge a b}
    {m m' : K ⟶ sectionArrows q (value q G t a) (value q G t b)} (hm : IsSectionOf m e)
    (hm' : IsSectionOf m' e')
    (h : Truncated.HomotopyCategory.homMk e.toTruncated =
      Truncated.HomotopyCategory.homMk e'.toTruncated) :
    ∃ H : K ⊗ Δ[1] ⟶ sectionArrows q (value q G t a) (value q G t b),
      H ≫ sectionArrows.proj q _ _ = fst _ _ ∧ ι₀ ≫ H = m ∧ ι₁ ≫ H = m' := by
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff e (Edge.id b) e').2
    (by
      rw [h]
      exact (congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.comp_id _))
  let D : K ⊗ Δ[2] ⟶ E := K ◁ SSet.yonedaEquiv.symm s.simplex ≫ family q G t
  let θ : (Δ[1] : SSet.{u}) ⊗ (K ⊗ (Δ[1] : SSet.{u})) ⟶ K ⊗ Δ[2] :=
    lift (snd _ _ ≫ fst _ _) (lift (snd _ _ ≫ snd _ _) (fst _ _) ≫ squareToTriangle)
  have hface : ∀ (i : Fin 3) (d : (sectionsAt q G t : SSet.{u}) _⦋1⦌),
      (sectionsAt q G t : SSet.{u}).δ i s.simplex = d →
      K ◁ stdSimplex.δ i ≫ D = K ◁ SSet.yonedaEquiv.symm d ≫ family q G t := by
    intro i d hd
    simp only [D]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, SSet.δ_comp_yonedaEquiv_symm, hd]
  have c₀ : lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ squareToTriangle =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    refine SSet.yonedaEquiv.injective (stdSimplex.objEquiv.injective ?_)
    ext (i : Fin 2); fin_cases i <;> rfl
  have c₁ : lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ squareToTriangle =
      stdSimplex.δ 0 := by
    refine SSet.yonedaEquiv.injective (stdSimplex.objEquiv.injective ?_)
    ext (i : Fin 2); fin_cases i <;> rfl
  have c₂ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ squareToTriangle =
      stdSimplex.δ 2 := by
    refine SSet.yonedaEquiv.injective (stdSimplex.objEquiv.injective ?_)
    ext (i : Fin 2); fin_cases i <;> rfl
  have c₃ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ squareToTriangle =
      stdSimplex.δ 1 := by
    refine SSet.yonedaEquiv.injective (stdSimplex.objEquiv.injective ?_)
    ext (i : Fin 2); fin_cases i <;> rfl
  have hvert : lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ D = value q G t a := by
    refine Eq.trans ?_ ((congrArg (ι₀ ≫ ·) (hface 2 _ s.d₂)).trans (ι₀_cylinder e))
    simp only [← Category.assoc]
    congr 1
  have hid : K ◁ stdSimplex.δ 0 ≫ D = fst _ _ ≫ value q G t b := by
    rw [hface 0 _ s.d₀]
    have he : (SSet.yonedaEquiv.symm (Edge.id b).edge : Δ[1] ⟶ _) = SSet.const b :=
      SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
        (const_app_edge b (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).symm)
    rw [he, value, ← Category.assoc (fst K Δ[1])]
    congr 1
  obtain ⟨H, hH, hHa⟩ := sectionArrows.exists_lift (q := q) (a := value q G t a)
    (b := value q G t b) (fst K Δ[1]) (θ ≫ D)
    (by
      refine Eq.trans ?_ (congrArg (fst K Δ[1] ≫ ·) hvert)
      simp only [← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp [θ]
      · have := congrArg (snd K Δ[1] ≫ ·) c₀
        simp only [← Category.assoc, comp_lift, Category.comp_id, comp_const] at this
        refine Eq.trans ?_ (this.trans ?_)
        · simp only [θ, endIncl, Category.assoc, lift_snd, comp_lift_assoc, lift_fst,
            lift_snd_assoc, Category.id_comp]
        · simp [comp_const])
    (by
      rw [← hid, ← Category.assoc]
      refine congrArg (· ≫ D) ?_
      apply CartesianMonoidalCategory.hom_ext
      · simp [θ]
      · have := congrArg (snd K Δ[1] ≫ ·) c₁
        simp only [← Category.assoc, comp_lift, Category.comp_id, comp_const] at this
        refine Eq.trans ?_ (this.trans ?_)
        · simp only [θ, endIncl, Category.assoc, lift_snd, comp_lift_assoc, lift_fst,
            lift_snd_assoc, Category.id_comp]
        · simp)
    (by
      rw [Category.assoc, Category.assoc, family_comp, whiskerLeft_fst_assoc, value_comp]
      simp [θ])
  have hend : ∀ (i : Fin 2) (j : Fin 3),
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1]) ≫ squareToTriangle =
        stdSimplex.δ j →
      Δ[1] ◁ lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ θ =
        (β_ Δ[1] K).hom ≫ K ◁ stdSimplex.δ j := fun i j hij => by
    apply CartesianMonoidalCategory.hom_ext
    · simp [θ]
    · have := congrArg (fst (Δ[1] : SSet.{u}) K ≫ ·) hij
      simp only [← Category.assoc, comp_lift, Category.comp_id, comp_const] at this
      simp only [θ, Category.assoc, lift_snd, comp_lift_assoc, whiskerLeft_fst, whiskerLeft_snd_assoc,
        lift_snd, comp_const, braiding_hom_snd_assoc, whiskerLeft_snd]
      simpa [comp_const] using this
  refine ⟨H, hH, ?_, ?_⟩
  · refine sectionArrows.hom_ext (by rw [Category.assoc, hH, hm.1, ι₀_fst]) ?_
    rw [hm.2, sectionArrows.arrow_comp, hHa, cylinder, ← hface 2 _ s.d₂]
    exact (reassoc_of% hend 0 2 c₂) D
  · refine sectionArrows.hom_ext (by rw [Category.assoc, hH, hm'.1, ι₁_fst]) ?_
    rw [hm'.2, sectionArrows.arrow_comp, hHa, cylinder, ← hface 1 _ s.d₁]
    exact (reassoc_of% hend 1 1 c₃) D

end sectionsAt

end InfinityCat
