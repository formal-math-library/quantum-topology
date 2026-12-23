import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.FibreClasses
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ArrowsFromSection
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.MapsOver
import Canon.Lemmas.InfinityCat.VerticalPrecompositionFibre

/-!
# Homotopy classes of families of vertical arrows between two points

Arrows between values of sections at a vertex are arrows between two points, so that families of
arrows at corresponding vertices of different bases become comparable.  Over a quasicategory the
arrows between two points of an inner fibration form a Kan complex, composition is well defined
and associative on homotopy classes, and composition with an invertible arrow on either side is a
weak equivalence.

## Main definitions and results

* `InfinityCat.sectionArrows.reindex`, `InfinityCat.sectionArrows.atPoint`: moving families of
  arrows with the same cylinder to other bases, and to the point.
* `InfinityCat.sectionArrows.pointArrows`: maps over the base out of a vertex are the arrows there.
* `InfinityCat.sectionArrows.compClass`, `InfinityCat.sectionArrows.compClass_mk`,
  `InfinityCat.sectionArrows.compClass_assoc`: composition of classes.
* `InfinityCat.sectionArrows.preMap`, `InfinityCat.sectionArrows.postMap`, with
  `InfinityCat.sectionArrows.isWeakEquivalence_postMap` and
  `InfinityCat.sectionArrows.isWeakEquivalence_preMap`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat.sectionArrows

variable {E S Z Z' Z'' L L' : SSet.{u}} {q : E ⟶ S}

/-! ### Moving families of arrows to other bases -/

section Reindex

variable {a b c : Z ⟶ E} {a' b' c' : Z' ⟶ E}

/-- A family of arrows between values of other sections that agree at its points. -/
def reindex (m : L ⟶ sectionArrows q a b) (x : L ⟶ Z') (h₀ : x ≫ a' = m ≫ proj q a b ≫ a)
    (h₁ : x ≫ b' = m ≫ proj q a b ≫ b) : L ⟶ sectionArrows q a' b' :=
  (exists_lift_cylinder x (cylinder m) (by rw [ι₀_cylinder, h₀]) (by rw [ι₁_cylinder, h₁])
    (by rw [cylinder_comp_proj, reassoc_of% h₀])).choose

variable (m : L ⟶ sectionArrows q a b) (x : L ⟶ Z') (h₀ : x ≫ a' = m ≫ proj q a b ≫ a)
  (h₁ : x ≫ b' = m ≫ proj q a b ≫ b)

/-- The points of the moved family. -/
theorem reindex_proj : reindex m x h₀ h₁ ≫ proj q a' b' = x :=
  (exists_lift_cylinder x (cylinder m) (by rw [ι₀_cylinder, h₀]) (by rw [ι₁_cylinder, h₁])
    (by rw [cylinder_comp_proj, reassoc_of% h₀])).choose_spec.1

/-- The moved family has the same cylinder. -/
theorem cylinder_reindex : cylinder (reindex m x h₀ h₁) = cylinder m :=
  (exists_lift_cylinder x (cylinder m) (by rw [ι₀_cylinder, h₀]) (by rw [ι₁_cylinder, h₁])
    (by rw [cylinder_comp_proj, reassoc_of% h₀])).choose_spec.2

/-- The moved family is the only one with the same cylinder at the given points. -/
theorem eq_reindex {m' : L ⟶ sectionArrows q a' b'} (hp : m' ≫ proj q a' b' = x)
    (hc : cylinder m' = cylinder m) : m' = reindex m x h₀ h₁ :=
  hom_ext_cylinder (hp.trans (reindex_proj m x h₀ h₁).symm)
    (hc.trans (cylinder_reindex m x h₀ h₁).symm)

/-- Moving commutes with restriction. -/
theorem comp_reindex (v : L' ⟶ L) :
    v ≫ reindex m x h₀ h₁ = reindex (v ≫ m) (v ≫ x) (by simp only [Category.assoc, h₀])
      (by simp only [Category.assoc, h₁]) :=
  eq_reindex _ _ _ _ (by rw [Category.assoc, reindex_proj])
    (by rw [cylinder_comp, cylinder_reindex, cylinder_comp])

/-- Composites stay composites. -/
theorem IsComposite.reindex {m : L ⟶ sectionArrows q a b} {m' : L ⟶ sectionArrows q b c}
    {r : L ⟶ sectionArrows q a c} (h : IsComposite m m' r) (x : L ⟶ Z')
    (ha : x ≫ a' = m ≫ proj q a b ≫ a) (hb : x ≫ b' = m ≫ proj q a b ≫ b)
    (hc : x ≫ c' = m ≫ proj q a b ≫ c) :
    IsComposite (sectionArrows.reindex m x ha hb)
      (sectionArrows.reindex m' x (hb.trans ((reassoc_of% h.proj_snd) b).symm)
        (hc.trans ((reassoc_of% h.proj_snd) c).symm))
      (sectionArrows.reindex r x (ha.trans ((reassoc_of% h.proj_comp) a).symm)
        (hc.trans ((reassoc_of% h.proj_comp) c).symm)) := by
  obtain ⟨P, hPq, hP₂, hP₀, hP₁⟩ := h.exists_prism
  exact ⟨(reindex_proj _ _ _ _).trans (reindex_proj _ _ _ _).symm,
    (reindex_proj _ _ _ _).trans (reindex_proj _ _ _ _).symm, P,
    by rw [hPq, reassoc_of% reindex_proj, reassoc_of% ha],
    by rw [cylinder_reindex, hP₂], by rw [cylinder_reindex, hP₀],
    by rw [cylinder_reindex, hP₁]⟩

end Reindex

/-! ### Arrows at a vertex as arrows between two points -/

/-- The map to the point. -/
abbrev toPt (L : SSet.{u}) : L ⟶ Δ[0] :=
  SSet.stdSimplex.isTerminalObj₀.from L

/-- Families of arrows between two points are determined by their cylinders. -/
theorem hom_ext_point {A B : Δ[0] ⟶ E} {m m' : L ⟶ sectionArrows q A B}
    (h : cylinder m = cylinder m') : m = m' :=
  hom_ext_cylinder (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) h

section AtPoint

variable {a b c : Z ⟶ E} {A B C : Δ[0] ⟶ E} {w : Δ[0] ⟶ Z}

/-- A family of arrows at one vertex, as arrows between two points. -/
def atPoint (m : L ⟶ sectionArrows q a b) (hm : m ≫ proj q a b = toPt L ≫ w) (hA : w ≫ a = A)
    (hB : w ≫ b = B) : L ⟶ sectionArrows q A B :=
  reindex m (toPt L) (by rw [reassoc_of% hm, hA]) (by rw [reassoc_of% hm, hB])

variable {m : L ⟶ sectionArrows q a b} (hm : m ≫ proj q a b = toPt L ≫ w) (hA : w ≫ a = A)
  (hB : w ≫ b = B)

/-- The cylinder does not change. -/
theorem cylinder_atPoint : cylinder (atPoint m hm hA hB) = cylinder m :=
  cylinder_reindex _ _ _ _

/-- Restriction commutes with passing to the point. -/
theorem comp_atPoint (v : L' ⟶ L) :
    v ≫ atPoint m hm hA hB = atPoint (v ≫ m) (by
      rw [Category.assoc, hm, ← Category.assoc,
        SSet.stdSimplex.isTerminalObj₀.hom_ext (v ≫ toPt L) (toPt L')]) hA hB :=
  hom_ext_point (by rw [cylinder_comp, cylinder_atPoint, cylinder_atPoint, cylinder_comp])

/-- Composites stay composites at the point. -/
theorem IsComposite.atPoint {m' : L ⟶ sectionArrows q b c} {r : L ⟶ sectionArrows q a c}
    (h : IsComposite m m' r) (hC : w ≫ c = C) :
    IsComposite (sectionArrows.atPoint m hm hA hB)
      (sectionArrows.atPoint m' (h.proj_snd.trans hm) hB hC)
      (sectionArrows.atPoint r (h.proj_comp.trans hm) hA hC) :=
  h.reindex _ (by rw [reassoc_of% hm, hA]) (by rw [reassoc_of% hm, hB])
    (by rw [reassoc_of% hm, hC])

/-- A section at a vertex, as an arrow between two points. -/
abbrev sectionAt (η : Z ⟶ sectionArrows q a b) (hη : η ≫ proj q a b = 𝟙 Z) (w : Δ[0] ⟶ Z)
    (hA : w ≫ a = A) (hB : w ≫ b = B) : Δ[0] ⟶ sectionArrows q A B :=
  sectionArrows.atPoint (w ≫ η) (by
    rw [Category.assoc, hη, SSet.stdSimplex.isTerminalObj₀.hom_ext (toPt Δ[0]) (𝟙 _),
      Category.id_comp, Category.comp_id]) hA hB

omit hm in
/-- The cylinder of a section at a vertex. -/
theorem cylinder_sectionAt (η : Z ⟶ sectionArrows q a b) (hη : η ≫ proj q a b = 𝟙 Z) :
    cylinder (sectionAt η hη w hA hB) = w ▷ Δ[1] ≫ cylinder η :=
  (cylinder_atPoint _ _ _).trans (cylinder_comp w η)

variable (w) in
/-- A map over the base out of a vertex, as a family of arrows there. -/
def pointArrows (a b : Z ⟶ E) {A B : Δ[0] ⟶ E} (hA : w ≫ a = A) (hB : w ≫ b = B) :
    mapOver w (proj q a b) ⟶ sectionArrows q A B :=
  sectionArrows.atPoint (lift (toPt _) (𝟙 _) ≫ mapOver.ev w (proj q a b))
    (by rw [Category.assoc, mapOver.ev_comp, lift_fst_assoc]) hA hB

/-- Maps over the base out of a vertex are the arrows there. -/
theorem isIso_pointArrows : IsIso (pointArrows (q := q) w a b hA hB) := by
  let m : sectionArrows q A B ⟶ sectionArrows q a b :=
    reindex (𝟙 _) (toPt _ ≫ w)
      (by rw [Category.assoc, hA, Category.id_comp,
        SSet.stdSimplex.isTerminalObj₀.hom_ext (proj q A B) (toPt _)])
      (by rw [Category.assoc, hB, Category.id_comp,
        SSet.stdSimplex.isTerminalObj₀.hom_ext (proj q A B) (toPt _)])
  have hm' : (snd Δ[0] (sectionArrows q A B) ≫ m) ≫ proj q a b = fst _ _ ≫ w := by
    rw [Category.assoc, reindex_proj, ← Category.assoc,
      SSet.stdSimplex.isTerminalObj₀.hom_ext (snd Δ[0] (sectionArrows q A B) ≫ toPt _) (fst _ _)]
  let g := mapOver.curry w (proj q a b) (snd _ _ ≫ m) hm'
  have hg : g ≫ lift (toPt _) (𝟙 _) ≫ mapOver.ev w (proj q a b) = m := by
    have h : g ≫ lift (toPt _) (𝟙 _) = lift (toPt _) (𝟙 _) ≫ Δ[0] ◁ g :=
      CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
    rw [reassoc_of% h, mapOver.whiskerLeft_curry_ev, lift_snd_assoc, Category.id_comp]
  have hev : pointArrows w a b hA hB ≫ m =
      lift (toPt _) (𝟙 _) ≫ mapOver.ev w (proj q a b) := by
    refine hom_ext_cylinder ?_ ?_
    · rw [Category.assoc, reindex_proj, Category.assoc, mapOver.ev_comp, lift_fst_assoc,
        ← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext
          (pointArrows w a b hA hB ≫ toPt _) (toPt _)]
    · rw [cylinder_comp, cylinder_reindex, ← cylinder_comp, Category.comp_id, pointArrows,
        cylinder_atPoint]
  refine ⟨g, ?_, ?_⟩
  · apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      whiskerLeft_snd_assoc, MonoidalCategory.whiskerLeft_id, Category.id_comp, hev,
      ← Category.assoc]
    refine (congrArg (· ≫ mapOver.ev w (proj q a b)) ?_).trans (Category.id_comp _)
    exact CartesianMonoidalCategory.hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (by simp)
  · refine (comp_atPoint _ _ _ g).trans (hom_ext_point ?_)
    rw [cylinder_atPoint, hg, cylinder_reindex]

omit hm hA hB in
/-- Families of arrows at a vertex with one class there have one class between points. -/
theorem mk_atPoint_of_fibreClass {v : Z _⦋0⦌} {m m' : L ⟶ sectionArrows q a b}
    {hm : m ≫ proj q a b = SSet.const v} {hm' : m' ≫ proj q a b = SSet.const v}
    (hA : (SSet.const v : Δ[0] ⟶ Z) ≫ a = A) (hB : (SSet.const v : Δ[0] ⟶ Z) ≫ b = B)
    (h : fibreClass m hm = fibreClass m' hm') :
    HigherCat.HomotopyClass.mk (atPoint m (hm.trans (SSet.comp_const _ _).symm) hA hB) =
      HigherCat.HomotopyClass.mk (atPoint m' (hm'.trans (SSet.comp_const _ _).symm) hA hB) := by
  let G := atPoint (pullback.fst (proj q a b) (SSet.const v : Δ[0] ⟶ Z))
    (pullback.condition.trans (congrArg (· ≫ _) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)))
    hA hB
  have key : ∀ (n : L ⟶ sectionArrows q a b) (hn : n ≫ proj q a b = SSet.const v),
      fibreLift n hn ≫ G = atPoint n (hn.trans (SSet.comp_const _ _).symm) hA hB := fun n hn => by
    refine (comp_atPoint _ _ _ _).trans (hom_ext_point ?_)
    rw [cylinder_atPoint, cylinder_atPoint, fibreLift_fst]
  rw [← key m hm, ← key m' hm']
  exact HigherCat.HomotopyClass.mk_comp_congr_left h G

omit hm hA hB in
/-- Families of arrows at a vertex with one class between points have one class there. -/
theorem fibreClass_of_mk_atPoint {v : Z _⦋0⦌} {m m' : L ⟶ sectionArrows q a b}
    (hm : m ≫ proj q a b = SSet.const v) (hm' : m' ≫ proj q a b = SSet.const v)
    (hA : (SSet.const v : Δ[0] ⟶ Z) ≫ a = A) (hB : (SSet.const v : Δ[0] ⟶ Z) ≫ b = B)
    (h : HigherCat.HomotopyClass.mk (atPoint m (hm.trans (SSet.comp_const _ _).symm) hA hB) =
      HigherCat.HomotopyClass.mk (atPoint m' (hm'.trans (SSet.comp_const _ _).symm) hA hB)) :
    fibreClass m hm = fibreClass m' hm' := by
  let G : sectionArrows q A B ⟶ pullback (proj q a b) (SSet.const v : Δ[0] ⟶ Z) :=
    pullback.lift (reindex (𝟙 _) (toPt _ ≫ SSet.const v)
      (by rw [Category.assoc, hA, Category.id_comp,
        SSet.stdSimplex.isTerminalObj₀.hom_ext (proj q A B) (toPt _)])
      (by rw [Category.assoc, hB, Category.id_comp,
        SSet.stdSimplex.isTerminalObj₀.hom_ext (proj q A B) (toPt _)])) (toPt _)
      (reindex_proj _ _ _ _)
  have key : ∀ (n : L ⟶ sectionArrows q a b) (hn : n ≫ proj q a b = SSet.const v),
      atPoint n (hn.trans (SSet.comp_const _ _).symm) hA hB ≫ G = fibreLift n hn := fun n hn => by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullback.lift_fst, fibreLift_fst]
    refine hom_ext_cylinder ?_ ?_
    · rw [Category.assoc, reindex_proj, ← Category.assoc, SSet.comp_const, hn]
    · rw [cylinder_comp, cylinder_reindex, ← cylinder_comp, Category.comp_id, cylinder_atPoint]
  show HigherCat.HomotopyClass.mk _ = HigherCat.HomotopyClass.mk _
  rw [← key m hm, ← key m' hm']
  exact HigherCat.HomotopyClass.mk_comp_congr_left h G

end AtPoint

/-! ### Classes -/

section Classes

variable [Quasicategory S] [InnerFibration q] {A B C D : Δ[0] ⟶ E}

/-- The arrows between two points over one point form a Kan complex. -/
theorem kanComplex_point (hab : A ≫ q = B ≫ q) : KanComplex (sectionArrows q A B) := by
  have h : SSet.leftFibrations (proj q A B) := leftFibrations_proj_of_source hab fun e => by
    have he : e = (Δ[0] : SSet.{u}).σ 0 ((Δ[0] : SSet.{u}).δ 1 e) :=
      ULift.ext _ _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ =>
        Subsingleton.elim (α := Fin 1) _ _)))
    rw [he]
    exact (SSet.σ_naturality_apply A 0 _).symm ▸ isCoCartesianEdge_σ inferInstance _
  have : KanComplex (Δ[0] : SSet.{u}) :=
    (HomotopicalAlgebra.isFibrant_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2 inferInstance
  have := h.fibration_of_kanComplex
  exact (HomotopicalAlgebra.isFibrant_iff_of_isTerminal (proj q A B)
    stdSimplex.isTerminalObj₀).2 inferInstance

omit [Quasicategory S] [InnerFibration q] in
/-- A homotopy with the interval first identifies classes. -/
theorem mk_eq_of_endIncl {W : SSet.{u}} {f g : L ⟶ W} (H : Δ[1] ⊗ L ⟶ W)
    (h₀ : endIncl 0 L ≫ H = f) (h₁ : endIncl 1 L ≫ H = g) :
    HigherCat.HomotopyClass.mk f = HigherCat.HomotopyClass.mk g :=
  HigherCat.HomotopyClass.mk_eq_of_homotopy (homotopyOfCylinder ((β_ L Δ[1]).hom ≫ H)
    (by rw [SSet.ι₀, ← Category.assoc, lift_braiding_hom]; exact h₀)
    (by rw [SSet.ι₁, ← Category.assoc, lift_braiding_hom]; exact h₁))

/-- **Composites only depend on the classes of the factors.** -/
theorem mk_eq_of_isComposite (hab : A ≫ q = B ≫ q) (hbc : B ≫ q = C ≫ q)
    {m₀ m₁ : L ⟶ sectionArrows q A B} {n₀ n₁ : L ⟶ sectionArrows q B C}
    {r₀ r₁ : L ⟶ sectionArrows q A C}
    (hm : HigherCat.HomotopyClass.mk m₀ = HigherCat.HomotopyClass.mk m₁)
    (hn : HigherCat.HomotopyClass.mk n₀ = HigherCat.HomotopyClass.mk n₁)
    (h₀ : IsComposite m₀ n₀ r₀) (h₁ : IsComposite m₁ n₁ r₁) :
    HigherCat.HomotopyClass.mk r₀ = HigherCat.HomotopyClass.mk r₁ := by
  have := kanComplex_point hab
  have := kanComplex_point hbc
  obtain ⟨M⟩ := HigherCat.nonempty_homotopy_of_mk_eq hm
  obtain ⟨N⟩ := HigherCat.nonempty_homotopy_of_mk_eq hn
  obtain ⟨R, -, hR⟩ := IsComposite.exists_homotopy hab
    (M := (β_ Δ[1] L).hom ≫ M.h) (M' := (β_ Δ[1] L).hom ≫ N.h)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (r := ![r₀, r₁]) fun i => by
      match i with
      | 0 =>
        rw [← Category.assoc, lift_braiding_hom, ← Category.assoc (endIncl 0 L), lift_braiding_hom,
          ← SSet.ι₀, M.h₀, N.h₀]
        exact h₀
      | 1 =>
        rw [← Category.assoc, lift_braiding_hom, ← Category.assoc (endIncl 1 L), lift_braiding_hom,
          ← SSet.ι₁, M.h₁, N.h₁]
        exact h₁
  exact mk_eq_of_endIncl R (hR 0) (hR 1)

/-- Composition of classes of families of arrows between points. -/
def compClass (hab : A ≫ q = B ≫ q) (f : HigherCat.HomotopyClass L (sectionArrows q A B))
    (g : HigherCat.HomotopyClass L (sectionArrows q B C)) :
    HigherCat.HomotopyClass L (sectionArrows q A C) :=
  HigherCat.HomotopyClass.mk (exists_isComposite hab (Quot.out f) (Quot.out g)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).choose

/-- **The class of a composite.** -/
theorem compClass_mk (hab : A ≫ q = B ≫ q) (hbc : B ≫ q = C ≫ q)
    {m : L ⟶ sectionArrows q A B} {n : L ⟶ sectionArrows q B C} {r : L ⟶ sectionArrows q A C}
    (h : IsComposite m n r) :
    compClass hab (HigherCat.HomotopyClass.mk m) (HigherCat.HomotopyClass.mk n) =
      HigherCat.HomotopyClass.mk r :=
  mk_eq_of_isComposite hab hbc (Quot.out_eq _) (Quot.out_eq _)
    (exists_isComposite hab _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).choose_spec h

/-- **Composition of classes is associative.** -/
theorem compClass_assoc (hab : A ≫ q = B ≫ q) (hbc : B ≫ q = C ≫ q) (hcd : C ≫ q = D ≫ q)
    (f : HigherCat.HomotopyClass L (sectionArrows q A B))
    (g : HigherCat.HomotopyClass L (sectionArrows q B C))
    (h : HigherCat.HomotopyClass L (sectionArrows q C D)) :
    compClass (hab.trans hbc) (compClass hab f g) h = compClass hab f (compClass hbc g h) := by
  obtain ⟨m, rfl⟩ := HigherCat.HomotopyClass.mk_surjective f
  obtain ⟨n, rfl⟩ := HigherCat.HomotopyClass.mk_surjective g
  obtain ⟨l, rfl⟩ := HigherCat.HomotopyClass.mk_surjective h
  obtain ⟨mn, h₁₂⟩ := exists_isComposite hab m n (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  obtain ⟨nl, h₂₃⟩ := exists_isComposite hbc n l (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  obtain ⟨r, hr⟩ := exists_isComposite hab m nl (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [compClass_mk hab hbc h₁₂, compClass_mk hbc hcd h₂₃, compClass_mk hab (hbc.trans hcd) hr,
    compClass_mk (hab.trans hbc) hcd (h₁₂.assoc hab h₂₃ hr)]

/-- Composition of classes is natural in the parameters. -/
theorem precomp_compClass (hab : A ≫ q = B ≫ q) (hbc : B ≫ q = C ≫ q) (v : L' ⟶ L)
    (f : HigherCat.HomotopyClass L (sectionArrows q A B))
    (g : HigherCat.HomotopyClass L (sectionArrows q B C)) :
    HigherCat.HomotopyClass.precomp v _ (compClass hab f g) =
      compClass hab (HigherCat.HomotopyClass.precomp v _ f)
        (HigherCat.HomotopyClass.precomp v _ g) := by
  obtain ⟨m, rfl⟩ := HigherCat.HomotopyClass.mk_surjective f
  obtain ⟨n, rfl⟩ := HigherCat.HomotopyClass.mk_surjective g
  obtain ⟨r, hr⟩ := exists_isComposite hab m n (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  simp only [HigherCat.HomotopyClass.precomp_mk, compClass_mk hab hbc hr,
    compClass_mk hab hbc (hr.comp v)]

/-- The class of a constant family. -/
abbrev constClass (L : SSet.{u}) (e : Δ[0] ⟶ sectionArrows q A B) :
    HigherCat.HomotopyClass L (sectionArrows q A B) :=
  HigherCat.HomotopyClass.mk (toPt L ≫ e)

/-- Precomposition with an arrow. -/
def preMap (hab : A ≫ q = B ≫ q) (e : Δ[0] ⟶ sectionArrows q A B) (C : Δ[0] ⟶ E) :
    sectionArrows q B C ⟶ sectionArrows q A C :=
  (exists_isComposite hab (toPt _ ≫ e) (𝟙 (sectionArrows q B C))
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).choose

/-- Postcomposition with an arrow. -/
def postMap (hab : A ≫ q = B ≫ q) (e : Δ[0] ⟶ sectionArrows q B C) :
    sectionArrows q A B ⟶ sectionArrows q A C :=
  (exists_isComposite hab (𝟙 (sectionArrows q A B)) (toPt _ ≫ e)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).choose

/-- Precomposition gives composites with the constant class. -/
theorem compClass_constClass_left (hab : A ≫ q = B ≫ q) (hbc : B ≫ q = C ≫ q)
    (e : Δ[0] ⟶ sectionArrows q A B) (m : L ⟶ sectionArrows q B C) :
    compClass hab (constClass L e) (HigherCat.HomotopyClass.mk m) =
      HigherCat.HomotopyClass.mk (m ≫ preMap hab e C) := by
  refine compClass_mk hab hbc ?_
  have h := ((exists_isComposite hab (toPt _ ≫ e) (𝟙 (sectionArrows q B C))
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).choose_spec).comp m
  rwa [Category.comp_id, ← Category.assoc m (toPt _),
    SSet.stdSimplex.isTerminalObj₀.hom_ext (m ≫ toPt _) (toPt L)] at h

/-- Postcomposition gives composites with the constant class. -/
theorem compClass_constClass_right (hab : A ≫ q = B ≫ q) (hbc : B ≫ q = C ≫ q)
    (e : Δ[0] ⟶ sectionArrows q B C) (m : L ⟶ sectionArrows q A B) :
    compClass hab (HigherCat.HomotopyClass.mk m) (constClass L e) =
      HigherCat.HomotopyClass.mk (m ≫ postMap hab e) := by
  refine compClass_mk hab hbc ?_
  have h := ((exists_isComposite hab (𝟙 (sectionArrows q A B)) (toPt _ ≫ e)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).choose_spec).comp m
  rwa [Category.comp_id, ← Category.assoc m (toPt _),
    SSet.stdSimplex.isTerminalObj₀.hom_ext (m ≫ toPt _) (toPt L)] at h

omit [Quasicategory S] in
/-- **Postcomposition with an invertible arrow** is a weak equivalence. -/
theorem isWeakEquivalence_postMap (hab : A ≫ q = B ≫ q) (hbc : B ≫ q = C ≫ q)
    (e : Δ[0] ⟶ sectionArrows q B C) (he : IsInvertibleTransformation (cylinder e)) :
    HigherCat.IsWeakEquivalence (postMap hab e) := by
  let z : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 _)
  have hp : ∀ X Y : Δ[0] ⟶ E, IsIso (pullback.fst (proj q X Y) (SSet.const z : Δ[0] ⟶ Δ[0])) :=
    fun X Y => by
      have : IsIso (SSet.const z : (Δ[0] : SSet.{u}) ⟶ Δ[0]) :=
        ⟨𝟙 _, SSet.stdSimplex.isTerminalObj₀.hom_ext _ _,
          SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
      infer_instance
  have := hp A B
  have := hp A C
  have h := isWeakEquivalence_fibre_postcomposition_of_invertible z hab hbc e
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (f := postMap hab e)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    (by
      rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (proj q A B) (toPt _)]
      exact (exists_isComposite hab (𝟙 (sectionArrows q A B)) (toPt _ ≫ e)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).choose_spec) he
  refine (HigherCat.isWeakEquivalence_of_isIso
    (pullback.fst (proj q A B) (SSet.const z : Δ[0] ⟶ Δ[0]))).of_comp_left ?_
  have h' := h.comp (HigherCat.isWeakEquivalence_of_isIso
    (pullback.fst (proj q A C) (SSet.const z : Δ[0] ⟶ Δ[0])))
  rwa [pullback.lift_fst] at h'

/-- **Precomposition is a weak equivalence** when postcomposition is one at both ends. -/
theorem isWeakEquivalence_preMap (hab : A ≫ q = B ≫ q) (hbc : B ≫ q = C ≫ q)
    (e : Δ[0] ⟶ sectionArrows q A B) (he : IsInvertibleTransformation (cylinder e)) :
    HigherCat.IsWeakEquivalence (preMap hab e C) := by
  have hba := hab.symm
  have : KanComplex (sectionArrows q B A) := kanComplex_point hba
  have : KanComplex (sectionArrows q B B) := kanComplex_point rfl
  have : KanComplex (sectionArrows q A A) := kanComplex_point rfl
  have : KanComplex (sectionArrows q A B) := kanComplex_point hab
  obtain ⟨iA, -, hiA⟩ := exists_identity (q := q) (a := A) (𝟙 Δ[0])
  obtain ⟨iB, -, hiB⟩ := exists_identity (q := q) (a := B) (𝟙 Δ[0])
  rw [Category.id_comp] at hiA hiB
  have hpt : toPt (Δ[0] : SSet.{u}) = 𝟙 _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have unitL : ∀ {L : SSet.{u}} {X Y : Δ[0] ⟶ E} (hXY : X ≫ q = Y ≫ q)
      {i : Δ[0] ⟶ sectionArrows q X X} (_ : cylinder i = fst _ _ ≫ X)
      (m : L ⟶ sectionArrows q X Y),
      compClass rfl (constClass L i) (HigherCat.HomotopyClass.mk m) =
        HigherCat.HomotopyClass.mk m := fun {L X Y} hXY {i} hi m =>
    compClass_mk rfl hXY (isComposite_identity_left m (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (by rw [cylinder_comp, hi, whiskerRight_fst_assoc,
        SSet.stdSimplex.isTerminalObj₀.hom_ext (m ≫ proj q X Y) (toPt L)]))
  have unitR : ∀ {X Y : Δ[0] ⟶ E} (hXY : X ≫ q = Y ≫ q)
      {i : Δ[0] ⟶ sectionArrows q Y Y} (_ : cylinder i = fst _ _ ≫ Y)
      (m : Δ[0] ⟶ sectionArrows q X Y),
      compClass hXY (HigherCat.HomotopyClass.mk m) (HigherCat.HomotopyClass.mk i) =
        HigherCat.HomotopyClass.mk m := fun {X Y} hXY {i} hi m =>
    compClass_mk hXY rfl (isComposite_identity_right m (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (by rw [hi, SSet.stdSimplex.isTerminalObj₀.hom_ext (m ≫ proj q X Y) (𝟙 _),
        Category.id_comp]))
  have hcl : ∀ {X Y : Δ[0] ⟶ E} (f : Δ[0] ⟶ sectionArrows q X Y),
      constClass Δ[0] f = HigherCat.HomotopyClass.mk f := fun f => by
    rw [constClass, hpt, Category.id_comp]
  obtain ⟨g, -, hg⟩ := (isWeakEquivalence_postMap hba hab e he).exists_homotopyInverse
  obtain ⟨g', hg', -⟩ := (isWeakEquivalence_postMap (A := A) rfl hab e he).exists_homotopyInverse
  let d : Δ[0] ⟶ sectionArrows q B A := iB ≫ g
  have hde : compClass hba (HigherCat.HomotopyClass.mk d) (HigherCat.HomotopyClass.mk e) =
      HigherCat.HomotopyClass.mk iB := by
    rw [← hcl e, compClass_constClass_right hba hab, Category.assoc]
    simpa using HigherCat.HomotopyClass.mk_comp_congr_right iB hg
  have hinj : ∀ x y : Δ[0] ⟶ sectionArrows q A A,
      HigherCat.HomotopyClass.mk (x ≫ postMap rfl e) =
        HigherCat.HomotopyClass.mk (y ≫ postMap rfl e) →
      HigherCat.HomotopyClass.mk x = HigherCat.HomotopyClass.mk y := fun x y h => by
    have hx := HigherCat.HomotopyClass.mk_comp_congr_right x hg'
    have hy := HigherCat.HomotopyClass.mk_comp_congr_right y hg'
    have h' := HigherCat.HomotopyClass.mk_comp_congr_left h g'
    rw [Category.comp_id] at hx hy
    rw [Category.assoc, Category.assoc] at h'
    exact hx.symm.trans (h'.trans hy)
  obtain ⟨ed, hed⟩ := HigherCat.HomotopyClass.mk_surjective
    (compClass hab (HigherCat.HomotopyClass.mk e) (HigherCat.HomotopyClass.mk d))
  have hed' : HigherCat.HomotopyClass.mk ed = HigherCat.HomotopyClass.mk iA := by
    refine hinj _ _ ?_
    rw [← compClass_constClass_right rfl hab e ed, ← compClass_constClass_right rfl hab e iA,
      hcl e, hed, compClass_assoc hab hba hab, hde, unitR hab hiB e]
    have := unitL hab hiA e
    rw [hcl] at this
    exact this.symm
  have key : ∀ {X Y : Δ[0] ⟶ E} (hXY : X ≫ q = Y ≫ q) (hYC : Y ≫ q = C ≫ q)
      (u : Δ[0] ⟶ sectionArrows q X Y) (v : Δ[0] ⟶ sectionArrows q Y X)
      (i : Δ[0] ⟶ sectionArrows q Y Y) (_ : cylinder i = fst _ _ ≫ Y)
      (_ : compClass hXY.symm (HigherCat.HomotopyClass.mk v) (HigherCat.HomotopyClass.mk u) =
        HigherCat.HomotopyClass.mk i),
      HigherCat.HomotopyClass.mk (preMap hXY u C ≫ preMap hXY.symm v C) =
        HigherCat.HomotopyClass.mk (𝟙 _) := fun {X Y} hXY hYC u v i hi huv => by
    rw [← compClass_constClass_left hXY.symm (hXY.trans hYC) v (preMap hXY u C)]
    have h₁ := compClass_constClass_left hXY hYC u (𝟙 (sectionArrows q Y C))
    rw [Category.id_comp] at h₁
    rw [← h₁, ← compClass_assoc hXY.symm hXY hYC]
    have h₂ := congrArg (HigherCat.HomotopyClass.precomp (toPt (sectionArrows q Y C)) _) huv
    rw [precomp_compClass hXY.symm hXY] at h₂
    simp only [HigherCat.HomotopyClass.precomp_mk] at h₂
    rw [constClass, constClass, h₂]
    exact unitL hYC hi _
  exact HigherCat.isWeakEquivalence_of_homotopyInverse _ (preMap hba d C)
    (key hab hbc e d iB hiB hde)
    (key hba (hab.trans hbc) d e iA hiA (hed.symm.trans hed'))

end Classes

end InfinityCat.sectionArrows

end
