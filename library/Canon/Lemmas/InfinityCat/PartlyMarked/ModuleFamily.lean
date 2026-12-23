/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.PartlyMarked.Basic
import Canon.Lemmas.InfinityCat.PartlyMarked.CoCartesianLifts
import Canon.Lemmas.InfinityCat.StructuredArrowDescent

/-!
# A module over the partly marked sets

Let `M` be a module over a symmetric monoidal infinity-category `V`.  Over the finite sets with some
marked points there is a family whose objects are those of `V`, together with an object of `M` over
them if certain marks are left.

## Main definitions and results

* `InfinityCat.PartlyMarked.moduleFamily φ h`, with its map `moduleFamily.toAlgebra` to the algebra
  over the partly marked sets.
* `InfinityCat.PartlyMarked.moduleFamily.isPullback_ofKept`: the part over the sets in which they
  are left.
* `InfinityCat.PartlyMarked.moduleFamily.liftsCoCartesianEdges`
* `InfinityCat.PartlyMarked.moduleFamily.HasObjects a f`: the objects of the module that belong to a
  map to the family, with `InfinityCat.PartlyMarked.moduleFamily.ofObjects`.
-/

universe u

open CategoryTheory SSet Simplicial Limits Opposite MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace InfinityCat

/-- A base change of a sieve is one. -/
theorem IsSieve.of_isPullback {X Y S T : SSet.{u}} {t : T ⟶ X} {t' : S ⟶ Y} {f : S ⟶ T} {g : Y ⟶ X}
    (sq : IsPullback t' f g t) (ht : IsSieve t) : IsSieve t' where
  mono :=
    have := ht.mono
    MorphismProperty.of_isPullback (P := .monomorphisms _) sq.flip this
  mem_range x z h := by
    obtain ⟨y, hy⟩ := ht.mem_range (g.app _ x) (f.app _ z) (by
      rw [← NatTrans.naturality_apply, ← h]
      exact (congrArg (fun φ : S ⟶ X => φ.app _ z) sq.w).symm)
    obtain ⟨a, ha, -⟩ := exists_app_of_isPullback sq x y hy.symm
    exact ⟨a, ha⟩

namespace PartlyMarked

variable {ι : Type} {V M : SSet.{u}} (q : V ⟶ NFin.{u}) (φ : ι → Option Unit)

/-- The sets in which some marks are left are a sieve. -/
theorem isSieve_keeps : IsSieve (nerveMap (Keeps.{u} φ).ι) where
  mono := mono_nerveMap_ι _
  mem_range {n} x z h := by
    have hz : Keeps φ (x.obj (Fin.last n)) := by
      have e : (z.obj 0).obj = x.obj (Fin.last n) :=
        congrArg (fun F : ComposableArrows (PartlyMarked.{u} ι) 0 => F.obj 0) h
      exact e ▸ (z.obj 0).property
    exact ⟨(Keeps φ).lift x fun i b hb =>
      (x.map (homOfLE (Fin.le_last i))).marks_le (hz b hb), rfl⟩

/-- All marked points become the base point. -/
def toFin (ι : Type) : nerve (PartlyMarked.{u} ι) ⟶ NFin.{u} :=
  nerveMap collapse

/-- The algebra over the partly marked sets. -/
abbrev algebraOver (ι : Type) : SSet.{u} :=
  pullback q (toFin ι)

/-- The part over the sets in which some marks are left. -/
abbrev keptAlgebra : SSet.{u} :=
  pullback q (nerveMap (Keeps.{u} φ).ι ≫ toFin ι)

/-- Its inclusion. -/
def keptAlgebra.incl : keptAlgebra q φ ⟶ algebraOver q ι :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ nerveMap (Keeps φ).ι)
    (by rw [pullback.condition, Category.assoc])

/-- It is a base change. -/
theorem keptAlgebra.isPullback_incl : IsPullback (keptAlgebra.incl q φ) (pullback.snd _ _)
    (pullback.snd _ _) (nerveMap (Keeps φ).ι) :=
  IsPullback.of_right (v₁₃ := q) (h₁₂ := pullback.fst _ _) (h₂₂ := toFin ι)
    (by
      rw [keptAlgebra.incl, pullback.lift_fst]
      exact IsPullback.of_hasPullback _ _)
    (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)

/-- It is a sieve. -/
theorem keptAlgebra.isSieve_incl : IsSieve (keptAlgebra.incl q φ) :=
  (isSieve_keeps φ).of_isPullback (keptAlgebra.isPullback_incl q φ)

/-- The marks that are left are renamed. -/
def keptMarks : nerve (Keeps.{u} φ).FullSubcategory ⟶ NMarked.{u} Unit :=
  nerveMap (relabel φ)

/-- Renaming the marks and forgetting them. -/
theorem keptMarks_comp : keptMarks.{u} φ ≫ NMarked.collapse = nerveMap (Keeps φ).ι ≫ toFin ι :=
  congrArg nerveMap (relabel_comp_collapse φ)

variable {q} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V} (h : IsCommutativeModule q s r)

/-- The module over the sets in which some marks are left. -/
abbrev keptModule (s : M ⟶ NMarked.{u} Unit) (φ : ι → Option Unit) : SSet.{u} :=
  pullback s (keptMarks φ)

/-- Its map to the algebra. -/
def keptModule.toAlgebra : keptModule s φ ⟶ keptAlgebra q φ :=
  pullback.lift (pullback.fst _ _ ≫ r) (pullback.snd _ _) (by
    rw [Category.assoc, h.comp_eq, pullback.condition_assoc, keptMarks_comp])

/-- It is a base change of that of the module. -/
theorem keptModule.isPullback_toAlgebra : IsPullback (pullback.fst _ _) (keptModule.toAlgebra φ h)
    h.toAlgebraOver (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ keptMarks φ)
      (by rw [pullback.condition, Category.assoc, keptMarks_comp])) := by
  have sq : IsPullback (pullback.lift (pullback.fst q (nerveMap (Keeps.{u} φ).ι ≫ toFin ι))
      (pullback.snd _ _ ≫ keptMarks φ)
      (by rw [pullback.condition, Category.assoc, keptMarks_comp])) (pullback.snd _ _)
      (pullback.snd q NMarked.collapse) (keptMarks.{u} φ) :=
    IsPullback.of_right (v₁₃ := q) (h₁₂ := pullback.fst _ _) (h₂₂ := NMarked.collapse)
      (by
        rw [pullback.lift_fst, keptMarks_comp]
        exact IsPullback.of_hasPullback _ _)
      (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
  refine IsPullback.of_bot (v₂₁ := pullback.snd _ _) (v₂₂ := pullback.snd _ _)
    (h₃₁ := keptMarks φ) ?_ ?_ sq
  · rw [keptModule.toAlgebra, pullback.lift_snd, h.toAlgebraOver_snd]
    exact IsPullback.of_hasPullback _ _
  · refine pullback.hom_ext ?_ ?_
    · simp only [keptModule.toAlgebra, Category.assoc, pullback.lift_fst]
    · simp only [keptModule.toAlgebra, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
        pullback.condition]

/-- The objects of the algebra over the partly marked sets, together with an object of the module
over them if the marks on which `φ` is defined are left. -/
def moduleFamily : SSet.{u} :=
  SatakeTheory.sectionFamily (keptAlgebra.incl q φ) (keptModule.toAlgebra φ h)

namespace moduleFamily

/-- The image in the algebra. -/
def toAlgebra : moduleFamily φ h ⟶ algebraOver q ι :=
  SatakeTheory.SectionFamily.proj _ _

/-- CoCartesian edges of the algebra lift. -/
theorem liftsCoCartesianEdges :
    LiftsCoCartesianEdges q (pullback.fst q (toFin ι)) (toAlgebra φ h) := by
  refine (keptAlgebra.isSieve_incl q φ).liftsCoCartesianEdges ?_
  have := h.liftsCoCartesianEdges.of_isPullback (keptModule.isPullback_toAlgebra φ h)
  rw [pullback.lift_fst] at this
  rwa [keptAlgebra.incl, pullback.lift_fst]

/-- The part over the sets in which the marks are left. -/
def ofKept : keptModule s φ ⟶ moduleFamily φ h :=
  (keptAlgebra.isSieve_incl q φ).ofValue (keptModule.toAlgebra φ h)

/-- It is a base change. -/
theorem isPullback_ofKept : IsPullback (ofKept φ h) (pullback.snd _ _)
    (toAlgebra φ h ≫ pullback.snd _ _) (nerveMap (Keeps φ).ι) := by
  have := ((keptAlgebra.isSieve_incl q φ).isPullback_ofValue (keptModule.toAlgebra φ h)).paste_vert
    (keptAlgebra.isPullback_incl q φ)
  rwa [keptModule.toAlgebra, pullback.lift_snd] at this

section Maps

variable {φ h} {Z : SSet.{u}}

/-- The objects of the module that belong to a map to the family, wherever the marks are left. -/
def HasObjects (a : Z ⟶ moduleFamily φ h) (f : Z ⟶ M) : Prop :=
  ∀ k (z : Z.obj k) (y : (keptAlgebra q φ).obj k)
    (hy : (keptAlgebra.incl q φ).app k y = (toAlgebra φ h).app k (a.app k z)),
    (pullback.fst s (keptMarks φ)).app k (SatakeTheory.SectionFamily.eval (a.app k z) y hy) =
      f.app k z

/-- The objects of a composite. -/
theorem HasObjects.comp {a : Z ⟶ moduleFamily φ h} {f : Z ⟶ M} (ha : HasObjects a f) {Z' : SSet.{u}}
    (c : Z' ⟶ Z) : HasObjects (c ≫ a) (c ≫ f) :=
  fun k z y hy => ha k (c.app k z) y hy

/-- Maps to the family with the same objects of the algebra and of the module are equal. -/
theorem HasObjects.hom_ext {a b : Z ⟶ moduleFamily φ h} {f : Z ⟶ M} (ha : HasObjects a f)
    (hb : HasObjects b f) (hab : a ≫ toAlgebra φ h = b ≫ toAlgebra φ h) : a = b := by
  refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun z => ?_
  refine SatakeTheory.SectionFamily.ext_eval
    (congrArg (fun φ : Z ⟶ algebraOver q ι => φ.app k z) hab) fun {l} γ y hy hy' => ?_
  have e (c : Z ⟶ moduleFamily φ h) := NatTrans.naturality_apply c γ z
  have h₁ := hy.trans (congrArg ((toAlgebra φ h).app l) (e a).symm)
  have h₂ := hy'.trans (congrArg ((toAlgebra φ h).app l) (e b).symm)
  have hs (x) (hx) : (pullback.snd s (keptMarks φ)).app l
      (SatakeTheory.SectionFamily.eval (t := keptAlgebra.incl q φ) (p := keptModule.toAlgebra φ h) x y
        hx) = (pullback.snd q (nerveMap (Keeps φ).ι ≫ toFin ι)).app l y := by
    have e : keptModule.toAlgebra φ h ≫ pullback.snd _ _ = pullback.snd _ _ :=
      pullback.lift_snd _ _ _
    rw [← e]
    exact congrArg ((pullback.snd q (nerveMap (Keeps φ).ι ≫ toFin ι)).app l)
      (SatakeTheory.SectionFamily.app_eval x y hx)
  refine (SatakeTheory.SectionFamily.eval_congr (e a).symm rfl hy h₁).trans (Eq.trans ?_
    (SatakeTheory.SectionFamily.eval_congr (e b).symm rfl hy' h₂).symm)
  exact app_ext_of_isPullback (.of_hasPullback s (keptMarks φ))
    ((ha l (Z.map γ z) y h₁).trans (hb l (Z.map γ z) y h₂).symm) ((hs _ _).trans (hs _ _).symm)

/-- The objects over the sets in which the marks are left. -/
theorem hasObjects_ofKept : HasObjects (ofKept φ h) (pullback.fst s (keptMarks φ)) :=
  fun k x y hy => congrArg ((pullback.fst s (keptMarks φ)).app k)
    ((keptAlgebra.isSieve_incl q φ).eval_ofValue (keptModule.toAlgebra φ h) x y hy)

/-- Over the sets in which the marks are left, a map to the family is one to the module. -/
theorem exists_hasObjects (a : Z ⟶ moduleFamily φ h) (b : Z ⟶ nerve (Keeps.{u} φ).FullSubcategory)
    (hb : a ≫ toAlgebra φ h ≫ pullback.snd _ _ = b ≫ nerveMap (Keeps φ).ι) :
    ∃ f : Z ⟶ M, f ≫ s = b ≫ keptMarks φ ∧ f ≫ r = a ≫ toAlgebra φ h ≫ pullback.fst _ _ ∧
      HasObjects a f := by
  let l := (isPullback_ofKept φ h).lift a b hb
  have hl : l ≫ ofKept φ h = a := (isPullback_ofKept φ h).lift_fst _ _ _
  refine ⟨l ≫ pullback.fst _ _, ?_, ?_, hl ▸ hasObjects_ofKept.comp l⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, IsPullback.lift_snd]
  · rw [← hl, Category.assoc, Category.assoc]
    refine congrArg (l ≫ ·) ?_
    have e : ofKept φ h ≫ toAlgebra φ h = keptModule.toAlgebra φ h ≫ keptAlgebra.incl q φ := rfl
    rw [reassoc_of% e, keptAlgebra.incl, pullback.lift_fst, keptModule.toAlgebra, pullback.lift_fst]

/-- There the object of the module is determined. -/
theorem HasObjects.unique {a : Z ⟶ moduleFamily φ h} {f f' : Z ⟶ M} (hf : HasObjects a f)
    (hf' : HasObjects a f') (b : Z ⟶ nerve (Keeps.{u} φ).FullSubcategory)
    (hb : a ≫ toAlgebra φ h ≫ pullback.snd _ _ = b ≫ nerveMap (Keeps φ).ι) : f = f' := by
  refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun z => ?_
  obtain ⟨y, hy, -⟩ := exists_app_of_isPullback (keptAlgebra.isPullback_incl q φ)
    ((toAlgebra φ h).app k (a.app k z)) (b.app k z)
    (congrArg (fun φ : Z ⟶ nerve (PartlyMarked.{u} ι) => φ.app k z) hb)
  exact (hf k z y hy).symm.trans (hf' k z y hy)

/-- An edge of the family whose object of the module, if it has one, is constant, is coCartesian
over the algebra. -/
theorem HasObjects.isCoCartesianEdge {a : Z ⟶ moduleFamily φ h} {f : Z ⟶ M} (hf : HasObjects a f)
    {e : Z _⦋1⦌} {m : M _⦋0⦌} (he : f.app _ e = M.σ 0 m) :
    IsCoCartesianEdge (toAlgebra φ h) (a.app _ e) := by
  refine (keptAlgebra.isSieve_incl q φ).isCoCartesianEdge_proj fun y hy => ?_
  refine .of_isPullback (keptModule.isPullback_toAlgebra φ h) ?_
  have hy' : (keptAlgebra.incl q φ).app _ ((keptModule.toAlgebra φ h).app _ y) =
      (toAlgebra φ h).app _ (a.app _ e) := congrArg ((toAlgebra φ h).app _) hy
  have : (pullback.fst s (keptMarks φ)).app _ y = M.σ 0 m := by
    refine Eq.trans (congrArg _ ?_) ((hf _ e _ hy').trans he)
    exact ((keptAlgebra.isSieve_incl q φ).eval_ofValue _ y _ rfl).symm.trans
      (SatakeTheory.SectionFamily.eval_congr hy rfl _ _)
  rw [this]
  have := h.isIsofibration.2.1
  exact isCoCartesianEdge_σ h.isIsofibration.2.2.1 m

variable {g : Z ⟶ algebraOver q ι}

/-- A set in which the marks are not left. -/
theorem incl_ne (hg : ∀ z : Z _⦋0⦌, ¬ Keeps φ (nerveEquiv ((g ≫ pullback.snd _ _).app _ z)))
    (z : Z _⦋0⦌) (y : (keptAlgebra q φ) _⦋0⦌) : (keptAlgebra.incl q φ).app _ y ≠ g.app _ z := by
  intro h
  refine hg z ?_
  rw [NatTrans.comp_app_apply, ← h]
  have e := congrArg (fun φ : keptAlgebra q φ ⟶ _ => φ.app _ y) (keptAlgebra.isPullback_incl q φ).w
  have e' := congrArg nerveEquiv e
  exact (congrArg (Keeps φ) e').mpr (nerveEquiv ((pullback.snd q _).app _ y)).property

/-- Objects of the algebra over the sets in which the marks are not left. -/
def ofAlgebra
    (hg : ∀ z : Z _⦋0⦌, ¬ Keeps φ (nerveEquiv ((g ≫ pullback.snd _ _).app _ z))) :
    Z ⟶ moduleFamily φ h :=
  IsSieve.ofAvoids _ (incl_ne hg)

/-- Their image in the algebra. -/
@[reassoc]
theorem ofAlgebra_toAlgebra
    (hg : ∀ z : Z _⦋0⦌, ¬ Keeps φ (nerveEquiv ((g ≫ pullback.snd _ _).app _ z))) :
    (ofAlgebra hg : Z ⟶ moduleFamily φ h) ≫ toAlgebra φ h = g :=
  IsSieve.ofAvoids_proj _ _

/-- A map to the family over such sets is determined by the objects of the algebra. -/
theorem eq_ofAlgebra {a : Z ⟶ moduleFamily φ h} (ha : a ≫ toAlgebra φ h = g)
    (hg : ∀ z : Z _⦋0⦌, ¬ Keeps φ (nerveEquiv ((g ≫ pullback.snd _ _).app _ z))) :
    a = ofAlgebra hg :=
  IsSieve.hom_ext_of_avoids _ ha fun z y => (incl_ne hg z y).trans_eq
    (congrArg (fun φ : Z ⟶ _ => φ.app _ z) ha.symm)

/-- Pairs over the same object of the algebra. -/
theorem matchedPairs_condition (g : Z ⟶ algebraOver q ι) :
    (matchedPairs g (keptAlgebra.incl q φ)).ι ≫ fst _ _ ≫ g =
      (matchedPairs g (keptAlgebra.incl q φ)).ι ≫ snd _ _ ≫ keptAlgebra.incl q φ :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z => z.2

/-- Objects of the algebra with objects of the module over them, wherever the marks are left. -/
def ofObjects (f : Z ⟶ M) (g : Z ⟶ algebraOver q ι) (hr : f ≫ r = g ≫ pullback.fst _ _)
    (hs : ∀ k (z : Z.obj k) (y : (nerve (Keeps.{u} φ).FullSubcategory).obj k),
      (nerveMap (Keeps φ).ι).app k y = (g ≫ pullback.snd _ _).app k z →
        (keptMarks φ).app k y = s.app k (f.app k z)) : Z ⟶ moduleFamily φ h :=
  SatakeTheory.SectionFamily.lift (σ := g)
    (pullback.lift ((matchedPairs g (keptAlgebra.incl q φ)).ι ≫ fst _ _ ≫ f)
      ((matchedPairs g (keptAlgebra.incl q φ)).ι ≫ snd _ _ ≫ pullback.snd _ _)
      (SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun z => (hs k z.1.1 _ (by
        have e : (matchedPairs g (keptAlgebra.incl q φ)).ι ≫ fst _ _ ≫ g ≫ pullback.snd _ _ =
            (matchedPairs g (keptAlgebra.incl q φ)).ι ≫ snd _ _ ≫ pullback.snd _ _ ≫
              nerveMap (Keeps φ).ι := by
          rw [← (keptAlgebra.isPullback_incl q φ).w, ← Category.assoc (fst _ _),
            ← Category.assoc (matchedPairs _ _).ι, matchedPairs_condition, Category.assoc,
            Category.assoc]
        exact (congrArg (fun φ => φ.app k z) e).symm)).symm))
    (pullback.hom_ext (by
      rw [keptModule.toAlgebra, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        Category.assoc, Category.assoc, hr, ← Category.assoc (fst _ _),
        ← Category.assoc (matchedPairs _ _).ι, matchedPairs_condition, keptAlgebra.incl,
        Category.assoc, Category.assoc, pullback.lift_fst, Category.assoc]) (by
      rw [keptModule.toAlgebra, Category.assoc, pullback.lift_snd, pullback.lift_snd,
        Category.assoc]))

variable {f : Z ⟶ M} (hr : f ≫ r = g ≫ pullback.fst _ _)
    (hs : ∀ k (z : Z.obj k) (y : (nerve (Keeps.{u} φ).FullSubcategory).obj k),
      (nerveMap (Keeps φ).ι).app k y = (g ≫ pullback.snd _ _).app k z →
        (keptMarks φ).app k y = s.app k (f.app k z))

/-- The objects of the module. -/
theorem hasObjects_ofObjects : HasObjects (ofObjects f g hr hs : Z ⟶ moduleFamily φ h) f :=
  fun k z y hy => (congrArg ((pullback.fst s (keptMarks φ)).app k)
    (SatakeTheory.SectionFamily.eval_lift _ _ z y hy hy.symm)).trans
      (congrArg (fun φ : (matchedPairs g _ : SSet.{u}) ⟶ M => φ.app k _) (pullback.lift_fst _ _ _))

end Maps

end moduleFamily

end PartlyMarked

end InfinityCat
