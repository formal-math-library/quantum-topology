/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.PartlyMarked.KeptMarks

/-!
# Objects of a module over the partly marked sets

The family of a module over the finite sets with some marked points, with an object of the module
where the mark `a` is left, is the module over the sets with this one mark.  A map to the module
from a simplicial set over the sets with all marks gives a map to the family, and so does the
homotopy along which all marks but one are lost.

## Main definitions and results

* `InfinityCat.PartlyMarked.moduleFamily.ofMark`, `InfinityCat.PartlyMarked.moduleFamily.ofMarked`,
  `InfinityCat.PartlyMarked.moduleFamily.loseOthers`: these maps to the family, and those to the
  algebra below them.
* `InfinityCat.PartlyMarked.moduleFamily.isPullback_ofMark`: the sets with one mark in the fibre
  product of the families of two modules.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

noncomputable section

namespace InfinityCat.PartlyMarked

variable {ι : Type} {V M Z : SSet.{u}} {q : V ⟶ NFin.{u}}

section

variable {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

/-- The algebra over the sets without marks. -/
def algebraOver.ofPointed (q : V ⟶ NFin.{u}) (ι : Type) : V ⟶ algebraOver q ι :=
  pullback.lift (𝟙 V) (q ≫ fromFin ι)
    (by rw [Category.assoc, fromFin_toFin, Category.id_comp, Category.comp_id])

/-- The objects of the algebra below those of a module, over the sets with one mark. -/
def algebraOver.ofMark (h : r ≫ q = s ≫ NMarked.collapse) (a : ι) : M ⟶ algebraOver q ι :=
  pullback.lift r (s ≫ fromMark a) (by rw [Category.assoc, fromMark_toFin, h])

/-- Objects of the algebra over the sets with all marks. -/
def algebraOver.ofMarked {s : M ⟶ NMarked.{u} ι} (h : r ≫ q = s ≫ NMarked.collapse) :
    M ⟶ algebraOver q ι :=
  pullback.lift r (s ≫ fromMarked ι) (by rw [Category.assoc, fromMarked_toFin, h])

/-- Such objects while all marks but one are lost. -/
def algebraOver.loseOthers [DecidableEq ι] {s : M ⟶ NMarked.{u} ι}
    (h : r ≫ q = s ≫ NMarked.collapse) (a : ι) : M ⊗ Δ[1] ⟶ algebraOver q ι :=
  pullback.lift (fst _ _ ≫ r) (s ▷ Δ[1] ≫ keepOnlyHomotopy a)
    (by rw [Category.assoc, Category.assoc, keepOnlyHomotopy_toFin, h, whiskerRight_fst_assoc])

/-- At the start no mark is lost. -/
theorem algebraOver.ι₀_loseOthers [DecidableEq ι] {s : M ⟶ NMarked.{u} ι}
    (h : r ≫ q = s ≫ NMarked.collapse) (a : ι) :
    ι₀ ≫ algebraOver.loseOthers h a = algebraOver.ofMarked h := by
  refine pullback.hom_ext ?_ ?_
  · rw [algebraOver.loseOthers, Category.assoc, pullback.lift_fst, ι₀_fst_assoc,
      algebraOver.ofMarked, pullback.lift_fst]
  · rw [algebraOver.loseOthers, Category.assoc, pullback.lift_snd, ι₀_comp_assoc,
      algebraOver.ofMarked, pullback.lift_snd]
    exact congrArg (s ≫ ·) (ι₀_nerveHomotopy _)

/-- At the end one mark is left. -/
theorem algebraOver.ι₁_loseOthers [DecidableEq ι] {P : SSet.{u}} {sP : P ⟶ NMarked.{u} ι}
    {rP : P ⟶ V} (h : r ≫ q = s ≫ NMarked.collapse) (hP : rP ≫ q = sP ≫ NMarked.collapse)
    {f : P ⟶ M} {a : ι} (hf : f ≫ s = sP ≫ NMarked.relabel (onlyMark a)) (hr : f ≫ r = rP) :
    ι₁ ≫ algebraOver.loseOthers hP a = f ≫ algebraOver.ofMark h a := by
  refine pullback.hom_ext ?_ ?_
  · rw [algebraOver.loseOthers, Category.assoc, pullback.lift_fst, ι₁_fst_assoc,
      algebraOver.ofMark, Category.assoc, pullback.lift_fst, hr]
  · rw [algebraOver.loseOthers, Category.assoc, pullback.lift_snd, ι₁_comp_assoc,
      algebraOver.ofMark, Category.assoc, pullback.lift_snd, reassoc_of% hf]
    exact congrArg (sP ≫ ·) (ι₁_nerveHomotopy _)

end

theorem keeps_onlyMark_iff [DecidableEq ι] {b : ι} {x : PartlyMarked.{u} ι} :
    Keeps (onlyMark b) x ↔ b ∈ x.marks :=
  ⟨fun h => h b (by simp [onlyMark]), fun h c hc => by
    by_contra hx
    exact hc (if_neg fun e : c = b => hx (e ▸ h))⟩

/-- The sets without marks have none. -/
theorem algebraOver.not_keeps_ofPointed [DecidableEq ι] (q : V ⟶ NFin.{u}) (b : ι) (z : V _⦋0⦌) :
    ¬ Keeps (onlyMark b)
      (nerveEquiv ((algebraOver.ofPointed q ι ≫ pullback.snd _ _).app _ z)) := by
  rw [algebraOver.ofPointed, pullback.lift_snd, keeps_onlyMark_iff]
  exact Set.notMem_empty _

/-- The sets with one mark have no other. -/
theorem algebraOver.not_keeps_ofMark [DecidableEq ι] {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
    (h : r ≫ q = s ≫ NMarked.collapse) {a b : ι} (hab : b ≠ a) (z : M _⦋0⦌) :
    ¬ Keeps (onlyMark b) (nerveEquiv ((algebraOver.ofMark h a ≫ pullback.snd _ _).app _ z)) := by
  rw [algebraOver.ofMark, pullback.lift_snd, keeps_onlyMark_iff]
  exact hab

namespace moduleFamily

variable [DecidableEq ι] {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V} (h : IsCommutativeModule q s r)

/-- The objects of the module over the sets with its mark. -/
def ofMark (a : ι) : M ⟶ moduleFamily (onlyMark a) h :=
  ofObjects (𝟙 M) (algebraOver.ofMark h.comp_eq a)
    (by rw [algebraOver.ofMark, pullback.lift_fst, Category.id_comp]) fun _ z y hy =>
      keptMarks_of_mark (hy.trans (congrArg (fun φ : M ⟶ _ => φ.app _ z) (pullback.lift_snd _ _ _)))

variable {P : SSet.{u}} {sP : P ⟶ NMarked.{u} ι} {rP : P ⟶ V} (hP : rP ≫ q = sP ≫ NMarked.collapse)
  {f : P ⟶ M} {a : ι} (hf : f ≫ s = sP ≫ NMarked.relabel (onlyMark a)) (hr : f ≫ r = rP)

/-- The values of a map to the module over the sets with all marks. -/
def ofMarked : P ⟶ moduleFamily (onlyMark a) h :=
  ofObjects f (algebraOver.ofMarked hP)
    (by rw [algebraOver.ofMarked, pullback.lift_fst, hr]) fun _ z y hy => by
      refine (keptMarks_of_marked (x := sP.app _ z) (hy.trans
        (congrArg (fun φ : P ⟶ _ => φ.app _ z) (pullback.lift_snd _ _ _)))).trans ?_
      exact (congrArg (fun φ : P ⟶ _ => φ.app _ z) hf).symm

/-- These values while all marks but one are lost. -/
def loseOthers (b : ι) : P ⊗ Δ[1] ⟶ moduleFamily (onlyMark a) h :=
  ofObjects (fst _ _ ≫ f) (algebraOver.loseOthers hP b)
    (by rw [algebraOver.loseOthers, pullback.lift_fst, Category.assoc, hr]) fun k z y hy => by
      have e : (nerveMap (Keeps (onlyMark a)).ι).app k y = (keepOnlyHomotopy b).app k
          ((sP ▷ Δ[1]).app k z) := hy.trans
        (congrArg (fun φ : P ⊗ Δ[1] ⟶ _ => φ.app _ z) (pullback.lift_snd _ _ _))
      refine Eq.trans ?_ (congrArg (fun φ : P ⟶ _ => φ.app _ z.1) hf).symm
      by_cases hb : a = b
      · subst hb
        exact keptMarks_of_keepOnly e
      · exact keptMarks_of_keepOnly_of_ne hb e

/-- Its image in the algebra. -/
@[reassoc]
theorem ofMark_toAlgebra (a : ι) : ofMark h a ≫ toAlgebra _ h = algebraOver.ofMark h.comp_eq a :=
  rfl

/-- Its image in the algebra. -/
@[reassoc]
theorem ofMarked_toAlgebra : ofMarked h hP hf hr ≫ toAlgebra _ h = algebraOver.ofMarked hP :=
  rfl

/-- Its image in the algebra. -/
@[reassoc]
theorem loseOthers_toAlgebra (b : ι) :
    loseOthers h hP hf hr b ≫ toAlgebra _ h = algebraOver.loseOthers hP b :=
  rfl

/-- Its objects. -/
theorem hasObjects_ofMark (a : ι) : HasObjects (ofMark h a) (𝟙 M) := by
  rw [ofMark]
  exact hasObjects_ofObjects _ _

/-- Its objects. -/
theorem hasObjects_ofMarked : HasObjects (ofMarked h hP hf hr) f := by
  rw [ofMarked]
  exact hasObjects_ofObjects _ _

/-- Its objects. -/
theorem hasObjects_loseOthers (b : ι) : HasObjects (loseOthers h hP hf hr b) (fst _ _ ≫ f) := by
  rw [loseOthers]
  exact hasObjects_ofObjects _ _

/-- At the start no mark is lost. -/
theorem ι₀_loseOthers (b : ι) : ι₀ ≫ loseOthers h hP hf hr b = ofMarked h hP hf hr :=
  ((hasObjects_loseOthers h hP hf hr b).comp ι₀).hom_ext (hasObjects_ofMarked h hP hf hr)
    (algebraOver.ι₀_loseOthers hP b)

/-- At the end the mark `a` is left. -/
theorem ι₁_loseOthers : ι₁ ≫ loseOthers h hP hf hr a = f ≫ ofMark h a :=
  ((hasObjects_loseOthers h hP hf hr a).comp ι₁).hom_ext ((hasObjects_ofMark h a).comp f)
    (algebraOver.ι₁_loseOthers h.comp_eq hP hf hr)

variable {M' E : SSet.{u}} {s' : M' ⟶ NMarked.{u} Unit} {r' : M' ⟶ V}
  {h' : IsCommutativeModule q s' r'} {a b : ι}

variable {h} in
/-- In a fibre product of the families of two modules, the objects with one mark are those of the
module that belongs to it. -/
theorem isPullback_ofMark (hab : b ≠ a) {e : E ⟶ moduleFamily (onlyMark a) h}
    {e' : E ⟶ moduleFamily (onlyMark b) h'} (sq : IsPullback e e' (toAlgebra _ h) (toAlgebra _ h'))
    {k : M ⟶ E} (hk : k ≫ e = ofMark h a) :
    IsPullback k s (e ≫ toAlgebra _ h ≫ pullback.snd _ _) (fromMark a) := by
  have hw : k ≫ e ≫ toAlgebra _ h ≫ pullback.snd _ _ = s ≫ fromMark a := by
    rw [reassoc_of% hk, ofMark_toAlgebra_assoc, algebraOver.ofMark, pullback.lift_snd]
  have hm : nerveMap (keptMark.{u} a) ≫ keptMarks (onlyMark a) = 𝟙 (NMarked.{u} Unit) :=
    congrArg nerveMap (keptMark_comp a)
  have ho := hasObjects_ofMark h a
  refine IsPullback.mk' hw (fun Z x y hxy hs => ?_) fun Z x y hxy => ?_
  · refine (ho.comp x).unique (f' := y ≫ 𝟙 M) ?_ (x ≫ s ≫ nerveMap (keptMark a)) ?_
    · rw [← hk, reassoc_of% hxy, hk]
      exact ho.comp y
    · rw [Category.assoc, ← hk, Category.assoc]
      exact congrArg (x ≫ ·) hw
  · obtain ⟨f, hf₁, hf₂, hf₃⟩ := exists_hasObjects (x ≫ e) (y ≫ nerveMap (keptMark a))
      ((Category.assoc _ _ _).trans hxy)
    replace hf₁ : f ≫ s = y := hf₁.trans (congrArg (y ≫ ·) hm)
    have hA : (x ≫ e) ≫ toAlgebra _ h = f ≫ algebraOver.ofMark h.comp_eq a := by
      refine pullback.hom_ext ?_ ?_
      · rw [algebraOver.ofMark, Category.assoc f, pullback.lift_fst, hf₂, Category.assoc]
      · rw [algebraOver.ofMark, Category.assoc f, pullback.lift_snd, reassoc_of% hf₁, ← hxy,
          Category.assoc, Category.assoc]
    have hk' : (f ≫ k) ≫ e = f ≫ ofMark h a := by rw [Category.assoc, hk]
    have he : (f ≫ k) ≫ e = x ≫ e := by
      refine HasObjects.hom_ext (f := f) ?_ hf₃ ?_
      · rw [hk']
        exact ho.comp f
      · rw [hk', Category.assoc, ofMark_toAlgebra, hA]
    refine ⟨f, sq.hom_ext he ?_, hf₁⟩
    have hg (z : Z _⦋0⦌) := algebraOver.not_keeps_ofMark h.comp_eq hab (f.app _ z)
    refine (eq_ofAlgebra (g := f ≫ algebraOver.ofMark h.comp_eq a) ?_ hg).trans
      (eq_ofAlgebra (g := f ≫ algebraOver.ofMark h.comp_eq a) ?_ hg).symm
    · rw [Category.assoc, ← sq.w, ← Category.assoc, he, hA]
    · rw [Category.assoc, ← sq.w, ← Category.assoc, hA]

end moduleFamily

end InfinityCat.PartlyMarked
