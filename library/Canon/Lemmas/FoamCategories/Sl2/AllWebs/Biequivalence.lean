/-
The 2-categories of sl2 foams on ladders are those on all webs.
-/
import Canon.FoamCategories.Sl2.FoamTwoCategory
import Canon.Lemmas.FoamCategories.PresentedFunctor.NonzeroBiequivalence
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.LadderDegrees
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.LadderTranslation
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.WebSums

/-!
# Foams on ladders and foams on all webs

The 2-categories of `sl_2` foams of the source have all enhanced webs as 1-morphisms, with cups,
caps and circles in both directions (`FoamCat.Sl2.AllWebs`). Those of the library
(`FoamCat.Sl2.FoamDiagrams`, `FoamCat.Sl2.Foam` and their quotients `FoamCat.Sl2.FoamZeroDiagrams`,
`FoamCat.Sl2.FoamZero`) have the ladders alone. Every web is a direct sum of shifted ladders, and
every foam between ladders is a combination of composites of elementary foams between ladders. So
the 2-categories are the same up to biequivalence once shifts and direct sums are adjoined.

* `FoamCat.Sl2.FoamDiagrams.toWebs`, `FoamCat.Sl2.FoamZeroDiagrams.toWebs`: ladders as webs, and the
  foams between ladders as foams between webs.
* `FoamCat.Sl2.Foam.toWebs`, `FoamCat.Sl2.FoamZero.toWebs`: the same for sums of shifted ladders.
* `FoamCat.Sl2.FoamDiagrams.bijOn_toWebs`, `FoamCat.Sl2.FoamZeroDiagrams.bijOn_deg_toWebs`: there
  are no other foams between ladders, and no other relations between them.
* `FoamCat.Sl2.Foam.isBiequivalence_toWebs`, `FoamCat.Sl2.FoamZero.toWebs_isBiequivalence`: **the
  biequivalences.**
-/

open CategoryTheory Bicategory PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

open AllWebs

namespace AllWebs

variable {m : ℕ} {k : Type} [CommRing k] {Z : Prop}
  {R : Option (Labels m) → List (Rung m) → List (Rung m) → Set (Sl2.Cell m)}
  (hR : IsLadderRelations R Z)
  {Rₖ : Option (Labels m) → List (Rung m) → List (Rung m) → Set (Sl2.Cell m k)}
  (hk : Rₖ = FurtherTheory.PresentedBaseChange.relationsOver k Rung.act Sl2.Gen.reg Sl2.Gen.dom
    Sl2.Gen.cod R)
  {a b : PresentedBicategory k (Rung.act (m := m)) Sl2.Gen.reg Sl2.Gen.dom Sl2.Gen.cod Rₖ}

/-- Foams between ladders have the degree of the foams between their webs. -/
theorem map₂_ladderTranslation_mem_deg
    (hhom : ∀ x u v, ∀ ρ ∈ Rₖ x u v, ∃ n, ρ ∈ PreCell.homogeneousPart k Sl2.Gen.degree n)
    {f g : a ⟶ b} {n : ℤ} {η : f ⟶ g} (hb : b.1 ≠ none) (hη : η ∈
      (PresentedBicategory.grading Sl2.Gen.degree fun x u v ρ h _ => hhom x u v ρ h).deg f g n) :
    (ladderTranslation hR hk).map₂ η ∈ (PresentedBicategory.grading Gen.degree
      fun _ _ _ _ h _ => relations_homogeneous h).deg ((ladderTranslation hR hk).map f)
        ((ladderTranslation hR hk).map g) n := by
  obtain ⟨c, hc, hcn, rfl⟩ := (mem_grading_deg_iff Sl2.Gen.degree _).1 hη
  obtain ⟨h, e⟩ := map₂_ladderTranslation hR hk hb hc
  exact (congrArg (· ∈ _) e).mpr (mk_mem_grading_deg _ _ h (ladderCell_mem_homogeneousPart hcn))

attribute [local instance] InducedLinear.homPreadditive AllWebs.grading

/-- **Every web is a direct sum of shifted ladders.** -/
theorem exists_sum_map_ladderTranslation
    (g : (ladderTranslation hR hk).toPseudofunctor.obj a ⟶
      (ladderTranslation hR hk).toPseudofunctor.obj b) (hb : b.as ≠ none) :
    ∃ (n : ℕ) (f : Fin n → (a ⟶ b)) (t : Fin n → ℤ), Nonempty ((Shifted.oneSum
      (Shifted.shift g 0) :
        FormalSums.of (Shifted.mk ((ladderTranslation hR hk).toPseudofunctor.obj a)) ⟶
          FormalSums.of (Shifted.mk ((ladderTranslation hR hk).toPseudofunctor.obj b))) ≅
      ⟨Fin n, fun i =>
        Shifted.Hom.mk ((ladderTranslation hR hk).toPseudofunctor.map (f i)) (t i)⟩) := by
  obtain ⟨n, f, t, hf, h⟩ := exists_sumOfLadders (x := a.as) (y := b.as) hb g
  choose w hw hf using hf
  obtain rfl : f = fun i => (ladderTranslation hR hk).toPseudofunctor.map (homMk (w i) (hw i)) :=
    funext fun i => InducedBicategory.hom_ext (Subtype.ext ((hf i).trans
      ((ladderTranslation hR hk).map_val (a := a) hb (homMk (w i) (hw i))).symm))
  exact ⟨n, fun i => homMk (w i) (hw i), t, h⟩

end AllWebs

variable (m : ℕ) (k : Type) [CommRing k]

attribute [local instance] InducedLinear.homPreadditive InducedLinear.homLinear AllWebs.grading

/-- The ladders and foams of `FoamDiagrams m k` as webs and foams between webs. -/
abbrev FoamDiagrams.translation :=
  ladderTranslation (m := m) (k := k) isLadderRelations relationsOver_relations.symm

/-- The ladders and foams of `FoamZeroDiagrams m k` as webs and foams between webs. -/
abbrev FoamZeroDiagrams.translation :=
  ladderTranslation (m := m) (k := k) isLadderRelations_zero relationsOver_relationsZero.symm

/-- **Ladders as webs**: the 2-functor that reads a ladder as a web and a foam between ladders as a
foam between webs. -/
def FoamDiagrams.toWebs : Pseudofunctor (FoamDiagrams m k) (AllWebs m False k) :=
  (FoamDiagrams.translation m k).toPseudofunctor

/-- The 2-functor `FoamDiagrams.toWebs` where the sphere with three dots is zero. -/
def FoamZeroDiagrams.toWebs : Pseudofunctor (FoamZeroDiagrams m k) (AllWebs m True k) :=
  (FoamZeroDiagrams.translation m k).toPseudofunctor

/-- The 2-functor `FoamDiagrams.toWebs` on formal direct sums of shifted ladders. -/
def Foam.toWebs : Pseudofunctor (Foam m k) (FormalSums (Shifted (AllWebs m False k))) :=
  letI : Grading (Levels False k) := PresentedBicategory.grading AllWebs.Gen.degree
    fun _ _ _ _ h _ => AllWebs.relations_homogeneous h
  letI := (FoamDiagrams m k).str.2.2.2.1
  (FoamDiagrams.translation m k).completion
    (map₂_ladderTranslation_mem_deg _ _ Sl2.relations_homogeneous)

/-- The 2-functor `FoamZeroDiagrams.toWebs` on formal direct sums of shifted ladders. -/
def FoamZero.toWebs : Pseudofunctor (FoamZero m k) (FormalSums (Shifted (AllWebs m True k))) :=
  letI : Grading (Levels True k) := PresentedBicategory.grading AllWebs.Gen.degree
    fun _ _ _ _ h _ => AllWebs.relations_homogeneous h
  letI := (FoamZeroDiagrams m k).str.2.2.2.1
  (FoamZeroDiagrams.translation m k).completion
    (map₂_ladderTranslation_mem_deg _ _ relationsZero_homogeneous)

/-- The scalars on matrices of foams between ladders. -/
abbrev Foam.homLinear {m : ℕ} {k : Type} [CommRing k] (x y : Foam m k) : Linear k (x ⟶ y) :=
  (Foam m k).str.2.2.2.1 x y

/-- The scalars on matrices of foams between ladders, where the sphere with three dots is zero. -/
abbrev FoamZero.homLinear {m : ℕ} {k : Type} [CommRing k] (x y : FoamZero m k) :
    Linear k (x ⟶ y) :=
  (FoamZero m k).str.2.2.2.1 x y

/-- The scalars on matrices of foams between webs. -/
abbrev AllWebs.sumsHomLinear {m : ℕ} {k : Type} [CommRing k] {Z : Prop}
    (x y : FormalSums (Shifted (AllWebs m Z k))) : Linear k (x ⟶ y) :=
  Shifted.formalSumsHomLinear k (AllWebs m Z k) (fun r _ h => smul_mem_deg r h) x y

attribute [local instance] Foam.homLinear FoamZero.homLinear AllWebs.sumsHomLinear

/-- **The foams between ladders are those between their webs.** The 2-functor
`FoamDiagrams.toWebs m k` is the identity on sequences of labels, takes a ladder to the web with the
same rungs and a combination of elementary foams between ladders to the same combination between
their webs. It is `k`-linear and bijective on the 2-morphisms of every degree, and every web is a
direct sum of shifted ladders. -/
theorem FoamDiagrams.bijOn_toWebs :
    (toWebs m k).IsLinear k ∧
    (∀ x, (toWebs m k : Pseudofunctor (FoamDiagrams m k) (AllWebs m False k)).obj x = x.1) ∧
    ∀ {x y : FoamDiagrams m k},
      (∀ (f g : x ⟶ y) (n : ℤ), Set.BijOn (fun η : f ⟶ g => (toWebs m k).map₂ η)
        (Grading.deg f g n) (Grading.deg ((toWebs m k).map f) ((toWebs m k).map g) n)) ∧
      (y.1 ≠ none →
        (∀ f : x ⟶ y, ((toWebs m k).map f).hom.1 = f.1.map rungRow) ∧
        (∀ (f g : x ⟶ y) (c : Cell m k) (hc), ∃ h,
          ((toWebs m k).map₂ (PresentedBicategory.cell f g c hc)).hom =
            PresentedBicategory.cell _ _ (ladderCell k c) h) ∧
        ∀ w : (toWebs m k).obj x ⟶ (toWebs m k).obj y, ∃ (n : ℕ) (f : Fin n → (x ⟶ y))
          (t : Fin n → ℤ), Nonempty ((Shifted.oneSum (Shifted.shift w 0) :
            FormalSums.of (Shifted.mk ((toWebs m k).obj x)) ⟶
              FormalSums.of (Shifted.mk ((toWebs m k).obj y))) ≅
            ⟨Fin n, fun i => Shifted.Hom.mk ((toWebs m k).map (f i)) (t i)⟩)) := by
  let T := translation m k
  refine ⟨T.isLinear_toPseudofunctor, fun _ => rfl, fun {x y} => ⟨fun f g n => ?_,
    fun hy => ⟨fun f => T.map_val hy f,
    fun f g c hc => map₂_ladderTranslation _ _ hy hc,
    fun w => exists_sum_map_ladderTranslation _ _ w hy⟩⟩⟩
  let : Grading (Levels False k) := PresentedBicategory.grading AllWebs.Gen.degree
    fun _ _ _ _ h _ => AllWebs.relations_homogeneous h
  let := (FoamDiagrams m k).str.2.2.2.1
  exact T.bijOn_deg (map₂_ladderTranslation_mem_deg _ _ Sl2.relations_homogeneous)
    (.inr (.inr ⟨rfl, rfl, rfl, rfl⟩)) (fun _ _ => bijective_map₂_ladderTranslation _ _) f g n

/-- **The foams between ladders are those between their webs, where the sphere with three dots is
zero.** The 2-functor `FoamZeroDiagrams.toWebs m k` is the identity on sequences of labels, takes a
ladder to the web with the same rungs and a combination of elementary foams between ladders to the
same combination between their webs. It is `k`-linear and bijective on the 2-morphisms of every
degree, and every web is a direct sum of shifted ladders. -/
theorem FoamZeroDiagrams.bijOn_deg_toWebs :
    (toWebs m k).IsLinear k ∧
    (∀ x, (toWebs m k : Pseudofunctor (FoamZeroDiagrams m k) (AllWebs m True k)).obj x = x.1) ∧
    ∀ {x y : FoamZeroDiagrams m k},
      (∀ (f g : x ⟶ y) (n : ℤ), Set.BijOn (fun η : f ⟶ g => (toWebs m k).map₂ η)
        (Grading.deg f g n) (Grading.deg ((toWebs m k).map f) ((toWebs m k).map g) n)) ∧
      (y.1 ≠ none →
        (∀ f : x ⟶ y, ((toWebs m k).map f).hom.1 = f.1.map rungRow) ∧
        (∀ (f g : x ⟶ y) (c : Cell m k) (hc), ∃ h,
          ((toWebs m k).map₂ (PresentedBicategory.cell f g c hc)).hom =
            PresentedBicategory.cell _ _ (ladderCell k c) h) ∧
        ∀ w : (toWebs m k).obj x ⟶ (toWebs m k).obj y, ∃ (n : ℕ) (f : Fin n → (x ⟶ y))
          (t : Fin n → ℤ), Nonempty ((Shifted.oneSum (Shifted.shift w 0) :
            FormalSums.of (Shifted.mk ((toWebs m k).obj x)) ⟶
              FormalSums.of (Shifted.mk ((toWebs m k).obj y))) ≅
            ⟨Fin n, fun i => Shifted.Hom.mk ((toWebs m k).map (f i)) (t i)⟩)) := by
  let T := translation m k
  refine ⟨T.isLinear_toPseudofunctor, fun _ => rfl, fun {x y} => ⟨fun f g n => ?_,
    fun hy => ⟨fun f => T.map_val hy f,
    fun f g c hc => map₂_ladderTranslation _ _ hy hc,
    fun w => exists_sum_map_ladderTranslation _ _ w hy⟩⟩⟩
  let : Grading (Levels True k) := PresentedBicategory.grading AllWebs.Gen.degree
    fun _ _ _ _ h _ => AllWebs.relations_homogeneous h
  let := (FoamZeroDiagrams m k).str.2.2.2.1
  exact T.bijOn_deg (map₂_ladderTranslation_mem_deg _ _ relationsZero_homogeneous)
    (.inl (.inr (.inr ⟨rfl, rfl, rfl, rfl⟩)))
    (fun _ _ => bijective_map₂_ladderTranslation _ _) f g n

/-- **The 2-category of `sl_2` foams on ladders is the one on all webs.** The 2-functor
`Foam.toWebs m k`, from formal direct sums of shifted ladders to those of shifted webs, is a
`k`-linear biequivalence. It is the identity on sequences of labels. On each summand, with its
shift, and on each entry of a matrix it is `FoamDiagrams.toWebs m k`, which takes a ladder to its
web and elementary foams between ladders to those between their webs. -/
theorem Foam.isBiequivalence_toWebs :
    (toWebs m k : Pseudofunctor (Foam m k)
      (FormalSums (Shifted (AllWebs m False k)))).IsBiequivalence ∧
    (toWebs m k).IsLinear k ∧
    (∀ x, (toWebs m k).obj (⟨x⟩ : Shifted (FoamDiagrams m k)) =
      FormalSums.of (Shifted.mk ((FoamDiagrams.toWebs m k).obj x))) ∧
    ∀ {x y : Foam m k} (M N : x ⟶ y) (φ : M ⟶ N),
      (toWebs m k).map M =
        ⟨M.ι, fun i => Shifted.Hom.mk ((FoamDiagrams.toWebs m k).map (M.X i).1) (M.X i).2⟩ ∧
      ∀ i j, ((toWebs m k).map₂ φ i j).1 = (FoamDiagrams.toWebs m k).map₂ (φ i j).1 := by
  let : Grading (Levels False k) := PresentedBicategory.grading AllWebs.Gen.degree
    fun _ _ _ _ h _ => AllWebs.relations_homogeneous h
  let := (FoamDiagrams m k).str.2.2.2.1
  exact ⟨(FoamDiagrams.translation m k).isBiequivalence_completion
      (map₂_ladderTranslation_mem_deg _ _ Sl2.relations_homogeneous)
      (.inr (.inr ⟨rfl, rfl, rfl, rfl⟩)) (fun _ _ => bijective_map₂_ladderTranslation _ _)
      (exists_sum_map_ladderTranslation _ _),
    (FoamDiagrams.translation m k).isLinear_completion
      (map₂_ladderTranslation_mem_deg _ _ Sl2.relations_homogeneous) _ _,
    fun _ => rfl, fun {_ _} _ _ _ => ⟨rfl, fun _ _ => rfl⟩⟩

/-- **The 2-category of `sl_2` foams on ladders is the one on all webs, where the sphere with three
dots is zero.** The 2-functor `FoamZero.toWebs m k`, from formal direct sums of shifted ladders to
those of shifted webs, is a `k`-linear biequivalence. It is the identity on sequences of labels. On
each summand, with its shift, and on each entry of a matrix it is `FoamZeroDiagrams.toWebs m k`,
which takes a ladder to its web and elementary foams between ladders to those between their webs. -/
theorem FoamZero.toWebs_isBiequivalence :
    (toWebs m k : Pseudofunctor (FoamZero m k)
      (FormalSums (Shifted (AllWebs m True k)))).IsBiequivalence ∧
    (toWebs m k).IsLinear k ∧
    (∀ x, (toWebs m k).obj (⟨x⟩ : Shifted (FoamZeroDiagrams m k)) =
      FormalSums.of (Shifted.mk ((FoamZeroDiagrams.toWebs m k).obj x))) ∧
    ∀ {x y : FoamZero m k} (M N : x ⟶ y) (φ : M ⟶ N),
      (toWebs m k).map M =
        ⟨M.ι, fun i => Shifted.Hom.mk ((FoamZeroDiagrams.toWebs m k).map (M.X i).1) (M.X i).2⟩ ∧
      ∀ i j, ((toWebs m k).map₂ φ i j).1 = (FoamZeroDiagrams.toWebs m k).map₂ (φ i j).1 := by
  let : Grading (Levels True k) := PresentedBicategory.grading AllWebs.Gen.degree
    fun _ _ _ _ h _ => AllWebs.relations_homogeneous h
  let := (FoamZeroDiagrams m k).str.2.2.2.1
  exact ⟨(FoamZeroDiagrams.translation m k).isBiequivalence_completion
      (map₂_ladderTranslation_mem_deg _ _ relationsZero_homogeneous)
      (.inl (.inr (.inr ⟨rfl, rfl, rfl, rfl⟩))) (fun _ _ => bijective_map₂_ladderTranslation _ _)
      (exists_sum_map_ladderTranslation _ _),
    (FoamZeroDiagrams.translation m k).isLinear_completion
      (map₂_ladderTranslation_mem_deg _ _ relationsZero_homogeneous) _ _,
    fun _ => rfl, fun {_ _} _ _ _ => ⟨rfl, fun _ _ => rfl⟩⟩

end FoamCat.Sl2
