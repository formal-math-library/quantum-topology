/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.BilinearDomain.Segal
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.PartlyMarked.ModuleObjects

/-!
# The family of two modules

Let `N` and `M` be modules over a symmetric monoidal infinity-category.  The fibre product of their
families over the finite sets with some of two marked points consists of the objects of the algebra
with an object of each module whose mark is left.  It is the algebra over the sets without marks,
each module over those with its mark, and consists of the pairs of objects over those with both.

## Main definitions

* `InfinityCat.PartlyMarked.pairTotal hN hM`: the fibre product.
* `InfinityCat.PartlyMarked.pairFamily hN hM`: the family with its parts.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

noncomputable section

namespace InfinityCat.PartlyMarked

variable {V N M Z : SSet.{u}} {q : V ⟶ NFin.{u}} {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V}
  {sM : M ⟶ NMarked.{u} Unit} {rM : M ⟶ V}

section Variables

variable (sN rN sM rM)

/-- The first member of a pair keeps the first mark. -/
theorem fstVar_comp : bilinearDomain.fstVar sN rN sM rM ≫ sN =
    bilinearDomain.toBase sN rN sM rM ≫ NMarked.relabel (onlyMark 0) :=
  bilinearDomain.fstVar_comp sN rN sM rM

/-- The second member of a pair keeps the second mark. -/
theorem sndVar_comp : bilinearDomain.sndVar sN rN sM rM ≫ sM =
    bilinearDomain.toBase sN rN sM rM ≫ NMarked.relabel (onlyMark 1) :=
  bilinearDomain.sndVar_comp sN rN sM rM

/-- The image of a pair in the algebra is that of its first member. -/
theorem fstVar_comp_algebra :
    bilinearDomain.fstVar sN rN sM rM ≫ rN = bilinearDomain.toAlgebra sN rN sM rM :=
  rfl

end Variables

variable (hN : IsCommutativeModule q sN rN) (hM : IsCommutativeModule q sM rM)

/-- The objects of the algebra with those of each module whose mark is left. -/
abbrev pairTotal : SSet.{u} :=
  pullback (moduleFamily.toAlgebra (onlyMark (0 : Fin 2)) hN)
    (moduleFamily.toAlgebra (onlyMark (1 : Fin 2)) hM)

namespace pairTotal

/-- The map to the algebra. -/
def toAlgebraOver : pairTotal hN hM ⟶ algebraOver q (Fin 2) :=
  pullback.fst _ _ ≫ moduleFamily.toAlgebra _ hN

/-- CoCartesian edges of the algebra lift. -/
theorem liftsCoCartesianEdges :
    LiftsCoCartesianEdges q (pullback.fst q (toFin (Fin 2))) (toAlgebraOver hN hM) :=
  .comp ((moduleFamily.liftsCoCartesianEdges _ hM).of_isPullback (.flip (.of_hasPullback _ _)))
    (moduleFamily.liftsCoCartesianEdges _ hN)

/-- The objects without marks. -/
def ofAlgebra : V ⟶ pairTotal hN hM :=
  pullback.lift (moduleFamily.ofAlgebra (algebraOver.not_keeps_ofPointed q _))
    (moduleFamily.ofAlgebra (algebraOver.not_keeps_ofPointed q _))
    (by rw [moduleFamily.ofAlgebra_toAlgebra, moduleFamily.ofAlgebra_toAlgebra])

/-- The objects with the first mark. -/
def ofFst : N ⟶ pairTotal hN hM :=
  pullback.lift (moduleFamily.ofMark hN 0)
    (moduleFamily.ofAlgebra (algebraOver.not_keeps_ofMark hN.comp_eq (a := 0) (by decide)))
    (by rw [moduleFamily.ofAlgebra_toAlgebra, moduleFamily.ofMark_toAlgebra])

/-- The objects with the second mark. -/
def ofSnd : M ⟶ pairTotal hN hM :=
  pullback.lift
    (moduleFamily.ofAlgebra (algebraOver.not_keeps_ofMark hM.comp_eq (a := 1) (by decide)))
    (moduleFamily.ofMark hM 1)
    (by rw [moduleFamily.ofAlgebra_toAlgebra, moduleFamily.ofMark_toAlgebra])

/-- The objects with both marks. -/
def ofPair : modulePairs sN rN sM rM ⟶ pairTotal hN hM :=
  pullback.lift
    (moduleFamily.ofMarked hN (bilinearDomain.toAlgebra_comp hN.comp_eq)
      (fstVar_comp sN rN sM rM) (fstVar_comp_algebra sN rN sM rM))
    (moduleFamily.ofMarked hM (bilinearDomain.toAlgebra_comp hN.comp_eq)
      (sndVar_comp sN rN sM rM) (bilinearDomain.sndVar_comp_algebra sN rN sM rM))
    (by rw [moduleFamily.ofMarked_toAlgebra, moduleFamily.ofMarked_toAlgebra])

/-- A pair while all marks but one are lost. -/
def loseOthers (a : Fin 2) : modulePairs sN rN sM rM ⊗ Δ[1] ⟶ pairTotal hN hM :=
  pullback.lift
    (moduleFamily.loseOthers hN (bilinearDomain.toAlgebra_comp hN.comp_eq)
      (fstVar_comp sN rN sM rM) (fstVar_comp_algebra sN rN sM rM) a)
    (moduleFamily.loseOthers hM (bilinearDomain.toAlgebra_comp hN.comp_eq)
      (sndVar_comp sN rN sM rM) (bilinearDomain.sndVar_comp_algebra sN rN sM rM) a)
    (by rw [moduleFamily.loseOthers_toAlgebra, moduleFamily.loseOthers_toAlgebra])

variable {hN hM} in
/-- The objects of the algebra and of the two modules determine a map to the family of pairs. -/
theorem ext_hasObjects {a b : Z ⟶ pairTotal hN hM} {f : Z ⟶ N} {g : Z ⟶ M}
    (hf : moduleFamily.HasObjects (a ≫ pullback.fst _ _) f)
    (hf' : moduleFamily.HasObjects (b ≫ pullback.fst _ _) f)
    (hg : moduleFamily.HasObjects (a ≫ pullback.snd _ _) g)
    (hg' : moduleFamily.HasObjects (b ≫ pullback.snd _ _) g)
    (h : a ≫ toAlgebraOver hN hM = b ≫ toAlgebraOver hN hM) : a = b := by
  refine pullback.hom_ext (hf.hom_ext hf' ?_) (hg.hom_ext hg' ?_)
  · rw [Category.assoc, Category.assoc]
    exact h
  · rw [Category.assoc, Category.assoc, ← pullback.condition]
    exact h

/-- The pairs are the part over the sets with both marks. -/
theorem isPullback_ofPair : IsPullback (ofPair hN hM) (bilinearDomain.toBase sN rN sM rM)
    (toAlgebraOver hN hM ≫ pullback.snd _ _) (fromMarked (Fin 2)) := by
  have hA : ofPair hN hM ≫ toAlgebraOver hN hM =
      algebraOver.ofMarked (bilinearDomain.toAlgebra_comp hN.comp_eq) := by
    rw [toAlgebraOver, ofPair, pullback.lift_fst_assoc]
    rfl
  have hw : ofPair hN hM ≫ toAlgebraOver hN hM ≫ pullback.snd _ _ =
      bilinearDomain.toBase sN rN sM rM ≫ fromMarked (Fin 2) := by
    rw [reassoc_of% hA, algebraOver.ofMarked, pullback.lift_snd]
  have h₁ : moduleFamily.HasObjects (ofPair hN hM ≫ pullback.fst _ _)
      (bilinearDomain.fstVar sN rN sM rM) := by
    rw [ofPair, pullback.lift_fst]
    exact moduleFamily.hasObjects_ofMarked _ _ _ _
  have h₂ : moduleFamily.HasObjects (ofPair hN hM ≫ pullback.snd _ _)
      (bilinearDomain.sndVar sN rN sM rM) := by
    rw [ofPair, pullback.lift_snd]
    exact moduleFamily.hasObjects_ofMarked _ _ _ _
  refine IsPullback.mk' hw (fun Z x y h h' => ?_) fun Z a b h => ?_
  · have hx : x ≫ ofPair hN hM ≫ toAlgebraOver hN hM ≫ pullback.snd _ _ =
        x ≫ bilinearDomain.toBase sN rN sM rM ≫ fromMarked (Fin 2) := congrArg (x ≫ ·) hw
    refine bilinearDomain.hom_ext ?_ ?_ h'
    · refine (h₁.comp x).unique (f' := y ≫ bilinearDomain.fstVar sN rN sM rM) ?_
        (x ≫ bilinearDomain.toBase sN rN sM rM ≫ nerveMap (withMarks _)) ?_
      · rw [reassoc_of% h]
        exact h₁.comp y
      · rw [Category.assoc, Category.assoc]
        exact hx
    · refine (h₂.comp x).unique (f' := y ≫ bilinearDomain.sndVar sN rN sM rM) ?_
        (x ≫ bilinearDomain.toBase sN rN sM rM ≫ nerveMap (withMarks _)) ?_
      · rw [reassoc_of% h]
        exact h₂.comp y
      · rw [Category.assoc, Category.assoc, ← pullback.condition_assoc]
        exact hx
  · obtain ⟨f, hf₁, hf₂, hf₃⟩ := moduleFamily.exists_hasObjects (a ≫ pullback.fst _ _)
      (b ≫ nerveMap (withMarks _)) ((Category.assoc _ _ _).trans h)
    obtain ⟨g, hg₁, hg₂, hg₃⟩ := moduleFamily.exists_hasObjects (a ≫ pullback.snd _ _)
      (b ≫ nerveMap (withMarks _)) (by
        rw [Category.assoc, ← pullback.condition_assoc]
        exact h)
    have hfg : f ≫ rN = g ≫ rM := by
      rw [hf₂, hg₂, Category.assoc, Category.assoc, pullback.condition_assoc]
    replace hf₁ : f ≫ sN = b ≫ NMarked.relabel NMarked.keepFst := hf₁
    replace hg₁ : g ≫ sM = b ≫ NMarked.relabel NMarked.keepSnd := hg₁
    refine ⟨bilinearDomain.pair f g b hf₁ hg₁ hfg, ?_, bilinearDomain.pair_toBase⟩
    refine ext_hasObjects (f := f) (g := g) ?_ hf₃ ?_ hg₃ (pullback.hom_ext ?_ ?_)
    · have := h₁.comp (bilinearDomain.pair f g b hf₁ hg₁ hfg)
      rwa [bilinearDomain.pair_fstVar, ← Category.assoc] at this
    · have := h₂.comp (bilinearDomain.pair f g b hf₁ hg₁ hfg)
      rwa [bilinearDomain.pair_sndVar, ← Category.assoc] at this
    · rw [Category.assoc, Category.assoc, reassoc_of% hA, algebraOver.ofMarked, pullback.lift_fst,
        bilinearDomain.pair_toAlgebra, hf₂, Category.assoc, toAlgebraOver, Category.assoc,
        Category.assoc]
    · rw [Category.assoc, Category.assoc, hw, Category.assoc, h, bilinearDomain.pair_toBase_assoc]

/-- The first module is the part over the sets with the first mark. -/
theorem isPullback_ofFst : IsPullback (ofFst hN hM) sN
    (toAlgebraOver hN hM ≫ pullback.snd _ _) (fromMark 0) := by
  have sq := IsPullback.of_hasPullback (moduleFamily.toAlgebra (onlyMark (0 : Fin 2)) hN)
    (moduleFamily.toAlgebra (onlyMark (1 : Fin 2)) hM)
  have := moduleFamily.isPullback_ofMark (by decide) sq (k := ofFst hN hM) (pullback.lift_fst _ _ _)
  rwa [← Category.assoc] at this

/-- The second module is the part over the sets with the second mark. -/
theorem isPullback_ofSnd : IsPullback (ofSnd hN hM) sM
    (toAlgebraOver hN hM ≫ pullback.snd _ _) (fromMark 1) := by
  have sq := IsPullback.of_hasPullback (moduleFamily.toAlgebra (onlyMark (0 : Fin 2)) hN)
    (moduleFamily.toAlgebra (onlyMark (1 : Fin 2)) hM)
  have := moduleFamily.isPullback_ofMark (by decide) sq.flip (k := ofSnd hN hM)
    (pullback.lift_snd _ _ _)
  rwa [← pullback.condition_assoc, ← Category.assoc] at this

/-- The algebra is the part over the sets without marks. -/
theorem isPullback_ofAlgebra : IsPullback (ofAlgebra hN hM) q
    (toAlgebraOver hN hM ≫ pullback.snd _ _) (fromFin (Fin 2)) := by
  have hA : ofAlgebra hN hM ≫ toAlgebraOver hN hM = algebraOver.ofPointed q (Fin 2) := by
    rw [ofAlgebra, toAlgebraOver, pullback.lift_fst_assoc, moduleFamily.ofAlgebra_toAlgebra]
  have h₁ : ofAlgebra hN hM ≫ toAlgebraOver hN hM ≫ pullback.fst _ _ = 𝟙 V := by
    rw [reassoc_of% hA, algebraOver.ofPointed, pullback.lift_fst]
  have hw : ofAlgebra hN hM ≫ toAlgebraOver hN hM ≫ pullback.snd _ _ = q ≫ fromFin (Fin 2) := by
    rw [reassoc_of% hA, algebraOver.ofPointed, pullback.lift_snd]
  refine IsPullback.mk' hw (fun Z x y h _ => ?_) fun Z x y h => ?_
  · rw [← Category.comp_id x, ← h₁, reassoc_of% h, h₁, Category.comp_id]
  · have hv : x ≫ toAlgebraOver hN hM ≫ pullback.fst _ _ ≫ q = y := by
      rw [pullback.condition, reassoc_of% h, fromFin_toFin, Category.comp_id]
    let f := x ≫ toAlgebraOver hN hM ≫ pullback.fst _ _
    have hf : f ≫ q = y := by rw [Category.assoc, Category.assoc, hv]
    have hA' : x ≫ toAlgebraOver hN hM = f ≫ algebraOver.ofPointed q (Fin 2) := by
      refine pullback.hom_ext ?_ ?_
      · rw [algebraOver.ofPointed, Category.assoc f, pullback.lift_fst, Category.comp_id,
          Category.assoc]
      · rw [algebraOver.ofPointed, Category.assoc f, pullback.lift_snd, Category.assoc, h,
          reassoc_of% hf]
    have hg (b : Fin 2) (z : Z _⦋0⦌) := algebraOver.not_keeps_ofPointed q b (f.app _ z)
    have hA'' : (f ≫ ofAlgebra hN hM) ≫ toAlgebraOver hN hM =
        f ≫ algebraOver.ofPointed q (Fin 2) := by rw [Category.assoc, hA]
    refine ⟨f, pullback.hom_ext ?_ ?_, hf⟩
    · refine (moduleFamily.eq_ofAlgebra (g := f ≫ algebraOver.ofPointed q (Fin 2)) ?_ (hg 0)).trans
        (moduleFamily.eq_ofAlgebra (g := f ≫ algebraOver.ofPointed q (Fin 2)) ?_ (hg 0)).symm
      · rw [Category.assoc]
        exact hA''
      · rw [Category.assoc]
        exact hA'
    · refine (moduleFamily.eq_ofAlgebra (g := f ≫ algebraOver.ofPointed q (Fin 2)) ?_ (hg 1)).trans
        (moduleFamily.eq_ofAlgebra (g := f ≫ algebraOver.ofPointed q (Fin 2)) ?_ (hg 1)).symm
      · rw [Category.assoc, ← pullback.condition]
        exact hA''
      · rw [Category.assoc, ← pullback.condition]
        exact hA'

/-- The image in the algebra while marks are lost. -/
theorem loseOthers_toAlgebraOver (a : Fin 2) : loseOthers hN hM a ≫ toAlgebraOver hN hM =
    algebraOver.loseOthers (bilinearDomain.toAlgebra_comp hN.comp_eq) a := by
  rw [loseOthers, toAlgebraOver, pullback.lift_fst_assoc, moduleFamily.loseOthers_toAlgebra]

/-- Losing marks is coCartesian. -/
theorem isCoCartesianEdge_loseOthers (a : Fin 2) (x : (modulePairs sN rN sM rM) _⦋0⦌) :
    IsCoCartesianEdge (toAlgebraOver hN hM ≫ pullback.snd _ _)
      (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ loseOthers hN hM a)) := by
  rw [component_eq_app_σ]
  let z : (modulePairs sN rN sM rM ⊗ Δ[1]) _⦋1⦌ :=
    ((modulePairs sN rN sM rM).σ 0 x, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
  have h₁ : IsCoCartesianEdge (moduleFamily.toAlgebra (onlyMark (0 : Fin 2)) hN)
      ((loseOthers hN hM a ≫ pullback.fst _ _).app _ z) := by
    rw [loseOthers, pullback.lift_fst]
    exact (moduleFamily.hasObjects_loseOthers hN _ _ _ a).isCoCartesianEdge
      (σ_naturality_apply (bilinearDomain.fstVar sN rN sM rM) 0 x)
  have h₂ : IsCoCartesianEdge (moduleFamily.toAlgebra (onlyMark (1 : Fin 2)) hM)
      ((loseOthers hN hM a ≫ pullback.snd _ _).app _ z) := by
    rw [loseOthers, pullback.lift_snd]
    exact (moduleFamily.hasObjects_loseOthers hM _ _ _ a).isCoCartesianEdge
      (σ_naturality_apply (bilinearDomain.sndVar sN rN sM rM) 0 x)
  refine LiftsCoCartesianEdges.isCoCartesianEdge_comp (IsCoCartesianEdge.comp_of_app
    (.of_isPullback (IsPullback.of_hasPullback _ _).flip h₂) h₁) ?_
  have hA : loseOthers hN hM a ≫ toAlgebraOver hN hM ≫ pullback.fst _ _ =
      fst _ _ ≫ bilinearDomain.toAlgebra sN rN sM rM := by
    rw [reassoc_of% loseOthers_toAlgebraOver hN hM a, algebraOver.loseOthers, pullback.lift_fst]
  refine (congrArg (IsCoCartesianEdge q) (congrArg (fun φ => φ.app _ z) hA)).mpr ?_
  refine (congrArg (IsCoCartesianEdge q)
    (σ_naturality_apply (bilinearDomain.toAlgebra sN rN sM rM) 0 x)).mpr ?_
  exact isCoCartesianEdge_σ_zero hN.isSymmetricMonoidal.isCoCartesianFibration.1 _

/-- At the start no mark is lost. -/
theorem ι₀_loseOthers (a : Fin 2) : ι₀ ≫ loseOthers hN hM a = ofPair hN hM := by
  refine pullback.hom_ext ?_ ?_
  · rw [loseOthers, ofPair, Category.assoc, pullback.lift_fst, pullback.lift_fst,
      moduleFamily.ι₀_loseOthers]
  · rw [loseOthers, ofPair, Category.assoc, pullback.lift_snd, pullback.lift_snd,
      moduleFamily.ι₀_loseOthers]

/-- If the second mark is lost, a pair goes to its first member. -/
theorem ι₁_loseOthers_zero :
    ι₁ ≫ loseOthers hN hM 0 = bilinearDomain.fstVar sN rN sM rM ≫ ofFst hN hM := by
  refine pullback.hom_ext ?_ ?_
  · rw [loseOthers, ofFst, Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst,
      moduleFamily.ι₁_loseOthers]
  · rw [loseOthers, ofFst, Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd]
    have hg (z : (modulePairs sN rN sM rM) _⦋0⦌) := algebraOver.not_keeps_ofMark hN.comp_eq
      (a := 0) (b := (1 : Fin 2)) (by decide) ((bilinearDomain.fstVar sN rN sM rM).app _ z)
    let g := bilinearDomain.fstVar sN rN sM rM ≫ algebraOver.ofMark hN.comp_eq (0 : Fin 2)
    refine (moduleFamily.eq_ofAlgebra (g := g) ?_ hg).trans
      (moduleFamily.eq_ofAlgebra (g := g) ?_ hg).symm
    · rw [Category.assoc, moduleFamily.loseOthers_toAlgebra]
      exact algebraOver.ι₁_loseOthers hN.comp_eq _ (fstVar_comp sN rN sM rM) rfl
    · rw [Category.assoc, moduleFamily.ofAlgebra_toAlgebra]

/-- If the first mark is lost, a pair goes to its second member. -/
theorem ι₁_loseOthers_one :
    ι₁ ≫ loseOthers hN hM 1 = bilinearDomain.sndVar sN rN sM rM ≫ ofSnd hN hM := by
  refine pullback.hom_ext ?_ ?_
  · rw [loseOthers, ofSnd, Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst]
    have hg (z : (modulePairs sN rN sM rM) _⦋0⦌) := algebraOver.not_keeps_ofMark hM.comp_eq
      (a := 1) (b := (0 : Fin 2)) (by decide) ((bilinearDomain.sndVar sN rN sM rM).app _ z)
    let g := bilinearDomain.sndVar sN rN sM rM ≫ algebraOver.ofMark hM.comp_eq (1 : Fin 2)
    refine (moduleFamily.eq_ofAlgebra (g := g) ?_ hg).trans
      (moduleFamily.eq_ofAlgebra (g := g) ?_ hg).symm
    · rw [Category.assoc, moduleFamily.loseOthers_toAlgebra]
      exact algebraOver.ι₁_loseOthers hM.comp_eq _ (sndVar_comp sN rN sM rM)
        (bilinearDomain.sndVar_comp_algebra sN rN sM rM)
    · rw [Category.assoc, moduleFamily.ofAlgebra_toAlgebra]
  · rw [loseOthers, ofSnd, Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd,
      moduleFamily.ι₁_loseOthers]

end pairTotal

open pairTotal in
/-- The family of a pair of modules. -/
def pairFamily : PairFamily q sN rN sM rM where
  total := pairTotal hN hM
  proj := toAlgebraOver hN hM ≫ pullback.snd _ _
  isCoCartesianFibration := (liftsCoCartesianEdges hN hM).isCoCartesianFibration
    hN.isSymmetricMonoidal.isCoCartesianFibration
  toAlgebra := toAlgebraOver hN hM ≫ pullback.fst _ _
  toAlgebra_comp := by
    rw [Category.assoc, pullback.condition, Category.assoc]
    rfl
  isCoCartesianEdge_toAlgebra _ := (liftsCoCartesianEdges hN hM).isCoCartesianEdge_fst
    hN.isSymmetricMonoidal.isCoCartesianFibration
  ofAlgebra := ofAlgebra hN hM
  isPullback_ofAlgebra := isPullback_ofAlgebra hN hM
  ofAlgebra_toAlgebra := by
    rw [ofAlgebra, toAlgebraOver, Category.assoc, pullback.lift_fst_assoc,
      moduleFamily.ofAlgebra_toAlgebra_assoc, algebraOver.ofPointed, pullback.lift_fst]
  ofFst := ofFst hN hM
  isPullback_ofFst := isPullback_ofFst hN hM
  ofFst_toAlgebra := by
    rw [ofFst, toAlgebraOver, Category.assoc, pullback.lift_fst_assoc,
      moduleFamily.ofMark_toAlgebra_assoc, algebraOver.ofMark, pullback.lift_fst]
  ofSnd := ofSnd hN hM
  isPullback_ofSnd := isPullback_ofSnd hN hM
  ofSnd_toAlgebra := by
    rw [ofSnd, toAlgebraOver, Category.assoc, pullback.lift_fst_assoc,
      moduleFamily.ofAlgebra_toAlgebra_assoc, algebraOver.ofMark, pullback.lift_fst]
  ofPair := ofPair hN hM
  isPullback_ofPair := isPullback_ofPair hN hM
  ofPair_toAlgebra := by
    rw [ofPair, toAlgebraOver, Category.assoc, pullback.lift_fst_assoc,
      moduleFamily.ofMarked_toAlgebra_assoc, algebraOver.ofMarked, pullback.lift_fst]
  keepFst := pairTotal.loseOthers hN hM 0
  ι₀_keepFst := ι₀_loseOthers hN hM 0
  ι₁_keepFst := ι₁_loseOthers_zero hN hM
  keepFst_proj := by
    rw [reassoc_of% loseOthers_toAlgebraOver hN hM 0, algebraOver.loseOthers, pullback.lift_snd]
    rfl
  isCoCartesianEdge_keepFst := isCoCartesianEdge_loseOthers hN hM 0
  keepSnd := pairTotal.loseOthers hN hM 1
  ι₀_keepSnd := ι₀_loseOthers hN hM 1
  ι₁_keepSnd := ι₁_loseOthers_one hN hM
  keepSnd_proj := by
    rw [reassoc_of% loseOthers_toAlgebraOver hN hM 1, algebraOver.loseOthers, pullback.lift_snd]
    rfl
  isCoCartesianEdge_keepSnd := isCoCartesianEdge_loseOthers hN hM 1

end InfinityCat.PartlyMarked
