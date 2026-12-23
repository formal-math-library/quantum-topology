/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.InfinityCat.BilinearDomain.Segal
import Canon.Lemmas.InfinityCat.ModuleUnit.FibreTransformations
import Canon.Lemmas.InfinityCat.PartlyMarked.Members
import Canon.Lemmas.InfinityCat.PartlyMarked.PairFamily
import Canon.Lemmas.InfinityCat.PartlyMarked.Proofs.ProductFactors
import Canon.Lemmas.InfinityCat.RelativeLocalization.Transport
import Canon.Lemmas.FurtherNotions.SelfModule.Pairs

/-!
# The Segal condition for the family of a pair of modules

An object of the family of a pair of modules over a set with `n` points and some of the two marks is
a family of `n` objects of the algebra together with an object of the module of every mark.

## Main results

* `InfinityCat.PairFamily.isEquivalence_members`: the values of the family are the products of the
  members.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

/-- The map of a transformation on a family over one object is constant at the component. -/
theorem whiskerRight_comp_nerveHomotopy {J D : Type u} [Category.{0} J] [Category.{0} D]
    {S T : J ⥤ D} (α : S ⟶ T) {A B : SSet.{u}} {f : A ⟶ B} {g : B ⟶ nerve J} {j : J}
    (h : f ≫ g = SSet.const (nerveEquiv.symm j)) : f ▷ Δ[1] ≫ g ▷ Δ[1] ≫ nerveHomotopy α =
      snd A Δ[1] ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (α.app j)) := by
  rw [← comp_whiskerRight_assoc, h, const_whiskerRight_nerveHomotopy]

namespace PairFamily

open PartlyMarked

variable {V N M : SSet.{u}} {q : V ⟶ NFin.{u}} {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V}
  {sM : M ⟶ NMarked.{u} Unit} {rM : M ⟶ V} (F : PairFamily q sN rN sM rM)

/-- The family of objects of the algebra of an object of the family. -/
def toFamily (d : PartlyMarked.{u} (Fin 2)) :
    (fibre F.proj (nerveEquiv.symm d) : SSet.{u}) ⟶ fibre q (NFin.pt d.card) :=
  fibreMapOver (nerveMap collapse) F.toAlgebra F.toAlgebra_comp (nerveEquiv.symm d)

theorem toFamily_ι (d : PartlyMarked.{u} (Fin 2)) :
    F.toFamily d ≫ (fibre q (NFin.pt d.card)).ι = (fibre F.proj _).ι ≫ F.toAlgebra :=
  fibreMapOver_ι _ _ F.toAlgebra_comp _

/-- The objects without marks are the families of objects of the algebra. -/
def ofFamily (n : ℕ) :
    (fibre q (NFin.pt n) : SSet.{u}) ≅ (fibre F.proj (nerveEquiv.symm ⟨n, ∅⟩) : SSet.{u}) :=
  fibreIsoOfIsPullback F.isPullback_ofAlgebra (NFin.pt n)

theorem ofFamily_hom_ι (n : ℕ) : (F.ofFamily n).hom ≫ (fibre F.proj (nerveEquiv.symm ⟨n, ∅⟩)).ι =
    (fibre q (NFin.pt n)).ι ≫ F.ofAlgebra :=
  fibreIsoOfIsPullback_hom_ι F.isPullback_ofAlgebra (NFin.pt n)

theorem ofFamily_inv (n : ℕ) : (F.ofFamily n).inv = F.toFamily ⟨n, ∅⟩ := by
  refine ((Iso.hom_comp_eq_id _).1 ((cancel_mono (fibre q (NFin.pt n)).ι).1 ?_)).symm
  rw [Category.assoc, F.toFamily_ι ⟨n, ∅⟩, ← Category.assoc, F.ofFamily_hom_ι, Category.assoc,
    F.ofAlgebra_toAlgebra, Category.comp_id, Category.id_comp]

variable {F} in
/-- The values of the family are the products of the members if an object is a family of objects of
the algebra together with the members at the marks. -/
theorem isEquivalence_piSSetLift_of_marks (hq : IsSymmetricMonoidal q)
    {d : PartlyMarked.{u} (Fin 2)}
    {G : ∀ z : d.Pos, (fibre F.proj (nerveEquiv.symm d) : SSet.{u}) ⟶ member F.proj (color z)}
    (hG : IsMembers F.proj G)
    (h : IsEquivalence (lift (F.toFamily d)
      (piSSetLift fun a : {a // a ∈ d.marks} => G (.inr a)))) :
    IsEquivalence (piSSetLift (X := fun z : d.Pos => member F.proj (color z)) G) := by
  obtain ⟨f, hf, hf'⟩ := hq.segal d.card
  have := F.isCoCartesianFibration.1
  have := hq.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (fibre q (NFin.pt 1) : SSet.{u}) := quasicategory_fibre _ _
  have (c : Option (Fin 2)) : Quasicategory (member F.proj c) := quasicategory_fibre _ _
  refine isEquivalence_piSSetLift_sum (P := fun z : d.Pos => member F.proj (color z)) G
    (F.toFamily d) (f := fun i => f i ≫ (F.ofFamily 1).hom) ?_ (fun i => ?_) h
  · have := isIso_piSSetLift_comp fun _ : Fin d.card => F.ofFamily 1
    exact (isEquivalence_piSSetLift_of_pi_lift hf').comp (isEquivalence_of_isIso
      (piSSetLift fun i => piSSetProj i ≫ (F.ofFamily 1).hom))
  have e : (NFin.rho.{u} d.card i).edge =
      ((nerve.edgeMk (single (x := d) (.inl i))).map (nerveMap collapse)).edge := by
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    refine funext fun (j : Fin d.card) => ?_
    change (if j = i then some (0 : Fin 1) else none) =
      (if j = i then MarkedPos.elem (0 : Fin 1) else MarkedPos.base : MarkedPos (Fin 2) 1).elem?
    split_ifs <;> rfl
  obtain ⟨m, hm, h₀, h₁⟩ := hf i
  exact areNaturallyEquivalent_comp_hom (F.ofFamily 1) (F.ofFamily_inv 1)
    (FurtherNotions.areNaturallyEquivalent_comp_fibreMapOver hq.isCoCartesianFibration
      (nerveMap collapse) F.toAlgebra F.toAlgebra_comp F.isCoCartesianEdge_toAlgebra (hG (.inl i))
      (G := f i) ⟨m, e ▸ hm, h₀, h₁⟩)

/-- The objects with both marks are the pairs. -/
def ofPairs (n : ℕ) :
    (fibre (bilinearDomain.toBase sN rN sM rM) (NMarked.pt.{u} (ι := Fin 2) n) : SSet.{u}) ≅
      (fibre F.proj (nerveEquiv.symm ⟨n, Set.univ⟩) : SSet.{u}) :=
  fibreIsoOfIsPullback F.isPullback_ofPair (NMarked.pt n)

theorem ofPairs_hom_ι (n : ℕ) :
    (F.ofPairs n).hom ≫ (fibre F.proj (nerveEquiv.symm ⟨n, Set.univ⟩)).ι =
      (fibre (bilinearDomain.toBase sN rN sM rM) (NMarked.pt n)).ι ≫ F.ofPair :=
  fibreIsoOfIsPullback_hom_ι F.isPullback_ofPair (NMarked.pt n)

section Module

variable {X : SSet.{u}} {s : X ⟶ NMarked.{u} Unit} {r : X ⟶ V} {i : X ⟶ F.total} {a : Fin 2}
  (sq : IsPullback i s F.proj (nerveMap (ofMark a)))

/-- The objects with one mark are those of the module. -/
def ofModule (n : ℕ) :
    (fibre s (NMarked.pt n) : SSet.{u}) ≅ (fibre F.proj (nerveEquiv.symm ⟨n, {a}⟩) : SSet.{u}) :=
  fibreIsoOfIsPullback sq (NMarked.pt n)

theorem ofModule_hom_ι (n : ℕ) :
    (F.ofModule sq n).hom ≫ (fibre F.proj (nerveEquiv.symm ⟨n, {a}⟩)).ι =
      (fibre s (NMarked.pt n)).ι ≫ i :=
  fibreIsoOfIsPullback_hom_ι sq (NMarked.pt n)

theorem ofModule_toFamily (hi : i ≫ F.toAlgebra = r) (hr : r ≫ q = s ≫ NMarked.collapse) (n : ℕ) :
    (F.ofModule sq n).hom ≫ F.toFamily ⟨n, {a}⟩ =
      fibreMapOver NMarked.collapse r hr (NMarked.pt n) := by
  refine (cancel_mono (fibre q (NFin.pt n)).ι).1 ?_
  rw [Category.assoc, F.toFamily_ι ⟨n, {a}⟩, ← Category.assoc, F.ofModule_hom_ι, Category.assoc, hi]
  exact (fibreMapOver_ι _ _ hr _).symm

include sq in
/-- An object with one mark is a family of objects of the algebra with the member at the mark. -/
theorem isEquivalence_lift_toFamily (hi : i ≫ F.toAlgebra = r) (hM : IsCommutativeModule q s r)
    (n : ℕ) {H : (fibre F.proj (nerveEquiv.symm ⟨n, {a}⟩) : SSet.{u}) ⟶ member F.proj (some a)}
    (hH : IsAssociatedFunctor F.proj
      (nerve.edgeMk (single (x := ⟨n, {a}⟩) (.inr ⟨a, rfl⟩))) H) :
    IsEquivalence (lift (F.toFamily ⟨n, {a}⟩) H) := by
  obtain ⟨f, hf, hf'⟩ := hM.segal n
  let κ := F.ofModule sq n
  let κ₀ := F.ofModule sq 0
  have e : (nerveMap (ofMark a)).app _ (NMarked.forgetEdge Unit n).edge =
      (nerve.edgeMk (single (x := ⟨n, {a}⟩) (.inr ⟨a, rfl⟩))).edge := by
    refine ComposableArrows.ext₁ rfl rfl ?_
    exact Eq.trans rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have h := IsAssociatedFunctor.of_isPullback_named sq (NMarked.forgetEdge Unit n)
    (nerve.edgeMk (single (x := ⟨n, {a}⟩) (.inr ⟨a, rfl⟩))) e rfl rfl
    (e := κ) (F.ofModule_hom_ι sq n) (e' := κ₀) (F.ofModule_hom_ι sq 0) hH
  have := hM.isSymmetricMonoidal.isCoCartesianFibration.1
  have := hM.isCoCartesianFibration.1
  have : Quasicategory (fibre q (NFin.pt n) : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre s (NMarked.pt n) : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre s (NMarked.pt 0) : SSet.{u}) := quasicategory_fibre _ _
  exact isEquivalence_lift_of_isos κ κ₀ (F.ofModule_toFamily sq hi hM.comp_eq n)
    (hf.areNaturallyEquivalent hM.isCoCartesianFibration rfl h) hf'

include sq in
/-- A map from the pairs to a module, joined to them by a coCartesian transformation that loses the
other mark, computes the member at the mark of the module. -/
theorem exists_areNaturallyEquivalent_pair (hi : i ≫ F.toAlgebra = r)
    (hM : IsCommutativeModule q s r) {n : ℕ} {var : modulePairs sN rN sM rM ⟶ X}
    {keep : modulePairs sN rN sM rM ⊗ Δ[1] ⟶ F.total} (h₀ : ι₀ ≫ keep = F.ofPair)
    (h₁ : ι₁ ≫ keep = var ≫ i)
    (hp : keep ≫ F.proj =
      bilinearDomain.toBase sN rN sM rM ▷ Δ[1] ≫ nerveHomotopy (keepOnly a))
    (hk : ∀ x : (modulePairs sN rN sM rM) _⦋0⦌,
      IsCoCartesianEdge F.proj (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ keep)))
    {v : (fibre (bilinearDomain.toBase sN rN sM rM) (NMarked.pt.{u} (ι := Fin 2) n) : SSet.{u}) ⟶
      fibre s (NMarked.pt n)} (hv : v ≫ (fibre s (NMarked.pt n)).ι = (fibre _ _).ι ≫ var)
    {G : (fibre F.proj (nerveEquiv.symm ⟨n, Set.univ⟩) : SSet.{u}) ⟶ member F.proj (some a)}
    (hG : IsAssociatedFunctor F.proj
      (nerve.edgeMk (single (x := ⟨n, Set.univ⟩) (.inr ⟨a, trivial⟩))) G) :
    ∃ H : (fibre s (NMarked.pt n) : SSet.{u}) ⟶ member F.proj (some a),
      IsEquivalence (lift (fibreMapOver NMarked.collapse r hM.comp_eq (NMarked.pt n)) H) ∧
        AreNaturallyEquivalent ((F.ofPairs n).hom ≫ G) (v ≫ H) := by
  obtain ⟨K, hK⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration F.isCoCartesianFibration
    (nerve.edgeMk ((keepOnly.{u} a).app (MarkedFin.of n)))
  obtain ⟨H, hH⟩ : ∃ H : (fibre F.proj (nerveEquiv.symm ⟨n, {a}⟩) : SSet.{u}) ⟶
      member F.proj (some a), IsAssociatedFunctor F.proj
        (nerve.edgeMk (single (x := ⟨n, {a}⟩) (.inr ⟨a, rfl⟩))) H :=
    IsAssociatedFunctor.exists_of_isCoCartesianFibration F.isCoCartesianFibration _
  have := F.isCoCartesianFibration.1
  have := hM.isCoCartesianFibration.1
  have : Quasicategory (member F.proj (some a)) := quasicategory_fibre _ _
  have : Quasicategory (fibre s (NMarked.pt n) : SSet.{u}) := quasicategory_fibre _ _
  refine ⟨(F.ofModule sq n).hom ≫ H, ?_, ?_⟩
  · have h := (isEquivalence_of_isIso (F.ofModule sq n).hom).comp
      (F.isEquivalence_lift_toFamily sq hi hM n hH)
    rwa [comp_lift, F.ofModule_toFamily sq hi hM.comp_eq n] at h
  have hKH : AreNaturallyEquivalent (K ≫ H) G :=
    hK.areNaturallyEquivalent_comp F.isCoCartesianFibration (Hom.ext rfl) hH hG
  have hv' : AreNaturallyEquivalent ((F.ofPairs n).hom ≫ K) (v ≫ (F.ofModule sq n).hom) := by
    refine hK.areNaturallyEquivalent_comp_of_transformation F.isCoCartesianFibration
      (h := (fibre (bilinearDomain.toBase sN rN sM rM) (NMarked.pt n)).ι ▷ Δ[1] ≫ keep)
      ⟨?_, fun k => ?_⟩ ?_ ?_
    · rw [Category.assoc, hp]
      exact whiskerRight_comp_nerveHomotopy (keepOnly.{u} a) (j := MarkedFin.of n)
        (fibre_ι_comp _ _)
    · rw [lift_whiskerRight_assoc, const_comp]
      exact hk _
    · rw [ι₀_comp_assoc, h₀]
      exact (F.ofPairs_hom_ι n).symm
    · rw [ι₁_comp_assoc, h₁, ← Category.assoc, ← hv, Category.assoc]
      exact (congrArg (v ≫ ·) (F.ofModule_hom_ι sq n).symm).trans (Category.assoc _ _ _).symm
  exact (hKH.symm.comp_left (F.ofPairs n).hom).trans (hv'.comp_right H)

end Module

/-- An object with both marks is a family of objects of the algebra with the two members. -/
theorem isEquivalence_lift_toFamily_pair (hN : IsCommutativeModule q sN rN)
    (hM : IsCommutativeModule q sM rM) {n : ℕ} {G : ∀ a : Fin 2,
      (fibre F.proj (nerveEquiv.symm ⟨n, Set.univ⟩) : SSet.{u}) ⟶ member F.proj (some a)}
    (hG : ∀ a, IsAssociatedFunctor F.proj
      (nerve.edgeMk (single (x := ⟨n, Set.univ⟩) (.inr ⟨a, trivial⟩))) (G a)) :
    IsEquivalence (lift (F.toFamily ⟨n, Set.univ⟩) (lift (G 0) (G 1))) := by
  obtain ⟨H, hH, e⟩ := F.exists_areNaturallyEquivalent_pair F.isPullback_ofFst F.ofFst_toAlgebra hN
    F.ι₀_keepFst F.ι₁_keepFst F.keepFst_proj F.isCoCartesianEdge_keepFst
    (bilinearDomain.fstFibre_ι sN rN sM rM n) (hG 0)
  obtain ⟨H', hH', e'⟩ := F.exists_areNaturallyEquivalent_pair F.isPullback_ofSnd F.ofSnd_toAlgebra
    hM F.ι₀_keepSnd F.ι₁_keepSnd F.keepSnd_proj F.isCoCartesianEdge_keepSnd
    (bilinearDomain.sndFibre_ι sN rN sM rM n) (hG 1)
  have := F.isCoCartesianFibration.1
  have (c : Option (Fin 2)) : Quasicategory (member F.proj c) := quasicategory_fibre _ _
  have h := bilinearDomain.isEquivalence_fibre n hN.comp_eq hM hH hH'
  have := h.1
  have := hM.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory (fibre q (NFin.pt n) : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (member F.proj (some 0) ⊗ member F.proj (some 1)) :=
    quasicategory_tensorObj _ _
  have ht : (F.ofPairs n).hom ≫ F.toFamily ⟨n, Set.univ⟩ =
      fibreMapOver NMarked.collapse (bilinearDomain.toAlgebra sN rN sM rM)
        (bilinearDomain.toAlgebra_comp hN.comp_eq) (NMarked.pt n) := by
    refine (cancel_mono (fibre q (NFin.pt n)).ι).1 ?_
    rw [Category.assoc, F.toFamily_ι ⟨n, Set.univ⟩, ← Category.assoc, F.ofPairs_hom_ι,
      Category.assoc, F.ofPair_toAlgebra]
    exact (fibreMapOver_ι _ _ (bilinearDomain.toAlgebra_comp hN.comp_eq) _).symm
  refine isEquivalence_lift_of_isos (F.ofPairs n) (Iso.refl _) ht ?_ h
  rw [Iso.refl_inv, Category.comp_id, comp_lift]
  exact (e'.symm.lift _).trans (e.symm.lift_left _)

/-- The values of the family are the products of the members. -/
theorem isEquivalence_members (hN : IsCommutativeModule q sN rN) (hM : IsCommutativeModule q sM rM)
    {d : PartlyMarked.{u} (Fin 2)}
    {G : ∀ z : d.Pos, (fibre F.proj (nerveEquiv.symm d) : SSet.{u}) ⟶ member F.proj (color z)}
    (hG : IsMembers F.proj G) :
    IsEquivalence (piSSetLift (X := fun z : d.Pos => member F.proj (color z)) G) := by
  refine isEquivalence_piSSetLift_of_marks hM.isSymmetricMonoidal hG ?_
  obtain ⟨n, A⟩ := d
  have := F.isCoCartesianFibration.1
  have := hM.isSymmetricMonoidal.isCoCartesianFibration.1
  have (c : Option (Fin 2)) : Quasicategory (member F.proj c) := quasicategory_fibre _ _
  have : Quasicategory (fibre q (NFin.pt n) : SSet.{u}) := quasicategory_fibre _ _
  rcases A.subsingleton_or_nontrivial with h | ⟨x, hx, y, hy, hxy⟩
  · obtain rfl | ⟨a, rfl⟩ := h.eq_empty_or_singleton
    · have : Quasicategory (fibre F.proj (nerveEquiv.symm ⟨n, ∅⟩) : SSet.{u}) :=
        quasicategory_fibre _ _
      exact isEquivalence_lift_empty
        (F.ofFamily_inv n ▸ isEquivalence_of_isIso (F.ofFamily n).inv) fun b => G (.inr b)
    · refine isEquivalence_lift_singleton ?_
      fin_cases a
      · exact F.isEquivalence_lift_toFamily F.isPullback_ofFst F.ofFst_toAlgebra hN n
          (hG (.inr ⟨0, rfl⟩))
      · exact F.isEquivalence_lift_toFamily F.isPullback_ofSnd F.ofSnd_toAlgebra hM n
          (hG (.inr ⟨1, rfl⟩))
  · obtain rfl : A = Set.univ := Set.eq_univ_of_forall fun z => by
      have h : ∀ x y z : Fin 2, x ≠ y → z = x ∨ z = y := by decide
      obtain rfl | rfl := h x y z hxy
      exacts [hx, hy]
    exact isEquivalence_lift_univ (g := fun b => G (.inr b))
      (F.isEquivalence_lift_toFamily_pair hN hM (G := fun a => G (.inr ⟨a, trivial⟩)) fun a =>
        hG (.inr ⟨a, trivial⟩))

end PairFamily

end InfinityCat
