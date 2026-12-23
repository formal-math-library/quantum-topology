/-
Loops in the top dimension, at equivalent objects.
-/
import Canon.FusionFieldTheory.Proofs.Core.Endpoints
import Canon.Lemmas.HigherCat.BoundaryFillingInvariance
import Canon.Lemmas.FurtherProofs.WittPowers.Basic

/-!
# Loops at equivalent objects

A levelwise weak equivalence of complete fold Segal spaces changes neither the automorphisms of an
object nor the homotopy of its loops. Equivalent objects are the two ends of a path, and evaluation
of paths at either end is such a map, so the loops at equivalent objects have the same homotopy.

* `FurtherProofs.WittPowers.HasOnlyTopLoops.of_isEquivalentObj`
-/

open CategoryTheory HigherCat NUpleSimplicialSpace Simplicial Opposite FusionFieldTheory.Core

noncomputable section

namespace FurtherProofs.WittPowers

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{0} (n + 1)} {f : X ⟶ Y}

/-- A levelwise weak equivalence gives an equivalence of homotopy categories. -/
theorem isEquivalence_map_of_isWeakEquivalence (hX : IsCompleteNFoldSegal X)
    (hY : IsCompleteNFoldSegal Y) (hf : ∀ M, IsWeakEquivalence (f.app M)) :
    (hoCat.map f).IsEquivalence :=
  HoCatSanity.hoCat.map_isEquivalence_of_isNFoldSegal hX.1 hY.1 _
    (isDwyerKanEquivalence_of_forall_isWeakEquivalence _ (fun N => hX.2.1 N.unop)
      (fun N => hY.2.1 N.unop) hf)

/-- A levelwise weak equivalence preserves and reflects the triviality of automorphisms. -/
theorem hasTrivialAutomorphisms_objMap_iff (hX : IsCompleteNFoldSegal X)
    (hY : IsCompleteNFoldSegal Y) (hf : ∀ M, IsWeakEquivalence (f.app M)) (x : X.Obj) :
    HasTrivialAutomorphisms Y (objMap f x) ↔ HasTrivialAutomorphisms X x := by
  have := isEquivalence_map_of_isWeakEquivalence hX hY hf
  let F := homSpaceMap f x x
  have hbij : Function.Bijective (SSet.mapπ₀ (F.app (op (zeroIndex n)))) :=
    (isWeakEquivalence_homSpaceMapOfEq_app f rfl rfl (fun N => hX.2.1 N.unop)
      (fun N => hY.2.1 N.unop) hf _).bijective_mapπ₀
  have hF : ∀ g : (X.homSpace x x).Obj, SSet.mapπ₀ (F.app (op (zeroIndex n))) (SSet.π₀.mk g) =
      SSet.π₀.mk (objMap F g) := fun g => SSet.mapπ₀_mk _ _
  have hid : objMap F (X.idHom x) = Y.idHom (objMap f x) := objMap_homSpaceMap_idHom f x
  have hiso : ∀ g : (X.homSpace x x).Obj,
      IsIso (hoCat.homMk (objMap F g)) ↔ IsIso (hoCat.homMk g) := fun g => by
    rw [← HoCatSanity.hoCat.map_map_homMk]
    exact isIso_iff_of_reflects_iso _ (hoCat.map f)
  constructor
  · intro h g hg
    have h1 := h _ ((hiso g).2 hg)
    rw [← hid] at h1
    exact hbij.1 ((hF g).trans (h1.trans (hF _).symm))
  · intro h g hg
    obtain ⟨c, hc⟩ := hbij.2 (SSet.π₀.mk g)
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective c
    replace hc := (hF a).symm.trans hc
    have hag := (isEquivalentObj_iff_of_isCompleteNFoldSegal
      (isCompleteNFoldSegal_homSpace hY _ _) _ _).2 hc
    have ha : IsIso (hoCat.homMk a) :=
      (hiso a).1 (HoCatSanity.hoCat.homMk_eq_of_isEquivalentObj hag ▸ hg)
    rw [← hid]
    exact hc.symm.trans ((hF a).symm.trans ((congrArg (SSet.mapπ₀ _) (h a ha)).trans (hF _)))

/-- A levelwise weak equivalence changes neither the homotopy of the loops nor the roots in the top
dimension. -/
theorem hasOnlyTopLoops_iff (hX : IsCompleteNFoldSegal X) (hY : IsCompleteNFoldSegal Y)
    (hf : ∀ M, IsWeakEquivalence (f.app M)) {x : X.Obj} {y : Y.Obj} (hx : objMap f x = y) :
    HasOnlyTopLoops Y y ↔ HasOnlyTopLoops X x := by
  induction n with
  | zero =>
    have := isEquivalence_map_of_isWeakEquivalence hX hY hf
    have : SSet.KanComplex (X.homSpace x x).core := (isCompleteNFoldSegal_homSpace hX x x).2.1 _
    have : SSet.KanComplex (Y.homSpace y y).core := (isCompleteNFoldSegal_homSpace hY y y).2.1 _
    have hF : IsWeakEquivalence (X := (X.homSpace x x).core) (Y := (Y.homSpace y y).core)
        ((homSpaceMapOfEq f hx hx).app _) := isWeakEquivalence_homSpaceMapOfEq_app f hx hx
      (fun N => hX.2.1 N.unop) (fun N => hY.2.1 N.unop) hf _
    refine and_congr (forall₂_congr fun m _ => (hF.exists_comp_eq_iff _).symm) ?_
    subst hx
    let e : Aut (hoCat.mk x) ≃* Aut (hoCat.mk (objMap f x)) :=
      (Functor.FullyFaithful.ofFullyFaithful (hoCat.map f)).autMulEquivOfFullyFaithful _
    refine forall₂_congr fun N _ => ⟨fun h φ => ?_, fun h φ => ?_⟩
    · obtain ⟨g, hg⟩ := h (e φ)
      exact ⟨e.symm g, e.injective (by rw [map_pow, e.apply_symm_apply, hg])⟩
    · obtain ⟨g, hg⟩ := h (e.symm φ)
      exact ⟨e g, by rw [← map_pow, hg, e.apply_symm_apply]⟩
  | succ n ih =>
    refine and_congr ?_ (ih (isCompleteNFoldSegal_homSpace hX x x)
      (isCompleteNFoldSegal_homSpace hY y y) (isWeakEquivalence_homSpaceMapOfEq_app f hx hx
        (fun N => hX.2.1 N.unop) (fun N => hY.2.1 N.unop) hf) (objMap_homSpaceMapOfEq_idHom f hx))
    subst hx
    exact hasTrivialAutomorphisms_objMap_iff hX hY hf x

/-- **Loops at equivalent objects** have the same homotopy. -/
theorem HasOnlyTopLoops.of_isEquivalentObj {X : NUpleSimplicialSpace.{0} (n + 1)}
    (hX : IsCompleteNFoldSegal X) {x y : X.Obj} (h : HasOnlyTopLoops X x)
    (e : IsEquivalentObj X x y) : HasOnlyTopLoops X y := by
  obtain ⟨γ, h₀, h₁⟩ := exists_pathUple_obj hX e
  have hB := isCompleteNFoldSegal_pathUple hX
  have key : ∀ (i : Fin 2) M, IsWeakEquivalence ((pathUple.ev X i).app M) :=
    fun i M => isWeakEquivalence_pathSpace_ev (X.obj M) i
  exact (hasOnlyTopLoops_iff hB hX (key 1) h₁).2 ((hasOnlyTopLoops_iff hB hX (key 0) h₀).1 h)

end FurtherProofs.WittPowers

end
