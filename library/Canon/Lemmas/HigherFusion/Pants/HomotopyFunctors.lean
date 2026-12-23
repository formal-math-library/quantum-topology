/-
Trivial fibrations and homotopy categories.
-/
import Canon.Lemmas.Export.Higher.TrivialFibration

/-!
# Trivial fibrations and homotopy categories

A map of simplicial sets that lifts against monomorphisms is an equivalence of homotopy categories.

## Main results

* `HigherFusion.Pants.isEquivalence_hoFunctor_map`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits
open MorphismProperty (monomorphisms)
open Truncated.HomotopyCategory (homMk homMk_comp_homMk homMk_id)
open InfinityCat.LocalizationExistence (pairEdge pairCompStruct comp_eq_of_edge_eq)

noncomputable section

namespace HigherFusion.Pants

/-- An edge with an inverse, as an isomorphism. -/
def isoOfInv {X : SSet.{u}} {x y : X _⦋0⦌} {e : Edge x y} (I : e.InvStruct) :
    Truncated.HomotopyCategory.mk
      (V := (truncation 2).obj X) x ≅ Truncated.HomotopyCategory.mk y where
  hom := homMk e.toTruncated
  inv := homMk I.inv.toTruncated
  hom_inv_id := (homMk_comp_homMk I.homInvId.toTruncated).trans (homMk_id _)
  inv_hom_id := (homMk_comp_homMk I.invHomId.toTruncated).trans (homMk_id _)

/-- The ends of a homotopy along an edge with an inverse are isomorphic functors. -/
theorem nonempty_iso_of_edge {J F E : SSet.{u}} (K : J ⊗ F ⟶ E) {v₀ v₁ : J _⦋0⦌} {k₀ k₁ : F ⟶ E}
    (h₀ : lift (SSet.const v₀) (𝟙 F) ≫ K = k₀) (h₁ : lift (SSet.const v₁) (𝟙 F) ≫ K = k₁)
    (e : Edge v₀ v₁) (I : e.InvStruct) :
    Nonempty ((hoFunctor.map k₀).toFunctor ≅ (hoFunctor.map k₁).toFunctor) := by
  have hid (v : J _⦋0⦌) :
      J.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v = (Edge.id v).edge := by
    change _ = J.map (SimplexCategory.σ (0 : Fin 1)).op _
    rw [Subsingleton.elim (SimplexCategory.σ (0 : Fin 1)) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)]
  have hv (v : J _⦋0⦌) (k : F ⟶ E) (hk : lift (SSet.const v) (𝟙 F) ≫ K = k) (w : F _⦋0⦌) :
      K.app (op ⦋0⦌) (v, w) = k.app (op ⦋0⦌) w := by
    refine Eq.trans ?_ (Export.app_const_fst K hk ⦋0⦌ w)
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]
  let η (w : F _⦋0⦌) : Edge (k₀.app (op ⦋0⦌) w) (k₁.app (op ⦋0⦌) w) :=
    ((pairEdge e (Edge.id w)).map K).ofEq (hv v₀ k₀ h₀ w) (hv v₁ k₁ h₁ w)
  let ηI (w : F _⦋0⦌) : (η w).InvStruct := Edge.InvStruct.ofEq
    (Edge.InvStruct.map (hom := pairEdge e (Edge.id w))
      { inv := pairEdge I.inv (Edge.id w)
        homInvId := Edge.CompStruct.ofEq (pairCompStruct I.homInvId (Edge.CompStruct.idCompId w))
          rfl rfl rfl
        invHomId := Edge.CompStruct.ofEq (pairCompStruct I.invHomId (Edge.CompStruct.idCompId w))
          rfl rfl rfl } K) rfl
  refine ⟨Truncated.HomotopyCategory.mkNatIso (fun w => isoOfInv (ηI w)) fun w w' q => ?_⟩
  let q' : Edge (X := F) w w' := Edge.ofTruncated q
  refine comp_eq_of_edge_eq (p := q'.map k₀) (q := η w') (r := η w) (s := q'.map k₁)
    (p' := (pairEdge (Edge.id v₀) q').map K) (q' := (pairEdge e (Edge.id w')).map K)
    (r' := (pairEdge e (Edge.id w)).map K) (s' := (pairEdge (Edge.id v₁) q').map K) ?_ rfl rfl ?_ ?_
  · exact (Export.app_const_fst K h₀ ⦋1⦌ q'.edge).symm.trans
      (congrArg (fun z => K.app (op ⦋1⦌) (z, q'.edge)) (hid v₀))
  · exact (Export.app_const_fst K h₁ ⦋1⦌ q'.edge).symm.trans
      (congrArg (fun z => K.app (op ⦋1⦌) (z, q'.edge)) (hid v₁))
  · exact (homMk_comp_homMk ((pairCompStruct (Edge.CompStruct.idComp e)
      (Edge.CompStruct.compId q')).map K).toTruncated).trans
        (homMk_comp_homMk ((pairCompStruct (Edge.CompStruct.compId e)
      (Edge.CompStruct.idComp q')).map K).toTruncated).symm

/-- **A map that lifts against monomorphisms is an equivalence of homotopy categories.** -/
theorem isEquivalence_hoFunctor_map {F E : SSet.{u}} {p : F ⟶ E}
    (hp : (monomorphisms SSet.{u}).rlp p) : (hoFunctor.map p).toFunctor.IsEquivalence := by
  have : CategoryTheory.Mono ((⊥ : E.Subcomplex).ι) := inferInstance
  have := hp _ (MorphismProperty.monomorphisms.infer_property ((⊥ : E.Subcomplex).ι))
  have sq : CommSq (Subcomplex.isInitialBot.to F) (⊥ : E.Subcomplex).ι p (𝟙 E) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  obtain ⟨H, h₀, h₁, -⟩ := Export.exists_interval_homotopy hp Export.coherentIso_x₀_ne_x₁ (𝟙 F)
    (p ≫ sq.lift) (by rw [Category.assoc, sq.fac_right]; simp)
  obtain ⟨η⟩ := nonempty_iso_of_edge H h₀ h₁ coherentIso.hom
    (coherentIso.invStructOfEqMapHom (g := 𝟙 coherentIso.{u}) (f := coherentIso.hom) rfl)
  have hcomp {A B C : SSet.{u}} (k : A ⟶ B) (l : B ⟶ C) : (hoFunctor.map (k ≫ l)).toFunctor =
      (hoFunctor.map k).toFunctor ⋙ (hoFunctor.map l).toFunctor := by simp
  have hid (A : SSet.{u}) : (hoFunctor.map (𝟙 A)).toFunctor = 𝟭 _ := by simp
  exact CategoryTheory.Functor.IsEquivalence.mk' (hoFunctor.map sq.lift).toFunctor
    ((eqToIso (hid F)).symm ≪≫ η ≪≫ eqToIso (hcomp p sq.lift))
    (eqToIso ((hcomp sq.lift p).symm.trans ((congrArg (fun k => (hoFunctor.map k).toFunctor)
      sq.fac_right).trans (hid E))))

/-- **The homotopy category of a finite product is the product of the homotopy categories.** -/
theorem isEquivalence_pi'_hoFunctor {m : ℕ} (Y : Fin m → SSet.{u}) :
    (Functor.pi' fun i => (hoFunctor.map (Pi.π Y i)).toFunctor).IsEquivalence := by
  have h : IsLimit (Fan.mk (hoFunctor.obj (∏ᶜ Y)) fun i => hoFunctor.map (Pi.π Y i)) :=
    isLimitOfHasProductOfPreservesLimit hoFunctor Y
  let t : Fan fun i => hoFunctor.obj (Y i) := Fan.mk (Cat.of (∀ i, hoFunctor.obj (Y i))) fun i =>
    (Pi.eval (fun i => hoFunctor.obj (Y i)) i).toCatHom
  have h' : IsLimit t := Fan.IsLimit.mk _
    (fun s => (Functor.pi' fun i => (s.proj i).toFunctor).toCatHom) (fun s i => rfl)
    fun s F hF => Cat.Hom.ext (Functor.pi_ext _ _ fun i => congrArg Cat.Hom.toFunctor (hF i))
  let e := h.conePointUniqueUpToIso h'
  have he : e.hom.toFunctor = Functor.pi' fun i => (hoFunctor.map (Pi.π Y i)).toFunctor :=
    Functor.pi_ext _ _ fun i => congrArg Cat.Hom.toFunctor
      (h.conePointUniqueUpToIso_hom_comp h' ⟨i⟩)
  rw [← he]
  exact (Cat.equivOfIso e).isEquivalence_functor

/-- Maps that lift against monomorphisms exhibit homotopy categories as products. -/
theorem isEquivalence_pi'_of_rlp {m : ℕ} {X : SSet.{u}} {Y : Fin m → SSet.{u}} (F : ∀ i, X ⟶ Y i)
    (h : (monomorphisms SSet.{u}).rlp (Pi.lift F)) :
    (Functor.pi' fun i => (hoFunctor.map (F i)).toFunctor).IsEquivalence := by
  have := isEquivalence_hoFunctor_map h
  have := isEquivalence_pi'_hoFunctor Y
  have e : (hoFunctor.map (Pi.lift F)).toFunctor ⋙
      Functor.pi' (fun i => (hoFunctor.map (Pi.π Y i)).toFunctor) =
        Functor.pi' fun i => (hoFunctor.map (F i)).toFunctor :=
    Functor.pi_ext _ _ fun i => congrArg Cat.Hom.toFunctor
      ((hoFunctor.map_comp (Pi.lift F) (Pi.π Y i)).symm.trans
        (congrArg hoFunctor.map (Pi.lift_π F i)))
  rw [← e]
  infer_instance

end HigherFusion.Pants

end
