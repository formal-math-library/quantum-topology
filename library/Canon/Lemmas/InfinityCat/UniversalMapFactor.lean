import Canon.DerivedGeometry.Descent
import Canon.InfinityCat.EquivalenceOver
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.UniversalMapRestriction

/-!
# Factoring maps through a universal map

A map into a left fibration that is local along `η` factors through `η` up to a homotopy over
the base.

* `SSet.IsLocalAlong.exists_comp_areNaturallyEquivalentOver`: the factorisation.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open InfinityCat

noncomputable section

namespace SSet

variable {B : SSet.{u}}

/-- An edge of maps over a quasicategory into a left fibration is a natural equivalence of its
ends. -/
theorem areNaturallyEquivalentOver_of_overHomotopy [Quasicategory B] {T Q : Over B}
    (hQ : leftFibrations Q.hom) {F G : T.left ⟶ Q.left} (h : T.left ⊗ Δ[1] ⟶ Q.left)
    (h₀ : ι₀ ≫ h = F) (h₁ : ι₁ ≫ h = G) (hh : h ≫ Q.hom = fst T.left Δ[1] ≫ T.hom) :
    AreNaturallyEquivalentOver Q.hom F G := by
  have := hQ.innerFibration
  have hF : F ≫ Q.hom = T.hom := by rw [← h₀, Category.assoc, hh, ι₀_fst_assoc]
  refine areNaturallyEquivalentOver_of_transformation h h₀ h₁ (by rw [hh, hF]) fun x => ?_
  have := quasicategory_of_innerFibration Q.hom
  have hx : B.IsInvertibleEdge (Q.hom.app _ (yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ h))) := by
    rw [app_component_eq (F := F) (by rw [hh, hF]) x]
    exact ⟨(⟨Edge.id _, Edge.CompStruct.idComp _, Edge.CompStruct.idComp _⟩ :
      (Edge.id ((F ≫ Q.hom).app _ x)).InvStruct).ofEq rfl⟩
  obtain ⟨I⟩ := hQ.isInvertibleEdge_of_map hx
  exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- A map into a left fibration that is local along `η` factors through `η` up to natural
equivalence over the base. -/
theorem IsLocalAlong.exists_comp_areNaturallyEquivalentOver [Quasicategory B] {T W Q : Over B}
    {η : T ⟶ W} (h : IsLocalAlong η Q) (hQ : leftFibrations Q.hom) (f : T ⟶ Q) :
    ∃ z : W ⟶ Q, AreNaturallyEquivalentOver Q.hom (η ≫ z).left f.left := by
  obtain ⟨-, -, G, -, K, hK₀, hK₁, -⟩ := (isLocalAlong_iff_isEquivalence_precomp η Q).1 h
  let v : (mapOver T.hom Q.hom) _⦋0⦌ := ⟨fst _ _ ≫ f.left, by rw [Category.assoc, Over.w f]⟩
  let E := yonedaEquiv (lift (const v) (𝟙 Δ[1]) ≫ K)
  let g := G.app _ v
  let pt : ∀ {Y : SSet.{u}}, Y ⟶ SSet.stdSimplex.obj (op ⦋0⦌).unop :=
    fun {Y} => const (stdSimplex.obj₀Equiv.symm 0)
  have hg : (lift (𝟙 W.left) pt ≫ g.1) ≫ Q.hom = W.hom := by
    rw [Category.assoc, g.2, lift_fst_assoc, Category.id_comp]
  refine ⟨Over.homMk _ hg, ?_⟩
  have e₀ : (mapOver T.hom Q.hom).map (SimplexCategory.δ 1).op E =
      (mapOver.precomp η.left (Over.w η) Q.hom).app _ g := by
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hK₀ _) v)
    refine (NatTrans.naturality_apply (lift (const v) (𝟙 Δ[1]) ≫ K) (SimplexCategory.δ 1).op _).symm
      |>.trans ?_
    refine congrArg (K.app _) (Prod.ext ?_ ?_)
    · change (mapOver T.hom Q.hom).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v = v
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
        Functor.map_id_apply]
    · exact stdSimplex.ext _ _ fun i => by fin_cases i; rfl
  have e₁ : (mapOver T.hom Q.hom).map (SimplexCategory.δ 0).op E = v := by
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hK₁ _) v)
    refine (NatTrans.naturality_apply (lift (const v) (𝟙 Δ[1]) ≫ K) (SimplexCategory.δ 0).op _).symm
      |>.trans ?_
    refine congrArg (K.app _) (Prod.ext ?_ ?_)
    · change (mapOver T.hom Q.hom).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v = v
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
        Functor.map_id_apply]
    · exact stdSimplex.ext _ _ fun i => by fin_cases i; rfl
  have key : ∀ i : Fin 2,
      lift (𝟙 T.left) pt ≫ (T.left ◁ SSet.stdSimplex.map (SimplexCategory.δ i)) =
        lift (𝟙 T.left) (const (stdSimplex.obj₀Equiv.symm (Fin.succAbove i 0))) := by
    intro i
    rw [lift_whiskerLeft]
    refine congrArg _ ?_
    ext m x
    exact stdSimplex.ext _ _ fun j => rfl
  refine areNaturallyEquivalentOver_of_overHomotopy hQ E.1 ?_ ?_ E.2
  · refine Eq.trans ?_ (Category.assoc _ _ _)
    have := congrArg (fun a => lift (𝟙 T.left) pt ≫ a.1) e₀
    refine Eq.trans (Eq.trans ?_ this) ?_
    · exact (congrArg (· ≫ E.1) (key 1).symm).trans (Category.assoc _ _ _)
    · refine Eq.trans ?_ (congrArg (· ≫ g.1) (comp_lift η.left (𝟙 W.left) pt)).symm
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g.1) ?_)
      rw [lift_whiskerRight, Category.id_comp, Category.comp_id, comp_const]
  · have := congrArg (fun a => lift (𝟙 T.left) pt ≫ a.1) e₁
    refine Eq.trans (Eq.trans ?_ this) ?_
    · exact (congrArg (· ≫ E.1) (key 0).symm).trans (Category.assoc _ _ _)
    · exact (lift_fst_assoc _ _ _).trans (Category.id_comp _)

end SSet

end
