import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CartesianFactor
import Canon.Lemmas.InfinityCat.CoCartesianSectionsSlice
import Canon.Lemmas.InfinityCat.CommutativeModules.ProjInner
import Canon.Lemmas.InfinityCat.CommutativeModules.Restriction
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.InvertibleClass

/-!
# Restriction is the map of modules that keeps underlying objects

For a symmetric monoidal `q` the edges of modules over `⟨1⟩` that are Cartesian over the algebras
are those with invertible image in `C`.  So restriction along an edge of algebras is the map of
modules over it that keeps underlying objects (Lurie, *Higher algebra*, Corollary 3.4.3.4).

## Main results

* `InfinityCat.commutativeModules.isInvertibleEdge_forget_of_isCartesianEdge`
* `InfinityCat.isModuleRestriction_iff_keepsUnderlying`
* `InfinityCat.IsModuleRestriction.exists_edge`: the component at a module.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}
  {A B : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}

/-- Of two Cartesian edges of modules with one target over one edge of algebras, if one is
invertible in `C` then so is the other: they differ by an invertible edge. -/
theorem commutativeModules.isInvertibleEdge_forget_of_isCartesianEdge [IsSymmetricMonoidal q]
    {e e' : (fibre (commutativeModules.toFinPointed q) (NFin.pt 1) : SSet.{u}) _⦋1⦌}
    (he : SSet.IsCartesianEdge (commutativeModules.pointToAlgebras q) e)
    (he' : IsInvertibleEdge (Edge.mk' ((commutativeModules.forget q).app _ e'.1)))
    (htgt : (fibre (commutativeModules.toFinPointed q) (NFin.pt 1) : SSet.{u}).δ 0 e =
      (fibre (commutativeModules.toFinPointed q) (NFin.pt 1) : SSet.{u}).δ 0 e')
    (hbase : (commutativeModules.pointToAlgebras q).app _ e =
      (commutativeModules.pointToAlgebras q).app _ e') :
    IsInvertibleEdge (Edge.mk' ((commutativeModules.forget q).app _ e.1)) := by
  have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory C := quasicategory_of_innerFibration q
  have : Quasicategory (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) :=
    quasicategory_inf_fullSubcomplex _ _
  let S : SSet.{u} := (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})
  let E : SSet.{u} := (fibre (commutativeModules.toFinPointed q) (NFin.pt 1) : SSet.{u})
  let p : E ⟶ S := commutativeModules.pointToAlgebras q
  have hproj : InnerFibration
      (lift (commutativeModules.toAlgebras q) (commutativeModules.toFinPointed q)) :=
    commutativeModules.innerFibration_proj q
  have hp : InnerFibration p := (innerFibration_iff _).2 (MorphismProperty.of_isPullback
    (isPullback_fibre_slice_snd _ _ _) ((innerFibration_iff _).1 hproj))
  have hc' : SSet.IsCartesianEdge p e' :=
    commutativeModules.isCartesianEdge_of_isInvertibleEdge_forget q e' he'
  obtain ⟨σ, hσ₀, hσ₁, hσp⟩ := IsCartesianEdge.exists_two_simplex hc' e htgt
    (S.σ 0 (p.app _ e')) (δ_comp_σ_self_apply 0 _) ((δ_comp_σ_succ_apply 0 _).trans hbase.symm)
  let a : Edge (X := E) (E.δ 1 (E.δ 2 σ)) (E.δ 0 (E.δ 2 σ)) := Edge.mk' (E.δ 2 σ)
  have ha : IsInvertibleEdge a := by
    refine IsCartesianEdge.isInvertibleEdge_of_degenerate (s := S.δ 1 (p.app _ e')) hp a
      (IsCartesianEdge.first_of_triangle hp σ (hσ₀.symm ▸ hc') (hσ₁.symm ▸ he)) ?_
    change p.app _ (E.δ 2 σ) = _
    rw [δ_naturality_apply, hσp]
    exact δ_comp_σ_of_gt_apply (n := 0) (i := 1) (j := 0) (by decide) _
  let g : E ⟶ C :=
    (fibre (commutativeModules.toFinPointed q) (NFin.pt 1)).ι ≫ commutativeModules.forget q
  let b : Edge (X := E) (E.δ 0 (E.δ 2 σ)) (E.δ 0 e') := Edge.mk e'
    ((congrArg (E.δ 1) hσ₀.symm).trans
      (δ_comp_δ_apply (S := E) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) σ).symm) rfl
  let c : Edge (X := E) (E.δ 1 (E.δ 2 σ)) (E.δ 0 e') := Edge.mk e
    ((congrArg (E.δ 1) hσ₁.symm).trans
      (δ_comp_δ_apply (S := E) (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl σ).symm) htgt
  have t : Edge.CompStruct a b c := Edge.CompStruct.mk σ rfl hσ₀ hσ₁
  have ha' := (isInvertibleEdge_iff_isIso_class _).1 (ha.map g)
  have hb := (isInvertibleEdge_iff_isIso_class _).1
    (isInvertibleEdge_of_edge_eq
      (f := Edge.mk' ((commutativeModules.forget q).app _ e'.1)) (f' := b.map g) rfl he')
  have hc : IsInvertibleEdge (c.map g) := by
    rw [isInvertibleEdge_iff_isIso_class,
      ← SSet.Truncated.HomotopyCategory.homMk_comp_homMk (t.map g).toTruncated]
    exact IsIso.comp_isIso
  exact isInvertibleEdge_of_edge_eq (f := c.map g) rfl hc

variable (f : Edge A B)
  (R : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) ⟶
    underlying (commutativeModulesOver.proj q A))

/-- **Restriction keeps underlying objects**, and is determined by this. -/
theorem isModuleRestriction_iff_keepsUnderlying [IsSymmetricMonoidal q] :
    IsModuleRestriction q f R ↔ KeepsUnderlying q f R := by
  refine ⟨fun ⟨k, ka, k₀, k₁, kc⟩ ↦ ?_, KeepsUnderlying.isModuleRestriction⟩
  obtain ⟨-, h, ha, hp, -, h₁, hi⟩ := commutativeModules.exists_keepsUnderlying f
  let E : (commutativeModules q).Subcomplex :=
    fibre (commutativeModules.toFinPointed q) (NFin.pt 1)
  let h' : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) ⊗ Δ[1] ⟶ E :=
    Subcomplex.lift h (range_le_fibre _ _ _ hp)
  have hh' : h' ≫ E.ι = h := Subcomplex.lift_ι _ _
  refine ⟨k ≫ E.ι, ?_, ?_, k₀, k₁, fun M ↦
    commutativeModules.isInvertibleEdge_forget_of_isCartesianEdge
      (e' := yonedaEquiv (lift (const M) (𝟙 Δ[1]) ≫ h'))
      ((isCartesianEdge_iff_isCoCartesianEdge_op _).2 (kc M)) ?_ (Subtype.ext ?_) ?_⟩
  · rw [Category.assoc, ka]
  · rw [Category.assoc, fibre_ι_comp, comp_const]
  · exact isInvertibleEdge_of_edge_eq rfl (hi M)
  · refine (δ_zero_component (k ≫ E.ι) M).trans ((δ_zero_component (h' ≫ E.ι) M).trans ?_).symm
    rw [hh', h₁, k₁]
  · refine (component_comp k (commutativeModules.pointToAlgebras q) M).symm.trans
      (Eq.trans ?_ (component_comp h' (commutativeModules.pointToAlgebras q) M))
    rw [commutativeModules.pointToAlgebras, ka, ← ha, ← hh', Category.assoc]

variable {f R}

/-- A module is joined to its restriction by an edge over the edge of algebras that is invertible
in `C`. -/
theorem IsModuleRestriction.exists_edge [IsSymmetricMonoidal q] (hR : IsModuleRestriction q f R)
    (M : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) _⦋0⦌) :
    ∃ ν : Edge (X := commutativeModules q) (R.app _ M).1.1 M.1.1,
      (commutativeModules.toAlgebras q).app _ ν.edge = f.edge ∧
        (commutativeModules.toFinPointed q).app _ ν.edge = NFin.{u}.σ 0 (NFin.pt 1) ∧
        IsInvertibleEdge (ν.map (commutativeModules.forget q)) := by
  obtain ⟨h, ha, hp, h₀, h₁, hi⟩ := (isModuleRestriction_iff_keepsUnderlying f R).1 hR
  refine ⟨Edge.mk (yonedaEquiv (lift (const M) (𝟙 Δ[1]) ≫ h)) ?_ ?_, ?_, ?_, ?_⟩
  · rw [δ_one_component, h₀]
    rfl
  · rw [δ_zero_component, h₁]
    rfl
  · refine (component_comp h (commutativeModules.toAlgebras q) M).symm.trans ?_
    rw [ha, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
  · refine (component_comp h (commutativeModules.toFinPointed q) M).symm.trans ?_
    rw [hp, comp_const]
    rfl
  · exact isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hi M)

end InfinityCat
