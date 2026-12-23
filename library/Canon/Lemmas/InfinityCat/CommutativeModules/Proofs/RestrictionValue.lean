import Canon.InfinityCat.ModuleTransport
import Canon.Lemmas.FurtherTheory.InfinityCat.ModuleRestrictionCartesian
import Canon.Lemmas.InfinityCat.CartesianFactor
import Canon.Lemmas.InfinityCat.CommutativeModules.Insertion
import Canon.Lemmas.InfinityCat.CommutativeModules.ProjInner
import Canon.Lemmas.InfinityCat.CommutativeModules.RestrictionCartesian
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.Proofs.RestrictionUnique

/-!
# The values of restriction of modules

A module over `A` is the restriction along `f : A ⟶ B` of a module over `B` as soon as an edge
from the one to the other lies over `f` and is invertible on underlying objects: the starts
of such edges are unique (Lurie, *Higher algebra*, Corollary 3.4.3.4).

## Main results

* `InfinityCat.IsModuleRestriction.vertexIso_app_of_edge`
* `InfinityCat.IsModuleRestriction.vertexIso_app_regularModule`: the restricted regular module
  does not change when the target algebra is replaced by an equivalent one.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}
  {A B : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌} {f : Edge A B}
  {R : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) ⟶
    underlying (commutativeModulesOver.proj q A)}

/-- A restriction takes a module to every module that has an edge to it over `f` and over `⟨1⟩`
with invertible image in `C`. -/
theorem IsModuleRestriction.vertexIso_app_of_edge [IsSymmetricMonoidal q]
    (hR : IsModuleRestriction q f R)
    {m : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌}
    {M : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) _⦋0⦌}
    (e : Edge (X := commutativeModules q) m.1.1 M.1.1)
    (hea : (commutativeModules.toAlgebras q).app _ e.edge = f.edge)
    (hep : (commutativeModules.toFinPointed q).app _ e.edge = NFin.{u}.σ 0 (NFin.pt 1))
    (hef : IsInvertibleEdge (e.map (commutativeModules.forget q))) :
    SSet.VertexIso (underlying (commutativeModulesOver.proj q A) : SSet.{u}) (R.app _ M) m := by
  obtain ⟨ν, hνa, hνp, hνi⟩ := hR.exists_edge M
  have hchain : ∀ x : (commutativeModules q) _⦋1⦌,
      (commutativeModules.toFinPointed q).app _ x = NFin.{u}.σ 0 (NFin.pt 1) →
        CommutativeModuleSimplex.chain x =
          SSet.yonedaEquiv.symm (MarkedPointed.pointChain.{u} 1) := fun x hx =>
    (Equiv.symm_apply_apply _ _).symm.trans
      (congrArg SSet.yonedaEquiv.symm (hx.trans (ComposableArrows.ext₁ rfl rfl rfl)))
  obtain ⟨v, hv⟩ := MarkedPointed.exists_isInvertibleEdge_start ν.edge e.edge (hchain ν.edge hνp)
    (hchain e.edge hep) (SSet.yonedaEquiv.injective (hea.trans hνa.symm))
    (ν.tgt_eq.trans e.tgt_eq.symm)
    (isInvertibleEdge_of_edge_eq (f := ν.map (commutativeModules.forget q)) rfl hνi)
    (isInvertibleEdge_of_edge_eq (f := e.map (commutativeModules.forget q)) rfl hef)
    (R.app _ M) m ν.src_eq.symm e.src_eq.symm
  exact nonempty_hoIso_of_edge v hv

/-- At a degenerate edge a map has the value of the constant map at the vertex. -/
theorem app_σ_eq_const {K X : SSet.{u}} (a : K ⟶ X) (v : K _⦋0⦌) :
    a.app _ (K.σ 0 v) = (SSet.const (a.app _ v) : K ⟶ X).app _ (K.σ 0 v) := by
  rw [SSet.σ_naturality_apply, SSet.σ_naturality_apply, SSet.const_app_vertex]

variable (q) in
/-- An edge of algebras gives an edge of their regular modules over it. -/
theorem exists_regularModule_edge (φ : Edge A B) :
    ∃ e : Edge (X := commutativeModules q) (regularModule q A).1.1 (regularModule q B).1.1,
      (commutativeModules.toAlgebras q).app _ e.edge = φ.edge ∧
        (commutativeModules.toFinPointed q).app _ e.edge = NFin.{u}.σ 0 (NFin.pt 1) ∧
        (IsInvertibleEdge φ → IsInvertibleEdge (e.map (commutativeModules.forget q))) := by
  let c : (Δ[1] : SSet.{u}) ⟶ NFin.{u} := SSet.const (NFin.pt 1)
  let a := SSet.yonedaEquiv.symm φ.edge
  let x : CommutativeModuleSimplex q ⦋1⦌ :=
    { chain := c
      algebra := a
      map := (matchedPairs c semiInertArrows.source).ι ≫
        lift (fst _ _ ≫ a) (snd _ _ ≫ semiInertArrows.target) ≫ algebraEval q
      map_proj := by simp only [Category.assoc, algebraEval_comp, lift_snd]
      map_null := fun _ _ _ => rfl
      map_inert := fun v p hv hp => by
        have h := ((isOperadMap_algebraSection q (a.app _ v)).2
          (semiInertArrows.target.app _ p.1.2)
          ⟨hp, fun n σ₀ τ h _ => ⟨τ, h.symm.trans (Category.comp_id σ₀), Category.comp_id τ⟩⟩).2
        refine Eq.mpr (congrArg (IsCoCartesianEdge q) ?_) h
        have e₀ : a.app _ p.1.1 = (SSet.const (a.app _ v) :
            (Δ[1] : SSet.{u}) ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})).app _ p.1.1 := by
          rw [hv]
          exact app_σ_eq_const a v
        change (algebraEval q).app _ (a.app _ p.1.1, semiInertArrows.target.app _ p.1.2) = _
        rw [e₀, algebraEval_app_const] }
  have hend : ∀ (i : Fin 2) (w : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌),
      (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).δ i φ.edge = w →
        (commutativeModules q).δ i x = (regularModule q w).1.1 := by
    intro i w hw
    have key : SSet.stdSimplex.map (SimplexCategory.δ i) ≫ a = SSet.const w :=
      SSet.yonedaEquiv.injective (((yonedaEquiv_naturality (SimplexCategory.δ i) a).symm.trans
        ((congrArg _ (Equiv.apply_symm_apply _ _)).trans hw)).trans (yonedaEquiv_const w).symm)
    refine CommutativeModuleSimplex.ext (comp_const _ _) key fun Δ p p' e => ?_
    change (algebraEval q).app Δ ((SSet.stdSimplex.map (SimplexCategory.δ i) ≫ a).app Δ p.1.1,
      semiInertArrows.target.app Δ p.1.2) = _
    rw [key, e]
    rfl
  refine ⟨Edge.mk x (hend 1 A φ.src_eq) (hend 0 B φ.tgt_eq), Equiv.apply_symm_apply _ _,
    rfl, fun hφ => ?_⟩
  refine isInvertibleEdge_of_edge_eq ?_
    (hφ.map (lift (𝟙 _) (SSet.const (NFin.pt 1)) ≫ algebraEval q))
  change (algebraEval q).app _ (φ.edge, (SSet.const (NFin.pt 1) :
    (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) ⟶ NFin.{u}).app _ φ.edge) = _
  refine congrArg ((algebraEval q).app _)
    (Prod.ext (show φ.edge = SSet.yonedaEquiv a from (Equiv.apply_symm_apply _ _).symm) ?_)
  rfl

/-- Restricted regular modules agree along an invertible edge between the target algebras. -/
theorem IsModuleRestriction.vertexIso_app_regularModule [IsSymmetricMonoidal q]
    {B' : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌} {φ : Edge B B'} {f' : Edge A B'}
    {R' : (underlying (commutativeModulesOver.proj q B') : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q A)}
    (hR : IsModuleRestriction q f R) (hR' : IsModuleRestriction q f' R')
    (t : Edge.CompStruct f φ f') (hφ : IsInvertibleEdge φ) :
    SSet.VertexIso (underlying (commutativeModulesOver.proj q A) : SSet.{u})
      (R.app _ (regularModule q B)) (R'.app _ (regularModule q B')) := by
  have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  let q₀ : C ⟶ nerve FinPtd.{u} := q
  have : InnerFibration q₀ := ‹InnerFibration q›
  have : Quasicategory C := quasicategory_of_innerFibration q₀
  obtain ⟨e, hea, hep, hef⟩ := exists_regularModule_edge q φ
  obtain ⟨ν, hνa, hνp, hν⟩ := hR'.exists_edge (regularModule q B')
  let E := (fibre (commutativeModules.toFinPointed q) (NFin.pt 1) : SSet.{u})
  let ε : E _⦋1⦌ := ⟨e.edge, mem_fibre_of_app_eq (SimplexCategory.σ 0) hep⟩
  obtain ⟨σ, hσ₀, hσ₁, hσ⟩ := IsCartesianEdge.exists_two_simplex
    (commutativeModules.isCartesianEdge_of_isInvertibleEdge_forget q ε
      (isInvertibleEdge_of_edge_eq (f := e.map (commutativeModules.forget q)) rfl (hef hφ)))
    ⟨ν.edge, mem_fibre_of_app_eq (SimplexCategory.σ 0) hνp⟩
    (Subtype.ext (ν.tgt_eq.trans e.tgt_eq.symm))
    t.simplex (t.d₀.trans hea.symm) (t.d₁.trans hνa.symm)
  let u : Edge (X := commutativeModules q) (R'.app _ (regularModule q B')).1.1
      (regularModule q B).1.1 := Edge.mk (E.δ 2 σ).1
    ((congrArg Subtype.val ((δ_comp_δ_apply (S := E) (i := (1 : Fin 2)) (j := (1 : Fin 2))
      le_rfl σ).trans (congrArg (E.δ 1) hσ₁))).trans ν.src_eq)
    ((congrArg Subtype.val ((δ_comp_δ_apply (S := E) (i := (0 : Fin 2)) (j := (1 : Fin 2))
      (Fin.zero_le _) σ).trans (congrArg (E.δ 1) hσ₀))).trans e.src_eq)
  refine hR.vertexIso_app_of_edge u ?_ ?_ ?_
  · change (commutativeModules.pointToAlgebras q).app _ (E.δ 2 σ) = _
    rw [δ_naturality_apply, hσ, t.d₂]
  · exact congrArg (fun w => w.app _ (E.δ 2 σ)) (fibre_ι_comp (commutativeModules.toFinPointed q) _)
  · have c : Edge.CompStruct u e ν := Edge.CompStruct.mk σ.1 rfl (congrArg Subtype.val hσ₀)
      (congrArg Subtype.val hσ₁)
    rw [isInvertibleEdge_iff_isIso_class]
    have h₁ := (isInvertibleEdge_iff_isIso_class _).1 hν
    have h₂ := (isInvertibleEdge_iff_isIso_class _).1 (hef hφ)
    rw [← SSet.Truncated.HomotopyCategory.homMk_comp_homMk
      (c.map (commutativeModules.forget q)).toTruncated] at h₁
    exact IsIso.of_isIso_comp_right _ (SSet.Truncated.HomotopyCategory.homMk
      (e.map (commutativeModules.forget q)).toTruncated)

end InfinityCat
