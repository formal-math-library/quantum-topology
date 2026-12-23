import Canon.InfinityCat.ModuleForget
import Canon.InfinityCat.ModuleTransport
import Canon.Lemmas.FurtherTheory.InfinityCat.ModuleRestrictionCartesian
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.LinearAdjoint.ActionSpan
import Canon.Lemmas.InfinityCat.Proofs.BaseChangeFold
import Canon.Lemmas.InfinityCat.Proofs.BaseChangeValues
import Canon.Lemmas.InfinityCat.Proofs.LabelledBarDiagram
import Canon.Lemmas.InfinityCat.Proofs.ModuleTensorFold
import Canon.Lemmas.InfinityCat.Proofs.ModulesTensorProduct
import Canon.Lemmas.InfinityCat.Proofs.RestrictionUnique

/-!
# Transport of modules is the base change

Along an edge `f : A ⟶ B` of commutative algebras transport followed by restriction sends a
module `M` to the relative tensor product `B ⊗_A M` of modules over `A`.  An admissible extension
of the transport gives the pair `(B, M)`, whose first member is the restriction of `B` by
uniqueness of restrictions, and an edge from the pair over `f` and the fold to the end of the
transport.  This edge factors through the coCartesian edge over the fold by an edge over `f`
that is invertible in `C`, as both have colimit cones on the bar construction; by uniqueness of
restrictions the tensor product is the restricted transport (Lurie, *Higher algebra*,
Theorem 4.5.3.1).

## Main results

* `InfinityCat.exists_foldEdge_of_isModuleTransport`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.SemiInertOver InfinityCat.LabelledSemiInert InfinityCat.MarkedPointed
open InfinityCat.commutativeModules InfinityCat.KanExtension

noncomputable section

namespace InfinityCat

/-- The start of an edge is its value at the vertex `0`. -/
theorem edge_symm_app_zero {X : SSet.{u}} {x y : X _⦋0⦌} (f : SSet.Edge x y) :
    (SSet.yonedaEquiv.symm f.edge).app _ (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) = x := by
  refine Eq.trans ?_ f.src_eq
  exact congrArg (fun β ↦ X.map β f.edge) (Quiver.Hom.unop_inj
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i; rfl))))

/-- The end of an edge is its value at the vertex `1`. -/
theorem edge_symm_app_one {X : SSet.{u}} {x y : X _⦋0⦌} (f : SSet.Edge x y) :
    (SSet.yonedaEquiv.symm f.edge).app _ (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = y := by
  refine Eq.trans ?_ f.tgt_eq
  exact congrArg (fun β ↦ X.map β f.edge) (Quiver.Hom.unop_inj
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i; rfl))))

/-- An edge of `Mod_A(C)^⊗` lies over the identity of `A`. -/
theorem algebra_eq_of_mem {C : SSet.{u}} {q : C ⟶ NFin.{u}}
    {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌} {e : (commutativeModules q) _⦋1⦌}
    (he : e ∈ (commutativeModulesOver q A).obj (op ⦋1⦌)) :
    (toAlgebras q).app _ e = (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).σ 0 A := by
  obtain ⟨θ, hθ⟩ := (Subcomplex.mem_ofSimplex_obj_iff A _).1 he
  obtain rfl : θ = SimplexCategory.σ 0 := Subsingleton.elim _ _
  exact hθ.symm

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {A B : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}
  (f : SSet.Edge A B) {e : (commutativeModules q) _⦋1⦌}
  {hech : CommutativeModuleSimplex.chain e = SSet.yonedaEquiv.symm (pointChain.{u} 1)}
  (halg : CommutativeModuleSimplex.algebra e = SSet.yonedaEquiv.symm f.edge)
  {F : nerve (LabelledSemiInert (pointChain.{u} 1)) ⟶ C}
  (hF : LabelledSemiInert.IsAdmissible q F)
  (hFG : nerveMap (LabelledSemiInert.ofSemiInert (pointChain.{u} 1)) ≫ F =
    CommutativeModuleSimplex.toNerve e hech)

include halg hFG in
/-- At pure null maps an extension is given by the algebras. -/
theorem app_eq_algebraPart_of_isPure {m : SimplexCategoryᵒᵖ}
    (z : (nerve (LabelledSemiInert (pointChain.{u} 1))).obj m)
    (hp : ∀ i, IsPure ((z : ComposableArrows (LabelledSemiInert (pointChain.{u} 1))
      m.unop.len).obj i))
    (hn : ∀ i, IsNull ((z : ComposableArrows (LabelledSemiInert (pointChain.{u} 1))
      m.unop.len).obj i).base) :
    F.app m z = (algebraPart (σ := pointChain.{u} 1) (SSet.yonedaEquiv.symm f.edge)).app m
      ((nerveMap (LabelledSemiInert.forget _)).app m z) :=
  (app_eq_of_isPure hFG z hp).trans ((CommutativeModuleSimplex.toNerve_of_isNull e hech _ hn).trans
    (by rw [halg]))

include halg hF hFG in
/-- **The pair of modules of an extension.** -/
theorem exists_baseChangePair :
    ∃ (X : (fibre (commutativeModulesOver.proj q A) (NFin.pt 2) : SSet.{u}) _⦋0⦌)
      (hX : CommutativeModuleSimplex.chain X.1.1 = SSet.yonedaEquiv.symm pairChain.{u}),
      CommutativeModuleSimplex.toNerve X.1.1 hX = nerveMap pairLabel ≫ F := by
  have hH : IsInertPreserving pairChain q (nerveMap pairLabel.{u} ≫ F) := by
    refine ⟨?_, fun a b g _ hg ↦ ?_⟩
    · rw [Category.assoc, hF.1]
      rfl
    · refine (congrArg (fun w ↦ IsCoCartesianEdge q (F.app (op ⦋1⦌) w))
        (nerveMap_app_mk₁ pairLabel g)).mpr ?_
      exact hF.2 _ _ _ (isInertHom_pairLabel g hg)
  have hnull : ∀ m (z : (nerve (SemiInertOver pairChain.{u})).obj m),
      (∀ t, IsNull ((z : ComposableArrows (SemiInertOver pairChain.{u}) m.unop.len).obj t)) →
        (nerveMap pairLabel.{u} ≫ F).app m z =
          (algebraPart (σ := pairChain.{u}) (SSet.const A)).app m z := fun m z hz ↦ by
    refine (app_eq_algebraPart_of_isPure f halg hFG ((nerveMap pairLabel).app m z)
      (fun i ↦ isPure_pairLabel (hz i)) (fun i ↦ isNull_pairLabel (hz i))).trans ?_
    refine (algebraPart_app_of_lev _ 0 (edge_symm_app_zero f) _ fun i ↦ rfl).trans
      (Eq.trans ?_ (algebraPart_app_of_lev (SSet.const A) 0 rfl z
        fun i ↦ Subsingleton.elim (α := Fin 1) _ _).symm)
    rfl
  let X₀ : CommutativeModuleSimplex q ⦋0⦌ :=
    CommutativeModuleSimplex.ofNerve (SSet.const A) _ hH hnull
  let X₁ : (commutativeModulesOver q A : SSet.{u}) _⦋0⦌ :=
    ⟨X₀, (vertex_mem_fibre_iff _ _ _).2 (yonedaEquiv_const A)⟩
  have hp : (commutativeModulesOver.proj q A).app _ X₁ = NFin.pt 2 :=
    (Equiv.apply_symm_apply _ _).trans (ComposableArrows.ext₀ rfl)
  exact ⟨⟨X₁, (vertex_mem_fibre_iff _ _ _).2 hp⟩, rfl,
    CommutativeModuleSimplex.toNerve_ofNerve _ _ hH hnull⟩

omit f halg hF hFG in
/-- The coCartesian edges of the pair over the maps `ρ^i`. -/
theorem exists_baseChangeLeg [InnerFibration q]
    (X : (fibre (commutativeModulesOver.proj q A) (NFin.pt 2) : SSet.{u}) _⦋0⦌)
    (hX : CommutativeModuleSimplex.chain X.1.1 = SSet.yonedaEquiv.symm pairChain.{u})
    (hXF : CommutativeModuleSimplex.toNerve X.1.1 hX = nerveMap pairLabel ≫ F) (i : Fin 2) :
    ∃ (y : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌)
      (d : SSet.Edge X.1 y.1)
      (hy : CommutativeModuleSimplex.chain y.1.1 = SSet.yonedaEquiv.symm (pointChain.{u} 0)),
      (commutativeModulesOver.proj q A).app _ d.edge = (NFin.rho 2 i).edge ∧
        IsCoCartesianEdge (commutativeModulesOver.proj q A) d.edge ∧
        CommutativeModuleSimplex.toNerve y.1.1 hy = nerveMap (pairLeg i) ≫ F := by
  let σ : ComposableArrows FinPtd.{u} 1 := ComposableArrows.mk₁ (FinPtd.rho 2 i)
  obtain ⟨d, hd, hs, hc, hG⟩ := exists_coCartesian_edge_of_isInert σ (isInert_mk₁_rho i) X.1 hX
  have hp : (commutativeModulesOver.proj q A).app _ d = (NFin.rho 2 i).edge :=
    (congrArg SSet.yonedaEquiv hd).trans (Equiv.apply_symm_apply _ _)
  have hy : (commutativeModulesOver.proj q A).app _
      ((commutativeModulesOver q A : SSet.{u}).δ 0 d) = NFin.pt 1 := by
    rw [δ_naturality_apply, hp]
    exact (NFin.rho 2 i).tgt_eq
  have hch : CommutativeModuleSimplex.chain ((commutativeModules q).δ 0 d.1) =
      SSet.yonedaEquiv.symm (pointChain.{u} 0) :=
    (CommutativeModuleSimplex.chain_map d.1 hd (SimplexCategory.δ 0)).trans
      (congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₀ rfl))
  refine ⟨⟨_, (vertex_mem_fibre_iff _ _ _).2 hy⟩, SSet.Edge.mk d hs rfl, hch, hp, hc, ?_⟩
  refine (CommutativeModuleSimplex.toNerve_map_eq d.1 hd (SimplexCategory.δ 0) hch
    (atStepEnd (FinPtd.rho 2 i)) (fun a ↦ ?_) (atStepEnd_toArrows _)).trans ?_
  · rw [Subsingleton.elim (α := Fin 1) a.obj.left 0]
    rfl
  · rw [hG]
    exact (congrArg (fun φ ↦ nerveMap (atStepEnd (FinPtd.rho.{u} 2 i)) ≫
      nerveMap (toStart σ (isInert_mk₁_rho i)) ≫ φ) hXF).trans rfl

omit halg hF in
include hFG in
/-- A leg is the vertex whose values it has. -/
theorem eq_of_toNerve_pairLeg {y : CommutativeModuleSimplex q ⦋0⦌}
    (hy : y.chain = SSet.yonedaEquiv.symm (pointChain.{u} 0))
    (hyA : (toAlgebras q).app _ y = A)
    (hyF : y.toNerve hy = nerveMap (pairLeg 1) ≫ F)
    (x : (commutativeModules q) _⦋0⦌) (hx : (commutativeModules q).δ 1 e = x)
    (hxA : (toAlgebras q).app _ x = A) : y = x := by
  subst hx
  have hch : CommutativeModuleSimplex.chain ((commutativeModules q).δ 1 e) =
      SSet.yonedaEquiv.symm (pointChain.{u} 0) :=
    (CommutativeModuleSimplex.chain_map e hech (SimplexCategory.δ 1)).trans
      (congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₀ rfl))
  refine CommutativeModuleSimplex.eq_of_toNerve_eq hy hch
    (SSet.yonedaEquiv.injective (hyA.trans hxA.symm)) (hyF.trans ?_)
  refine Eq.trans ?_ (CommutativeModuleSimplex.toNerve_map_eq e hech (SimplexCategory.δ 1) hch
    (atPosition 0) (fun a ↦ ?_) (atPosition_toArrows 0)).symm
  · rw [pairLeg_one, ← hFG]
    rfl
  · rw [Subsingleton.elim (α := Fin 1) a.obj.left 0]
    rfl

include halg hF hFG in
/-- **An extension restricts the algebra at the end.** -/
theorem exists_restrictionEdge [InnerFibration q] :
    ∃ (ν : (commutativeModules q) _⦋1⦌)
      (hν : CommutativeModuleSimplex.chain ν = SSet.yonedaEquiv.symm (pointChain.{u} 1)),
      CommutativeModuleSimplex.algebra ν = SSet.yonedaEquiv.symm f.edge ∧
        CommutativeModuleSimplex.toNerve ν hν = nerveMap levelLabel ≫ F ∧
        IsInvertibleEdge (SSet.Edge.mk' ((commutativeModules.forget q).app _ ν)) ∧
        (commutativeModules q).δ 0 ν = (regularModule q B).1.1 := by
  let G : nerve (SemiInertOver (pointChain.{u} 1)) ⟶ C := nerveMap levelLabel ≫ F
  have hG : IsInertPreserving (pointChain.{u} 1) q G := by
    refine ⟨?_, fun a b g hab hg ↦ ?_⟩
    · rw [Category.assoc, hF.1]
      rfl
    · refine (congrArg (fun w ↦ IsCoCartesianEdge q (F.app (op ⦋1⦌) w))
        (nerveMap_app_mk₁ levelLabel g)).mpr ?_
      exact hF.2 _ _ _ (isInertHom_levelLabel g hg (Or.inl hab))
  have hnull : ∀ m (z : (nerve (SemiInertOver (pointChain.{u} 1))).obj m),
      (∀ t, IsNull ((z : ComposableArrows (SemiInertOver (pointChain.{u} 1)) m.unop.len).obj t)) →
        G.app m z =
          (algebraPart (σ := pointChain.{u} 1) (SSet.yonedaEquiv.symm f.edge)).app m z :=
    fun m z hz ↦ (app_eq_algebraPart_of_isPure f halg hFG ((nerveMap levelLabel).app m z)
      (fun i ↦ isPure_levelLabel (Or.inr (hz i))) fun i _ ↦ rfl).trans rfl
  let ν : (commutativeModules q) _⦋1⦌ :=
    CommutativeModuleSimplex.ofNerve (SSet.yonedaEquiv.symm f.edge) G hG hnull
  have hνG : CommutativeModuleSimplex.toNerve ν rfl = G :=
    CommutativeModuleSimplex.toNerve_ofNerve _ _ hG hnull
  refine ⟨ν, rfl, rfl, hνG, ?_, ?_⟩
  · let a : SemiInertOver (pointChain.{u} 1) :=
      ⟨{ left := 0, right := FinPtd.of 1, hom := 𝟙 _ }, FinPtd.isSemiInert_id _⟩
    let b : SemiInertOver (pointChain.{u} 1) :=
      ⟨{ left := 1, right := FinPtd.of 1, hom := 𝟙 _ }, FinPtd.isSemiInert_id _⟩
    let g : a ⟶ b := ObjectProperty.homMk
      { left := homOfLE (Fin.zero_le _), right := 𝟙 _, w := rfl }
    have hv : (commutativeModules.forget q).app _ ν = G.app (op ⦋1⦌) (ComposableArrows.mk₁ g) := by
      refine Eq.trans ?_ (congrArg (fun φ : nerve (SemiInertOver (pointChain.{u} 1)) ⟶ C ↦
        φ.app (op ⦋1⦌) (ComposableArrows.mk₁ g)) hνG)
      refine congrArg ((CommutativeModuleSimplex.map ν).app _) (Subtype.ext (Prod.ext ?_ ?_))
      · refine SSet.stdSimplex.ext _ _ fun t ↦ ?_
        fin_cases t <;> rfl
      · refine (congrArg (semiInertArrows.diagonal.app _) (Equiv.apply_symm_apply _ _)).trans ?_
        exact ComposableArrows.ext₁ rfl rfl rfl
    have hc : IsCoCartesianEdge q ((commutativeModules.forget q).app _ ν) := by
      refine (congrArg (IsCoCartesianEdge q) (hv.trans
        (congrArg (F.app _) (nerveMap_app_mk₁ levelLabel g)))).mpr ?_
      exact hF.2 _ _ _ (isInertHom_levelLabel g (fun j ↦ ⟨j, rfl, fun y hy ↦ Option.some.inj hy⟩)
        (Or.inr fun p _ ↦ congrArg some (Subsingleton.elim (α := Fin 1) _ p)))
    obtain ⟨I⟩ := hc.invStruct_of_degenerate (s := NFin.pt 1) (by
      refine (congrArg (q.app _) hv).trans ((congrArg (fun φ : nerve (SemiInertOver
        (pointChain.{u} 1)) ⟶ NFin.{u} ↦ φ.app (op ⦋1⦌) (ComposableArrows.mk₁ g)) hG.1).trans ?_)
      exact ComposableArrows.ext₁ rfl rfl rfl)
    exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  · have hreg : CommutativeModuleSimplex.chain (regularModule q B).1.1 =
        SSet.yonedaEquiv.symm (pointChain.{u} 0) :=
      SSet.yonedaEquiv.injective ((yonedaEquiv_const (NFin.pt.{u} 1)).trans
        ((ComposableArrows.ext₀ rfl).trans (Equiv.apply_symm_apply _ _).symm))
    have hch : CommutativeModuleSimplex.chain ((commutativeModules q).δ 0 ν) =
        SSet.yonedaEquiv.symm (pointChain.{u} 0) :=
      (CommutativeModuleSimplex.chain_map ν rfl (SimplexCategory.δ 0)).trans
        (congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₀ rfl))
    refine CommutativeModuleSimplex.eq_of_toNerve_eq hch hreg
      (SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_naturality _ _).symm.trans
        ((congrArg ((operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).δ 0)
          (Equiv.apply_symm_apply _ _)).trans (f.tgt_eq.trans (yonedaEquiv_const B).symm)))) ?_
    refine (CommutativeModuleSimplex.toNerve_map_eq ν rfl (SimplexCategory.δ 0) hch (atPosition 1)
      (fun a ↦ ?_) (atPosition_toArrows 1)).trans ?_
    · rw [Subsingleton.elim (α := Fin 1) a.obj.left 0]
      rfl
    rw [hνG]
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    refine (app_eq_algebraPart_of_isPure f halg hFG ((nerveMap (atPosition 1 ⋙ levelLabel)).app m z)
      (fun i ↦ isPure_levelLabel (Or.inl rfl)) fun i _ ↦ rfl).trans ?_
    exact (algebraPart_app_of_lev _ 1 (edge_symm_app_one f) _ fun i ↦ rfl).trans rfl

omit halg hF in
/-- A leg over `ρ^1` starts the restriction edge. -/
theorem eq_δ_of_toNerve_pairLeg {ν : (commutativeModules q) _⦋1⦌}
    (hν : CommutativeModuleSimplex.chain ν = SSet.yonedaEquiv.symm (pointChain.{u} 1))
    (hνG : CommutativeModuleSimplex.toNerve ν hν = nerveMap levelLabel ≫ F)
    (hνA : CommutativeModuleSimplex.algebra ν = SSet.yonedaEquiv.symm f.edge)
    {y : CommutativeModuleSimplex q ⦋0⦌}
    (hy : y.chain = SSet.yonedaEquiv.symm (pointChain.{u} 0))
    (hyA : (toAlgebras q).app _ y = A)
    (hyF : y.toNerve hy = nerveMap (pairLeg 0) ≫ F) : y = (commutativeModules q).δ 1 ν := by
  have hch : CommutativeModuleSimplex.chain ((commutativeModules q).δ 1 ν) =
      SSet.yonedaEquiv.symm (pointChain.{u} 0) :=
    (CommutativeModuleSimplex.chain_map ν hν (SimplexCategory.δ 1)).trans
      (congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₀ rfl))
  refine CommutativeModuleSimplex.eq_of_toNerve_eq hy hch
    (SSet.yonedaEquiv.injective (hyA.trans ?_)) (hyF.trans ?_)
  · refine Eq.trans ?_ (SSet.yonedaEquiv_naturality _ _)
    exact f.src_eq.symm.trans (congrArg ((operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).δ 1)
      ((congrArg SSet.yonedaEquiv hνA).trans (Equiv.apply_symm_apply _ _)).symm)
  · refine Eq.trans ?_ (CommutativeModuleSimplex.toNerve_map_eq ν hν (SimplexCategory.δ 1) hch
      (atPosition 0) (fun a ↦ ?_) (atPosition_toArrows 0)).symm
    · rw [hνG, pairLeg_zero]
      rfl
    · rw [Subsingleton.elim (α := Fin 1) a.obj.left 0]
      rfl

include halg hF hFG in
/-- **An extension gives an edge over the fold from its pair.** -/
theorem exists_foldLabelEdge [InnerFibration q]
    (X : (fibre (commutativeModulesOver.proj q A) (NFin.pt 2) : SSet.{u}) _⦋0⦌)
    (hX : CommutativeModuleSimplex.chain X.1.1 = SSet.yonedaEquiv.symm pairChain.{u})
    (hXF : CommutativeModuleSimplex.toNerve X.1.1 hX = nerveMap pairLabel ≫ F) :
    ∃ (η : (commutativeModules q) _⦋1⦌)
      (hη : CommutativeModuleSimplex.chain η = SSet.yonedaEquiv.symm foldChain.{u}),
      CommutativeModuleSimplex.algebra η = SSet.yonedaEquiv.symm f.edge ∧
        CommutativeModuleSimplex.toNerve η hη = nerveMap foldLabel ≫ F ∧
        (commutativeModules q).δ 1 η = X.1.1 ∧
        (commutativeModules q).δ 0 η = (commutativeModules q).δ 0 e := by
  let G : nerve (SemiInertOver foldChain.{u}) ⟶ C := nerveMap foldLabel ≫ F
  have hG : IsInertPreserving foldChain q G := by
    refine ⟨?_, fun a b g hab hg ↦ ?_⟩
    · rw [Category.assoc, hF.1]
      rfl
    · refine (congrArg (fun w ↦ IsCoCartesianEdge q (F.app (op ⦋1⦌) w))
        (nerveMap_app_mk₁ foldLabel g)).mpr ?_
      exact hF.2 _ _ _ (isInertHom_foldLabel g hab hg)
  have hnull : ∀ m (z : (nerve (SemiInertOver foldChain.{u})).obj m),
      (∀ t, IsNull ((z : ComposableArrows (SemiInertOver foldChain.{u}) m.unop.len).obj t)) →
        G.app m z =
          (algebraPart (σ := foldChain.{u}) (SSet.yonedaEquiv.symm f.edge)).app m z :=
    fun m z hz ↦ (app_eq_algebraPart_of_isPure f halg hFG ((nerveMap foldLabel).app m z)
      (fun i ↦ isPure_foldLabel (hz i)) fun i ↦ isNull_foldLabel (hz i)).trans rfl
  let η : (commutativeModules q) _⦋1⦌ :=
    CommutativeModuleSimplex.ofNerve (SSet.yonedaEquiv.symm f.edge) G hG hnull
  have hηG : CommutativeModuleSimplex.toNerve η rfl = G :=
    CommutativeModuleSimplex.toNerve_ofNerve _ _ hG hnull
  refine ⟨η, rfl, rfl, hηG, ?_, ?_⟩
  · have hch : CommutativeModuleSimplex.chain ((commutativeModules q).δ 1 η) =
        SSet.yonedaEquiv.symm pairChain.{u} :=
      (CommutativeModuleSimplex.chain_map η rfl (SimplexCategory.δ 1)).trans
        (congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₀ rfl))
    refine CommutativeModuleSimplex.eq_of_toNerve_eq hch hX
      (SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_naturality _ _).symm.trans
        ((congrArg ((operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).δ 1)
          (Equiv.apply_symm_apply _ _)).trans
            (f.src_eq.trans ((vertex_mem_fibre_iff _ _ _).1 X.1.2).symm)))) ?_
    refine (CommutativeModuleSimplex.toNerve_map_eq η rfl (SimplexCategory.δ 1) hch atFoldStart
      (fun a ↦ ?_) atFoldStart_toArrows).trans ?_
    · rw [Subsingleton.elim (α := Fin 1) a.obj.left 0]
      rfl
    rw [hηG, hXF, ← atFoldStart_foldLabel]
    rfl
  · have hch : CommutativeModuleSimplex.chain ((commutativeModules q).δ 0 η) =
        SSet.yonedaEquiv.symm (pointChain.{u} 0) :=
      (CommutativeModuleSimplex.chain_map η rfl (SimplexCategory.δ 0)).trans
        (congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₀ rfl))
    have hch' : CommutativeModuleSimplex.chain ((commutativeModules q).δ 0 e) =
        SSet.yonedaEquiv.symm (pointChain.{u} 0) :=
      (CommutativeModuleSimplex.chain_map e hech (SimplexCategory.δ 0)).trans
        (congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₀ rfl))
    refine CommutativeModuleSimplex.eq_of_toNerve_eq hch hch'
      (SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_naturality _ _).symm.trans
        (Eq.trans ?_ (SSet.yonedaEquiv_naturality _ _)))) ?_
    · exact congrArg (fun a ↦ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).δ 0
        (SSet.yonedaEquiv a)) halg.symm
    refine (CommutativeModuleSimplex.toNerve_map_eq η rfl (SimplexCategory.δ 0) hch
      (atStepEnd (FinPtd.fold 2)) (fun a ↦ ?_) (atStepEnd_toArrows _)).trans (Eq.trans ?_
        (CommutativeModuleSimplex.toNerve_map_eq e hech (SimplexCategory.δ 0) hch' (atPosition 1)
          (fun a ↦ ?_) (atPosition_toArrows 1)).symm)
    · rw [Subsingleton.elim (α := Fin 1) a.obj.left 0]
      rfl
    · rw [hηG, ← hFG]
      exact congrArg (fun Φ ↦ nerveMap Φ ≫ F) atStepEnd_foldLabel
    · rw [Subsingleton.elim (α := Fin 1) a.obj.left 0]
      rfl

omit halg hF hFG in
/-- The component of a restriction at a module is an edge over the algebras that is invertible
in `C`. -/
theorem exists_restrictionComponent [IsSymmetricMonoidal q]
    {R : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q A)} (hR : IsModuleRestriction q f R)
    (x : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) _⦋0⦌) :
    ∃ ν : (commutativeModules q) _⦋1⦌,
      CommutativeModuleSimplex.chain ν = SSet.yonedaEquiv.symm (pointChain.{u} 1) ∧
        CommutativeModuleSimplex.algebra ν = SSet.yonedaEquiv.symm f.edge ∧
        (commutativeModules q).δ 1 ν = (R.app _ x).1.1 ∧
        (commutativeModules q).δ 0 ν = x.1.1 ∧
        IsInvertibleEdge (SSet.Edge.mk' ((commutativeModules.forget q).app _ ν)) := by
  obtain ⟨ν, hνa, hνp, hνi⟩ := hR.exists_edge x
  exact ⟨ν.edge, (SSet.yonedaEquiv.symm_apply_apply _).symm.trans (congrArg SSet.yonedaEquiv.symm
      (hνp.trans (ComposableArrows.ext₁ rfl rfl rfl))),
    (SSet.yonedaEquiv.symm_apply_apply _).symm.trans (congrArg SSet.yonedaEquiv.symm hνa),
    ν.src_eq, ν.tgt_eq, isInvertibleEdge_of_edge_eq (f := ν.map (forget q)) rfl hνi⟩

omit halg hF hFG in
/-- **The coCartesian edge over the fold ends at the restriction of the end of the edge over the
fold given by the labels**, when both have colimit cones on the bar construction. -/
theorem exists_isInvertibleEdge_restriction_of_fold [IsSymmetricMonoidal q] (h : HasTransports q)
    {R : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q A)} (hR : IsModuleRestriction q f R)
    (X : (fibre (commutativeModulesOver.proj q A) (NFin.pt 2) : SSet.{u}) _⦋0⦌)
    (η : (commutativeModules q) _⦋1⦌)
    (hη : CommutativeModuleSimplex.chain η = SSet.yonedaEquiv.symm foldChain.{u})
    (hηA : CommutativeModuleSimplex.algebra η = SSet.yonedaEquiv.symm f.edge)
    (hηG : CommutativeModuleSimplex.toNerve η hη = nerveMap foldLabel ≫ F)
    (hηs : (commutativeModules q).δ 1 η = X.1.1)
    (z₁ : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) _⦋0⦌)
    (hηt : (commutativeModules q).δ 0 η = z₁.1.1)
    (hcolη : NerveCone.IsColimitOver q (nerveMap labelBarCone ≫ F))
    (Y : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌) (g : SSet.Edge X.1 Y.1)
    (hgp : (commutativeModulesOver.proj q A).app _ g.edge = (NFin.fold 2).edge)
    (hgt : LabelledSemiInert.IsTransport q (edgeFamily q g.edge.1)) :
    ∃ v : SSet.Edge Y (R.app _ z₁), IsInvertibleEdge v := by
  have : InnerFibration q := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  let S : SSet.{u} := (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})
  have hga : (toAlgebras q).app _ g.edge.1 = S.σ 0 A :=
    algebra_eq_of_mem g.edge.2
  have hgp' : (toFinPointed q).app _ g.edge.1 = (NFin.fold 2).edge := hgp
  have hgc : IsCoCartesianEdge (proj q) g.edge.1 := isCoCartesianEdge_of_isTransport h _ hgt
  have hsrc : (commutativeModules q).δ 1 η = (commutativeModules q).δ 1 g.edge.1 :=
    hηs.trans (congrArg Subtype.val g.src_eq).symm
  have hfa : (toAlgebras q).app _ η = f.edge :=
    (congrArg SSet.yonedaEquiv hηA).trans (Equiv.apply_symm_apply _ _)
  have hfp : (toFinPointed q).app _ η = (NFin.fold 2).edge :=
    (congrArg SSet.yonedaEquiv hη).trans (Equiv.apply_symm_apply _ _)
  obtain ⟨t₂, ht₂₂, ht₂₁, ht₂p⟩ := hgc.exists_two_simplex η hsrc
      ((S.σ 0 f.edge, NFin.{u}.σ 1 (NFin.fold 2).edge) : (S ⊗ NFin.{u}) _⦋2⦌)
      (Prod.ext
        (((δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) f.edge).trans
          (congrArg (S.σ 0) f.src_eq)).trans hga.symm)
        ((δ_comp_σ_succ_apply (1 : Fin 2) _).trans hgp'.symm))
      (Prod.ext
        ((δ_comp_σ_succ_apply (0 : Fin 2) f.edge).trans hfa.symm)
        ((δ_comp_σ_self_apply (1 : Fin 2) _).trans hfp.symm))
  have hch₂ : CommutativeModuleSimplex.chain t₂ = SSet.yonedaEquiv.symm foldStep.{u} :=
    (SSet.yonedaEquiv.symm_apply_apply _).symm.trans (congrArg SSet.yonedaEquiv.symm
      ((congrArg Prod.snd ht₂p).trans (congrArg
        (fun s : Fin (2 + 1) →o Fin (1 + 1) ↦ s.monotone.functor ⋙ foldChain.{u})
        (show (SimplexCategory.σ (1 : Fin 2)).toOrderHom = foldStepPos from
          OrderHom.ext _ _ (funext fun i : Fin (2 + 1) ↦ by fin_cases i <;> rfl)))))
  have hgch : CommutativeModuleSimplex.chain g.edge.1 = SSet.yonedaEquiv.symm foldChain.{u} :=
    (SSet.yonedaEquiv.symm_apply_apply _).symm.trans (congrArg SSet.yonedaEquiv.symm hgp)
  have hgalg : CommutativeModuleSimplex.algebra g.edge.1 = SSet.const A :=
    SSet.yonedaEquiv.injective (hga.trans
      (const_app_one (A := (Δ[1] : SSet.{u})) A (SSet.stdSimplex.objEquiv.symm (𝟙 _))).symm)
  let ε : (commutativeModules q) _⦋1⦌ := (commutativeModules q).δ 0 t₂
  have hεp : (proj q).app _ ε =
      ((f.edge, NFin.{u}.σ 0 (NFin.pt 1)) : (S ⊗ NFin.{u}) _⦋1⦌) := by
    rw [δ_naturality_apply, ht₂p]
    refine Prod.ext ?_ ?_
    · exact δ_comp_σ_self_apply (0 : Fin 2) f.edge
    · exact (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl
        (NFin.fold 2).edge).trans (congrArg (NFin.{u}.σ 0) (NFin.fold 2).tgt_eq)
  have hεch : CommutativeModuleSimplex.chain ε = SSet.yonedaEquiv.symm (pointChain.{u} 1) :=
    (SSet.yonedaEquiv.symm_apply_apply _).symm.trans (congrArg SSet.yonedaEquiv.symm
      ((congrArg Prod.snd hεp).trans (ComposableArrows.ext₁ rfl rfl rfl)))
  have hεA : CommutativeModuleSimplex.algebra ε = SSet.yonedaEquiv.symm f.edge :=
    (SSet.yonedaEquiv.symm_apply_apply _).symm.trans
      (congrArg SSet.yonedaEquiv.symm (congrArg Prod.fst hεp))
  -- both ends have colimit cones, so it is invertible in `C`
  have hval : ∀ (x : (commutativeModules q) _⦋1⦌)
      (hx : CommutativeModuleSimplex.chain x = SSet.yonedaEquiv.symm foldChain.{u}), x = η →
      CommutativeModuleSimplex.toNerve x hx = nerveMap foldLabel ≫ F := by
    rintro x hx rfl
    exact hηG
  have hεi : IsInvertibleEdge (SSet.Edge.mk' ((commutativeModules.forget q).app _ ε)) := by
    refine isInvertibleEdge_forget_of_isColimitOver t₂ hch₂
      (ht₂₂.symm ▸ hgch) (ht₂₁.symm ▸ hη) hεch
      (isColimitOver_foldBarCone_of_isTransport _ _ (ht₂₂.symm ▸ hgalg) (ht₂₂.symm ▸ hgt)) ?_
    rw [hval _ _ ht₂₁]
    exact (congrArg (NerveCone.IsColimitOver q)
      (congrArg (fun Φ ↦ nerveMap Φ ≫ F) foldBarCone_foldLabel.symm)).mp hcolη
  -- so its start is the restriction of the transport
  have hεs : Y.1.1 = (commutativeModules q).δ 1 ε :=
    (congrArg Subtype.val g.tgt_eq).symm.trans
      ((congrArg ((commutativeModules q).δ 0) ht₂₂).symm.trans
        (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) t₂))
  have hεt : (commutativeModules q).δ 0 ε = z₁.1.1 :=
    (δ_comp_δ_self_apply (i := (0 : Fin 2)) t₂).trans
      ((congrArg ((commutativeModules q).δ 0) ht₂₁).trans hηt)
  obtain ⟨ν₁, hν₁, hν₁A, hν₁s, hν₁t, hν₁i⟩ := exists_restrictionComponent f hR z₁
  exact exists_isInvertibleEdge_start ε ν₁ hεch hν₁ (hν₁A.trans hεA.symm)
    (hεt.trans hν₁t.symm) hεi hν₁i Y (R.app _ z₁) hεs hν₁s.symm

omit halg hF hFG in
/-- **The restricted transport of a module is the end of a coCartesian edge over the fold** out of
an object over `⟨2⟩` whose members are the restriction of `B` and the module. -/
theorem exists_foldEdge_of_isModuleTransport [IsSymmetricMonoidal q] (h : HasTransports q)
    (hq : HasColimitsOfShape (NDelta.{u} 1) (fibre q (NFin.pt 1) : SSet.{u}))
    {T : (commutativeModulesOver q A : SSet.{u}) ⟶ commutativeModulesOver q B}
    (hT : IsModuleTransport q f T)
    {F : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q B)}
    (hF : F ≫ (underlying (commutativeModulesOver.proj q B)).ι =
      (underlying (commutativeModulesOver.proj q A)).ι ≫ T)
    {R : (underlying (commutativeModulesOver.proj q B) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj q A)} (hR : IsModuleRestriction q f R)
    (M : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌) :
    ∃ (X : (fibre (commutativeModulesOver.proj q A) (NFin.pt 2) : SSet.{u}) _⦋0⦌)
      (e₀ : SSet.Edge X.1 (R.app _ (regularModule q B)).1) (e₁ : SSet.Edge X.1 M.1)
      (g : SSet.Edge X.1 (R.app _ (F.app _ M)).1),
      (commutativeModulesOver.proj q A).app _ g.edge = (NFin.fold 2).edge ∧
        IsCoCartesianEdge (commutativeModulesOver.proj q A) g.edge ∧
        (commutativeModulesOver.proj q A).app _ e₀.edge = (NFin.rho 2 0).edge ∧
        IsCoCartesianEdge (commutativeModulesOver.proj q A) e₀.edge ∧
        (commutativeModulesOver.proj q A).app _ e₁.edge = (NFin.rho 2 1).edge ∧
        IsCoCartesianEdge (commutativeModulesOver.proj q A) e₁.edge := by
  have : InnerFibration q := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  let S : SSet.{u} := (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})
  let pA := commutativeModulesOver.proj q A
  let pB := commutativeModulesOver.proj q B
  have : InnerFibration pA := ⟨MorphismProperty.of_isPullback
    (commutativeModulesOver.isPullback_proj q A) (innerFibration_proj q).mem⟩
  have : InnerFibration pB := ⟨MorphismProperty.of_isPullback
    (commutativeModulesOver.isPullback_proj q B) (innerFibration_proj q).mem⟩
  have : SSet.Quasicategory S := quasicategory_inf_fullSubcomplex _ _
  have : SSet.Quasicategory (S ⊗ NFin.{u} : SSet.{u}) := quasicategory_tensorObj S NFin.{u}
  have hMA : (toAlgebras q).app _ M.1.1 = A := (vertex_mem_fibre_iff _ _ _).1 M.1.2
  have hMp : pA.app _ M.1 = NFin.pt 1 := (vertex_mem_fibre_iff _ _ _).1 M.2
  let b : (S ⊗ NFin.{u}) _⦋1⦌ := (f.edge, NFin.{u}.σ 0 (NFin.pt 1))
  obtain ⟨e, hes, hep, het⟩ := exists_lift_isTransport h M.1.1 b (Prod.ext
    (f.src_eq.trans hMA.symm) ((δ_comp_σ_succ_apply (0 : Fin 1) _).trans hMp.symm))
  have hech : CommutativeModuleSimplex.chain e = SSet.yonedaEquiv.symm (pointChain.{u} 1) :=
    (SSet.yonedaEquiv.symm_apply_apply _).symm.trans (congrArg SSet.yonedaEquiv.symm
      ((congrArg Prod.snd hep).trans (ComposableArrows.ext₁ rfl rfl rfl)))
  have halg : CommutativeModuleSimplex.algebra e = SSet.yonedaEquiv.symm f.edge :=
    (SSet.yonedaEquiv.symm_apply_apply _).symm.trans
      (congrArg SSet.yonedaEquiv.symm (congrArg Prod.fst hep))
  obtain ⟨F₁, hF₁, hF₁G⟩ := h.exists_admissible (pointChain.{u} 1) _
    (CommutativeModuleSimplex.isInertPreserving_toNerve e hech)
  have hcol := (isTransport_toNerve_iff e hech).2 het F₁ hF₁ hF₁G top not_isInitialPart_top
  -- the comparison with the transport
  obtain ⟨η, hηa, hηp, hη₀, hη₁, hηc⟩ := hT
  let d : (commutativeModules q) _⦋1⦌ :=
    SSet.yonedaEquiv (lift (SSet.const M.1) (𝟙 Δ[1]) ≫ η)
  have hds : (commutativeModules q).δ 1 d = M.1.1 := by
    refine (δ_one_component η M.1).trans ?_
    rw [hη₀]
    rfl
  have hdt : (commutativeModules q).δ 0 d = (F.app _ M).1.1 := by
    refine (δ_zero_component η M.1).trans ?_
    rw [hη₁]
    exact congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app hF _) M).symm
  have hdp : (proj q).app _ d = b := by
    refine Prod.ext ?_ ?_
    · refine (SSet.yonedaEquiv_comp _ (toAlgebras q)).symm.trans ?_
      rw [Category.assoc, hηa]
      exact component_snd_yonedaEquiv_symm _ M.1
    · refine (SSet.yonedaEquiv_comp _ (toFinPointed q)).symm.trans ?_
      rw [Category.assoc, hηp, lift_fst_assoc, SSet.const_comp, hMp]
      exact const_app_one (A := (Δ[1] : SSet.{u})) (NFin.pt.{u} 1)
        (SSet.stdSimplex.objEquiv.symm (𝟙 _))
  have hec : IsCoCartesianEdge (proj q) e := isCoCartesianEdge_of_isTransport h e het
  obtain ⟨t, ht₂, ht₁, htp⟩ := hec.exists_two_simplex d (hds.trans hes.symm)
    ((S ⊗ NFin.{u}).σ 1 b) ((δ_comp_σ_succ_apply (1 : Fin 2) b).trans hep.symm)
    ((δ_comp_σ_self_apply (1 : Fin 2) b).trans hdp.symm)
  have hwp : (proj q).app _ ((commutativeModules q).δ 0 t) =
      ((S.σ 0 B, NFin.{u}.σ 0 (NFin.pt 1)) : (S ⊗ NFin.{u}) _⦋1⦌) := by
    rw [δ_naturality_apply, htp]
    refine (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl b).trans ?_
    exact Prod.ext (congrArg (S.σ 0) f.tgt_eq)
      (congrArg (NFin.{u}.σ 0) (show NFin.{u}.δ 0 (NFin.{u}.σ 0 (NFin.pt 1)) = NFin.pt 1 from
        δ_comp_σ_self_apply (0 : Fin 1) _))
  let w : (commutativeModulesOver q B : SSet.{u}) _⦋1⦌ :=
    ⟨_, edge_mem_commutativeModulesOver (congrArg Prod.fst hwp)⟩
  have hwc : IsCoCartesianEdge pB w :=
    IsCoCartesianEdge.of_isPullback (commutativeModulesOver.isPullback_proj q B)
      (IsCoCartesianEdge.second_of_triangle (innerFibration_proj q) t (ht₂.symm ▸ hec)
        (ht₁.symm ▸ hηc M.1))
  let w' : (underlying pB : SSet.{u}) _⦋1⦌ :=
    ⟨w, (Subcomplex.mem_ofSimplex_obj_iff _ _).2
      ⟨SimplexCategory.σ 0, (congrArg Prod.snd hwp).symm⟩⟩
  let z₁ : (underlying pB : SSet.{u}) _⦋0⦌ := (underlying pB : SSet.{u}).δ 1 w'
  have hz₁ : z₁.1.1 = (commutativeModules q).δ 0 e :=
    (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) t).symm.trans
      (congrArg ((commutativeModules q).δ 0) ht₂)
  let k : SSet.Edge z₁ (F.app _ M) := SSet.Edge.mk w' rfl (Subtype.ext (Subtype.ext
    ((δ_comp_δ_self_apply (i := (0 : Fin 2)) t).trans
      ((congrArg ((commutativeModules q).δ 0) ht₁).trans hdt))))
  have hk : IsInvertibleEdge k := by
    obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre k hwc
    exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  -- the pair and its edges
  obtain ⟨X, hX, hXF⟩ := exists_baseChangePair f halg hF₁ hF₁G
  obtain ⟨N₀, d₀, hN₀, hd₀p, hd₀c, hN₀F⟩ := exists_baseChangeLeg X hX hXF 0
  obtain ⟨M', d₁, hM', hd₁p, hd₁c, hM'F⟩ := exists_baseChangeLeg X hX hXF 1
  obtain rfl : M' = M := Subtype.ext (Subtype.ext (eq_of_toNerve_pairLeg hF₁G hM'
    ((vertex_mem_fibre_iff _ _ _).1 M'.1.2) hM'F _ hes hMA))
  obtain ⟨ν₀, hν₀, hν₀A, hν₀G, hν₀i, hν₀t⟩ := exists_restrictionEdge f halg hF₁ hF₁G
  let x₀ := regularModule q B
  obtain ⟨ν, hν, hνA, hνs, hνt, hνi⟩ := exists_restrictionComponent f hR x₀
  obtain ⟨v, hv⟩ := exists_isInvertibleEdge_start ν₀ ν hν₀ hν (hνA.trans hν₀A.symm)
    (hν₀t.trans hνt.symm) hν₀i hνi N₀ (R.app _ x₀)
    (eq_δ_of_toNerve_pairLeg f hν₀ hν₀G hν₀A hN₀ ((vertex_mem_fibre_iff _ _ _).1 N₀.1.2) hN₀F)
    hνs.symm
  obtain ⟨e₀, he₀p, he₀c⟩ :=
    exists_coCartesian_edge_trans (p := pA) ‹InnerFibration pA› d₀ hd₀c v hv
  -- the edge over the fold and its colimit cone
  obtain ⟨η, hη, hηA, hηG, hηs, hηt⟩ := exists_foldLabelEdge f halg hF₁ hF₁G X hX hXF
  have hsm : IsCoCartesianFibration q := IsSymmetricMonoidal.isCoCartesianFibration
  have hcolη : NerveCone.IsColimitOver q (nerveMap labelBarCone ≫ F₁) :=
    hcol.mapPair hsm
      (fun Z _ k z hk ↦ isColimitCylinder_whiskerRight_of_isCofinal
        isCofinal_nerveMap_labelBar hk)
      (γ := KanExtension.cone IsInitialPart (ComposableArrows.mk₀ LabelledSemiInert.top) ⋙
        LabelledSemiInert.forget _ ⋙ ObjectProperty.ι _ ⋙
          Comma.snd (pointChain.{u} 1) (𝟭 FinPtd.{u}))
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hF₁.1).trans rfl))
  -- it factors through the coCartesian edge over the fold
  obtain ⟨Y, g, hgp, hgc, hgt, -⟩ := exists_foldEdge_isRelativeTensorProduct h hq X
  obtain ⟨w₁, hw₁⟩ := exists_isInvertibleEdge_restriction_of_fold f h hR X η hη hηA hηG hηs z₁
    (hηt.trans hz₁.symm) hcolη Y g hgp hgt
  have : SSet.Quasicategory (commutativeModulesOver q A : SSet.{u}) :=
    quasicategory_of_innerFibration pA
  have : SSet.Quasicategory (underlying pA : SSet.{u}) := quasicategory_fibre pA _
  obtain ⟨w₂, hw₂⟩ := exists_isInvertibleEdge_trans (X := (underlying pA : SSet.{u}))
    w₁ (k.map R) hw₁ (hk.map R)
  obtain ⟨g', hg'p, hg'c⟩ := exists_coCartesian_edge_trans (p := pA) ‹InnerFibration pA›
    (y := Y) g hgc w₂ hw₂
  exact ⟨X, e₀, d₁, g', hg'p.trans hgp, hg'c, he₀p.trans hd₀p, he₀c, hd₁p, hd₁c⟩

end InfinityCat
