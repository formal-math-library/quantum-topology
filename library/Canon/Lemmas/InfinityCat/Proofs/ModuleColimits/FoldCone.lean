import Canon.Lemmas.InfinityCat.CoCartesianFactor
import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.HasTransports
import Canon.Lemmas.InfinityCat.KanExtension.ApexEdge
import Canon.Lemmas.InfinityCat.Proofs.BaseChangeFold
import Canon.Lemmas.InfinityCat.Proofs.ModulesTensorProduct

/-!
# The values of coCartesian edges over the fold are colimit cones

Let `e` be an edge of `Mod_A(C)^⊗` over the fold of two points.  A transport from its start is
coCartesian, so `e` is the transport followed by an edge over `⟨1⟩`, which is invertible if `e` is
coCartesian.  So the values of `e` form a colimit cone on the bar construction, as those of the
transport do (Lurie, *Higher algebra*, Theorem 4.5.2.1).

## Main results

* `InfinityCat.commutativeModulesOver.exists_transportPrism`
* `InfinityCat.commutativeModulesOver.isColimitOver_foldBarCone_of_isCoCartesianEdge`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.SemiInertOver

noncomputable section

namespace InfinityCat.commutativeModulesOver

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} [IsSymmetricMonoidal q]
  {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}
  (hq : IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) q)

include hq

omit [IsSymmetricMonoidal q] hq in
/-- The chain of a module is its image in pointed finite sets. -/
theorem chain_eq_of_proj_eq {n : ℕ} {z : (commutativeModulesOver q A : SSet.{u}) _⦋n⦌}
    {σ : ComposableArrows FinPtd.{u} n} (hz : (proj q A).app _ z = σ) :
    CommutativeModuleSimplex.chain z.1 = SSet.yonedaEquiv.symm σ :=
  (SSet.yonedaEquiv.symm_apply_apply _).symm.trans (congrArg SSet.yonedaEquiv.symm hz)

/-- **An edge over the fold is a transport followed by an edge over an identity.** -/
theorem exists_transportTriangle (e : (commutativeModulesOver q A : SSet.{u}) _⦋1⦌)
    (he : (proj q A).app _ e = (NFin.fold.{u} 2).edge) :
    ∃ t : (commutativeModulesOver q A : SSet.{u}) _⦋2⦌,
      (commutativeModulesOver q A : SSet.{u}).δ 1 t = e ∧
      (proj q A).app _ t = NFin.{u}.σ 1 (NFin.fold.{u} 2).edge ∧
      IsCoCartesianEdge (proj q A) ((commutativeModulesOver q A : SSet.{u}).δ 2 t) ∧
      LabelledSemiInert.IsTransport q
        (commutativeModules.edgeFamily q ((commutativeModulesOver q A : SSet.{u}).δ 2 t).1) := by
  have hin : InnerFibration q := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  have h := commutativeModules.hasTransports hq
  let p := proj q A
  have hp : InnerFibration p := (isCoCartesianFibration_proj q A
    (commutativeModules.isCoCartesianFibration_proj_of_transports h)).1
  have : SSet.Quasicategory (commutativeModulesOver q A : SSet.{u}) :=
    quasicategory_of_innerFibration p
  let M : SSet.{u} := commutativeModulesOver q A
  let X : (fibre p (NFin.pt 2) : SSet.{u}) _⦋0⦌ := ⟨M.δ 1 e, (vertex_mem_fibre_iff p _ _).2 (by
    rw [δ_naturality_apply, he]
    exact (NFin.fold 2).src_eq)⟩
  let e' : Edge X.1 (M.δ 0 e) := Edge.mk e rfl rfl
  have hY : p.app _ (M.δ 0 e) = NFin.pt 1 := by
    rw [δ_naturality_apply, he]
    exact (NFin.fold 2).tgt_eq
  obtain ⟨Y₀, f, hfp, hf, hft, -⟩ :=
    exists_foldEdge_isRelativeTensorProduct h (hq.1 _ rfl) X
  have hY₀ : p.app _ Y₀.1 = NFin.pt 1 := (vertex_mem_fibre_iff p _ _).1 Y₀.2
  obtain ⟨hy, hφ⟩ := homEquiv_comp_eqToHom (f.map p) (e'.map p) (hfp.trans he.symm)
  obtain ⟨s, hs, ⟨c⟩⟩ := hf.exists_comp_eq e' _ hφ
  have hsp : p.app _ s.edge = NFin.{u}.σ 0 (NFin.pt 1) := by
    have key : ∀ {a b : NFin.{u} _⦋0⦌} (g : Edge a b) (hab : a = b),
        nerve.homEquiv g = eqToHom (congrArg nerveEquiv hab) → g.edge = NFin.{u}.σ 0 a := by
      rintro a b g rfl hg
      rw [nerve.homEquiv.injective (hg.trans (nerve.homEquiv_id _).symm)]
      rfl
    exact (key (s.map p) (hY₀.trans hY.symm) hs).trans (congrArg (NFin.{u}.σ 0) hY₀)
  refine ⟨c.simplex, c.d₁, nerve_ext_two ?_ ?_, c.d₂.symm ▸ hf, c.d₂.symm ▸ hft⟩
  · refine (δ_naturality_apply p 2 c.simplex).symm.trans
      ((congrArg (p.app _) c.d₂).trans (hfp.trans ?_))
    exact (δ_comp_σ_succ_apply (1 : Fin 2) _).symm
  · refine (δ_naturality_apply p 0 c.simplex).symm.trans
      ((congrArg (p.app _) c.d₀).trans (hsp.trans ?_))
    refine Eq.symm ((δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans ?_)
    exact congrArg (NFin.{u}.σ 0) (NFin.fold 2).tgt_eq

/-- **An edge over the fold gives two cones on the bar construction**, the colimit cone of a
transport and that of its own values, with the edge under the one after the transport between their
apices. -/
theorem exists_transportPrism (e : (commutativeModulesOver q A : SSet.{u}) _⦋1⦌)
    (he : CommutativeModuleSimplex.chain e.1 = SSet.yonedaEquiv.symm foldChain.{u}) :
    ∃ (t : (commutativeModulesOver q A : SSet.{u}) _⦋2⦌)
      (P : nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin (1 + 1))) ⟶ C),
      (commutativeModulesOver q A : SSet.{u}).δ 1 t = e ∧
      (proj q A).app _ ((commutativeModulesOver q A : SSet.{u}).δ 0 t) =
        NFin.{u}.σ 0 (NFin.pt 1) ∧
      IsCoCartesianEdge (proj q A) ((commutativeModulesOver q A : SSet.{u}).δ 2 t) ∧
      P ≫ q = nerveMap foldStepCones ≫ target foldStep ∧
      NerveCone.IsColimitOver q (nerveMap (NerveCone.inclZero (DeltaN.{u} 1)ᵒᵖ 1) ≫ P) ∧
      nerveMap (NerveCone.mapVertices (DeltaN.{u} 1)ᵒᵖ (NerveCone.succVertices 0)) ≫ P =
        nerveMap foldBarCone ≫ CommutativeModuleSimplex.toNerve e.1 he ∧
      SSet.yonedaEquiv (NerveCone.rightSimplex (DeltaN.{u} 1)ᵒᵖ 1 ≫ P) =
        (commutativeModules.forget q).app _
          ((commutativeModulesOver q A : SSet.{u}).δ 0 t).1 := by
  obtain ⟨t, rfl, htp, hf, hft⟩ := exists_transportTriangle hq e
    ((congrArg SSet.yonedaEquiv he).trans (Equiv.apply_symm_apply _ _))
  let M : SSet.{u} := commutativeModulesOver q A
  have hδ : ∀ i, (proj q A).app _ (M.δ i t) = NFin.{u}.δ i (NFin.{u}.σ 1 (NFin.fold.{u} 2).edge) :=
    fun i ↦ (δ_naturality_apply (proj q A) i t).trans (congrArg (NFin.{u}.δ i) htp)
  have h₂ := chain_eq_of_proj_eq (σ := foldChain.{u}) ((hδ 2).trans
    (δ_comp_σ_succ_apply (1 : Fin 2) _))
  have hδ₀ : (proj q A).app _ (M.δ 0 t) = NFin.{u}.σ 0 (NFin.pt 1) :=
    (hδ 0).trans ((δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans
      (congrArg (NFin.{u}.σ 0) (NFin.fold 2).tgt_eq))
  have halg : CommutativeModuleSimplex.algebra (M.δ 2 t).1 = SSet.const A := by
    obtain ⟨θ, hθ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 (M.δ 2 t).2
    refine SSet.yonedaEquiv.injective (hθ.symm.trans ?_)
    exact (congrArg (fun η : ⦋1⦌ ⟶ ⦋0⦌ ↦
      (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).map η.op A) (Subsingleton.elim _ _))
  obtain ⟨P, hP, e₂, e₁, hedge⟩ := exists_foldStepPrism t.1
    (chain_eq_of_proj_eq (htp.trans (ComposableArrows.ext₂ rfl rfl rfl rfl rfl))) h₂ he
    (chain_eq_of_proj_eq (hδ₀.trans (ComposableArrows.ext₁ rfl rfl rfl)))
  exact ⟨t, P, rfl, hδ₀, hf, hP,
    e₂.symm ▸ isColimitOver_foldBarCone_of_isTransport (M.δ 2 t).1 h₂ halg hft, e₁, hedge⟩

/-- **The values of a coCartesian edge over the fold form a colimit cone on the bar
construction.** -/
theorem isColimitOver_foldBarCone_of_isCoCartesianEdge
    (e : (commutativeModulesOver q A : SSet.{u}) _⦋1⦌)
    (he : CommutativeModuleSimplex.chain e.1 = SSet.yonedaEquiv.symm foldChain.{u})
    (hcc : IsCoCartesianEdge (proj q A) e) :
    NerveCone.IsColimitOver q
      (nerveMap foldBarCone ≫ CommutativeModuleSimplex.toNerve e.1 he) := by
  have hin : InnerFibration q := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  obtain ⟨t, P, rfl, ht₀, hf, hP, hc, e₁, hedge⟩ := exists_transportPrism hq e he
  have hp : InnerFibration (proj q A) := (isCoCartesianFibration_proj q A
    (commutativeModules.isCoCartesianFibration_proj_of_transports
      (commutativeModules.hasTransports hq))).1
  obtain ⟨I⟩ := (IsCoCartesianEdge.second_of_triangle hp t hf hcc).invStruct_of_degenerate ht₀
  let q' : C ⟶ nerve FinPtd.{u} := q
  have : InnerFibration q' := hin
  refine e₁ ▸ NerveCone.IsColimitOver.of_isCoCartesianEdge (p := q') P hc (hedge ▸ ?_)
  exact isCoCartesianEdge_of_invStruct q
    ⟨((I.map (commutativeModulesOver q A).ι).map (commutativeModules.forget q)).ofEq rfl⟩

end InfinityCat.commutativeModulesOver
