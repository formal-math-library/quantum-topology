import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.HasTransports
import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.LiftCones
import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.RestrictionAdjunction
import Canon.Lemmas.InfinityCat.Proofs.BaseChangeFold
import Canon.Lemmas.InfinityCat.Proofs.ModulesTensorProduct
import Canon.Lemmas.InfinityCat.CartesianEquivalenceOver
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.CoCartesianFactor

/-!
# Edges over the fold with colimit cones on the bar construction are coCartesian

Let `e` be an edge of `Mod_A(C)^⊗` over the fold of two points.  A transport from its start is
coCartesian, so `e` is the transport followed by an edge over `⟨1⟩`.  If the values of `e` form a
colimit cone on the bar construction, or more generally one with invertible comparison from every
colimit cone, that edge is invertible in `C`; forgetting the action reflects invertible edges, so `e` is coCartesian (Lurie, *Higher
algebra*, Theorem 4.5.2.1).

## Main results

* `InfinityCat.commutativeModules.isInvertibleEdge_of_forget`
* `InfinityCat.commutativeModulesOver.isCoCartesianEdge_of_forall_isInvertibleEdge`
* `InfinityCat.commutativeModulesOver.isCoCartesianEdge_of_isColimitOver_foldBarCone`
* `InfinityCat.commutativeModulesOver.isCoCartesianEdge_of_isColimitCocone_foldBarCone`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.SemiInertOver

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} [IsSymmetricMonoidal q]

/-- An edge of modules over `⟨1⟩` and over an identity of algebras is invertible if the edge
under it in `C` is. -/
theorem commutativeModules.isInvertibleEdge_of_forget {x y : (commutativeModules q) _⦋0⦌}
    (e : Edge x y) (hp : (toFinPointed q).app _ e.edge = NFin.{u}.σ 0 (NFin.pt 1))
    {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}
    (ha : (toAlgebras q).app _ e.edge = (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).σ 0 A)
    (hf : IsInvertibleEdge (e.map (forget q))) : IsInvertibleEdge e := by
  have : InnerFibration q := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  let E : SSet.{u} := fibre (toFinPointed q) (NFin.pt 1)
  let ε : E _⦋1⦌ := ⟨e.edge, mem_fibre_of_app_eq (SimplexCategory.σ 0) hp⟩
  have hε := isCartesianEdge_of_isInvertibleEdge_forget q ε
    (isInvertibleEdge_of_edge_eq (f := e.map (forget q)) rfl hf)
  have h := IsCartesianEdge.isInvertibleEdge_of_degenerate
    _root_.FurtherTheory.innerFibration_fibre_toAlgebras (Edge.mk' ε) hε (s := A) ha
  exact isInvertibleEdge_of_edge_eq (f := (Edge.mk' ε).map (fibre (toFinPointed q) (NFin.pt 1)).ι)
    (f' := e) rfl (h.map _)

namespace commutativeModulesOver

variable {A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}
  (hq : IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) q)

include hq

/-- **An edge over the fold is coCartesian if it is invertible from every colimit cone**: whenever
two cones on the bar construction over the fold and an identity are a colimit cone and that of the
values of the edge, the edge between their apices is invertible. -/
theorem isCoCartesianEdge_of_forall_isInvertibleEdge
    (e : (commutativeModulesOver q A : SSet.{u}) _⦋1⦌)
    (he : CommutativeModuleSimplex.chain e.1 = SSet.yonedaEquiv.symm foldChain.{u})
    (hinvert : ∀ P : nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin (1 + 1))) ⟶ C,
      P ≫ q = nerveMap foldStepCones ≫ target foldStep →
      NerveCone.IsColimitOver q (nerveMap (NerveCone.inclZero (DeltaN.{u} 1)ᵒᵖ 1) ≫ P) →
      nerveMap (NerveCone.mapVertices (DeltaN.{u} 1)ᵒᵖ (NerveCone.succVertices 0)) ≫ P =
        nerveMap foldBarCone ≫ CommutativeModuleSimplex.toNerve e.1 he →
      IsInvertibleEdge
        (Edge.mk' (SSet.yonedaEquiv (NerveCone.rightSimplex (DeltaN.{u} 1)ᵒᵖ 1 ≫ P)))) :
    IsCoCartesianEdge (proj q A) e := by
  have hin : InnerFibration q := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  have h := commutativeModules.hasTransports hq
  let p := proj q A
  have hp : InnerFibration p := (isCoCartesianFibration_proj q A
    (commutativeModules.isCoCartesianFibration_proj_of_transports h)).1
  have : SSet.Quasicategory (commutativeModulesOver q A : SSet.{u}) :=
    quasicategory_of_innerFibration p
  let M : SSet.{u} := commutativeModulesOver q A
  let alg : SSet.{u} := operadAlgebras (𝟙 NFin.{u}) q
  have hep : p.app _ e = (NFin.fold.{u} 2).edge :=
    (congrArg SSet.yonedaEquiv he).trans (Equiv.apply_symm_apply _ _)
  let X : (fibre p (NFin.pt 2) : SSet.{u}) _⦋0⦌ := ⟨M.δ 1 e, (vertex_mem_fibre_iff p _ _).2 (by
    rw [δ_naturality_apply, hep]
    exact (NFin.fold 2).src_eq)⟩
  let Y : (underlying p : SSet.{u}) _⦋0⦌ := ⟨M.δ 0 e, (vertex_mem_fibre_iff p _ _).2 (by
    rw [δ_naturality_apply, hep]
    exact (NFin.fold 2).tgt_eq)⟩
  let e' : Edge X.1 Y.1 := Edge.mk e rfl rfl
  -- the transport from the start and the edge after it
  obtain ⟨Y₀, f, hfp, hf, hft, -⟩ :=
    exists_foldEdge_isRelativeTensorProduct h (hq.1 _ rfl) X
  have hY₀ : p.app _ Y₀.1 = NFin.pt 1 := (vertex_mem_fibre_iff p _ _).1 Y₀.2
  have hY : p.app _ Y.1 = NFin.pt 1 := (vertex_mem_fibre_iff p _ _).1 Y.2
  obtain ⟨hy, hφ⟩ := homEquiv_comp_eqToHom (f.map p) (e'.map p) (hfp.trans hep.symm)
  obtain ⟨s, hs, ⟨c⟩⟩ := hf.exists_comp_eq e' _ hφ
  have hsp : p.app _ s.edge = NFin.{u}.σ 0 (NFin.pt 1) := by
    have key : ∀ {a b : NFin.{u} _⦋0⦌} (g : Edge a b) (hab : a = b),
        nerve.homEquiv g = eqToHom (congrArg nerveEquiv hab) → g.edge = NFin.{u}.σ 0 a := by
      rintro a b g rfl hg
      rw [nerve.homEquiv.injective (hg.trans (nerve.homEquiv_id _).symm)]
      rfl
    exact (key (s.map p) (hY₀.trans hY.symm) hs).trans (congrArg (NFin.{u}.σ 0) hY₀)
  -- the triangle
  let t : M _⦋2⦌ := c.simplex
  have ht₂ : M.δ 2 t = f.edge := c.d₂
  have ht₁ : M.δ 1 t = e := c.d₁
  have ht₀ : M.δ 0 t = s.edge := c.d₀
  have htp : p.app _ t = NFin.{u}.σ 1 (NFin.fold.{u} 2).edge := by
    refine nerve_ext_two ?_ ?_
    · refine (δ_naturality_apply p 2 t).symm.trans
        ((congrArg (p.app _) ht₂).trans (hfp.trans ?_))
      exact (δ_comp_σ_succ_apply (1 : Fin 2) _).symm
    · refine (δ_naturality_apply p 0 t).symm.trans ((congrArg (p.app _) ht₀).trans (hsp.trans ?_))
      refine Eq.symm ((δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans ?_)
      exact congrArg (NFin.{u}.σ 0) (NFin.fold 2).tgt_eq
  have hch : ∀ {n : ℕ} (z : M _⦋n⦌) (σ : ComposableArrows FinPtd.{u} n), p.app _ z = σ →
      CommutativeModuleSimplex.chain z.1 = SSet.yonedaEquiv.symm σ := fun z σ hz ↦
    (SSet.yonedaEquiv.symm_apply_apply _).symm.trans (congrArg SSet.yonedaEquiv.symm hz)
  have hchain : CommutativeModuleSimplex.chain t.1 = SSet.yonedaEquiv.symm foldStep.{u} :=
    hch t _ (htp.trans (ComposableArrows.ext₂ rfl rfl rfl rfl rfl))
  have h₂ : CommutativeModuleSimplex.chain (M.δ 2 t).1 = SSet.yonedaEquiv.symm foldChain.{u} :=
    hch _ _ ((congrArg (p.app _) ht₂).trans hfp)
  have h₁ : CommutativeModuleSimplex.chain (M.δ 1 t).1 = SSet.yonedaEquiv.symm foldChain.{u} :=
    hch _ _ ((congrArg (p.app _) ht₁).trans hep)
  have h₀ : CommutativeModuleSimplex.chain (M.δ 0 t).1 =
      SSet.yonedaEquiv.symm (MarkedPointed.pointChain.{u} 1) :=
    hch _ _ ((congrArg (p.app _) ht₀).trans (hsp.trans (ComposableArrows.ext₁ rfl rfl rfl)))
  have halg : CommutativeModuleSimplex.algebra (M.δ 2 t).1 = SSet.const A := by
    obtain ⟨θ, hθ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 (M.δ 2 t).2
    refine SSet.yonedaEquiv.injective (hθ.symm.trans ?_)
    exact (congrArg (fun η : ⦋1⦌ ⟶ ⦋0⦌ ↦ alg.map η.op A) (Subsingleton.elim _ _))
  have hc₂ := isColimitOver_foldBarCone_of_isTransport (M.δ 2 t).1 h₂ halg (ht₂.symm ▸ hft)
  obtain ⟨P, hP, e₂, e₁, hedge⟩ := exists_foldStepPrism t.1 hchain h₂ h₁ h₀
  have move : ∀ (z : M _⦋1⦌), z = e → ∀ hz,
      nerveMap foldBarCone ≫ CommutativeModuleSimplex.toNerve z.1 hz =
        nerveMap foldBarCone ≫ CommutativeModuleSimplex.toNerve e.1 he :=
    fun z hz ↦ hz ▸ fun _ ↦ rfl
  have hinv : IsInvertibleEdge
      (Edge.mk' ((commutativeModules.forget q).app _ ((commutativeModules q).δ 0 t.1))) :=
    isInvertibleEdge_of_edge_eq (f := Edge.mk' _) hedge
      (hinvert P hP (e₂.symm ▸ hc₂) (e₁.trans (move _ ht₁ h₁)))
  -- the edge after the transport is invertible
  have hs' : IsInvertibleEdge (s.map (commutativeModulesOver q A).ι) := by
    refine commutativeModules.isInvertibleEdge_of_forget _ hsp (A := A) ?_
      (isInvertibleEdge_of_edge_eq (congrArg (fun z ↦ (commutativeModules.forget q).app _ z.1) ht₀)
        hinv)
    obtain ⟨θ, hθ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 s.edge.2
    exact hθ.symm.trans (congrArg (fun η : ⦋1⦌ ⟶ ⦋0⦌ ↦ alg.map η.op A) (Subsingleton.elim _ _))
  have hin' : InnerFibration (commutativeModules.proj q) := commutativeModules.innerFibration_proj q
  have : SSet.Quasicategory alg := quasicategory_inf_fullSubcomplex _ _
  have : SSet.Quasicategory (alg ⊗ NFin.{u} : SSet.{u}) := quasicategory_tensorObj alg NFin.{u}
  have : SSet.Quasicategory (commutativeModules q) :=
    quasicategory_of_innerFibration (commutativeModules.proj q)
  have hsc : IsCoCartesianEdge p (M.δ 0 t) := by
    refine IsCoCartesianEdge.of_isPullback (isPullback_proj q A) ?_
    obtain ⟨I⟩ := hs'.nonempty_invStruct
    exact isCoCartesianEdge_of_invStruct (commutativeModules.proj q) ⟨I.ofEq (congrArg Subtype.val ht₀.symm)⟩
  have := IsCoCartesianEdge.comp_triangle hp t (ht₂.symm ▸ hf) hsc
  exact ht₁ ▸ this

/-- **An edge over the fold whose values form a colimit cone on the bar construction is
coCartesian.** -/
theorem isCoCartesianEdge_of_isColimitOver_foldBarCone
    (e : (commutativeModulesOver q A : SSet.{u}) _⦋1⦌)
    (he : CommutativeModuleSimplex.chain e.1 = SSet.yonedaEquiv.symm foldChain.{u})
    (hcol : NerveCone.IsColimitOver q
      (nerveMap foldBarCone ≫ CommutativeModuleSimplex.toNerve e.1 he)) :
    IsCoCartesianEdge (proj q A) e :=
  isCoCartesianEdge_of_forall_isInvertibleEdge hq e he fun P hP hc₀ he₁ ↦
    isInvertibleEdge_rightSimplex_of_isColimitOver P hP hc₀ (he₁.symm ▸ hcol)

/-- **An edge over the fold whose values, moved to the fibre over `⟨1⟩`, form a colimit cocone is
coCartesian.** -/
theorem isCoCartesianEdge_of_isColimitCocone_foldBarCone
    (e : (commutativeModulesOver q A : SSet.{u}) _⦋1⦌)
    (he : CommutativeModuleSimplex.chain e.1 = SSet.yonedaEquiv.symm foldChain.{u})
    (H : Δ[1] ⊗ nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1)) ⟶ C)
    (hHq : H ≫ q = NerveCone.toApex (foldBarCone ⋙ ObjectProperty.ι _ ⋙
      Comma.snd foldChain (𝟭 FinPtd.{u})))
    (hH₀ : atEnd 0 H = nerveMap foldBarCone ≫ CommutativeModuleSimplex.toNerve e.1 he)
    (hH : ∀ v, IsCoCartesianEdge q (component H v))
    (F : nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1)) ⟶ (fibre q (NFin.pt 1) : SSet.{u}))
    (hF : F ≫ (fibre q (NFin.pt 1)).ι = atEnd 1 H)
    (hc : IsColimitCocone (NerveCone.cylinder _ ≫ F)
      (F.app _ (NerveCone.rightVertex _ 0 0))) :
    IsCoCartesianEdge (proj q A) e := by
  refine isCoCartesianEdge_of_isColimitOver_foldBarCone hq e he (hH₀ ▸ ?_)
  refine NerveCone.isColimitOver_of_toApex IsSymmetricMonoidal.isCoCartesianFibration _ hH hHq ?_
  rw [← hF]
  exact NerveCone.isColimitOver_of_isColimitCocone_of_isCompatible (q := q)
    (φ := nerveMap (𝟭 (DeltaN.{u} 1)ᵒᵖ)) (isCofinal_nerveMap_of_adjunction Adjunction.id) hq
    (s := FinPtd.of 1) hc

end commutativeModulesOver

end InfinityCat
