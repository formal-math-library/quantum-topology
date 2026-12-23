import Canon.Lemmas.LanglandsTheory.Family.Proofs.LocalUniversalEdges
import Canon.Lemmas.LanglandsTheory.HalfTwist.PartLoops
import Canon.Lemmas.LanglandsTheory.Hecke.ChainSigns
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.PartLoops
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.EdgeUniversalValue

/-!
# Universal values keep half twists on the local spaces

Over an output of Hecke kind some input of Hecke kind reaches it.  Changing the signs of the roots
of the runs with that input is an element of the centre of the fibres of chains with roots,
trivial on those of the other inputs and carried to the change of sign of the root at the output.
So the end of an edge with universal values is half-twisted when its start is.

## Main results

* `LanglandsTheory.isHalfTwisted_end_of_isUniversalLocalEdge`
-/

universe u w

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
  LanglandsSpectral

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

/-- Runs with marked inputs correspond along a map that takes a Hecke input to the marked one. -/
theorem hasMark_comap_iff {ρ ρ' : FactorisationOperation.{w}} (f : ρ ⟶ ρ')
    {a : Fin ρ.src.index.card} {a' : Fin ρ'.src.index.card}
    (hk : (ρ.src.colour a).isHecke = true) (hi : f.pre.index a = some a') (E : RootSet ρ') :
    Hecke.HasMark (RootSet.comap f E) a ↔ Hecke.HasMark E a' := by
  constructor
  · rintro ⟨c, ⟨-, x, hx, hcx, -⟩, hcm⟩
    obtain rfl : c = a := Fin.ext hcm
    exact ⟨x, hx, congrArg Fin.val (Option.some_injective _ (hcx.symm.trans hi))⟩
  · rintro ⟨x, hx, hxm⟩
    obtain rfl : x = a' := Fin.ext hxm
    exact ⟨a, ⟨hk, x, hx, hi, (E.subset_heckeInputs hx).2⟩, rfl⟩

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- Changes of sign at marked inputs commute with a map over an operation that takes one input to
the other. -/
theorem markNeg_naturality_of_operation {A B : RootedChainPoint.{u, u + 1} k H X} (φ : A ⟶ B)
    {ρ ρ' : FactorisationOperation.{u + 1}} (hA : A.chain.operation = ρ)
    (hB : B.chain.operation = ρ') (f : ρ ⟶ ρ')
    (hφ : (RootedChainPoint.Hom.chain φ).operation = eqToHom hA ≫ f ≫ eqToHom hB.symm)
    {a : Fin ρ.src.index.card} {a' : Fin ρ'.src.index.card}
    (hk : (ρ.src.colour a).isHecke = true) (hi : f.pre.index a = some a') :
    Hecke.markNeg A a ≫ φ = φ ≫ Hecke.markNeg B a' := by
  subst hA hB
  obtain rfl : (RootedChainPoint.Hom.chain φ).operation = f :=
    hφ.trans ((Category.id_comp _).trans (Category.comp_id _))
  exact Hecke.markNeg_naturality φ (hasMark_comap_iff _ hk hi)

/-- Changes of sign at a marked input are natural in the fibre over an operation. -/
theorem markNeg_fibre_naturality {ρ : FactorisationOperation.{u + 1}} (a : Fin ρ.src.index.card)
    (hk : (ρ.src.colour a).isHecke = true)
    {b d : (RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ} (φ : b ⟶ d) :
    Hecke.markNeg b.1 a ≫ φ.1 = φ.1 ≫ Hecke.markNeg d.1 a :=
  markNeg_naturality_of_operation φ.1 b.2 d.2 (𝟙 ρ) (by
    rw [Category.id_comp, eqToHom_trans]
    exact fiber_map_fst (RootedChainPoint.toBase k H X) φ) hk rfl

/-- The sign is constant on operations and algebras. -/
theorem toBase_map_markNeg (A : RootedChainPoint.{u, u + 1} k H X) (m : ℕ) :
    (RootedChainPoint.toBase k H X).map (Hecke.markNeg A m) = 𝟙 _ :=
  rfl

variable (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- The change of sign at a marked input commutes with transport along a map that takes a Hecke
input to the marked one. -/
theorem markNeg_transportHom {ρ ρ' : FactorisationOperation.{u + 1}} (f : ρ ⟶ ρ')
    {a : Fin ρ.src.index.card} {a' : Fin ρ'.src.index.card}
    (hk : (ρ.src.colour a).isHecke = true) (hi : f.pre.index a = some a')
    (b : (RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ) :
    transportHom (RootedChainPoint.toBase k H X) (exists_isHomLift_of_leftFibrations hL) f b ≫
        Hecke.markNeg (transportObj (RootedChainPoint.toBase k H X)
          (exists_isHomLift_of_leftFibrations hL) f b).1 a' =
      Hecke.markNeg b.1 a ≫
        transportHom (RootedChainPoint.toBase k H X) (exists_isHomLift_of_leftFibrations hL) f b :=
  (markNeg_naturality_of_operation _ b.2 (transportObj _ _ f b).2 f
    (congrArg Prod.fst (map_transportHom (RootedChainPoint.toBase k H X)
      (exists_isHomLift_of_leftFibrations hL) f b)) hk hi).symm

/-- The only run over the identity of a colour holds that colour. -/
theorem hasMark_of_hom_eq_id {ρ : FactorisationOperation.{w}} {Y : FactorisationOperad.{w}}
    {c : Fin Y.index.card} (h : ρ = ⟨Y, Y, 𝟙 Y, c⟩) (D : RootSet ρ) : Hecke.HasMark D c := by
  subst h
  obtain ⟨a, ha⟩ := D.nonempty
  exact ⟨a, ha, congrArg Fin.val (Option.some_injective _ (D.subset_heckeInputs ha).2)⟩

/-- A run over the identity of a colour does not hold another colour. -/
theorem not_hasMark_of_hom_eq_id {ρ : FactorisationOperation.{w}} {Y : FactorisationOperad.{w}}
    {c : Fin Y.index.card} (h : ρ = ⟨Y, Y, 𝟙 Y, c⟩) {m : ℕ} (hm : m ≠ c) (D : RootSet ρ) :
    ¬ Hecke.HasMark D m := by
  subst h
  rintro ⟨a, ha, rfl⟩
  exact hm (congrArg Fin.val (Option.some_injective _ (D.subset_heckeInputs ha).2))

/-- The part at one position of one level is the identity of its colour. -/
theorem toOperation_part_eq {n : ℕ} (σ : ComposableArrows FactorisationOperad.{w} n)
    (i : Fin (n + 1)) (b : Fin (FactorisationOperad.toFinPtd.obj (σ.obj i)).card) :
    (SubOperation.toOperation σ).obj ⟨i, i, i, le_rfl, le_rfl, b⟩ =
      (⟨σ.obj i, σ.obj i, 𝟙 _, b⟩ : FactorisationOperation.{w}) :=
  congrArg (fun g => (⟨_, _, g, b⟩ : FactorisationOperation.{w})) (σ.map_id i)

/-- The loop of the sign over the identity of a colour of Hecke kind is a loop of negation. -/
theorem isNegationLoop_signLoop {ρ : FactorisationOperation.{u + 1}}
    {Y : FactorisationOperad.{u + 1}} {c : Fin Y.index.card} (hρ : ρ = ⟨Y, Y, 𝟙 Y, c⟩)
    (hk : (Y.colour c).isHecke = true) {m : ℕ} (hm : m = c)
    (hn : ∀ {b d : (RootedChainPoint.toBase k H X ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ}
      (φ : b ⟶ d), Hecke.markNeg b.1 m ≫ φ.1 = φ.1 ≫ Hecke.markNeg d.1 m)
    (v : (Prestack.dgPoints (operationFibre (RootedChainPoint.toBase k H X)
      (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL)
      ρ).deRham : SSet.{u + 1}) _⦋0⦌) :
    IsNegationLoop ((pullback.snd _ (pullback.fst (automorphicPoints.toAlgebras k H X)
        (toAnimated k) ≫ automorphicPoints.toOperation k H X)).app _
      ((Hecke.fibreSpaceIso (exists_isHomLift_of_leftFibrations hL)
        (existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X)
        (leftFibrations_localPoints hL) ρ).hom.app _
          (Hecke.signLoop (exists_isHomLift_of_leftFibrations hL)
            (existsUnique_factor_of_leftFibrations hL) ρ (ε := fun b => Hecke.markNeg b.1 m)
            (fun b => toBase_map_markNeg b.1 m) (fun φ => hn φ)
            (fun b => Hecke.markNeg_comp_self b.1 m) v))) := by
  obtain ⟨A, hA⟩ : ∃ A, A = (v.1.1.1.1.obj 0).1 := ⟨_, rfl⟩
  have hAop : A.chain.operation = ⟨Y, Y, 𝟙 Y, c⟩ := by
    rw [hA]
    exact ((v.1.1.1.1.obj 0).2).trans hρ
  have : Subsingleton (RootSet A.chain.operation) :=
    hAop ▸ subsingleton_rootSet_of_hom_eq_id Y c
  refine ⟨?_, Hecke.eq_σ_δ_of_eq_σ (Hecke.signLoop_algebra _ _ (isPullback_localChains k H X)
    (leftFibrations_localPoints hL) _ _ _ _ v), A, Hecke.markNeg A m,
    Hecke.isNegation_markNeg (hAop ▸ nonempty_rootSet_of_hom_eq_id Y c hk)
      (fun D => hm ▸ hasMark_of_hom_eq_id hAop D), ?_⟩
  · have h := Hecke.lift_app_signLoop _ _ (isPullback_localChains k H X)
      (leftFibrations_localPoints hL) (ε := fun b => Hecke.markNeg b.1 m)
      (fun b => toBase_map_markNeg b.1 m) (fun φ => hn φ)
      (fun b => Hecke.markNeg_comp_self b.1 m) v
    rwa [show lift (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X) =
      (automorphicPoints k H X).hom from
        CartesianMonoidalCategory.hom_ext _ _ (lift_fst _ _) (lift_snd _ _)] at h
  · subst hA
    exact Hecke.signLoop_chains _ _ (isPullback_localChains k H X)
      (leftFibrations_localPoints hL) _ _ _ _ v

variable [CharZero k]

include hL in
/-- **Universal values keep half twists on the local spaces.** -/
theorem isHalfTwisted_end_of_isUniversalLocalEdge (e : (localHeckeSheaves k H X) _⦋1⦌)
    (he : IsUniversalLocalEdge k H X e)
    (hx : IsHalfTwisted ((localHeckeSheaves k H X).δ 1 e)) :
    IsHalfTwisted ((localHeckeSheaves k H X).δ 0 e) := by
  have hlift := exists_isHomLift_of_leftFibrations hL
  have hfac := @existsUnique_factor_of_leftFibrations _ _ _ _ _ hL
  have hc := isPullback_localChains k H X
  have hW := leftFibrations_localPoints hL
  have hW' := LanglandsSpectral.leftFibrations_localOperations hL
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  intro bp hq hloop
  let ω := pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
    automorphicPoints.toOperation k H X
  let σ : ComposableArrows FactorisationOperad.{u + 1} 1 := e.1
  let σ₀ := σ.whiskerLeft (SimplexCategory.δ (n := 0) 0).toOrderHom.monotone.functor
  obtain ⟨x', hx'⟩ : ∃ x', (pullback.fst _ ω).app _ bp =
      (nerve (SubOperation FactorisationOperad.toFinPtd σ₀)).σ 0 (nerveEquiv.symm x') :=
    ⟨_, hq.trans (congrArg ((nerve _).σ 0) (ComposableArrows.ext₀ rfl))⟩
  obtain ⟨f, l, la, h₁, h₂, b⟩ := x'
  obtain rfl : f = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : la = 0 := Subsingleton.elim (α := Fin 1) _ _
  -- the chain at the end
  obtain ⟨-, hR, A, g, hg, hA⟩ := hloop
  have hop : A.chain.operation = ⟨σ.obj 1, σ.obj 1, 𝟙 _, b⟩ := by
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := reducedChains (k := k)) (g := nerveMap (RootedChainPoint.toBase k H X))) (op ⦋1⦌))
        ((pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _
          ((pullback.snd _ ω).app _ bp))
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := nerveMap (SubOperation.toOperation σ₀)) (g := ω)) (op ⦋1⦌)) bp
    exact (((congrArg (fun F : ComposableArrows (RootedChainPoint.{u, u + 1} k H X) 1 =>
      ((RootedChainPoint.toBase k H X).obj (F.obj 0)).1) hA).symm.trans
        (congrArg (fun F : ComposableArrows (OperationWithAlgebra k) 1 => (F.obj 0).1) h₁).symm
          ).trans
      (congrArg (fun F : ComposableArrows FactorisationOperation.{u + 1} 1 => F.obj 0) h₂).symm
        ).trans ((congrArg (SubOperation.toOperation σ₀).obj
          (congrArg (fun F : ComposableArrows _ 1 => F.obj 0) hx')).trans
            (toOperation_part_eq σ₀ 0 b))
  have hb : ((σ.obj 1).colour b).isHecke = true := by
    obtain ⟨D⟩ := hg.1
    exact (congrArg (fun o => (FactorisationOperation.colour o).isHecke) hop).symm.trans D.isHecke
  -- its Hecke input
  obtain ⟨a₀, ha₀, -, hak, -⟩ :=
    (σ.map (homOfLE (Fin.zero_le (1 : Fin 2)))).exists_eq_label b hb
      (Classical.choice (inferInstance : Nonempty ((σ.obj 1).colour b).Label))
  let out : Fin (FactorisationOperad.toFinPtd.obj (σ.obj 1)).card := b
  obtain ⟨j, hj⟩ : ∃ j, (startPart (π := FactorisationOperad.toFinPtd) out).leaves.orderEmbOfFin
      rfl j = a₀ := by
    have hmem : a₀ ∈ (startPart (π := FactorisationOperad.toFinPtd) out).leaves :=
      SubOperation.mem_leaves.2 ha₀
    exact ⟨((startPart (π := FactorisationOperad.toFinPtd) out).leaves.orderIsoOfFin rfl).symm
      ⟨_, hmem⟩, congrArg Subtype.val
        (((startPart (π := FactorisationOperad.toFinPtd) out).leaves.orderIsoOfFin
          rfl).apply_symm_apply ⟨_, hmem⟩)⟩
  -- the half twist at the input
  have hneg : ∀ v, Prestack.IsNegationEdge
      ((Prestack.dgPoints.algebra (Hecke.partFibre hlift hfac (Hecke.leafPart out j)).deRham).app _
        v)
      ((Hecke.fibreModules hlift hfac hc hW (Hecke.leafPart out j) (s := e.2.1)).app _ v)
      ((Hecke.fibreModules hlift hfac hc hW (Hecke.leafPart out j) (s := e.2.1)).app _
        (Hecke.signLoop hlift hfac (Hecke.partOperation (Hecke.leafPart out j))
          (ε := fun c => Hecke.markNeg c.1 a₀) (fun c => toBase_map_markNeg c.1 a₀)
          (fun φ => markNeg_fibre_naturality a₀ hak φ)
          (fun c => Hecke.markNeg_comp_self c.1 a₀) v)) := by
    intro v
    let τ := (SimplexCategory.δ (n := 0) 1).toOrderHom
    let x₀ : SubOperation FactorisationOperad.toFinPtd (σ.whiskerLeft τ.monotone.functor) :=
      ⟨0, 0, 0, le_rfl, le_rfl,
        (startPart (π := FactorisationOperad.toFinPtd) out).leaves.orderEmbOfFin rfl j⟩
    obtain ⟨e₂, hq₂, hr₂⟩ := Hecke.exists_constantPart_edge (σ := σ) (τ := τ) (x := x₀)
      ((Hecke.fibreSpaceIso hlift hfac hc hW (Hecke.partOperation (Hecke.leafPart out j))).hom.app _
        (Hecke.signLoop hlift hfac (Hecke.partOperation (Hecke.leafPart out j))
          (ε := fun c => Hecke.markNeg c.1 a₀) (fun c => toBase_map_markNeg c.1 a₀)
          (fun φ => markNeg_fibre_naturality a₀ hak φ)
          (fun c => Hecke.markNeg_comp_self c.1 a₀) v))
    have hres := Hecke.restrict_eq_partPoint e₂ _ hq₂ hr₂
    have hi := (Hecke.isNegationEdge_restrict_iff hlift hfac hc hW τ e.2.1 (Hecke.leafPart out j)
      (εx := fun c => Hecke.markNeg c.1 a₀) (fun c => toBase_map_markNeg c.1 a₀)
      (fun φ => markNeg_fibre_naturality a₀ hak φ) (fun c => Hecke.markNeg_comp_self c.1 a₀) e₂ v
      hres).1
    refine hi (hx e₂ (Hecke.eq_σ_δ_of_eq_σ hq₂) ?_)
    erw [hr₂]
    exact isNegationLoop_signLoop hL (toOperation_part_eq σ 0 _) (hj.symm ▸ hak)
      (congrArg Fin.val hj).symm _ v
  -- the loop at the end
  obtain ⟨e₁, he₁⟩ := Hecke.exists_partSpace_edge (σ := σ)
    (τ := (SimplexCategory.δ (n := 0) 0).toOrderHom) bp hx'
  have hR' := hR
  rw [show (pullback.snd _ ω).app _ bp = (Hecke.dgPointUnder _).app _ e₁ from he₁] at hR' hA
  have hg' : g = Hecke.markNeg A b :=
    Hecke.eq_markNeg_of_isNegation hg fun D => hasMark_of_hom_eq_id hop D
  obtain ⟨v, hv⟩ := Hecke.exists_signLoop_eq hlift hfac hc hW (Hecke.partOperation (endPart out))
    (ε := fun c => Hecke.markNeg c.1 b) (fun c => toBase_map_markNeg c.1 b)
    (fun φ => markNeg_fibre_naturality b hb φ)
    (fun c => Hecke.markNeg_comp_self c.1 b)
    e₁ hR' A (Hecke.markNeg A b) (hg' ▸ hA) (fun c h => by
      obtain ⟨c, hc⟩ := c
      change c = _ at h
      subst h
      simp)
  refine (Hecke.isNegationEdge_restrict_iff hlift hfac hc hW
    (SimplexCategory.δ (n := 0) 0).toOrderHom e.2.1 (endPart out)
    (εx := fun c => Hecke.markNeg c.1 b) _ _ _ _ v
    ((Hecke.restrict_eq_partPoint _ e₁ hx' he₁).trans (congrArg _ hv.symm))).2 ?_
  refine Hecke.isNegationEdge_endPart hlift hfac hc hW hm hW' e.2.2 out (he out)
    (fun c => Hecke.markNeg c.1 a₀) (fun c => toBase_map_markNeg c.1 a₀)
    (fun φ => markNeg_fibre_naturality a₀ hak φ) (fun c => Hecke.markNeg_comp_self c.1 a₀)
    (fun c => Hecke.markNeg c.1 b) (fun c => toBase_map_markNeg c.1 b)
    (fun φ => markNeg_fibre_naturality b hb φ) (fun c => Hecke.markNeg_comp_self c.1 b)
    (markNeg_transportHom hL _ hak ha₀) j
    (fun c => Hecke.markNeg c.1 a₀) (fun c => toBase_map_markNeg c.1 a₀)
    (fun φ => markNeg_fibre_naturality a₀ hak φ) (fun c => Hecke.markNeg_comp_self c.1 a₀)
    (markNeg_transportHom hL _ hak
      (congrArg (fun g => g.index a₀) (σ.map_id 0))) hneg (fun i hi c => ?_) v
  refine Eq.trans ?_ (markNeg_transportHom hL _ hak (congrArg (fun g => g.index a₀) (σ.map_id 0)) c)
  refine (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (Hecke.markNeg_eq_id ?_).symm)
  exact not_hasMark_of_hom_eq_id ((transportObj _ hlift _ c).2.trans (toOperation_part_eq σ 0 _))
    fun h => hi ((Finset.orderEmbOfFin _ rfl).injective
      ((Fin.ext h.symm).trans hj.symm))

end LanglandsTheory

end
