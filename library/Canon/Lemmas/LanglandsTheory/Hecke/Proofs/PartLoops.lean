import Canon.Lemmas.LanglandsTheory.Hecke.LeafParts
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.EdgeSigns

/-!
# The loops of signs among the points over the parts

The parts of the start and of the end of an operator with one position each are joined to the
part of an output, as universality asks.  A loop of signs in the space of a part is an edge of
the points over the parts, constant on the parts, and a section negates it in either reading.

## Main results

* `LanglandsTheory.Hecke.isNegationEdge_restrict_iff`: **the two readings of negation agree**.
* `LanglandsTheory.Hecke.isNegationEdge_endPart`: signs negated at one input are negated at the
  output of a universal value.
-/

universe w u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators DerivedGeometry LanglandsSpectral
open DerivedGeometry.Prestack (qcohMonoidal)

noncomputable section

namespace LanglandsTheory.Hecke

section Points

/-- A constant map takes edges to the degenerate edge. -/
theorem const_app_one {X Y : SSet.{w}} (y : Y _⦋0⦌) (x : X _⦋1⦌) :
    (SSet.const y : X ⟶ Y).app _ x = Y.σ 0 y :=
  congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => Y.map φ.op y) (Subsingleton.elim _ _)

/-- A degenerate edge is the degeneracy of its start. -/
theorem eq_σ_δ_of_eq_σ {X : SSet.{w}} {e : X _⦋1⦌} {y : X _⦋0⦌} (h : e = X.σ 0 y) :
    e = X.σ 0 (X.δ 1 e) :=
  h.trans (congrArg (X.σ 0)
    ((congrArg (X.δ 1) h).trans (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) y)).symm)

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n m : ℕ}
  {σ : ComposableArrows O n} {τ : Fin (m + 1) →o Fin (n + 1)} {W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {x : SubOperation π (σ.whiskerLeft τ.monotone.functor)}

/-- An edge of the space of a part of a face is an edge of the points over the parts of the face,
constant on the parts. -/
theorem exists_constantPart_edge
    (e : (partSpace ω ((SubOperation.restrict σ τ).obj x)) _⦋1⦌) :
    ∃ e₀ : (partPoints ω (σ.whiskerLeft τ.monotone.functor)) _⦋1⦌,
      (pullback.fst _ ω).app _ e₀ =
          (nerve (SubOperation π (σ.whiskerLeft τ.monotone.functor))).σ 0 (nerveEquiv.symm x) ∧
        (pullback.snd _ ω).app _ e₀ = (pullback.snd _ ω).app _ e := by
  refine exists_app_of_isPullback (IsPullback.of_hasPullback _ _) _ _ ?_
  refine (SSet.σ_naturality_apply _ 0 _).trans ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := (SSet.const (nerveEquiv.symm ((SubOperation.toOperation σ).obj
      ((SubOperation.restrict σ τ).obj x))) : Δ[0] ⟶ nerve (Operation π))) (g := ω)) (op ⦋1⦌)) e)
  refine Eq.trans ?_ (const_app_one _ ((pullback.fst _ ω).app _ e)).symm
  exact congrArg ((nerve (Operation π)).σ 0) (ComposableArrows.ext₀ rfl)

/-- An edge of the points over the parts of a face, constant at one part, is an edge of the space
of that part. -/
theorem exists_partSpace_edge (e₀ : (partPoints ω (σ.whiskerLeft τ.monotone.functor)) _⦋1⦌)
    (hq : (pullback.fst _ ω).app _ e₀ =
      (nerve (SubOperation π (σ.whiskerLeft τ.monotone.functor))).σ 0 (nerveEquiv.symm x)) :
    ∃ e : (partSpace ω ((SubOperation.restrict σ τ).obj x)) _⦋1⦌,
      (pullback.snd _ ω).app _ e₀ = (pullback.snd _ ω).app _ e := by
  obtain ⟨e, -, he⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback
    (SSet.const (nerveEquiv.symm ((SubOperation.toOperation σ).obj
      ((SubOperation.restrict σ τ).obj x))) : Δ[0] ⟶ nerve (Operation π)) ω)
    ((Δ[0] : SSet.{w}).σ 0 (stdSimplex.obj₀Equiv.symm 0)) ((pullback.snd _ ω).app _ e₀) (by
      refine (const_app_one _ _).trans ?_
      refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
        (f := nerveMap (SubOperation.toOperation (σ.whiskerLeft τ.monotone.functor))) (g := ω))
          (op ⦋1⦌)) e₀)
      refine Eq.trans ?_ (congrArg ((nerveMap (SubOperation.toOperation
        (π := π) (σ.whiskerLeft τ.monotone.functor))).app _) hq).symm
      refine Eq.trans ?_ (SSet.σ_naturality_apply _ 0 _).symm
      exact congrArg ((nerve (Operation π)).σ 0) (ComposableArrows.ext₀ rfl))
  exact ⟨e, he.symm⟩

/-- In the points over the parts of the chain these are the same edge. -/
theorem restrict_eq_partPoint (e₀ : (partPoints ω (σ.whiskerLeft τ.monotone.functor)) _⦋1⦌)
    (e : (partSpace ω ((SubOperation.restrict σ τ).obj x)) _⦋1⦌)
    (hq : (pullback.fst _ ω).app _ e₀ =
      (nerve (SubOperation π (σ.whiskerLeft τ.monotone.functor))).σ 0 (nerveEquiv.symm x))
    (hr : (pullback.snd _ ω).app _ e₀ = (pullback.snd _ ω).app _ e) :
    (partPoints.restrict ω σ τ).app _ e₀ =
      (partPoint ((SubOperation.restrict σ τ).obj x)).app _ e := by
  refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ?_
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (show partPoints.restrict ω σ τ ≫
      pullback.fst _ ω = pullback.fst _ ω ≫ nerveMap (SubOperation.restrict σ τ) from
        pullback.lift_fst _ _ _) (op ⦋1⦌)) e₀).trans ?_
    refine (congrArg ((nerveMap (SubOperation.restrict σ τ)).app _) hq).trans ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
      (show partPoint (ω := ω) ((SubOperation.restrict σ τ).obj x) ≫ pullback.fst _ ω =
        SSet.const (nerveEquiv.symm _) from pullback.lift_fst _ _ _) (op ⦋1⦌)) e).symm
    refine (SSet.σ_naturality_apply _ 0 _).trans (Eq.trans ?_ (const_app_one _ e).symm)
    exact congrArg ((nerve (SubOperation π σ)).σ 0) (ComposableArrows.ext₀ rfl)
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (show partPoints.restrict ω σ τ ≫
      pullback.snd _ ω = pullback.snd _ ω from pullback.lift_snd _ _ _) (op ⦋1⦌)) e₀).trans ?_
    exact hr.trans (ConcreteCategory.congr_hom (NatTrans.congr_app
      (show partPoint (ω := ω) ((SubOperation.restrict σ τ).obj x) ≫ pullback.snd _ ω =
        pullback.snd _ ω from pullback.lift_snd _ _ _) (op ⦋1⦌)) e).symm

end Points

section Loops

variable {k : Type u} [Field k] [CharZero k]
  {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a))
  {ρ : Operation π} {ε : ∀ b : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ, b.1 ⟶ b.1}
  (hε : ∀ b, p.map (ε b) = 𝟙 _)
  (hn : ∀ {b d : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ} (φ : b ⟶ d),
    ε b ≫ φ.1 = φ.1 ≫ ε d)
  (hs : ∀ b, ε b ≫ ε b = 𝟙 _)

omit [CharZero k] in
/-- The loop starts at its dg point. -/
theorem δ_one_signLoop
    (v : (Prestack.dgPoints (operationFibre p hlift hfac ρ).deRham : SSet.{u + 1}) _⦋0⦌) :
    (Prestack.dgPoints (operationFibre p hlift hfac ρ).deRham : SSet.{u + 1}).δ 1
      (signLoop hlift hfac ρ hε hn hs v) = v := by
  refine (SSet.δ_naturality_apply _ 1 _).symm.trans ?_
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
    (lift_basePoint_centrePoints (signHom hlift hfac ε hε hn hs)) (op ⦋0⦌)) v)
  refine congrArg ((centrePoints (signHom hlift hfac ε hε hn hs)).app _) (Prod.ext ?_ ?_)
  · exact SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) v
  · exact (MonoidAction.elementEdge (⟨-1⟩ : ULift.{u + 1} ℤˣ)).src_eq.trans
      (InfinityCat.const_app_zero _ v).symm

omit [CharZero k] in
/-- The loop is constant on operations and algebras. -/
theorem lift_app_signLoop
    (v : (Prestack.dgPoints (operationFibre p hlift hfac ρ).deRham : SSet.{u + 1}) _⦋0⦌) :
    let z := (pullback.fst a (toAnimated k)).app _ ((dgPointUnder ρ).app _
      ((fibreSpaceIso hlift hfac hc hW ρ).hom.app _ (signLoop hlift hfac ρ hε hn hs v)))
    let S := nerve (Operation π) ⊗ animatedAlgebras k
    (lift ω a).app _ z = S.σ 0 (S.δ 1 ((lift ω a).app _ z)) := by
  intro z S
  refine eq_σ_δ_of_eq_σ (y := ((nerveEquiv.symm ρ, (toAnimated k).app _ v.1.2) : S _⦋0⦌))
    (Prod.ext ?_ ?_)
  · let e := (fibreSpaceIso hlift hfac hc hW ρ).hom.app _ (signLoop hlift hfac ρ hε hn hs v)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := (SSet.const (nerveEquiv.symm ρ) : Δ[0] ⟶ nerve (Operation π)))
      (g := pullback.fst a (toAnimated k) ≫ ω)) (op ⦋1⦌)) e).symm.trans (const_app_one _ _)
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := a) (g := toAnimated k)) (op ⦋1⦌)) _).trans ?_
    exact (congrArg ((toAnimated k).app _) (signLoop_algebra hlift @hfac hc hW ρ hε @hn hs v)).trans
      (SSet.σ_naturality_apply (toAnimated k) 0 v.1.2)

variable {n m : ℕ} {σ : ComposableArrows O n} (τ : Fin (m + 1) →o Fin (n + 1))
  (s : partPoints (pullback.fst a (toAnimated k) ≫ ω) σ ⟶ moduleFamily k)

omit [CharZero k] in
/-- **The two readings of negation agree**: on the points over the parts of a face and on the fibre
of the part in the chain. -/
theorem isNegationEdge_restrict_iff (x : SubOperation π σ)
    {εx : ∀ b : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber (partOperation x), b.1 ⟶ b.1}
    (hεx : ∀ b, p.map (εx b) = 𝟙 _)
    (hnx : ∀ {b d : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber (partOperation x)} (φ : b ⟶ d),
      εx b ≫ φ.1 = φ.1 ≫ εx d)
    (hsx : ∀ b, εx b ≫ εx b = 𝟙 _)
    (e₀ : (partPoints (pullback.fst a (toAnimated k) ≫ ω)
      (σ.whiskerLeft τ.monotone.functor)) _⦋1⦌)
    (v : (Prestack.dgPoints (partFibre hlift hfac x).deRham : SSet.{u + 1}) _⦋0⦌)
    (h : (partPoints.restrict _ σ τ).app _ e₀ = (partPoint x).app _
      ((fibreSpaceIso hlift hfac hc hW (partOperation x)).hom.app _
        (signLoop hlift hfac (partOperation x) hεx hnx hsx v))) :
    Prestack.IsNegationEdge
        ((pullback.snd _ _ ≫ pullback.snd a (toAnimated k)).app _
          ((partPoints _ (σ.whiskerLeft τ.monotone.functor)).δ 1 e₀))
        ((partPoints.restrict _ σ τ ≫ s).app _
          ((partPoints _ (σ.whiskerLeft τ.monotone.functor)).δ 1 e₀))
        ((partPoints.restrict _ σ τ ≫ s).app _ e₀) ↔
      Prestack.IsNegationEdge
        ((Prestack.dgPoints.algebra (partFibre hlift hfac x).deRham).app _ v)
        ((fibreModules hlift hfac hc hW x (s := s)).app _ v)
        ((fibreModules hlift hfac hc hW x (s := s)).app _
          (signLoop hlift hfac (partOperation x) hεx hnx hsx v)) := by
  let ω' := pullback.fst a (toAnimated k) ≫ ω
  let I := (fibreSpaceIso hlift hfac hc hW (partOperation x)).hom ≫ partPoint x
  let d := (partPoints ω' (σ.whiskerLeft τ.monotone.functor)).δ 1 e₀
  have h₀ : (partPoints.restrict ω' σ τ).app _ d = I.app _ v :=
    (SSet.δ_naturality_apply _ 1 e₀).trans ((congrArg ((partPoints ω' σ).δ 1) h).trans
      ((SSet.δ_naturality_apply I 1 _).symm.trans
        (congrArg (I.app _) (δ_one_signLoop hlift @hfac hεx @hnx hsx v))))
  have ha : (pullback.snd _ ω' ≫ pullback.snd a (toAnimated k)).app _ d =
      (Prestack.dgPoints.algebra (partFibre hlift hfac x).deRham).app _ v := by
    have hr : partPoints.restrict ω' σ τ ≫ pullback.snd _ ω' ≫ pullback.snd a (toAnimated k) =
        pullback.snd _ ω' ≫ pullback.snd a (toAnimated k) := pullback.lift_snd_assoc _ _ _ _
    have hI : I ≫ pullback.snd _ ω' ≫ pullback.snd a (toAnimated k) =
        Prestack.dgPoints.algebra (partFibre hlift hfac x).deRham := by
      refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)).trans
        (fibreSpaceIso_hom_base hlift @hfac hc hW (partOperation x))
      exact pullback.lift_snd_assoc _ _ _ _
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hr (op ⦋0⦌)) d).symm.trans ?_
    exact (congrArg ((pullback.snd _ ω' ≫ pullback.snd a (toAnimated k)).app _) h₀).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hI (op ⦋0⦌)) v)
  have hm₁ : (partPoints.restrict ω' σ τ ≫ s).app _ d =
      (fibreModules hlift hfac hc hW x (s := s)).app _ v := congrArg (s.app _) h₀
  have hm₂ : (partPoints.restrict ω' σ τ ≫ s).app _ e₀ =
      (fibreModules hlift hfac hc hW x (s := s)).app _
        (signLoop hlift hfac (partOperation x) hεx hnx hsx v) := congrArg (s.app _) h
  rw [ha, hm₁, hm₂]

end Loops

section Ends

variable {k : Type u} [Field k] [CharZero k]
  {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a))
  [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))
  (hW' : leftFibrations (CartesianMonoidalCategory.lift
    (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))))
  {σ : ComposableArrows O 1}
  {s : partPoints (pullback.fst a (toAnimated k) ≫ ω) σ ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) σ s)
  (out : Fin (π.obj (σ.obj 1)).card)

include hm hW' hs in
/-- **Universal values negate at the end**: a sign negated at one input of an output, which the
maps to the other inputs absorb, is negated at the output. -/
theorem isNegationEdge_endPart (hu : IsUniversalValue hs (pushHom out) (𝟙 _))
    (εx : ∀ b : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber (partOperation (startPart out)), b.1 ⟶ b.1)
    (hεx : ∀ b, p.map (εx b) = 𝟙 _)
    (hnx : ∀ {b d : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber (partOperation (startPart out))}
      (φ : b ⟶ d), εx b ≫ φ.1 = φ.1 ≫ εx d)
    (hsx : ∀ b, εx b ≫ εx b = 𝟙 _)
    (εy : ∀ b : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber (partOperation (endPart out)), b.1 ⟶ b.1)
    (hεy : ∀ b, p.map (εy b) = 𝟙 _)
    (hny : ∀ {b d : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber (partOperation (endPart out))}
      (φ : b ⟶ d), εy b ≫ φ.1 = φ.1 ≫ εy d)
    (hsy : ∀ b, εy b ≫ εy b = 𝟙 _)
    (hf : ∀ b, let f := (SubOperation.toOperation σ).map (pushHom out)
      transportHom p hlift f b ≫ εy (transportObj p hlift f b) =
        εx b ≫ transportHom p hlift f b)
    (j : Fin (startPart (π := π) out).leaves.card)
    (εj : ∀ b : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber (partOperation (leafPart out j)),
      b.1 ⟶ b.1)
    (hεj : ∀ b, p.map (εj b) = 𝟙 _)
    (hnj : ∀ {b d : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber (partOperation (leafPart out j))}
      (φ : b ⟶ d), εj b ≫ φ.1 = φ.1 ≫ εj d)
    (hsj : ∀ b, εj b ≫ εj b = 𝟙 _)
    (hfj : ∀ b, let f := (SubOperation.toOperation σ).map (leafHom out j)
      transportHom p hlift f b ≫ εj (transportObj p hlift f b) =
        εx b ≫ transportHom p hlift f b)
    (hj : ∀ v, Prestack.IsNegationEdge
      ((Prestack.dgPoints.algebra (partFibre hlift hfac (leafPart out j)).deRham).app _ v)
      ((fibreModules hlift hfac hc hW (leafPart out j) (s := s)).app _ v)
      ((fibreModules hlift hfac hc hW (leafPart out j) (s := s)).app _
        (signLoop hlift hfac (partOperation (leafPart out j)) hεj hnj hsj v)))
    (hne : ∀ i, i ≠ j → ∀ b, let f := (SubOperation.toOperation σ).map (leafHom out i)
      transportHom p hlift f b = εx b ≫ transportHom p hlift f b)
    (v : (Prestack.dgPoints (partFibre hlift hfac (endPart out)).deRham : SSet.{u + 1}) _⦋0⦌) :
    Prestack.IsNegationEdge
      ((Prestack.dgPoints.algebra (partFibre hlift hfac (endPart out)).deRham).app _ v)
      ((fibreModules hlift hfac hc hW (endPart out) (s := s)).app _ v)
      ((fibreModules hlift hfac hc hW (endPart out) (s := s)).app _
        (signLoop hlift hfac (partOperation (endPart out)) hεy hny hsy v)) :=
  isNegationEdge_of_isUniversalValue hlift @hfac hc hW hs hm hW'
    (ULift.ext _ _ (by simp)) (pushHom out) (card_leaves_eq_one (endPart out) rfl)
    (isUniversalValue_eqToHom _ hu) (map_pushHom_apply out)
    (signHom hlift hfac εx hεx hnx hsx) (signHom hlift hfac εy hεy hny hsy)
    (transport_map_signHom _ hf) (leafPart out) (leafHom out) (fun _ => rfl)
    (fun i => card_leaves_eq_one (leafPart out i) rfl) (leafHom_rho out) j
    (signHom hlift hfac εj hεj hnj hsj) (transport_map_signHom _ hfj) hj
    (fun i hi => transport_map_signHom_eq_id _ (hne i hi)) v

end Ends

end LanglandsTheory.Hecke

end
