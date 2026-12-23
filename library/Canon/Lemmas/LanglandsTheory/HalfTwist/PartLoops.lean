import Canon.LanglandsStatement.SatakeFunctor.AutomorphicFamily

/-!
# The loops where the half twist is asked

The parts of an object of the family of sheaves on the local Hecke spaces have identity
operations, so over a colour of Hecke kind a point has a single root.  Changing its sign is then
an automorphism, and every dg point of such a part is the start of a loop at which the half twist
is asked.

## Main results

* `LanglandsTheory.subsingleton_rootSet_of_hom_eq_id`
* `LanglandsTheory.exists_isNegation_of_subsingleton`
* `LanglandsTheory.exists_isNegationLoop_part`
-/

universe u w

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
open scoped TensorProduct

noncomputable section

namespace LanglandsTheory

open FactorisationOperation

/-- An operation with an identity as morphism has at most one set of steps. -/
theorem subsingleton_rootSet_of_hom_eq_id (σ : FactorisationOperad.{w}) (a : Fin σ.index.card) :
    Subsingleton (RootSet (⟨σ, σ, 𝟙 σ, a⟩ : FactorisationOperation.{w})) := by
  refine ⟨fun D D' => RootSet.ext ?_⟩
  have key : ∀ D : RootSet (⟨σ, σ, 𝟙 σ, a⟩ : FactorisationOperation.{w}), D.carrier = {a} :=
    fun D => Set.eq_singleton_iff_nonempty_unique_mem.2
      ⟨D.nonempty, fun b hb => Option.some_injective _ (D.subset_heckeInputs hb).2⟩
  rw [key D, key D']

/-- It has one when the colour is of Hecke kind. -/
theorem nonempty_rootSet_of_hom_eq_id (σ : FactorisationOperad.{w}) (a : Fin σ.index.card)
    (h : (σ.colour a).isHecke = true) :
    Nonempty (RootSet (⟨σ, σ, 𝟙 σ, a⟩ : FactorisationOperation.{w})) :=
  ⟨{ carrier := {a}
     subset_heckeInputs := Set.singleton_subset_iff.2 ⟨h, rfl⟩
     nonempty := Set.singleton_nonempty a
     mem_of_between := fun {x y c} _ _ hxc _ => by
      obtain ⟨d, -, hd⟩ := Relation.TransGen.tail'_iff.1 hxc
      exact Option.some_injective _ (mem_heckeInputs_of_precedes hd).2.2 }⟩

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- A chain with a single root has the automorphism that changes its sign. -/
theorem exists_isNegation_of_subsingleton (A : RootedChainPoint.{u, u + 1} k H X)
    [Subsingleton (RootSet A.chain.operation)] (hA : Nonempty (RootSet A.chain.operation)) :
    ∃ f : A ⟶ A, RootedChainPoint.IsNegation f := by
  have hsplit : ∀ {D₁ D₂ D₃ : RootSet A.chain.operation}, ¬ RootSet.IsSplit D₁ D₂ D₃ :=
    fun {D₁ D₂ D₃} h => by
      obtain rfl : D₁ = D₂ := Subsingleton.elim _ _
      obtain ⟨b, hb⟩ := D₁.nonempty
      exact Set.disjoint_left.1 h.disjoint hb hb
  let neg {D D' : RootSet A.chain.operation}
      (h : RootSet.IsComap (ChainPoint.Hom.id A.chain).operation D D') :
      A.root D →ₛₗ[(ChainPoint.Hom.id A.chain).map.hom.toRingHom] A.root D' :=
    -(RootedChainPoint.Hom.id A).root h
  refine ⟨⟨ChainPoint.Hom.id A.chain, neg, fun {D D'} h => ?_, fun {D D'} h x y => ?_,
    fun _ _ _ h _ _ _ => absurd h hsplit⟩, hA, inferInstance, rfl, fun _ _ _ => rfl⟩
  · obtain rfl := RootSet.isComap_id_iff.1 h
    exact top_unique fun x _ => Submodule.subset_span ⟨-x, neg_neg x⟩
  · have e : neg h x ⊗ₜ[A.chain.algebra] neg h y =
        (RootedChainPoint.Hom.id A).root h x ⊗ₜ (RootedChainPoint.Hom.id A).root h y := by
      change (-_) ⊗ₜ[A.chain.algebra] (-_) = _
      rw [TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]
    exact Eq.mpr (congrArg (ChainPoint.IsRunPushed _ h _)
      (congrArg (A.square D') e)) ((RootedChainPoint.Hom.id A).root_square h x y)

/-- An element of a pullback from compatible elements. -/
private theorem exists_lift {A B C : SSet.{u + 1}} (f : A ⟶ C) (g : B ⟶ C) {n : ℕ} (a : A _⦋n⦌)
    (b : B _⦋n⦌) (h : f.app _ a = g.app _ b) :
    ∃ w : (pullback f g) _⦋n⦌, (pullback.fst f g).app _ w = a ∧ (pullback.snd f g).app _ w = b := by
  have e : SSet.yonedaEquiv.symm a ≫ f = SSet.yonedaEquiv.symm b ≫ g :=
    (SSet.yonedaEquiv_symm_comp _ _).trans
      ((congrArg _ h).trans (SSet.yonedaEquiv_symm_comp _ _).symm)
  exact ⟨SSet.yonedaEquiv (pullback.lift _ _ e),
    (congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ e)).trans (Equiv.apply_symm_apply _ a),
    (congrArg SSet.yonedaEquiv (pullback.lift_snd _ _ e)).trans (Equiv.apply_symm_apply _ b)⟩

/-- Elements of a pullback agree when their projections do. -/
private theorem pullback_ext {A B C : SSet.{u + 1}} (f : A ⟶ C) (g : B ⟶ C) {n : ℕ}
    {v w : (pullback f g) _⦋n⦌} (h₁ : (pullback.fst f g).app _ v = (pullback.fst f g).app _ w)
    (h₂ : (pullback.snd f g).app _ v = (pullback.snd f g).app _ w) : v = w :=
  SSet.yonedaEquiv.symm.injective (pullback.hom_ext
    ((SSet.yonedaEquiv_symm_comp _ _).trans
      ((congrArg _ h₁).trans (SSet.yonedaEquiv_symm_comp _ _).symm))
    ((SSet.yonedaEquiv_symm_comp _ _).trans
      ((congrArg _ h₂).trans (SSet.yonedaEquiv_symm_comp _ _).symm)))

/-- At a point whose chain has the automorphism changing the signs there is a loop changing
them, constant on the operations. -/
theorem exists_isNegationLoop_of_isNegation
    (v : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    {f : ((automorphicPoints.toChains k H X).app _
        ((pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _ v) :
          ComposableArrows _ 0).left ⟶ _}
    (hf : RootedChainPoint.IsNegation f) :
    ∃ e, IsNegationLoop e ∧
      (dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 1 e = v ∧
      (pullback.fst _ (toAnimated k) ≫ automorphicPoints.toOperation k H X).app _ e =
        (nerve FactorisationOperation.{u + 1}).σ 0
          ((pullback.fst _ (toAnimated k) ≫ automorphicPoints.toOperation k H X).app _ v) := by
  let S := nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k
  let z₀ := (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _ v
  let R := (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _ v
  let s₀ : S _⦋0⦌ := (automorphicPoints k H X).hom.app _ z₀
  let A : RootedChainPoint.{u, u + 1} k H X :=
    ((automorphicPoints.toChains k H X).app _ z₀ : ComposableArrows _ 0).left
  have hc₀ : (automorphicPoints.toChains k H X).app _ z₀ = ComposableArrows.mk₀ A :=
    ComposableArrows.ext₀ rfl
  have h₀ : (reducedChains (k := k)).app _ s₀ =
      (nerveMap (RootedChainPoint.toBase k H X)).app (op ⦋0⦌) (ComposableArrows.mk₀ A) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := reducedChains (k := k))
      (g := nerveMap (RootedChainPoint.toBase k H X))) (op ⦋0⦌)) z₀).trans
        (congrArg ((nerveMap (RootedChainPoint.toBase k H X)).app (op ⦋0⦌)) hc₀)
  have hf' : (RootedChainPoint.toBase k H X).map f = 𝟙 _ :=
    Prod.ext (congrArg (fun g : ChainPoint.Hom _ _ => g.operation) hf.2.2.1)
      (congrArg (fun g : ChainPoint.Hom _ _ => g.map) hf.2.2.1)
  have h₁ : (reducedChains (k := k)).app (op ⦋1⦌) (S.σ 0 s₀) =
      (nerveMap (RootedChainPoint.toBase k H X)).app (op ⦋1⦌) (ComposableArrows.mk₁ f) := by
    rw [SSet.σ_naturality_apply, h₀]
    exact (congrArg ((nerve (OperationWithAlgebra k)).σ 0)
      (ComposableArrows.ext₀ rfl :
        _ = ComposableArrows.mk₀ ((RootedChainPoint.toBase k H X).obj A))).trans
          ((nerve.σ₀_mk₀_eq _).trans (ComposableArrows.ext₁ rfl rfl
            (hf'.symm.trans ((Category.comp_id _).symm.trans (Category.id_comp _).symm))))
  obtain ⟨z, hz, hc⟩ := exists_lift _ _ _ _ h₁
  have hzδ : (automorphicPoints k H X).left.δ 1 z = z₀ := by
    refine pullback_ext _ _ ?_ ?_
    · refine (SSet.δ_naturality_apply (pullback.fst _ _) 1 z).trans ?_
      exact (congrArg (S.δ 1) hz).trans (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) s₀)
    · refine (SSet.δ_naturality_apply (pullback.snd _ _) 1 z).trans ?_
      refine (congrArg ((nerve (RootedChainPoint.{u, u + 1} k H X)).δ 1) hc).trans ?_
      exact (ComposableArrows.ext₀ rfl :
        (nerve (RootedChainPoint.{u, u + 1} k H X)).δ 1 (ComposableArrows.mk₁ f) =
          ComposableArrows.mk₀ A).trans hc₀.symm
  have hv : (automorphicPoints.toAlgebras k H X).app _ z₀ = (toAnimated k).app _ R :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := automorphicPoints.toAlgebras k H X) (g := toAnimated k)) (op ⦋0⦌)) v
  obtain ⟨e, he, hR⟩ := exists_lift (automorphicPoints.toAlgebras k H X) (toAnimated k) z
    ((DGAlgebra k).σ 0 R) ((congrArg Prod.snd hz).trans
      ((congrArg ((animatedAlgebras k).σ 0) hv).trans
        (SSet.σ_naturality_apply (toAnimated k) 0 R).symm))
  refine ⟨e, ⟨?_, ?_, A, f, hf, ?_⟩, ?_, ?_⟩
  · rw [he]
    exact hz.trans (congrArg (S.σ 0)
      ((congrArg (S.δ 1) hz).trans (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) s₀)).symm)
  · rw [hR]
    exact congrArg _ (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) R).symm
  · rw [he]
    exact hc
  · refine pullback_ext _ _ ?_ ?_
    · exact (SSet.δ_naturality_apply (pullback.fst _ _) 1 e).trans ((congrArg _ he).trans hzδ)
    · exact (SSet.δ_naturality_apply (pullback.snd _ _) 1 e).trans
        ((congrArg _ hR).trans (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) R))
  · exact (congrArg (fun t => (automorphicPoints.toOperation k H X).app _ t) he).trans
      (congrArg Prod.fst hz)

/-- **At every dg point of a part of an object whose colour is of Hecke kind the half twist is
asked**: a loop constant on the parts starts there and changes the sign of the root. -/
theorem exists_isNegationLoop_part [CharZero k] (x : (localHeckeSheaves k H X) _⦋0⦌)
    (v : (partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) x.1) _⦋0⦌)
    (hv : (colour (((pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X).app _
        ((pullback.snd (nerveMap (SubOperation.toOperation x.1))
          (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
            automorphicPoints.toOperation k H X)).app _ v) :
              ComposableArrows _ 0).left)).isHecke = true) :
    ∃ e : (partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X) x.1) _⦋1⦌,
      (partPoints _ x.1).δ 1 e = v ∧
      (pullback.fst (nerveMap (SubOperation.toOperation x.1)) _).app _ e =
        (nerve (SubOperation FactorisationOperad.toFinPtd x.1)).σ 0
          ((nerve (SubOperation FactorisationOperad.toFinPtd x.1)).δ 1
            ((pullback.fst (nerveMap (SubOperation.toOperation x.1)) _).app _ e)) ∧
      IsNegationLoop ((pullback.snd (nerveMap (SubOperation.toOperation x.1)) _).app _ e) := by
  let ω := pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
    automorphicPoints.toOperation k H X
  let N := nerve (SubOperation FactorisationOperad.toFinPtd x.1)
  let r₀ := (pullback.snd (nerveMap (SubOperation.toOperation x.1)) ω).app _ v
  let q₀ : N _⦋0⦌ := (pullback.fst (nerveMap (SubOperation.toOperation x.1)) ω).app _ v
  let z₀ := (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _ r₀
  let A : RootedChainPoint.{u, u + 1} k H X :=
    ((automorphicPoints.toChains k H X).app _ z₀ : ComposableArrows _ 0).left
  let p : SubOperation FactorisationOperad.toFinPtd x.1 := (q₀ : ComposableArrows _ 0).left
  -- the operation of the chain is that of the part
  have h₁ := congrArg (fun φ => (φ.app _ z₀ : ComposableArrows (OperationWithAlgebra k) 0).left)
    (pullback.condition (f := reducedChains (k := k))
      (g := nerveMap (RootedChainPoint.toBase k H X)))
  have h₂ := congrArg (fun φ => (φ.app _ v : ComposableArrows FactorisationOperation.{u + 1} 0).left)
    (pullback.condition (f := nerveMap (SubOperation.toOperation x.1)) (g := ω))
  have hop : A.chain.operation = (SubOperation.toOperation x.1).obj p :=
    (congrArg Prod.fst h₁).symm.trans h₂.symm
  have hid : ∃ (σ : FactorisationOperad.{u + 1}) (a : Fin σ.index.card),
      (SubOperation.toOperation x.1).obj p = ⟨σ, σ, 𝟙 σ, a⟩ := by
    obtain ⟨i, l, j, hil, hlj, a⟩ := p
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨_, a, congrArg (fun g => (⟨_, _, g, a⟩ : FactorisationOperation.{u + 1}))
      (x.1.map_id _)⟩
  obtain ⟨σ, a, hσ⟩ := hid
  have hA := hop.trans hσ
  have : Subsingleton (RootSet A.chain.operation) :=
    hA.symm ▸ subsingleton_rootSet_of_hom_eq_id σ a
  have hne : Nonempty (RootSet A.chain.operation) := by
    have hk : (colour A.chain.operation).isHecke = true :=
      (congrArg (fun ρ => (colour ρ).isHecke) (congrArg Prod.fst h₁).symm).trans hv
    rw [hA] at hk
    exact hA.symm ▸ nonempty_rootSet_of_hom_eq_id σ a hk
  obtain ⟨f, hf⟩ := exists_isNegation_of_subsingleton A hne
  obtain ⟨e', he', hδ, hω⟩ := exists_isNegationLoop_of_isNegation r₀ hf
  have hq : (nerveMap (SubOperation.toOperation x.1)).app _ (N.σ 0 q₀) = ω.app _ e' :=
    (SSet.σ_naturality_apply _ 0 q₀).trans ((congrArg ((nerve FactorisationOperation.{u + 1}).σ 0)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
        (f := nerveMap (SubOperation.toOperation x.1)) (g := ω)) (op ⦋0⦌)) v)).trans hω.symm)
  obtain ⟨e, hq', hr⟩ := exists_lift (nerveMap (SubOperation.toOperation x.1)) ω _ _ hq
  have hqδ : N.δ 1 (N.σ 0 q₀) = q₀ := SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) q₀
  refine ⟨e, pullback_ext _ _ ?_ ?_, ?_, hr.symm ▸ he'⟩
  · exact (SSet.δ_naturality_apply (pullback.fst _ _) 1 e).trans ((congrArg _ hq').trans hqδ)
  · exact (SSet.δ_naturality_apply (pullback.snd _ _) 1 e).trans ((congrArg _ hr).trans hδ)
  · exact hq'.trans (congrArg (N.σ 0) ((congrArg (N.δ 1) hq').trans hqδ).symm)

end LanglandsTheory

end
