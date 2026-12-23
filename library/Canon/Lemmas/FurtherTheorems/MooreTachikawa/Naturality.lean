/-
Products of correspondences up to isomorphism.
-/
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.GroupIsomorphisms
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Interchange
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Transport

/-!
# Products of correspondences up to isomorphism

The product of correspondences is associative, commutative and unital, up to the isomorphisms of
the groups, and respects isomorphisms.

## Main results

* `FurtherTheorems.MooreTachikawa.Correspondence.Isomorphic.prod`: products of isomorphic
  correspondences.
* `FurtherTheorems.MooreTachikawa.Correspondence.prod_assoc`,
  `FurtherTheorems.MooreTachikawa.Correspondence.prod_comm`,
  `FurtherTheorems.MooreTachikawa.Correspondence.trivial_prod`,
  `FurtherTheorems.MooreTachikawa.Correspondence.prod_trivial`: the laws.
-/

noncomputable section

open TensorProduct HopfAlgebra ComplexAlgebraicGroup WithConv
open HamiltonianWitness (trivialGroup algHom_trivialGroup eq_zero_of_trivialGroup)

namespace FurtherTheorems.MooreTachikawa

namespace MomentAlgebra

variable {S R S' R' : Type} [Monoid S] [AddCommGroup R] [Module ℂ R] [Monoid S'] [AddCommGroup R']
  [Module ℂ R'] {ad : S →* Module.End ℂ R} {ad' : S' →* Module.End ℂ R'}

/-- Two relabellings with the same labels are isomorphic. -/
theorem IsRelabelling.isomorphic {M : MomentAlgebra ad} {N N' : MomentAlgebra ad'} {f f' : S' → S}
    {g g' : R' → R} (h : M.IsRelabelling N f g) (h' : M.IsRelabelling N' f' g')
    (hf : ∀ s, f s = f' s) (hg : ∀ r, g r = g' r) : N.Isomorphic N' := by
  obtain rfl : f = f' := funext hf
  obtain rfl : g = g' := funext hg
  obtain ⟨e, h₁, h₂, h₃, h₄⟩ := h
  obtain ⟨e', h₁', h₂', h₃', h₄'⟩ := h'
  have key : ∀ a, (e.symm.trans e') (e a) = e' a := fun a ↦ congrArg e' (e.symm_apply_apply a)
  refine ⟨e.symm.trans e', fun a b ↦ ?_, fun s a ↦ ?_, fun c a ↦ ?_, fun r ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [← h₁, key, key, key, h₁']
  · obtain ⟨a, rfl⟩ := e.surjective a
    rw [id, ← h₂, key, key, h₂']
  · obtain ⟨a, rfl⟩ := e.surjective a
    rw [← h₃, key, key, h₃']
  · rw [id, ← h₄, key, h₄']

/-- The product with a point. -/
theorem point_tensor {U : MomentAlgebra ad} (e : U.carrier ≃ₐ[ℂ] ℂ) (M : MomentAlgebra ad') :
    (U.tensor M).IsRelabelling M (fun s ↦ (1, s)) fun r ↦ (0, r) := by
  have hu : ∀ u, u = e u • (1 : U.carrier) := fun u ↦ e.injective (by simp)
  have hb : ∀ u u', U.poisson.bracket u u' = 0 := fun u u' ↦ by
    rw [hu u, map_smul, LinearMap.smul_apply, (HamiltonianAction.bracket_one U.poisson u').1,
      smul_zero]
  have hf : ∀ (f : U.carrier →ₐ[ℂ] U.carrier) u, f u = u := fun f u ↦ by
    rw [hu u, map_smul, map_one]
  refine ⟨(Algebra.TensorProduct.congr e AlgEquiv.refl).trans (Algebra.TensorProduct.lid ℂ _),
    fun a b ↦ ?_, fun s a ↦ ?_, fun c a ↦ ?_, fun r ↦ by simp⟩
  · induction a using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul u m =>
      induction b using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul u' m' =>
        simp [PoissonAlgebra.tensorProduct, PoissonAlgebra.tensorProductBracket_tmul, hb, mul_smul,
          smul_comm (e u) (e u')]
  all_goals
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y => simp [hf]

end MomentAlgebra

variable {G H K G' H' K' : ComplexAlgebraicGroup}

/-- Two ways of mapping points agree when they do on functions. -/
theorem pullPoint_comm {L : ComplexAlgebraicGroup} {φ : G.functions →ₐc[ℂ] H.functions}
    {ψ : H.functions →ₐc[ℂ] L.functions} {φ' : G.functions →ₐc[ℂ] K.functions}
    {ψ' : K.functions →ₐc[ℂ] L.functions} (h : ∀ f, ψ (φ f) = ψ' (φ' f)) (p : L.Point) :
    pullPoint φ (pullPoint ψ p) = pullPoint φ' (pullPoint ψ' p) :=
  AlgHom.ext fun f ↦ congrArg p (h f)

/-- Two ways of mapping tangent vectors agree when they do on functions. -/
theorem mapLie_comm {L : ComplexAlgebraicGroup} {φ : G.functions →ₐc[ℂ] H.functions}
    {ψ : H.functions →ₐc[ℂ] L.functions} {φ' : G.functions →ₐc[ℂ] K.functions}
    {ψ' : K.functions →ₐc[ℂ] L.functions} (h : ∀ f, ψ (φ f) = ψ' (φ' f)) (ξ : L.LieAlg) :
    PointDerivation.map φ (PointDerivation.map ψ ξ) =
      PointDerivation.map φ' (PointDerivation.map ψ' ξ) :=
  PointDerivation.ext fun f ↦ congrArg (PointDerivation.toForm ℂ L.functions ξ) (h f)

/-- The only point of the trivial group. -/
theorem eq_one_of_trivialGroup (k : WithConv trivialGroup.Point) : k = 1 :=
  congrArg toConv (algHom_trivialGroup k.ofConv (1 : WithConv trivialGroup.Point).ofConv)

/-- The image of a point under a homomorphism given on functions by `φ`. -/
abbrev mapPoint (φ : G.functions →ₐc[ℂ] K.functions) (k : WithConv K.Point) : WithConv G.Point :=
  toConv (pullPoint φ k.ofConv)

namespace MomentAlgebra

open Correspondence (prodPoints prodLie)

/-- Rebracketing a product of moment algebras whose symmetries are pairs of points. -/
theorem isomorphic_prodAssoc {M : MomentAlgebra (adProd (adjoint G) (adjoint G'))}
    {N : MomentAlgebra (adProd (adjoint H) (adjoint H'))}
    {P : MomentAlgebra (adProd (adjoint K) (adjoint K'))}
    {A B : MomentAlgebra (adProd (adjoint (prodGroup (prodGroup G H) K))
      (adjoint (prodGroup G' (prodGroup H' K'))))}
    (hA : ((M.tensor N).tensor P).IsRelabelling A
      ((Prod.map prodPoints id ∘ prodPoints) ∘
        Prod.map id (mapPoint (prodAssoc G' H' K').toBialgHom))
      ((Prod.map prodLie id ∘ prodLie) ∘
        Prod.map id (PointDerivation.map (prodAssoc G' H' K').toBialgHom)))
    (hB : (M.tensor (N.tensor P)).IsRelabelling B
      ((Prod.map id prodPoints ∘ prodPoints) ∘
        Prod.map (mapPoint (prodAssoc G H K).symm.toBialgHom) id)
      ((Prod.map id prodLie ∘ prodLie) ∘
        Prod.map (PointDerivation.map (prodAssoc G H K).symm.toBialgHom) id)) : A.Isomorphic B := by
  have h₁ := fun f ↦ (prodAssoc_symm_fst (G := G) (H := H) (K := K) f).symm
  have h₂ := fun f ↦ (prodAssoc_symm_snd_fst (G := G) (H := H) (K := K) f).symm
  have h₃ := fun f ↦ (prodAssoc_symm_snd_snd (G := G) (H := H) (K := K) f).symm
  refine hA.isomorphic ((tensor_assoc M N P).trans hB) (fun s ↦ ?_) fun r ↦ ?_
  · exact Prod.ext (Prod.ext
      (Prod.ext (congrArg toConv (AlgHom.ext fun f ↦ congrArg s.1.ofConv (h₁ f)))
        (congrArg toConv (AlgHom.ext fun f ↦ congrArg s.2.ofConv (prodAssoc_fst_fst f))))
      (Prod.ext (congrArg toConv (AlgHom.ext fun f ↦ congrArg s.1.ofConv (h₂ f)))
        (congrArg toConv (AlgHom.ext fun f ↦ congrArg s.2.ofConv (prodAssoc_fst_snd f)))))
      (Prod.ext (congrArg toConv (AlgHom.ext fun f ↦ congrArg s.1.ofConv (h₃ f)))
        (congrArg toConv (AlgHom.ext fun f ↦ congrArg s.2.ofConv (prodAssoc_snd f))))
  · exact Prod.ext (Prod.ext
      (Prod.ext (PointDerivation.ext fun f ↦ congrArg (PointDerivation.toForm ℂ _ r.1) (h₁ f))
        (PointDerivation.ext fun f ↦
          congrArg (PointDerivation.toForm ℂ _ r.2) (prodAssoc_fst_fst f)))
      (Prod.ext (PointDerivation.ext fun f ↦ congrArg (PointDerivation.toForm ℂ _ r.1) (h₂ f))
        (PointDerivation.ext fun f ↦
          congrArg (PointDerivation.toForm ℂ _ r.2) (prodAssoc_fst_snd f))))
      (Prod.ext (PointDerivation.ext fun f ↦ congrArg (PointDerivation.toForm ℂ _ r.1) (h₃ f))
        (PointDerivation.ext fun f ↦
          congrArg (PointDerivation.toForm ℂ _ r.2) (prodAssoc_snd f)))

/-- Exchanging the factors of a product of moment algebras whose symmetries are pairs of points. -/
theorem isomorphic_prodComm {M : MomentAlgebra (adProd (adjoint G) (adjoint G'))}
    {N : MomentAlgebra (adProd (adjoint H) (adjoint H'))}
    {A B : MomentAlgebra (adProd (adjoint (prodGroup G H)) (adjoint (prodGroup H' G')))}
    (hA : (M.tensor N).IsRelabelling A
      (prodPoints ∘ Prod.map id (mapPoint (prodComm G' H').toBialgHom))
      (prodLie ∘ Prod.map id (PointDerivation.map (prodComm G' H').toBialgHom)))
    (hB : (N.tensor M).IsRelabelling B
      (prodPoints ∘ Prod.map (mapPoint (prodComm G H).symm.toBialgHom) id)
      (prodLie ∘ Prod.map (PointDerivation.map (prodComm G H).symm.toBialgHom) id)) :
    A.Isomorphic B := by
  have h₁ := fun f ↦ ((prodComm G H).symm_apply_apply _).symm.trans
    (congrArg (prodComm G H).symm (prodComm_fst f))
  have h₂ := fun f ↦ ((prodComm G H).symm_apply_apply _).symm.trans
    (congrArg (prodComm G H).symm (prodComm_snd f))
  refine hA.isomorphic ((tensor_comm M N).trans hB) (fun s ↦ ?_) fun r ↦ ?_
  · exact Prod.ext
      (Prod.ext (congrArg toConv (AlgHom.ext fun f ↦ congrArg s.1.ofConv (h₁ f)))
        (congrArg toConv (AlgHom.ext fun f ↦ congrArg s.2.ofConv (prodComm_fst f))))
      (Prod.ext (congrArg toConv (AlgHom.ext fun f ↦ congrArg s.1.ofConv (h₂ f)))
        (congrArg toConv (AlgHom.ext fun f ↦ congrArg s.2.ofConv (prodComm_snd f))))
  · exact Prod.ext
      (Prod.ext (PointDerivation.ext fun f ↦ congrArg (PointDerivation.toForm ℂ _ r.1) (h₁ f))
        (PointDerivation.ext fun f ↦
          congrArg (PointDerivation.toForm ℂ _ r.2) (prodComm_fst f)))
      (Prod.ext (PointDerivation.ext fun f ↦ congrArg (PointDerivation.toForm ℂ _ r.1) (h₂ f))
        (PointDerivation.ext fun f ↦
          congrArg (PointDerivation.toForm ℂ _ r.2) (prodComm_snd f)))

/-- The product of a point and a moment algebra whose symmetries are pairs of points. -/
theorem isomorphic_trivialProd
    {U : MomentAlgebra (adProd (adjoint trivialGroup) (adjoint trivialGroup))}
    {M : MomentAlgebra (adProd (adjoint G) (adjoint H))}
    {A B : MomentAlgebra (adProd (adjoint (prodGroup trivialGroup G)) (adjoint H))}
    (e : U.carrier ≃ₐ[ℂ] ℂ)
    (hA : (U.tensor M).IsRelabelling A
      (prodPoints ∘ Prod.map id (mapPoint (trivialProd H).toBialgHom))
      (prodLie ∘ Prod.map id (PointDerivation.map (trivialProd H).toBialgHom)))
    (hB : M.IsRelabelling B (Prod.map (mapPoint (trivialProd G).symm.toBialgHom) id)
      (Prod.map (PointDerivation.map (trivialProd G).symm.toBialgHom) id)) : A.Isomorphic B := by
  have h₁ := fun f ↦ ((trivialProd G).symm_apply_apply _).symm.trans
    (congrArg (trivialProd G).symm (trivialProd_snd f))
  refine hA.isomorphic ((point_tensor e M).trans hB) (fun s ↦ ?_) fun r ↦ ?_
  · exact Prod.ext (Prod.ext (eq_one_of_trivialGroup _) (eq_one_of_trivialGroup _))
      (Prod.ext (congrArg toConv (AlgHom.ext fun f ↦ congrArg s.1.ofConv (h₁ f)))
        (congrArg toConv (AlgHom.ext fun f ↦ congrArg s.2.ofConv (trivialProd_snd f))))
  · exact Prod.ext (Prod.ext (eq_zero_of_trivialGroup _) (eq_zero_of_trivialGroup _))
      (Prod.ext (PointDerivation.ext fun f ↦ congrArg (PointDerivation.toForm ℂ _ r.1) (h₁ f))
        (PointDerivation.ext fun f ↦
          congrArg (PointDerivation.toForm ℂ _ r.2) (trivialProd_snd f)))

/-- The product of a moment algebra whose symmetries are pairs of points and a point. -/
theorem isomorphic_prodTrivial
    {U : MomentAlgebra (adProd (adjoint trivialGroup) (adjoint trivialGroup))}
    {M : MomentAlgebra (adProd (adjoint G) (adjoint H))}
    {A B : MomentAlgebra (adProd (adjoint (prodGroup G trivialGroup)) (adjoint H))}
    (e : U.carrier ≃ₐ[ℂ] ℂ)
    (hA : (M.tensor U).IsRelabelling A
      (prodPoints ∘ Prod.map id (mapPoint (prodTrivial H).toBialgHom))
      (prodLie ∘ Prod.map id (PointDerivation.map (prodTrivial H).toBialgHom)))
    (hB : M.IsRelabelling B (Prod.map (mapPoint (prodTrivial G).symm.toBialgHom) id)
      (Prod.map (PointDerivation.map (prodTrivial G).symm.toBialgHom) id)) : A.Isomorphic B := by
  have h₁ := fun f ↦ ((prodTrivial G).symm_apply_apply _).symm.trans
    (congrArg (prodTrivial G).symm (prodTrivial_fst f))
  refine ((tensor_comm U M).trans hA).isomorphic ((point_tensor e M).trans hB) (fun s ↦ ?_)
    fun r ↦ ?_
  · exact Prod.ext (Prod.ext (eq_one_of_trivialGroup _) (eq_one_of_trivialGroup _))
      (Prod.ext (congrArg toConv (AlgHom.ext fun f ↦ congrArg s.1.ofConv (h₁ f)))
        (congrArg toConv (AlgHom.ext fun f ↦ congrArg s.2.ofConv (prodTrivial_fst f))))
  · exact Prod.ext (Prod.ext (eq_zero_of_trivialGroup _) (eq_zero_of_trivialGroup _))
      (Prod.ext (PointDerivation.ext fun f ↦ congrArg (PointDerivation.toForm ℂ _ r.1) (h₁ f))
        (PointDerivation.ext fun f ↦
          congrArg (PointDerivation.toForm ℂ _ r.2) (prodTrivial_fst f)))

/-- A product of moment algebras whose second groups are read through homomorphisms. -/
theorem isomorphic_prodMap {G₁ G₂ H₁ H₂ K₁ K₂ : ComplexAlgebraicGroup}
    {M : MomentAlgebra (adProd (adjoint G₁) (adjoint H₁))}
    {N : MomentAlgebra (adProd (adjoint G₂) (adjoint H₂))}
    {φ : H₁.functions →ₐc[ℂ] K₁.functions} {ψ : H₂.functions →ₐc[ℂ] K₂.functions}
    {A B : MomentAlgebra (adProd (adjoint (prodGroup G₁ G₂)) (adjoint (prodGroup K₁ K₂)))}
    (hA : (M.tensor N).IsRelabelling A
      (Prod.map (Prod.map id (mapPoint φ)) (Prod.map id (mapPoint ψ)) ∘ prodPoints)
      (Prod.map (Prod.map id (PointDerivation.map φ)) (Prod.map id (PointDerivation.map ψ)) ∘
        prodLie))
    (hB : (M.tensor N).IsRelabelling B (prodPoints ∘ Prod.map id (mapPoint (prodMap φ ψ)))
      (prodLie ∘ Prod.map id (PointDerivation.map (prodMap φ ψ)))) : A.Isomorphic B :=
  hA.isomorphic hB
    (fun _ ↦ Prod.ext
      (Prod.ext rfl (congrArg toConv (pullPoint_comm (fun f ↦ (prodMap_fst φ ψ f).symm) _)))
      (Prod.ext rfl (congrArg toConv (pullPoint_comm (fun f ↦ (prodMap_snd φ ψ f).symm) _))))
    fun _ ↦ Prod.ext
      (Prod.ext rfl (mapLie_comm (fun f ↦ (prodMap_fst φ ψ f).symm) _))
      (Prod.ext rfl (mapLie_comm (fun f ↦ (prodMap_snd φ ψ f).symm) _))

end MomentAlgebra

namespace Correspondence

/-- The moment algebra of a correspondence with its target read through a homomorphism. -/
theorem pullTarget_toMoment (φ : H.functions →ₐc[ℂ] K.functions) (X : Correspondence G H) :
    X.toMoment.IsRelabelling (X.pullTarget φ).toMoment
      (Prod.map id fun k ↦ toConv (pullPoint φ k.ofConv)) (Prod.map id (PointDerivation.map φ)) :=
  ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun s a ↦ congrArg (X.source.act s.1.ofConv)
    (DFunLike.congr_fun (pullAction_act φ X.target s.2.ofConv) a).symm, fun _ _ ↦ rfl,
      fun _ ↦ rfl⟩

/-- The moment algebra of a correspondence with its source read through a homomorphism. -/
theorem pullSource_toMoment (φ : G.functions →ₐc[ℂ] K.functions) (X : Correspondence G H) :
    X.toMoment.IsRelabelling (X.pullSource φ).toMoment
      (Prod.map (fun k ↦ toConv (pullPoint φ k.ofConv)) id) (Prod.map (PointDerivation.map φ) id) :=
  ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun s _ ↦
    (DFunLike.congr_fun (pullAction_act φ X.source s.1.ofConv) _).symm, fun _ _ ↦ rfl,
      fun _ ↦ rfl⟩

/-- The moment algebra of a correspondence with both groups at the source. -/
theorem toSource_toMoment (X : Correspondence G H) : X.toMoment.IsRelabelling X.toSource.toMoment
    (fun s ↦ (toConv (pointFst s.1.ofConv), toConv (pointSnd s.1.ofConv)))
      fun r ↦ (PointDerivation.map (fst G H) r.1, PointDerivation.map (snd G H) r.1) :=
  ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun s a ↦ (prodAction_act X.source X.target X.commutingActions
    s.1.ofConv a).symm.trans (congrArg ((prodAction X.source X.target X.commutingActions).act
      s.1.ofConv) (trivialAction_act X.poisson s.2.ofConv a).symm), fun _ _ ↦ rfl,
        fun _ ↦ (add_zero _).symm⟩

/-- The moment algebra of a correspondence with both groups at the target. -/
theorem toTarget_toMoment (X : Correspondence G H) : X.toMoment.IsRelabelling X.toTarget.toMoment
    (fun s ↦ (toConv (pointFst s.2.ofConv), toConv (pointSnd s.2.ofConv)))
      fun r ↦ (PointDerivation.map (fst G H) r.2, PointDerivation.map (snd G H) r.2) :=
  ⟨AlgEquiv.refl, fun _ _ ↦ rfl, fun s a ↦ (prodAction_act X.source X.target X.commutingActions
    s.2.ofConv a).symm.trans (trivialAction_act X.poisson s.1.ofConv _).symm, fun _ _ ↦ rfl,
      fun _ ↦ (zero_add _).symm⟩

/-- Products of isomorphic correspondences are isomorphic. -/
theorem Isomorphic.prod {X Y : Correspondence G H} {X' Y' : Correspondence G' H'}
    (h : X.Isomorphic Y) (h' : X'.Isomorphic Y') : (X.prod X').Isomorphic (Y.prod Y') :=
  isomorphic_iff.2 ((prod_toMoment X X').isomorphic
    (((isomorphic_iff.1 h).tensor (isomorphic_iff.1 h')).trans (prod_toMoment Y Y'))
      (fun _ ↦ rfl) fun _ ↦ rfl)

/-- The target of a product may be read through a product of homomorphisms. -/
theorem prod_pullTarget (X : Correspondence G H) (X' : Correspondence G' H')
    (φ : H.functions →ₐc[ℂ] K.functions) (ψ : H'.functions →ₐc[ℂ] K'.functions) :
    ((X.pullTarget φ).prod (X'.pullTarget ψ)).Isomorphic
      ((X.prod X').pullTarget (prodMap φ ψ)) :=
  isomorphic_iff.2 (MomentAlgebra.isomorphic_prodMap
    (((pullTarget_toMoment φ X).tensor (pullTarget_toMoment ψ X')).trans (prod_toMoment _ _))
    ((prod_toMoment X X').trans (pullTarget_toMoment _ _)))

/-- Rebracketing a product of correspondences. -/
theorem prod_assoc (X : Correspondence G G') (Y : Correspondence H H') (Z : Correspondence K K') :
    (((X.prod Y).prod Z).pullTarget (prodAssoc G' H' K').toBialgHom).Isomorphic
      ((X.prod (Y.prod Z)).pullSource (prodAssoc G H K).symm.toBialgHom) :=
  isomorphic_iff.2 (MomentAlgebra.isomorphic_prodAssoc
    ((((prod_toMoment X Y).tensor Z.toMoment.isomorphic_refl).trans (prod_toMoment _ Z)).trans
      (pullTarget_toMoment _ _))
    (((X.toMoment.isomorphic_refl.tensor (prod_toMoment Y Z)).trans (prod_toMoment X _)).trans
      (pullSource_toMoment _ _)))

/-- Exchanging the factors of a product of correspondences. -/
theorem prod_comm (X : Correspondence G G') (Y : Correspondence H H') :
    ((X.prod Y).pullTarget (prodComm G' H').toBialgHom).Isomorphic
      ((Y.prod X).pullSource (prodComm G H).symm.toBialgHom) :=
  isomorphic_iff.2 (MomentAlgebra.isomorphic_prodComm
    ((prod_toMoment X Y).trans (pullTarget_toMoment _ _))
    ((prod_toMoment Y X).trans (pullSource_toMoment _ _)))

/-- The product of a point and a correspondence. -/
theorem trivial_prod {T : Correspondence trivialGroup trivialGroup} (e : T.carrier ≃ₐ[ℂ] ℂ)
    (X : Correspondence G H) : ((T.prod X).pullTarget (trivialProd H).toBialgHom).Isomorphic
      (X.pullSource (trivialProd G).symm.toBialgHom) :=
  isomorphic_iff.2 (MomentAlgebra.isomorphic_trivialProd e
    ((prod_toMoment T X).trans (pullTarget_toMoment _ _)) (pullSource_toMoment _ X))

/-- The product of a correspondence and a point. -/
theorem prod_trivial {T : Correspondence trivialGroup trivialGroup} (e : T.carrier ≃ₐ[ℂ] ℂ)
    (X : Correspondence G H) : ((X.prod T).pullTarget (prodTrivial H).toBialgHom).Isomorphic
      (X.pullSource (prodTrivial G).symm.toBialgHom) :=
  isomorphic_iff.2 (MomentAlgebra.isomorphic_prodTrivial e
    ((prod_toMoment X T).trans (pullTarget_toMoment _ _)) (pullSource_toMoment _ X))

end Correspondence

end FurtherTheorems.MooreTachikawa
