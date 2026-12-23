/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.SurfaceCorrespondence.Components
import Canon.Lemmas.Bordism.CircleAlgebraIso
import Canon.Lemmas.Bordism.TwoDim.ConnectedSurface
import Canon.Lemmas.PiTensorProduct.SigmaTensor
import Canon.Lemmas.FurtherProofs.PushPull.Theory.Exists

/-!
# The operations of surfaces with several components

A two-dimensional theory sends a surface to the product of the operations of its components.  For a
state sum theory this is a property of state sums, and every theory is isomorphic to one.

## Main definitions and results

* `FrobeniusAlgebra.stateSum_sigma`: the state sum of a surface with several components.
* `KTheory.ConjugationTwisting.SurfaceType.join`: the product of tensors for the outgoing circles
  of the components, as a tensor for those of the surface.
* `KTheory.ConjugationTwisting.SurfaceType.exists_isComponents`: connected surfaces of the types of
  the components exist.
* `KTheory.ConjugationTwisting.SurfaceType.IsTypeOf.operationOn_eq_join`: the operation of a
  surface with components of given types.
-/

open CategoryTheory MonoidalCategory Coalgebra
open PiTensorProduct (tprod reindex sigmaTensor)
open scoped TensorProduct

universe u

noncomputable section

namespace FrobeniusAlgebra

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] [Coalgebra k A]
  {N : Type*} [Fintype N] {I O : N → Type*} [∀ n, Fintype (I n)] [∀ n, Fintype (O n)]

/-- The pairing of a product of tensors with a pure tensor is the product of the pairings. -/
theorem counitPow_mul_sigmaTensor (c : (Σ n, O n) → A) (w : ∀ n, ⨂[k] _ : O n, A) :
    counitPow (counit : A →ₗ[k] k) (Σ n, O n) (tprod k c * sigmaTensor k O A w) =
      ∏ n, counitPow (counit : A →ₗ[k] k) (O n) (tprod k (fun o => c ⟨n, o⟩) * w n) := by
  refine DFunLike.congr_fun (PiTensorProduct.multilinearMap_ext
    (f := (counitPow counit _ ∘ₗ LinearMap.mulLeft k (tprod k c)).compMultilinearMap
      (sigmaTensor k O A))
    (g := (MultilinearMap.mkPiAlgebra k N k).compLinearMap fun n => counitPow counit (O n) ∘ₗ
      LinearMap.mulLeft k (tprod k fun o => c ⟨n, o⟩)) fun a => ?_) w
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    PiTensorProduct.sigmaTensor_tprod, PiTensorProduct.tprod_mul_tprod, counitPow_tprod]
  exact Fintype.prod_sigma _

variable [DecidableEq N]

omit [∀ n, Fintype (O n)] [Algebra k A] [Coalgebra k A] [CommRing k] in
/-- The product over one part of a disjoint union. -/
theorem prod_fst_eq (n : N) (a : (Σ n, I n) → A) : ∏ i with i.1 = n, a i = ∏ i, a ⟨n, i⟩ := by
  rw [Finset.prod_filter, Fintype.prod_sigma, Fintype.prod_eq_single n fun m hm => by simp [hm]]
  simp

variable [FrobeniusAlgebra k A] [∀ n, DecidableEq (O n)]

/-- **The state sum of a surface with several components** is the product of those of its
components. -/
theorem stateSum_sigma (g : N → ℕ) (a : (Σ n, I n) → A) :
    stateSum k A (Sigma.fst : (Σ n, I n) → N) (Sigma.fst : (Σ n, O n) → N) g (tprod k a) =
      sigmaTensor k O A fun n => stateSum k A (fun _ : I n => ()) (fun _ : O n => ())
        (fun _ => g n) (tprod k fun i => a ⟨n, i⟩) := by
  refine eq_of_counitPow_mul_eq (counit : A →ₗ[k] k) _ _
    (sum_counit_mul_smul Finset.univ _ _ (sum_choose_tmul_eq_comul_one k A)) fun c => ?_
  rw [counitPow_mul_stateSum, counitPow_mul_sigmaTensor]
  refine Finset.prod_congr rfl fun n _ => ?_
  rw [counitPow_mul_stateSum, cospanForm, Fintype.prod_unique, prod_fst_eq, prod_fst_eq]
  simp

end FrobeniusAlgebra

namespace BordismB.TQFT

variable {k : Type u} [CommRing k] {F G : TQFT 1 (ModuleCat.{u} k)}

/-- A morphism of theories that is bijective on the circle does not change the operations. -/
theorem operationOn_eq_of_hom (η : F ⟶ G) (h : F.obj circle ≃ₗ[k] G.obj circle)
    (hη : ∀ (n : ℕ) (a : F.obj (BraidRep.tensorPow circle n)),
      TensorCat.coordinate G.toFunctor (Iso.refl _) ((η.hom.hom.app _).hom a) =
        PiTensorProduct.map (fun _ => h.toLinearMap)
          (TensorCat.coordinate F.toFunctor (Iso.refl _) a))
    {B : Type*} [AddCommGroup B] [Module k B] (χ : B ≃ₗ[k] F.obj circle) {p q : ℕ}
    (W : BordismB (BraidRep.tensorPow circle p) (BraidRep.tensorPow circle q)) (v : ⨂[k]^p B) :
    G.operationOn (χ.trans h) W v = F.operationOn χ W v := by
  obtain ⟨x, hx⟩ := (TensorCat.coordinate F.toFunctor
    (Iso.refl (BraidRep.tensorPow circle p))).surjective
      (PiTensorProduct.map (fun _ => χ.toLinearMap) v)
  have h1 : PiTensorProduct.map (fun _ => (χ.trans h).toLinearMap) v =
      TensorCat.coordinate G.toFunctor (Iso.refl _) ((η.hom.hom.app _).hom x) := by
    rw [hη, hx, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    rfl
  have h2 : (G.map (Hom.mk W)).hom ((η.hom.hom.app _).hom x) =
      (η.hom.hom.app _).hom ((F.map (Hom.mk W)).hom x) :=
    (congrArg (fun f => f.hom x) (η.hom.hom.naturality (Hom.mk W))).symm
  have h3 (z : ⨂[k]^q (F.obj circle)) :
      PiTensorProduct.map (fun _ => (χ.trans h).symm.toLinearMap)
        (PiTensorProduct.map (fun _ => h.toLinearMap) z) =
          PiTensorProduct.map (fun _ => χ.symm.toLinearMap) z := by
    rw [← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
    refine LinearMap.congr_fun (congrArg PiTensorProduct.map (funext fun _ => ?_)) z
    ext y
    simp
  let Φ (z : G.obj (BraidRep.tensorPow circle p)) : ⨂[k]^q B :=
    PiTensorProduct.map (fun _ => (χ.trans h).symm.toLinearMap)
      (TensorCat.coordinate G.toFunctor (Iso.refl _) ((G.map (Hom.mk W)).hom z))
  let Ψ (z : F.obj (BraidRep.tensorPow circle p)) : ⨂[k]^q B :=
    PiTensorProduct.map (fun _ => χ.symm.toLinearMap)
      (TensorCat.coordinate F.toFunctor (Iso.refl _) ((F.map (Hom.mk W)).hom z))
  refine (congrArg Φ ((LinearEquiv.symm_apply_eq _).2 h1)).trans (Eq.trans ?_
    (congrArg Ψ ((LinearEquiv.symm_apply_eq _).2 hx.symm)).symm)
  exact (congrArg _ ((congrArg _ h2).trans (hη q _))).trans (h3 _)

end BordismB.TQFT

namespace KTheory.ConjugationTwisting

open BordismB

/-- The numbers of the components of several circles are those of their points. -/
theorem circlesEquiv_mk {n : ℕ} (x : (BraidRep.tensorPow circle n).carrier) :
    circlesEquiv n (ConnectedComponents.mk x) = circleIndex n x := by
  induction n with
  | zero => exact isEmptyElim (α := (ClosedOrientedManifold.empty 1).carrier) x
  | succ n ih =>
    obtain x | x := x
    exacts [rfl, congrArg Fin.succ (ih x)]

namespace SurfaceType

variable {p q : ℕ} {T : SurfaceType p q}
  {W : BordismB (BraidRep.tensorPow circle p) (BraidRep.tensorPow circle q)}

/-- The components of a surface of a given type, with their genera and their circles. -/
theorem IsTypeOf.exists_equiv (hW : T.IsTypeOf W) :
    ∃ β : ConnectedComponents W.carrier ≃ Fin T.components,
      (∀ c, T.genus (β c) = BordismB.genus W c) ∧
        (∀ j, β (W.compIn ((circlesEquiv p).symm j)) = (T.inCircle.symm j).1) ∧
          ∀ j, β (W.compOut ((circlesEquiv q).symm j)) = (T.outCircle.symm j).1 := by
  obtain ⟨c, hc, hin, hout⟩ := hW
  have h0 : (0 : EuclideanHalfSpace 1) = Manifold.halfLineMk 0 :=
    (Manifold.val_zero_eq_zero_iff 0).1 rfl
  rw [h0] at hin hout
  have hf : ∀ x y, c x = c y → ConnectedComponents.mk x = ConnectedComponents.mk y := by
    intro x y h
    have := (hc (c x)).connectedSpace
    exact ConnectedComponents.coe_eq_coe'.2 <| (isPreconnected_iff_preconnectedSpace.2
      (inferInstance : PreconnectedSpace (c ⁻¹' {c x}))).subset_connectedComponent
        (Set.mem_singleton_iff.2 h.symm : y ∈ c ⁻¹' {c x}) (Set.mem_singleton (c x))
  have hb : Function.Bijective c.continuous.connectedComponentsLift := by
    refine ⟨fun a b h => ?_, fun i => ?_⟩
    · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
      exact hf x y h
    · have := (hc i).connectedSpace
      obtain ⟨x, hx⟩ := (inferInstance : Nonempty (c ⁻¹' {i}))
      exact ⟨ConnectedComponents.mk x, hx⟩
  refine ⟨Equiv.ofBijective _ hb, fun a => ?_, fun j => ?_, fun j => ?_⟩
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    have he : c ⁻¹' {c x} = ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} :=
      Set.ext fun y => ⟨fun h => hf y x h, fun h => congrArg c.continuous.connectedComponentsLift h⟩
    exact (hc (c x)).genus_unique ((isTyped W _).of_homeomorph (Homeomorph.setCongr he.symm))
  · obtain ⟨a, rfl⟩ := (circlesEquiv p).surjective j
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    rw [Equiv.symm_apply_apply, circlesEquiv_mk]
    exact hin x
  · obtain ⟨a, rfl⟩ := (circlesEquiv q).surjective j
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    rw [Equiv.symm_apply_apply, circlesEquiv_mk]
    exact hout x

/-- Bordisms that are connected surfaces of the types of the components. -/
def IsComponents (T : SurfaceType p q)
    (V : ∀ i, BordismB (BraidRep.tensorPow circle (T.incoming i))
      (BraidRep.tensorPow circle (T.outgoing i + 1))) : Prop :=
  ∀ i, Surface.IsOfType (V i).carrier (T.genus i) (T.incoming i + (T.outgoing i + 1)) 0

/-- There are connected surfaces of the types of the components. -/
theorem exists_isComponents (T : SurfaceType p q) : ∃ V, T.IsComponents V :=
  Classical.skolem.1 fun i => exists_isOfType_tensorPow (T.genus i) (T.incoming i) (T.outgoing i)

variable {k : Type u} [CommRing k]

section StateSum

variable {A : Type u} [CommRing A] [Algebra k A] [Coalgebra k A] [FrobeniusAlgebra k A]

/-- The operation of a surface of a given type in the state sum theory. -/
theorem IsTypeOf.operationOn_stateSumTQFT (hW : T.IsTypeOf W)
    {V : ∀ i, BordismB (BraidRep.tensorPow circle (T.incoming i))
      (BraidRep.tensorPow circle (T.outgoing i + 1))} (hV : T.IsComponents V) (a : Fin p → A) :
    (stateSumTQFT genusData k A).operationOn (stateSumCircleEquiv k A).symm W (tprod k a) =
      reindex k (fun _ => A) T.outCircle (sigmaTensor k _ A fun i =>
        (stateSumTQFT genusData k A).operationOn (stateSumCircleEquiv k A).symm (V i)
          (tprod k fun j => a (T.inCircle ⟨i, j⟩))) := by
  obtain ⟨β, hg, hin, hout⟩ := hW.exists_equiv
  have h1 := FrobeniusAlgebra.stateSum_congr k A
    (fun j => W.compIn ((circlesEquiv p).symm j)) (fun j => W.compOut ((circlesEquiv q).symm j))
    (BordismB.genus W) β T.genus hg
  simp only [hin, hout] at h1
  have h2 := LinearMap.congr_fun (FrobeniusAlgebra.reindex_comp_stateSum k A
    (fun j => (T.inCircle.symm j).1) Sigma.fst T.genus T.outCircle) (tprod k a)
  have h3 := LinearMap.congr_fun (FrobeniusAlgebra.stateSum_comp_reindex k A
    (fun j => (T.inCircle.symm j).1) (Sigma.fst : (Σ i, Fin (T.outgoing i + 1)) → _) T.genus
    T.inCircle) (tprod k fun i => a (T.inCircle i))
  simp only [Equiv.symm_apply_apply] at h3
  have h4 : reindex k (fun _ => A) T.inCircle (tprod k fun i => a (T.inCircle i)) = tprod k a := by
    simp
  have h5 := FrobeniusAlgebra.stateSum_sigma (k := k) (O := fun i => Fin (T.outgoing i + 1))
    T.genus fun i => a (T.inCircle i)
  have h6 (i x) :
      (stateSumTQFT genusData k A).operationOn (stateSumCircleEquiv k A).symm (V i) x =
        FrobeniusAlgebra.stateSum k A (fun _ => ()) (fun _ => ()) (fun _ => T.genus i) x := by
    have := (hV i).connectedSpace
    let _ : Unique (ConnectedComponents (V i).carrier) := Classical.choice (nonempty_unique _)
    rw [BordismB.operationOn_stateSumTQFT]
    exact (LinearMap.congr_fun (FrobeniusAlgebra.stateSum_congr k A _ _ _
      (Equiv.ofUnique (ConnectedComponents (V i).carrier) Unit) (fun _ => T.genus i)
      fun c => (genus_eq_of_isOfType (V i) (hV i) c).symm) x).symm
  rw [BordismB.operationOn_stateSumTQFT]
  refine (LinearMap.congr_fun h1.symm (tprod k a)).trans (h2.symm.trans
    (congrArg (reindex k (fun _ => A) T.outCircle) ?_ :))
  simp only [h6]
  refine Eq.trans ?_ h5
  exact (congrArg _ h4.symm).trans h3

end StateSum

section Join

variable (T k) (A : Type*) [AddCommGroup A] [Module k A]

/-- **The product of tensors** for the outgoing circles of the components is one for those of the
surface. -/
def join : MultilinearMap k (fun i => ⨂[k]^(T.outgoing i + 1) A) (⨂[k]^q A) :=
  (reindex k (fun _ => A) T.outCircle).toLinearMap.compMultilinearMap (sigmaTensor k _ A)

variable {A}

/-- The product of pure tensors for the outgoing circles. -/
theorem join_tprod (a : ∀ i, Fin (T.outgoing i + 1) → A) :
    T.join k A (fun i => tprod k (a i)) =
      tprod k fun c => a (T.outCircle.symm c).1 (T.outCircle.symm c).2 := by
  simp [join, PiTensorProduct.sigmaTensor_tprod]

variable {k} in
/-- The product of tensors is natural. -/
theorem map_join {B : Type*} [AddCommGroup B] [Module k B] (f : A →ₗ[k] B)
    (w : ∀ i, ⨂[k]^(T.outgoing i + 1) A) : PiTensorProduct.map (fun _ => f) (T.join k A w) =
      T.join k B fun i => PiTensorProduct.map (fun _ => f) (w i) := by
  have h := PiTensorProduct.map_reindex (fun _ => f) T.outCircle (sigmaTensor k _ A w)
  exact h.trans (congrArg _ (PiTensorProduct.map_sigmaTensor f w))

end Join

/-- **The operation of a surface with several components** is the product of those of its
components, in every two-dimensional theory. -/
theorem IsTypeOf.operationOn_eq_join (hW : T.IsTypeOf W)
    {V : ∀ i, BordismB (BraidRep.tensorPow circle (T.incoming i))
      (BraidRep.tensorPow circle (T.outgoing i + 1))} (hV : T.IsComponents V)
    (R : TQFT 1 (ModuleCat.{u} k)) {A : Type*} [AddCommGroup A] [Module k A]
    (χ : A ≃ₗ[k] R.obj circle) (a : Fin p → A) :
    R.operationOn χ W (tprod k a) = T.join k A fun i =>
      R.operationOn χ (V i) (tprod k fun j => a (T.inCircle ⟨i, j⟩)) := by
  let C := TQFT.circleAlgebra R
  let G : TQFT 1 (ModuleCat.{u} k) := stateSumTQFT genusData k C
  obtain ⟨φ, hφ⟩ := exists_isHom_stateSumTQFT genusData k C
  let h : R.obj circle ≃ₗ[k] G.obj circle := (TQFT.circleAlgebraEquiv R).trans φ.symm
  have hh := TQFT.isHom_of_linearEquiv (F := R) (G := G) h (TQFT.symm_apply_one (A := C) hφ)
    (TQFT.symm_apply_mul (A := C) hφ) (TQFT.circleCounit_symm_apply (A := C) hφ)
  obtain ⟨η, -, hη⟩ :=
    TQFT.exists_hom_of_compatible fun W => compatible_of_generated hh (generated W)
  let e : A ≃ₗ[k] C := (χ.trans h).trans (stateSumCircleEquiv k C)
  have he : χ.trans h = e.trans (stateSumCircleEquiv k C).symm := LinearEquiv.ext fun x =>
    ((stateSumCircleEquiv k C).symm_apply_apply (h (χ x))).symm
  have h1 {p q : ℕ} (W : BordismB (BraidRep.tensorPow circle p) (BraidRep.tensorPow circle q))
      (v : ⨂[k]^p A) : R.operationOn χ W v = PiTensorProduct.map (fun _ => e.symm.toLinearMap)
        (G.operationOn (stateSumCircleEquiv k C).symm W
          (PiTensorProduct.map (fun _ => e.toLinearMap) v)) :=
    (TQFT.operationOn_eq_of_hom η h (fun n a => hη n _ _ a) χ W v).symm.trans
      ((congrArg (fun χ => G.operationOn χ W v) he).trans (G.operationOn_trans _ W e v))
  simp only [h1, PiTensorProduct.map_tprod]
  rw [hW.operationOn_stateSumTQFT hV]
  exact T.map_join e.symm.toLinearMap _

end SurfaceType

end KTheory.ConjugationTwisting
