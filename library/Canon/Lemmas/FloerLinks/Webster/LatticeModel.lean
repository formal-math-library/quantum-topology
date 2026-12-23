/-
Lemmas only: the integral forms of tensor products in tensor products of modules.
-/
import Canon.Lemmas.FloerLinks.Webster.LatticeMap
import Canon.Lemmas.FloerLinks.Webster.TensorCoordinates
import Canon.QuantumGroup.LusztigRepTensor
import Canon.QuantumGroup.StandardVector
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Modules that are specialisations of the integral form of a tensor product

A module is a lattice model of `V(λ₁) ⊗ ⋯ ⊗ V(λ_l)` if for every choice of weight bases of
Lusztig's forms the basis tensors have images that span after extension of scalars, as many as
the rank, such that specialisation of integral tensors commutes with the `F_i` and carries the
vectors of the words in the `F_i` to given vectors.  Adding a tensor factor on the left of the
module adds the last factor of the lattice.

## Main results

* `FloerLinks.Webster.isLatticeModel_trivial`: the empty product.
* `FloerLinks.Webster.isLatticeModel_tensorObj`: one more factor.
* `FloerLinks.Webster.IsLatticeModel.congr`: invariance under equivariant isomorphisms.
-/

universe u

open QuantumGroup QuantumGroup.RestrictedUq QuantumGroup.IntegrableModule
open QuantumGroup.IntegrableModule.RootForm

open scoped TensorProduct

noncomputable section

namespace FloerLinks.Webster

variable {I : Type*} {C : CartanDatum I}

variable (C) in
/-- The vector of a family of words: the highest weight vectors are tensored from the first
factor on, and after each factor the `F_i` of its word are applied to the product so far. -/
def wordVector : ∀ {l : ℕ} (lam : Fin l → I → ℕ), (Fin l → List I) →
    ⨂[RatFunc ℚ] m, IntegrableModule.RootForm C (lam m)
  | 0, lam, _ => PiTensorProduct.tprod (RatFunc ℚ) fun m => vector C (lam m)
  | l + 1, lam, b => (b (Fin.last l)).foldl (fun x i => lowerGen C lam (l + 1) i x)
      (PiTensorProduct.snocTensor (fun m => IntegrableModule.RootForm C (lam m))
        (wordVector (fun m => lam m.castSucc) fun m => b m.castSucc)
        (vector C (lam (Fin.last l))))

/-- The vectors of the words are integral. -/
theorem wordVector_mem_piTensorIntegralForm : ∀ {l : ℕ} (lam : Fin l → I → ℕ)
    (b : Fin l → List I), wordVector C lam b ∈ Carrier.piTensorIntegralForm C lam
  | 0, lam, _ => tprod_mem_piTensorIntegralForm C lam fun m =>
      vector_mem_dividedPowerSpan C (lam m) _
  | l + 1, lam, b => by
    rw [wordVector]
    suffices ∀ (L : List I) z, z ∈ Carrier.piTensorIntegralForm C lam →
        L.foldl (fun x i => lowerGen C lam (l + 1) i x) z ∈ Carrier.piTensorIntegralForm C lam from
      this _ _ (snocTensor_mem_piTensorIntegralForm
        (wordVector_mem_piTensorIntegralForm _ _) (vector_mem_dividedPowerSpan C _ _))
    intro L
    induction L with
    | nil => exact fun z hz => hz
    | cons i L ih => exact fun z hz => ih _ (lowerGen_mem_piTensorIntegralForm C lam i _ hz)

variable [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ} (R : Type*) [CommRing R]
  [Algebra k R]

/-- The module is a model of the lattice of the tensor product, the words giving the vectors. -/
def IsLatticeModel {l : ℕ} (lam : Fin l → I → ℕ) (X : LusztigRep G k q)
    (vec : (Fin l → List I) → X.V) : Prop :=
  ∀ (N : Fin l → ℕ)
    (e : ∀ m, Module.Basis (Fin (N m)) (RatFunc ℚ) (IntegrableModule.RootForm G.cartan (lam m)))
    (deg : ∀ m, Fin (N m) → I →₀ ℕ),
    (∀ m s, e m s ∈ weightSpace G.cartan (lam m) (deg m s)) →
    (∀ m, Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range (e m)) =
      integralForm G.cartan (lam m)) →
    ∃ β : (∀ m, Fin (N m)) → X.V,
      Module.finrank k X.V = Fintype.card (∀ m, Fin (N m)) ∧
      Submodule.span R (Set.range fun J => (1 : R) ⊗ₜ[k] β J) = ⊤ ∧
      (∀ i, ∀ z ∈ Carrier.piTensorIntegralForm G.cartan lam,
        X.ρ (RestrictedUq.F G.latticeDatum k q i 1) (specTensor e q β z) =
          specTensor e q β (lowerGen G.cartan lam l i z)) ∧
      ∀ b, specTensor e q β (wordVector G.cartan lam b) = vec b

variable {R}

/-- **The trivial module models the empty product.** -/
theorem isLatticeModel_trivial [StrongRankCondition k] (lam : Fin 0 → I → ℕ)
    (vec : (Fin 0 → List I) → (LusztigRep.trivial G k q).V) (hvec : ∀ b, vec b = (1 : k)) :
    IsLatticeModel R lam (LusztigRep.trivial G k q) vec := by
  intro N e deg _ _
  refine ⟨fun _ => (1 : k), ?_, ?_, fun i z _ => ?_, fun b => ?_⟩
  · show Module.finrank k k = _
    rw [Module.finrank_self, Fintype.card_unique]
  · refine eq_top_iff.2 fun z _ => ?_
    induction z using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem (ha trivial) (hb trivial)
    | tmul c u =>
      have h : ∀ u : k, (c * algebraMap k R u) • ((1 : R) ⊗ₜ[k] (1 : k)) = c ⊗ₜ[k] u := fun u => by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, mul_comm, ← Algebra.smul_def,
          TensorProduct.smul_tmul, smul_eq_mul, mul_one]
      exact h u ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨fun m => m.elim0, rfl⟩)
  · show RestrictedUq.trivialRep G.latticeDatum k q _ _ = _
    rw [trivialRep_F, if_neg one_ne_zero, lowerGen_zero]
    exact (specTensor_zero (e := e) q (fun _ => (1 : k))).symm
  · show specTensor e q (fun _ => (1 : k))
      (PiTensorProduct.tprod (RatFunc ℚ) fun m => vector G.cartan (lam m)) = vec b
    rw [hvec, specTensor_eq q (fun _ => (1 : k)) (c := 1) fun J => by
      rw [Basis.piTensorProduct_repr_tprod_apply, Finset.prod_of_isEmpty]
      rfl, Fintype.sum_unique]
    show specializationHom k q 1 • (1 : k) = 1
    rw [map_one, one_smul]

/-- A lattice model is one after an equivariant isomorphism. -/
theorem IsLatticeModel.congr {l : ℕ} {lam : Fin l → I → ℕ} {X X' : LusztigRep G k q}
    {vec : (Fin l → List I) → X.V} (h : IsLatticeModel R lam X vec) (f : X.V ≃ₗ[k] X'.V)
    (hf : ∀ a z, f (X.ρ a z) = X'.ρ a (f z)) {vec' : (Fin l → List I) → X'.V}
    (hvec : ∀ b, vec' b = f (vec b)) : IsLatticeModel R lam X' vec' := by
  intro N e deg he hspan
  obtain ⟨β, hcard, hβ, hF, hb⟩ := h N e deg he hspan
  have hspec : ∀ z, specTensor e q (fun J => f (β J)) z = f (specTensor e q β z) := fun z => by
    rw [specTensor, specTensor, map_sum]
    exact Finset.sum_congr rfl fun J _ => (map_smul f _ _).symm
  refine ⟨fun J => f (β J), f.finrank_eq ▸ hcard, ?_, fun i z hz => ?_, fun b => ?_⟩
  · have himg : (Set.range fun J => (1 : R) ⊗ₜ[k] f (β J)) =
        f.toLinearMap.baseChange R '' Set.range (fun J => (1 : R) ⊗ₜ[k] β J) := by
      rw [← Set.range_comp]
      rfl
    rw [himg, Submodule.span_image, hβ, Submodule.map_top, LinearMap.range_eq_top,
      LinearMap.baseChange_eq_ltensor]
    exact LinearMap.lTensor_surjective R f.surjective
  · rw [hspec, hspec, ← hF i z hz, hf]
  · rw [hspec, hb, hvec]

section Step

variable [IsDomain k] {l : ℕ} {lam : Fin (l + 1) → I → ℕ} {Y X : LusztigRep G k q}
  [Module.Free k Y.V] [Module.Free k X.V] {vec : (Fin l → List I) → X.V} {v : Y.V} {μ : Λ}

/-- **One more factor**: the tensor product with an end on the left. -/
theorem isLatticeModel_tensorObj (hX : IsLatticeModel R (fun m => lam m.castSucc) X vec)
    (hμ : ∀ i, G.coroot i μ = lam (Fin.last l) i)
    (hY : ∀ (N : ℕ) (e : Module.Basis (Fin N) (RatFunc ℚ)
        (IntegrableModule.RootForm G.cartan (lam (Fin.last l))))
        (deg : Fin N → I →₀ ℕ)
        (he : ∀ s, e s ∈ weightSpace G.cartan (lam (Fin.last l)) (deg s))
        (hspan : Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range e) =
          integralForm G.cartan (lam (Fin.last l))),
      ∃ g : (Fin N → k) →ₗ[k] Y.V,
        g (specVec G (lam (Fin.last l)) e k q (vector G.cartan (lam (Fin.last l)))) = v ∧
        (∀ a z, g (weylRep G (lam (Fin.last l)) μ hμ e deg he hspan k q a z) = Y.ρ a (g z)) ∧
        Module.finrank k Y.V = N ∧
        Submodule.span R (Set.range fun s => (1 : R) ⊗ₜ[k] g (Pi.single s 1)) = ⊤)
    {vec' : (Fin (l + 1) → List I) → (LusztigRep.tensorObj Y X).V}
    (hvec : ∀ b, vec' b = (b (Fin.last l)).foldl
      (fun z i => (LusztigRep.tensorObj Y X).ρ (RestrictedUq.F G.latticeDatum k q i 1) z)
      (v ⊗ₜ[k] vec fun m => b m.castSucc)) :
    IsLatticeModel R lam (LusztigRep.tensorObj Y X) vec' := by
  classical
  intro N e deg he hspan
  obtain ⟨g, hgv, hgρ, hgN, hg⟩ :=
    hY _ (e (Fin.last l)) (deg (Fin.last l)) (he _) (hspan _)
  obtain ⟨β, hcard, hβ, hF, hb⟩ := hX (fun m => N m.castSucc) (fun m => e m.castSucc)
    (fun m => deg m.castSucc) (fun m => he m.castSucc) fun m => hspan m.castSucc
  let β' : (∀ m, Fin (N m)) → (LusztigRep.tensorObj Y X).V := fun J =>
    g (Pi.single (J (Fin.last l)) 1) ⊗ₜ[k] β fun m => J m.castSucc
  -- the specialisation of a tensor with a last factor
  have hsnoc : ∀ {x}, x ∈ Carrier.piTensorIntegralForm G.cartan (fun m : Fin l => lam m.castSucc) →
      ∀ {y}, y ∈ integralForm G.cartan (lam (Fin.last l)) →
      specTensor e q β' (PiTensorProduct.snocTensor
          (fun m => IntegrableModule.RootForm G.cartan (lam m)) x y) =
        g (specVec G (lam (Fin.last l)) (e (Fin.last l)) k q y) ⊗ₜ[k]
          specTensor (fun m : Fin l => e m.castSucc) q β x := by
    intro x hx y hy
    obtain ⟨c, hc⟩ := exists_coordinates (fun m => hspan m.castSucc) hx
    show specTensor e q (fun J => g (Pi.single (J (Fin.last l)) 1) ⊗ₜ[k]
      β fun m => J m.castSucc) _ = _
    rw [specTensor_snocTensor q g β hc (d := fun s =>
      ⟨_, repr_mem_of_mem_span _ ((hspan (Fin.last l)).symm ▸ hy) s⟩) fun _ => rfl]
    exact congrArg (g · ⊗ₜ[k] _) (funext fun s => (specVec_apply G _ _ k q (c := ⟨_,
      repr_mem_of_mem_span _ ((hspan (Fin.last l)).symm ▸ hy) s⟩) rfl).symm)
  have hFtensor : ∀ i (y : Y.V) (x : X.V),
      (LusztigRep.tensorObj Y X).ρ (RestrictedUq.F G.latticeDatum k q i 1) (y ⊗ₜ[k] x) =
        Y.ρ (RestrictedUq.F G.latticeDatum k q i 1) y ⊗ₜ[k] x +
          Y.ρ (RestrictedUq.K G.latticeDatum k q (-G.latticeDatum.root i)) y ⊗ₜ[k]
            X.ρ (RestrictedUq.F G.latticeDatum k q i 1) x := fun i y x => by
    show tensorRep G.isFiniteType Y.ρ X.ρ _ _ = _
    rw [tensorRep_F_one, LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul,
      LinearMap.id_apply]
  have hFsnoc : ∀ i {x}, x ∈ Carrier.piTensorIntegralForm G.cartan (fun m : Fin l => lam m.castSucc) →
      ∀ {y}, y ∈ integralForm G.cartan (lam (Fin.last l)) →
      (LusztigRep.tensorObj Y X).ρ (RestrictedUq.F G.latticeDatum k q i 1)
          (specTensor e q β' (PiTensorProduct.snocTensor
            (fun m => IntegrableModule.RootForm G.cartan (lam m)) x y)) =
        specTensor e q β' (lowerGen G.cartan lam (l + 1) i (PiTensorProduct.snocTensor
            (fun m => IntegrableModule.RootForm G.cartan (lam m)) x y)) := by
    intro i x hx y hy
    have hK := opKInv_mem_integralForm G.cartan (lam (Fin.last l)) i hy
    have hFy : opF G.cartan (lam (Fin.last l)) i y ∈ integralForm G.cartan (lam (Fin.last l)) := by
      have h := dividedPower_opF_mem_integralForm G.cartan (lam (Fin.last l)) i 1 hy
      rwa [dividedPower_one] at h
    have hlow := lowerGen_mem_piTensorIntegralForm G.cartan
      (fun m : Fin l => lam m.castSucc) i l hx
    rw [lowerGen_snocTensor_last, specTensor_add q β' hspan
      (snocTensor_mem_piTensorIntegralForm hlow hK) (snocTensor_mem_piTensorIntegralForm hx hFy),
      hsnoc hx hy, hsnoc hlow hK, hsnoc hx hFy, hFtensor, hF i x hx,
      rho_F_latticeMap hμ (e (Fin.last l)) (deg (Fin.last l)) (he _) (hspan _) hgρ hy,
      rho_K_latticeMap hμ (e (Fin.last l)) (deg (Fin.last l)) (he _) (hspan _) hgρ hy, add_comm]
    rfl
  have hF' : ∀ i, ∀ z ∈ Carrier.piTensorIntegralForm G.cartan lam,
      (LusztigRep.tensorObj Y X).ρ (RestrictedUq.F G.latticeDatum k q i 1) (specTensor e q β' z) =
        specTensor e q β' (lowerGen G.cartan lam (l + 1) i z) := by
    intro i z hz
    have hlow : ∀ {z}, z ∈ Carrier.piTensorIntegralForm G.cartan lam →
        lowerGen G.cartan lam (l + 1) i z ∈ Carrier.piTensorIntegralForm G.cartan lam :=
      fun hz => lowerGen_mem_piTensorIntegralForm G.cartan lam i _ hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y, hy, rfl⟩ := hz
      have h := hFsnoc i (tprod_mem_piTensorIntegralForm G.cartan _ fun m : Fin l => hy m.castSucc)
        (hy (Fin.last l))
      rw [PiTensorProduct.snocTensor_tprod] at h
      rwa [show Fin.snoc (fun m : Fin l => y m.castSucc) (y (Fin.last l)) = y from
        Fin.snoc_init_self y] at h
    | zero => simp only [map_zero, specTensor_zero]
    | add a b ha hb iha ihb =>
      rw [map_add, specTensor_add q β' hspan (hlow ha) (hlow hb), specTensor_add q β' hspan ha hb,
        map_add, iha, ihb]
    | smul c a ha iha =>
      rw [LinearMap.map_smul_of_tower, specTensor_smul q β' hspan c (hlow ha),
        specTensor_smul q β' hspan c ha, map_smul, iha]
  refine ⟨β', ?_, ?_, hF', fun b => ?_⟩
  · show Module.finrank k (Y.V ⊗[k] X.V) = _
    rw [Module.finrank_tensorProduct, hgN, hcard,
      ← Fintype.card_congr (Fin.snocEquiv fun m => Fin (N m)), Fintype.card_prod, Fintype.card_fin]
  · let e' := TensorProduct.AlgebraTensorModule.distribBaseChange k R Y.V X.V
    have himg : (Set.range fun J => (1 : R) ⊗ₜ[k] β' J) = e'.symm '' Set.image2
        (fun a c => a ⊗ₜ[R] c) (Set.range fun s => (1 : R) ⊗ₜ[k] g (Pi.single s 1))
        (Set.range fun J => (1 : R) ⊗ₜ[k] β J) := by
      ext z
      constructor
      · rintro ⟨J, rfl⟩
        exact ⟨_, Set.mem_image2_of_mem ⟨J (Fin.last l), rfl⟩
          ⟨fun m => J m.castSucc, rfl⟩, by simp [e', β']; rfl⟩
      · rintro ⟨_, ⟨_, ⟨s, rfl⟩, _, ⟨K, rfl⟩, rfl⟩, rfl⟩
        exact ⟨Fin.snocEquiv (fun m => Fin (N m)) (s, K), by
          simp [e', β', Fin.snocEquiv_apply]; rfl⟩
    rw [himg]
    show Submodule.span R (e'.symm.toLinearMap '' _) = ⊤
    rw [Submodule.span_image,
      show Set.image2 (fun a c => a ⊗ₜ[R] c) _ _ = Set.image2 (fun a c => TensorProduct.mk R _ _ a c)
        (Set.range fun s => (1 : R) ⊗ₜ[k] g (Pi.single s 1))
        (Set.range fun J => (1 : R) ⊗ₜ[k] β J) from rfl,
      ← Submodule.map₂_span_span, hg, hβ, TensorProduct.map₂_mk_top_top_eq_top,
      Submodule.map_top, LinearEquiv.range]
  · rw [hvec, wordVector, ← hb fun m => b m.castSucc, ← hgv,
      ← hsnoc (wordVector_mem_piTensorIntegralForm _ _)
        (vector_mem_dividedPowerSpan G.cartan (lam (Fin.last l)) _)]
    have hz := snocTensor_mem_piTensorIntegralForm (lam := lam)
      (wordVector_mem_piTensorIntegralForm (C := G.cartan) (fun m : Fin l => lam m.castSucc)
        fun m => b m.castSucc)
      (vector_mem_dividedPowerSpan G.cartan (lam (Fin.last l)) _)
    generalize PiTensorProduct.snocTensor (R := RatFunc ℚ)
        (fun m => IntegrableModule.RootForm G.cartan (lam m))
        (wordVector G.cartan (fun m : Fin l => lam m.castSucc) fun m => b m.castSucc)
        (vector G.cartan (lam (Fin.last l))) = z at hz ⊢
    generalize b (Fin.last l) = L
    induction L generalizing z with
    | nil => rfl
    | cons i L ih =>
      rw [List.foldl_cons, List.foldl_cons, hF' i z hz,
        ih _ (lowerGen_mem_piTensorIntegralForm G.cartan lam i _ hz)]

end Step

end FloerLinks.Webster
