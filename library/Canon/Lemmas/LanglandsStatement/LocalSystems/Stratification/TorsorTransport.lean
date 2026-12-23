import Canon.Lemmas.LanglandsStatement.LocalSystems.Stratification.Leibniz
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Transport along a connection on a torsor

The coordinate algebra `B` of a torsor for `Spec H` over an affine curve is a comodule algebra
over the base `A`; a connection along the vector field `∂` is a derivation of `B` extending `∂`
and commuting with the coaction. Its Taylor transport is a homomorphism over the transported point
of the base and commutes with the coaction, so it identifies the torsors pulled back along
infinitesimally close points.

## Main results

* `DerivedGeometry.DeRhamLine.taylor_comp`: transport commutes with intertwining maps.
* `DerivedGeometry.DeRhamLine.taylor_rTensor`: transport with a constant tensor factor.
* `DerivedGeometry.DeRhamLine.exists_torsor_transport`: the transport of a torsor.
* `DerivedGeometry.DeRhamLine.existsUnique_factor_transport`: it exhibits the pullback along the
  first point as the pullback along the second.
-/

open Finset
open scoped TensorProduct

namespace DerivedGeometry.DeRhamLine

universe u v

variable {k : Type u} [CommRing k] {A' : Type v} [CommRing A'] [Algebra ℚ A'] [Algebra k A']
  {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  {Q : Type*} [AddCommGroup Q] [Module k Q] [Module A' Q] [IsScalarTower k A' Q]

/-- Transport commutes with a map that intertwines the operators. -/
theorem taylor_comp {d : Module.End k M} {d' : Module.End k N} (φ : M →ₗ[k] N)
    (h : ∀ m, φ (d m) = d' (φ m)) (e : A') (ψ : N →ₗ[k] Q) :
    taylor d' e ψ ∘ₗ φ = taylor d e (ψ ∘ₗ φ) := by
  have hpow : ∀ i m, φ ((d ^ i) m) = (d' ^ i) (φ m) := fun i => by
    induction i with
    | zero => simp
    | succ i ih => simp [pow_succ, ih, h]
  ext m
  simp [taylor, hpow]

/-- Transport with a constant tensor factor. -/
theorem taylor_rTensor (H : Type*) [AddCommGroup H] [Module k H] (d : Module.End k M) (e : A')
    (ψ : M →ₗ[k] Q) :
    taylor (LinearMap.rTensor H d : Module.End k (M ⊗[k] H)) e (ψ.rTensor H) =
      (taylor d e ψ).rTensor H := by
  refine TensorProduct.ext' fun m x => ?_
  simp [taylor, LinearMap.rTensor_pow, TensorProduct.sum_tmul, TensorProduct.smul_tmul']

/-- A connection on a comodule algebra over the base transports it along infinitesimally close
points, compatibly with the coaction. -/
theorem exists_torsor_transport {A B H R : Type*} [CommRing A] [CommRing B] [CommRing H]
    [CommRing R] [Algebra k A] [Algebra k B] [Algebra k H] [Algebra k R] [Algebra A B]
    [IsScalarTower k A B] [Algebra A' R] [Algebra ℚ R] [IsScalarTower k A' R]
    [IsScalarTower ℚ A' R] (ρ : B →ₐ[k] B ⊗[k] H) (D : Derivation k A A) (E : Derivation k B B)
    (hext : ∀ a, E (algebraMap A B a) = algebraMap A B (D a))
    (hρ : ∀ b, ρ (E b) = (E : B →ₗ[k] B).rTensor H (ρ b)) (f : A →ₐ[k] A') (F : B →ₐ[k] R)
    (hF : ∀ a, F (algebraMap A B a) = algebraMap A' R (f a)) {e : A'} (he : IsNilpotent e) :
    ∃ (g : A →ₐ[k] A') (T : B →ₐ[k] R),
      (∀ a, g a = taylor (D : A →ₗ[k] A) e f.toLinearMap a) ∧
      (∀ a, T (algebraMap A B a) = algebraMap A' R (g a)) ∧
      (∀ b, T b = taylor (E : B →ₗ[k] B) e F.toLinearMap b) ∧
      ∀ b, T.toLinearMap.rTensor H (ρ b) =
        taylor (E : B →ₗ[k] B) e (F.toLinearMap.rTensor H ∘ₗ ρ.toLinearMap) b := by
  obtain ⟨g, hg⟩ := exists_algHom_eq_taylor D f he
  obtain ⟨T, hT⟩ := exists_algHom_eq_taylor E F (he.map (algebraMap A' R))
  obtain ⟨p, hp⟩ := he
  have hT' : ∀ b, T b = taylor (E : B →ₗ[k] B) e F.toLinearMap b := fun b => by
    rw [hT, taylor_apply _ (show algebraMap A' R e ^ p = 0 by rw [← map_pow, hp, map_zero]),
      taylor_apply _ hp]
    refine sum_congr rfl fun i _ => ?_
    rw [← map_dividedPow, ← algebraMap_smul R (dividedPow e i)]
  refine ⟨g, T, hg, fun a => ?_, hT', fun b => ?_⟩
  · rw [hT', hg]
    have h₁ := LinearMap.congr_fun (taylor_comp (d := (D : A →ₗ[k] A)) (d' := (E : B →ₗ[k] B))
      (IsScalarTower.toAlgHom k A B).toLinearMap (fun a => (hext a).symm) e F.toLinearMap) a
    have h₂ := LinearMap.congr_fun (map_taylor (RingHom.id A')
      ((Algebra.linearMap A' R).restrictScalars k) (fun c x => map_smul (Algebra.linearMap A' R) c x)
      (D : A →ₗ[k] A) ⟨p, hp⟩ f.toLinearMap) a
    refine h₁.trans (Eq.trans ?_ h₂.symm)
    exact congrArg (fun ψ : A →ₗ[k] R => taylor (D : A →ₗ[k] A) e ψ a) (LinearMap.ext hF)
  · have hlin : T.toLinearMap = taylor (E : B →ₗ[k] B) e F.toLinearMap := LinearMap.ext hT'
    rw [hlin, ← taylor_rTensor]
    exact LinearMap.congr_fun (taylor_comp ρ.toLinearMap hρ e (F.toLinearMap.rTensor H)) b

/-- If `F` exhibits `R` as the pullback of `B` along a point `f` of the base, its transport by
`e` exhibits `R` as the pullback along the transported point `g`: the transports by `e` and `-e`
are mutually inverse. -/
theorem existsUnique_factor_transport {A B R S : Type*} [CommRing A] [CommRing B] [CommRing R]
    [CommRing S] [Algebra k A] [Algebra k B] [Algebra k R] [Algebra k S] [Algebra A B]
    [IsScalarTower k A B] [Algebra A' R] [IsScalarTower k A' R] [Algebra A' S]
    [IsScalarTower k A' S] [Algebra ℚ S] [IsScalarTower ℚ A' S] (D : Derivation k A A)
    (E : Derivation k B B) (hext : ∀ a, E (algebraMap A B a) = algebraMap A B (D a))
    {f g : A →ₐ[k] A'} {e : A'} (he : IsNilpotent e)
    (hg : ∀ a, g a = taylor (D : A →ₗ[k] A) e f.toLinearMap a) (F T : B →ₐ[k] R)
    (hT : ∀ b, T b = taylor (E : B →ₗ[k] B) e F.toLinearMap b)
    (hR : ∀ U : B →ₐ[k] S, (∀ a, U (algebraMap A B a) = algebraMap A' S (f a)) →
      ∃! u : R →ₐ[A'] S, ∀ b, u (F b) = U b)
    (U : B →ₐ[k] S) (hU : ∀ a, U (algebraMap A B a) = algebraMap A' S (g a)) :
    ∃! u : R →ₐ[A'] S, ∀ b, u (T b) = U b := by
  -- transporting by `e` commutes with homomorphisms over `A'`
  have hcomp : ∀ (u : R →ₐ[A'] S) (b : B), u (T b) =
      taylor (E : B →ₗ[k] B) e ((u.restrictScalars k).toLinearMap ∘ₗ F.toLinearMap) b := fun u b =>
    (congrArg u (hT b)).trans (LinearMap.congr_fun (map_taylor (RingHom.id A')
      (u.restrictScalars k).toLinearMap (fun c x => map_smul u c x) _ he F.toLinearMap) b)
  -- the back-transport of `U`
  obtain ⟨U', hU'⟩ := exists_algHom_eq_taylor E U ((he.neg).map (algebraMap A' S))
  obtain ⟨p, hp⟩ := he.neg
  have hU'' : ∀ b, U' b = taylor (E : B →ₗ[k] B) (-e) U.toLinearMap b := fun b => by
    rw [hU', taylor_apply _ (show algebraMap A' S (-e) ^ p = 0 by rw [← map_pow, hp, map_zero]),
      taylor_apply _ hp]
    refine sum_congr rfl fun i _ => ?_
    rw [← map_dividedPow, ← algebraMap_smul S (dividedPow (-e) i)]
  have hback : ∀ a, U' (algebraMap A B a) = algebraMap A' S (f a) := fun a => by
    rw [hU'']
    have h₁ := LinearMap.congr_fun (taylor_comp (d := (D : A →ₗ[k] A)) (d' := (E : B →ₗ[k] B))
      (IsScalarTower.toAlgHom k A B).toLinearMap (fun a => (hext a).symm) (-e) U.toLinearMap) a
    have h₂ := LinearMap.congr_fun (map_taylor (RingHom.id A')
      ((Algebra.linearMap A' S).restrictScalars k) (fun c x => map_smul (Algebra.linearMap A' S) c x)
      (D : A →ₗ[k] A) he.neg g.toLinearMap) a
    refine h₁.trans (Eq.trans ?_ ((h₂.symm).trans (congrArg (algebraMap A' S) ?_)))
    · exact congrArg (fun ψ : A →ₗ[k] S => taylor (D : A →ₗ[k] A) (-e) ψ a) (LinearMap.ext hU)
    · have hlin : g.toLinearMap = taylor (D : A →ₗ[k] A) e f.toLinearMap := LinearMap.ext hg
      rw [hlin, taylor_taylor _ he he.neg, add_neg_cancel, taylor_zero]
      rfl
  obtain ⟨u, hu, huniq⟩ := hR U' hback
  refine ⟨u, fun b => ?_, fun v hv => huniq v fun b => ?_⟩
  · have hlin : (u.restrictScalars k).toLinearMap ∘ₗ F.toLinearMap =
        taylor (E : B →ₗ[k] B) (-e) U.toLinearMap :=
      LinearMap.ext fun b => (hu b).trans (hU'' b)
    rw [hcomp, hlin, taylor_taylor _ he.neg he, neg_add_cancel, taylor_zero]
    rfl
  · have hlin : U.toLinearMap = taylor (E : B →ₗ[k] B) e
        ((v.restrictScalars k).toLinearMap ∘ₗ F.toLinearMap) :=
      LinearMap.ext fun b => (hv b).symm.trans (hcomp v b)
    rw [hU'', hlin, taylor_taylor _ he he.neg, add_neg_cancel, taylor_zero]
    rfl

end DerivedGeometry.DeRhamLine
