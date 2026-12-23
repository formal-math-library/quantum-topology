/-
Twisting a homotopy quantum field theory by an involution.
-/
import Canon.AlgebraicTopology.HQFT.Basic

/-!
# The twist of a theory by an involution

An involution of a homotopy quantum field theory splits its modules into an even and an odd part.
When two is invertible, the identifications of the modules of disjoint unions can be changed by the
sign `-1` on products of two odd vectors: this gives another theory, with the same modules and the
same homomorphisms.

## Main definitions

* `HQFT.Model.oddSign s t`: the sign on a tensor product.
* `HQFT.Model.signTwist H σ hσ`: the twist of `H` by the involution `σ`.
-/

open scoped TensorProduct

noncomputable section

namespace HQFT.Model

universe u v w

variable {K : Type w} [CommRing K] [Invertible (2 : K)]

section Sign

variable {A B C A' B' : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [AddCommGroup C] [Module K C] [AddCommGroup A'] [Module K A'] [AddCommGroup B'] [Module K B']

/-- For involutions `s` and `t` the map of the tensor product that is `-1` on products of two odd
vectors, and the identity on products with an even vector. -/
def oddSign (s : A →ₗ[K] A) (t : B →ₗ[K] B) : A ⊗[K] B →ₗ[K] A ⊗[K] B :=
  ⅟(2 : K) • (LinearMap.id + TensorProduct.map s LinearMap.id + TensorProduct.map LinearMap.id t -
    TensorProduct.map s t)

/-- The sign of a product. -/
theorem oddSign_tmul (s : A →ₗ[K] A) (t : B →ₗ[K] B) (a : A) (b : B) :
    oddSign s t (a ⊗ₜ b) = ⅟(2 : K) • (a ⊗ₜ b + s a ⊗ₜ b + a ⊗ₜ t b - s a ⊗ₜ t b) := rfl

/-- The sign is natural for maps that respect the involutions. -/
theorem map_comp_oddSign {s : A →ₗ[K] A} {t : B →ₗ[K] B} {s' : A' →ₗ[K] A'} {t' : B' →ₗ[K] B'}
    {f : A →ₗ[K] A'} {g : B →ₗ[K] B'} (hf : f ∘ₗ s = s' ∘ₗ f) (hg : g ∘ₗ t = t' ∘ₗ g) :
    TensorProduct.map f g ∘ₗ oddSign s t = oddSign s' t' ∘ₗ TensorProduct.map f g := by
  refine TensorProduct.ext' fun a b => ?_
  have ha : f (s a) = s' (f a) := LinearMap.congr_fun hf a
  have hb : g (t b) = t' (g b) := LinearMap.congr_fun hg b
  simp only [LinearMap.comp_apply, oddSign_tmul, map_smul, map_sub, map_add, TensorProduct.map_tmul,
    ha, hb]

/-- The sign does not depend on the order of the factors. -/
theorem comm_comp_oddSign (s : A →ₗ[K] A) (t : B →ₗ[K] B) :
    (TensorProduct.comm K A B).toLinearMap ∘ₗ oddSign s t =
      oddSign t s ∘ₗ (TensorProduct.comm K A B).toLinearMap := by
  refine TensorProduct.ext' fun a b => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, oddSign_tmul, map_smul, map_sub, map_add,
    TensorProduct.comm_tmul]
  congr 2
  abel

/-- The sign is trivial when one of the involutions is. -/
theorem oddSign_id_right (s : A →ₗ[K] A) : oddSign s (LinearMap.id : B →ₗ[K] B) = LinearMap.id := by
  refine TensorProduct.ext' fun a b => ?_
  rw [oddSign_tmul, LinearMap.id_apply, LinearMap.id_apply]
  rw [show a ⊗ₜ[K] b + s a ⊗ₜ b + a ⊗ₜ b - s a ⊗ₜ b = (2 : K) • a ⊗ₜ[K] b by
    rw [two_smul]; abel, smul_smul, invOf_mul_self, one_smul]

/-- The sign is trivial when one of the involutions is. -/
theorem oddSign_id_left (t : B →ₗ[K] B) : oddSign (LinearMap.id : A →ₗ[K] A) t = LinearMap.id := by
  refine TensorProduct.ext' fun a b => ?_
  rw [oddSign_tmul, LinearMap.id_apply, LinearMap.id_apply]
  rw [show a ⊗ₜ[K] b + a ⊗ₜ b + a ⊗ₜ t b - a ⊗ₜ t b = (2 : K) • a ⊗ₜ[K] b by
    rw [two_smul]; abel, smul_smul, invOf_mul_self, one_smul]

/-- The sign is its own inverse. -/
theorem oddSign_oddSign {s : A →ₗ[K] A} {t : B →ₗ[K] B} (hs : ∀ a, s (s a) = a)
    (ht : ∀ b, t (t b) = b) (v : A ⊗[K] B) : oddSign s t (oddSign s t v) = v := by
  suffices h : oddSign s t ∘ₗ oddSign s t = LinearMap.id from LinearMap.congr_fun h v
  refine TensorProduct.ext' fun a b => ?_
  have h4 : (⅟(2 : K) * ⅟(2 : K)) * 4 = 1 := by
    linear_combination (⅟(2 : K) * 2 + 1) * invOf_mul_self (2 : K)
  simp only [LinearMap.comp_apply, oddSign_tmul, map_smul, map_sub, map_add, hs, ht, smul_smul,
    ← smul_add, ← smul_sub, LinearMap.id_apply]
  rw [show (a ⊗ₜ[K] b + s a ⊗ₜ b + a ⊗ₜ t b - s a ⊗ₜ t b +
      (s a ⊗ₜ b + a ⊗ₜ b + s a ⊗ₜ t b - a ⊗ₜ t b) +
      (a ⊗ₜ t b + s a ⊗ₜ t b + a ⊗ₜ b - s a ⊗ₜ b) -
      (s a ⊗ₜ t b + a ⊗ₜ t b + s a ⊗ₜ b - a ⊗ₜ b)) = (4 : K) • a ⊗ₜ[K] b by
    module, smul_smul, h4, one_smul]

/-- The signs of a triple product do not depend on the bracketing. -/
theorem assoc_comp_oddSign {s : A →ₗ[K] A} {t : B →ₗ[K] B} {r : C →ₗ[K] C}
    (hs : ∀ a, s (s a) = a) (ht : ∀ b, t (t b) = b) (hr : ∀ c, r (r c) = c) :
    (TensorProduct.assoc K A B C).toLinearMap ∘ₗ
        TensorProduct.map (oddSign s t) LinearMap.id ∘ₗ oddSign (TensorProduct.map s t) r =
      TensorProduct.map LinearMap.id (oddSign t r) ∘ₗ oddSign s (TensorProduct.map t r) ∘ₗ
        (TensorProduct.assoc K A B C).toLinearMap := by
  refine TensorProduct.ext_threefold fun a b c => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, oddSign_tmul, map_smul, map_sub, map_add,
    TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.assoc_tmul, hs, ht, hr,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.add_tmul,
    TensorProduct.sub_tmul, TensorProduct.tmul_add, TensorProduct.tmul_sub]
  module

end Sign

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ} (H : HQFT.{u} X x n K)
  (σ : HQFT.Hom H H) (hσ : ∀ M v, σ.app M (σ.app M v) = v)

/-- The identification of the module of a disjoint union with the tensor product, with the sign
`-1` on products of two odd vectors. -/
def twistedTensorIso {M N L : XManifold.{u} X x n} (D : M.DisjointUnion N L) :
    H.space L ≃ₗ[K] H.space M ⊗[K] H.space N :=
  (H.tensorIso D).trans (LinearEquiv.ofInvolutive (oddSign (σ.app M) (σ.app N))
    (oddSign_oddSign (hσ M) (hσ N)))

/-- The twisted identification is the given one followed by the sign. -/
theorem twistedTensorIso_toLinearMap {M N L : XManifold.{u} X x n} (D : M.DisjointUnion N L) :
    (twistedTensorIso H σ hσ D).toLinearMap =
      oddSign (σ.app M) (σ.app N) ∘ₗ (H.tensorIso D).toLinearMap := rfl

/-- The twisted identification is the given one followed by the sign. -/
theorem twistedTensorIso_apply {M N L : XManifold.{u} X x n} (D : M.DisjointUnion N L)
    (v : H.space L) :
    twistedTensorIso H σ hσ D v = oddSign (σ.app M) (σ.app N) (H.tensorIso D v) := rfl

omit [Invertible (2 : K)] in
/-- An endomorphism of a theory is the identity on the module of an empty manifold. -/
theorem app_eq_id_of_isEmpty (M : XManifold.{u} X x n) (h : IsEmpty M.M) :
    σ.app M = LinearMap.id :=
  LinearMap.ext fun v => (H.unitIso M h).injective (LinearMap.congr_fun (σ.app_unit M h) v)

/-- The **twist** of a homotopy quantum field theory by an involution `σ`: the same modules and
homomorphisms, with the sign `-1` on products of two odd vectors in the identifications of the
modules of disjoint unions. -/
def signTwist : HQFT.{u} X x n K where
  space := H.space
  act := H.act
  τ := H.τ
  projective := H.projective
  finite := H.finite
  act_comp := H.act_comp
  act_isotopic := H.act_isotopic
  tensorIso D := twistedTensorIso H σ hσ D
  tensorIso_natural {M N L M' N' L'} D D' f g h hi hj := by
    rw [twistedTensorIso_toLinearMap, twistedTensorIso_toLinearMap, LinearMap.comp_assoc,
      H.tensorIso_natural D D' f g h hi hj, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
      map_comp_oddSign (σ.app_act f).symm (σ.app_act g).symm]
  tensorIso_swap D D' hi hj := by
    rw [twistedTensorIso_toLinearMap, twistedTensorIso_toLinearMap, H.tensorIso_swap D D' hi hj,
      ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, comm_comp_oddSign]
  tensorIso_assoc {M N P MN NP L} D₁ D₂ E₁ E₂ h₁ h₂ h₃ := by
    have h := H.tensorIso_assoc D₁ D₂ E₁ E₂ h₁ h₂ h₃
    have hl := map_comp_oddSign (g := LinearMap.id) (t := σ.app P) (t' := σ.app P)
      (σ.app_tensor D₁) rfl
    have hr := map_comp_oddSign (f := LinearMap.id) (s := σ.app M) (s' := σ.app M) rfl
      (σ.app_tensor E₁)
    have el : TensorProduct.map (twistedTensorIso H σ hσ D₁).toLinearMap LinearMap.id =
        TensorProduct.map (oddSign (σ.app M) (σ.app N)) (LinearMap.id (M := H.space P)) ∘ₗ
          TensorProduct.map (H.tensorIso D₁).toLinearMap LinearMap.id :=
      TensorProduct.ext' fun _ _ => rfl
    have er : TensorProduct.map LinearMap.id (twistedTensorIso H σ hσ E₁).toLinearMap =
        TensorProduct.map (LinearMap.id (M := H.space M)) (oddSign (σ.app N) (σ.app P)) ∘ₗ
          TensorProduct.map LinearMap.id (H.tensorIso E₁).toLinearMap :=
      TensorProduct.ext' fun _ _ => rfl
    have key := assoc_comp_oddSign (hσ M) (hσ N) (hσ P)
    rw [el, er]
    refine LinearMap.ext fun v => ?_
    have h1 := LinearMap.congr_fun hl (H.tensorIso D₂ v)
    have h2 := LinearMap.congr_fun key
      (TensorProduct.map (H.tensorIso D₁).toLinearMap LinearMap.id (H.tensorIso D₂ v))
    have h3 := LinearMap.congr_fun h v
    have h4 := LinearMap.congr_fun hr (H.tensorIso E₂ v)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1 h2 h3 h4 ⊢
    rw [twistedTensorIso_apply, twistedTensorIso_apply, h1, h4, h2, h3]
  unitIso := H.unitIso
  tensorIso_unit_right D hN e he := by
    rw [twistedTensorIso_toLinearMap, app_eq_id_of_isEmpty H σ _ hN, oddSign_id_right]
    exact H.tensorIso_unit_right D hN e he
  tensorIso_unit_left D hM e he := by
    rw [twistedTensorIso_toLinearMap, app_eq_id_of_isEmpty H σ _ hM, oddSign_id_left]
    exact H.tensorIso_unit_left D hM e he
  τ_natural := H.τ_natural
  τ_disjointUnion {W₁ W₂ W} D := by
    rw [twistedTensorIso_toLinearMap, twistedTensorIso_toLinearMap, LinearMap.comp_assoc,
      H.τ_disjointUnion D, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
      map_comp_oddSign (σ.app_τ W₁).symm (σ.app_τ W₂).symm]
  τ_gluing := H.τ_gluing
  τ_cylinder := H.τ_cylinder
  τ_homotopy := H.τ_homotopy

end HQFT.Model

end
