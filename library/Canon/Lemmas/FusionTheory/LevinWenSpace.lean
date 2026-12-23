import Canon.FusionTheory.LevinWen.HilbertSpace
import Canon.Lemmas.FusionTheory.Vacuum
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# The Hilbert space of the Levin–Wen model as a tensor product

The Hilbert space of the Levin–Wen model is the tensor product of the local spaces of the edges and
of the vertices, with the product inner product.  For a theory without fusion multiplicities it is
the space with one qudit for each edge.

## Main results

* `FusionTheory.exists_tensor_equiv_levinWenSpace`: the tensor product of the local spaces.
* `FusionTheory.exists_qudit_equiv_levinWenSpace`: one qudit for each edge.
-/

open scoped TensorProduct

namespace FusionTheory

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*} [Fintype D] [DecidableEq D]
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] (T : FusionTheory M)
  (Γ : CombinatorialMapB D V E F)

/-- **The Hilbert space of the Levin–Wen model is the tensor product of the local spaces.**  The
tensor of a state at every site is the function whose value at a configuration is the product of
the values of these states, and inner products of such tensors are products of inner products. -/
theorem exists_tensor_equiv_levinWenSpace :
    ∃ Φ : (⨂[ℂ] x, EuclideanSpace ℂ (T.SiteBasis Γ x)) ≃ₗ[ℂ] T.LevinWenSpace Γ,
      (∀ f (c : (x : E ⊕ V) → T.SiteBasis Γ x),
        (Φ (PiTensorProduct.tprod ℂ f)).ofLp c = ∏ x, f x (c x)) ∧
      ∀ f g, inner ℂ (Φ (PiTensorProduct.tprod ℂ f)) (Φ (PiTensorProduct.tprod ℂ g)) =
        ∏ x, inner ℂ (f x) (g x) := by
  let b : ∀ x, Module.Basis (T.SiteBasis Γ x) ℂ (EuclideanSpace ℂ (T.SiteBasis Γ x)) := fun x =>
    (EuclideanSpace.basisFun _ ℂ).toBasis
  have h : ∀ f (c : (x : E ⊕ V) → T.SiteBasis Γ x),
      (Basis.piTensorProduct b).equivFun (PiTensorProduct.tprod ℂ f) c = ∏ x, f x (c x) :=
    fun f c => (Basis.piTensorProduct_repr_tprod_apply b f c).trans (Finset.prod_congr rfl
      fun x _ => by rw [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr])
  refine ⟨(Basis.piTensorProduct b).equivFun.trans (WithLp.linearEquiv 2 ℂ _).symm, h,
    fun f g => ?_⟩
  change inner ℂ (WithLp.toLp 2 ((Basis.piTensorProduct b).equivFun (PiTensorProduct.tprod ℂ f)) :
    EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x))
      (WithLp.toLp 2 ((Basis.piTensorProduct b).equivFun (PiTensorProduct.tprod ℂ g))) = _
  rw [funext (h f), funext (h g)]
  simp only [PiLp.inner_apply, RCLike.inner_apply, map_prod, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun x c => g x c * (starRingEnd ℂ) (f x c)).symm

/-- **Without fusion multiplicities the Hilbert space of the Levin–Wen model has one qudit for each
edge.**  For a direction `dir` of the edges a state of the model is a function of the labels of the
edges along this direction. -/
theorem exists_qudit_equiv_levinWenSpace (hT : ∀ a b c, Subsingleton (T.V a b c)) (dir : E → D)
    (hdir : ∀ e, Γ.edge (dir e) = e) :
    ∃ Φ : T.LevinWenSpace Γ ≃ₗᵢ[ℂ] EuclideanSpace ℂ (E → M),
      ∀ ψ (c : (x : E ⊕ V) → T.SiteBasis Γ x),
        Φ ψ (fun e => T.dartLabel Γ c (dir e)) = ψ.ofLp c := by
  have hlabel : ∀ (c : (x : E ⊕ V) → T.SiteBasis Γ x) (e : E),
      T.dartLabel Γ c (dir e) = (c (Sum.inl e)).1 ⟨dir e, hdir e⟩ := fun c e => by
    have key : ∀ {d e} (h : Γ.edge d = e), T.dartLabel Γ c d = (c (Sum.inl e)).1 ⟨d, h⟩ := by
      rintro d _ rfl
      rfl
    exact key (hdir e)
  have hbij : Function.Bijective
      fun (c : (x : E ⊕ V) → T.SiteBasis Γ x) e => T.dartLabel Γ c (dir e) := by
    constructor
    · intro c c' h
      funext x
      rcases x with e | v
      · have he : (c (Sum.inl e)).1 ⟨dir e, hdir e⟩ = (c' (Sum.inl e)).1 ⟨dir e, hdir e⟩ :=
          (hlabel c e).symm.trans ((congrFun h e).trans (hlabel c' e))
        refine Subtype.ext (funext fun ⟨d, hd⟩ => ?_)
        rcases (Γ.edge_eq_iff (dir e) d).1 ((hdir e).trans hd.symm) with rfl | rfl
        · exact he
        · exact ((c (Sum.inl e)).2 ⟨dir e, hdir e⟩).trans ((congrArg T.dual he).trans
            ((c' (Sum.inl e)).2 ⟨dir e, hdir e⟩).symm)
      · have : IsEmpty {x : Σ a b c, T.V a b c // 1 < Fintype.card (T.V x.1 x.2.1 x.2.2.1)} :=
          ⟨fun x => x.2.not_ge (Fintype.card_le_one_iff_subsingleton.2 (hT _ _ _))⟩
        exact Subsingleton.elim (α := Option _) _ _
    · intro l
      refine ⟨fun x => match x with
        | Sum.inl e => ⟨fun d => if d.1 = dir e then l e else T.dual (l e), fun d => ?_⟩
        | Sum.inr _ => none, funext fun e => ?_⟩
      · rcases (Γ.edge_eq_iff (dir e) d.1).1 ((hdir e).trans d.2.symm) with h | h
        · simp only [h, if_true]
          rw [if_neg (Γ.flip_ne _)]
        · simp only [h, Γ.flip_flip, if_true]
          rw [if_neg (Γ.flip_ne _), T.dual_dual]
      · exact (hlabel _ e).trans (if_pos rfl)
  exact ⟨LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.ofBijective _ hbij), fun ψ c =>
    congrArg ψ.ofLp ((Equiv.ofBijective _ hbij).symm_apply_apply c)⟩

end FusionTheory
