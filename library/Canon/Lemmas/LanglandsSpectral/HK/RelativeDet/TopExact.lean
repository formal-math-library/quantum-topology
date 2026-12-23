import Canon.Lemmas.LanglandsStatement.RankedDeterminant
import Canon.Lemmas.LanglandsSpectral.HK.RelativeDet.TopPower
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Top exterior powers along a surjection

For a surjection `q` of finite projective modules of constant ranks `n + m` and `n`, wedging with
`m` vectors of the kernel carries the `n`th exterior power to the top one; it only sees the image
under `q`, its values span and it is nondegenerate.

## Main results

* `LanglandsSpectral.wedgeRight_eq_of_map_eq`, `LanglandsSpectral.span_wedgeRight`,
  `LanglandsSpectral.map_eq_zero_of_wedgeRight_eq_zero`.
-/

noncomputable section

universe u

open scoped ExteriorAlgebra
open exteriorPower LanglandsStatement.RankedDet

namespace LanglandsSpectral

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M] {n m : ℕ}

/-- A product of vectors wedged with vectors is the product of all of them. -/
theorem wedgeRight_ιMulti (a : Fin n → M) (w : Fin m → M) :
    wedgeRight n w (ιMulti R n a) = ιMulti R (n + m) (Fin.append a w) := by
  refine Subtype.ext ?_
  have h : (fun i => ExteriorAlgebra.ι R (Fin.append a w i)) =
      Fin.append (fun i => ExteriorAlgebra.ι R (a i)) (fun i => ExteriorAlgebra.ι R (w i)) :=
    funext (Fin.addCases (fun i => by simp) (fun i => by simp))
  simp [wedgeRight, ExteriorAlgebra.ιMulti_apply, h, List.ofFn_fin_append]

/-- Maps of exterior powers respect wedging with vectors. -/
theorem map_wedgeRight {M' : Type u} [AddCommGroup M'] [Module R M'] (f : M →ₗ[R] M')
    (w : Fin m → M) (x : ⋀[R]^n M) :
    exteriorPower.map (n + m) f (wedgeRight n w x) =
      wedgeRight n (f ∘ w) (exteriorPower.map n f x) := by
  have h : (exteriorPower.map (n + m) f).comp (wedgeRight n w) =
      (wedgeRight n (f ∘ w)).comp (exteriorPower.map n f) := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun a => ?_)
    have hc : f ∘ Fin.append a w = Fin.append (f ∘ a) (f ∘ w) :=
      funext (Fin.addCases (fun i => by simp) (fun i => by simp))
    simp [wedgeRight_ιMulti, hc]
  exact LinearMap.congr_fun h x

/-- Wedging with vectors is linear in their product. -/
theorem sum_smul_wedgeRight {ι : Type*} [Fintype ι] (c : ι → R) (u : ι → Fin m → M)
    (w : Fin m → M) (h : ∑ i, c i • ιMulti R m (u i) = ιMulti R m w) (x : ⋀[R]^n M) :
    ∑ i, c i • wedgeRight n (u i) x = wedgeRight n w x := by
  refine Subtype.ext ?_
  simp only [Submodule.coe_sum, SetLike.val_smul]
  change ∑ i, c i • ((x : ExteriorAlgebra R M) * (ιMulti R m (u i) : ExteriorAlgebra R M)) =
    (x : ExteriorAlgebra R M) * (ιMulti R m w : ExteriorAlgebra R M)
  rw [← h, Submodule.coe_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [SetLike.val_smul, mul_smul_comm]

variable {M'' : Type u} [AddCommGroup M''] [Module R M''] {q : M →ₗ[R] M''}

/-- The kernel of a surjection of finite projective modules of ranks `n + m` and `n` is finite
projective of rank `m`. -/
theorem kerRank [Module.Finite R M] [Module.Projective R M] [Module.Finite R M'']
    [Module.Projective R M''] (hq : Function.Surjective q)
    (hM : ∀ p, Module.rankAtStalk (R := R) M p = n + m)
    (hM'' : ∀ p, Module.rankAtStalk (R := R) M'' p = n) :
    (Module.Finite R (LinearMap.ker q) ∧ Module.Projective R (LinearMap.ker q)) ∧
      ∀ p, Module.rankAtStalk (R := R) (LinearMap.ker q) p = m := by
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property q LinearMap.id hq
  have hσ' : ∀ y, q (σ y) = y := LinearMap.congr_fun hσ
  let r : M →ₗ[R] LinearMap.ker q :=
    (LinearMap.id - σ ∘ₗ q).codRestrict _ fun x => by simp [hσ']
  have hr : ∀ y : LinearMap.ker q, r y = y := fun y => Subtype.ext (by
    have := LinearMap.mem_ker.1 y.2
    simp [r, this])
  have h₁ : Module.Finite R (LinearMap.ker q) := Module.Finite.of_surjective r fun y => ⟨y, hr y⟩
  have h₂ : Module.Projective R (LinearMap.ker q) :=
    Module.Projective.of_split (LinearMap.ker q).subtype r (LinearMap.ext hr)
  let e : M ≃ₗ[R] LinearMap.ker q × M'' :=
    LinearEquiv.ofLinearMap (r.prod q) ((LinearMap.ker q).subtype.coprod σ)
      (by
        ext y <;> simp [r, hσ'])
      (LinearMap.ext fun x => by simp [r])
  refine ⟨⟨h₁, h₂⟩, fun p => ?_⟩
  have := hM p
  rw [Module.rankAtStalk_eq_of_equiv e, Module.rankAtStalk_prod] at this
  have h₃ := hM'' p
  simp only [Pi.add_apply] at this
  omega

/-- The forms of a product of forms on the target and of forms on the kernel, on a vector wedged
with vectors of the kernel. -/
theorem pairingDual_append_wedgeRight (r : M →ₗ[R] LinearMap.ker q)
    (φ : Fin n → Module.Dual R M'') (ψ : Fin m → Module.Dual R (LinearMap.ker q))
    (x : ⋀[R]^n M) (w : Fin m → LinearMap.ker q) :
    pairingDual R M (n + m) (ιMulti R (n + m)
        (Fin.append (fun j => φ j ∘ₗ q) fun j => ψ j ∘ₗ r)) (wedgeRight n (fun i => (w i : M)) x) =
      pairingDual R M'' n (ιMulti R n φ) (exteriorPower.map n q x) *
        (Matrix.of fun i j => ψ j (r (w i))).det := by
  induction (ιMulti_span R n M).ge (Submodule.mem_top (x := x)) using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    rw [wedgeRight_ιMulti, map_apply_ιMulti, pairingDual_ιMulti_ιMulti, pairingDual_ιMulti_ιMulti,
      ← Matrix.det_fromBlocks_zero₂₁ _ (Matrix.of fun i j => ψ j (r (a i))),
      ← Matrix.det_submatrix_equiv_self finSumFinEquiv]
    refine congrArg Matrix.det (Matrix.ext ?_)
    rintro (i | i) (j | j) <;> simp
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy, add_mul]
  | smul c x _ hx => simp only [map_smul, smul_eq_mul, hx, mul_assoc]

variable [Module.Finite R M] [Module.Projective R M] [Module.Finite R M''] [Module.Projective R M'']

omit [Module.Finite R M''] [Module.Projective R M''] in
/-- A frame of the top exterior power adapted to a surjection. -/
theorem sum_splitFrame_smul (hM : ∀ p, Module.rankAtStalk (R := R) M p = n + m) {a b : ℕ}
    {σ : M'' →ₗ[R] M} (hσ : ∀ y, q (σ y) = y) {r : M →ₗ[R] LinearMap.ker q}
    (hr : ∀ y : LinearMap.ker q, r y = y) (v : Fin a → Fin n → M'')
    (φ : Fin a → Fin n → Module.Dual R M'')
    (hvφ : ∑ s, pairingDual R M'' n (ιMulti R n (φ s)) (ιMulti R n (v s)) = 1)
    (u : Fin b → Fin m → LinearMap.ker q) (ψ : Fin b → Fin m → Module.Dual R (LinearMap.ker q))
    (huψ : ∑ t, pairingDual R (LinearMap.ker q) m (ιMulti R m (ψ t)) (ιMulti R m (u t)) = 1)
    (y : ⋀[R]^(n + m) M) :
    ∑ i : Fin a × Fin b, pairingDual R M (n + m) (ιMulti R (n + m)
        (Fin.append (fun j => φ i.1 j ∘ₗ q) fun j => ψ i.2 j ∘ₗ r)) y •
      wedgeRight n (fun k => (u i.2 k : M)) (exteriorPower.map n σ (ιMulti R n (v i.1))) = y := by
  have hz : ∀ i : Fin a × Fin b,
      wedgeRight n (fun k => (u i.2 k : M)) (exteriorPower.map n σ (ιMulti R n (v i.1))) =
        ιMulti R (n + m) (Fin.append (σ ∘ v i.1) fun k => (u i.2 k : M)) := fun i => by
    rw [map_apply_ιMulti, wedgeRight_ιMulti]
  simp only [hz]
  refine sum_pairingDual_smul hM _ _ ?_ y
  calc _ = ∑ i : Fin a × Fin b,
        pairingDual R M'' n (ιMulti R n (φ i.1)) (ιMulti R n (v i.1)) *
          pairingDual R (LinearMap.ker q) m (ιMulti R m (ψ i.2)) (ιMulti R m (u i.2)) :=
      Finset.sum_congr rfl fun i _ => by
        rw [← hz, pairingDual_append_wedgeRight]
        simp only [map_apply_ιMulti, pairingDual_ιMulti_ιMulti, Function.comp_apply, hσ, hr]
    _ = (∑ s, pairingDual R M'' n (ιMulti R n (φ s)) (ιMulti R n (v s))) *
          ∑ t, pairingDual R (LinearMap.ker q) m (ιMulti R m (ψ t)) (ιMulti R m (u t)) := by
      rw [Finset.sum_mul_sum]
      exact Fintype.sum_prod_type _
    _ = 1 := by rw [hvφ, huψ, one_mul]

variable (hq : Function.Surjective q) (hM : ∀ p, Module.rankAtStalk (R := R) M p = n + m)
  (hM'' : ∀ p, Module.rankAtStalk (R := R) M'' p = n)

include hq hM hM'' in
/-- Wedging with vectors of the kernel only sees the image under the surjection. -/
theorem wedgeRight_eq_of_map_eq {x x' : ⋀[R]^n M}
    (h : exteriorPower.map n q x = exteriorPower.map n q x') {w : Fin m → M}
    (hw : ∀ i, q (w i) = 0) : wedgeRight n w x = wedgeRight n w x' := by
  obtain ⟨⟨_, _⟩, hP⟩ := kerRank hq hM hM''
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property q LinearMap.id hq
  let r : M →ₗ[R] LinearMap.ker q := (LinearMap.id - σ ∘ₗ q).codRestrict _ fun x => by
    simp [show ∀ y, q (σ y) = y from LinearMap.congr_fun hσ]
  have hr : ∀ y : LinearMap.ker q, r y = y := fun y => Subtype.ext (by
    simp [r, LinearMap.mem_ker.1 y.2])
  obtain ⟨a, v, φ, hvφ⟩ := exists_topFrame hM''
  obtain ⟨b, u, ψ, huψ⟩ := exists_topFrame hP
  let w' : Fin m → LinearMap.ker q := fun i => ⟨w i, hw i⟩
  rw [← sum_splitFrame_smul hM (LinearMap.congr_fun hσ) hr v φ hvφ u ψ huψ (wedgeRight n w x),
    ← sum_splitFrame_smul hM (LinearMap.congr_fun hσ) hr v φ hvφ u ψ huψ (wedgeRight n w x')]
  refine Finset.sum_congr rfl fun i _ => congrArg (· • _) ?_
  exact (pairingDual_append_wedgeRight r (φ i.1) (ψ i.2) x w').trans
    ((congrArg (fun z => pairingDual R M'' n (ιMulti R n (φ i.1)) z * _) h).trans
      (pairingDual_append_wedgeRight r (φ i.1) (ψ i.2) x' w').symm)

include hq hM hM'' in
/-- The products with vectors of the kernel span the top exterior power. -/
theorem span_wedgeRight :
    Submodule.span R (Set.range fun p : ⋀[R]^n M × (Fin m → LinearMap.ker q) =>
      wedgeRight n (fun i => (p.2 i : M)) p.1) = ⊤ := by
  obtain ⟨⟨_, _⟩, hP⟩ := kerRank hq hM hM''
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property q LinearMap.id hq
  let r : M →ₗ[R] LinearMap.ker q := (LinearMap.id - σ ∘ₗ q).codRestrict _ fun x => by
    simp [show ∀ y, q (σ y) = y from LinearMap.congr_fun hσ]
  have hr : ∀ y : LinearMap.ker q, r y = y := fun y => Subtype.ext (by
    simp [r, LinearMap.mem_ker.1 y.2])
  obtain ⟨a, v, φ, hvφ⟩ := exists_topFrame hM''
  obtain ⟨b, u, ψ, huψ⟩ := exists_topFrame hP
  refine eq_top_iff.2 fun y _ => ?_
  rw [← sum_splitFrame_smul hM (LinearMap.congr_fun hσ) hr v φ hvφ u ψ huψ y]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨(exteriorPower.map n σ (ιMulti R n (v i.1)), u i.2), rfl⟩)

include hq hM hM'' in
/-- Wedging with a spanning set of the kernel is nondegenerate. -/
theorem map_eq_zero_of_wedgeRight_eq_zero {x : ⋀[R]^n M} {S : Set (LinearMap.ker q)}
    (hS : Submodule.span R S = ⊤)
    (h : ∀ w : Fin m → LinearMap.ker q, (∀ i, w i ∈ S) → wedgeRight n (fun i => (w i : M)) x = 0) :
    exteriorPower.map n q x = 0 := by
  obtain ⟨⟨_, _⟩, hP⟩ := kerRank hq hM hM''
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property q LinearMap.id hq
  let r : M →ₗ[R] LinearMap.ker q := (LinearMap.id - σ ∘ₗ q).codRestrict _ fun x => by
    simp [show ∀ y, q (σ y) = y from LinearMap.congr_fun hσ]
  have hr : ∀ y : LinearMap.ker q, r y = y := fun y => Subtype.ext (by
    simp [r, LinearMap.mem_ker.1 y.2])
  obtain ⟨a, v, φ, hvφ⟩ := exists_topFrame hM''
  obtain ⟨b, u, ψ, huψ⟩ := exists_topFrame hP
  rw [← sum_pairingDual_smul hM'' v φ hvφ (exteriorPower.map n q x)]
  refine Finset.sum_eq_zero fun s _ => ?_
  suffices hf : ∀ (t : Fin b), pairingDual R M'' n (ιMulti R n (φ s)) (exteriorPower.map n q x) •
      pairingDual R (LinearMap.ker q) m (ιMulti R m (ψ t)) = 0 by
    have := Finset.sum_congr rfl fun t (_ : t ∈ Finset.univ) =>
      LinearMap.congr_fun (hf t) (ιMulti R m (u t))
    simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
      Finset.sum_const_zero] at this
    rw [← Finset.mul_sum, huψ, mul_one] at this
    rw [this, zero_smul]
  intro t
  refine LinearMap.ext_on (ιMulti_span_of_span R m (LinearMap.ker q) hS) ?_
  rintro _ ⟨w, hw, rfl⟩
  rw [LinearMap.smul_apply, pairingDual_ιMulti_ιMulti, LinearMap.zero_apply, smul_eq_mul]
  have := congrArg (pairingDual R M (n + m) (ιMulti R (n + m)
    (Fin.append (fun j => φ s j ∘ₗ q) fun j => ψ t j ∘ₗ r))) (h w fun i => hw ⟨i, rfl⟩)
  rw [pairingDual_append_wedgeRight, map_zero] at this
  simpa only [hr] using this

end LanglandsSpectral
