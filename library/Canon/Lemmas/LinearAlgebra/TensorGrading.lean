/-
The grading of a tensor product of two graded modules.
-/
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# The grading of a tensor product of graded modules

Let `M` and `N` be modules over a commutative ring `k`, each with a family of submodules indexed
by an additive group `Λ`.  The piece of degree `x` of `M ⊗ N` is spanned by the pure tensors
`v ⊗ w` with `v` of degree `a`, `w` of degree `b` and `a + b = x`.

## Main definitions

* `Submodule.tensorGrading P Q`: the family of submodules of `M ⊗ N` made from the families
  `P` of `M` and `Q` of `N`.

## Main results

* `Submodule.iSup_tensorGrading`, `Submodule.iSupIndep_tensorGrading`: if `M` is the direct sum
  of the `P a` and `N` is the direct sum of the `Q b`, then `M ⊗ N` is the direct sum of the
  pieces `tensorGrading P Q x`.
* `Submodule.map_mem_tensorGrading`, `Submodule.comm_mem_tensorGrading`,
  `Submodule.assoc_mem_tensorGrading`, `Submodule.lid_mem_of_mem_tensorGrading`,
  `Submodule.rid_mem_of_mem_tensorGrading` and their inverses: tensor products of graded maps
  and the commutativity, associativity and unit isomorphisms preserve the degree.
-/

open TensorProduct

namespace Submodule

variable {k : Type*} [CommRing k] {Λ : Type*} [AddCommGroup Λ]
variable {M N L M' N' : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
  [AddCommGroup L] [Module k L] [AddCommGroup M'] [Module k M'] [AddCommGroup N'] [Module k N']

/-- The piece of degree `x` of the tensor product of two graded modules: the span of the pure
tensors `v ⊗ w` with `v` of degree `a`, `w` of degree `b` and `a + b = x`. -/
def tensorGrading (P : Λ → Submodule k M) (Q : Λ → Submodule k N) (x : Λ) :
    Submodule k (M ⊗[k] N) :=
  span k {t | ∃ a b, a + b = x ∧ ∃ v ∈ P a, ∃ w ∈ Q b, v ⊗ₜ[k] w = t}

/-- The tensor product of a vector of degree `a` and a vector of degree `b` has degree
`a + b`. -/
theorem tmul_mem_tensorGrading {P : Λ → Submodule k M} {Q : Λ → Submodule k N} {a b : Λ}
    {v : M} {w : N} (hv : v ∈ P a) (hw : w ∈ Q b) : v ⊗ₜ[k] w ∈ tensorGrading P Q (a + b) :=
  subset_span ⟨a, b, rfl, v, hv, w, hw, rfl⟩

/-- A property of the elements of degree `x` of a tensor product holds as soon as it holds for
the pure tensors of degree `x` and is stable under linear combinations. -/
theorem tensorGrading_induction {P : Λ → Submodule k M} {Q : Λ → Submodule k N} {x : Λ}
    {p : M ⊗[k] N → Prop} (h0 : p 0)
    (htmul : ∀ a b, a + b = x → ∀ v ∈ P a, ∀ w ∈ Q b, p (v ⊗ₜ[k] w))
    (hadd : ∀ s t, p s → p t → p (s + t)) (hsmul : ∀ (c : k) t, p t → p (c • t))
    {t : M ⊗[k] N} (ht : t ∈ tensorGrading P Q x) : p t := by
  induction ht using span_induction with
  | mem t ht =>
    obtain ⟨a, b, hab, v, hv, w, hw, rfl⟩ := ht
    exact htmul a b hab v hv w hw
  | zero => exact h0
  | add s t _ _ hs ht => exact hadd s t hs ht
  | smul c t _ ht => exact hsmul c t ht

/-- The pieces of the tensor product of two graded modules span it, when the pieces of each
factor span it. -/
theorem iSup_tensorGrading {P : Λ → Submodule k M} {Q : Λ → Submodule k N}
    (hP : ⨆ a, P a = ⊤) (hQ : ⨆ b, Q b = ⊤) : ⨆ x, tensorGrading P Q x = ⊤ := by
  suffices h : ∀ t : M ⊗[k] N, t ∈ ⨆ x, tensorGrading P Q x from eq_top_iff.mpr fun t _ => h t
  intro t
  induction t using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul v w =>
    have hv : v ∈ ⨆ a, P a := hP ▸ mem_top
    have hw : w ∈ ⨆ b, Q b := hQ ▸ mem_top
    induction hv using iSup_induction' with
    | mem a v hv =>
      induction hw using iSup_induction' with
      | mem b w hw => exact mem_iSup_of_mem (a + b) (tmul_mem_tensorGrading hv hw)
      | zero => rw [tmul_zero]; exact zero_mem _
      | add w w' _ _ h h' => rw [tmul_add]; exact add_mem h h'
    | zero => rw [zero_tmul]; exact zero_mem _
    | add v v' _ _ h h' => rw [add_tmul]; exact add_mem h h'
  | add s t hs ht => exact add_mem hs ht

open DirectSum in
/-- The pieces of the tensor product of two graded modules are independent, when each factor is
the direct sum of its pieces. -/
theorem iSupIndep_tensorGrading [DecidableEq Λ] {P : Λ → Submodule k M}
    {Q : Λ → Submodule k N} (hP : DirectSum.IsInternal P) (hQ : DirectSum.IsInternal Q) :
    iSupIndep (tensorGrading P Q) := by
  let eM : (⨁ a, P a) ≃ₗ[k] M := LinearEquiv.ofBijective (DirectSum.coeLinearMap P) hP
  let eN : (⨁ b, Q b) ≃ₗ[k] N := LinearEquiv.ofBijective (DirectSum.coeLinearMap Q) hQ
  let Φ : M ⊗[k] N ≃ₗ[k] ⨁ p : Λ × Λ, P p.1 ⊗[k] Q p.2 :=
    (TensorProduct.congr eM.symm eN.symm).trans
      (TensorProduct.directSum k k (fun a => P a) (fun b => Q b))
  let S : Λ → Submodule k (⨁ p : Λ × Λ, P p.1 ⊗[k] Q p.2) := fun x =>
    ⨅ (p : Λ × Λ) (_ : p.1 + p.2 ≠ x),
      LinearMap.ker (DirectSum.component k (Λ × Λ) (fun p => P p.1 ⊗[k] Q p.2) p)
  have hΦ : ∀ x, tensorGrading P Q x ≤ (S x).comap Φ.toLinearMap := by
    intro x
    refine span_le.mpr ?_
    rintro _ ⟨a, b, rfl, v, hv, w, hw, rfl⟩
    have e1 : eM.symm v = DirectSum.lof k Λ (fun a => P a) a ⟨v, hv⟩ := by
      rw [LinearEquiv.symm_apply_eq]
      exact (DirectSum.coeLinearMap_of P a ⟨v, hv⟩).symm
    have e2 : eN.symm w = DirectSum.lof k Λ (fun b => Q b) b ⟨w, hw⟩ := by
      rw [LinearEquiv.symm_apply_eq]
      exact (DirectSum.coeLinearMap_of Q b ⟨w, hw⟩).symm
    have e3 : Φ (v ⊗ₜ[k] w) = DirectSum.lof k (Λ × Λ) (fun p => P p.1 ⊗[k] Q p.2) (a, b)
        ((⟨v, hv⟩ : P a) ⊗ₜ[k] (⟨w, hw⟩ : Q b)) := by
      change TensorProduct.directSum k k (fun a => P a) (fun b => Q b)
        (eM.symm v ⊗ₜ[k] eN.symm w) = _
      rw [e1, e2, TensorProduct.directSum_lof_tmul_lof]
    change Φ (v ⊗ₜ[k] w) ∈ S (a + b)
    rw [e3]
    refine (mem_iInf _).mpr fun p => (mem_iInf _).mpr fun hp => ?_
    rw [LinearMap.mem_ker]
    have hne : (a, b) ≠ p := fun h => hp (by rw [← h])
    exact (DirectSum.component.of k p (a, b) _).trans (dif_neg hne)
  rw [iSupIndep_def]
  intro x
  rw [disjoint_def]
  intro t ht ht'
  have h1 : Φ t ∈ S x := hΦ x ht
  have h2 : Φ t ∈ ⨆ (y : Λ) (_ : y ≠ x), S y := by
    have hle : (⨆ (y : Λ) (_ : y ≠ x), tensorGrading P Q y) ≤
        (⨆ (y : Λ) (_ : y ≠ x), S y).comap Φ.toLinearMap :=
      iSup₂_le fun y hy => (hΦ y).trans (comap_mono (le_iSup₂_of_le y hy le_rfl))
    exact hle ht'
  have h3 : Φ t = 0 := by
    refine DirectSum.ext_component k fun p => ?_
    rw [map_zero]
    by_cases hp : p.1 + p.2 = x
    · have hle : (⨆ (y : Λ) (_ : y ≠ x), S y) ≤
          LinearMap.ker (DirectSum.component k (Λ × Λ) (fun p => P p.1 ⊗[k] Q p.2) p) :=
        iSup₂_le fun y hy => iInf₂_le p (by rw [hp]; exact hy.symm)
      exact LinearMap.mem_ker.mp (hle h2)
    · exact LinearMap.mem_ker.mp ((mem_iInf _).mp ((mem_iInf _).mp h1 p) hp)
  exact Φ.map_eq_zero_iff.mp h3

/-- The tensor product of two linear maps that preserve the degree preserves the degree. -/
theorem map_mem_tensorGrading {P : Λ → Submodule k M} {Q : Λ → Submodule k N}
    {P' : Λ → Submodule k M'} {Q' : Λ → Submodule k N'} {f : M →ₗ[k] M'} {g : N →ₗ[k] N'}
    (hf : ∀ a, ∀ v ∈ P a, f v ∈ P' a) (hg : ∀ b, ∀ w ∈ Q b, g w ∈ Q' b) {x : Λ}
    {t : M ⊗[k] N} (ht : t ∈ tensorGrading P Q x) :
    TensorProduct.map f g t ∈ tensorGrading P' Q' x := by
  refine tensorGrading_induction (p := fun t => TensorProduct.map f g t ∈ tensorGrading P' Q' x)
    ?_ ?_ ?_ ?_ ht
  · rw [map_zero]; exact zero_mem _
  · rintro a b rfl v hv w hw
    rw [TensorProduct.map_tmul]
    exact tmul_mem_tensorGrading (hf a v hv) (hg b w hw)
  · intro s t hs ht
    rw [map_add]; exact add_mem hs ht
  · intro c t ht
    rw [map_smul]; exact smul_mem _ c ht

/-- The commutativity isomorphism of the tensor product preserves the degree. -/
theorem comm_mem_tensorGrading {P : Λ → Submodule k M} {Q : Λ → Submodule k N} {x : Λ}
    {t : M ⊗[k] N} (ht : t ∈ tensorGrading P Q x) :
    TensorProduct.comm k M N t ∈ tensorGrading Q P x := by
  refine tensorGrading_induction
    (p := fun t => TensorProduct.comm k M N t ∈ tensorGrading Q P x) ?_ ?_ ?_ ?_ ht
  · rw [map_zero]; exact zero_mem _
  · rintro a b rfl v hv w hw
    rw [TensorProduct.comm_tmul, add_comm]
    exact tmul_mem_tensorGrading hw hv
  · intro s t hs ht
    rw [map_add]; exact add_mem hs ht
  · intro c t ht
    rw [map_smul]; exact smul_mem _ c ht

/-- The associativity isomorphism of the tensor product preserves the degree. -/
theorem assoc_mem_tensorGrading {P : Λ → Submodule k M} {Q : Λ → Submodule k N}
    {S : Λ → Submodule k L} {x : Λ} {t : (M ⊗[k] N) ⊗[k] L}
    (ht : t ∈ tensorGrading (tensorGrading P Q) S x) :
    TensorProduct.assoc k M N L t ∈ tensorGrading P (tensorGrading Q S) x := by
  refine tensorGrading_induction
    (p := fun t => TensorProduct.assoc k M N L t ∈ tensorGrading P (tensorGrading Q S) x)
    ?_ ?_ ?_ ?_ ht
  · rw [map_zero]; exact zero_mem _
  · rintro a b rfl u hu l hl
    refine tensorGrading_induction
      (p := fun u => TensorProduct.assoc k M N L (u ⊗ₜ[k] l) ∈
        tensorGrading P (tensorGrading Q S) (a + b)) ?_ ?_ ?_ ?_ hu
    · rw [zero_tmul, map_zero]; exact zero_mem _
    · rintro a₁ a₂ rfl v hv w hw
      rw [TensorProduct.assoc_tmul, add_assoc]
      exact tmul_mem_tensorGrading hv (tmul_mem_tensorGrading hw hl)
    · intro s t hs ht
      rw [add_tmul, map_add]; exact add_mem hs ht
    · intro c t ht
      rw [← smul_tmul', map_smul]; exact smul_mem _ c ht
  · intro s t hs ht
    rw [map_add]; exact add_mem hs ht
  · intro c t ht
    rw [map_smul]; exact smul_mem _ c ht

/-- The inverse of the associativity isomorphism of the tensor product preserves the degree. -/
theorem assoc_symm_mem_tensorGrading {P : Λ → Submodule k M} {Q : Λ → Submodule k N}
    {S : Λ → Submodule k L} {x : Λ} {t : M ⊗[k] (N ⊗[k] L)}
    (ht : t ∈ tensorGrading P (tensorGrading Q S) x) :
    (TensorProduct.assoc k M N L).symm t ∈ tensorGrading (tensorGrading P Q) S x := by
  refine tensorGrading_induction
    (p := fun t => (TensorProduct.assoc k M N L).symm t ∈ tensorGrading (tensorGrading P Q) S x)
    ?_ ?_ ?_ ?_ ht
  · rw [map_zero]; exact zero_mem _
  · rintro a b rfl v hv u hu
    refine tensorGrading_induction
      (p := fun u => (TensorProduct.assoc k M N L).symm (v ⊗ₜ[k] u) ∈
        tensorGrading (tensorGrading P Q) S (a + b)) ?_ ?_ ?_ ?_ hu
    · rw [tmul_zero, map_zero]; exact zero_mem _
    · rintro b₁ b₂ rfl w hw l hl
      rw [TensorProduct.assoc_symm_tmul, ← add_assoc]
      exact tmul_mem_tensorGrading (tmul_mem_tensorGrading hv hw) hl
    · intro s t hs ht
      rw [tmul_add, map_add]; exact add_mem hs ht
    · intro c t ht
      rw [tmul_smul, map_smul]; exact smul_mem _ c ht
  · intro s t hs ht
    rw [map_add]; exact add_mem hs ht
  · intro c t ht
    rw [map_smul]; exact smul_mem _ c ht

/-- The left unit isomorphism of the tensor product preserves the degree, when the pieces of
nonzero degree of `k` are zero. -/
theorem lid_mem_of_mem_tensorGrading {U : Λ → Submodule k k} (hU : ∀ a, a ≠ 0 → U a = ⊥)
    {P : Λ → Submodule k M} {x : Λ} {t : k ⊗[k] M} (ht : t ∈ tensorGrading U P x) :
    TensorProduct.lid k M t ∈ P x := by
  refine tensorGrading_induction (p := fun t => TensorProduct.lid k M t ∈ P x) ?_ ?_ ?_ ?_ ht
  · rw [map_zero]; exact zero_mem _
  · rintro a b rfl c hc v hv
    rw [TensorProduct.lid_tmul]
    by_cases ha : a = 0
    · rw [ha, zero_add]; exact smul_mem _ c hv
    · rw [hU a ha, mem_bot] at hc
      rw [hc, zero_smul]; exact zero_mem _
  · intro s t hs ht
    rw [map_add]; exact add_mem hs ht
  · intro c t ht
    rw [map_smul]; exact smul_mem _ c ht

/-- The inverse of the left unit isomorphism of the tensor product preserves the degree, when
the piece of degree `0` of `k` is `k`. -/
theorem lid_symm_mem_tensorGrading {U : Λ → Submodule k k} (hU : U 0 = ⊤)
    {P : Λ → Submodule k M} {x : Λ} {v : M} (hv : v ∈ P x) :
    (TensorProduct.lid k M).symm v ∈ tensorGrading U P x := by
  rw [TensorProduct.lid_symm_apply]
  have h := tmul_mem_tensorGrading (P := U) (Q := P) (a := 0) (b := x) (v := (1 : k))
    (hU ▸ mem_top) hv
  rwa [zero_add] at h

/-- The right unit isomorphism of the tensor product preserves the degree, when the pieces of
nonzero degree of `k` are zero. -/
theorem rid_mem_of_mem_tensorGrading {U : Λ → Submodule k k} (hU : ∀ a, a ≠ 0 → U a = ⊥)
    {P : Λ → Submodule k M} {x : Λ} {t : M ⊗[k] k} (ht : t ∈ tensorGrading P U x) :
    TensorProduct.rid k M t ∈ P x := by
  refine tensorGrading_induction (p := fun t => TensorProduct.rid k M t ∈ P x) ?_ ?_ ?_ ?_ ht
  · rw [map_zero]; exact zero_mem _
  · rintro a b rfl v hv c hc
    rw [TensorProduct.rid_tmul]
    by_cases hb : b = 0
    · rw [hb, add_zero]; exact smul_mem _ c hv
    · rw [hU b hb, mem_bot] at hc
      rw [hc, zero_smul]; exact zero_mem _
  · intro s t hs ht
    rw [map_add]; exact add_mem hs ht
  · intro c t ht
    rw [map_smul]; exact smul_mem _ c ht

/-- The inverse of the right unit isomorphism of the tensor product preserves the degree, when
the piece of degree `0` of `k` is `k`. -/
theorem rid_symm_mem_tensorGrading {U : Λ → Submodule k k} (hU : U 0 = ⊤)
    {P : Λ → Submodule k M} {x : Λ} {v : M} (hv : v ∈ P x) :
    (TensorProduct.rid k M).symm v ∈ tensorGrading P U x := by
  rw [TensorProduct.rid_symm_apply]
  have h := tmul_mem_tensorGrading (P := P) (Q := U) (a := x) (b := 0) (w := (1 : k)) hv
    (hU ▸ mem_top)
  rwa [add_zero] at h

end Submodule
