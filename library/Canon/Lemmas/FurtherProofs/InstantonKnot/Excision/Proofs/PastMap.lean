/-
The bilinear map of the part of the join of an excision with negative times.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Action
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.Proofs.ConstantAlong
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.Proofs.ModelDuals
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.TopForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Moves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Proofs.PastOperators

/-!
# The map of an excision

The part of the join with negative times is a bordism from the two manifolds which are cut to the
one into which they are glued.  It gives a bilinear map of their homologies, with which the
operators of surfaces and points commute.

## Main definitions

* `FurtherProofs.InstantonKnot.Excision.topLeft E`,
  `FurtherProofs.InstantonKnot.Excision.topRight E`,
  `FurtherProofs.InstantonKnot.Excision.top E`: the top summands of the three manifolds.

## Main result

* `FurtherProofs.InstantonKnot.Excision.IsModel.exists_bilinear`: the map.
-/

open scoped Manifold ContDiff
open Set Module Function InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap)
open FurtherProofs.InstantonKnot.Join (copy far)

noncomputable section

namespace FurtherProofs.InstantonKnot.Excision

open SliceCrossing

variable {A P B : FloerSlice} {E : Excision A.marked P.marked B.marked}
  {C : SliceCrossing (Sum.elim (fun _ : Unit => A) fun _ : Unit => P) fun _ : Unit => B}
  {e : E.S ≃ₜ C.Surface}

/-- The top summand of the first manifold. -/
abbrev topLeft (E : Excision A.marked P.marked B.marked) : Submodule ℂ A.homology :=
  topEigenspace (A.orientation.muOfMap E.dualLeft) A.orientation.muPoint E.genus

/-- The top summand of the second manifold. -/
abbrev topRight (E : Excision A.marked P.marked B.marked) : Submodule ℂ P.homology :=
  topEigenspace (P.orientation.muOfMap E.dualRight) P.orientation.muPoint E.genus

/-- The top summand of the manifold into which they are glued. -/
abbrev top (E : Excision A.marked P.marked B.marked) : Submodule ℂ B.homology :=
  topEigenspace (B.orientation.muOfMap E.dual) B.orientation.muPoint E.genus

section Map

variable {F : Values}
  {W : Bordism (Sum.elim (fun _ : Unit => A) fun _ : Unit => P) fun _ : Unit => B}
  {m : A.homology →ₗ[ℂ] P.homology →ₗ[ℂ] B.homology}
  (hm : ∀ x y ξ, ξ () (m x y) = F.value W (FloerSlice.pair x y) ξ)
include hm

/-- Operators which may be moved through a bordism with two incoming ends. -/
private theorem apply_eq_add
    {R : ∀ i, End ℂ (Sum.elim (fun _ : Unit => A) (fun _ : Unit => P) i).homology}
    {T : Unit → End ℂ B.homology} {x : A.homology} {y : P.homology}
    (h : ∀ ξ, ∑ i, F.value W (update (FloerSlice.pair x y) i (R i (FloerSlice.pair x y i))) ξ =
      ∑ k, F.value W (FloerSlice.pair x y) (update ξ k (ξ k ∘ₗ T k))) :
    T () (m x y) = m (R (.inl ()) x) y + m x (R (.inr ()) y) := by
  refine FloerSlice.eq_of_forall_dual fun ξ => ?_
  have h2 := h fun _ => ξ
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique, Fintype.sum_unique] at h2
  have h3 := (hm (R (.inl ()) x) y fun _ => ξ).trans
    (congrArg (F.value W · _) (FloerSlice.update_pair_inl x (R (.inl ()) x) y).symm)
  have h4 := (hm x (R (.inr ()) y) fun _ => ξ).trans
    (congrArg (F.value W · _) (FloerSlice.update_pair_inr x y (R (.inr ()) y)).symm)
  have h5 := hm x y (update (fun _ => ξ) () (ξ ∘ₗ T ()))
  rw [map_add]
  refine Eq.trans ?_ (h5.trans (h2.symm.trans (congrArg₂ (· + ·) h3 h4).symm))
  rw [update_self]
  rfl

/-- The map has a degree. -/
private theorem exists_apply_mem_part (L : OperatorLaws) :
    ∃ s, ∀ p q, ∀ x ∈ A.part p, ∀ y ∈ P.part q, m x y ∈ B.part (p + q + s) := by
  obtain ⟨s, hs⟩ := F.exists_degree W
  refine ⟨s, fun p q x hx y hy => ?_⟩
  obtain ⟨β, _, b, d, hb, hb'⟩ := B.exists_basis
  rw [← b.sum_repr (m x y)]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : b.repr (m x y) i = 0
  · rw [hi, zero_smul]
    exact zero_mem _
  · have h1 := hs (FloerSlice.pair x y) (fun _ => b.coord i) (Sum.rec (fun _ => p) fun _ => q)
      (fun _ => d i) (Sum.rec (fun _ => hx) fun _ => hy) (fun _ => hb' i) (by rwa [← hm])
    have h2 : d i = p + q + s := by simpa using h1
    exact Submodule.smul_mem _ _ (h2 ▸ hb i)

variable (h : E.IsModel C e) {J : C.Join} {r : TimeCut J} (hW : r.IsPast W)
include h hW

/-- Surfaces which agree off the cuts. -/
private theorem mu_apply (L : OperatorLaws) {θ₁ θ₂ θ} (h₁ : IsCircleMap θ₁) (h₂ : IsCircleMap θ₂)
    (h₀ : IsCircleMap θ) (hθ : E.Fits θ₁ θ₂ θ) (x y) :
    B.orientation.muOfMap θ (m x y) =
      m (A.orientation.muOfMap θ₁ x) y + m x (P.orientation.muOfMap θ₂ y) := by
  obtain ⟨η₁, η₂, η, p, c₁, c₂, c₀, s₁, s₂, s₀, hp, hl, hr⟩ :=
    hθ.exists_constant_along h₁ h₂ h₀ far
  obtain ⟨Θ, hΘ, hΘ'⟩ := C.isDivision.exists_map (f := Sum.rec (fun _ => η₁) fun _ => η₂)
    (Sum.rec (fun _ => c₁.contMDiff) fun _ => c₂.contMDiff)
  have e₁ : (fun z : A.Space => Θ (C.slice (.inl ()) z)) = η₁ := funext (hΘ' (.inl ()))
  have e₂ : (fun z : P.Space => Θ (C.slice (.inr ()) z)) = η₂ := funext (hΘ' (.inr ()))
  have hΘ1 (z) : ‖Θ z‖ = 1 := by
    obtain ⟨⟨⟨⟩ | ⟨⟩, z⟩, rfl⟩ := C.isDivision.bijective.surjective z
    · exact (congrArg norm (congrFun e₁ z)).trans (c₁.norm_eq_one z)
    · exact (congrArg norm (congrFun e₂ z)).trans (c₂.norm_eq_one z)
  rw [← (L.isAdditive_mu A.orientation).eq_of_sameClassOn h₁ c₁ s₁,
    ← (L.isAdditive_mu P.orientation).eq_of_sameClassOn h₂ c₂ s₂,
    ← (L.isAdditive_mu B.orientation).eq_of_sameClassOn h₀ c₀ s₀]
  have hΘp (b s x) (hx : |x| ≤ far) : Θ (C.collar (copy b s, x)) = p (e.symm s) := by
    obtain ⟨s, rfl⟩ := e.surjective s
    cases b
    · rw [h.collar_false, e.symm_apply_apply]
      exact (congrFun e₂ _).trans (hp s x hx).2
    · rw [h.collar_true, e.symm_apply_apply]
      exact (congrFun e₁ _).trans (hp s x hx).1
  have h3 := apply_eq_add hm (hW.value_mu F ⟨hΘ, hΘ1⟩ hΘp (FloerSlice.pair x y))
  refine Eq.trans (congrArg (B.orientation.muOfMap · (m x y)) (funext fun z => ?_)) (h3.trans
    (congrArg₂ (fun f g => m (A.orientation.muOfMap f x) y +
        m x (P.orientation.muOfMap g y)) e₁ e₂))
  obtain ⟨z | z, rfl⟩ := E.glue.surjective z
  · rw [hl, ← h.glue_inl, Equiv.symm_apply_apply]
    exact (congrFun e₁ z).symm
  · rw [hr, ← h.glue_inr, Equiv.symm_apply_apply]
    exact (congrFun e₂ z).symm

/-- The surface along which the manifolds are cut. -/
private theorem mu_dual_apply (L : OperatorLaws) (x y) :
    m (A.orientation.muOfMap E.dualLeft x) y = B.orientation.muOfMap E.dual (m x y) := by
  obtain ⟨D, hD, h2, e₁, e₂, -⟩ := h.exists_dual
  obtain ⟨D', hD', h2', e₃, -⟩ := h.exists_dual'
  have h3 := apply_eq_add hm (hW.value_mu_dual F L (hD true) (h2 true) (hD' true) (h2' true)
    (FloerSlice.pair x y))
  have h4 : P.orientation.muOfMap (fun _ => -1) = 0 := by
    rw [← (L.isAdditive_mu P.orientation).exp (f := fun _ => Real.pi) contMDiff_const,
      Complex.exp_pi_mul_I]
  refine Eq.trans ?_ (h3.symm.trans (congrArg (B.orientation.muOfMap · (m x y)) (funext e₃)))
  refine Eq.trans ?_ (congrArg₂ (fun f g => m (A.orientation.muOfMap f x) y +
      m x (P.orientation.muOfMap g y))
    (funext e₁) (funext e₂)).symm
  rw [h4, LinearMap.zero_apply, map_zero, add_zero]

/-- Points off the cuts. -/
private theorem muPoint_apply (x y) :
    m (A.orientation.muPoint x) y = B.orientation.muPoint (m x y) := by
  obtain ⟨D, -, hD, e₁, -, e₂, -⟩ := h.exists_dual
  have s : E.S := e.symm (Classical.arbitrary C.Surface)
  obtain ⟨t, ht⟩ := (E.isDual_left.im_pos s).exists
  have h3 : C.slice (.inl ()) (E.left (s, t)) ∉ range fun p => C.collar (p, 0) := by
    rintro ⟨p | p, hp⟩
    · rw [(e₁ _).symm.trans (((hD true).eq_one_iff _).2 ⟨p, hp⟩)] at ht
      exact lt_irrefl _ ht
    · have h4 := (e₂ _).symm.trans (((hD false).eq_one_iff _).2 ⟨p, hp⟩)
      norm_num at h4
  refine FloerSlice.eq_of_forall_dual fun ξ => ?_
  have h4 := hW.value_muPoint F h3 (h.glue_inl _).symm (FloerSlice.pair x y) fun _ => ξ
  refine (hm _ _ fun _ => ξ).trans ((congrArg (F.value W · _)
    (FloerSlice.update_pair_inl x _ y).symm).trans (h4.trans ((hm _ _ _).symm.trans ?_)))
  rw [update_self]
  rfl

end Map

/-- **The map of an excision**, given by the part of the join with negative times. -/
theorem IsModel.exists_bilinear (h : E.IsModel C e) (F : Values) (L : OperatorLaws) {J : C.Join}
    {r : TimeCut J} {W} (hW : r.IsPast W) :
    ∃ m : A.homology →ₗ[ℂ] P.homology →ₗ[ℂ] B.homology,
      (∀ x y ξ, ξ () (m x y) = F.value W (FloerSlice.pair x y) ξ) ∧
      (∀ {θ₁ θ₂ θ}, IsCircleMap θ₁ → IsCircleMap θ₂ → IsCircleMap θ → E.Fits θ₁ θ₂ θ → ∀ x y,
        B.orientation.muOfMap θ (m x y) =
          m (A.orientation.muOfMap θ₁ x) y + m x (P.orientation.muOfMap θ₂ y)) ∧
      (∀ x ∈ E.topLeft, ∀ y, m x y ∈ E.top) ∧
      ∃ s, ∀ p q, ∀ x ∈ A.part p, ∀ y ∈ P.part q, m x y ∈ B.part (p + q + s) := by
  obtain ⟨m, hm⟩ := F.exists_bilinear W (k := ()) fun _ => rfl
  have hm' (x y ξ) : ξ () (m.flip x y) = F.value W (FloerSlice.pair x y) ξ := hm x y ξ
  exact ⟨m.flip, hm', fun h₁ h₂ h₀ hθ => mu_apply hm' h hW L h₁ h₂ h₀ hθ,
    fun x hx y => apply_mem_topEigenspace (m y) (mu_dual_apply hm' h hW L · y)
      (muPoint_apply hm' h hW · y) hx, exists_apply_mem_part hm' L⟩

end FurtherProofs.InstantonKnot.Excision
