/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.AlgebraBundles.FibreTensor
import Canon.Lemmas.KTheory.AlgebraBundles.TensorRepresentation
import Canon.Lemmas.KTheory.FHT.Trivialisation.Intertwiners
import Canon.Lemmas.KTheory.TensorHilbert

/-!
# Pairings of twistings are isomorphisms of bundles of algebras

The pairings of two twistings with a third are, up to unitary operators of the third Hilbert space,
the isomorphisms of the exterior tensor product of the two bundles of algebras of compact operators
with the pull-back of the third.

## Main results

* `KTheory.CompactOperatorBundle.isTensorIso_iff`: the isomorphisms come from pairings.
* `KTheory.CompactOperatorBundle.Pairing.fibreTensor_eq_iff`: the pairings with one isomorphism.
-/

noncomputable section

open Checks.CompactQuantumGroup Bundle Topology Set

namespace KTheory.CompactOperatorBundle

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}
  {m : ∀ x y, τ₁.Fibre x →ₗ[ℂ] τ₂.Fibre y →ₗ[ℂ] τ.Fibre (f.1 (x, y))}

/-- A unitary operator that commutes with a set of compact operators with dense span fixes every
frame. -/
theorem act_eq_self_of_commute {u : unitary (H →L[ℂ] H)} {S : Set (compactOperators H)}
    (hS : (Submodule.span ℂ S).topologicalClosure = ⊤)
    (h : ∀ K ∈ S, (K : H →L[ℂ] H) * u = u * K) (p : P) : τ.act p u = p := by
  let M : Submodule ℂ (compactOperators H) :=
    { carrier := {K | (K : H →L[ℂ] H) * u = u * K}
      add_mem' := fun {K K'} hK hK' => by
        change (K.1 + K'.1) * _ = _ * (K.1 + K'.1)
        rw [add_mul, mul_add]
        exact congrArg₂ (· + ·) hK hK'
      zero_mem' := (zero_mul _).trans (mul_zero _).symm
      smul_mem' := fun c K hK => (smul_mul_assoc c K.1 _).trans
        ((congrArg (c • ·) hK).trans (mul_smul_comm c _ K.1).symm) }
  have hM : IsClosed (M : Set (compactOperators H)) :=
    isClosed_eq (continuous_subtype_val.mul continuous_const)
      (continuous_const.mul continuous_subtype_val)
  have hT : M = ⊤ := top_le_iff.1 (hS.ge.trans
    (Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 h) hM))
  obtain ⟨z, hz⟩ := exists_eq_smul_one_of_forall_mul_comm (u : H →L[ℂ] H) fun T hT' =>
    (hT.ge Submodule.mem_top : (⟨T, hT'⟩ : compactOperators H) ∈ M)
  exact τ.act_eq_self_of_eq_smul_one p u z hz

/-- **A frame over a point is determined by the elements with given values there**, for a set of
values with dense span. -/
theorem frame_eq_of_element_eq {r r' : P} (hr : τ.proj r = τ.proj r') {S : Set (compactOperators H)}
    (hS : (Submodule.span ℂ S).topologicalClosure = ⊤)
    (h : ∀ K ∈ S, τ.element r K = τ.element r' K) : r = r' := by
  obtain ⟨u, rfl⟩ := τ.exists_act_eq r r' hr
  refine (act_eq_self_of_commute hS (fun K hK => ?_) r).symm
  have h₁ : τ.element r K = τ.element r ⟨(u : H →L[ℂ] H) * K * star (u : H →L[ℂ] H),
      (K.2.clm_comp (u : H →L[ℂ] H)).comp_clm (star (u : H →L[ℂ] H))⟩ :=
    (h K hK).trans (element_act r rfl)
  have h₂ := congrArg (fun z : τ.AlgebraTotal => (z.2.1 r : H →L[ℂ] H)) h₁
  simp only [element_apply_self] at h₂
  rw [congrArg (· * (u : H →L[ℂ] H)) h₂, mul_assoc, Unitary.star_mul_self_of_mem u.2, mul_one]

omit [CompleteSpace H₁] [Nontrivial H₁] [CompleteSpace H₂] [Nontrivial H₂] [Nontrivial H] in
/-- Two identifications of a Hilbert space with a tensor product differ by a unitary operator. -/
theorem exists_unitary_tensor_eq {T T' : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H}
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (range fun q : H₁ × H₂ => T q.1 q.2)).topologicalClosure = ⊤)
    (hT' : ∀ v v' w w', inner ℂ (T' v w) (T' v' w') = inner ℂ v v' * inner ℂ w w')
    (hd' : (Submodule.span ℂ (range fun q : H₁ × H₂ => T' q.1 q.2)).topologicalClosure = ⊤) :
    ∃ w : unitary (H →L[ℂ] H), ∀ x y, (w : H →L[ℂ] H) (T x y) = T' x y := by
  obtain ⟨J, hJ⟩ := exists_linearIsometry_of_inner_eq (fun q : H₁ × H₂ => T q.1 q.2)
    (fun q => T' q.1 q.2) hd fun q r => by rw [hT, hT']
  exact ⟨Unitary.linearIsometryEquiv.symm (LinearIsometryEquiv.ofSurjective J
    (LinearIsometry.surjective_of_dense J _ hd' fun q => ⟨_, hJ q⟩)), fun x y => hJ (x, y)⟩

namespace IsTensorIso

variable (hm : IsTensorIso f m)

include hm in
/-- At frames the isomorphism is `(A, B) ↦ A ⊗ B` for an identification of the Hilbert spaces. -/
theorem exists_tensor {p : P₁} {q : P₂} {r : P} (hr : τ.proj r = f.1 (τ₁.proj p, τ₂.proj q)) :
    ∃ T : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H,
      (∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w') ∧
      (Submodule.span ℂ (range fun q : H₁ × H₂ => T q.1 q.2)).topologicalClosure = ⊤ ∧
      ∀ A B v w, ((totalTensor f m (τ₁.element p A) (τ₂.element q B)).2.1 r : H →L[ℂ] H) (T v w) =
        T ((A : H₁ →L[ℂ] H₁) v) ((B : H₂ →L[ℂ] H₂) w) := by
  let e₁ := evalFrame (τ := τ₁) (p := p) rfl
  let e₂ := evalFrame (τ := τ₂) (p := q) rfl
  let Φ : compactOperators H₁ →ₗ[ℂ] compactOperators H₂ →ₗ[ℂ] compactOperators H :=
    ((m (τ₁.proj p) (τ₂.proj q)).compl₁₂ (evalLinear rfl).symm.toLinearMap
      (evalLinear rfl).symm.toLinearMap).compr₂ (evalLinear hr).toLinearMap
  let e := evalFrame hr
  have hΦ : ∀ A B, Φ A B = e (m _ _ (e₁.symm A) (e₂.symm B)) := fun _ _ => rfl
  refine exists_tensor_of_compactOperators (Φ := Φ) (fun A A' B B' => ?_) (fun A B => ?_) ?_ ?_
  · exact (congrArg e ((congrArg₂ (fun a b => m _ _ a b) (e₁.symm.map_mul' A A')
      (e₂.symm.map_mul' B B')).trans (hm.map_mul _ _ _ _ _ _))).trans (e.map_mul' _ _)
  · exact (congrArg e ((congrArg₂ (fun a b => m _ _ a b) (e₁.symm.map_star' A)
      (e₂.symm.map_star' B)).trans (hm.map_star _ _ _ _))).trans (e.map_star' _)
  · have hc : Continuous fun K : compactOperators H₁ × compactOperators H₂ =>
        totalTensor f m (τ₁.element p K.1) (τ₂.element q K.2) :=
      hm.continuous.comp (((isQuotientMap_element τ₁).continuous.comp
        (continuous_const.prodMk continuous_fst)).prodMk
          ((isQuotientMap_element τ₂).continuous.comp (continuous_const.prodMk continuous_snd)))
    exact (continuous_total_iff (continuous_const (y := r)) fun _ => hr).1 hc
  · refine top_le_iff.1 ((hm.dense _ _ r hr).ge.trans (Submodule.topologicalClosure_mono
      (Submodule.span_mono (range_subset_iff.2 fun v => ⟨(e₁ v.1, e₂ v.2), ?_⟩))))
    exact congrArg₂ (fun a b => e (m _ _ a b)) (e₁.symm_apply_apply v.1) (e₂.symm_apply_apply v.2)

variable (m) in
/-- The frame `r` is **the product of the frames** `p` and `q` for an isomorphism and operators
`A ⊗ 1` and `1 ⊗ B`: the image of the elements with the values `A` and `B` at `p` and `q` has the
value `A ⊗ B` at `r`. -/
structure IsProductFrame (L : (H₁ →L[ℂ] H₁) →ₐ[ℂ] (H →L[ℂ] H))
    (R : (H₂ →L[ℂ] H₂) →ₐ[ℂ] (H →L[ℂ] H)) (p : P₁) (q : P₂) (r : P) : Prop where
  /-- It lies over `f`. -/
  proj_eq : τ.proj r = f.1 (τ₁.proj p, τ₂.proj q)
  /-- The values. -/
  apply_eq : ∀ A B, ((totalTensor f m (τ₁.element p A) (τ₂.element q B)).2.1 r : H →L[ℂ] H) =
    L A * R B

variable {T : H₁ →ₗ[ℂ] H₂ →ₗ[ℂ] H} {L : (H₁ →L[ℂ] H₁) →ₐ[ℂ] (H →L[ℂ] H)}
  {R : (H₂ →L[ℂ] H₂) →ₐ[ℂ] (H →L[ℂ] H)} {p : P₁} {q : P₂} {r r' : P}

/-- The values of an isomorphism at the product of two frames. -/
theorem IsProductFrame.apply_eq' (h : IsProductFrame m L R p q r) (a : τ₁.Fibre (τ₁.proj p))
    (b : τ₂.Fibre (τ₂.proj q)) : ((m _ _ a b).1 r : H →L[ℂ] H) = L (a.1 p) * R (b.1 q) := by
  rw [← h.apply_eq]
  exact congrArg (fun z : τ.AlgebraTotal => (z.2.1 r : H →L[ℂ] H))
    (congrArg₂ (totalTensor f m) (element_apply (z := ⟨_, a⟩) rfl)
      (element_apply (z := ⟨_, b⟩) rfl)).symm

/-- An isomorphism is determined by the products of frames. -/
theorem eq_of_isProductFrame
    {m' : ∀ x y, τ₁.Fibre x →ₗ[ℂ] τ₂.Fibre y →ₗ[ℂ] τ.Fibre (f.1 (x, y))}
    (h : ∀ p q, ∃ r, IsProductFrame m L R p q r ∧ IsProductFrame m' L R p q r) : m = m' := by
  refine funext fun x => funext fun y => LinearMap.ext₂ fun a b => ?_
  obtain ⟨p, rfl⟩ := τ₁.surjective_proj x
  obtain ⟨q, rfl⟩ := τ₂.surjective_proj y
  obtain ⟨r, hr, hr'⟩ := h p q
  exact Fibre.ext hr.proj_eq (Subtype.ext ((hr.apply_eq' a b).trans (hr'.apply_eq' a b).symm))

/-- The product of two frames of a pairing is that for its isomorphism. -/
theorem _root_.KTheory.CompactOperatorBundle.Pairing.isProductFrame_frame (μ : Pairing τ₁ τ₂ τ f)
    (p : P₁) (q : P₂) : IsProductFrame μ.fibreTensor μ.left μ.right p q (μ.frame p q) where
  proj_eq := μ.proj_frame p q
  apply_eq A B := by
    refine (congrArg Subtype.val (μ.fibreTensor_apply rfl rfl _ _)).trans ?_
    rw [μ.coe_compactTensor, element_apply_self, element_apply_self]

include hm in
/-- The operators `A ⊗ B` span a dense subspace of the compact operators. -/
theorem dense_of_isProductFrame (h : IsProductFrame m L R p q r) : (Submodule.span ℂ
    {K : compactOperators H | ∃ (A : compactOperators H₁) (B : compactOperators H₂),
      (K : H →L[ℂ] H) = L A * R B}).topologicalClosure = ⊤ := by
  refine top_le_iff.1 ((hm.dense _ _ r h.proj_eq).ge.trans (Submodule.topologicalClosure_mono
    (Submodule.span_mono (range_subset_iff.2 fun v => ⟨v.1.1 p, v.2.1 q, h.apply_eq' v.1 v.2⟩))))

/-- The element with the value `A ⊗ B` at the product of two frames. -/
theorem IsProductFrame.element_eq (h : IsProductFrame m L R p q r) {A : compactOperators H₁}
    {B : compactOperators H₂} {K : compactOperators H} (hK : (K : H →L[ℂ] H) = L A * R B) :
    τ.element r K = totalTensor f m (τ₁.element p A) (τ₂.element q B) :=
  (congrArg (τ.element _) (Subtype.ext (hK.trans (h.apply_eq A B).symm))).trans
    (element_apply h.proj_eq)

include hm in
/-- The product of two frames is unique. -/
theorem isProductFrame_unique (h : IsProductFrame m L R p q r) (h' : IsProductFrame m L R p q r') :
    r = r' :=
  frame_eq_of_element_eq (h.proj_eq.trans h'.proj_eq.symm) (hm.dense_of_isProductFrame h)
    fun _ ⟨_, _, hK⟩ => (h.element_eq hK).trans (h'.element_eq hK).symm

/-- The product of two frames moves with them. -/
theorem IsProductFrame.smul (hm : IsTensorIso f m) (h : IsProductFrame m L R p q r) (g : G) :
    IsProductFrame m L R (g • p) (g • q) (g • r) where
  proj_eq := by
    rw [τ.proj_smul, h.proj_eq, τ₁.proj_smul, τ₂.proj_smul]
    exact (f.2 g (τ₁.proj p, τ₂.proj q)).symm
  apply_eq A B := by
    rw [← smul_element, ← smul_element, hm.map_smul, smul_apply, inv_smul_smul, h.apply_eq]

variable (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
  (hd : (Submodule.span ℂ (range fun q : H₁ × H₂ => T q.1 q.2)).topologicalClosure = ⊤)
  (hL : ∀ A v w, L A (T v w) = T (A v) w) (hR : ∀ B v w, R B (T v w) = T v (B w))

include hm hT hd hL hR in
/-- Every two frames have a product. -/
theorem exists_isProductFrame (p : P₁) (q : P₂) : ∃ r, IsProductFrame m L R p q r := by
  obtain ⟨r, hr⟩ := τ.surjective_proj (f.1 (τ₁.proj p, τ₂.proj q))
  obtain ⟨T', hT', hd', h⟩ := hm.exists_tensor hr
  obtain ⟨w, hw⟩ := exists_unitary_tensor_eq hT hd hT' hd'
  refine ⟨τ.act r w, (τ.proj_act r w).trans hr, fun A B => ?_⟩
  refine ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 hd)
    (forall_mem_range.2 fun v => ?_)
  rw [Fibre.apply_act, mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, hw, h, hR, hL, ← hw,
    ← mul_apply_eq_comp, Unitary.star_mul_self_of_mem w.2]
  rfl

include hd hL hR in
/-- The product of two frames moved by `u` and `v` is moved by `u ⊗ v`. -/
theorem IsProductFrame.act (h : IsProductFrame m L R p q r)
    {θ : unitary (H₁ →L[ℂ] H₁) × unitary (H₂ →L[ℂ] H₂) →* unitary (H →L[ℂ] H)}
    (hθ : ∀ u v x y, (θ (u, v) : H →L[ℂ] H) (T x y) =
      T ((u : H₁ →L[ℂ] H₁) x) ((v : H₂ →L[ℂ] H₂) y))
    (u : unitary (H₁ →L[ℂ] H₁)) (v : unitary (H₂ →L[ℂ] H₂)) :
    IsProductFrame m L R (τ₁.act p u) (τ₂.act q v) (τ.act r (θ (u, v))) where
  proj_eq := by rw [τ.proj_act, h.proj_eq, τ₁.proj_act, τ₂.proj_act]
  apply_eq A B := by
    have h₁ := element_act (τ := τ₁) p (u := u) (T := A) (S := ⟨(u : H₁ →L[ℂ] H₁) * A *
      star (u : H₁ →L[ℂ] H₁), (A.2.clm_comp (u : H₁ →L[ℂ] H₁)).comp_clm _⟩) rfl
    have h₂ := element_act (τ := τ₂) q (u := v) (T := B) (S := ⟨(v : H₂ →L[ℂ] H₂) * B *
      star (v : H₂ →L[ℂ] H₂), (B.2.clm_comp (v : H₂ →L[ℂ] H₂)).comp_clm _⟩) rfl
    rw [Fibre.apply_act, h₁, h₂, h.apply_eq]
    refine ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 hd)
      (forall_mem_range.2 fun z => ?_)
    have hs : star (θ (u, v) : H →L[ℂ] H) = θ (star u, star v) := by
      rw [← Unitary.coe_star, Unitary.star_eq_inv, ← map_inv]
      rfl
    rw [hs]
    have h₃ : ∀ (w : unitary (H₁ →L[ℂ] H₁)) x, (star w : H₁ →L[ℂ] H₁) ((w : H₁ →L[ℂ] H₁) x) = x :=
      fun w x => congrArg (fun S : H₁ →L[ℂ] H₁ => S x) (Unitary.star_mul_self_of_mem w.2)
    have h₄ : ∀ (w : unitary (H₂ →L[ℂ] H₂)) x, (star w : H₂ →L[ℂ] H₂) ((w : H₂ →L[ℂ] H₂) x) = x :=
      fun w x => congrArg (fun S : H₂ →L[ℂ] H₂ => S x) (Unitary.star_mul_self_of_mem w.2)
    simp only [mul_apply_eq_comp, hθ, hR, hL, Unitary.coe_star, h₃, h₄]

include hm in
/-- **Each isomorphism comes from a pairing.** -/
theorem exists_fibreTensor_eq [Nonempty X₁] [Nonempty X₂] :
    ∃ μ : Pairing τ₁ τ₂ τ f, μ.fibreTensor = m := by
  obtain ⟨p₀, -⟩ := τ₁.surjective_proj (Classical.arbitrary X₁)
  obtain ⟨q₀, -⟩ := τ₂.surjective_proj (Classical.arbitrary X₂)
  obtain ⟨r₀, hr₀⟩ := τ.surjective_proj (f.1 (τ₁.proj p₀, τ₂.proj q₀))
  obtain ⟨T, hT, hd, -⟩ := hm.exists_tensor hr₀
  obtain ⟨L, R, hL, hR⟩ := exists_tensorOperators hT hd
  obtain ⟨θ, hθ, -⟩ := exists_tensorUnitary hT hd
  choose F hF using hm.exists_isProductFrame hT hd hL hR
  have hext : ∀ {A B : H →L[ℂ] H}, (∀ v w, A (T v w) = B (T v w)) → A = B := fun h =>
    ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 hd)
      (forall_mem_range.2 fun q => h q.1 q.2)
  have hc : Continuous fun z : P₁ × P₂ => F z.1 z.2 := by
    refine continuous_frame_of_element (τ := τ) ?_ (hm.dense_of_isProductFrame (hF p₀ q₀)) ?_
    · exact (f.1.continuous.comp ((τ₁.continuous_proj.comp continuous_fst).prodMk
        (τ₂.continuous_proj.comp continuous_snd))).congr fun z => (hF z.1 z.2).proj_eq.symm
    · rintro K ⟨A, B, hK⟩
      exact (hm.continuous.comp (((isQuotientMap_element τ₁).continuous.comp
        (continuous_fst.prodMk continuous_const)).prodMk ((isQuotientMap_element τ₂).continuous.comp
          (continuous_snd.prodMk continuous_const)))).congr fun z =>
            ((hF z.1 z.2).element_eq hK).symm
  let μ : Pairing τ₁ τ₂ τ f :=
    { tensor := T
      inner_tensor := hT
      dense_tensor := hd
      left := L
      left_tensor := hL
      right := R
      right_tensor := hR
      frame := F
      continuous_frame := hc
      proj_frame := fun p q => (hF p q).proj_eq
      frame_smul := fun g p q => hm.isProductFrame_unique (hF _ _) ((hF p q).smul hm g)
      frame_act_left := fun p q u => ⟨θ (u, 1), hext fun v w => by rw [hθ, hL]; rfl, by
        simpa only [τ₂.act_one] using hm.isProductFrame_unique (hF (τ₁.act p u) (τ₂.act q 1))
          ((hF p q).act hd hL hR hθ u 1)⟩
      frame_act_right := fun p q v => ⟨θ (1, v), hext fun x y => by rw [hθ, hR]; rfl, by
        simpa only [τ₁.act_one] using hm.isProductFrame_unique (hF (τ₁.act p 1) (τ₂.act q v))
          ((hF p q).act hd hL hR hθ 1 v)⟩ }
  exact ⟨μ, eq_of_isProductFrame fun p q => ⟨_, μ.isProductFrame_frame p q, hF p q⟩⟩

end IsTensorIso

/-- **The pairings of two twistings with a third are exactly the isomorphisms** of the exterior
tensor product of the bundles of algebras with the pull-back of that of the third. -/
theorem isTensorIso_iff [Nonempty X₁] [Nonempty X₂] :
    IsTensorIso f m ↔ ∃ μ : Pairing τ₁ τ₂ τ f, μ.fibreTensor = m :=
  ⟨fun hm => hm.exists_fibreTensor_eq, fun ⟨μ, h⟩ => h ▸ μ.isTensorIso_fibreTensor⟩

/-- **Two pairings have the same isomorphism of bundles of algebras exactly if they differ by a
unitary operator** of the third Hilbert space. -/
theorem Pairing.fibreTensor_eq_iff {μ μ' : Pairing τ₁ τ₂ τ f} :
    μ.fibreTensor = μ'.fibreTensor ↔ ∃ w : unitary (H →L[ℂ] H),
      (∀ x y, μ'.tensor x y = (w : H →L[ℂ] H) (μ.tensor x y)) ∧
        ∀ p q, μ'.frame p q = τ.act (μ.frame p q) (star w) := by
  have key : ∀ {w : unitary (H →L[ℂ] H)},
      (∀ x y, μ'.tensor x y = (w : H →L[ℂ] H) (μ.tensor x y)) → ∀ p q,
        IsTensorIso.IsProductFrame μ.fibreTensor μ'.left μ'.right p q
          (τ.act (μ.frame p q) (star w)) := fun {w} hw p q =>
    { proj_eq := (τ.proj_act _ _).trans (μ.proj_frame p q)
      apply_eq := fun A B => μ'.ext_of_tensor fun x y => by
        rw [Fibre.apply_act, (μ.isProductFrame_frame p q).apply_eq, Unitary.coe_star, star_star]
        simp only [mul_apply_eq_comp, μ'.right_tensor, μ'.left_tensor]
        rw [hw, hw, ← mul_apply_eq_comp (star (w : H →L[ℂ] H)), Unitary.star_mul_self_of_mem w.2,
          one_apply_eq_self, μ.right_tensor, μ.left_tensor] }
  constructor
  · intro h
    obtain ⟨w, hw⟩ := exists_unitary_tensor_eq μ.inner_tensor μ.dense_tensor μ'.inner_tensor
      μ'.dense_tensor
    exact ⟨w, fun x y => (hw x y).symm, fun p q => μ.isTensorIso_fibreTensor.isProductFrame_unique
      (h ▸ μ'.isProductFrame_frame p q) (key (fun x y => (hw x y).symm) p q)⟩
  · rintro ⟨w, hw, hf⟩
    exact IsTensorIso.eq_of_isProductFrame fun p q =>
      ⟨_, key hw p q, hf p q ▸ μ'.isProductFrame_frame p q⟩

end KTheory.CompactOperatorBundle

end
