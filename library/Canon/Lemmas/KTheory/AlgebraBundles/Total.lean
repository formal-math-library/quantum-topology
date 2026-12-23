/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.AlgebraBundles.Basic
import Canon.Lemmas.KTheory.AlgebraBundles.Fibres
import Canon.Lemmas.KTheory.FHT.ProductSections

/-!
# The total space of the bundle of algebras of a twisting

The fibres of the bundle of algebras of compact operators of a twisting with bundle of frames `P`
form a locally trivial bundle of algebras with an action of `G`.  Its total space is the quotient of
`P × K(H)` by the unitary group.

## Main definitions

* `KTheory.CompactOperatorBundle.AlgebraTotal`: the total space.
* `KTheory.CompactOperatorBundle.element`: the element with a given value at a frame.

## Main results

* `KTheory.CompactOperatorBundle.isCompactAlgebraBundle`: it is a bundle of algebras.
-/

noncomputable section

open Checks.CompactQuantumGroup Bundle Topology Set

namespace KTheory.CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)

/-- The total space of the bundle of algebras of compact operators of a twisting. -/
abbrev AlgebraTotal : Type _ :=
  TotalSpace (compactOperators H) fun x => τ.Fibre x

/-- The element of the fibre through the frame `p` with the value `T` there. -/
def element (p : P) (T : compactOperators H) : τ.AlgebraTotal :=
  ⟨τ.proj p, (evalFrame (τ := τ) (p := p) rfl).symm T⟩

/-- The total space is a quotient of the product of the frames with the compact operators. -/
instance : TopologicalSpace τ.AlgebraTotal :=
  TopologicalSpace.coinduced (fun q : P × compactOperators H => τ.element q.1 q.2) inferInstance

variable {τ}

/-- Elements of the total space over one point with the same value at one frame are equal. -/
theorem total_ext {z w : τ.AlgebraTotal} {p : P} (hz : τ.proj p = z.1) (hw : τ.proj p = w.1)
    (h : z.2.1 p = w.2.1 p) : z = w := by
  obtain ⟨x, a⟩ := z
  obtain ⟨y, b⟩ := w
  obtain rfl : x = y := hz.symm.trans hw
  exact congrArg (TotalSpace.mk x) (Fibre.ext hz h)

/-- The element with a given value at a frame has this value. -/
theorem element_apply_self (p : P) (T : compactOperators H) : (τ.element p T).2.1 p = T :=
  (evalFrame (τ := τ) (p := p) rfl).apply_symm_apply T

/-- Each element is the one with its value at a frame over the same point. -/
theorem element_apply {z : τ.AlgebraTotal} {p : P} (hz : τ.proj p = z.1) :
    τ.element p (z.2.1 p) = z :=
  total_ext rfl hz (element_apply_self p _)

/-- The element with the value `T` at the frame `p u` has the value `u T u⁻¹` at `p`. -/
theorem element_act (p : P) {u : unitary (H →L[ℂ] H)} {S T : compactOperators H}
    (h : (S : H →L[ℂ] H) = (u : H →L[ℂ] H) * T * star (u : H →L[ℂ] H)) :
    τ.element (τ.act p u) T = τ.element p S := by
  have hu : star (u : H →L[ℂ] H) * u = 1 := Unitary.star_mul_self_of_mem u.2
  refine total_ext (p := τ.act p u) rfl (τ.proj_act p u) ?_
  rw [element_apply_self]
  refine Subtype.ext ?_
  rw [Fibre.apply_act, element_apply_self, h, mul_assoc, mul_assoc, hu, mul_one, ← mul_assoc,
    hu, one_mul]

/-- Every element is the one with some value at some frame. -/
theorem element_surjective :
    Function.Surjective fun q : P × compactOperators H => τ.element q.1 q.2 := fun z => by
  obtain ⟨p, hp⟩ := τ.surjective_proj z.1
  exact ⟨(p, z.2.1 p), element_apply hp⟩

variable (τ) in
/-- The total space is a quotient of the product of the frames with the compact operators. -/
theorem isQuotientMap_element :
    IsQuotientMap fun q : P × compactOperators H => τ.element q.1 q.2 :=
  ⟨⟨rfl⟩, element_surjective⟩

/-- In a trivialization of the frames, the value at a frame of the element with the value `T` at
another frame over the same point. -/
theorem element_apply_of_trivialization {U : Set X} {φ : τ.proj ⁻¹' U ≃ₜ U × Frame H}
    (hφ : ∀ (p : τ.proj ⁻¹' U) (u : unitary (H →L[ℂ] H)) (h : τ.act p.1 u ∈ τ.proj ⁻¹' U),
      (φ ⟨τ.act p.1 u, h⟩).2 = (φ p).2.act u)
    (p q : τ.proj ⁻¹' U) (h : τ.proj p.1 = τ.proj q.1) (T : compactOperators H) :
    ((τ.element p T).2.1 q.1 : H →L[ℂ] H) = (φ q).2.1 ((φ p).2.inverse T) := by
  obtain ⟨q, hq⟩ := q
  obtain ⟨u, rfl⟩ := τ.exists_act_eq p.1 q h
  rw [Fibre.apply_act, element_apply_self, hφ p u hq, Frame.act_apply, Frame.apply_inverse]

/-- **The change of frames is continuous:** the value at a frame of the element with a given value
at another frame over the same point depends continuously on the two frames and the value. -/
theorem continuous_element_apply {Y : Type*} [TopologicalSpace Y] {p q : Y → P}
    {T : Y → compactOperators H} (hp : Continuous p) (hq : Continuous q) (hT : Continuous T)
    (h : ∀ y, τ.proj (p y) = τ.proj (q y)) :
    Continuous fun y => (τ.element (p y) (T y)).2.1 (q y) := by
  refine Topology.IsInducing.subtypeVal.continuous_iff.2 (continuous_iff_continuousAt.2 fun y => ?_)
  obtain ⟨U, hU, hx, φ, -, hφ⟩ := τ.exists_trivialization (τ.proj (p y))
  have hV : IsOpen {y | τ.proj (p y) ∈ U} := hU.preimage (τ.continuous_proj.comp hp)
  refine ContinuousOn.continuousAt ?_ (hV.mem_nhds hx)
  rw [continuousOn_iff_continuous_domRestrict]
  let p' : {y | τ.proj (p y) ∈ U} → τ.proj ⁻¹' U := fun y => ⟨p y, y.2⟩
  let q' : {y | τ.proj (p y) ∈ U} → τ.proj ⁻¹' U := fun y =>
    ⟨q y, (congrArg (· ∈ U) (h y)).mp y.2⟩
  have hp' : Continuous p' := (hp.comp continuous_subtype_val).subtype_mk _
  have hq' : Continuous q' := (hq.comp continuous_subtype_val).subtype_mk _
  refine (Frame.continuous_apply_comp (continuous_snd.comp (φ.continuous.comp hq'))
    (Frame.continuous_inverse_apply (continuous_snd.comp (φ.continuous.comp hp'))
      (continuous_subtype_val.comp (hT.comp continuous_subtype_val)) fun y => (T y).2) fun y =>
    Frame.isCompactOperator_inverse _ (T y).2).congr fun y => ?_
  exact (element_apply_of_trivialization hφ (p' y) (q' y) (h y) (T y)).symm

/-- The part of the total space over an open set is open. -/
theorem isOpen_total {U : Set X} (hU : IsOpen U) : IsOpen {z : τ.AlgebraTotal | z.1 ∈ U} :=
  (isQuotientMap_element τ).isOpen_preimage.1 (hU.preimage (τ.continuous_proj.comp continuous_fst))

/-- The values at a continuous family of frames are continuous. -/
theorem continuousOn_apply_section {U : Set X} (hU : IsOpen U) {σ : X → P} (hσ : ContinuousOn σ U)
    (hσ' : ∀ y ∈ U, τ.proj (σ y) = y) :
    ContinuousOn (fun z : τ.AlgebraTotal => z.2.1 (σ z.1)) {z | z.1 ∈ U} := by
  rw [(isQuotientMap_element τ).continuousOn_isOpen_iff (isOpen_total hU),
    continuousOn_iff_continuous_domRestrict]
  have hc : Continuous fun q : (fun q : P × compactOperators H => τ.element q.1 q.2) ⁻¹'
      {z : τ.AlgebraTotal | z.1 ∈ U} => σ (τ.proj q.1.1) :=
    hσ.comp_continuous (τ.continuous_proj.comp (continuous_fst.comp continuous_subtype_val))
      fun q => q.2
  exact continuous_element_apply (continuous_fst.comp continuous_subtype_val) hc
    (continuous_snd.comp continuous_subtype_val) fun q => (hσ' _ q.2).symm

variable (τ) in
/-- The projection of the total space is continuous. -/
theorem continuous_total_proj : Continuous fun z : τ.AlgebraTotal => z.1 :=
  (isQuotientMap_element τ).continuous_iff.2 (τ.continuous_proj.comp continuous_fst)

variable (τ) in
/-- **The bundle of algebras is locally trivial.** -/
theorem exists_trivialization_total (x : X) :
    ∃ e : Trivialization (compactOperators H)
        (π (compactOperators H) fun x => τ.Fibre x), x ∈ e.baseSet ∧
      ∀ y ∈ e.baseSet, ∃ φ : τ.Fibre y ≃⋆ₐ[ℂ] compactOperators H, ∀ a, e ⟨y, a⟩ = (y, φ a) := by
  obtain ⟨U, hU, hx, σ, hσ, hσ'⟩ := τ.exists_section x
  refine ⟨{
    toFun := fun z => (z.1, z.2.1 (σ z.1))
    invFun := fun v => τ.element (σ v.1) v.2
    source := {z | z.1 ∈ U}
    target := U ×ˢ univ
    baseSet := U
    map_source' := fun z hz => ⟨hz, trivial⟩
    map_target' := fun v hv => (congrArg (· ∈ U) (hσ' v.1 hv.1)).mpr hv.1
    left_inv' := fun z hz => element_apply (hσ' z.1 hz)
    right_inv' := fun v hv => Prod.ext (hσ' v.1 hv.1) ?_
    open_source := isOpen_total hU
    open_target := hU.prod isOpen_univ
    continuousOn_toFun := (continuous_total_proj τ).continuousOn.prodMk
      (continuousOn_apply_section hU hσ hσ')
    continuousOn_invFun := (isQuotientMap_element τ).continuous.comp_continuousOn
      ((hσ.comp continuous_fst.continuousOn fun v hv => hv.1).prodMk continuous_snd.continuousOn)
    open_baseSet := hU
    source_eq := rfl
    target_eq := rfl
    proj_toFun := fun _ _ => rfl }, hx, fun y hy => ⟨evalFrame (hσ' y hy), fun a => rfl⟩⟩
  change (τ.element (σ v.1) v.2).2.1 (σ (τ.proj (σ v.1))) = v.2
  rw [hσ' v.1 hv.1, element_apply_self]

/-- An element `g` of the group carries a function `a` on the frames over `x` to the function
`p ↦ a (g⁻¹ p)` on the frames over `g x`. -/
instance : SMul G τ.AlgebraTotal where
  smul g z := ⟨g • z.1, ⟨fun p => z.2.1 (g⁻¹ • p), fun p u =>
      (congrArg (fun q => (z.2.1 q : H →L[ℂ] H)) (τ.smul_act g⁻¹ p u)).trans
        (Fibre.apply_act z.2 _ u), fun p hp => z.2.2.2 _ fun h => hp (by
      rw [← h, τ.proj_smul, smul_inv_smul])⟩⟩

/-- The action lies over that on the base. -/
theorem smul_proj (g : G) (z : τ.AlgebraTotal) : (g • z).1 = g • z.1 :=
  rfl

/-- The value of a translate. -/
theorem smul_apply (g : G) (z : τ.AlgebraTotal) (p : P) : (g • z).2.1 p = z.2.1 (g⁻¹ • p) :=
  rfl

/-- The translate of an element has the same value at the translate of the frame. -/
theorem smul_element (g : G) (p : P) (T : compactOperators H) :
    g • τ.element p T = τ.element (g • p) T := by
  refine total_ext (p := g • p) (τ.proj_smul g p) rfl ?_
  rw [smul_apply, inv_smul_smul, element_apply_self, element_apply_self]

instance : MulAction G τ.AlgebraTotal where
  one_smul z := by
    obtain ⟨q, rfl⟩ := element_surjective z
    exact (smul_element 1 q.1 q.2).trans (by rw [one_smul])
  mul_smul g h z := by
    obtain ⟨q, rfl⟩ := element_surjective z
    change (g * h) • τ.element q.1 q.2 = g • h • τ.element q.1 q.2
    rw [smul_element, smul_element, smul_element, mul_smul]

/-- Two frames identify the fibres over their points. -/
def fibreEquiv {x y : X} {p q : P} (hp : τ.proj p = x) (hq : τ.proj q = y) :
    τ.Fibre x ≃⋆ₐ[ℂ] τ.Fibre y :=
  (evalFrame hp).trans (evalFrame hq).symm

/-- The identification keeps the values at the two frames. -/
theorem fibreEquiv_apply {x y : X} {p q : P} (hp : τ.proj p = x) (hq : τ.proj q = y)
    (a : τ.Fibre x) : (fibreEquiv hp hq a).1 q = a.1 p :=
  (evalFrame hq).apply_symm_apply _

variable (τ) in
/-- An element of the group is an isomorphism of algebras between the fibres. -/
theorem exists_smul_total (g : G) (x : X) :
    ∃ φ : τ.Fibre x ≃⋆ₐ[ℂ] τ.Fibre (g • x),
      ∀ a, g • (⟨x, a⟩ : τ.AlgebraTotal) = ⟨g • x, φ a⟩ := by
  obtain ⟨p, hp⟩ := τ.surjective_proj x
  have hgp : τ.proj (g • p) = g • x := by rw [τ.proj_smul, hp]
  let e := fibreEquiv (τ := τ) hp hgp
  refine ⟨e, fun a => ?_⟩
  have h : (g • (⟨x, a⟩ : τ.AlgebraTotal)).2.1 (g • p) = (fibreEquiv hp hgp a).1 (g • p) := by
    rw [smul_apply, inv_smul_smul, fibreEquiv_apply]
  exact total_ext hgp hgp h

variable (τ) in
/-- The group acts continuously on the total space. -/
theorem continuous_smul_total : Continuous fun q : G × τ.AlgebraTotal => q.1 • q.2 := by
  refine continuous_iff_continuousAt.2 fun q₀ => ?_
  obtain ⟨U, hU, hx, σ, hσ, hσ'⟩ := τ.exists_section q₀.2.1
  have hV : IsOpen {q : G × τ.AlgebraTotal | q.2.1 ∈ U} := (isOpen_total hU).preimage continuous_snd
  refine ContinuousOn.continuousAt ?_ (hV.mem_nhds hx)
  have h : ContinuousOn (fun q : G × τ.AlgebraTotal =>
      τ.element (q.1 • σ q.2.1) (q.2.2.1 (σ q.2.1))) {q | q.2.1 ∈ U} :=
    (isQuotientMap_element τ).continuous.comp_continuousOn
      ((τ.continuous_smul.comp_continuousOn (continuous_fst.continuousOn.prodMk
        (hσ.comp ((continuous_total_proj τ).comp continuous_snd).continuousOn
          fun q hq => hq))).prodMk
        ((continuousOn_apply_section hU hσ hσ').comp continuous_snd.continuousOn fun q hq => hq))
  exact h.congr fun q hq => (congrArg (q.1 • ·) (element_apply (hσ' _ hq)).symm).trans
    (smul_element _ _ _)

variable (τ) in
/-- **The bundle of algebras of a twisting** is an equivariant bundle of algebras of compact
operators. -/
theorem isCompactAlgebraBundle : IsCompactAlgebraBundle G H τ.Fibre where
  exists_trivialization := τ.exists_trivialization_total
  exists_smul_eq := τ.exists_smul_total
  continuous_smul := τ.continuous_smul_total

end KTheory.CompactOperatorBundle

end
