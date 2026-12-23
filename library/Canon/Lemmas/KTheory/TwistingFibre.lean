/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.Twisting
import Canon.Lemmas.KTheory.Frames

/-!
# The fibres of a twisting

For a twisting with bundle of frames `P` over `X`: the projection is surjective; two unitary
operators move a frame to the same frame exactly when they differ by a scalar, so that each
fibre is a copy of the projective unitary group; and the evaluation at a frame `p` identifies
the functions `a` on the fibre through `p` with `a (q u) = u⁻¹ a(q) u` with the operators of the
Hilbert space, so that the fibre of the bundle of algebras is a copy of the algebra of
operators.  Sections of a twisting over a compact space can be multiplied by continuous
functions on the space.
-/

namespace KTheory

namespace CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P]

variable [ContinuousSMul G X] (τ : CompactOperatorBundle G X H P)

/-- Near each point a twisting has a continuous section of its bundle of frames. -/
theorem exists_section (x : X) : ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ σ : X → P,
    ContinuousOn σ U ∧ ∀ y ∈ U, τ.proj (σ y) = y := by
  classical
  obtain ⟨U, hU, hx, φ, hφ₁, -⟩ := τ.exists_trivialization x
  refine ⟨U, hU, hx, fun y => if h : y ∈ U then (φ.symm (⟨y, h⟩, Frame.one)).1
    else (φ.symm (⟨x, hx⟩, Frame.one)).1, ?_, fun y hy => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp (φ.symm.continuous.comp
      (continuous_id.prodMk (continuous_const (y := (Frame.one : Frame H)))))).congr fun y => ?_
    simp only [Set.domRestrict_apply, dif_pos y.2, Function.comp_apply, id_eq]
  · simp only [dif_pos hy]
    rw [← hφ₁, φ.apply_symm_apply]

/-- The bundle of frames of a twisting maps onto the base. -/
theorem surjective_proj : Function.Surjective τ.proj := fun x => by
  obtain ⟨U, -, hx, σ, -, hσ⟩ := τ.exists_section x
  exact ⟨σ x, hσ x hx⟩

/-- The unitary group permutes each fibre of the bundle of frames transitively. -/
theorem exists_act_eq (p q : P) (h : τ.proj p = τ.proj q) : ∃ u, τ.act p u = q := by
  obtain ⟨U, -, hx, φ, hφ₁, hφ₂⟩ := τ.exists_trivialization (τ.proj p)
  have hq : q ∈ τ.proj ⁻¹' U := Set.mem_preimage.2 (h ▸ hx)
  obtain ⟨u, hu⟩ := Frame.exists_act_eq (φ ⟨p, hx⟩).2 (φ ⟨q, hq⟩).2
  have hm : τ.act p u ∈ τ.proj ⁻¹' U := by rwa [Set.mem_preimage, τ.proj_act]
  refine ⟨u, congrArg Subtype.val (φ.injective (a₁ := ⟨τ.act p u, hm⟩) (a₂ := ⟨q, hq⟩)
    (Prod.ext (Subtype.ext ?_) ((hφ₂ ⟨p, hx⟩ u hm).trans hu)))⟩
  rw [hφ₁, hφ₁, τ.proj_act, h]

/-- The unitary operators that fix a frame are the scalars. -/
theorem act_eq_self_iff (p : P) (u : unitary (H →L[ℂ] H)) :
    τ.act p u = p ↔ ∃ z : ℂ, (u : H →L[ℂ] H) = z • (1 : H →L[ℂ] H) := by
  obtain ⟨U, -, hx, φ, hφ₁, hφ₂⟩ := τ.exists_trivialization (τ.proj p)
  have hm : τ.act p u ∈ τ.proj ⁻¹' U := by rwa [Set.mem_preimage, τ.proj_act]
  rw [← Frame.act_eq_self_iff (φ ⟨p, hx⟩).2 u, ← hφ₂ ⟨p, hx⟩ u hm]
  refine ⟨fun h => ?_, fun h => congrArg Subtype.val (φ.injective (a₁ := ⟨τ.act p u, hm⟩)
    (a₂ := ⟨p, hx⟩) (Prod.ext (Subtype.ext ?_) h))⟩
  · exact congrArg (fun r => (φ r).2) (Subtype.ext h)
  · rw [hφ₁, hφ₁, τ.proj_act]

/-- The projection of the bundle of frames is an open map. -/
theorem isOpenMap_proj : IsOpenMap τ.proj := fun W hW => by
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨U, hU, hx, φ, hφ₁, -⟩ := τ.exists_trivialization (τ.proj p)
  have hW' : IsOpen ((Prod.fst : U × Frame H → U) '' (φ '' (Subtype.val ⁻¹' W))) :=
    isOpenMap_fst _ (φ.isOpenMap _ (hW.preimage continuous_subtype_val))
  refine ⟨Subtype.val '' _, ?_, hU.isOpenMap_subtype_val _ hW',
    ⟨_, ⟨_, ⟨⟨p, hx⟩, hp, rfl⟩, rfl⟩, hφ₁ ⟨p, hx⟩⟩⟩
  rintro _ ⟨_, ⟨_, ⟨r, hr, rfl⟩, rfl⟩, rfl⟩
  exact ⟨r.1, hr, (hφ₁ r).symm⟩

/-- A map to the preimage of the domain of a trivialization is moved continuously by a
continuous family of unitary operators. -/
theorem continuous_act_of_trivialization {U : Set X} (φ : τ.proj ⁻¹' U ≃ₜ U × Frame H)
    (hφ₁ : ∀ p, ((φ p).1 : X) = τ.proj p.1)
    (hφ₂ : ∀ (p : τ.proj ⁻¹' U) (u : unitary (H →L[ℂ] H)) (h : τ.act p.1 u ∈ τ.proj ⁻¹' U),
      (φ ⟨τ.act p.1 u, h⟩).2 = (φ p).2.act u)
    {Y : Type*} [TopologicalSpace Y] {f : Y → τ.proj ⁻¹' U} {g : Y → unitary (H →L[ℂ] H)}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun y => τ.act (f y).1 (g y) := by
  have hm : ∀ y, τ.act (f y).1 (g y) ∈ τ.proj ⁻¹' U := fun y => by
    rw [Set.mem_preimage, τ.proj_act]
    exact (f y).2
  have he : ∀ y, φ ⟨_, hm y⟩ = ((φ (f y)).1, (φ (f y)).2.act (g y)) := fun y =>
    Prod.ext (Subtype.ext (by rw [hφ₁, hφ₁, τ.proj_act])) (hφ₂ (f y) (g y) (hm y))
  have hF : Continuous fun y => φ (f y) := φ.continuous.comp hf
  have hS : Continuous fun y => (φ (f y)).2.act (g y) :=
    Continuous.comp (f := fun y => ((φ (f y)).2, g y))
      (g := fun q : Frame H × unitary (H →L[ℂ] H) => q.1.act q.2) Frame.continuous_act₂
      (hF.snd.prodMk hg)
  have hP : Continuous fun y => ((φ (f y)).1, (φ (f y)).2.act (g y)) := hF.fst.prodMk hS
  have hc : Continuous fun y => (φ.symm ((φ (f y)).1, (φ (f y)).2.act (g y))).1 :=
    continuous_subtype_val.comp (φ.symm.continuous.comp hP)
  exact hc.congr fun y => by rw [← he y, φ.symm_apply_apply]

/-- The unitary group, with the norm topology, acts jointly continuously on the frames. -/
theorem continuous_act : Continuous fun q : P × unitary (H →L[ℂ] H) => τ.act q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun q₀ => ?_
  obtain ⟨U, hU, hx, φ, hφ₁, hφ₂⟩ := τ.exists_trivialization (τ.proj q₀.1)
  have hV : IsOpen {q : P × unitary (H →L[ℂ] H) | q.1 ∈ τ.proj ⁻¹' U} :=
    (hU.preimage τ.continuous_proj).preimage continuous_fst
  refine ContinuousOn.continuousAt ?_ (hV.mem_nhds (x := q₀) hx)
  rw [continuousOn_iff_continuous_domRestrict]
  exact τ.continuous_act_of_trivialization φ hφ₁ hφ₂
    (f := fun q : {q : P × unitary (H →L[ℂ] H) | q.1 ∈ τ.proj ⁻¹' U} => ⟨q.1.1, q.2⟩)
    (g := fun q => q.1.2)
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
    (continuous_snd.comp continuous_subtype_val)

/-- Each fibre of the bundle of frames is homeomorphic to the projective unitary group,
compatibly with the right action. -/
theorem exists_homeomorph_fibre (x : X) :
    ∃ φ : τ.proj ⁻¹' {x} ≃ₜ Frame H, ∀ (p : τ.proj ⁻¹' {x}) (u : unitary (H →L[ℂ] H)),
      φ ⟨τ.act p.1 u, (τ.proj_act p.1 u).trans p.2⟩ = (φ p).act u := by
  obtain ⟨U, -, hx, φ, hφ₁, hφ₂⟩ := τ.exists_trivialization x
  have hm : ∀ p : τ.proj ⁻¹' {x}, p.1 ∈ τ.proj ⁻¹' U := fun p => by
    rw [Set.mem_preimage, (p.2 : τ.proj p.1 = x)]
    exact hx
  have hi : Continuous fun p : τ.proj ⁻¹' {x} => φ ⟨p.1, hm p⟩ :=
    φ.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hj : Continuous fun ψ : Frame H => (φ.symm (⟨x, hx⟩, ψ)).1 :=
    continuous_subtype_val.comp (φ.symm.continuous.comp (continuous_const.prodMk continuous_id))
  have hk : ∀ ψ : Frame H, (φ.symm (⟨x, hx⟩, ψ)).1 ∈ τ.proj ⁻¹' {x} := fun ψ =>
    (hφ₁ _).symm.trans (by rw [φ.apply_symm_apply])
  refine ⟨{
    toFun := fun p => (φ ⟨p.1, hm p⟩).2
    invFun := fun ψ => ⟨(φ.symm (⟨x, hx⟩, ψ)).1, hk ψ⟩
    left_inv := fun p => ?_
    right_inv := fun ψ => ?_
    continuous_toFun := hi.snd
    continuous_invFun := hj.subtype_mk hk }, fun p u => hφ₂ ⟨p.1, hm p⟩ u _⟩
  · have he : ((⟨x, hx⟩ : U), (φ ⟨p.1, hm p⟩).2) = φ ⟨p.1, hm p⟩ :=
      Prod.ext (Subtype.ext (((hφ₁ ⟨p.1, hm p⟩).trans (p.2 : τ.proj p.1 = x)).symm)) rfl
    exact Subtype.ext (by simp only [he, φ.symm_apply_apply])
  · simp only [Subtype.coe_eta, φ.apply_symm_apply]

/-- Two unitary operators move a frame to the same frame exactly when they differ by a scalar:
the fibres of the bundle of frames are copies of the projective unitary group. -/
theorem act_eq_act_iff (p : P) (u v : unitary (H →L[ℂ] H)) :
    τ.act p u = τ.act p v ↔ ∃ z : ℂ, (u : H →L[ℂ] H) = z • (v : H →L[ℂ] H) := by
  have hv : (v : H →L[ℂ] H) * star (v : H →L[ℂ] H) = 1 := Unitary.mul_star_self_of_mem v.2
  have hv' : star (v : H →L[ℂ] H) * v = 1 := Unitary.star_mul_self_of_mem v.2
  have key : τ.act p u = τ.act p v ↔ τ.act p (u * star v) = p := by
    constructor
    · intro h
      rw [← τ.act_mul, h, τ.act_mul, Unitary.mul_star_self, τ.act_one]
    · intro h
      have h2 := congrArg (fun q => τ.act q v) h
      simp only [τ.act_mul, mul_assoc, Unitary.star_mul_self, mul_one] at h2
      exact h2
  rw [key, τ.act_eq_self_iff]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have h2 := congrArg (fun S : H →L[ℂ] H => S * v) hz
    simp only [Submonoid.coe_mul, Unitary.coe_star, mul_assoc, hv', mul_one, smul_mul_assoc,
      one_mul] at h2
    exact h2
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [Submonoid.coe_mul, Unitary.coe_star, hz, smul_mul_assoc, hv]

/-- The unitary scalars fix every frame. -/
theorem act_eq_self_of_eq_smul_one (p : P) (u : unitary (H →L[ℂ] H)) (z : ℂ)
    (h : (u : H →L[ℂ] H) = z • (1 : H →L[ℂ] H)) : τ.act p u = p :=
  (τ.act_eq_self_iff p u).2 ⟨z, h⟩

/-- The action of the unitary group on the frames of a twisting is not free when the Hilbert
space is not zero: the operator `-1` fixes every frame.  So a principal bundle for the unitary
group is not the bundle of frames of a twisting. -/
theorem exists_ne_one_act_eq_self :
    ∃ u : unitary (H →L[ℂ] H), u ≠ 1 ∧ ∀ p, τ.act p u = p := by
  refine ⟨-1, fun h => ?_, fun p => τ.act_eq_self_of_eq_smul_one p (-1) (-1) ?_⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have h2 := congrArg (fun u : unitary (H →L[ℂ] H) => (u : H →L[ℂ] H) v) h
    simp only [Unitary.coe_neg, OneMemClass.coe_one, neg_apply, one_apply_eq_self] at h2
    have h3 : (2 : ℂ) • v = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h2]
      exact neg_add_cancel v
    exact hv ((smul_eq_zero.1 h3).resolve_left two_ne_zero)
  · rw [Unitary.coe_neg, OneMemClass.coe_one, neg_smul, one_smul]

/-- The evaluation at a frame `p` identifies the fibre over `τ.proj p` of the bundle of algebras
with the algebra of the operators of `H`: each operator `T` is the value at `p` of exactly one
function `a` on the fibre with `a (q u) = u⁻¹ a(q) u`. -/
theorem existsUnique_fibre_function (p : P) (T : H →L[ℂ] H) :
    ∃! a : {q : P // τ.proj q = τ.proj p} → (H →L[ℂ] H), a ⟨p, rfl⟩ = T ∧
      ∀ (q : {q : P // τ.proj q = τ.proj p}) (u : unitary (H →L[ℂ] H)),
        a ⟨τ.act q.1 u, (τ.proj_act q.1 u).trans q.2⟩ = star (u : H →L[ℂ] H) * a q * u := by
  classical
  have hex : ∀ q : {q : P // τ.proj q = τ.proj p}, ∃ u, τ.act p u = q.1 :=
    fun q => τ.exists_act_eq p q.1 q.2.symm
  have hwd : ∀ (q : {q : P // τ.proj q = τ.proj p}) (w : unitary (H →L[ℂ] H)),
      τ.act p w = q.1 → star ((hex q).choose : H →L[ℂ] H) * T * (hex q).choose =
        star (w : H →L[ℂ] H) * T * w := fun q w hw => by
    obtain ⟨z, hz⟩ := (τ.act_eq_act_iff p _ w).1 ((hex q).choose_spec.trans hw.symm)
    exact star_mul_mul_eq_of_eq_smul hz T
  refine ⟨fun q => star ((hex q).choose : H →L[ℂ] H) * T * (hex q).choose, ⟨?_, ?_⟩, ?_⟩
  · have h := hwd ⟨p, rfl⟩ 1 (τ.act_one p)
    simp only [OneMemClass.coe_one, star_one, one_mul, mul_one] at h
    exact h
  · intro q u
    have h := hwd ⟨τ.act q.1 u, (τ.proj_act q.1 u).trans q.2⟩ ((hex q).choose * u)
      (by rw [← τ.act_mul, (hex q).choose_spec])
    change star ((hex ⟨τ.act q.1 u, _⟩).choose : H →L[ℂ] H) * T * (hex ⟨τ.act q.1 u, _⟩).choose = _
    rw [h]
    simp only [Submonoid.coe_mul, star_mul, mul_assoc]
  · rintro a ⟨ha, hau⟩
    funext q
    have h := hau ⟨p, rfl⟩ (hex q).choose
    rw [ha] at h
    rw [← h]
    congr 1
    exact Subtype.ext (hex q).choose_spec.symm

/-- The sections of a twisting form a module over the bounded continuous functions of the base:
the product of a section with a bounded continuous function on `X` is a section. -/
theorem smul_comp_proj_mem_sectionAlgebra (φ : X → ℂ) (hφ : Continuous φ) (C : ℝ)
    (hC : ∀ x, ‖φ x‖ ≤ C) {f : P → H →L[ℂ] H} (hf : f ∈ τ.sectionAlgebra) :
    (fun p => φ (τ.proj p) • f p) ∈ τ.sectionAlgebra := by
  obtain ⟨hfc, hc, he, hv⟩ := hf
  refine ⟨(hφ.comp τ.continuous_proj).smul hfc, fun p => (hc p).smul _, fun p u => ?_,
    fun ε hε => ?_⟩
  · simp only [τ.proj_act, he, mul_smul_comm, smul_mul_assoc]
  · obtain ⟨K, hK, h⟩ := hv (ε / (|C| + 1)) (div_pos hε (by positivity))
    refine ⟨K, hK, fun p hp => ?_⟩
    calc ‖φ (τ.proj p) • f p‖ = ‖φ (τ.proj p)‖ * ‖f p‖ := norm_smul _ _
      _ ≤ (|C| + 1) * ‖f p‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact (hC _).trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
      _ < (|C| + 1) * (ε / (|C| + 1)) := by
          exact mul_lt_mul_of_pos_left (h p hp) (by positivity)
      _ = ε := by field_simp

/-- If a section vanishing at infinity has norm one everywhere, then the base is compact. -/
theorem compactSpace_of_norm_eq_one (f : τ.sectionAlgebra) (h : ∀ p, ‖f.1 p‖ = 1) :
    CompactSpace X := by
  obtain ⟨K, hK, hK'⟩ := f.2.2.2.2 1 one_pos
  have hall : ∀ x, x ∈ K := fun x => by
    obtain ⟨p, rfl⟩ := τ.surjective_proj x
    by_contra hp
    exact (hK' p hp).ne (h p)
  exact ⟨by rwa [← Set.eq_univ_of_forall hall]⟩

/-- The translate by an element `g` of the group of a section that vanishes off a set `K` of
the base vanishes off the set `g K`: the group moves the sections along its action on the
base. -/
theorem translate_apply_eq_zero (g : G) (f : τ.sectionAlgebra) (K : Set X)
    (h : ∀ p, τ.proj p ∉ K → f.1 p = 0) (p : P) (hp : τ.proj p ∉ (fun x => g • x) '' K) :
    (τ.translate g f).1 p = 0 := by
  refine h (g⁻¹ • p) fun hK => hp ⟨_, hK, ?_⟩
  change g • τ.proj (g⁻¹ • p) = τ.proj p
  rw [τ.proj_smul, smul_inv_smul]

end CompactOperatorBundle

end KTheory
