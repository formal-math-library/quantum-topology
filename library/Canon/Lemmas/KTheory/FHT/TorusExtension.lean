/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Lie.CompactStrata.Centralizer

/-!
# The torus in an extension of a centraliser

Let a compact group `E` map onto the component of the centraliser of a torus point, with a
representation in which the kernel acts by scalars and which is faithful on the kernel.  The
preimage of the torus is commutative: the commutator of two of its elements is a scalar whose
order divides the degree, constant as one moves along the torus.  Two of its elements that are
conjugate in `E` are conjugate by an element whose image normalises the torus, and every element
of `E` is conjugate into it.

## Main results

* `LieStrata.IsCompactFrame.commute_torusLifts`: the preimage of the torus is commutative.
* `LieStrata.IsCompactFrame.exists_conj_normalizer`: conjugacy in it is that by normalisers.
* `LieStrata.IsCompactFrame.exists_conj_mem_torusLifts`: it meets every conjugacy class.
-/

open NormedSpace Module LieAlgebra
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LieStrata

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  {H : LieSubalgebra ℂ L} {b : LieAlgebra.Basis ι H} {n : Type*} [Fintype n] [DecidableEq n]
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {G : Submonoid (Matrix n n ℂ)} {τ : L →ₛₗ[starRingEnd ℂ] L}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
  {δ : Type*} [Fintype δ] [DecidableEq δ]

variable (b φ τ) in
/-- A compact group `E` maps onto the component of the centraliser of the torus point of `x` by
`p`, and the kernel acts by the scalars `χ` in the representation `W`, faithfully. -/
structure IsComponentExtension (x : ι → ℝ) (p : E →* Matrix n n ℂ) (χ : E → ℂ)
    (W : E →* Matrix δ δ ℂ) : Prop where
  /-- The projection is continuous. -/
  continuous_proj : Continuous p
  /-- The image is the component. -/
  range_proj : Set.range p = centralizerComponent φ τ (torusPoint b φ x)
  /-- The representation is continuous. -/
  continuous_rep : Continuous W
  /-- The kernel acts by scalars. -/
  twisted_rep : ∀ k, p k = 1 → W k = χ k • 1
  /-- The representation is faithful on the kernel. -/
  faithful : ∀ k, p k = 1 → W k = 1 → k = 1

namespace IsCompactFrame

variable {x : ι → ℝ} {p : E →* Matrix n n ℂ} {χ : E → ℂ} {W : E →* Matrix δ δ ℂ}
  (hE : IsComponentExtension b φ τ x p χ W)
  (hF : IsCompactFrame G φ b τ)

include hE

omit [DecidableEq ι] [IsTopologicalGroup E] [CompactSpace E] in
/-- The kernel is central. -/
theorem commute_of_map_eq_one {k : E} (hk : p k = 1) (e : E) : Commute k e := by
  have hp' : p k⁻¹ = 1 := by
    have h := map_mul p k⁻¹ k
    rw [inv_mul_cancel, map_one, hk, mul_one] at h
    exact h.symm
  have hWk : W k * W e = W e * W k := by
    rw [hE.twisted_rep k hk, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  have h := hE.faithful (k * e * k⁻¹ * e⁻¹)
    (by rw [map_mul, map_mul, map_mul, hk, hp', one_mul, mul_one, ← map_mul, mul_inv_cancel,
      map_one])
    (by
      rw [map_mul, map_mul, map_mul, hWk, Matrix.mul_assoc (W e), ← map_mul W k, mul_inv_cancel,
        map_one, Matrix.mul_one, ← map_mul, mul_inv_cancel, map_one])
  show k * e = e * k
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
  exact h

omit [DecidableEq ι] [IsTopologicalGroup E] [CompactSpace E] in
/-- The projection hits every element of the component. -/
theorem exists_map_eq {g : Matrix n n ℂ}
    (hg : g ∈ centralizerComponent φ τ (torusPoint b φ x)) : ∃ e, p e = g := by
  rw [← SetLike.mem_coe, ← hE.range_proj] at hg
  exact hg

omit [DecidableEq ι] [IsTopologicalGroup E] [CompactSpace E] in
/-- The values of the projection lie in the component. -/
theorem map_mem (e : E) : p e ∈ centralizerComponent φ τ (torusPoint b φ x) := by
  rw [← SetLike.mem_coe, ← hE.range_proj]
  exact ⟨e, rfl⟩

omit [DecidableEq ι] in
/-- **Lifts along a connected space commute.**  If the values of `f` commute with the image of `a`
and one lift of one value commutes with `a`, every lift of every value does. -/
theorem commute_of_preconnected {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    {f : Z → Matrix n n ℂ} (hf : Continuous f)
    (hmem : ∀ z, f z ∈ centralizerComponent φ τ (torusPoint b φ x)) {a : E}
    (ha : ∀ z, Commute (f z) (p a)) {z₀ : Z} {e₀ : E} (he₀ : p e₀ = f z₀) (hc : Commute e₀ a)
    {z : Z} {e : E} (he : p e = f z) : Commute e a := by
  let C : E → E := fun e => e * a * e⁻¹ * a⁻¹
  have hCc : Continuous C :=
    ((continuous_id.mul continuous_const).mul continuous_inv).mul continuous_const
  have hp : ∀ {z e}, p e = f z → p (C e) = 1 := fun {z e} he => by
    simp only [C, map_mul, he, (ha z).eq]
    rw [← he, mul_assoc (p a), ← map_mul p e, mul_inv_cancel, map_one, mul_one, ← map_mul,
      mul_inv_cancel, map_one]
  set S : Set (Matrix δ δ ℂ) := {M | ∃ c : ℂ, c ^ Fintype.card δ = 1 ∧ M = c • 1}
  have hSfin : S.Finite := by
    rcases Nat.eq_zero_or_pos (Fintype.card δ) with h0 | hpos
    · have : IsEmpty δ := Fintype.card_eq_zero_iff.1 h0
      exact Set.Subsingleton.finite fun _ _ _ _ => Subsingleton.elim _ _
    · refine ((Polynomial.nthRoots (Fintype.card δ) (1 : ℂ)).toFinset.finite_toSet.image
        fun c : ℂ => c • (1 : Matrix δ δ ℂ)).subset ?_
      rintro M ⟨c, hc, rfl⟩
      exact ⟨c, by simpa [Polynomial.mem_nthRoots hpos] using hc, rfl⟩
  have hCS : ∀ {z e}, p e = f z → W (C e) ∈ S := fun {z e} he => by
    refine ⟨χ (C e), ?_, hE.twisted_rep _ (hp he)⟩
    have hW : ∀ u : E, (W u).det * (W u⁻¹).det = 1 := fun u => by
      rw [← Matrix.det_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.det_one]
    have h := congrArg Matrix.det (hE.twisted_rep _ (hp he))
    rw [Matrix.det_smul, Matrix.det_one, mul_one] at h
    rw [← h]
    simp only [C, map_mul, Matrix.det_mul]
    linear_combination (W a).det * (W a⁻¹).det * hW e + hW a
  -- the values with a lift of a given commutator
  let V : Set (Matrix δ δ ℂ) → Set Z := fun T => f ⁻¹' (p '' (W ∘ C ⁻¹' T))
  have hVc : ∀ {T}, IsClosed T → IsClosed (V T) := fun hT =>
    (((hT.preimage (hE.continuous_rep.comp hCc)).isCompact.image hE.continuous_proj).isClosed).preimage
      hf
  have hcompl : (V {1})ᶜ = V (S \ {1}) := by
    ext z
    obtain ⟨e, he⟩ := exists_map_eq hE (hmem z)
    constructor
    · intro hz
      exact ⟨e, ⟨hCS he, fun h => hz ⟨e, h, he⟩⟩, he⟩
    · rintro ⟨e', ⟨-, he'⟩, hpe'⟩ ⟨e'', he'', hpe''⟩
      set k := e'⁻¹ * e'' with hkdef
      have hk : p k = 1 := by
        rw [map_mul, hpe'', ← hpe', ← map_mul, inv_mul_cancel, map_one]
      have hC : C e'' = C e' := by
        have hk' := commute_of_map_eq_one hE hk a
        rw [show e'' = e' * k by rw [hkdef, mul_inv_cancel_left]]
        simp only [C, mul_inv_rev, mul_assoc, ← mul_assoc k a, hk'.eq]
        simp only [← mul_assoc, mul_inv_cancel_right]
      exact he' (show W (C e') ∈ ({1} : Set (Matrix δ δ ℂ)) from hC ▸ he'')
  have hclopen : IsClopen (V {1}) :=
    ⟨hVc isClosed_singleton, isClosed_compl_iff.1 (hcompl ▸ hVc (hSfin.subset Set.sdiff_subset).isClosed)⟩
  have hC0 : C e₀ = 1 := by
    simp only [C, hc.eq, mul_inv_cancel_right, mul_inv_cancel]
  have hz₀ : z₀ ∈ V {1} := ⟨e₀, by simp [hC0], he₀⟩
  have hzV : z ∈ V {1} := by
    rw [hclopen.eq_univ ⟨z₀, hz₀⟩]
    trivial
  by_cases h1 : W (C e) = 1
  · have h2 := hE.faithful _ (hp he) h1
    show e * a = a * e
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h2
    exact h2
  · have : z ∈ (V {1})ᶜ := hcompl ▸ (⟨e, ⟨hCS he, h1⟩, he⟩ : z ∈ V (S \ {1}))
    exact absurd hzV this

omit [DecidableEq ι] [IsTopologicalGroup E] [CompactSpace E] in
include hF in
/-- The projection of an inverse is the adjugate. -/
theorem map_inv_eq_adjugate (e : E) : p e⁻¹ = (p e).adjugate :=
  left_inv_eq_right_inv (by rw [← map_mul, inv_mul_cancel, map_one])
    (hF.mul_adjugate (hF.centralizerComponent_le _ (map_mem hE e)))

omit hE in
/-- The preimage of the torus. -/
def torusLifts (p : E →* Matrix n n ℂ) : Subgroup E where
  carrier := {e | ∃ z, p e = torusPoint b φ z}
  one_mem' := ⟨0, by rw [map_one, torusPoint_zero]⟩
  mul_mem' := by
    rintro e e' ⟨z, hz⟩ ⟨z', hz'⟩
    exact ⟨z + z', by rw [map_mul, hz, hz', ← hF.torusPoint_add]⟩
  inv_mem' := by
    rintro e ⟨z, hz⟩
    refine ⟨-z, left_inv_eq_right_inv (a := p e) ?_ ?_⟩
    · rw [← map_mul, inv_mul_cancel, map_one]
    · rw [hz, ← hF.torusPoint_add, add_neg_cancel, torusPoint_zero]

omit [DecidableEq ι] in
/-- **The preimage of the torus is commutative.** -/
theorem commute_torusLifts {e e' : E} (he : e ∈ hF.torusLifts p) (he' : e' ∈ hF.torusLifts p) :
    Commute e e' := by
  obtain ⟨z, hz⟩ := he
  obtain ⟨z', hz'⟩ := he'
  refine commute_of_preconnected hE (f := torusPoint b φ) continuous_torusPoint
    (hF.torusPoint_mem_centralizerComponent x) (fun w => ?_) (z₀ := 0) (e₀ := 1)
    (by rw [map_one, torusPoint_zero]) (Commute.one_left e') hz
  rw [hz']
  show torusPoint b φ w * torusPoint b φ z' = torusPoint b φ z' * torusPoint b φ w
  rw [← hF.torusPoint_add, ← hF.torusPoint_add, add_comm]

variable [IsKilling ℂ L] [FiniteDimensional ℂ L]

/-- **Fusion**: elements over the torus that are conjugate are conjugate by an element whose image
normalises the torus. -/
theorem exists_conj_normalizer [T2Space E] {t t' g : E} (ht : t ∈ hF.torusLifts p)
    (ht' : t' ∈ hF.torusLifts p) (hg : g * t * g⁻¹ = t') :
    ∃ (m : E) (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)),
      (∀ z, p m * torusDir b φ z * (p m).adjugate = torusDir b φ (A z)) ∧ m * t * m⁻¹ = t' := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  set a := torusPoint b φ x
  set C : Submonoid E := Submonoid.centralizer {t'}
  set S : Submonoid (Matrix n n ℂ) := C.map p
  have hSK : S ≤ centralizerComponent φ τ a := by
    rintro _ ⟨c, -, rfl⟩
    exact map_mem hE c
  have hScpt : IsCompact (S : Set (Matrix n n ℂ)) := by
    refine (IsClosed.isCompact ?_).image hE.continuous_proj
    have : (C : Set E) = {e | t' * e = e * t'} := by
      ext e
      simp [C, Set.mem_centralizer_iff]
    rw [this]
    exact isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
  have hSinv : ∀ y ∈ S, y.adjugate ∈ S := by
    rintro _ ⟨c, hc, rfl⟩
    refine ⟨c⁻¹, ?_, hF.map_inv_eq_adjugate hE c⟩
    rw [SetLike.mem_coe, Submonoid.mem_centralizer_iff] at hc ⊢
    intro m hm
    exact Commute.inv_right (hc m hm)
  have hexp : ∀ y, τ y = y → (∀ M ∈ ({a, p t'} : Set (Matrix n n ℂ)), Commute M (φ y)) →
      exp (φ y) ∈ S := by
    intro y hy hc
    have hmem : ∀ s : ℝ, exp (s • φ y) ∈ centralizerComponent φ τ a :=
      hF.mem_lieAlgebra_centralizerComponent.2 ⟨y, hy, hc a (Or.inl rfl), rfl⟩
    obtain ⟨e, he⟩ := exists_map_eq hE (hmem 1)
    refine ⟨e, ?_, by rw [he, one_smul]⟩
    rw [SetLike.mem_coe, Submonoid.mem_centralizer_iff]
    rintro m rfl
    exact (commute_of_preconnected hE (f := fun s : ℝ => exp (s • φ y))
      (exp_continuous.comp (continuous_id.smul continuous_const)) hmem
      (fun s => ((hc (p m) (Or.inr rfl)).smul_right s).exp_right.symm) (z₀ := 0) (e₀ := 1)
      (by simp) (Commute.one_left m) he).symm
  obtain ⟨z, hz⟩ := ht
  obtain ⟨z', hz'⟩ := ht'
  obtain ⟨u, hu⟩ := hF.alcoveSystem.exists_simple_eq fun _ => 1
  have hreg : ∀ α ∈ rootForms b, α u ≠ 0 := fun α hα =>
    hF.alcoveSystem.apply_ne_zero_of_pos (fun i => by rw [hu]; norm_num) hα
  have hgK := map_mem hE g
  have hgG := hF.centralizerComponent_le _ hgK
  obtain ⟨e, he, heτ⟩ := hF.exists_adjoint hgG
  set w := (((2 * Real.pi : ℝ) : ℂ) * Complex.I) • cartanVec b u with hw
  have hwφ : φ w = torusDir b φ u := (torusDir_eq u).symm
  have hPw : ∀ M ∈ ({a, p t'} : Set (Matrix n n ℂ)), Commute M (φ (e w)) := by
    rintro M (rfl | rfl) <;> rw [he, hwφ]
    · have h : Commute (p g * torusPoint b φ x * (p g).adjugate)
          (p g * torusDir b φ u * (p g).adjugate) :=
        hF.commute_conj hgG (hF.commute_torusDir x u).exp_left
      rwa [hF.conj_eq_self_of_commute hgG (commute_of_mem_centralizerComponent hgK)] at h
    · rw [show p t' = p g * p t * (p g).adjugate by
        rw [← hg, map_mul, map_mul, hF.map_inv_eq_adjugate hE], hz]
      exact hF.commute_conj hgG (hF.commute_torusDir z u).exp_left
  obtain ⟨_, ⟨h, hh, rfl⟩, r', hr'⟩ := hF.exists_conj_torusDir_of_submonoid (P := {a, p t'}) hScpt
    (hSK.trans (hF.centralizerComponent_le _)) hSinv
    (fun y hy M hM => by
      obtain ⟨c, hc, rfl⟩ := hy
      rcases hM with rfl | rfl
      · exact commute_of_mem_centralizerComponent (map_mem hE c)
      · show p t' * p c = p c * p t'
        rw [← map_mul, ← map_mul, (Submonoid.mem_centralizer_iff.1 hc) t' rfl])
    hexp
    (by
      rintro M (rfl | rfl) v
      · exact (hF.commute_torusDir x v).exp_left
      · rw [hz']
        exact (hF.commute_torusDir z' v).exp_left)
    (by rw [heτ, hw, hF.conj_smul_cartanVec]) hPw
  have hmG : p (h * g) ∈ G := hF.centralizerComponent_le _ (map_mem hE _)
  obtain ⟨A, -, hA⟩ := hF.exists_normalizer_of_conj_regular hmG hreg (r' := r') (by
    rw [← hr', he, hwφ, map_mul, Matrix.adjugate_mul_distrib]
    simp only [mul_assoc])
  refine ⟨h * g, A, hA, ?_⟩
  rw [mul_inv_rev, show h * g * t * (g⁻¹ * h⁻¹) = h * (g * t * g⁻¹) * h⁻¹ by simp only [mul_assoc],
    hg, ← (Submonoid.mem_centralizer_iff.1 hh) t' rfl, mul_inv_cancel_right]

omit [DecidableEq ι] [IsTopologicalGroup E] [CompactSpace E] in
/-- **The preimage of the torus meets every conjugacy class.** -/
theorem exists_conj_mem_torusLifts (e : E) : ∃ g : E, g * e * g⁻¹ ∈ hF.torusLifts p := by
  obtain ⟨k, hk, z, hkz⟩ := hF.exists_conj_torusPoint_centralizerComponent
    (c := torusPoint b φ x) (fun v => (hF.commute_torusDir x v).exp_left) (map_mem hE e)
  obtain ⟨d, hd⟩ := exists_map_eq hE hk
  have hkG := hF.centralizerComponent_le _ hk
  refine ⟨d⁻¹, z, ?_⟩
  rw [inv_inv, map_mul, map_mul, hF.map_inv_eq_adjugate hE, hd, ← hkz]
  simp only [mul_assoc, hF.adjugate_mul hkG, mul_one, ← mul_assoc k.adjugate k, one_mul]

end IsCompactFrame

end LieStrata
