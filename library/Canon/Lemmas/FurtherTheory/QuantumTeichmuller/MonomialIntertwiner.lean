import Canon.Lemmas.QuantumTeichmuller.Projective.Transfer

/-!
# Existence of the monomial intertwiner of a flip

Between irreducible representations of the Heisenberg algebras of two triangulations without
self-folded triangle that differ by a flip, with one central character and `ħ ≠ 0`, there is a
monomial intertwiner, and it is unique up to a phase.  Nothing is asked of the surface, which may
have boundary arcs.

## Main results

* `FareySet.IdealTriangulation.IsHeisenbergRepresentation.map_smul`: a central character is a
  function of the punctures and marked points.
* `FareySet.IdealTriangulation.exists_isHeisenbergRepresentation`: representations exist.
* `FareySet.IdealTriangulation.exists_isMonomialIntertwiner`: monomial intertwiners.
-/

open QuantumTeichmuller Cluster WeylSystem Module

noncomputable section

/-- A real number is zero if all its multiples have the phase one. -/
theorem Complex.eq_zero_of_forall_exp {a : ℝ}
    (h : ∀ t : ℝ, Complex.exp ((t * a : ℝ) * Complex.I) = 1) : a = 0 := by
  by_contra ha
  have h1 := h (Real.pi / a)
  rw [div_mul_cancel₀ _ ha, Complex.exp_pi_mul_I] at h1
  norm_num at h1

/-- A vector all whose multiples act by scalars is orthogonal to all vectors. -/
theorem WeylSystem.form_eq_zero_of_forall_smul_one {V H : Type*} [AddCommGroup V] [Module ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Nontrivial H] {ω : LinearMap.BilinForm ℝ V}
    {W : V → H →L[ℂ] H} (hW : WeylSystem ω W) {r : V}
    (h : ∀ t : ℝ, ∃ c : ℂ, W (t • r) = c • 1) (v : V) : ω r v = 0 := by
  refine neg_eq_zero.1 (Complex.eq_zero_of_forall_exp fun t => ?_)
  obtain ⟨c, hc⟩ := h t
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have e := hW.mul_comm_smul (t • r) v
  rw [hc, smul_one_mul, mul_smul_one] at e
  have hc0 : c • W v x ≠ 0 := by
    have h1 := hW.norm_map (t • r) (W v x)
    rw [hc, smul_apply, one_apply_eq_self, hW.norm_map] at h1
    rw [← norm_ne_zero_iff, h1]
    exact norm_ne_zero_iff.2 hx
  have e' := DFunLike.congr_fun e x
  simp only [smul_apply] at e'
  have := smul_left_injective ℂ hc0 ((one_smul ℂ _).trans e')
  rw [this]
  congr 3
  simp

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {T : IdealTriangulation G p cusp ι}
  [Fintype ι] {H H' : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] {ħ : ℝ} {lam : C → ℝ}
  {W : (ι → ℝ) → H →L[ℂ] H}

/-- A central character is a function of the punctures and marked points. -/
theorem IsHeisenbergRepresentation.map_smul (hW : T.IsHeisenbergRepresentation ħ lam W) (g : G)
    (d : C) : lam (g • d) = lam d := by
  classical
  by_cases hne : g • d = d
  · rw [hne]
  refine sub_eq_zero.1 (Complex.eq_zero_of_forall_exp fun t => ?_)
  have := hW.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have h0 : (fun e => ∑ c ∈ {g • d, d}, (if c = d then -t else t) * (T.cuspEndCount c e : ℝ)) =
      0 := funext fun e => by
    rw [Finset.sum_pair hne, if_neg hne, if_pos rfl, T.cuspEndCount_smul]
    simp
  have h := hW.map_center {g • d, d} (fun c => if c = d then -t else t) fun f =>
    Finset.sum_eq_zero fun e _ => mul_eq_zero_of_left (congrFun h0 e) _
  rw [h0, hW.map_zero, Finset.sum_pair hne, if_neg hne, if_pos rfl] at h
  rw [mul_sub, sub_eq_add_neg, ← neg_mul]
  exact (smul_left_injective ℂ hx ((one_smul ℂ x).trans (DFunLike.congr_fun h x))).symm

omit [Fintype ι] in
/-- A function of the punctures and marked points is the restriction of a functional to the vectors
of numbers of ends. -/
theorem exists_functional [Finite ι] (T : IdealTriangulation G p cusp ι)
    (hlam : ∀ (g : G) (d : C), lam (g • d) = lam d) :
    ∃ θ : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ d, θ (fun e => (T.cuspEndCount d e : ℝ)) = lam d := by
  have := T.finite_quotient_orbitRel
  have := Fintype.ofFinite (Quotient (MulAction.orbitRel G C))
  have hli : LinearIndependent ℝ fun (j : Quotient (MulAction.orbitRel G C)) e =>
      (T.cuspEndCount j.out e : ℝ) :=
    Fintype.linearIndependent_iff.2 fun r hr j =>
      congrFun (eq_zero_of_sum_cuspEndCount (T := T) existsUnique_mem_orbit_out r fun i => by
        simpa [Finset.sum_apply] using congrFun hr i) j
  obtain ⟨f, hf⟩ := ((Basis.span hli).constr ℝ fun j => lam j.out).exists_extend
  refine ⟨f, fun d => ?_⟩
  obtain ⟨j, ⟨g, rfl⟩, -⟩ := existsUnique_mem_orbit_out (G := G) d
  have := LinearMap.congr_fun hf (Basis.span hli j)
  rw [LinearMap.comp_apply, Basis.constr_basis, Submodule.subtype_apply, Basis.span_apply] at this
  simpa [T.cuspEndCount_smul, hlam] using this

/-- There is a functional with the values of a central character. -/
theorem IsHeisenbergRepresentation.exists_character (hW : T.IsHeisenbergRepresentation ħ lam W) :
    ∃ θ : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ d, θ (fun e => (T.cuspEndCount d e : ℝ)) = lam d :=
  T.exists_functional hW.map_smul

variable [DecidableEq ι]

/-- **Existence.**  A triangulation without self-folded triangle has representations with every
central character, also where there are boundary arcs. -/
theorem exists_isHeisenbergRepresentation (hħ : ħ ≠ 0) (hT : T.IsNondegenerate)
    (hlam : ∀ (g : G) (d : C), lam (g • d) = lam d) :
    ∃ (N : ℕ) (W : (ι → ℝ) → Schrodinger.L2 (Fin N) →L[ℂ] Schrodinger.L2 (Fin N)),
      T.IsHeisenbergRepresentation ħ lam W := by
  obtain ⟨θ, hθ⟩ := T.exists_functional hlam
  obtain ⟨N, -, W, hW⟩ := exists_dim_isCharacterSystem T.signedAdjacency_apply_eq_neg θ hħ
  exact ⟨N, W, hW.isHeisenbergRepresentation hT hθ⟩

/-- **Monomial intertwiners.**  The flips between triangulations without self-folded triangle have
monomial intertwiners of any two representations with the same central character, unique up to a
phase. -/
theorem exists_isMonomialIntertwiner [CompleteSpace H] [CompleteSpace H']
    {T' : IdealTriangulation G p cusp ι} {k : ι} {W' : (ι → ℝ) → H' →L[ℂ] H'} (hħ : ħ ≠ 0)
    (hT : T.IsNondegenerate) (hT' : T'.IsNondegenerate) (hk : T.IsFlip T' k)
    (hW : T.IsHeisenbergRepresentation ħ lam W) (hW' : T'.IsHeisenbergRepresentation ħ lam W') :
    ∃ K : H' ≃ₗᵢ[ℂ] H, T.IsMonomialIntertwiner k W W' K ∧
      ∀ K₂ : H' ≃ₗᵢ[ℂ] H, T.IsMonomialIntertwiner k W W' K₂ →
        ∃ z : Circle, ∀ x, K₂ x = (z : ℂ) • K x := by
  have := T.isFareyAction
  obtain ⟨θ, hθ⟩ := hW.exists_character
  have hsys := hW.isCharacterSystem hT hθ
  have hσ : T.signedAdjacency = Matrix.of T.adjacency := by
    ext i j
    exact hT.signedAdjacency_apply i j
  have hsys' := hW'.isCharacterSystem hT' (θ := θ ∘ₗ monomialMap T.signedAdjacency k) fun d => by
    rw [LinearMap.comp_apply, hσ, hk.monomialMap_cuspEndCount (isNondegenerate_iff.1 hT)
      (isNondegenerate_iff.1 hT'), hθ]
  obtain ⟨K, hK⟩ := hsys.exists_intertwines hħ hsys' (monomialMap_surjective T.signedAdjacency k)
    (fun u v => by
      rw [hk.signedAdjacency_eq]; exact xForm_monomialMap T.signedAdjacency_apply_eq_neg ħ u v)
    fun r _ => rfl
  have hiff := isMonomialIntertwiner_iff hT hsys hsys' hk
  exact ⟨K, (hiff K).2 hK, fun K₂ h₂ => hsys'.exists_phase hK ((hiff K₂).1 h₂)⟩

end IdealTriangulation

end FareySet
