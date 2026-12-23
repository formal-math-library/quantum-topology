import Canon.Lemmas.LambdaLattice.VertexLevels
import Canon.Lemmas.FurtherTheorems.IndexFour.IndexTwo
import Canon.Lemmas.FurtherTheorems.IndexFour.Pair
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.Position
import Canon.Subfactor.Index.Proofs
import Canon.Subfactor.SmallIndex.Proofs.IndexFiveQuarter.DepthTwo.Intermediate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The subfactors of index four with a diagram of type `D`

In an extended or infinite diagram of type `D` the base is an end, and its neighbour has a second
end next to it. For a subfactor `N ⊆ M` of index four with such a principal graph this second end is
a second projection of trace `1 / 4` in `N' ∩ M₁`, and there is an intermediate factor `P` with
`[P : N] = [M : P] = 2`. So there are two involutions `σ` and `τ` of `P` such that `N` is the fixed
algebra of `σ` and `M` is the crossed product of `P` by `τ`.

## Main results

* `FurtherTheorems.IndexFour.exists_intermediate_of_index_four`: an intermediate factor from a second
  projection of trace `1 / 4`.
* `FurtherTheorems.IndexFour.exists_intermediate_of_isEnd`: an intermediate factor from two ends of the
  principal graph.
* `FurtherTheorems.IndexFour.exists_isDihedralPair`: the structure of the subfactor.
-/

open LambdaLattice PointedGraph SmallIndexSubfactors Subfactor Subfactor.Tower
open scoped ENNReal

namespace FurtherTheorems.IndexFour

open Subfactor.Normalizer
open VonNeumannAlgebra (jonesIndex)

/-! ### An intermediate factor -/

/-- The value `4 cos² (π / n)` is `1` or at least `2`. -/
theorem four_mul_cos_sq_eq_one_or_two_le {n : ℕ} (hn : 3 ≤ n) :
    4 * Real.cos (Real.pi / n) ^ 2 = 1 ∨ 2 ≤ 4 * Real.cos (Real.pi / n) ^ 2 := by
  obtain rfl | hn := hn.eq_or_lt
  · left
    rw [Nat.cast_ofNat, Real.cos_pi_div_three]
    norm_num
  · right
    have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hpi := Real.pi_pos
    have h1 : Real.cos (Real.pi / 4) ≤ Real.cos (Real.pi / n) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by gcongr)
    have h2 : 0 ≤ Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
    have h3 := pow_le_pow_left₀ h2 h1 2
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt zero_le_two] at h3
    linarith

/-- **A second projection of trace a quarter gives an intermediate factor.** -/
theorem exists_intermediate_of_index_four {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {L : ℕ → VonNeumannAlgebra H} {e : ℕ → H →L[ℂ] H}
    {tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ}
    (h : IsAlgebraicJonesTower (fun k => (L k).toStarSubalgebra) e tr)
    (hfac : ∀ k, (L k).IsIIOneFactor) (htr : ∀ k, (L k).IsTrace fun x => tr x)
    (hirr : IsIrreducible (L 0) (L 1)) (hidx : jonesIndex (L 0) (L 1) = 4) {p : H →L[ℂ] H}
    (hp : p ∈ relativeCommutant (L 0).toStarSubalgebra (L 2).toStarSubalgebra)
    (hpp : IsStarProjection p) (htp : tr p = tr (e 1)) (hne : p ≠ e 1) :
    ∃ Q : VonNeumannAlgebra H, Q.IsIIOneFactor ∧ L 0 ≤ Q ∧ Q ≤ L 1 ∧ jonesIndex (L 0) Q = 2 ∧
      jonesIndex Q (L 1) = 2 := by
  obtain ⟨m, hm, hmp⟩ := exists_isNormalizing_of_tr_eq h (hfac 2).1 (htr 2) hirr hp hpp htp
  obtain ⟨w, hw, hww, hw0⟩ : ∃ w, IsNormalizing (fun k => (L k).toStarSubalgebra) w ∧
      w ^ 2 ∈ L 0 ∧ w ∉ L 0 := by
    classical
    have hex := hm.exists_pow_mem h (exists_eq_smul_one_of_commute hirr)
    obtain ⟨k, hk1, hmk, hmin⟩ : ∃ k, 1 ≤ k ∧ m ^ k ∈ L 0 ∧ ∀ i, 1 ≤ i → i < k → m ^ i ∉ L 0 :=
      ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
        fun i hi hik hmem => Nat.find_min hex hik ⟨hi, hmem⟩⟩
    have hm0 : m ∉ L 0 := fun hmem => hne <| by
      rw [← hmp, proj, ← h.e_commute 0 hmem, mul_assoc, hm.coisometry, mul_one]
    have hk2 : 2 ≤ k := by
      by_contra hlt
      obtain rfl : k = 1 := by omega
      rw [pow_one] at hmk
      exact hm0 hmk
    rcases hk2.eq_or_lt with rfl | hk3
    · exact ⟨m, hm, hmk, hm0⟩
    obtain ⟨-, Q, hQ, hQ0, hQM, -, -, hQidx⟩ :=
      exists_intermediate h (hfac 0) (hfac 1) (htr 1) hirr hm hk1 hmk hmin
    have hk0 : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    have hfin : jonesIndex Q (L 1) ≠ ⊤ := fun htop => by
      rw [htop, hidx, ENNReal.top_mul (by exact_mod_cast (show k ≠ 0 by omega))] at hQidx
      exact ENNReal.ofNat_ne_top hQidx
    have hval : jonesIndex Q (L 1) = ENNReal.ofReal (4 / k) := by
      rw [← ENNReal.ofReal_toReal hfin]
      congr 1
      have h1 := congrArg ENNReal.toReal hQidx
      rw [hidx, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast] at h1
      rw [h1]
      field_simp
    have hlt : (4 : ℝ) / k < 2 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    have hlt4 : jonesIndex Q (L 1) < 4 := by
      rw [hval, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by linarith)
    obtain ⟨n, hn, hcos⟩ := VonNeumannAlgebra.jonesIndex_eq_four_mul_cos_sq_of_lt_four_proved Q
      (L 1) hQ (hfac 1) hQM hlt4
    rw [hval, ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)] at hcos
    have h1 := (four_mul_cos_sq_eq_one_or_two_le hn).resolve_right (by linarith)
    rw [h1, div_eq_one_iff_eq (by linarith)] at hcos
    obtain rfl : k = 4 := by exact_mod_cast hcos.symm
    exact ⟨m ^ 2, hm.pow 2, by rwa [← pow_mul], hmin 2 one_le_two (by norm_num)⟩
  obtain ⟨-, Q, hQ, hQ0, hQM, -, -, hQidx⟩ :=
    exists_intermediate h (hfac 0) (hfac 1) (htr 1) hirr hw one_le_two hww fun i hi hi2 => by
      obtain rfl : i = 1 := by omega
      rwa [pow_one]
  have hmul := jonesIndex_mul_of_basis
    (fun _ _ _ _ hM' hle hτ' hne =>
      VonNeumannAlgebra.exists_isQuasiBasis_of_jonesIndex_ne_top hM' hle hτ' hne)
    (hfac 0).1 hQ.1 (hfac 1).1 hQ0 hQM (htr 1)
  have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
  have h2 : jonesIndex Q (L 1) = 2 := by
    rw [hidx, h4, Nat.cast_ofNat] at hQidx
    exact ((ENNReal.mul_left_inj two_ne_zero ENNReal.ofNat_ne_top).1 hQidx).symm
  refine ⟨Q, hQ, hQ0, hQM, ?_, h2⟩
  rw [hidx, h2, h4] at hmul
  exact ((ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 hmul).symm

/-! ### The ends of the principal graph -/

section Lattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}

/-- If the base of the principal graph is an end, then `A 0 1` is the scalars. -/
theorem alg_zero_one_eq_bot_of_isEnd (hst : L.IsStandard) (hd : L.modulus = 2)
    (hend : IsEnd L.principalGraph L.principalGraph.base) : L.alg 0 1 = ⊥ := by
  have hG := L.isGraded_wgraph hst
  have hf := isWeight_traceWeight hst hd
  have := L.alg_finite 0 1
  have h10 : (1 : 𝔄) ≠ 0 := fun h => zero_ne_one' ℂ (by rw [← L.tr_one, h, map_zero])
  obtain ⟨p, hp, -⟩ := L.exists_isMinimalProjection_mul_eq (L.alg 0 1) (one_mem _)
    (IsStarProjection.one 𝔄) h10
  obtain ⟨w, hw1, hpw⟩ := L.exists_vertex_projectionEquiv (k := 0 + 1) hp
    (by rw [L.basicIdeal_zero_add_one]; exact hp.2.2.1)
  obtain ⟨u, hu, huw⟩ := hG.exists_parent w (by change w.1 ≠ 0; omega)
  obtain rfl := hG.eq_base u (by
    change u.1 = 0
    change u.1 + 1 = w.1 at hu
    omega)
  obtain ⟨v, hv1, hv0⟩ := hend
  obtain rfl : w = v := by
    by_contra hne
    exact huw (hv0 w hne)
  have hfw := hf.eigen L.principalGraph.base {w} fun x hx => by
    rw [Finset.mem_singleton]
    by_contra hne
    exact hx (hv0 x hne)
  rw [Finset.sum_singleton, hv1, hf.base, Nat.cast_one, one_mul, mul_one] at hfw
  have htr : L.tr p = 1 := by
    rw [ProjectionEquiv.tr_eq L hpw, L.tr_out_eq_traceWeight, hfw, hw1, hd]
    norm_num
  have hp1 : 1 - p = 0 := by
    by_contra hne
    obtain ⟨r, hr, hr'⟩ := L.exists_tr_eq_pos hp.2.1.one_sub hne
    rw [map_sub, L.tr_one, htr, sub_self] at hr'
    exact hr.ne (Complex.ofReal_eq_zero.1 hr'.symm).symm
  rw [← sub_eq_zero.1 hp1] at hp
  exact eq_bot_of_isMinimalProjection_one hp

/-- A second end next to the neighbour of the base has depth two and weight one. -/
theorem exists_depth_two_of_isEnd (hst : L.IsStandard) (hd : L.modulus = 2)
    (hend : IsEnd L.principalGraph L.principalGraph.base) {v x : L.PrincipalVertex}
    (hv : L.principalGraph.adj L.principalGraph.base v ≠ 0) (hx : L.principalGraph.adj v x ≠ 0)
    (hxe : IsEnd L.principalGraph x) (hne : x ≠ L.principalGraph.base) :
    x.1 = 2 ∧ L.traceWeight x = 1 := by
  have hG := L.isGraded_wgraph hst
  have hf := isWeight_traceWeight hst hd
  obtain ⟨v', hv1, hv0⟩ := hend
  obtain rfl : v = v' := by
    by_contra h
    exact hv (hv0 v h)
  have hfv := hf.eigen L.principalGraph.base {v} fun y hy => by
    rw [Finset.mem_singleton]
    by_contra h
    exact hy (hv0 y h)
  rw [Finset.sum_singleton, hv1, hf.base, Nat.cast_one, one_mul, mul_one] at hfv
  obtain ⟨v', hx1, hx0⟩ := hxe
  obtain rfl : v = v' := by
    by_contra h
    exact hx ((L.principalGraph.adj_comm v x).trans (hx0 v h))
  have hfx := hf.eigen x {v} fun y hy => by
    rw [Finset.mem_singleton]
    by_contra h
    exact hy (hx0 y h)
  rw [Finset.sum_singleton, hx1, hfv, Nat.cast_one, one_mul] at hfx
  refine ⟨?_, by linarith⟩
  have hb : L.principalGraph.base.1 = 0 := hG.depth_base
  have hv' : v.1 = 1 := by
    by_contra h
    refine hv (L.adj_eq_zero_of_fst (by omega) (by omega))
  obtain ⟨u, hu, hadj⟩ := hG.exists_parent x fun h => hne (hG.eq_base x h)
  obtain rfl : u = v := by
    by_contra h
    exact hadj ((L.principalGraph.adj_comm u x).trans (hx0 u h))
  exact hu.symm.trans (by change u.1 + 1 = 2; omega)

end Lattice

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {V : Type v} {Γ : PointedGraph V}

/-- In index four a subfactor whose principal graph has an end at the base is irreducible. -/
theorem isIrreducible_of_isEnd (hΓ : N.IsPrincipalGraph M Γ) (h4 : jonesIndex N M = 4)
    (hend : IsEnd Γ Γ.base) : IsIrreducible N M := by
  obtain ⟨𝔄, _, _, _, _, L, hst, hd, hL⟩ := exists_lambdaLattice hΓ.1 hΓ.2.1 hΓ.2.2.1 h4
  obtain ⟨ε, hε, hadj⟩ := (SmallIndexSubfactors.isPrincipalGraph_iff_lattice hL).1 hΓ
  exact (isIrreducible_iff hL).2 (alg_zero_one_eq_bot_of_isEnd hst hd (hε ▸ hend.map ε hadj))

/-- **A second end next to the neighbour of the base gives an intermediate factor.** -/
theorem exists_intermediate_of_isEnd (hΓ : N.IsPrincipalGraph M Γ) (h4 : jonesIndex N M = 4)
    (hend : IsEnd Γ Γ.base) {v x : V} (hv : Γ.adj Γ.base v ≠ 0) (hvx : Γ.adj v x ≠ 0)
    (hx : IsEnd Γ x) (hne : x ≠ Γ.base) :
    ∃ Q : VonNeumannAlgebra H, Q.IsIIOneFactor ∧ N ≤ Q ∧ Q ≤ M ∧ jonesIndex N Q = 2 ∧
      jonesIndex Q M = 2 := by
  have hirr := isIrreducible_of_isEnd hΓ h4 hend
  obtain ⟨𝔄, _, _, _, _, L, hst, hd, hL⟩ := exists_lambdaLattice hΓ.1 hΓ.2.1 hΓ.2.2.1 h4
  obtain ⟨ε, hε, hadj⟩ := (SmallIndexSubfactors.isPrincipalGraph_iff_lattice hL).1 hΓ
  have h01 := (isIrreducible_iff hL).1 hirr
  obtain ⟨hx2, hxw⟩ := exists_depth_two_of_isEnd hst hd (hε ▸ hend.map ε hadj) (v := ε v)
    (x := ε x) (by rwa [← hε, hadj]) (by rwa [hadj]) (hx.map ε hadj)
    (by rw [← hε]; exact ε.injective.ne hne)
  obtain ⟨T, e, tr, hJ, hT0, hT1, hfac, htr⟩ :=
    exists_isJonesTower_toStarSubalgebra_of_jonesIndex_ne_top hΓ.1 hΓ.2.1 hΓ.2.2.1
      (h4 ▸ ENNReal.ofNat_ne_top)
  obtain ⟨ψ, hψalg, hψe, hψR, -⟩ := standardInvariant_isomorphic hL
    (StandardInvariantSanity.isStandardInvariant_lattice.{u, u} hJ)
  have hψtr := fun {x : 𝔄} (hx : x ∈ L.alg 0 2) =>
    FarTopology.Subfactor.tr_eq_of_isomorphism hJ h01 ψ hψR hψalg hx
  have hψe1 : ((ψ (L.e 1) : relativeCommutantUnion fun k => (T k).toStarSubalgebra) :
      H →L[ℂ] H) = e 1 := by
    rw [show L.e 1 = L.toCommutingSquareLattice.e 1 from rfl, hψe, Tower.lattice_e]
  have hτ : tr (e 1) = (L.modulus : ℂ)⁻¹ ^ 2 := by
    rw [← L.tr_e le_rfl, ← hψtr (L.e_mem 1 le_rfl), hψe1]
  rw [← hT0, ← hT1] at hirr
  obtain ⟨⟨hvA, hvp, -, -⟩, hvI⟩ := L.isMinimalProjection_out (ε x) hx2
  obtain ⟨p, hp⟩ : ∃ p, p = ((ψ (ε x).2.out.1 : relativeCommutantUnion fun k =>
    (T k).toStarSubalgebra) : H →L[ℂ] H) := ⟨_, rfl⟩
  have hpp : IsStarProjection p := by
    refine ⟨?_, ?_⟩
    · change p * p = p
      rw [hp, ← MulMemClass.coe_mul, ← map_mul, hvp.isIdempotentElem.eq]
    · change star p = p
      rw [hp, ← StarMemClass.coe_star, ← map_star, hvp.isSelfAdjoint.star_eq]
  rw [← hT0, ← hT1] at h4 ⊢
  refine exists_intermediate_of_index_four hJ.isAlgebraic hfac htr hirr h4 (p := p) ?_ hpp ?_ ?_
  · rw [hp]
    exact (hψalg 0 2 _).1 hvA
  · rw [hτ, hp, hψtr hvA, L.tr_out_eq_traceWeight, hxw, hx2, one_div, ← inv_pow, Complex.ofReal_pow,
      Complex.ofReal_inv]
  · refine fun h1 => hvI ?_
    rw [show (ε x).2.out.1 = L.e 1 from EquivLike.injective ψ (Subtype.ext ?_)]
    · exact e_one_mem_basicIdeal L
    · rw [hψe1, ← hp, h1]

/-! ### The diagrams of type `D` -/

/-- Two ends of the extended diagram of type `D` are next to the vertex `1`. -/
theorem exists_isEnd_affineDynkinD {n : ℕ} (hn : 4 ≤ n) :
    ∃ v x, (affineDynkinD n).adj (affineDynkinD n).base v ≠ 0 ∧ (affineDynkinD n).adj v x ≠ 0 ∧
      IsEnd (affineDynkinD n) x ∧ x ≠ (affineDynkinD n).base := by
  obtain ⟨σ, hσ, hadj⟩ := exists_symmetry_affineDynkinD_swap hn
  refine ⟨⟨1, by omega⟩, ⟨n, by omega⟩, adj_fromRel_ne_zero _ _ ?_, adj_fromRel_ne_zero _ _ ?_,
    ?_, ?_⟩
  · rw [ne_eq, Fin.ext_iff]
    refine ⟨zero_ne_one, .inl (.inl ⟨rfl, ?_⟩)⟩
    change 1 + 1 < n
    omega
  · rw [ne_eq, Fin.ext_iff]
    exact ⟨by change ¬ 1 = n; omega, .inl (.inr (.inr ⟨rfl, rfl⟩))⟩
  · have h := (isEnd_affineDynkinD hn).map σ.symm fun v w => by
      rw [← hadj, σ.apply_symm_apply, σ.apply_symm_apply]
    rwa [σ.symm_apply_eq.2 (Fin.ext (hσ ⟨n, by omega⟩ rfl).symm :
      (affineDynkinD n).base = σ ⟨n, by omega⟩)] at h
  · rw [ne_eq, Fin.ext_iff]
    change ¬ n = 0
    omega

/-- **The structure of the subfactors with a diagram of type `D`.** If the principal graph `D` of
`N ⊆ M` in index four has two ends next to the neighbour of the base, the base among them, then `N`
is the fixed algebra of an involution `σ` of an intermediate factor `P`, and `M` is the crossed
product of `P` by an involution `τ`. -/
theorem exists_isDihedralPair (hΓ : N.IsPrincipalGraph M Γ) (h4 : jonesIndex N M = 4)
    {W : Type*} {D : PointedGraph W} (h : Γ.Isomorphic D) (hend : IsEnd D D.base)
    (hD : ∃ v x, D.adj D.base v ≠ 0 ∧ D.adj v x ≠ 0 ∧ IsEnd D x ∧ x ≠ D.base) :
    ∃ (P : VonNeumannAlgebra H) (σ τ : P.toStarSubalgebra ≃⋆ₐ[ℂ] P.toStarSubalgebra)
      (w : P.toStarSubalgebra), P.IsIIOneFactor ∧ N ≤ P ∧ P ≤ M ∧ jonesIndex N P = 2 ∧
      jonesIndex P M = 2 ∧ IsDihedralPair σ τ N M ∧ IsInvolutionPair σ τ w ∧ star w = w := by
  obtain ⟨ε, hε, hadj⟩ := h
  obtain ⟨v, x, hv, hvx, hx, hne⟩ := hD
  have hadj' : ∀ v w, Γ.adj (ε.symm v) (ε.symm w) = D.adj v w := fun v w => by
    rw [← hadj, ε.apply_symm_apply, ε.apply_symm_apply]
  have hε' : ε.symm D.base = Γ.base := ε.symm_apply_eq.2 hε.symm
  have hend' : IsEnd Γ Γ.base := hε' ▸ hend.map ε.symm hadj'
  obtain ⟨P, hP, hNP, hPM, h1, h2⟩ := exists_intermediate_of_isEnd hΓ h4 hend' (v := ε.symm v)
    (x := ε.symm x) (by rwa [← hε', hadj'])
    (by rwa [hadj']) (hx.map ε.symm hadj') (by rw [← hε']; exact ε.symm.injective.ne hne)
  obtain ⟨σ, τ, w, s, Hs, hs, hσ, hw, hfix⟩ :=
    exists_involutions hΓ.1 hP hΓ.2.1 (isIrreducible_of_isEnd hΓ h4 hend') hNP hPM h1 h2
  refine ⟨P, σ, τ, w, hP, hNP, hPM, h1, h2, ⟨_, s, Hs, hs, fun x => ⟨fun hx => ?_, ?_⟩⟩, hσ, hw⟩
  · exact ⟨⟨x, hNP hx⟩, (hfix _).2 hx, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact (hfix a).1 ha

end FurtherTheorems.IndexFour
