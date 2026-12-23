/-
Adams expansions and the characters of simply connected compact groups.
-/
import Canon.Lemmas.Lie.HighestWeightCharacter.MatrixForm
import Canon.Lemmas.Lie.HighestWeightCharacter.SimpleCoroots
import Canon.Lemmas.Lie.HighestWeightCharacter.WeylFormula
import Canon.Lemmas.Lie.MatrixGroup.CompactForm
import Canon.Lemmas.Lie.TraceExp.AdamsIff

/-!
# Adams expansions on compact groups

The Adams operation `ψ_m` takes a character `χ` of a compact Lie group to `g ↦ χ (g ^ m)`.  On a
simply connected compact group with complexified Lie algebra `g` the expansion of `ψ_m χ_x` in the
irreducible characters is the one that is given by Weyl characters.

## Main results

* `LieAlgebra.IsKilling.isAdamsExpansion_iff_trace_pow`
-/

open LieModule Module QuantumGroup
open scoped Matrix.Norms.L2Operator

namespace LieAlgebra.IsKilling

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L]
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] [IsTriangularizable ℂ H L]
  {b : (rootSystem H).Base} {I : Type*} [Fintype I] {C : CartanDatum I} {e : I ≃ ↥b.support}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ}

/-- **Adams operations on a compact group.**  Let `G` be a simply connected compact group whose
complexified Lie algebra has the Cartan matrix of `C`, and `π μ` its irreducible representations,
indexed by the values `μ` of the highest weights at the simple coroots.  Then `c` is the expansion
of the `m`-th Adams operation of `x` when `χ_x (g ^ m) = ∑ μ, c μ χ_μ (g)` for all `g` in `G`. -/
theorem isAdamsExpansion_iff_trace_pow (hG : IsSimplyConnectedCompactForm G φ)
    (hC : C.IsFiniteType)
    (he : ∀ i j, (rootSystem H).pairing (e j : H.root) (e i : H.root) = (C.cartan i j : ℂ))
    {ω : (I → ℤ) → Dual ℂ H} (hω : ∀ μ i, ω μ ((rootSystem H).coroot (e i : H.root)) = μ i)
    {k : (I → ℤ) → ℕ} {π : ∀ μ, G →* Matrix (Fin (k μ)) (Fin (k μ)) ℂ}
    (hπ : ∀ μ, C.IsDominant μ → IsHighestWeightRepresentation H b φ (π μ) (ω μ)) (m : ℕ)
    {x : I → ℤ} (hx : C.IsDominant x) (c : (I → ℤ) →₀ ℤ) :
    C.IsAdamsExpansion m x c ↔ (∀ μ ∈ c.support, C.IsDominant μ) ∧
      ∀ g : G, (π x (g ^ m)).trace = c.sum fun μ a => (a : ℂ) * (π μ g).trace := by
  classical
  obtain ⟨ω', hω'⟩ := exists_weightHom H e
  obtain rfl : ω = ω' := funext fun μ => dual_ext_simpleCoroots e fun i => (hω μ i).trans
    (hω' μ i).symm
  have hinj := weightHom_injective hω'
  have hch : ∀ μ, C.IsDominant μ → highestWeightCharacter H b (ω' μ) =
      AddMonoidAlgebra.mapDomain ω' (C.weylCharacter μ) := fun μ hμ =>
    highestWeightCharacter_eq_mapDomain_weylCharacter b hω' he
      (isDominantWeight_of_forall_mem_support b fun α hα => by
        obtain ⟨i, hi⟩ := e.surjective ⟨α, hα⟩
        obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (hμ i)
        refine ⟨a, ?_⟩
        have h := hω' μ i
        rw [hi, ha, Int.cast_natCast] at h
        exact h)
  rw [CartanDatum.IsAdamsExpansion, and_iff_right hC, and_iff_right hx]
  refine and_congr_right fun hc => ?_
  have hdiff : ∀ μ, C.IsDominant μ → ∃ ρ : L →ₗ[ℂ] Matrix (Fin (k μ)) (Fin (k μ)) ℂ,
      (∀ x y, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) ∧
      (∀ (x : L) (hx : φ x ∈ Gauge.lieAlgebra G) (t : ℝ),
        π μ ⟨NormedSpace.exp (t • φ x), hx t⟩ = NormedSpace.exp (t • ρ x)) ∧
      ∀ h : H, (NormedSpace.exp (ρ (h : L))).trace =
        (highestWeightCharacter H b (ω' μ)).coeff.sum fun ν a => (a : ℂ) * Complex.exp (ν h) := by
    intro μ hμ
    obtain ⟨ρ, hd, hm⟩ := (hπ μ hμ).exists_highest
    obtain ⟨hρ, v, hv, hpos, hwt⟩ := hm.exists_matrix
    exact ⟨ρ, hρ, hd, fun h => trace_exp_of_highest ρ hρ (fun _ hW => hm.eq_bot_or_eq_top hW)
      hv hpos hwt h⟩
  choose ρ hρ hd htr using hdiff
  let ρ' : ∀ μ, L →ₗ[ℂ] Matrix (Fin (k μ)) (Fin (k μ)) ℂ := fun μ =>
    if hμ : C.IsDominant μ then ρ μ hμ else 0
  have hρ' : ∀ μ (hμ : C.IsDominant μ), ρ' μ = ρ μ hμ := fun μ hμ => dif_pos hμ
  obtain ⟨K, hK, hspan⟩ := hG.exists_realForm
  refine Iff.trans ?_ (hG.forall_trace_pow_iff c.support (fun μ => (c μ : ℂ)) m (π x) (ρ x hx)
    (hd x hx) k π ρ' (fun μ hμ => by rw [hρ' μ (hc μ hμ)]; exact hd μ _) hK).symm
  let s := Function.invFun ω'
  have hs : ∀ μ, s (ω' μ) = μ := Function.leftInverse_invFun hinj
  have hsupp : ∀ ν ∈ (c.mapDomain ω').support, ∃ μ, C.IsDominant μ ∧ ω' μ = ν := fun ν hν => by
    obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hν)
    exact ⟨μ, hc μ hμ, rfl⟩
  have key := adamsOperation_eq_sum_iff_trace_exp H m (ρ x hx) (hρ x hx) _ (htr x hx)
    (c.mapDomain ω') (highestWeightCharacter H b) (fun ν => k (s ν)) (fun ν => ρ' (s ν))
    (fun ν hν => by
      obtain ⟨μ, hμ, rfl⟩ := hsupp ν hν
      rw [hs, hρ' μ hμ]
      exact hρ μ hμ)
    (fun ν hν => by
      obtain ⟨μ, hμ, rfl⟩ := hsupp ν hν
      rw [hs, hρ' μ hμ]
      exact htr μ hμ) K hspan
  have hs' : ∀ μ y, (NormedSpace.exp (ρ' (s (ω' μ)) y)).trace = (NormedSpace.exp (ρ' μ y)).trace :=
    fun μ y => by rw [hs]
  simp only [Finsupp.sum_mapDomain_index_inj hinj, hs'] at key
  refine Iff.trans ?_ key
  have hadams : ∀ E, AddMonoidAlgebra.mapDomain ω' (AddMonoidAlgebra.adamsOperation m E) =
      AddMonoidAlgebra.adamsOperation m (AddMonoidAlgebra.mapDomain ω' E) := fun E =>
    AddMonoidAlgebra.ext ((Finsupp.mapDomain_comp (f := (m • ·)) (g := ω')).symm.trans
      ((congrArg (Finsupp.mapDomain · E.coeff) (funext fun z => map_nsmul ω' m z)).trans
        (Finsupp.mapDomain_comp (f := ω') (g := (m • ·)))))
  have hsum : AddMonoidAlgebra.mapDomain ω' (c.sum fun μ a => a • C.weylCharacter μ) =
      c.sum fun μ a => a • highestWeightCharacter H b (ω' μ) := by
    rw [← AddMonoidAlgebra.mapDomainRingHom_apply, map_finsuppSum]
    exact Finsupp.sum_congr fun μ hμ => by
      rw [map_zsmul, AddMonoidAlgebra.mapDomainRingHom_apply, hch μ (hc μ hμ)]
  rw [hch x hx, ← hadams, ← hsum, (AddMonoidAlgebra.mapDomain_injective hinj).eq_iff]

end LieAlgebra.IsKilling
