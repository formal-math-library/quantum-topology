import Canon.Bridge.Proofs.Subfactor.FiniteDepth.HyperfiniteTransfer
import Canon.Lemmas.SharedLemmasB.Proofs.AmenableSubfactor
import Canon.Lemmas.Links.Proofs.Subfactor.Models
import Canon.Lemmas.Links.Proofs.Subfactor.OddRow
import Canon.Subfactor.StronglyAmenable.Proofs

/-!
# Strongly amenable subfactors, with and without a Hilbert space

A subfactor of hyperfinite factors of type II₁ is strongly amenable when it is amenable and the
trace is extremal on the relative commutants `N′ ∩ M_k` of a Jones tower. The notion without a
Hilbert space asks this of the algebras `M′ ∩ M_k` as well, which follows from the rest.

## Main results

* `Published.Links.SubfactorIsStronglyAmenable.isStronglyAmenable_iff`: a `Canon.Subfactor` is
  strongly amenable exactly when the inclusions it is a copy of are.
-/

open scoped ComplexOrder

universe u v

namespace Published.Links.SubfactorIsStronglyAmenable

open Canon.FiniteVonNeumannAlgebra SubfactorModels Subfactor
open Canon.Subfactor (IsExtremeTracialState)

variable {M : Type v} [CStarAlgebra M] [Canon.FiniteVonNeumannAlgebra M] [Canon.IIOneFactor M]
  {P : Canon.Subfactor M}

/-- A hyperfinite factor is hyperfinite as a subfactor of itself. -/
theorem isHyperfinite_self (h : Canon.IsHyperfinite M) :
    Canon.IsHyperfinite (Canon.Subfactor.self M) := by
  obtain ⟨A, hA, hAfd, hd⟩ := h.exists_dense
  refine isHyperfinite_of_dense
    (A := fun k => (A k).comap (Canon.Subfactor.self M).toStarSubalgebra.subtype)
    (fun a b hab x hx => hA hab hx) (fun k => ?_) fun x ε hε => ?_
  · have := hAfd k
    exact Module.Finite.of_injective
      ({ toFun := fun a => ⟨(a.1 : M), a.2⟩
         map_add' := fun a b => rfl
         map_smul' := fun c a => rfl } :
        (A k).comap (Canon.Subfactor.self M).toStarSubalgebra.subtype →ₗ[ℂ] A k)
      fun a b hab => Subtype.ext (Subtype.ext (congrArg (fun z : A k => (z : M)) hab))
  · obtain ⟨k, a, ha, hlt⟩ := hd x ε hε
    exact ⟨k, ⟨a, Canon.Subfactor.mem_self a⟩, ha, hlt⟩

/-- An extreme tracial state of the row `N′ ∩ M_k` is extremal on its union. -/
theorem isExtremalTraceOn_of_isExtremeTracialState (T : P.JonesTower)
    {U : ℕ → StarSubalgebra ℂ T.Union} (hU : ∀ j x, x ∈ U j ↔ ∃ X, T.toUnion j X = x)
    {S : StarSubalgebra ℂ T.Union} (hS : ∀ x, x ∈ S ↔ ∃ k, x ∈ relativeCommutant (U 0) (U k))
    (h : IsExtremeTracialState (A := T.evenRow) (fun k => T.commutantIncl (Nat.zero_le k))
      fun k => T.commutantTr (Nat.zero_le k)) :
    IsExtremalTraceOn T.unionTr S := by
  intro φ hφ hbound
  have key := fun k => mem_higherRelativeCommutant_iff_toUnion T hU (Nat.zero_le k)
  let i : ∀ k, T.evenRow k →⋆ₐ[ℂ] S := fun k =>
    ((T.toUnion k).comp (T.higherRelativeCommutant (Nat.zero_le k)).subtype).codRestrict S
      fun X => (hS _).2 ⟨k, (key k X.1).1 X.2⟩
  have hi : ∀ k X, (i k X : T.Union) = T.toUnion k (X : T.obj k) := fun k X => rfl
  obtain ⟨c, hc⟩ := exists_eq_mul_of_le (ψ := fun k => φ.comp (i k).toAlgHom.toLinearMap) h
    (fun k X => congrArg φ (Subtype.ext (T.toUnion_incl k X)))
    (fun k X Y => by
      change φ (i k (X * Y)) = φ (i k (Y * X))
      rw [map_mul (i k), map_mul (i k), hφ])
    (fun k X => by
      change 0 ≤ φ (i k (star X * X)) ∧ φ (i k (star X * X)) ≤ _
      obtain ⟨r, ⟨h0, h1⟩, hr⟩ := hbound (i k X)
      rw [map_mul (i k), map_star, hr]
      have htr : T.commutantTr (Nat.zero_le k) (star X * X) =
          T.unionTr (star (i k X : T.Union) * i k X) := by
        rw [hi, ← map_star, ← map_mul]
        rfl
      rw [StarMemClass.coe_star, ← htr] at h1
      exact ⟨Complex.zero_le_real.2 h0, Complex.le_def.2 ⟨h1, (Complex.nonneg_iff.1
        (tr_star_mul_self_nonneg (X : T.obj k))).2⟩⟩)
  refine ⟨c, fun x => ?_⟩
  obtain ⟨k, hk⟩ := (hS x).1 x.2
  obtain ⟨X, hX⟩ := (hU k x).1 (Tower.mem_of_mem_relativeCommutant hk)
  have hx : i k ⟨X, (key k X).2 (hX ▸ hk)⟩ = x := Subtype.ext hX
  rw [← hx]
  exact hc k _

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N R : VonNeumannAlgebra H} {θ : M ≃⋆ₐ[ℂ] R.toStarSubalgebra}

/-- `Canon.Subfactor.IsStronglyAmenable` and `Subfactor.IsStronglyAmenable` are the same notion:
when an isomorphism carries the subfactor `P ⊆ M` onto the inclusion `N ≤ R` of factors of type
II₁ on a Hilbert space, one is strongly amenable exactly when the other is. The first asks for
extreme traces on both rows of relative commutants and the second for one on the row `N′ ∩ M_k`;
the other row is then settled by `isExtremeTracialState_oddRow`. -/
theorem isStronglyAmenable_iff (h : IsCopy N R P θ) :
    P.IsStronglyAmenable ↔ Subfactor.IsStronglyAmenable N R := by
  obtain ⟨hN, hR, hle, hP⟩ := h
  obtain ⟨τ, hτ⟩ := hR.2.2
  have hθ := tr_eq hτ θ
  obtain ⟨α, hα⟩ := exists_starAlgEquiv_subfactor hle θ P hP
  constructor
  · rintro ⟨hMh, hPh, hf, T, hnorm, hext, -⟩
    have hfin := (SharedLemmasB.jonesIndex_ne_top_iff_hasFiniteIndex hN hR hle hτ hθ hP).2 hf
    obtain ⟨U, e, hU, he, hJ⟩ := exists_isJonesTower_union hN hR hle hτ hfin θ hθ P hP T
    obtain ⟨V, Γ, hΓ⟩ := exists_isPrincipalGraph_of_jonesIndex_ne_top hN hR hle hfin
    obtain ⟨B, _, _, _, _, T₂, e₂, tr₂, hT₂⟩ :=
      exists_isJonesTower_of_jonesIndex_ne_top hN hR hle hfin
    obtain ⟨hg, hx⟩ := graphNorm_and_isExtremalTraceOn_congr hJ hT₂
    refine ⟨hN, hR, hle, hfin,
      VonNeumannAlgebra.isHyperfiniteB_of_isHyperfinite_subfactor hle hτ θ hθ P hP hPh,
      VonNeumannAlgebra.isHyperfiniteB_of_isHyperfinite_subfactor le_rfl hτ θ hθ _
        (fun x => iff_of_true (θ x).2 (Canon.Subfactor.mem_self x)) (isHyperfinite_self hMh),
      B, _, _, _, _, T₂, e₂, tr₂, hT₂, ?_, hx.1 ?_⟩
    · rw [← hg, ← graphNorm_principalGraph_eq_principalGraphOfTower T hU he hJ, hnorm,
        (SharedLemmasB.jonesIndex_eq_and_graphNorm_eq hN hR hle hτ hθ hP T hΓ).1]
    · exact isExtremalTraceOn_of_isExtremeTracialState T hU
        (fun x => Tower.mem_iSup_relativeCommutant_iff hJ.isAlgebraic) hext
  · intro hs
    obtain ⟨𝔄, _, _, _, _, L, hinv, hL, hLx⟩ := exists_tracial_standardInvariant hs
    obtain ⟨-, -, -, hfin, hNh, hRh, -⟩ := hs
    obtain ⟨T⟩ := P.nonempty_jonesTower (hasFiniteIndex_other_of_starAlgEquiv hR.1 hle hτ hfin θ hθ
      P hP)
    obtain ⟨U, e, hU, he, hJ⟩ := exists_isJonesTower_union hN hR hle hτ hfin θ hθ P hP T
    have hT := isStandardInvariant_other_of_isJonesTower T U e hU he hJ L hinv hinv.1
    have hMh := VonNeumannAlgebra.isHyperfinite_other_of_starAlgEquiv hτ hRh θ hθ
    have hPh : Canon.IsHyperfinite P :=
      VonNeumannAlgebra.isHyperfinite_other_of_starAlgEquiv (hτ.of_le hle) hNh α fun x => by
        rw [hα]
        exact hθ x
    have hnorm := L.graphNorm_principalGraph_sq_other T hinv.1 hT hL
    have hext := L.isExtremeTracialState_commutantTr T hinv.1 hT hLx
    exact ⟨hMh, hPh, T.hasFiniteIndex, T, hnorm, hext,
      isExtremeTracialState_oddRow hMh hPh T hnorm hext⟩

end Published.Links.SubfactorIsStronglyAmenable
