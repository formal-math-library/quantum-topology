/-
The staircase without a lowest floor is a cyclic covering.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.CoveringGenus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.StairsConnected
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The closed staircase

The staircase all of whose `k` floors are the whole surface is a regular covering, with the `k`-th
roots of unity for its group.

## Main results

* `InstantonKnot.isClosed_stairs`: staircases over a closed lowest floor are closed.
* `InstantonKnot.exists_isQuotientCoveringMap_stairs_univ`: the closed staircase covers the surface.
* `InstantonKnot.exists_isOfType_stairs_univ`: over a closed surface of genus `g` it is a closed
  surface of genus `k (g - 1) + 1`.
-/

open Function Set Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S : Type} {b : Circle × ℝ → S} {k g : ℕ}

theorem mem_stairs_univ {p : S × Circle} : p ∈ stairs k b univ ↔ p.2 ^ k = wind b p.1 := by
  simp [stairs]

variable [TopologicalSpace S]

theorem isClosed_stairs [T2Space S] (hb : IsOpenEmbedding b) {A : Set S} (hA : IsClosed A)
    (hbA : range b ⊆ A) (hk : 0 < k) : IsClosed (stairs k b A) := by
  have hF : IsClosed {ζ : Circle | ζ ^ k = 1 ∧ ζ ≠ 1} := by
    refine (((finite_lt_nat k).image fun m : ℕ =>
      Circle.exp (2 * Real.pi * (m + 0) / k)).subset ?_).isClosed
    rintro ζ ⟨h, -⟩
    obtain ⟨m, hm, rfl⟩ := exists_eq_exp_div hk (r := 0) (h.trans (by simp))
    exact ⟨m, hm, rfl⟩
  have h : stairs k b A = {p | p.2 ^ k = wind b p.1} ∩
      (Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' {ζ : Circle | ζ ^ k = 1 ∧ ζ ≠ 1}) := by
    ext ⟨x, ζ⟩
    exact and_congr_right fun h => or_congr_right' fun hx =>
      (and_iff_right (h.trans (wind_of_notMem fun hxb => hx (hbA hxb)))).symm
  rw [h]
  exact (isClosed_eq (continuous_snd.pow k) ((continuous_wind hb).comp continuous_fst)).inter
    ((hA.preimage continuous_fst).union (hF.preimage continuous_snd))

/-- The closed staircase is a regular covering with `k` sheets: the roots of unity turn it. -/
theorem exists_isQuotientCoveringMap_stairs_univ [CompactSpace S] [T2Space S]
    (hb : IsOpenEmbedding b) (hk : 0 < k) :
    ∃ (G : Type) (_ : Group G) (_ : MulAction G (stairs k b univ)), Nat.card G = k ∧
      IsQuotientCoveringMap (fun p : stairs k b univ => p.1.1) G := by
  have : NeZero k := ⟨hk.ne'⟩
  have : CompactSpace (stairs k b univ) := isCompact_iff_compactSpace.1
    (isClosed_stairs hb isClosed_univ (subset_univ _) hk).isCompact
  let G := rootsOfUnity k Circle
  have : Finite G := inferInstance
  let act : MulAction G (stairs k b univ) :=
    { smul := fun ζ p => ⟨(p.1.1, (ζ : Circleˣ) * p.1.2), mem_stairs_univ.2 (by
        have h1 : ((ζ : Circleˣ) : Circle) ^ k = 1 := (mem_rootsOfUnity' k _).1 ζ.2
        rw [mul_pow, h1, one_mul]
        exact mem_stairs_univ.1 p.2)⟩
      one_smul := fun p => Subtype.ext (Prod.ext rfl (one_mul _))
      mul_smul := fun ζ ξ p => Subtype.ext (Prod.ext rfl (mul_assoc _ _ _)) }
  have : ContinuousConstSMul G (stairs k b univ) := ⟨fun ζ => by
    refine Continuous.subtype_mk ?_ _
    fun_prop⟩
  have : IsCancelSMul G (stairs k b univ) := ⟨fun ζ ξ p h =>
    Subtype.ext (Units.ext (mul_right_cancel (congrArg (fun q => q.1.2) h)))⟩
  have hq : IsQuotientMap fun p : stairs k b univ => p.1.1 := by
    have hcont : Continuous fun p : stairs k b univ => p.1.1 := by fun_prop
    refine hcont.isClosedMap.isQuotientMap hcont fun x => ?_
    obtain ⟨r, hr⟩ := Circle.exp_surjective (wind b x)
    refine ⟨⟨(x, Circle.exp (r / k)), mem_stairs_univ.2 ?_⟩, rfl⟩
    rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ (by positivity), hr]
  refine ⟨G, inferInstance, act, by rw [Nat.card_congr (rootsOfUnityCircleEquiv k).toEquiv,
    Complex.card_rootsOfUnity], hq.isQuotientCoveringMap_of_properlyDiscontinuousSMul
      fun {p q} => ⟨fun h => ⟨⟨toUnits (p.1.2 / q.1.2), (mem_rootsOfUnity' k _).2 ?_⟩, ?_⟩, ?_⟩⟩
  · rw [val_toUnits_apply, div_pow, mem_stairs_univ.1 p.2, mem_stairs_univ.1 q.2, h, div_self']
  · exact Subtype.ext (Prod.ext h.symm (div_mul_cancel _ _))
  · rintro ⟨ζ, rfl⟩
    rfl

/-- **The closed staircase.** -/
theorem exists_isOfType_stairs_univ (hS : Surface.IsOfType S g 0 0) (hb : IsOpenEmbedding b)
    (hc : IsConnected (range fun z => b (z, 0))ᶜ) (hk : 0 < k) :
    ∃ g' : ℕ, Surface.IsOfType (stairs k b univ) g' 0 0 ∧ (g' : ℤ) - 1 = k * ((g : ℤ) - 1) := by
  have := hS.t2Space
  have := hS.compactSpace
  have := hS.connectedSpace
  have : ConnectedSpace (stairs k b univ) :=
    isConnected_iff_connectedSpace.1 (isConnected_stairs hb isConnected_univ (subset_univ _) hc hk)
  obtain ⟨G, _, _, hG, hcov⟩ := exists_isQuotientCoveringMap_stairs_univ hb hk
  have : Finite G := Nat.finite_of_card_ne_zero (hG.trans_ne hk.ne')
  have h := exists_isOfType_of_isQuotientCoveringMap hS hcov
  rwa [hG] at h

end FurtherProofs.InstantonKnot
