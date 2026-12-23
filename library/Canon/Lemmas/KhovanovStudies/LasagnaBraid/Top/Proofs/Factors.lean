/-
Factorisation through the symmetric groups from the sweeps of neighbours that run alike.
-/
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.OppositeTwist
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.Shell
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Reduction

/-!
# Cable braids of foam algebras factor through the symmetric groups

If for every fine sweep of two neighbours of one direction some drawings give the sweep and the
opposite sweep one movie map, then in narrow model tubes the full turn of such neighbours acts as
the identity.  The opposite neighbours follow from the cable with one further pair, so the braids
of the cables of every tube act through the symmetric groups.

## Main results

* `KhovanovStudies.LasagnaBraid.classMap_neighbourTwist_of_sweeps`: neighbours of one direction.
* `KhovanovStudies.LasagnaBraid.factorsThroughSymmetricGroups_of_sweeps`: **the factorisation.**
-/

open GlFoam FoamCat Knot FloerLinks
open Lasagna Lasagna.CableBraid Lasagna.CableBraid.Winding FurtherProofs.LasagnaBraid
open scoped Manifold Topology
open Filter Set

noncomputable section

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3

variable {N m : ℕ}

/-- In narrow tubes the offsets keep to the positive radii. -/
theorem eventually_lt_radius (W : Winding m) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i τ, |ε| * (Real.pi / 2) < W.radius i τ := by
  refine eventually_all.2 fun i => ?_
  obtain ⟨r, hr, hmin⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_forall_le'
    (W.contDiff_radius i).continuous.continuousOn (a := (0 : ℝ))
    fun τ _ => W.radius_pos i τ
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| * (Real.pi / 2) < r :=
    ((continuous_abs.mul continuous_const).tendsto' (0 : ℝ) 0 (by simp)).eventually
      (eventually_lt_nhds hr)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hev] with ε hε τ
  obtain ⟨y, hy, e⟩ := (W.periodic_radius i).exists_mem_Ico₀ Real.two_pi_pos τ
  exact e ▸ hε.trans_le (hmin y ⟨hy.1, hy.2.le⟩)

/-- The direction of the strand of a rank. -/
theorem sign_atRank {k : (Fin m → ℕ) × (Fin m → ℕ)} (l : Fin m) (j : Fin (k.2 l + k.1 l)) :
    Sum.elim (fun _ => (1 : ℤˣ)) (fun _ => -1) (Strand.atRank l j).2 =
      if (j : ℕ) < k.2 l then -1 else 1 := by
  by_cases h : (j : ℕ) < k.2 l
  · rw [if_pos h, show Strand.atRank l j = ⟨l, Sum.inr _⟩ from dif_pos h]
    rfl
  · rw [if_neg h, show Strand.atRank l j = ⟨l, Sum.inl _⟩ from dif_neg h]
    rfl

/-- Neighbours that are not the two innermost ones run alike. -/
theorem dir_cableExchange_atRank (W : Winding m) {k : (Fin m → ℕ) × (Fin m → ℕ)} {ε : ℝ}
    (hε : 0 < ε) (hpos : ∀ i τ, |ε| * (Real.pi / 2) < W.radius i τ) {l : Fin m}
    {i : Fin (k.2 l + k.1 l - 1)} (hi : (i : ℕ) + 1 ≠ k.2 l) (e : ℤˣ) :
    (W.cableExchange hε hpos (neighbours_atRank l i) e).dir
        (W.cableExchange hε hpos (neighbours_atRank l i) e).fst =
      (W.cableExchange hε hpos (neighbours_atRank l i) e).dir
        (W.cableExchange hε hpos (neighbours_atRank l i) e).snd := by
  show Sum.elim (fun _ => (1 : ℤˣ)) (fun _ => -1)
      ((Fintype.equivFin (Strand k)).symm (Fintype.equivFin _ (Strand.atRank l (lineFst i)))).2 =
    Sum.elim (fun _ => (1 : ℤˣ)) (fun _ => -1)
      ((Fintype.equivFin (Strand k)).symm (Fintype.equivFin _ (Strand.atRank l (lineSnd i)))).2
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, sign_atRank, sign_atRank]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · show (i : ℕ) + 1 < k.2 l
    have : (i : ℕ) < k.2 l := h
    omega
  · show (i : ℕ) < k.2 l
    have : (i : ℕ) + 1 < k.2 l := h
    omega

variable (hN : 2 ≤ N)
  (hsweep : ∀ {m : ℕ} {W : Winding m}, W.IsEmbedded → W.IsGeneric →
    ∀ {η σ γ ε : ℝ} {hε : 0 < ε} {hpos : ∀ i τ, |ε| * (Real.pi / 2) < W.radius i τ}
      {k : (Fin m → ℕ) × (Fin m → ℕ)} {b₁ b₂ : Strand k} {hb : Neighbours b₁ b₂},
      (∀ b : Strand k, b.point.re ^ 2 + ε ^ 2 < 1) →
      (∀ b : Strand k, |ε * Real.arctan b.point.re| < γ / 2 ∧
        |ε * Real.arctan b.point.re| < σ / 2) →
      (W.cableExchange hε hpos hb (-1)).dir (W.cableExchange hε hpos hb (-1)).fst =
        (W.cableExchange hε hpos hb (-1)).dir (W.cableExchange hε hpos hb (-1)).snd →
      ∀ S : (W.cableExchange hε hpos hb (-1)).Sweep,
        S.width = (W.cableExchange hε hpos hb (-1)).half → S.IsFine η σ γ (η / 4) →
        ∃ (L₀ L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (Fintype.card (Strand k)))
          (f g : Link.Isotopy L₀ L₁) (a : SameLink.Drawing L₀) (b : SameLink.Drawing L₁)
          (φ : KhR N ℂ a.diagram →ₗ[ℂ] KhR N ℂ b.diagram),
          IsSweptBy S f ∧ IsSweptBy S.opposite g ∧
          ∀ C : LinkCobordism L₀ L₁, C.IsTrackOf f ∨ C.IsTrackOf g →
            IsMovieMap N ℂ a.toDrawnLink b.toDrawnLink C φ)
  {A : Theory.{0} ℂ N} (hA : IsFoamKhRAlgebra A)

include hN hsweep hA

/-- **In narrow model tubes neighbours of one direction turn fully as the identity.** -/
theorem classMap_neighbourTwist_of_sweeps {W : Winding m} (hemb : W.IsEmbedded)
    (hgen : W.IsGeneric) (k : (Fin m → ℕ) × (Fin m → ℕ)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (T : Tube L),
        W.IsModelTube ε T → ∀ (l : Fin m) (i : Fin (k.2 l + k.1 l - 1)),
          (i : ℕ) + 1 ≠ k.2 l → ∀ d : ℤ × ℤ,
            A.classMap T (Path.Homotopic.Quotient.mk (neighbourTwist l i)) d = LinearMap.id := by
  obtain ⟨η, σ, γ, -, hev⟩ := Winding.eventually_exists_sweep hgen hemb k
  filter_upwards [hev, eventually_lt_radius W] with ε ⟨hsmall, hclose, hS⟩ hpos L T hT l i hi d
  obtain ⟨S, hw, hfine⟩ := hS hT.1 hpos _ _ (Winding.neighbours_atRank l i) (-1)
  rw [← Winding.mk_twistPath_neg_one (W := W) (hε := hT.1) (hpos := hpos) hsmall l i,
    classMap_twistPath_eq_of_sweeps hA hN hT hsmall hclose S hw hfine
      (hsweep hemb hgen hsmall hclose (dir_cableExchange_atRank W hT.1 hpos hi (-1)) S hw hfine) d,
    Winding.mk_twistPath_neg hsmall, Theory.classMap_refl]

/-- **The braids of the cables of a foam algebra act through the symmetric groups**, given one
movie map for the two sweeps of neighbours of one direction. -/
theorem factorsThroughSymmetricGroups_of_sweeps
    {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Tube L)
    (k : (Fin m → ℕ) × (Fin m → ℕ)) : A.FactorsThroughSymmetricGroups T k := by
  refine factorsThroughSymmetricGroups_of_twist A (fun W hemb hgen => ?_) T
  obtain ⟨η, σ, γ, -, hev⟩ := Winding.eventually_exists_sweep hgen hemb k
  filter_upwards [classMap_neighbourTwist_of_sweeps hN hsweep hA hemb hgen k,
    eventually_all.2 fun l => classMap_neighbourTwist_of_sweeps hN hsweep hA hemb hgen
      (addPair k l), eventually_lt_radius W,
    hev] with ε hk hadd hpos ⟨hsmall, _⟩ L T hT
  refine ⟨hT.1, hpos, hsmall, fun l i d => ?_⟩
  rw [Winding.mk_twistPath_neg_one (W := W) (hε := hT.1) (hpos := hpos) hsmall l i,
    Winding.mk_twistPath_neg hsmall, Theory.classMap_refl]
  by_cases hi : (i : ℕ) + 1 = k.2 l
  · exact classMap_neighbourTwist_eq_id_of_opposite A T
      (fun j hj d => hadd l L T hT l j hj.ne d) hi d
  · exact hk L T hT l i hi d

end KhovanovStudies.LasagnaBraid

end
