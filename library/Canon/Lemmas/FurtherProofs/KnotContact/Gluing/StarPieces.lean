/-
Maps near buildings of framed discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.DiscPairs
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.FramedGlue
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Preglue
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.StarNecks

/-!
# Maps near buildings

The discs of a building are glued to maps that depend on the length of the necks.  These maps are
nearly holomorphic, and their linearised equations are invertible with bounds that do not depend on
this length.

## Main result

* `KnotContact.Gluing.IsStar.nonempty_starMap`: these maps exist.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target Cylinders IsSetting)
open ScaledHalfPlane (area)

variable {ι ν : Type} [Fintype ι] [DecidableEq ι] {k n : ℕ} {k' n' : ι → ℕ}

variable {𝒯 : Set Target} {L : Set Phase} {R : ℝ} {V : Cylinders ν} {N : Phase → Phase}
  {δ δ₀ : ℝ} {D : MarkedDisc k n} {E : ∀ i, MarkedDisc (k' i) (n' i)} {p : ι → Fin k} {c : ν}
  {e : Fin k → ν} {e' : ∀ i, Fin (k' i) → ν} {T : ℝ → Target}

/-- **Maps near a building.** -/
theorem IsStar.nonempty_starMap (h : IsStar 𝒯 L R V N δ D E p c e e' T) (hV : IsSetting 𝒯 L R V)
    (hN : IsRetraction L N) (hδ : 0 < δ) (hδ₀ : δ < δ₀) (hr : HasRate 𝒯 L R V δ₀) :
    Nonempty (StarMap 𝒯 L N V δ δ₀ D E p e T) := by
  obtain ⟨hD, hpoint⟩ := h.isSpread
  obtain ⟨hDT, hDinj, Z, e₁, hZ, he₁, hw⟩ := h.isEndDisc
  choose κ hκ' hκmul using h.exists_exponent
  have hκ (i : ν) : IsConicMap L (V.map i) (κ i) := by
    obtain ⟨T', -, hV', -⟩ := hV.isBoundedCurve i
    exact {
      contDiffOn := hV'.contDiffOn.mono fun z hz => ⟨hz.2, hz.1⟩
      fibre_ne_zero := fun z hz h0 => hV'.mapsTo ⟨h0, hz⟩
      boundary := fun s hs => hV'.boundary
        ⟨Complex.ofReal_ne_zero.2 hs, Compactness.frontier_upperHalf.ge (Complex.ofReal_im s)⟩
      map_mul := hκmul i }
  have hκp (i : ι) : 0 < κ (e (p i)) := pos_of_mul_pos_left (hκ' _) (h.action_pos.2 i).le
  -- the translations of the cylinders on the necks
  have hu : ∀ i, ∃ s > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ C in atTop, ∀ z ∈ upperHalf, z ≠ D.point (p i) →
      ‖z - D.point (p i)‖ < r → jetDist ‖z - D.point (p i)‖
        (fun y => scaleFibre s (V.map (e (p i)) (y - D.point (p i)))) D.map z ≤
          C * ‖z - D.point (p i)‖ ^ δ₀ := fun i => by
    have h1 := hr.exists_end hDT hw (hZ.le (mem_range_self (p i)))
    rwa [he₁] at h1
  choose a ha hua using hu
  have hl : ∀ i, ∃ s > 0, ∀ᶠ C in atTop, ∀ z ∈ upperHalf, C < ‖z‖ →
      jetDist ‖z‖ (fun y => scaleFibre s (V.map (e (p i)) y)) (E i).map z ≤ C * ‖z‖ ^ (-δ₀) :=
    fun i => by
      obtain ⟨hT, -, Z, e₁, -, -, hw⟩ := h.isEndDisc_lower i
      exact hr.exists_top hT hw
  choose a' ha' hla' using hl
  -- one set of bounds
  obtain ⟨m₀, C₀, M₀, hf₀⟩ := h.isFramed
  choose m₁ C₁ M₁ hf₁ using h.isFramed_lower
  obtain ⟨r, ⟨hr1, hr2⟩, hr0, hr4⟩ := (((isNest_star h.injective hD hpoint.injective
    fun i => (h.isSpread_lower i).1).and (eventually_all.2 hua)).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < D.radius / 4 by linarith [hD.radius_pos]))).exists
  obtain ⟨C, hnest, hCu, hCl, hC₀, hC₁⟩ := (hr1.and ((eventually_all.2 hr2).and
    ((eventually_all.2 hla').and ((eventually_ge_atTop C₀).and
      (eventually_all.2 fun i => eventually_ge_atTop (C₁ i)))))).exists
  obtain ⟨m, hm₀, hm₁⟩ := ((eventually_ge_atTop m₀).and
    (eventually_all.2 fun i => eventually_ge_atTop (m₁ i))).exists
  obtain ⟨M, hM₀, hM₁⟩ := ((eventually_ge_atTop M₀).and
    (eventually_all.2 fun i => eventually_ge_atTop (M₁ i))).exists
  have hneck : HasNecks D.closedPiece (fun i => (E i).openPiece) (fun i => D.point (p i))
      (fun i => V.map (e (p i))) a a' r C δ₀ := ⟨fun i => ⟨ha i, ha' i⟩, hCu, hCl⟩
  obtain ⟨Λ₀, η₀, lam₀, hη₀, hlam₀, n₁, C₂, M₂, hglue⟩ := exists_isFramed_glue
    (U := Fin k × Fin 2 ⊕ Unit) (Q := Fin n) (U' := fun i => Fin (k' i) × Fin 2)
    (Q' := fun i => Fin (n' i)) hV.isFamily hV.isLagrangianCone hN m C M hr0 hδ δ
  -- the scales
  let lam : ℝ → ι → ℝ := fun s i => (a' i / a i * Real.exp (-s)) ^ (κ (e (p i)))⁻¹
  have hlam (s i) : 0 < lam s i :=
    Real.rpow_pos_of_pos (mul_pos (div_pos (ha' i) (ha i)) (Real.exp_pos _)) _
  have hlim (i : ι) : Tendsto (fun s => lam s i) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (a' i / a i)).rpow_const
      (p := (κ (e (p i)))⁻¹) (.inr (inv_pos.2 (hκp i)).le)
    rwa [mul_zero, Real.zero_rpow (inv_pos.2 (hκp i)).ne'] at h1
  have hexp (s i) : Real.exp (-s) = a i / a' i * lam s i ^ κ (e (p i)) := by
    have h1 := ha i
    have h2 := ha' i
    rw [Real.rpow_inv_rpow (by positivity) (hκp i).ne']
    field_simp
  -- the maps
  have key : ∀ η > 0, ∀ᶠ s in atTop, ∃ u, IsGluedMap L D.closedPiece (fun i => (E i).openPiece)
      (fun i => D.point (p i)) (lam s) (fun _ => Real.exp (-s)) r C (max Λ₀ 2) η δ (T s) u ∧
        eLpNorm (defect N (T s).acs (starPiece D E p δ (lam s) (T s) u).marks u) 4
          (area (starPiece D E p δ (lam s) (T s) u).marks
            (endWeight (starPiece D E p δ (lam s) (T s) u).marks δ δ)) ≤ ENNReal.ofReal η :=
    fun η hη => by
      obtain ⟨lam₁, hlam₁, C', hpre⟩ := exists_isGluedMap (U := Fin k × Fin 2 ⊕ Unit) (Q := Fin n)
        (U' := fun i => Fin (k' i) × Fin 2) (Q' := fun i => Fin (n' i))
        hV.isFamily hV.isLagrangianCone hN (fun i => hκ (e (p i))) m C hr0 hδ hδ₀
        (one_lt_two.trans_le (le_max_right Λ₀ 2)) hη hη
      filter_upwards [h.eventually_agreeAlong hκ hκ' hlam hlim hexp (max Λ₀ 2),
        eventually_all.2 (h.eventually_agreeAlong_lower hκ hκ' hlam hlim hexp (max Λ₀ 2)),
        eventually_all.2 fun i => (hlim i).eventually_lt_const hlam₁] with s hs hs' hs''
      have hf₀' := hf₀.mono hm₀ hC₀ hM₀
      have hf₁' (i : ι) := (hf₁ i).mono (hm₁ i) (hC₁ i) (hM₁ i)
      obtain ⟨u, hu, hu'⟩ := hpre D.closedPiece (fun i => (E i).openPiece) (fun i => D.point (p i))
        a a' (lam s) (fun _ => Real.exp (-s)) (T s) 0 0 hDT (fun i => (h.isEndDisc_lower i).1)
        (h.mem s) hf₀'.isAdmissible.isMarking (fun i => (hf₁' i).isAdmissible.isMarking)
        hf₀'.isAdmissible.card_le (fun i => (hf₁' i).isAdmissible.card_le) hf₀'.isBoundedMap
        (fun i => (hf₁' i).isBoundedMap) hnest hneck (fun i => ⟨hlam s i, hs'' i, hexp s i⟩) le_rfl
        (fun _ => le_rfl) hs hs' ((MarkedDisc.eLpNorm_defect hN h.isEndDisc.2 δ δ).trans_le zero_le)
        fun i => (MarkedDisc.eLpNorm_defect hN (h.isEndDisc_lower i).2 δ 0).trans_le zero_le
      refine ⟨u, hu, hu'.trans_eq ?_⟩
      simp
  obtain ⟨u, hu⟩ := exists_forall_eventually (fun η η' s u hη h => ⟨h.1.mono le_rfl hη,
    h.2.trans (ENNReal.ofReal_le_ofReal hη)⟩) key
  exact ⟨{
    radius := r
    size := C
    margin := max Λ₀ 2
    exponent := fun i => κ (e (p i))
    upper := a
    lower := a'
    scale := lam
    map := u
    radius_pos := ⟨hr0, by linarith⟩
    one_lt_margin := one_lt_two.trans_le (le_max_right _ _)
    isNest := hnest
    isConicMap := fun i => ⟨hκp i, hκ _⟩
    hasNecks := hneck
    scale_pos := hlam
    tendsto_scale := hlim
    exp_neg := hexp
    isGluedMap := fun η hη => (hu η hη).mono fun s hs => hs.1
    defect_le := fun η hη => (hu η hη).mono fun s hs => hs.2
    exists_isFramed := ⟨n₁, C₂, M₂, by
      filter_upwards [hu η₀ hη₀, eventually_all.2 fun i => (hlim i).eventually_lt_const hlam₀] with
        s hs hs'
      exact hglue _ _ _ _ _ _ _ (hf₀.mono hm₀ hC₀ hM₀)
        (fun i => (hf₁ i).mono (hm₁ i) (hC₁ i) (hM₁ i)) hnest
        (fun i => ⟨hlam s i, hs' i, Real.exp_pos _⟩) (h.mem s)
        (hs.1.mono (le_max_left _ _) le_rfl)⟩ }⟩

end KnotContact.Gluing

end
