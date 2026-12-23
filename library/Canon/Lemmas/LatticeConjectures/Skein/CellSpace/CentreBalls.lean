import Canon.Lemmas.LatticeConjectures.Skein.CellSpace.CentreCharts
import Canon.Lemmas.LatticeConjectures.Skein.Realisation.RadialPush

/-!
# Balls at the centres of the three-cells

In the space of a cellulation the points with positive three-cell coordinate whose last two
coordinates add up to more than a number `ρ < 1` fall into open three-spaces, one for each
three-cell, and any compact set of such points lies in their closed unit balls.

## Main definitions

* `LatticeConjectures.SimplexGluing.coordinate`: a barycentric coordinate on a glued space.

## Main results

* `LatticeConjectures.exists_radialChart`: an open set bounded by a radial function is all of
  space.
* `LatticeConjectures.PlaquetteCurves.exists_centreBalls`: the balls.
-/

noncomputable section

namespace LatticeConjectures

open Set Function Topology

/-- The part of space in which a continuous, nonnegative, positively homogeneous function is less
than one is an open image of all of space. -/
theorem exists_radialChart {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {κ : H → ℝ}
    (hκ : Continuous κ) (h0 : ∀ x, 0 ≤ κ x) (hs : ∀ s x, 0 ≤ s → κ (s • x) = s * κ x) :
    ∃ Ψ : H → H, IsOpenEmbedding Ψ ∧ range Ψ = {x | κ x < 1} := by
  have hpos : ∀ x, (0 : ℝ) < 1 + κ x := fun x => by linarith [h0 x]
  have hto : ∀ x, κ ((1 + κ x)⁻¹ • x) = κ x / (1 + κ x) := fun x => by
    rw [hs _ _ (inv_nonneg.2 (hpos x).le)]
    ring
  have hinv : ∀ x, κ x < 1 → κ ((1 - κ x)⁻¹ • x) = κ x / (1 - κ x) := fun x hx => by
    rw [hs _ _ (inv_nonneg.2 (sub_pos.2 hx).le)]
    ring
  let e : H ≃ₜ {x | κ x < 1} :=
    { toFun := fun x => ⟨(1 + κ x)⁻¹ • x, by
        rw [mem_ofPred_eq, hto, div_lt_one (hpos x)]
        linarith⟩
      invFun := fun y => (1 - κ y)⁻¹ • (y : H)
      left_inv := fun x => by
        have := hpos x
        dsimp only
        rw [hto, smul_smul,
          show (1 - κ x / (1 + κ x))⁻¹ * (1 + κ x)⁻¹ = 1 by field_simp; ring, one_smul]
      right_inv := fun y => Subtype.ext <| by
        have hy : κ y < 1 := y.2
        have := sub_pos.2 hy
        dsimp only
        rw [hinv _ hy, smul_smul,
          show (1 + κ y / (1 - κ y))⁻¹ * (1 - κ y)⁻¹ = 1 by field_simp; ring, one_smul]
      continuous_toFun := Continuous.subtype_mk
        (((continuous_const.add hκ).inv₀ fun x => (hpos x).ne').smul continuous_id) fun x => by
          change κ ((1 + κ x)⁻¹ • x) < 1
          rw [hto, div_lt_one (hpos x)]
          linarith
      continuous_invFun :=
        ((continuous_const.sub (hκ.comp continuous_subtype_val)).inv₀
          fun y => (sub_pos.2 (show κ (y : H) < 1 from y.2)).ne').smul continuous_subtype_val }
  refine ⟨Subtype.val ∘ e,
    (isOpen_lt hκ continuous_const).isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding, ?_⟩
  rw [range_comp, e.surjective.range_eq, image_univ, Subtype.range_coe]

namespace PlaquetteCurves

open SimplexGluing

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [Finite V] [Fintype E]
  {Γ : CombinatorialMapB D V E F} {P : Type*} (L : PlaquetteCurves Γ P) (hL : L.IsCellulation)

include hL

/-- The points of the star of a three-cell whose last two coordinates add up to more than `ρ < 1`
form an open three-space. -/
theorem exists_centreSpace {ρ : ℝ} (hρ : ρ < 1)
    (K : Quotient (changeSetoid L.change {i | i ≠ 3})) :
    ∃ β : EuclideanSpace ℝ (Fin 3) → L.cellulatedSpace, IsOpenEmbedding β ∧
      range β = {y | ∃ f t, Quotient.mk _ f = K ∧ 0 < (t : stdSimplex ℝ (Fin 4)).1 3 ∧
        ρ < t.1 2 + t.1 3 ∧ L.toCellulatedSpace f t = y} := by
  obtain ⟨b, e, hb, hrange, hcone⟩ := L.exists_centreChart hL K
  let g : L.cellulatedSpace → ℝ := fun y =>
    coordinate (c := L.change) 2 y + coordinate (c := L.change) 3 y
  have hg : Continuous g := (continuous_coordinate 2).add (continuous_coordinate 3)
  let height : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => g (b x) * (1 + ‖x‖) - 1
  have hheight : ∀ (f : ClassFlag L.change {i | i ≠ 3} K) (u : stdSimplex ℝ (Fin 3)) (r : ℝ),
      0 ≤ r → height (r • (e (SimplexGluing.mk _ f u) : EuclideanSpace ℝ (Fin 3))) = r * u.1 2 := by
    intro f u r hr
    have hn : ‖r • (e (SimplexGluing.mk _ f u) : EuclideanSpace ℝ (Fin 3))‖ = r := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 (e _).2, mul_one, Real.norm_eq_abs,
        abs_of_nonneg hr]
    have h1 : (1 : ℝ) + r ≠ 0 := by positivity
    have hm : ∀ i f t, coordinate (c := L.change) i (L.toCellulatedSpace f t) = t.1 i :=
      fun _ _ _ => rfl
    simp only [height, g, hn]
    rw [hcone f u r hr, hm, hm]
    have key : ∀ h : 1 / (1 + r) ∈ Icc (0 : ℝ) 1,
        ((coneSimplex u _ h).1 2 + (coneSimplex u _ h).1 3) * (1 + r) - 1 = r * u.1 2 := by
      intro h
      rw [show (coneSimplex u _ h).1 2 = _ from coneSimplex_castSucc u _ h 2,
        coneSimplex_last]
      field_simp
      ring
    exact key _
  have hray : ∀ x : EuclideanSpace ℝ (Fin 3), ∃ (f : ClassFlag L.change {i | i ≠ 3} K)
      (u : stdSimplex ℝ (Fin 3)),
      x = ‖x‖ • (e (SimplexGluing.mk _ f u) : EuclideanSpace ℝ (Fin 3)) := by
    intro x
    obtain ⟨q, hq⟩ := exists_sphere_norm_smul_eq x
    obtain ⟨f, u, hfu⟩ := SimplexGluing.exists_mk_eq _ (e.symm q)
    exact ⟨f, u, by rw [hfu, e.apply_symm_apply, hq]⟩
  let κ : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => max 0 ((ρ * ‖x‖ - height x) / (1 - ρ))
  have hκ : Continuous κ :=
    continuous_const.max (((continuous_const.mul continuous_norm).sub
      (((hg.comp hb.continuous).mul (continuous_const.add continuous_norm)).sub
        continuous_const)).div_const _)
  have hs : ∀ s x, 0 ≤ s → κ (s • x) = s * κ x := by
    intro s x hs
    obtain ⟨f, u, hx⟩ := hray x
    have h1 : height (s • x) = s * height x := by
      conv_lhs => rw [hx, smul_smul, hheight f u _ (mul_nonneg hs (norm_nonneg x))]
      conv_rhs => rw [hx, hheight f u _ (norm_nonneg x)]
      ring
    simp only [κ]
    rw [h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, mul_max_of_nonneg _ _ hs, mul_zero]
    congr 1
    ring
  have hκg : ∀ x, κ x < 1 ↔ ρ < g (b x) := by
    intro x
    have hn := norm_nonneg x
    have h1 : (0 : ℝ) < 1 + ‖x‖ := by linarith
    simp only [κ, max_lt_iff, zero_lt_one, true_and, div_lt_one (sub_pos.2 hρ), height]
    constructor <;> intro h <;> nlinarith
  obtain ⟨Ψ, hΨ, hΨrange⟩ := exists_radialChart hκ (fun x => le_max_left _ _) hs
  refine ⟨b ∘ Ψ, hb.comp hΨ, ?_⟩
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    have hz : κ (Ψ z) < 1 := hΨrange.subset (mem_range_self z)
    obtain ⟨f, t, hf, ht, hft⟩ := hrange.subset (mem_range_self (Ψ z))
    refine ⟨f, t, hf, ht, ?_, hft⟩
    rw [hκg, ← hft] at hz
    exact hz
  · rintro ⟨f, t, hf, ht, hsum, rfl⟩
    obtain ⟨x, hx⟩ : L.toCellulatedSpace f t ∈ range b := by
      rw [hrange]
      exact ⟨f, t, hf, ht, rfl⟩
    obtain ⟨z, rfl⟩ : x ∈ range Ψ := by
      rw [hΨrange, mem_ofPred_eq, hκg, hx]
      exact hsum
    exact ⟨z, hx⟩

/-- **Balls at the centres.** For `ρ < 1` and a compact set of points with positive three-cell
coordinate whose last two coordinates add up to more than `ρ` there are disjoint open three-spaces
of such points, one for each three-cell, whose closed unit balls cover the set. -/
theorem exists_centreBalls {ρ : ℝ} (hρ : ρ < 1) {Z : Set L.cellulatedSpace} (hZ : IsCompact Z)
    (hZρ : ∀ y ∈ Z, ∃ f t, 0 < (t : stdSimplex ℝ (Fin 4)).1 3 ∧ ρ < t.1 2 + t.1 3 ∧
      L.toCellulatedSpace f t = y) :
    ∃ ball : Quotient (changeSetoid L.change {i | i ≠ 3}) → ℝ × ℝ × ℝ → L.cellulatedSpace,
      (∀ K, IsOpenEmbedding (ball K)) ∧
      (Pairwise fun K K' => Disjoint (range (ball K)) (range (ball K'))) ∧
      (∀ K, range (ball K) = {y | ∃ f t, Quotient.mk _ f = K ∧
        0 < (t : stdSimplex ℝ (Fin 4)).1 3 ∧ ρ < t.1 2 + t.1 3 ∧ L.toCellulatedSpace f t = y}) ∧
      ∀ y ∈ Z, ∃ K, y ∈ ball K '' {q | Skein.spaceNorm q ≤ 1} := by
  choose β hβ hrange using L.exists_centreSpace hL hρ
  have hdisj : Pairwise fun K K' => Disjoint (range (β K)) (range (β K')) := by
    intro K K' hne
    refine Set.disjoint_left.2 fun y hy hy' => hne ?_
    rw [hrange] at hy hy'
    obtain ⟨f, t, hf, ht, -, rfl⟩ := hy
    obtain ⟨f', t', hf', -, -, heq⟩ := hy'
    exact hf.symm.trans ((class_eq_of_mk_eq L.change heq.symm ht.ne').trans hf')
  obtain ⟨T, hT⟩ : ∃ T : EuclideanSpace ℝ (Fin 3) ≃ₜ ℝ × ℝ × ℝ,
      ∀ x, Skein.spaceNorm (T x) = ‖x‖ :=
    ⟨(EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.trans
      { toFun := fun x => (x 0, x 1, x 2)
        invFun := fun q => ![q.1, q.2.1, q.2.2]
        left_inv := fun x => by funext i; fin_cases i <;> rfl
        right_inv := fun q => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }, fun x => by
        rw [EuclideanSpace.norm_eq]
        simp [Skein.spaceNorm, Fin.sum_univ_three, Real.norm_eq_abs, Homeomorph.trans_apply,
          EuclideanSpace.equiv]
        rfl⟩
  have hbound : ∀ K, ∃ R : ℝ, 0 < R ∧ ∀ x, β K x ∈ Z → ‖x‖ ≤ R := by
    intro K
    have hcpt : IsCompact (β K ⁻¹' Z) := by
      rw [(hβ K).isEmbedding.isCompact_iff, image_preimage_eq_inter_range]
      refine hZ.of_isClosed_subset ?_ inter_subset_left
      have heq : Z ∩ range (β K) = Z ∩ (⋃ K' ∈ {K' | K' ≠ K}, range (β K'))ᶜ := by
        ext y
        simp only [mem_inter_iff, mem_compl_iff, mem_iUnion, not_exists, mem_ofPred_eq]
        refine and_congr_right fun hy => ⟨fun h K' hne h' =>
          Set.disjoint_left.1 (hdisj hne) h' h, fun h => ?_⟩
        obtain ⟨f, t, ht, hsum, rfl⟩ := hZρ y hy
        have hmem : L.toCellulatedSpace f t ∈ range (β (Quotient.mk _ f)) := by
          rw [hrange]
          exact ⟨f, t, rfl, ht, hsum, rfl⟩
        by_contra hK
        exact h _ (fun e => hK (e ▸ hmem)) hmem
      rw [heq]
      exact hZ.isClosed.inter
        (isOpen_biUnion fun K' _ => (hβ K').isOpen_range).isClosed_compl
    obtain ⟨R, hR⟩ := hcpt.isBounded.exists_norm_le
    exact ⟨max R 1, zero_lt_one.trans_le (le_max_right _ _),
      fun x hx => (hR x hx).trans (le_max_left _ _)⟩
  choose R hR0 hR using hbound
  let ψ : Quotient (changeSetoid L.change {i | i ≠ 3}) → ℝ × ℝ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    fun K => T.symm.trans (Homeomorph.smulOfNeZero (R K) (hR0 K).ne')
  have hball : ∀ K, range (β K ∘ ψ K) = range (β K) := fun K =>
    (ψ K).surjective.range_comp _
  refine ⟨fun K => β K ∘ ψ K, fun K => (hβ K).comp (ψ K).isOpenEmbedding,
    fun K K' hne => by simpa only [hball] using hdisj hne,
    fun K => (hball K).trans (hrange K), fun y hy => ?_⟩
  obtain ⟨f, t, ht, hsum, rfl⟩ := hZρ y hy
  obtain ⟨x, hx⟩ : L.toCellulatedSpace f t ∈ range (β (Quotient.mk _ f)) := by
    rw [hrange]
    exact ⟨f, t, rfl, ht, hsum, rfl⟩
  refine ⟨Quotient.mk _ f, T ((R (Quotient.mk _ f))⁻¹ • x), ?_, ?_⟩
  · rw [mem_ofPred_eq, hT, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hR0 _)),
      inv_mul_le_one₀ (hR0 _)]
    exact hR _ x (hx ▸ hy)
  · simp [ψ, hx, smul_inv_smul₀ (hR0 (Quotient.mk _ f)).ne']

end PlaquetteCurves

end LatticeConjectures
