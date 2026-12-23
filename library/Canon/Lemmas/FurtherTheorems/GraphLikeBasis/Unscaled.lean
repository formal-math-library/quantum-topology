/-
Coloured graphs whose vectors do not scale by powers of `1 - A²`.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelExists.Exists
import Canon.Lemmas.FurtherTheory.TwistEigenvalue.Functional
import Canon.Lemmas.Manifold.SphereConnected
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatLinks
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.RaisedCores
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Recore
import Canon.Lemmas.Skein.TrunkGraph
import Canon.Lemmas.TemperleyLieb.JonesWenzlTwoSum
import Canon.Lemmas.WRT.ClosedValueIntegral
import Canon.Lemmas.WRT.PointStateSpace.Empty
import Canon.Lemmas.WRT.PointStateSpace.TorusGluing

/-!
# Coloured graphs do not scale

At a root of unity `A` of order fourteen the values of links in the 3-sphere lie in `η ℤ[A²]`, where
`1 - A²` does not divide one, and the colours up to two have Jones–Wenzl elements with coefficients
in `ℤ[A²]`.  So a vector of a coloured graph whose value is `η` times a number that divides one is
no vector of this graph after division by a power of `1 - A²`.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_ne_pow_smul`: such vectors in a solid torus.
* `FurtherTheorems.GraphLikeBasis.exists_isTangleState_trunk`: the curves of two loops on a trunk.
-/

open scoped Manifold ContDiff
open BordismB Set Function Skein WRT TemperleyLiebB

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

section Seven

variable {A : ℂˣ} (hA : IsPrimitiveRoot (A : ℂ) (2 * 7))
include hA

/-- The number `1 - A²` does not divide one in `ℤ[A²]`. -/
theorem inv_pow_notMem {k : ℕ} (hk : 0 < k) :
    (1 - (A : ℂ) ^ 2)⁻¹ ^ k ∉ Subring.closure {(A : ℂ) ^ 2} := by
  intro h
  have hp : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hq : (A : ℂ) ^ 2 ∈ Subring.closure {(A : ℂ) ^ 2} := Subring.subset_closure rfl
  have hne : 1 - (A : ℂ) ^ 2 ≠ 0 := sub_ne_zero.2 fun h =>
    hA.pow_ne_one_of_pos_of_lt (by norm_num : 2 ≠ 0) (by norm_num) h.symm
  refine (isMaximal_span_one_sub hA).ne_top (Ideal.eq_top_of_isUnit_mem _
    (Ideal.mem_span_singleton_self _) (IsUnit.of_mul_eq_one
      ⟨_, mul_mem h (pow_mem (sub_mem (one_mem _) hq) (k - 1))⟩ (Subtype.ext ?_)))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  show (1 - (A : ℂ) ^ 2) * ((1 - (A : ℂ) ^ 2)⁻¹ ^ (k + 1) * (1 - (A : ℂ) ^ 2) ^ (k + 1 - 1)) = 1
  rw [Nat.add_sub_cancel, inv_pow, pow_succ]
  field_simp
  ring

variable {δ : ℂ} (hδ : δ = -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)
include hδ

/-- The cubic equation of the value `δ` of a circle. -/
theorem circle_cubic : δ ^ 3 - δ ^ 2 - 2 * δ + 1 = 0 := by
  have hs := (hA.pow (by norm_num) rfl : IsPrimitiveRoot ((A : ℂ) ^ 2) 7).geom_sum_eq_zero
    (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hs
  have h2 : ((A⁻¹ : ℂˣ) : ℂ) ^ 2 * (A : ℂ) ^ 2 = 1 := by rw [← mul_pow, A.inv_mul, one_pow]
  subst hδ
  generalize (A : ℂ) ^ 2 = x at *
  generalize ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = y at *
  have hs' : x ^ 3 + x ^ 2 + x + 1 + y + y ^ 2 + y ^ 3 = 0 := by
    linear_combination y ^ 3 * hs + (-(y ^ 2 * x ^ 2 + y * x + 1) * (x ^ 3 + x ^ 2 + x + 1) -
      y * (y * x + 1) - y ^ 2) * h2
  linear_combination -hs' - (3 * x + 3 * y + 2) * h2

/-- The value `δ` of a circle and `1 - δ⁻¹` divide one in `ℤ[A²]`. -/
theorem exists_mul_eq_one : (∃ y ∈ Subring.closure {(A : ℂ) ^ 2}, δ * y = 1) ∧
    ∃ y ∈ Subring.closure {(A : ℂ) ^ 2}, (1 - δ⁻¹) * y = 1 := by
  have h := circle_cubic hA hδ
  have hd : δ ≠ 0 := by rintro rfl; norm_num at h
  have hq : (A : ℂ) ^ 2 ∈ Subring.closure {(A : ℂ) ^ 2} := Subring.subset_closure rfl
  have hm : δ ∈ Subring.closure {(A : ℂ) ^ 2} := by
    have h1 : ((A : ℂ) ^ 2) ^ 6 * (A : ℂ) ^ 2 = 1 := by
      rw [← pow_succ, ← pow_mul]; exact hA.pow_eq_one
    have h2 : ((A⁻¹ : ℂˣ) : ℂ) ^ 2 * (A : ℂ) ^ 2 = 1 := by rw [← mul_pow, A.inv_mul, one_pow]
    rw [hδ, mul_right_cancel₀ (pow_ne_zero 2 A.ne_zero) (h2.trans h1.symm)]
    exact sub_mem (neg_mem hq) (pow_mem hq 6)
  have h2 : (2 : ℂ) ∈ Subring.closure {(A : ℂ) ^ 2} := ofNat_mem _ 2
  refine ⟨⟨-δ ^ 2 + δ + 2, add_mem (add_mem (neg_mem (pow_mem hm 2)) hm) h2, by
    linear_combination -h⟩, δ * ((δ - 1) ^ 2 + 2 * (δ - 1) - 1), mul_mem hm (sub_mem (add_mem
      (pow_mem (sub_mem hm (one_mem _)) 2) (mul_mem h2 (sub_mem hm (one_mem _)))) (one_mem _)), ?_⟩
  field_simp
  linear_combination h

open FurtherTheory in
/-- The coefficients of the Jones–Wenzl element on at most two strands lie in `ℤ[A²]`, and their sum
divides one there. -/
theorem coefficient_mem {n : ℕ} (hn : n ≤ 2) :
    (∀ D, (TL.basis ℂ δ n).repr (jonesWenzl ℂ δ n) D ∈ Subring.closure {(A : ℂ) ^ 2}) ∧
      ∃ y ∈ Subring.closure {(A : ℂ) ^ 2},
        (∑ D, (TL.basis ℂ δ n).repr (jonesWenzl ℂ δ n) D) * y = 1 := by
  obtain ⟨⟨y, hy, hy'⟩, h⟩ := exists_mul_eq_one hA hδ
  rcases hn.lt_or_eq with h1 | rfl
  · have h2 := repr_jonesWenzl_le_one δ (Nat.lt_succ_iff.1 h1)
    have := subsingleton_diagram (Nat.lt_succ_iff.1 h1)
    exact ⟨fun D => h2 D ▸ one_mem _, 1, one_mem _, by
      rw [Fintype.sum_subsingleton _ (Diagram.id n), h2, one_mul]⟩
  · refine ⟨fun D => ?_, ?_⟩
    · rw [repr_jonesWenzl_two, Ring.inverse_eq_inv', inv_eq_of_mul_eq_one_right hy']
      split_ifs
      exacts [one_mem _, neg_mem hy]
    · have hu : (Finset.univ : Finset (Diagram 2 2)) =
          {Diagram.id 2, Diagram.cupCap 0 (Nat.lt_succ_self 1)} := by decide
      simp only [repr_jonesWenzl_two]
      rwa [hu, Finset.sum_pair (by decide), if_pos rfl, if_neg (by decide), ← sub_eq_add_neg,
        Ring.inverse_eq_inv']

end Seven

section Cores

variable {E H W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace W] [ChartedSpace H W]

/-- **Parallel cores over given sets.**  Some map to level zero carries parallel cores of a band
onto the given sets. -/
theorem exists_map_cores {F ι : Type} (hF : Cardinal.mk F ≤ Cardinal.continuum) [Countable ι]
    [Nonempty ι] {C : ι → Set F} (hC : ∀ i, (C i).Nonempty) {b : ℝ × ℝ → W}
    (hb : IsBandFamily I fun _ : Fin 1 => b) :
    ∃ (a : ι → ℝ) (κ : W → F × ℝ), (∀ i, |a i| ≤ 1 / 4) ∧ (∀ x, (κ x).2 = 0) ∧
      ∀ i, κ '' range (fun s => b (s, a i)) = C i ×ˢ {0} := by
  obtain ⟨a⟩ : Nonempty (ι ↪ Icc (0 : ℝ) (1 / 4)) := (Cardinal.le_def _ _).1
    ((Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum).trans_eq
      (Cardinal.mk_Icc_real (by norm_num)).symm)
  have hn : ∀ i, Nonempty (C i) := fun i => (hC i).to_subtype
  have hg : ∀ i, ∃ g : Ico (0 : ℝ) 1 → C i, Surjective g := fun i => by
    obtain ⟨f⟩ := (Cardinal.le_def _ _).1
      (((Cardinal.mk_set_le (C i)).trans hF).trans_eq (Cardinal.mk_Ico_real one_pos).symm)
    exact ⟨invFun f, invFun_surjective f.injective⟩
  choose g hg using hg
  let c : ι × Ico (0 : ℝ) 1 → W := fun q => b (q.2, a q.1)
  have ha : ∀ i, |(a i : ℝ)| ≤ 1 / 4 := fun i => by
    rw [abs_of_nonneg (a i).2.1]; exact (a i).2.2
  have hc : Injective c := fun q q' h => by
    obtain ⟨-, h1, k, hk⟩ := hb.2.2.2.1 0 0 _ _ _ _ ((ha q.1).trans (by norm_num))
      ((ha q'.1).trans (by norm_num)) h
    refine Prod.ext (a.injective (Subtype.ext h1)) (Subtype.ext ?_)
    have h2 : (k : ℝ) < 1 := by linarith [q.2.2.1, q'.2.2.2]
    have h3 : (-1 : ℝ) < k := by linarith [q.2.2.2, q'.2.2.1]
    obtain rfl : k = 0 := le_antisymm (Int.lt_add_one_iff.1 (by exact_mod_cast h2))
      (Int.add_one_le_iff.2 (by exact_mod_cast h3))
    simpa using hk.symm
  refine ⟨fun i => a i, fun x => (extend c (fun q => (g q.1 q.2 : F)) (fun _ => (hC
    (Classical.arbitrary ι)).choose) x, 0), ha, fun _ => rfl, fun i => ?_⟩
  ext y
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    have hs : b (s, a i) = c (i, ⟨Int.fract s, Int.fract_nonneg s, Int.fract_lt_one s⟩) := by
      have hp : Periodic (fun s => b (s, (a i : ℝ))) 1 := fun s => hb.2.1 0 s _
      simpa using (hp.sub_int_mul_eq ⌊s⌋ (x := s)).symm
    dsimp only
    rw [hs, hc.extend_apply]
    exact ⟨(g i _).2, rfl⟩
  · rintro ⟨hy, hy0⟩
    obtain ⟨s, hs⟩ := hg i ⟨y.1, hy⟩
    refine ⟨_, ⟨s, rfl⟩, Prod.ext ?_ hy0.symm⟩
    have hs' : b (s, a i) = c (i, s) := rfl
    dsimp only
    rw [hs', hc.extend_apply, hs]

end Cores

/-- **An integral functional.**  A functional of the space of the torus at a primitive root of order
fourteen sends all links of a solid torus into `η ℤ[A²]` and one band to `η δ`. -/
theorem exists_integral_linearMap {A : ℂˣ} (hA : IsPrimitiveRoot (A : ℂ) (2 * 7)) :
    ∃ (H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
      (b : ℝ × ℝ → H.toBordismB.carrier)
      (φ : PointStateSpace 7 A (BandedPoints.empty flatTorusExtended) →ₗ[ℂ] ℂ),
      IsBandFamily (𝓡∂ (2 + 1)) (fun _ : Fin 1 => b) ∧
      ∀ T hT,
        (T = bandSet (fun _ : Fin 1 => b) →
          φ (.mk 7 A ⟨⟨ExtendedSurface.empty, inferInstance⟩, H, T, hT⟩) =
            eta 7 A * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) ∧
        ∃ x ∈ Subring.closure {(A : ℂ) ^ 2},
          φ (.mk 7 A ⟨⟨ExtendedSurface.empty, inferInstance⟩, H, T, hT⟩) = eta 7 A * x := by
  classical
  have hp : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨H, N, j₁, j₂, hG, hc, hrange, hbd⟩ := exists_torusGluing
  obtain ⟨b, -, L₀, -, -, -, -, -, hb, -, h₀, -, -, -, v₀, -⟩ :=
    exists_raisedCores 7 A hG hrange hbd
  have hK : (BandedPoints.empty flatTorusExtended).IsTangle N.toBordismB.inCollar ∅ :=
    (PointStateSpace.isTangle_empty_inCollar_iff N _).2 ⟨∅, by simp [FramedLink.coe_empty]⟩
  let z : PointFilling (BandedPoints.empty flatTorusExtended) → ℂ := fun G =>
    if G.IsGluedValue 7 A N ∅ (eta 7 A * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) then
      eta 7 A * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)
    else if h : ∃ w, G.IsGluedValue 7 A N ∅ w then h.choose else 0
  have hz : ∀ G, G.IsGluedValue 7 A N ∅ (z G) ∨
      ((¬ ∃ w, G.IsGluedValue 7 A N ∅ w) ∧ z G = 0) := fun G => by
    by_cases h0 : G.IsGluedValue 7 A N ∅ (eta 7 A * (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2))
    · exact Or.inl (by simpa only [z, if_pos h0] using h0)
    by_cases h : ∃ w, G.IsGluedValue 7 A N ∅ w
    · exact Or.inl (by simpa only [z, if_neg h0, dif_pos h] using h.choose_spec)
    · exact Or.inr ⟨h, by simp only [z, if_neg h0, dif_neg h]⟩
  obtain ⟨φ, hφ⟩ := FurtherTheory.TwistEigenvalue.exists_linearMap_mk N hK hz
  refine ⟨H, b, φ, hb, fun T hT => ⟨?_, ?_⟩⟩
  · rintro rfl
    exact (hφ _).trans (if_pos ⟨⟨BordismB.sphere 2, 0⟩, L₀, j₁, j₂, hG, by simpa using h₀, v₀⟩)
  · suffices h : ∃ x ∈ Subring.closure {(A : ℂ) ^ 2},
        z ⟨⟨ExtendedSurface.empty, inferInstance⟩, H, T, hT⟩ = eta 7 A * x by
      obtain ⟨x, hx, h⟩ := h
      exact ⟨x, hx, (hφ _).trans h⟩
    rcases hz ⟨⟨ExtendedSurface.empty, inferInstance⟩, H, T, hT⟩ with h | ⟨-, h⟩
    · obtain ⟨X, L, i₁, i₂, hX, -, hv⟩ := h
      have hcon : ConnectedSpace X.toBordismB.carrier := by
        have : ConnectedSpace (BordismB.sphere 2).carrier := Manifold.connectedSpace_sphere 3
        obtain ⟨ψ, hψ₁, hψ₂⟩ := BordismB.IsGluing.exists_comparison hG.1 hX.1
        exact (BordismB.IsGluing.bijective_comparison hG.1 hX.1 hψ₁ hψ₂).2.connectedSpace
          (BordismB.IsGluing.isLocalDiffeomorph_comparison hG.1 hX.1 hψ₁ hψ₂).contMDiff.continuous
      exact KirbyColour.exists_eq_eta_mul_of_isExtendedValue hA (by norm_num)
        (coe_mem_closure_sq (by norm_num) hA) (by norm_num) hcon hv
    · exact ⟨0, zero_mem _, by rw [h, mul_zero]⟩

/-- **Coloured graphs do not scale.**  Let the edges of a graph have colours up to two, with a set
of curves for each choice of diagrams on them.  Some map from a solid torus to the thickened surface
makes a band a tangle over all these curves.  Then no combination of tangles with the coefficients
of the coloured graph is `(1 - A²) ^ (-k)` times that of this band. -/
theorem exists_ne_pow_smul {F : Type} (hF : Cardinal.mk F ≤ Cardinal.continuum) {nE : ℕ}
    {σ : Fin nE → ℕ} (hσ : ∀ e, σ e ≤ 2) {C : (∀ e, Diagram (σ e) (σ e)) → Set F}
    (hC : ∀ D, (C D).Nonempty) :
    ∃ (A : ℂˣ) (H : ExtendedBordismB ExtendedSurface.empty flatTorusExtended)
      (κ : H.toBordismB.carrier → F × ℝ) (T : Set H.toBordismB.carrier)
      (hT : (BandedPoints.empty flatTorusExtended).IsTangle H.toBordismB.outCollar T)
      (K : (∀ e, Diagram (σ e) (σ e)) → Set H.toBordismB.carrier),
      let c := fun D : ∀ e, Diagram (σ e) (σ e) =>
        ∏ e, (TL.basis ℂ (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) (σ e)).repr
          (jonesWenzl ℂ _ (σ e)) (D e)
      (∀ D, IsRelFramingOf (𝓡∂ (2 + 1)) univ (fun j t => H.toBordismB.outCollar
        (Manifold.halfLineMk 0, (BandedPoints.empty flatTorusExtended).cable j t)) T (K D) ∧
          κ '' K D = C D ×ˢ {0}) ∧
      (∀ x, (κ x).2 = 0) ∧ 1 - (A : ℂ) ^ 2 ≠ 0 ∧
      ∀ w : (∀ e, Diagram (σ e) (σ e)) → PointStateSpace 7 A (BandedPoints.empty flatTorusExtended),
        (∀ D, ∃ T' hT', .mk 7 A ⟨⟨ExtendedSurface.empty, inferInstance⟩, H, T', hT'⟩ = w D) →
          ∀ k, 0 < k → (1 - (A : ℂ) ^ 2)⁻¹ ^ k • ∑ D, c D •
            PointStateSpace.mk 7 A ⟨⟨ExtendedSurface.empty, inferInstance⟩, H, T, hT⟩ ≠
              ∑ D, c D • w D := by
  have hA' := Complex.isPrimitiveRoot_exp (2 * 7) (by norm_num)
  let A : ℂˣ := Units.mk0 _ (hA'.ne_zero (by norm_num))
  have hA : IsPrimitiveRoot (A : ℂ) (2 * 7) := hA'
  obtain ⟨H, b, φ, hb, hφ⟩ := exists_integral_linearMap hA
  have := fun e => (⟨Diagram.id (σ e)⟩ : Nonempty (Diagram (σ e) (σ e)))
  obtain ⟨a, κ, ha, hκ, hC'⟩ := exists_map_cores hF hC hb
  have hi : IsEmpty (Fin (BandedPoints.empty flatTorusExtended).strandCount) :=
    FlatLinks.isEmpty_fin_strandCount
  have hT : (BandedPoints.empty flatTorusExtended).IsTangle H.toBordismB.outCollar
      (bandSet fun _ : Fin 1 => b) :=
    (PointStateSpace.isTangle_empty_outCollar_iff H _).2 ⟨⟨_, 1, _, hb, rfl⟩, rfl⟩
  refine ⟨A, H, κ, _, hT, fun D => range fun s => b (s, a D), fun D => ⟨?_, hC' D⟩, hκ,
    sub_ne_zero.2 fun h => hA.pow_ne_one_of_pos_of_lt (by norm_num : 2 ≠ 0) (by norm_num) h.symm,
    fun w hw k hk he => ?_⟩
  · have hparam : IsRelLinkParam (𝓡∂ (2 + 1)) univ
        (fun j t => H.toBordismB.outCollar
          (Manifold.halfLineMk 0, (BandedPoints.empty flatTorusExtended).cable j t))
        (fun _ : Fin 1 => b) (Fin.elim0 : Fin 0 → ℝ × ℝ → H.toBordismB.carrier) :=
      ⟨hb, fun _ _ _ _ => by simp, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
        fun _ j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun i => hi.elim i⟩
    obtain ⟨h1, h2⟩ := isRelLinkParam_recore hparam (gb := fun _ _ => a D) (ga := fun j => j.elim0)
      (fun _ => contDiff_const) (fun _ _ => rfl) (fun _ _ => ha D) (fun j => j.elim0)
      (fun j => j.elim0) fun j => j.elim0
    have h3 : (bandSet fun _ : Fin 1 => b) = (bandSet fun _ : Fin 1 => b) ∪
        arcSet (Fin.elim0 : Fin 0 → ℝ × ℝ → H.toBordismB.carrier) := by
      rw [eq_comm, union_eq_left]
      rintro x ⟨j, -⟩
      exact j.elim0
    refine ⟨⟨_, _, _, _, ⟨⟨fun _ => 1, fun _ => abs_one, by simpa using hparam⟩,
      fun j => j.elim0⟩, h3⟩, _, _, _, _, h1, h3.trans h2.symm, ?_⟩
    ext x
    simp [recore]
  · have hp : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    have hη : eta 7 A ≠ 0 := fun h => by
      obtain ⟨u, hu⟩ := KirbyColour.exists_unit_eq_eta_mul (by norm_num) hA
        (coe_mem_closure_sq (by norm_num) hA) (by norm_num)
      rw [h, zero_mul] at hu
      exact u.ne_zero (Subtype.ext hu)
    choose T' hT' hw using hw
    choose x hx hφx using fun D => (hφ (T' D) (hT' D)).2
    choose hc y hy hy' using fun e => coefficient_mem hA rfl (hσ e)
    obtain ⟨⟨u, hu, hu'⟩, -⟩ := exists_mul_eq_one hA rfl
    refine inv_pow_notMem hA hk ?_
    have h1 := congrArg φ he
    simp only [map_smul, map_sum, ← hw, hφx, smul_eq_mul, (hφ _ hT).1 rfl] at h1
    rw [← Finset.sum_mul, ← Fintype.piFinset_univ, ← Finset.prod_univ_sum] at h1
    simp only [mul_left_comm _ (eta 7 A)] at h1
    rw [← Finset.mul_sum] at h1
    have h2 := Finset.prod_congr (Eq.refl (Finset.univ : Finset (Fin nE))) fun e _ => hy' e
    rw [Finset.prod_mul_distrib, Finset.prod_const_one] at h2
    have h3 := mul_left_cancel₀ hη h1
    convert mul_mem (mul_mem (sum_mem (S := Subring.closure {(A : ℂ) ^ 2})
      (t := Fintype.piFinset fun _ => Finset.univ) fun D _ => mul_mem (prod_mem fun e _ =>
        hc e (D e)) (hx D)) (prod_mem fun e (_ : e ∈ Finset.univ) => hy e)) hu using 1
    rw [← h3]
    linear_combination (-(1 - (A : ℂ) ^ 2)⁻¹ ^ k) *
      ((-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) * u * h2 + hu')

open TwicePuncturedPlane

/-- The plane without two points has the cardinality of the continuum at most. -/
theorem mk_region_le : Cardinal.mk region ≤ Cardinal.continuum :=
  (Cardinal.mk_subtype_le _).trans
    (Complex.orthonormalBasisOneI.repr.toEquiv.cardinal_eq.symm.trans Cardinal.mk_complex).le

/-- Two loops coloured one on sticks two and a trunk zero or two have curves for all diagrams. -/
theorem exists_isTangleState_trunk {e : ℕ} (he : e ≤ 1) :
    ∃ C : (∀ i, Diagram ((![1, 1, 2 * 1, 2 * 1, 2 * e] : Fin 5 → ℕ) i)
        ((![1, 1, 2 * 1, 2 * 1, 2 * e] : Fin 5 → ℕ) i)) → Set region,
      ∀ D, (C D).Nonempty ∧
        TrunkGraph.graph.IsTangleState ![1, 1, 2 * 1, 2 * 1, 2 * e] D (C D) := by
  obtain ⟨k, ξ, x, -, L, hL, -⟩ := FurtherTheory.ColouredRelExists.exists_isColouredRelSkein
    (G := TrunkGraph.graph) (colour := ![1, 1, 2 * 1, 2 * 1, 2 * e])
    ((Manifold.Orientation.euclidean 2).restrictOpens region) 1 (by
      interval_cases e <;> simp only [StripGraph.halfEdges, TrunkGraph.graph] <;> decide) (by
      interval_cases e <;> simp only [StripGraph.halfEdges, TrunkGraph.graph] <;> decide)
  choose C hC using fun D => (hL D).2
  exact ⟨C, fun D => ⟨FlatLinks.nonempty_of_isTangleState (e := 0) (by simp) (hC D).1, (hC D).1⟩⟩

end FurtherTheorems.GraphLikeBasis
