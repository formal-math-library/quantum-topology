/-
Problems whose equations read moved points have the same sign.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.NearEquations

/-!
# Moved equations

The added equations of a framed problem with one end may read their values at points that are moved
by little, compared with the distance to the marked points: the problem remains framed, with bounds,
and its sign remains the same.

## Main results

* `KnotContact.exists_isInvertible_of_moved`: invertible operators with moved equations.
* `KnotContact.EndProblem.exists_isPiece_of_moved`: problems with moved equations.
* `KnotContact.EndOperator.IsCap.exists_hasSign_of_moved`: they have the same sign.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

open ScaledHalfPlane (BorderedOperator scale)

/-- Sums of norms do not grow when points are moved. -/
theorem sum_norm_mapDomain_le {E : Type*} [NormedAddCommGroup E] (f : ℂ →₀ E) (g : ℂ → ℂ)
    {w : ℂ → ℝ} (hw : ∀ z ∈ f.support, 0 ≤ w (g z)) :
    ((f.mapDomain g).sum fun z ℓ => w z * ‖ℓ‖) ≤ f.sum fun z ℓ => w (g z) * ‖ℓ‖ := by
  classical
  have h1 : ∀ z ∈ f.support.image g, 0 ≤ w z := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    exact hw x hx
  rw [Finsupp.sum_of_support_subset _ Finsupp.mapDomain_support _ fun _ _ => by simp]
  calc ∑ z ∈ f.support.image g, w z * ‖f.mapDomain g z‖
      ≤ ∑ z ∈ f.support.image g, w z * ∑ x ∈ f.support, ‖Finsupp.single (g x) (f x) z‖ := by
        refine Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left ?_ (h1 z hz)
        rw [Finsupp.mapDomain, Finsupp.sum_apply]
        exact norm_sum_le _ _
    _ = ∑ x ∈ f.support, ∑ z ∈ f.support.image g, w z * ‖Finsupp.single (g x) (f x) z‖ := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
    _ = f.sum fun z ℓ => w (g z) * ‖ℓ‖ := Finset.sum_congr rfl fun x hx => by
        rw [Finset.sum_eq_single (g x) (fun z _ h => by simp [Finsupp.single_eq_of_ne h])
          fun h => (h (Finset.mem_image_of_mem g hx)).elim, Finsupp.single_eq_same]

/-- An invertible operator remains so if its added equations read their values at points that are
moved by little at the scale of the marked points. -/
theorem exists_isInvertible_of_moved (n : ℕ) (A M : ℝ) : ∃ (η A' : ℝ), 0 < η ∧ A ≤ A' ∧
    ∀ {U Q : Type} [Fintype U] [Fintype Q] (P : BorderedOperator 3 U Q) (g : ℂ → ℂ),
      P.IsAdmissible n A → P.IsInvertible M →
        (∀ i, ∀ z ∈ (P.form i).support, g z ∈ upperHalf ∧ ‖g z - z‖ ≤ η * scale P.marks z) →
          { P with form := fun i => (P.form i).mapDomain g }.IsAdmissible n A' ∧
            { P with form := fun i => (P.form i).mapDomain g }.IsInvertible (2 * M) := by
  obtain ⟨C, hC, hv⟩ := ScaledHalfPlane.exists_norm_value_sub_le 3 n A
  set B : ℝ := |M| * (C * |A|) + 1 with hB
  have hB1 : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  set η : ℝ := min (1 / 4) ((2 * B)⁻¹ ^ 2)
  have hη : √η ≤ (2 * B)⁻¹ := Real.sqrt_le_left (by positivity) |>.2 (min_le_right _ _)
  have hA : A ≤ Real.exp |A| * |A| := (le_abs_self A).trans
    (le_mul_of_one_le_left (abs_nonneg A) (Real.one_le_exp (abs_nonneg A)))
  refine ⟨η, Real.exp |A| * |A|, by positivity, hA, fun {U Q} _ _ P g hP h hg => ?_⟩
  have hnear : ∀ i, ∀ z ∈ (P.form i).support, g z ∈ ScaledHalfPlane.nearby P.marks z ∧
      ‖g z - z‖ ≤ scale P.marks z / 4 := fun i z hz => by
    have h1 := ScaledHalfPlane.scale_nonneg P.marks z
    have h2 : ‖g z - z‖ ≤ 1 / 4 * scale P.marks z :=
      (hg i z hz).2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) h1)
    exact ⟨⟨(hg i z hz).1, mem_closedBall_iff_norm.2 (by linarith)⟩, by linarith⟩
  have hgz : ∀ i, ∀ z ∈ (P.form i).support, g z ∈ upperHalf \ P.marks := fun i z hz =>
    ScaledHalfPlane.nearby_subset hP.isMarking (hP.form_mem i z hz) (hnear i z hz).1
  have hmem : ∀ i, ∀ z ∈ ((P.form i).mapDomain g).support, z ∈ upperHalf \ P.marks :=
    fun i z hz => by
      classical
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hz)
      exact hgz i x hx
  have hsum : ∀ i, ((P.form i).sum fun z ℓ => ‖ℓ‖ / P.weight z) ≤ |A| := fun i =>
    (hP.sum_form_le i).trans (le_abs_self A)
  refine ⟨⟨hP.isMarking, hP.card_le, hP.isWeight.mono hA, hP.continuousOn_term,
    fun z hz => (hP.norm_term_le z hz).trans hA, hP.continuousOn_vector,
    fun j => (hP.eLpNorm_vector_le j).trans (ENNReal.ofReal_le_ofReal hA), hmem, fun i => ?_⟩,
    h.of_form (ε := (2 * B)⁻¹ * (C * |A|)) hP.isMarking hP.isWeight hP.form_mem hmem (by positivity)
      ?_ fun i ξ v hvc hξ => ?_⟩
  · have h1 := sum_norm_mapDomain_le (P.form i) g (w := fun z => (P.weight z)⁻¹)
      fun z hz => (inv_pos.2 (hP.isWeight.pos _ (hgz i z hz))).le
    simp only [← div_eq_inv_mul] at h1
    refine h1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (hsum i) (Real.exp_pos _).le))
    rw [Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    have h2 := hP.isWeight.pos z (hP.form_mem i z hz)
    have h3 := hP.isWeight.pos _ (hgz i z hz)
    have h4 := hP.isWeight.le_mul_nearby hP.isMarking (hP.form_mem i z hz) (hnear i z hz).1
    rw [← mul_div_assoc, div_le_div_iff₀ h3 h2]
    nlinarith [norm_nonneg (P.form i z)]
  · have h1 : M * (C * |A|) ≤ B :=
      (mul_le_mul_of_nonneg_right (le_abs_self M) (by positivity)).trans (by linarith)
    calc M * ((2 * B)⁻¹ * (C * |A|)) = (2 * B)⁻¹ * (M * (C * |A|)) := by ring
      _ ≤ (2 * B)⁻¹ * B := by gcongr
      _ = 1 / 2 := by field_simp
  · have h0 : (((P.form i).mapDomain g).sum fun z ℓ => ℓ (v z)) =
        (P.form i).sum fun z ℓ => ℓ (v (g z)) :=
      Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl
    rw [h0, Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ z ∈ (P.form i).support, |P.form i z (v (g z)) - P.form i z (v z)|
        ≤ ∑ z ∈ (P.form i).support, (2 * B)⁻¹ * (C * ‖ξ‖) * (‖P.form i z‖ / P.weight z) :=
          Finset.sum_le_sum fun z hz => ?_
      _ = (2 * B)⁻¹ * (C * ‖ξ‖) * ((P.form i).sum fun z ℓ => ‖ℓ‖ / P.weight z) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * B)⁻¹ * (C * ‖ξ‖) * |A| := by
          gcongr
          exact hsum i
      _ = _ := by ring
    have hz' := hP.form_mem i z hz
    have h1 := (hv P.marks P.weight hP.isMarking hP.card_le hP.isWeight P.boundary ξ v hvc hξ z
      hz').2 (g z) (hgz i z hz) (hnear i z hz).2
    have h2 : √(‖g z - z‖ / scale P.marks z) ≤ (2 * B)⁻¹ := (Real.sqrt_le_sqrt
      ((div_le_iff₀ (ScaledHalfPlane.scale_pos hP.isMarking.1 hz'.2)).2 (hg i z hz).2)).trans hη
    rw [← le_div_iff₀' (hP.isWeight.pos z hz')] at h1
    rw [← map_sub]
    calc |P.form i z (v (g z) - v z)| ≤ ‖P.form i z‖ * ‖v (g z) - v z‖ :=
          (P.form i z).le_opNorm _
      _ ≤ ‖P.form i z‖ * (C * (2 * B)⁻¹ * ‖ξ‖ / P.weight z) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (norm_nonneg _)
          have := hP.isWeight.pos z hz'
          gcongr
      _ = _ := by ring

/-- A problem remains a piece, with bounds that do not depend on it, if its equations read their
values at points that are moved by little. -/
theorem EndProblem.exists_isPiece_of_moved (n : ℕ) (A M : ℝ) : ∃ A' : ℝ,
    ∀ (δ : ℝ) (Z : EndProblem), Z.IsPiece n A M δ → ∃ η > 0, ∀ g : ℂ → ℂ,
      (∀ z ∈ upperHalf, ‖z‖ ≤ A → g z ∈ upperHalf ∧ ‖g z - z‖ ≤ η) →
        IsPiece { Z with form := fun i ξ => Z.form i fun z => ξ (g z) } n A' (2 * M) δ := by
  obtain ⟨η₀, B, hη₀, hAB, h⟩ := exists_isInvertible_of_moved n A M
  refine ⟨max B (A + 1), fun δ Z ⟨hn, hn', X, f, a, b, hX, hF, ha, hb, hi, hsupp, hf, hadm, hinv⟩ =>
    ?_⟩
  have hA : A ≤ max B (A + 1) := hAB.trans (le_max_left _ _)
  have hne : ∀ z ∈ upperHalf, z ∉ X := fun z hz hzX => (hX z hzX).1.not_ge hz
  have hs : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i, ∀ z ∈ (f i).support, η ≤ η₀ * scale X z :=
    eventually_all.2 fun i => (eventually_all_finset _).2 fun z hz => nhdsWithin_le_nhds
      (Iic_mem_nhds (mul_pos hη₀ (ScaledHalfPlane.scale_pos hadm.isMarking.1
        (hne z (hsupp i z hz).1))))
  obtain ⟨η, hη, hη0, hη1⟩ := (hs.and (Ioc_mem_nhdsGT one_pos)).exists
  refine ⟨η, hη0, fun g hg => ⟨hn, hn', X, fun i => (f i).mapDomain g, a, b,
    fun x hx => ⟨(hX x hx).1, (hX x hx).2.trans hA⟩, hF.mono hA, ha, hb,
    fun j z hz hzA => hi j z hz (hA.trans hzA), fun i z hz => ?_, fun i ξ => (hf i _).trans
      (Finsupp.sum_mapDomain_index (h := fun z (ℓ : Vec →L[ℝ] ℝ) => ℓ (ξ z)) (fun _ => rfl)
        fun _ _ _ => rfl).symm, ?_⟩⟩
  · classical
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hz)
    obtain ⟨h1, h2⟩ := hg x (hsupp i x hx).1 (hsupp i x hx).2
    refine ⟨h1, ((norm_le_insert' (g x) x).trans ?_).trans (le_max_right _ _)⟩
    linarith [(hsupp i x hx).2]
  · have h1 := h (⟨X, Gluing.endWeight X δ 0, fun s => (Z.frame s).range, Z.potential,
      fun j => a j • Z.image j, fun i => b i • f i⟩ :
        BorderedOperator 3 (Fin Z.unknowns) (Fin Z.equations)) g hadm hinv fun i z hz => by
      have h2 := Finsupp.support_smul hz
      obtain ⟨h3, h4⟩ := hg z (hsupp i z h2).1 (hsupp i z h2).2
      exact ⟨h3, h4.trans (hη i z h2)⟩
    simp only [Finsupp.mapDomain_smul] at h1
    exact ⟨h1.1.mono le_rfl (le_max_left _ _), h1.2⟩

namespace EndOperator.IsCap

variable {top : EndOperator} {r : Vec}

/-- The sign of a framed problem remains the same while the points at which its equations read their
values are moved, as long as the problem remains a piece. -/
theorem exists_hasSign_of_isPiece (h : top.IsCap r) : ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀,
    ∀ (N : ℕ) (A M : ℝ) (Z : EndProblem) (σ : ℤˣ) (f : Fin Z.equations → ℂ →₀ (Vec →L[ℝ] ℝ))
      (g : ℂ → ℂ), Z.IsComparable top r →
      (∀ j, Z.image j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) → Z.HasSign top r σ →
      (∀ i ξ, Z.form i ξ = (f i).sum fun z ℓ => ℓ (ξ z)) →
      (∀ i, ∀ z ∈ (f i).support, z ∈ upperHalf ∧ g z ∈ upperHalf) →
      (∀ t ∈ Icc (0 : ℝ) 1,
        EndProblem.IsPiece { Z with form := fun i ξ => Z.form i fun z => ξ (z + t • (g z - z)) }
          N A M δ) →
      let Z' : EndProblem := { Z with form := fun i ξ => Z.form i fun z => ξ (g z) }
      Z'.IsComparable top r ∧ Z'.HasSign top r σ := by
  obtain ⟨δ₀, hδ₀, h₀⟩ := h.exists_isFramed_iff
  obtain ⟨W, E, _, _, _, _, _, _, ⟨R⟩⟩ := h.exists_realisation
  refine ⟨δ₀, hδ₀, fun δ hδ N A M Z σ f g hZ hi hs hf hg hp => ?_⟩
  let e (t : ℝ) : ℝ := max 0 (min t 1)
  have he : ∀ t, e t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  let m (t : ℝ) (z : ℂ) : ℂ := z + e t • (g z - z)
  let q (t : ℝ) (i : Fin Z.equations) (ξ : ℂ → Vec) : ℝ := Z.form i fun z => ξ (m t z)
  have hq0 : q 0 = Z.form := by simp [q, m, e]
  have hq1 : q 1 = fun i ξ => Z.form i fun z => ξ (g z) := by simp [q, m, e]
  have hq : ∀ i, IsContinuousForm fun t => q t i := fun i => by
    let k := (f i).support.equivFin
    refine ⟨_, fun j t => m t (k.symm j).1, fun j _ => f i (k.symm j).1, fun j =>
      ⟨by fun_prop, continuous_const, fun t => ?_⟩, fun t ξ => ?_⟩
    · obtain ⟨h₁, h₂⟩ := hg i _ (k.symm j).2
      exact ScaledHalfPlane.convex_upperHalf.add_smul_sub_mem h₁ h₂ (he t)
    · rw [k.symm.sum_comp (fun z : (f i).support => f i z.1 (ξ (m t z.1))),
        Finset.sum_coe_sort (f i).support fun z => f i z (ξ (m t z))]
      exact hf i _
  obtain ⟨ρ, hρ⟩ := hZ.image_far
  obtain ⟨ρ', hρ'⟩ := hZ.isOver.eq_top
  have hcomp : ∀ t, EndProblem.IsComparable
      ⟨Z.frame, Z.potential, Z.unknowns, Z.image, Z.equations, q t⟩ top r := fun t =>
    have h₃ : EndProblem.IsOver ⟨Z.frame, Z.potential, Z.unknowns, Z.image, Z.equations, q t⟩ top :=
      ⟨hZ.isOver.1, hZ.isOver.2, hZ.isOver.3, hZ.isOver.4⟩
    ⟨h₃, (h₀ δ hδ _ h₃ hi ⟨_, hρ⟩ fun i => by
        obtain ⟨n, z, l, h₄, h₅⟩ := hq i
        exact mem_discForms_iff.2 ⟨n, _, _, fun k => (h₄ k).2.2 t, h₅ t⟩).2
          ⟨_, _, _, hp (e t) (he t)⟩, hZ.exists_gauge, _, hρ⟩
  have hsign := EndProblem.HasSign.of_family R h.isFramed (F := fun _ => Z.frame)
    (B := fun _ => Z.potential) (ψ := fun _ => Z.image) (q := q) (σ := σ)
    (hZ.isOver.contDiff_frame.comp contDiff_snd)
    (hZ.isOver.contDiffOn_potential.comp contDiff_snd.contDiffOn fun _ h => h.2)
    (fun j => (puncturedHalf_elim0 ▸ (hi j).2.1).continuousOn.comp continuousOn_snd fun _ h => h.2)
    (fun _ j z hz h => hρ j z hz ((le_max_left ρ ρ').trans h)) hq
    (fun t => ⟨fun s h => hρ'.1 s ((le_max_right _ _).trans h),
      fun z hz h => hρ'.2 z hz ((le_max_right _ _).trans h)⟩)
    (fun _ => hZ.isOver.totallyReal) (fun t _ => (hcomp t).isFramed) (by rwa [hq0])
  have hc1 := hcomp 1
  rw [hq1] at hc1 hsign
  exact ⟨hc1, hsign⟩

/-- **Moved equations have the same sign**: the equations of a framed problem may read their values
at points that are moved by little. -/
theorem exists_hasSign_of_moved (h : top.IsCap r) : ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀,
    ∀ (N : ℕ) (A M : ℝ), ∃ A' : ℝ, ∀ (Z : EndProblem) (σ : ℤˣ), Z.IsComparable top r →
      (∀ j, Z.image j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) → Z.IsPiece N A M δ →
      Z.HasSign top r σ → ∃ η > 0, ∀ g : ℂ → ℂ,
        (∀ z ∈ upperHalf, ‖z‖ ≤ A → g z ∈ upperHalf ∧ ‖g z - z‖ ≤ η) →
        let Z' : EndProblem := { Z with form := fun i ξ => Z.form i fun z => ξ (g z) }
        Z'.IsPiece N A' (2 * M) δ ∧ Z'.IsComparable top r ∧ Z'.HasSign top r σ := by
  obtain ⟨δ₀, hδ₀, h₀⟩ := h.exists_hasSign_of_isPiece
  refine ⟨δ₀, hδ₀, fun δ hδ N A M => ?_⟩
  obtain ⟨A', h₁⟩ := EndProblem.exists_isPiece_of_moved N A M
  refine ⟨A', fun Z σ hZ hi hp hs => ?_⟩
  obtain ⟨η, hη, h₂⟩ := h₁ δ Z hp
  refine ⟨η, hη, fun g hg => ⟨h₂ g hg, ?_⟩⟩
  obtain ⟨-, -, X, f, a, b, -, -, -, -, -, hsupp, hf, -⟩ := id hp
  refine h₀ δ hδ N A' (2 * M) Z σ f g hZ hi hs hf (fun i z hz => ⟨(hsupp i z hz).1,
    (hg z (hsupp i z hz).1 (hsupp i z hz).2).1⟩) fun t ht => h₂ _ fun z hz hzA => ?_
  obtain ⟨h3, h4⟩ := hg z hz hzA
  refine ⟨ScaledHalfPlane.convex_upperHalf.add_smul_sub_mem hz h3 ht, ?_⟩
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans h4

end EndOperator.IsCap

end KnotContact

end
