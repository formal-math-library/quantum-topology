/-
Singular cycles of degree one and two of SL(n, ℂ).
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.MatrixStraightening
import Canon.Lemmas.Gauge.CheegerChernSimons.SlitFrame

/-!
# `SL(n, ℂ)` has no homology in degrees one and two

A cycle of degree one or two is homologous to a smooth one; a translation, which is homotopic to
the identity, moves its first column off the slit `ℝ≤0 e₀`, and there the matrices deform into
`1 ⊕ SL(n - 1, ℂ)`.

## Main results

* `Gauge.exists_sbdry_eq_of_sbdry_eq_zero`: such cycles are boundaries.
-/

open SingularSubdivision Finsupp
open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {n m q : ℕ}

/-- In a space with one point every cycle of degree one or two is a boundary. -/
theorem exists_sbdry_eq_of_subsingleton {X : Type*} [TopologicalSpace X] [Subsingleton X]
    (hq : q < 2) {z : SChain X (q + 1)} (hz : sbdry X q z = 0) :
    ∃ w, sbdry X (q + 1) w = z := by
  classical
  rcases z.support.eq_empty_or_nonempty with h0 | ⟨σ, -⟩
  · exact ⟨0, by rw [map_zero, Finsupp.support_eq_empty.1 h0]⟩
  obtain ⟨x⟩ : Nonempty X := ⟨σ (vertices (q + 1) 0)⟩
  let c : ∀ k, C(Splx k, X) := fun k => ContinuousMap.const _ x
  have hs : ∀ k (τ : C(Splx k, X)), τ = c k := fun k τ =>
    ContinuousMap.ext fun t => Subsingleton.elim _ _
  have hb : ∀ k (a : ℤ), sbdry X k (single (c (k + 1)) a) =
      (∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ)) • single (c k) a := fun k a => by
    rw [← Finsupp.smul_single_one (c (k + 1)) a, map_smul, sbdry_single,
      ← Finsupp.smul_single_one (c k) a, smul_comm, Finset.sum_smul]
    exact congrArg (a • ·) (Finset.sum_congr rfl fun i _ => by rw [hs k ((c (k + 1)).comp _)])
  have hze : z = single (c (q + 1)) (z (c (q + 1))) := Finsupp.ext fun τ => by
    rw [hs _ τ, Finsupp.single_eq_same]
  interval_cases q
  · refine ⟨single (c 2) (z (c 1)), ?_⟩
    rw [hb, show (∑ i : Fin (1 + 2), (-1 : ℤ) ^ (i : ℕ)) = 1 by simp [Fin.sum_univ_three],
      one_smul]
    exact hze.symm
  · rw [hze, hb, show (∑ i : Fin (1 + 2), (-1 : ℤ) ^ (i : ℕ)) = 1 by simp [Fin.sum_univ_three],
      one_smul, Finsupp.single_eq_zero] at hz
    exact ⟨0, by rw [map_zero, hze, hz, Finsupp.single_zero]⟩

/-- The retraction of the open set onto `SL(n, ℂ)`. -/
def slRetraction (n : ℕ) : C(detSlit n, SpecialLinearGroup (Fin n) ℂ) :=
  ⟨fun x => ⟨unitDet n x, (unitDet n).det_eq_one x⟩,
    Continuous.subtype_mk (unitDet n).smooth'.continuous _⟩

theorem slRetraction_comp_slInclusion (n : ℕ) :
    (slRetraction n).comp (slInclusion n) = ContinuousMap.id _ :=
  ContinuousMap.ext fun a => Subtype.ext <|
    unitDet_apply_of_det_eq_one n (x := slInclusion n a) a.2

/-- The translation by the inverse of the frame of a segment to the identity, a homotopy from a
translation to the identity. -/
theorem continuous_slitFrame_segment {X : Type*} [TopologicalSpace X] {τ : X → ℝ}
    (hτ : Continuous τ) (hτ' : ∀ x, τ x ∈ Set.Icc (0 : ℝ) 1)
    {Y : X → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} (hY : Continuous Y) (h : ∀ x, OffSlit (Y x)) :
    Continuous fun x => slitFrame ((1 - τ x) • Y x + τ x • 1) := by
  have hseg : Continuous fun x =>
      (1 - τ x) • Y x + τ x • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) :=
    by fun_prop
  exact continuous_iff_continuousAt.2 fun x =>
    ContinuousAt.comp (f := fun x =>
        (1 - τ x) • Y x + τ x • (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ))
      (contDiffAt_slitFrame ((h x).segment (hτ' x))).continuousAt hseg.continuousAt

theorem continuous_firstRowBlock {X : Type*} [TopologicalSpace X] {r : X → Fin (m + 1) → ℂ}
    {Z : X → Matrix (Fin m) (Fin m) ℂ} (hr : Continuous r) (hZ : Continuous Z) :
    Continuous fun x => firstRowBlock (r x) (Z x) := by
  refine continuous_matrix fun i j => ?_
  induction i using Fin.cases with
  | zero => exact (continuous_apply j).comp hr
  | succ i =>
    induction j using Fin.cases with
    | zero => exact continuous_const
    | succ j => exact hZ.matrix_elem i j

/-- The subset of `SL(m + 2, ℂ)` of first columns off the slit deforms into `SL(m + 1, ℂ)`. -/
theorem exists_deformation_offSlit (m : ℕ) :
    ∃ (F : C(ℝ × {b : SpecialLinearGroup (Fin (m + 2)) ℂ |
          OffSlit (b : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)},
        SpecialLinearGroup (Fin (m + 2)) ℂ))
      (j : C(SpecialLinearGroup (Fin (m + 1)) ℂ, SpecialLinearGroup (Fin (m + 2)) ℂ))
      (r : C({b : SpecialLinearGroup (Fin (m + 2)) ℂ |
          OffSlit (b : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)}, SpecialLinearGroup (Fin (m + 1)) ℂ)),
      (∀ b, F (0, b) = b.1) ∧ ∀ b, F (1, b) = j (r b) := by
  let W := {b : SpecialLinearGroup (Fin (m + 2)) ℂ |
    OffSlit (b : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)}
  let Y : W → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ := fun b => b.1.1
  have hY : Continuous Y := continuous_subtype_val.comp continuous_subtype_val
  let X : W → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ := fun b => (slitFrame (Y b)).adjugate * Y b
  have hX : Continuous X := (continuous_iff_continuousAt.2 fun b =>
    (contDiffAt_slitFrame b.2).continuousAt.comp hY.continuousAt).matrix_adjugate.mul hY
  have hcol : ∀ b i, X b i 0 = if i = 0 then 1 else 0 := fun b i =>
    adjugate_slitFrame_mul_apply_zero b.2 i
  have hblock : ∀ b, firstRowBlock (X b 0) ((X b).submatrix Fin.succ Fin.succ) = X b := fun b =>
    firstRowBlock_eq_self fun i => by simp [hcol b, Fin.succ_ne_zero]
  have hdet : ∀ b, ((X b).submatrix Fin.succ Fin.succ).det = 1 := fun b => by
    have h1 : (X b).det = 1 := by
      show (_ * _ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ).det = 1
      rw [det_mul, det_adjugate, det_slitFrame b.2, one_pow, one_mul]
      exact b.1.2
    rw [← hblock b, det_firstRowBlock, hcol b, if_pos rfl, one_mul] at h1
    exact h1
  let τ : ℝ × W → ℝ := fun p => Set.projIcc (0 : ℝ) 1 zero_le_one p.1
  have hτ : Continuous τ :=
    continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)
  have hτ' : ∀ p, τ p ∈ Set.Icc (0 : ℝ) 1 := fun p => (Set.projIcc _ _ _ p.1).2
  let F : ℝ × W → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ := fun p =>
    slitFrame ((1 - τ p) • Y p.2 + τ p • 1) *
      (firstRowBlock (Pi.single 0 1) ((X p.2).submatrix Fin.succ Fin.succ) *
        firstRowBlock ((1 - τ p) • X p.2 0 + τ p • (Pi.single 0 1 : Fin (m + 2) → ℂ)) 1)
  have hrow : Continuous fun p : ℝ × W =>
      (1 - τ p) • X p.2 0 + τ p • (Pi.single 0 1 : Fin (m + 2) → ℂ) := by
    have : Continuous fun p : ℝ × W => X p.2 0 :=
      (continuous_apply (0 : Fin (m + 2))).comp (hX.comp continuous_snd)
    fun_prop
  have hF : Continuous F :=
    (continuous_slitFrame_segment hτ hτ' (hY.comp continuous_snd) fun p => p.2.2).mul
      ((continuous_firstRowBlock continuous_const
        ((hX.comp continuous_snd).matrix_submatrix _ _)).mul
        (continuous_firstRowBlock hrow continuous_const))
  have hFdet : ∀ p, (F p).det = 1 := fun p => by
    simp only [F]
    rw [det_mul, det_slitFrame (OffSlit.segment (show OffSlit (Y p.2) from p.2.2) (hτ' p)), det_mul,
      det_firstRowBlock, det_firstRowBlock, hdet]
    simp [hcol]
  have hjdet : ∀ B : SpecialLinearGroup (Fin (m + 1)) ℂ,
      (firstRowBlock (Pi.single 0 1) B.1).det = 1 := fun B => by
    rw [det_firstRowBlock, Pi.single_eq_same, one_mul]; exact B.2
  have hjc : Continuous fun B : SpecialLinearGroup (Fin (m + 1)) ℂ =>
      firstRowBlock (Pi.single 0 1) B.1 :=
    continuous_firstRowBlock continuous_const continuous_subtype_val
  refine ⟨⟨fun p => ⟨F p, hFdet p⟩, Continuous.subtype_mk hF _⟩,
    ⟨fun B => ⟨firstRowBlock (Pi.single 0 1) B.1, hjdet B⟩,
      Continuous.subtype_mk hjc hjdet⟩,
    ⟨fun b => ⟨(X b).submatrix Fin.succ Fin.succ, hdet b⟩,
      Continuous.subtype_mk (hX.matrix_submatrix _ _) _⟩, fun b => Subtype.ext ?_,
    fun b => Subtype.ext ?_⟩
  · show F (0, b) = Y b
    have h0 : τ (0, b) = 0 := by simp [τ]
    simp only [F, h0, sub_zero, one_smul, zero_smul, add_zero, firstRowBlock_single_mul, mul_one,
      hblock]
    rw [← mul_assoc, Matrix.mul_adjugate, det_slitFrame b.2, one_smul, one_mul]
  · show F (1, b) = firstRowBlock (Pi.single 0 1) ((X b).submatrix Fin.succ Fin.succ)
    have h1 : τ (1, b) = 1 := by simp [τ]
    simp only [F, h1, sub_self, one_smul, zero_smul, zero_add, slitFrame_one, one_mul,
      firstRowBlock_single_mul, mul_one]

/-- The step from `SL(m + 1, ℂ)` to `SL(m + 2, ℂ)`. -/
theorem exists_sbdry_eq_succ (hq : q < 2)
    (ih : ∀ z : SChain (SpecialLinearGroup (Fin (m + 1)) ℂ) (q + 1), sbdry _ q z = 0 →
      ∃ w, sbdry _ (q + 1) w = z)
    {z : SChain (SpecialLinearGroup (Fin (m + 2)) ℂ) (q + 1)} (hz : sbdry _ q z = 0) :
    ∃ w, sbdry _ (q + 1) w = z := by
  classical
  obtain ⟨hd, w₀, hw₀⟩ := exists_straighten_cycle (m + 2) (q := q)
    (c := push (slInclusion (m + 2)) (q + 1) z) (by rw [← push_sbdry, hz, map_zero])
  set d := straighten (m + 2) (q + 1) (push (slInclusion (m + 2)) (q + 1) z)
  set z₁ := push (slRetraction (m + 2)) (q + 1) (Manifold.toSChain (q + 1) d) with hz₁
  have hw₁ : sbdry _ (q + 1) (push (slRetraction (m + 2)) (q + 2) w₀) = z₁ - z := by
    rw [← push_sbdry, hw₀, map_sub, push_push, slRetraction_comp_slInclusion, push_id]
  -- move off the slit
  choose V f hV hsub hf hσ using fun σ : Manifold.SmoothSimplex
    𝓘(ℝ, Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (detSlit (m + 2)) (q + 1) =>
      σ.exists_contMDiffOn_affine
  obtain ⟨Y₀, hY₀, hY⟩ := exists_offSlit_adjugate_mul (m := m) (F := Fin (q + 1) → ℝ)
    (by rw [Module.finrank_fin_fun]; omega) (fun σ : d.support => V σ)
    (fun σ x => unitDet (m + 2) (f σ x)) (fun σ => hV σ)
    (fun σ => (contMDiffOn_iff_contDiffOn.1
      ((unitDet (m + 2)).smooth'.comp_contMDiffOn (hf σ))).of_le (by simp))
    fun σ x _ => by rw [(unitDet (m + 2)).det_eq_one]; exact one_ne_zero
  let τ : ℝ × SpecialLinearGroup (Fin (m + 2)) ℂ → ℝ := fun p =>
    Set.projIcc (0 : ℝ) 1 zero_le_one p.1
  have hτ : Continuous τ := continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)
  have hτ' : ∀ p, τ p ∈ Set.Icc (0 : ℝ) 1 := fun p => (Set.projIcc _ _ _ p.1).2
  have hGdet : ∀ p : ℝ × SpecialLinearGroup (Fin (m + 2)) ℂ,
      ((slitFrame ((1 - τ p) • Y₀ + τ p • 1)).adjugate * p.2.1).det = 1 := fun p => by
    rw [det_mul, det_adjugate, det_slitFrame (hY₀.segment (hτ' p)), one_pow, one_mul]
    exact p.2.2
  have hGc : Continuous fun p : ℝ × SpecialLinearGroup (Fin (m + 2)) ℂ =>
      (slitFrame ((1 - τ p) • Y₀ + τ p • 1)).adjugate * p.2.1 :=
    (continuous_slitFrame_segment hτ hτ' continuous_const fun _ => hY₀).matrix_adjugate.mul
      (continuous_subtype_val.comp continuous_snd)
  let G : C(ℝ × SpecialLinearGroup (Fin (m + 2)) ℂ, SpecialLinearGroup (Fin (m + 2)) ℂ) :=
    ⟨fun p => ⟨_, hGdet p⟩, Continuous.subtype_mk hGc hGdet⟩
  have hz₁0 : sbdry _ q z₁ = 0 := by
    rw [hz₁, ← push_sbdry, Manifold.sbdry_toSChain, hd, map_zero, map_zero]
  obtain ⟨w₂, hw₂⟩ := exists_sbdry_eq_push_sub_push G hz₁0
  have hG1 : G.comp ((ContinuousMap.const _ 1).prodMk (.id _)) = ContinuousMap.id _ :=
    ContinuousMap.ext fun b => Subtype.ext <| by
      show (slitFrame ((1 - τ (1, b)) • Y₀ + τ (1, b) • 1)).adjugate * b.1 = b.1
      simp [τ, slitFrame_one]
  rw [hG1, push_id] at hw₂
  set G₀ := G.comp ((ContinuousMap.const _ 0).prodMk (.id _)) with hG₀
  -- the translated cycle lies off the slit
  obtain ⟨z₂, hz₂⟩ := exists_push_val_eq (c := push G₀ (q + 1) z₁)
    (S := {b : SpecialLinearGroup (Fin (m + 2)) ℂ |
      OffSlit (b : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)}) fun ρ hρ => by
    rw [hz₁, push_push] at hρ
    obtain ⟨ρ₀, hρ₀, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hρ)
    obtain ⟨σ, hσd, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hρ₀)
    rintro _ ⟨t, rfl⟩
    have ht : (fun j => t.1 (Fin.succ j)) ∈ Manifold.affineSimplex (q + 1) :=
      ⟨fun j => t.2.1 _, by
        have h := t.2.2
        rw [Fin.sum_univ_succ] at h
        linarith [t.2.1 0]⟩
    have hte : Manifold.affineSimplex.toStdSimplex ⟨_, ht⟩ = t := Subtype.ext <| funext fun i => by
      show (Fin.cons (1 - ∑ j, t.1 (Fin.succ j)) _ : Fin (q + 2) → ℝ) i = t.1 i
      induction i using Fin.cases with
      | zero =>
        have h := t.2.2
        rw [Fin.sum_univ_succ] at h
        rw [Fin.cons_zero]
        linarith
      | succ i => rfl
    have hft : σ.1 t = f σ fun j => t.1 (Fin.succ j) := by
      rw [← hσ σ _ ht, Manifold.SmoothSimplex.affine_of_mem _ ht, hte]
    show OffSlit ((slitFrame ((1 - τ _) • Y₀ + τ _ • 1)).adjugate * unitDet (m + 2) (σ.1 t))
    rw [show τ _ = 0 from congrArg Subtype.val (Set.projIcc_left zero_le_one), sub_zero, one_smul,
      zero_smul, add_zero, hft]
    exact hY ⟨σ, hσd⟩ _ (hsub σ ht)
  -- deform to `SL(m + 1, ℂ)`
  obtain ⟨F, j, r, hF0, hF1⟩ := exists_deformation_offSlit m
  have hz₂0 : sbdry _ q z₂ = 0 := by
    refine push_injective (φ := ⟨Subtype.val, continuous_subtype_val⟩) Subtype.val_injective ?_
    rw [push_sbdry, hz₂, ← push_sbdry, hz₁0, map_zero, map_zero]
  obtain ⟨w₃, hw₃⟩ := exists_sbdry_eq_push_sub_push F hz₂0
  rw [show F.comp ((ContinuousMap.const _ 1).prodMk (.id _)) = j.comp r from
      ContinuousMap.ext fun b => hF1 b,
    show F.comp ((ContinuousMap.const _ 0).prodMk (.id _)) = ⟨Subtype.val, continuous_subtype_val⟩
      from ContinuousMap.ext fun b => hF0 b, hz₂, ← push_push] at hw₃
  obtain ⟨u, hu⟩ := ih (push r (q + 1) z₂) (by rw [← push_sbdry, hz₂0, map_zero])
  refine ⟨push j (q + 2) u - w₃ + w₂ - push (slRetraction (m + 2)) (q + 2) w₀, ?_⟩
  rw [map_sub, map_add, map_sub, ← push_sbdry, hu, hw₃, hw₂, hw₁]
  abel

/-- **`SL(n, ℂ)` has no homology in degrees one and two**: every singular cycle of these degrees
is a boundary. -/
theorem exists_sbdry_eq_of_sbdry_eq_zero {n q : ℕ} (hq : q < 2)
    {z : SChain (SpecialLinearGroup (Fin n) ℂ) (q + 1)} (hz : sbdry _ q z = 0) :
    ∃ w, sbdry _ (q + 1) w = z := by
  induction n with
  | zero => exact exists_sbdry_eq_of_subsingleton hq hz
  | succ n ih =>
    rcases n with _ | m
    · have : Subsingleton (SpecialLinearGroup (Fin 1) ℂ) := ⟨fun a b => Subtype.ext <| by
        ext i j
        rw [Fin.eq_zero i, Fin.eq_zero j]
        exact (Matrix.det_fin_one a.1).symm.trans ((a.2.trans b.2.symm).trans
          (Matrix.det_fin_one b.1))⟩
      exact exists_sbdry_eq_of_subsingleton hq hz
    · exact exists_sbdry_eq_succ hq (fun z hz => ih hz) hz

end Gauge

end
