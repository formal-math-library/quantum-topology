/-
Positive triples of a curve of flags that is positive on a dense set.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Closed.FrameLimit
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Dynamics.TripleSigns
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.FlagTopology
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.TupleSymmetry

/-!
# Positive triples of a continuous curve from positivity on a dense set

Let a continuous curve of flags send every cyclically ordered tuple of parameters from a dense set
to a positive tuple.  In the frame of two such parameters the steps between two others are bounded
by a fixed step around them, so they have totally non-negative limits; with a totally positive
step squeezed between, all steps are totally positive, and every triple is positive.

## Main statements

* `GarsideBaxter.HigherTeichmuller.isPositiveTuple_of_dense`: the triples are positive.
-/

open Matrix FockGoncharov Filter Topology Set
open scoped MatrixGroups
open GarsideBaxter.IsTotallyPositiveUpperTriangular (minor_nonneg)

namespace GarsideBaxter.HigherTeichmuller

variable {m : ℕ}

/-- The inverse of a unitriangular matrix is unitriangular. -/
theorem IsUnitUpper.inv {u : GL (Fin m) ℝ} (hu : IsUnitUpper u) : IsUnitUpper u⁻¹ := by
  have h : ((u⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).BlockTriangular id :=
    inv_mem (show u ∈ _root_.HigherTeichmuller.borelUpper m ℝ from hu.2)
  refine ⟨fun i => ?_, h⟩
  have e := mul_apply_self_of_isUpperTriangular h hu.2 i
  rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_apply_eq, hu.1, mul_one] at e
  exact e.symm

/-- A principal minor of a unitriangular matrix is one. -/
theorem IsUnitUpper.det_submatrix_self {u : GL (Fin m) ℝ} (hu : IsUnitUpper u) {k : ℕ}
    {r : Fin k → Fin m} (hr : StrictMono r) :
    ((u : Matrix (Fin m) (Fin m) ℝ).submatrix r r).det = 1 := by
  rw [det_of_isUpperTriangular (M := (u : Matrix (Fin m) (Fin m) ℝ).submatrix r r)
    fun i j hij => hu.2 (hr hij)]
  simp [hu.1]

/-- A totally positive unitriangular matrix times a totally non-negative one is totally
positive. -/
theorem isTotallyPositiveUnipotent_mul_of_nonneg {u v : GL (Fin m) ℝ}
    (hu : IsTotallyPositiveUnipotent u) (hv : IsUnitUpper v)
    (hnn : ∀ (k : ℕ) (r c : Fin k → Fin m), StrictMono r → StrictMono c →
      0 ≤ ((v : Matrix (Fin m) (Fin m) ℝ).submatrix r c).det) :
    IsTotallyPositiveUnipotent (u * v) := by
  obtain ⟨h1, h2⟩ := IsUnitUpper.mul ⟨hu.1, hu.2.1⟩ hv
  refine ⟨h1, h2, fun k r c hr hc hB => ?_⟩
  rw [Units.val_mul, det_submatrix_mul_eq_sum_orderEmbedding]
  refine Finset.sum_pos' (fun s _ => mul_nonneg (minor_nonneg hu.2 hr s.strictMono)
    (hnn k _ _ s.strictMono hc)) ⟨OrderEmbedding.ofStrictMono c hc, Finset.mem_univ _, ?_⟩
  rw [OrderEmbedding.coe_ofStrictMono, hv.det_submatrix_self hc, mul_one]
  exact hu.2.2 k r c hr hc hB

/-- A totally non-negative unitriangular matrix times a totally positive one is totally
positive. -/
theorem isTotallyPositiveUnipotent_nonneg_mul {u v : GL (Fin m) ℝ} (hu : IsUnitUpper u)
    (hnn : ∀ (k : ℕ) (r c : Fin k → Fin m), StrictMono r → StrictMono c →
      0 ≤ ((u : Matrix (Fin m) (Fin m) ℝ).submatrix r c).det)
    (hv : IsTotallyPositiveUnipotent v) : IsTotallyPositiveUnipotent (u * v) := by
  obtain ⟨h1, h2⟩ := hu.mul ⟨hv.1, hv.2.1⟩
  refine ⟨h1, h2, fun k r c hr hc hB => ?_⟩
  rw [Units.val_mul, det_submatrix_mul_eq_sum_orderEmbedding]
  refine Finset.sum_pos' (fun s _ => mul_nonneg (hnn k _ _ hr s.strictMono)
    (minor_nonneg hv.2 s.strictMono hc))
    ⟨OrderEmbedding.ofStrictMono r hr, Finset.mem_univ _, ?_⟩
  rw [OrderEmbedding.coe_ofStrictMono, hu.det_submatrix_self hr, one_mul]
  exact hv.2.2 k r c hr hc hB

/-- Two steps of a positive tuple in the frame of a triple inside it. -/
theorem exists_steps_of_isPositiveTuple {F₀ F₁ G H F₂ : RealFlag m}
    (hF : IsPositiveTuple ![F₀, F₁, G, H, F₂]) {g v : GL (Fin m) ℝ}
    (hv : IsTotallyPositiveUnipotent v) (h₀ : g • F₀ = plusFlag m) (h₁ : g • F₁ = minusFlag m)
    (h₂ : g • F₂ = v • minusFlag m) :
    ∃ u w : GL (Fin m) ℝ, IsTotallyPositiveUnipotent u ∧ IsTotallyPositiveUnipotent w ∧
      g • G = u • minusFlag m ∧ g • H = (u * w) • minusFlag m := by
  obtain ⟨g', q, hq, hg'⟩ := hF
  have e0 : g' • F₀ = plusFlag m := by simpa using hg' 0
  have e1 : g' • F₁ = minusFlag m := by simpa using hg' 1
  have e2 : g' • G = q 0 • minusFlag m := by simpa [List.range_succ] using hg' 2
  have e3 : g' • H = (q 0 * q 1) • minusFlag m := by simpa [List.range_succ] using hg' 3
  have e4 : g' • F₂ = (q 0 * q 1 * q 2) • minusFlag m := by
    simpa [List.range_succ, mul_assoc] using hg' 4
  set t := g * g'⁻¹ with ht_def
  have key : ∀ F : RealFlag m, t • g' • F = g • F := fun F => by
    rw [ht_def, smul_smul, inv_mul_cancel_right]
  have hd : (t : Matrix (Fin m) (Fin m) ℝ).IsDiag := isDiag_of_smul_eq_self
    (by rw [← e0, key, h₀, e0]) (by rw [← e1, key, h₁, e1])
  have hs := mul_pos_of_smul_eq hd (IsTotallyPositiveUnipotent.mul (IsTotallyPositiveUnipotent.mul
    (hq 0) (hq 1)) (hq 2)) hv (by rw [← e4, key, h₂])
  refine ⟨t * q 0 * t⁻¹, t * q 1 * t⁻¹, isTotallyPositiveUnipotent_conj hd hs (hq 0),
    isTotallyPositiveUnipotent_conj hd hs (hq 1),
    by rw [← key G, e2, smul_smul_minusFlag_of_isDiag hd], ?_⟩
  rw [← key H, e3, smul_smul_minusFlag_of_isDiag hd]
  congr 1
  group

variable {ξ : ℝ → RealFlag m} {D : Set ℝ} {c d e : ℝ} {g : GL (Fin m) ℝ} {P : ℝ → GL (Fin m) ℝ}

/-- In the frame of two parameters of the dense set, the steps between parameters of the set are
totally positive up to a third one. -/
theorem exists_frame_of_dense (hD : Dense D)
    (htup : ∀ (n : ℕ) (θ : Fin n → ℝ), 3 ≤ n → StrictMono θ →
      (∀ i j, θ j < θ i + Real.pi) → (∀ i, θ i ∈ D) → IsPositiveTuple (ξ ∘ θ))
    (hc : c ∈ D) (hd : d ∈ D) (he : e ∈ D) (hcd : c < d) (hde : d < e)
    (hec : e < c + Real.pi) :
    ∃ g : GL (Fin m) ℝ, g • ξ c = plusFlag m ∧ g • ξ d = minusFlag m ∧
      (∀ s ∈ D, d < s → s < e → IsTotallyPositiveUnipotent (flagChart (g • ξ s)) ∧
        g • ξ s = flagChart (g • ξ s) • minusFlag m) ∧
      ∀ s t, s ∈ D → t ∈ D → d < s → s < t → t < e →
        IsTotallyPositiveUnipotent ((flagChart (g • ξ s))⁻¹ * flagChart (g • ξ t)) := by
  obtain ⟨g, q, hq, hg⟩ : IsPositiveTuple ![ξ c, ξ d, ξ e] := by
    have := htup 3 ![c, d, e] le_rfl
      (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp <;> linarith)
      (fun i j => by fin_cases i <;> fin_cases j <;> simp <;> linarith)
      (fun i => by fin_cases i <;> assumption)
    rwa [show ξ ∘ ![c, d, e] = ![ξ c, ξ d, ξ e] from funext fun i => by fin_cases i <;> rfl] at this
  have gc : g • ξ c = plusFlag m := by simpa using hg 0
  have gd : g • ξ d = minusFlag m := by simpa using hg 1
  have ge : g • ξ e = q 0 • minusFlag m := by simpa [List.range_succ] using hg 2
  have hstep : ∀ s t, s ∈ D → t ∈ D → d < s → s < t → t < e →
      ∃ u w : GL (Fin m) ℝ, IsTotallyPositiveUnipotent u ∧ IsTotallyPositiveUnipotent w ∧
        g • ξ s = u • minusFlag m ∧ g • ξ t = (u * w) • minusFlag m := by
    intro s t hs ht hds hst hte
    refine exists_steps_of_isPositiveTuple ?_ (hq 0) gc gd ge
    have := htup 5 ![c, d, s, t, e] (by norm_num)
      (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp <;> linarith)
      (fun i j => by fin_cases i <;> fin_cases j <;> simp <;> linarith)
      (fun i => by fin_cases i <;> assumption)
    rwa [show ξ ∘ ![c, d, s, t, e] = ![ξ c, ξ d, ξ s, ξ t, ξ e] from
      funext fun i => by fin_cases i <;> rfl] at this
  refine ⟨g, gc, gd, fun s hs hds hse => ?_, fun s t hs ht hds hst hte => ?_⟩
  · obtain ⟨t, ht, hst, hte⟩ := hD.exists_between hse
    obtain ⟨u, w, hu, -, hgs, -⟩ := hstep s t hs ht hds hst hte
    rw [hgs, flagChart_smul_minusFlag hu.2.1 hu.1]
    exact ⟨hu, rfl⟩
  · obtain ⟨u, w, hu, hw, hgs, hgt⟩ := hstep s t hs ht hds hst hte
    obtain ⟨h1, h2⟩ := IsUnitUpper.mul ⟨hu.1, hu.2.1⟩ ⟨hw.1, hw.2.1⟩
    simpa only [hgs, hgt, flagChart_smul_minusFlag hu.2.1 hu.1,
      flagChart_smul_minusFlag h2 h1, inv_mul_cancel_left] using hw

variable (hD : Dense D) (hξ : Continuous ξ)
  (hPs : ∀ s ∈ D, d < s → s < e → IsTotallyPositiveUnipotent (P s) ∧
    g • ξ s = P s • minusFlag m)
  (hPP : ∀ s t, s ∈ D → t ∈ D → d < s → s < t → t < e →
    IsTotallyPositiveUnipotent ((P s)⁻¹ * P t))

include hD hξ hPs hPP in
/-- The flags between are still in the chart: the steps to them are bounded. -/
theorem isTransverse_of_dense_steps {t : ℝ} (ht : t ∈ Ioo d e) :
    IsTransverse (plusFlag m) (g • ξ t) := by
  obtain ⟨a, ha, hda, hat⟩ := hD.exists_between ht.1
  obtain ⟨b, hb, htb, hbe⟩ := hD.exists_between ht.2
  obtain ⟨τ, hτ, hlim⟩ := mem_closure_iff_seq_limit.1
    (hD.open_subset_closure_inter isOpen_Ioo (show t ∈ Ioo a b from ⟨hat, htb⟩))
  set U : Ultrafilter ℕ := Ultrafilter.of atTop
  set W : ℕ → Matrix (Fin m) (Fin m) ℝ :=
    fun n => (((P a)⁻¹ * P (τ n) : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)
  have hτ' : ∀ n, IsTotallyPositiveUnipotent ((P a)⁻¹ * P (τ n)) ∧
      IsTotallyPositiveUnipotent ((P (τ n))⁻¹ * P b) := fun n =>
    ⟨hPP a _ ha (hτ n).2 hda (hτ n).1.1 ((hτ n).1.2.trans hbe),
      hPP _ b (hτ n).2 hb (hda.trans (hτ n).1.1) (hτ n).1.2 hbe⟩
  have hbound : ∀ n i j, |W n i j| ≤
      (((P a)⁻¹ * P b : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) i j := by
    intro n i j
    obtain ⟨h, h'⟩ := hτ' n
    rw [abs_of_nonneg]
    · rw [show (P a)⁻¹ * P b = (P a)⁻¹ * P (τ n) * ((P (τ n))⁻¹ * P b) by group,
        Units.val_mul]
      exact (entry_le_mul h.2 h.1 h'.2 h'.1 i j).1
    · rcases le_or_gt i j with hij | hij
      · exact (IsTotallyPositiveUnipotent.apply_pos h hij).le
      · exact (h.2.1 hij).ge
  obtain ⟨W₀, -, hW₀⟩ := exists_tendsto_of_forall_abs_le U hbound
  have hentry : ∀ i j, Tendsto (fun n => W n i j) U (𝓝 (W₀ i j)) := fun i j =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hW₀ i) j
  have hup : W₀.BlockTriangular id := fun i j hij =>
    tendsto_nhds_unique ((hentry i j).congr fun n => (hτ' n).1.2.1 hij) tendsto_const_nhds
  have hone : ∀ i, W₀ i i = 1 := fun i =>
    tendsto_nhds_unique ((hentry i i).congr fun n => (hτ' n).1.1 i) tendsto_const_nhds
  have hdet : W₀.det ≠ 0 := by rw [det_of_isUpperTriangular hup]; simp [hone]
  set w := GeneralLinearGroup.mkOfDetNeZero W₀ hdet
  obtain ⟨hPa, -⟩ := hPs a ha hda (hat.trans ht.2)
  have hw : Tendsto (fun n => (P a)⁻¹ * P (τ n)) U (𝓝 w) :=
    isInducing_coe.tendsto_nhds_iff.2 hW₀
  have hl : Tendsto (fun n => g • ξ (τ n)) U (𝓝 ((P a * w) • minusFlag m)) := by
    refine ((tendsto_const_nhds.mul hw).smul tendsto_const_nhds).congr fun n => ?_
    rw [mul_inv_cancel_left]
    exact (hPs _ (hτ n).2 (hda.trans (hτ n).1.1) ((hτ n).1.2.trans hbe)).2.symm
  have hl' : Tendsto (fun n => g • ξ (τ n)) U (𝓝 (g • ξ t)) :=
    ((((hξ.const_smul g).tendsto t).comp hlim).mono_left (Ultrafilter.of_le _))
  rw [tendsto_nhds_unique hl' hl]
  obtain ⟨h1, h2⟩ := IsUnitUpper.mul ⟨hPa.1, hPa.2.1⟩ (v := w) ⟨hone, hup⟩
  exact isTransverse_plusFlag_iff.2 ⟨_, h2, h1, rfl⟩

include hD hPP in
/-- The limits of the steps are totally non-negative. -/
theorem minor_step_nonneg {s t : ℝ} (hPc : ∀ t ∈ Ioo d e, ContinuousAt P t) (hds : d < s)
    (hst : s < t) (hte : t < e) {k : ℕ} {r l : Fin k → Fin m} (hr : StrictMono r)
    (hl : StrictMono l) :
    0 ≤ ((((P s)⁻¹ * P t : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).submatrix r l).det := by
  set O : Set (ℝ × ℝ) := {p | d < p.1 ∧ p.1 < p.2 ∧ p.2 < e}
  have hO : IsOpen O := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_snd).inter (isOpen_lt continuous_snd continuous_const))
  have hcl := (hD.prod hD).open_subset_closure_inter hO (show (s, t) ∈ O from ⟨hds, hst, hte⟩)
  set f : ℝ × ℝ → ℝ := fun p =>
    ((((P p.1)⁻¹ * P p.2 : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).submatrix r l).det
  have hf : ContinuousAt f (s, t) :=
    ContinuousAt.comp'
      (g := fun A : GL (Fin m) ℝ => ((A : Matrix (Fin m) (Fin m) ℝ).submatrix r l).det)
      ((Units.continuous_val.matrix_submatrix r l).matrix_det).continuousAt
      (((hPc s ⟨hds, hst.trans hte⟩).comp' continuousAt_fst).inv.mul
        ((hPc t ⟨hds.trans hst, hte⟩).comp' continuousAt_snd))
  refine isClosed_Ici.closure_subset
    (hf.continuousWithinAt.mem_closure hcl fun p hp => ?_)
  obtain ⟨⟨h1, h2, h3⟩, hp1, hp2⟩ := hp
  exact minor_nonneg (hPP p.1 p.2 hp1 hp2 h1 h2 h3).2 hr hl

/-- **Squeeze.**  A continuous curve of flags that sends the cyclically ordered tuples of a dense
set of parameters to positive tuples sends every cyclically ordered triple to a positive one. -/
theorem isPositiveTuple_of_dense {ξ : ℝ → RealFlag m} (hξ : Continuous ξ) {D : Set ℝ}
    (hD : Dense D)
    (htup : ∀ (n : ℕ) (θ : Fin n → ℝ), 3 ≤ n → StrictMono θ →
      (∀ i j, θ j < θ i + Real.pi) → (∀ i, θ i ∈ D) → IsPositiveTuple (ξ ∘ θ))
    {x y z : ℝ} (hxy : x < y) (hyz : y < z) (hzx : z < x + Real.pi) :
    IsPositiveTuple ![ξ x, ξ y, ξ z] := by
  obtain ⟨c, hc, hzc, hcx⟩ := hD.exists_between (show z - Real.pi < x by linarith)
  obtain ⟨d, hd, hcd, hdx⟩ := hD.exists_between hcx
  obtain ⟨e, he, hze, hec⟩ := hD.exists_between (show z < c + Real.pi by linarith)
  obtain ⟨g, gc, gd, hPs, hPP⟩ := exists_frame_of_dense hD htup hc hd he hcd
    (hdx.trans (hxy.trans (hyz.trans hze))) hec
  set P : ℝ → GL (Fin m) ℝ := fun t => flagChart (g • ξ t)
  have htrans : ∀ t ∈ Ioo d e, IsTransverse (plusFlag m) (g • ξ t) := fun t ht =>
    isTransverse_of_dense_steps (P := P) hD hξ hPs hPP ht
  have hPu : ∀ t ∈ Ioo d e, IsUnitUpper (P t) ∧ g • ξ t = P t • minusFlag m := fun t ht =>
    ⟨⟨(flagChart_spec (htrans t ht)).2.1, (flagChart_spec (htrans t ht)).1⟩,
      (flagChart_spec (htrans t ht)).2.2.1.symm⟩
  have hPc : ∀ t ∈ Ioo d e, ContinuousAt P t := fun t ht =>
    ContinuousAt.comp' (g := flagChart) (f := fun t => g • ξ t)
      (continuousAt_flagChart (htrans t ht)) (hξ.const_smul g).continuousAt
  have hnn : ∀ s t, d < s → s < t → t < e → ∀ (k : ℕ) (r l : Fin k → Fin m), StrictMono r →
      StrictMono l →
      0 ≤ ((((P s)⁻¹ * P t : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).submatrix r l).det :=
    fun s t hds hst hte k r l hr hl => minor_step_nonneg hD hPP hPc hds hst hte hr hl
  have hU : ∀ s t, s ∈ Ioo d e → t ∈ Ioo d e → IsUnitUpper ((P s)⁻¹ * P t) := fun s t hs ht =>
    (hPu s hs).1.inv.mul (hPu t ht).1
  have hstrict : ∀ s t, d < s → s < t → t < e →
      IsTotallyPositiveUnipotent ((P s)⁻¹ * P t) := by
    intro s t hds hst hte
    obtain ⟨a, ha, hsa, hat⟩ := hD.exists_between hst
    obtain ⟨b, hb, hab, hbt⟩ := hD.exists_between hat
    have hda := hds.trans hsa
    have hae := hat.trans hte
    have hbe := hbt.trans hte
    rw [show (P s)⁻¹ * P t = (P s)⁻¹ * P a * ((P a)⁻¹ * P b * ((P b)⁻¹ * P t)) by group]
    exact isTotallyPositiveUnipotent_nonneg_mul (hU s a ⟨hds, hsa.trans hae⟩ ⟨hda, hae⟩)
      (hnn s a hds hsa hae)
      (isTotallyPositiveUnipotent_mul_of_nonneg (hPP a b ha hb hda hab hbe)
        (hU b t ⟨hda.trans hab, hbe⟩ ⟨hda.trans (hab.trans hbt), hte⟩)
        (hnn b t (hda.trans hab) hbt hte))
  have hPx : IsTotallyPositiveUnipotent (P x) := by
    obtain ⟨a, ha, hda, hax⟩ := hD.exists_between hdx
    have hxe : x < e := hxy.trans (hyz.trans hze)
    rw [show P x = P a * ((P a)⁻¹ * P x) from (mul_inv_cancel_left _ _).symm]
    exact IsTotallyPositiveUnipotent.mul (hPs a ha hda (hax.trans hxe)).1
      (hstrict a x hda hax hxe)
  have h5 : IsPositiveTuple ![ξ c, ξ d, ξ x, ξ y, ξ z] := by
    refine ⟨g, fun k => if k = 0 then P x else if k = 1 then (P x)⁻¹ * P y else (P y)⁻¹ * P z,
      fun k => ?_, fun k => ?_⟩
    · show IsTotallyPositiveUnipotent (if k = 0 then _ else _)
      split_ifs
      · exact hPx
      · exact hstrict x y hdx hxy (hyz.trans hze)
      · exact hstrict y z (hdx.trans hxy) hyz hze
    · fin_cases k <;>
        simp [List.range_succ, gc, gd, mul_assoc, (hPu x ⟨hdx, hxy.trans (hyz.trans hze)⟩).2,
          (hPu y ⟨hdx.trans hxy, hyz.trans hze⟩).2,
          (hPu z ⟨hdx.trans (hxy.trans hyz), hze⟩).2]
  convert IsPositiveTuple.comp_strictMono h5 (f := (![2, 3, 4] : Fin 3 → Fin 5)) (by decide)
    using 1
  ext i
  fin_cases i <;> rfl

end GarsideBaxter.HigherTeichmuller
