/-
Cylinders in four-manifolds with a line, as bordisms with both ends on one side.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Duality
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.LineValues
import Mathlib.Logic.Equiv.Bool

/-!
# Bent cylinders in manifolds with a line

A cylinder in a four-manifold on which the line does not depend on the time is a bordism with two
outgoing ends, if one of them is seen from the other side by a diffeomorphism which reverses the
orientation and keeps the line.  Its values are those of the pairing of linear forms.

## Main definition

* `FurtherProofs.InstantonKnot.SliceIso.ofLine`: diffeomorphisms which keep lines.

## Main results

* `FurtherProofs.InstantonKnot.exists_isLined_coevaluation`: the cylinder.
* `FurtherProofs.InstantonKnot.Values.exists_value_eq_copairing`: its values.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function Module InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The positive numbers as those between `-2` and `2`. -/
private theorem exists_ringTime : ∃ b : OpenPartialHomeomorph ℝ ℝ, b.source = Ioi 0 ∧
    b.target = Ioo (-2) 2 ∧ ContDiffOn ℝ ∞ b b.source ∧ ContDiffOn ℝ ∞ b.symm b.target ∧
      StrictMonoOn b b.source ∧ ∀ v ≥ 2, b v = 2 - v⁻¹ ∧ b v⁻¹ = v⁻¹ - 2 := by
  set χ : ℝ → ℝ := fun v => Real.smoothTransition ((2 * v - 1) / 3) with hχ
  set f : ℝ → ℝ := fun v => (1 - χ v) * (v - 2) + χ v * (2 - v⁻¹) with hf
  have h0 {v : ℝ} (h : v ≤ 1 / 2) : f v = v - 2 := by
    have h1 : χ v = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp [hf, h1]
  have h1 {v : ℝ} (h : 2 ≤ v) : f v = 2 - v⁻¹ := by
    have h1 : χ v = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    simp [hf, h1]
  have hc : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const _)
  have hi : ContDiffOn ℝ ∞ (fun v : ℝ => v⁻¹) (Ioi 0) :=
    contDiffOn_id.inv fun v (hv : 0 < v) => hv.ne'
  have hs : ContDiffOn ℝ ∞ f (Ioi 0) :=
    ((contDiff_const.sub hc).mul (contDiff_id.sub contDiff_const)).contDiffOn.add
      (hc.contDiffOn.mul (contDiffOn_const.sub hi))
  have hinv {v : ℝ} (hv : 1 / 2 ≤ v) : v⁻¹ ≤ 2 := inv_le_of_inv_le₀ two_pos (by linarith)
  have hd {v : ℝ} (hv : 0 < v) : 0 < deriv f v := by
    have h2 : HasDerivAt (fun v : ℝ => v⁻¹) (-(v ^ 2)⁻¹) v := hasDerivAt_inv hv.ne'
    rcases lt_or_ge v (1 / 2) with h3 | h3
    · have h5 : f =ᶠ[𝓝 v] fun v => v - 2 := (gt_mem_nhds h3).mono fun x hx => h0 hx.le
      rw [h5.deriv_eq]
      simp
    rcases lt_or_ge 2 v with h4 | h4
    · have h5 : f =ᶠ[𝓝 v] fun v => 2 - v⁻¹ := (lt_mem_nhds h4).mono fun x hx => h1 hx.le
      rw [h5.deriv_eq, (h2.const_sub 2).deriv, neg_neg]
      positivity
    · have hm : Monotone χ := fun s t h => Real.smoothTransition.monotone (by gcongr)
      have h5 := (hc.differentiable (by simp) v).hasDerivAt
      have h6 : HasDerivAt f _ v := ((h5.const_sub 1).fun_mul
        ((hasDerivAt_id' v).sub_const 2)).fun_add (h5.fun_mul (h2.const_sub 2))
      rw [h6.deriv]
      have h7 : 0 ≤ deriv χ v := hm.deriv_nonneg
      have h8 : 0 ≤ χ v := Real.smoothTransition.nonneg _
      have h9 : χ v ≤ 1 := Real.smoothTransition.le_one _
      have h10 : 0 < (v ^ 2)⁻¹ := by positivity
      have h11 := mul_nonneg h7 (show 0 ≤ 4 - v - v⁻¹ by linarith [hinv h3])
      have h12 : 0 < (1 - χ v) + χ v * (v ^ 2)⁻¹ := by
        rcases h8.eq_or_lt with h | h
        · simp [← h]
        · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 h9) (mul_pos h h10)
      linarith
  obtain ⟨b, hs', ht, hb, hb'⟩ := PropertyP.exists_smooth_inverse isOpen_Ioi (convex_Ioi 0) hs
    fun v hv => hd hv
  refine ⟨b, hs', ?_, hb ▸ hs' ▸ hs, hb', ?_, fun v hv => ?_⟩
  · rw [ht]
    refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨v, hv : 0 < v, rfl⟩
      have h2 := inv_pos.2 hv
      rcases le_total v (1 / 2) with h3 | h3
      · rw [h0 h3]
        constructor <;> linarith
      rcases le_total 2 v with h4 | h4
      · rw [h1 h4]
        constructor <;> linarith [hinv h3]
      · have h8 : 0 ≤ χ v := Real.smoothTransition.nonneg _
        have h9 : χ v ≤ 1 := Real.smoothTransition.le_one _
        have h10 := hinv h3
        constructor <;> simp only [hf] <;> nlinarith
    · rcases le_or_gt z (-(3 / 2)) with h3 | h3
      · exact ⟨z + 2, show 0 < z + 2 by linarith [hz.1], by rw [h0 (by linarith)]; ring⟩
      rcases le_or_gt (3 / 2) z with h4 | h4
      · have h5 : 0 < 2 - z := by linarith [hz.2]
        refine ⟨(2 - z)⁻¹, inv_pos.2 h5, ?_⟩
        rw [h1 ((le_inv_comm₀ two_pos h5).2 (by linarith)), inv_inv, sub_sub_cancel]
      · obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc (show (1 / 2 : ℝ) ≤ 2 by norm_num)
          (hs.continuousOn.mono fun v hv => show 0 < v by linarith [hv.1])
          (show z ∈ Icc (f (1 / 2)) (f 2) by
            rw [h0 le_rfl, h1 le_rfl]
            constructor <;> linarith)
        exact ⟨v, show 0 < v by linarith [hv.1], rfl⟩
  · rw [hs', hb]
    exact strictMonoOn_of_deriv_pos (convex_Ioi 0) hs.continuousOn fun v hv => hd (by
      rwa [interior_Ioi] at hv)
  · rw [hb]
    exact ⟨h1 hv, h0 ((inv_anti₀ two_pos hv).trans_eq (one_div 2).symm)⟩

/-- A diffeomorphism which keeps the lines is covered by an isomorphism of the bundles. -/
def SliceIso.ofLine {K N : FloerSlice} {L : K.Space → Matrix (Fin 2) (Fin 2) ℂ}
    {L' : N.Space → Matrix (Fin 2) (Fin 2) ℂ} (f : K.Space ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.Space)
    (hL : K.bundle.IsOfLine L) (hL' : N.bundle.IsOfLine L') (h : ∀ y, L y = L' (f y)) :
    SliceIso K N where
  map := f
  turn y := (K.turn L y).symm.trans (N.turn L' (f y))
  turn_mul y p q := by
    obtain ⟨p, rfl⟩ := (K.turn L y).surjective p
    obtain ⟨q, rfl⟩ := (K.turn L y).surjective q
    simp only [← (FloerSlice.isLineBy_turn hL).map_mul, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.symm_apply_apply, (FloerSlice.isLineBy_turn hL').map_mul]
  isCovered := (FloerSlice.isLineBy_turn hL).isCovered (FloerSlice.isLineBy_turn hL')
    f.contMDiff.contMDiffOn fun y _ => h y

/-- The bundle of a line over a cylinder, with other identifications of the fibres. -/
theorem FloerSlice.isLineBy_lineBundle {N : FloerSlice} {L : N.Space → Matrix (Fin 2) (Fin 2) ℂ}
    {V : N.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hL : N.bundle.IsLineBy L V)
    {R : ℝ × N.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hmul : ∀ x p q, R x (p * q) = R x p * R x q)
    (hR : ∀ p, @Measurable (ℝ × N.Space) ℍ[ℝ] (borel _) (borel _) fun x => (R x).symm p) :
    (N.lineBundle R hmul hR).IsLineBy (fun x => L x.2) fun x => (V x.2).trans (R x) where
  exists_projectsOnto x := hL.exists_projectsOnto x.2
  map_mul x p q := by simp [hL.map_mul, hmul]
  isSmooth_I := (MetricBundle.isSmooth_regauge _ _ _ _ _).2 hL.cylinder.isSmooth_I
  isSmooth_vector a := (MetricBundle.isSmooth_regauge _ _ _ _ _).2 (hL.cylinder.isSmooth_vector a)

section Bent

variable {K N : FloerSlice} {L : K.Space → Matrix (Fin 2) (Fin 2) ℂ}
  {L' : N.Space → Matrix (Fin 2) (Fin 2) ℂ} {f : K.Space ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.Space}
  {M : Type} [TopologicalSpace M] [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {P : M → Matrix (Fin 2) (Fin 2) ℂ}

/-- A cylinder on which the line does not depend on the time is bent if one of its ends is seen from
the other side. -/
theorem exists_isLined_coevaluation (hL : K.bundle.IsOfLine L) (hL' : N.bundle.IsOfLine L')
    (h : ∀ y, L y = L' (f y)) (hf : (SliceIso.ofLine f hL hL' h).HasSign false)
    {c : OpenPartialHomeomorph (ℝ × N.Space) M} (hc : c.source = univ)
    (hcT : N.lineFrame.IsPositive T c) (hP : ∀ s ∈ Ioo (-2) 2, ∀ y, P (c (s, y)) = L' y) :
    ∃ a R, ((SliceIso.ofLine f hL hL' h).coevaluation hf).toBordism.IsLined T P
      (c '' (Ioo (-2) 2 ×ˢ univ)) (Sum.rec (fun k => k.elim) fun k => k.elim) (Sum.rec
        (fun _ p => c (2 - (1 + p.1)⁻¹, p.2)) fun _ p => c ((1 + p.1)⁻¹ - 2, f p.2)) a R := by
  obtain ⟨b, hbs, hbt, hb, hb', hbm, hb2⟩ := exists_ringTime
  have hτ : (positiveLine.trans b).source = univ := by
    rw [OpenPartialHomeomorph.trans_source, hbs]
    exact eq_univ_of_forall fun s => ⟨trivial, positiveLine_pos s⟩
  have hτ' : (positiveLine.trans b).target = Ioo (-2) 2 := by
    rw [OpenPartialHomeomorph.trans_target, hbt]
    exact inter_eq_left.2 fun s hs => hbs.subset (b.map_target (hbt.superset hs))
  have hmem (s : ℝ) : b (positiveLine s) ∈ Ioo (-2) 2 :=
    hbt.subset (b.map_source (hbs.superset (positiveLine_pos s)))
  refine ⟨((positiveLine.trans b).prod (.refl N.Space)).trans c,
    fun x => (N.turn L' x.2).trans ((SliceIso.ofLine f hL hL' h).back (Iio 0) x), ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, hc, preimage_univ, inter_univ,
      OpenPartialHomeomorph.prod_source, hτ]
    exact univ_prod_univ
  · rw [OpenPartialHomeomorph.trans_target'', hc, univ_inter, OpenPartialHomeomorph.prod_target,
      hτ']
    rfl
  · refine (N.isPositive_prod ?_ ?_ ?_).trans hcT
    · exact hb.comp contDiff_positiveLine.contDiffOn fun s _ => hbs.superset (positiveLine_pos s)
    · rw [hτ', ← hbt]
      exact contDiffOn_positiveLine_symm.comp hb' fun s hs => hbs.subset (b.map_target hs)
    · exact fun s _ s' _ hs => hbm (hbs.superset (positiveLine_pos s))
        (hbs.superset (positiveLine_pos s')) (strictMono_positiveLine hs)
  · have h1 := FloerSlice.isLineBy_lineBundle (FloerSlice.isLineBy_turn hL')
      ((SliceIso.ofLine f hL hL' h).back_mul (Iio 0))
      ((SliceIso.ofLine f hL hL' h).measurable_back _ measurableSet_Iio)
    rwa [show (fun x : ℝ × N.Space => L' x.2) = fun x => P (c (b (positiveLine x.1), x.2)) from
      funext fun x => (hP _ (hmem x.1) x.2).symm] at h1
  · exact Sum.rec (fun k => k.elim) fun k => k.elim
  · rintro (_ | _) p hp
    · show c (b (positiveLine (EndTime.half.time p.1)), p.2) = c (2 - (1 + p.1)⁻¹, p.2)
      rw [EndTime.positiveLine_half (by linarith), (hb2 _ (by linarith)).1]
    · show c (b (positiveLine (-EndTime.half.time p.1)), f p.2) = c ((1 + p.1)⁻¹ - 2, f p.2)
      rw [positiveLine_neg, EndTime.positiveLine_half (by linarith), (hb2 _ (by linarith)).2]
  · exact Sum.rec (fun k => k.elim) fun k => k.elim
  · have hinv {s : ℝ} (hs : 1 < s) : 0 < (1 + s)⁻¹ ∧ (1 + s)⁻¹ < 1 :=
      ⟨inv_pos.2 (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩
    rintro (_ | _) p hp
    · show (N.turn L' p.2).trans ((SliceIso.ofLine f hL hL' h).back (Iio 0)
        (EndTime.half.time p.1, p.2)) = N.turn (fun y => P (c (2 - (1 + p.1)⁻¹, y))) p.2
      rw [show (fun y => P (c (2 - (1 + p.1)⁻¹, y))) = L' from funext fun y =>
        hP _ ⟨by linarith [hinv hp], by linarith [hinv hp]⟩ y, SliceIso.back_of_notMem]
      · rfl
      · exact (EndTime.half_pos (one_pos.trans hp)).not_gt
    · show (N.turn L' (f p.2)).trans ((SliceIso.ofLine f hL hL' h).back (Iio 0)
        (-EndTime.half.time p.1, f p.2)) = K.turn (fun y => P (c ((1 + p.1)⁻¹ - 2, f y))) p.2
      rw [show (fun y => P (c ((1 + p.1)⁻¹ - 2, f y))) = L from funext fun y =>
        (hP _ ⟨by linarith [hinv hp], by linarith [hinv hp]⟩ _).trans (h y).symm]
      refine LinearIsometryEquiv.ext fun z => ?_
      have h1 := (SliceIso.ofLine f hL hL' h).back_turn (Iio 0)
        (neg_lt_zero.2 (EndTime.half_pos (one_pos.trans hp))) p.2 (K.turn L p.2 z)
      refine Eq.trans ?_ h1
      exact congrArg ((SliceIso.ofLine f hL hL' h).back (Iio 0) _)
        (congrArg (N.turn L' (f p.2)) ((K.turn L p.2).symm_apply_apply z).symm)
end Bent

section Values

variable {M : Type} [TopologicalSpace M] [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {P : M → Matrix (Fin 2) (Fin 2) ℂ} {U : Set M}

/-- The ends matter only from the time one on. -/
theorem Bordism.IsLined.congr_outgoing {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}
    {X : Bordism N N'} {e : ∀ i, ℝ × (N i).Space → M} {e' e₁ : ∀ k, ℝ × (N' k).Space → M} {a R}
    (h : X.IsLined T P U e e' a R) (he : ∀ k p, 1 < p.1 → e₁ k p = e' k p) :
    X.IsLined T P U e e₁ a R where
  __ := h
  outgoing k p hp := (h.outgoing k p hp).trans (he k p hp).symm
  turn_outgoing k p hp := by
    rw [h.turn_outgoing k p hp]
    congr 2
    exact funext fun y => congrArg P (he k (p.1, y) hp).symm

/-- The families of ends may be replaced by equal ones. -/
theorem Bordism.IsLined.exists_value_heq (F : Values) {ι κ ι' κ' : Type} [Finite ι] [Finite κ]
    {N : ι → FloerSlice} {N' : κ → FloerSlice} {e : ∀ i, ℝ × (N i).Space → M}
    {e' : ∀ k, ℝ × (N' k).Space → M} {f : ι' ≃ ι} {f' : κ' ≃ κ} {X : Bordism N N'} {a S}
    (h : X.IsLined T P U e e' a S) {A : κ' → FloerSlice} (hA : (fun k => N' (f' k)) = A)
    {e₁ : ∀ k, ℝ × (A k).Space → M} (he : HEq (fun k => e' (f' k)) e₁)
    {X' : Bordism (fun i => N (f i)) A} {a' S'}
    (h' : X'.IsLined T P U (fun i => e (f i)) e₁ a' S') :
    ∃ σ : (ι → ZMod 2) → (κ → ZMod 2) → ℂ, (∀ p q, σ p q ≠ 0) ∧ ∀ x ξ p q ξ',
      FloerSlice.HasDegree x p → FloerSlice.HasDualDegree ξ q → HEq (fun k => ξ (f' k)) ξ' →
        F.value X' (fun i => x (f i)) ξ' = σ p q * F.value X x ξ := by
  subst hA
  obtain rfl := eq_of_heq he
  obtain ⟨σ, hσ, hσ'⟩ := h.exists_value_eq F h'
  exact ⟨σ, hσ, fun x ξ p q ξ' hx hξ h1 => eq_of_heq h1 ▸ hσ' x ξ p q hx hξ⟩

/-- **The values of a bent cylinder** are those of the pairing of linear forms. -/
theorem Values.exists_value_eq_copairing (F : Values) {K : FloerSlice} {g : SliceIso K K}
    (hg : g.HasSign false) {m : Bool → ℝ × K.Space → M} {b V}
    (hY : (g.coevaluation hg).toBordism.IsLined T P U (Sum.rec (fun k => k.elim) fun k => k.elim)
      (Sum.rec (fun _ => m true) fun _ => m false) b V)
    {X : Bordism noSlice fun _ : Bool => K} {a R} (hX : X.IsLined T P U (fun k => k.elim) m a R) :
    ∃ σ : (Bool → ZMod 2) → ℂ, (∀ d, σ d ≠ 0) ∧ ∀ ξ d, FloerSlice.HasDualDegree ξ d →
      F.value X (fun k => k.elim) ξ = σ d * F.copairing g hg (ξ true) (ξ false) := by
  let E : Bool ≃ Unit ⊕ Unit := Equiv.boolNot.trans Equiv.boolEquivPUnitSumPUnit
  have hE {B C : Bool → Type} {b : ∀ k, B k} {c : ∀ k, C k} (h : HEq (b true) (c true))
      (h' : HEq (b false) (c false)) : HEq b c := by
    refine Function.hfunext rfl fun k k' hk => ?_
    obtain rfl := eq_of_heq hk
    cases k <;> assumption
  obtain ⟨σ, hσ, hσ'⟩ := hY.exists_value_heq F (f := (Equiv.emptySum Empty Empty).symm) (f' := E)
    (funext fun k => by cases k <;> rfl) (hE HEq.rfl HEq.rfl) hX
  refine ⟨fun d => σ (fun _ => 0) (Sum.elim (fun _ => d true) fun _ => d false), fun d => hσ _ _,
    fun ξ d hξ => ?_⟩
  let ξ₀ : ∀ k, Dual ℂ (Sum.elim (fun _ : Unit => K) (fun _ : Unit => K) k).homology :=
    Sum.rec (fun _ => ξ true) fun _ => ξ false
  have h1 := hσ' 0 ξ₀ (fun _ => 0) (Sum.elim (fun _ => d true) fun _ => d false) ξ
    (Sum.rec (fun k => k.elim) fun k => k.elim) (Sum.rec (fun _ => hξ true) fun _ => hξ false)
    (hE HEq.rfl HEq.rfl)
  exact (congrArg (fun x => F.value X x _) (funext fun k => k.elim)).trans
    (h1.trans (congrArg (σ _ _ * ·) (F.copairing_apply g hg 0 ξ₀).symm))

end Values

end FurtherProofs.InstantonKnot
