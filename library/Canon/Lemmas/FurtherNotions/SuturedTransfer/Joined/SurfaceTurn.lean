/-
The turn of a homotopy of fields along the surface of a diagram.
-/
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Joined.Coordinates
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Joined.Turn
import Canon.Lemmas.Sutured.CappedDiagram.Basic
import Canon.Lemmas.Sutured.CountedSpinc.Frame

/-!
# The turn of a homotopy of fields

In the flow coordinates about the surface of a diagram, and a frame of the surface, a homotopy of
fields without zeros is one of vectors of `ℝ × ℂ`, and has a turn over every compact set.

## Main definitions

* `FurtherNotions.SuturedTransfer.IsFieldTurn`: the turns of a homotopy of fields.

## Main results

* `FurtherNotions.SuturedTransfer.exists_isFieldTurn`: turns exist.
* `FurtherNotions.SuturedTransfer.IsFieldTurn.exists_mul_snd`,
  `FurtherNotions.SuturedTransfer.IsFieldTurn.exists_mul_conj_snd`: a turn near a bubble.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Function Topology Sutured Sutured.CountedSpinc PoleDegree

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {v : ∀ q : M, TangentSpace (𝓡∂ 3) q}
  {Θ : ℝ → M → M} {s : ℝ} {W W' : Set D.Surface} {ξ ξ' : D.Surface → ℂ}

/-- The coordinates of one vector in two frames of the surface differ by a continuous factor. -/
theorem exists_frame_factor (h : IsDiagramFlow D v Θ s)
    (hξ : ContinuousOn (fun p => (⟨p, ξ p⟩ : TangentBundle 𝓘(ℝ, ℂ) D.Surface)) W)
    (hξ' : ContinuousOn (fun p => (⟨p, ξ' p⟩ : TangentBundle 𝓘(ℝ, ℂ) D.Surface)) W')
    {B : Set D.Surface} (hBW : B ⊆ W) (hBW' : B ⊆ W') (hξ0 : ∀ p ∈ B, ξ p ≠ 0)
    (hξ0' : ∀ p ∈ B, ξ' p ≠ 0) :
    ∃ c : D.Surface → ℂ, ContinuousOn c B ∧ (∀ w ∈ B, c w ≠ 0) ∧ ∀ w ∈ B, ∀ a b : ℝ × ℂ,
      readout D Θ ξ (0, w) a = readout D Θ ξ' (0, w) b → a = (b.1, c w * b.2) := by
  have hπ : Continuous fun w : D.Surface => ((0 : ℝ), w) := by fun_prop
  obtain ⟨c, hc, hcu⟩ := exists_coordinates h (hξ.mono hBW) hξ0 hπ.continuousOn (fun w hw => hw)
    (continuousOn_readout h (hξ'.mono hBW') hπ.continuousOn (fun w hw => hw)
      (continuousOn_const (c := ((0 : ℝ), (1 : ℂ)))))
  have hcξ : ∀ w ∈ B, ξ' w = (c w).2 * ξ w := fun w hw => by
    have e : ((c w).1, (c w).2 * ξ w) = ((0 : ℝ), (1 : ℂ) * ξ' w) :=
      h.injective_mfderiv_flowMap _ (hcu w hw)
    rw [(Prod.mk.inj e).2, one_mul]
  refine ⟨fun w => (c w).2, hc.snd, fun w hw e => hξ0' w hw ?_, fun w hw a b hab => ?_⟩
  · rw [hcξ w hw, show (c w).2 = 0 from e, zero_mul]
  have e : (a.1, a.2 * ξ w) = (b.1, b.2 * ξ' w) := h.injective_mfderiv_flowMap _ hab
  refine Prod.ext (Prod.mk.inj e).1 (mul_right_cancel₀ (hξ0 w hw) ?_)
  rw [(Prod.mk.inj e).2, hcξ w hw]
  ring

/-- The vectors with opposite coordinates are opposite. -/
theorem readout_neg_smul (x : ℝ × D.Surface) (r : ℝ) (a : ℝ × ℂ) :
    readout D Θ ξ x (-(r • a)) = -(r • readout D Θ ξ x a) := by
  have e := (map_neg (readoutMap D Θ ξ x) (r • a)).trans
    (congrArg Neg.neg (map_smul (readoutMap D Θ ξ x) r a))
  rw [readoutMap_apply, readoutMap_apply] at e
  exact e

/-- Equal vectors have equal coordinates. -/
theorem injective_readout (h : IsDiagramFlow D v Θ s) {x : ℝ × D.Surface} (hξ : ξ x.2 ≠ 0) :
    Injective (readout D Θ ξ x) := fun a b hab =>
  (isInvertible_readoutMap h hξ).injective
    ((readoutMap_apply x a).trans (hab.trans (readoutMap_apply x b).symm))

/-- The function `τ` is, in some frame of the surface, a turn over `K` of the homotopy `F` of fields
read in the flow coordinates. -/
def IsFieldTurn (D : BalancedDiagram γ) (Θ : ℝ → M → M) (F : ℝ → ∀ q : M, TangentSpace (𝓡∂ 3) q)
    (K : Set (ℝ × D.Surface)) (τ : ℝ × D.Surface → ℂ) : Prop :=
  ∃ (W : Set D.Surface) (ξ : D.Surface → ℂ) (f : ℝ × ℝ × D.Surface → ℝ × ℂ),
    ContinuousOn (fun p => (⟨p, ξ p⟩ : TangentBundle 𝓘(ℝ, ℂ) D.Surface)) W ∧ (∀ p ∈ W, ξ p ≠ 0) ∧
    (∀ x ∈ K, x.2 ∈ W) ∧ ContinuousOn f (Icc 0 1 ×ˢ K) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, readout D Θ ξ x (f (t, x)) = F t (flowMap D Θ x)) ∧ IsTurn K f τ

variable {F : ℝ → ∀ q : M, TangentSpace (𝓡∂ 3) q} {K : Set (ℝ × D.Surface)} {τ : ℝ × D.Surface → ℂ}

/-- Over a compact set there is a turn. -/
theorem exists_isFieldTurn (h : IsDiagramFlow D v Θ s)
    (hF : ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡∂ 3) M))
      (Icc 0 1 ×ˢ range (flowMap D Θ)))
    (hF0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, F t (flowMap D Θ x) ≠ 0) (hK : IsCompact K) :
    ∃ τ, IsFieldTurn D Θ F K τ := by
  have := D.t2Space_surface
  have := D.secondCountableTopology_surface
  have : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
  let _ : MetricSpace D.Surface := TopologicalSpace.metrizableSpaceMetric D.Surface
  obtain ⟨W, ξ, -, hKW, hξ0, hξ⟩ := exists_continuousOn_field D.not_isCompact_connectedComponent
    (hK.image continuous_snd)
  replace hξ : ContinuousOn (fun p => (⟨p, ξ p⟩ : TangentBundle 𝓘(ℝ, ℂ) D.Surface)) W := by
    simpa only [one_mul] using hξ 1
  have hKW' : ∀ x ∈ K, x.2 ∈ W := fun x hx => hKW ⟨x, hx, rfl⟩
  obtain ⟨f, hf, hfF⟩ := exists_coordinates h hξ hξ0 (X := ℝ × ℝ × D.Surface)
    (B := Icc (0 : ℝ) 1 ×ˢ K) (π := Prod.snd) continuous_snd.continuousOn (fun x hx => hKW' _ hx.2)
    (u := fun x => F x.1 (flowMap D Θ x.2))
    (hF.comp (f := fun x : ℝ × ℝ × D.Surface => (x.1, flowMap D Θ x.2))
      (continuous_fst.prodMk (h.continuous_flowMap.comp continuous_snd)).continuousOn
      fun x hx => ⟨hx.1, mem_range_self _⟩)
  obtain ⟨τ, hτ⟩ := exists_isTurn hK hf fun x hx h0 => by
    refine hF0 x.1 hx.1 x.2 ((hfF x hx).symm.trans ?_)
    rw [h0, ← readoutMap_apply]
    exact map_zero _
  exact ⟨τ, W, ξ, f, hξ, hξ0, hKW', hf, fun t ht x hx => hfF (t, x) ⟨ht, hx⟩, hτ⟩

/-- A turn is continuous. -/
theorem IsFieldTurn.continuousOn (hτ : IsFieldTurn D Θ F K τ) : ContinuousOn τ K := by
  obtain ⟨W, ξ, f, -, -, -, -, -, h⟩ := hτ
  exact h.continuousOn

/-- A turn is one where the fields stand still. -/
theorem IsFieldTurn.eq_one (hτ : IsFieldTurn D Θ F K τ) (h : IsDiagramFlow D v Θ s)
    {x : ℝ × D.Surface} (hx : x ∈ K)
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, F t (flowMap D Θ x) = F 0 (flowMap D Θ x)) : τ x = 1 := by
  obtain ⟨W, ξ, f, -, hξ0, hKW, -, hfF, hτ⟩ := hτ
  refine hτ.eq_one x hx fun t ht => injective_readout h (hξ0 _ (hKW x hx)) ?_
  rw [hfF t ht x hx, hF t ht, hfF 0 ⟨le_rfl, zero_le_one⟩ x hx]

/-- A turn has no zero where the last field is not opposite to the first one. -/
theorem IsFieldTurn.ne_zero (hτ : IsFieldTurn D Θ F K τ)
    (hF0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, F t (flowMap D Θ x) ≠ 0) {x : ℝ × D.Surface} (hx : x ∈ K)
    (hF : ∀ r : ℝ, 0 < r → F 1 (flowMap D Θ x) ≠ -(r • F 0 (flowMap D Θ x))) : τ x ≠ 0 := by
  obtain ⟨W, ξ, f, -, hξ0, hKW, -, hfF, hτ⟩ := hτ
  have h0 : ∀ t ∈ Icc (0 : ℝ) 1, f (t, x) ≠ 0 := fun t ht e => by
    refine hF0 t ht x ((hfF t ht x hx).symm.trans ?_)
    rw [e, ← readoutMap_apply]
    exact map_zero _
  refine hτ.ne_zero hx (h0 0 ⟨le_rfl, zero_le_one⟩) (h0 1 ⟨zero_le_one, le_rfl⟩) fun r hr e => ?_
  refine hF r hr ?_
  rw [← hfF 1 ⟨zero_le_one, le_rfl⟩ x hx, e, readout_neg_smul, hfF 0 ⟨le_rfl, zero_le_one⟩ x hx]

/-- A vector that is no multiple of the pole is longer than its first coordinate. -/
theorem fst_lt_len {a : ℝ × ℂ} (ha : a.2 = 0 → a.1 < 0) : a.1 < len a := by
  by_cases h2 : a.2 = 0
  · exact (ha h2).trans_le (Real.sqrt_nonneg _)
  · refine (le_abs_self _).trans_lt ?_
    rw [← Real.sqrt_sq_eq_abs, len]
    exact Real.sqrt_lt_sqrt (sq_nonneg _)
      (lt_add_of_pos_right _ (pow_pos (norm_pos_iff.2 h2) 2))

variable {B : Set D.Surface} {a : D.Surface → ℝ × ℂ}

/-- **The turn near a bubble of the first field.**  Where the last field is that of the diagram, the
turn is the coordinate of the first field along the surface, up to a factor without zeros. -/
theorem IsFieldTurn.exists_mul_snd (hτ : IsFieldTurn D Θ F K τ) (h : IsDiagramFlow D v Θ s)
    (hξ' : ContinuousOn (fun p => (⟨p, ξ' p⟩ : TangentBundle 𝓘(ℝ, ℂ) D.Surface)) W')
    (hBW : B ⊆ W') (hξ0' : ∀ p ∈ B, ξ' p ≠ 0) (hBK : ∀ w ∈ B, ((0 : ℝ), w) ∈ K)
    (ha : ∀ w ∈ B, (a w).2 = 0 → (a w).1 < 0)
    (hF0 : ∀ w ∈ B, F 0 (flowMap D Θ (0, w)) = readout D Θ ξ' (0, w) (a w))
    (hF1 : ∀ w ∈ B, F 1 (flowMap D Θ (0, w)) = readout D Θ ξ' (0, w) (1, 0)) :
    ∃ μ : D.Surface → ℂ, ContinuousOn μ B ∧ (∀ w ∈ B, μ w ≠ 0) ∧
      ∀ w ∈ B, τ (0, w) = μ w * (a w).2 := by
  obtain ⟨W, ξ, f, hξ, hξ0, hKW, hf, hfF, hτ⟩ := hτ
  obtain ⟨c, hc, hc0, hce⟩ := exists_frame_factor h hξ hξ' (fun w hw => hKW _ (hBK w hw)) hBW
    (fun w hw => hξ0 w (hKW _ (hBK w hw))) hξ0'
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hf0 := fun w hw => hce w hw _ _ ((hfF 0 h01.1 _ (hBK w hw)).trans (hF0 w hw))
  have hf1 := fun w hw => hce w hw _ _ ((hfF 1 h01.2 _ (hBK w hw)).trans (hF1 w hw))
  obtain ⟨μ, hμ, hμ0, hμτ⟩ := hτ.exists_mul_snd (A := {0} ×ˢ B)
    (by rintro ⟨t, w⟩ ⟨rfl, hw⟩; exact hBK w hw)
    (hf.comp (f := fun x : ℝ × D.Surface => ((0 : ℝ), x)) (by fun_prop)
      (by rintro ⟨t, w⟩ ⟨rfl, hw⟩; exact ⟨h01.1, hBK w hw⟩))
    (by
      rintro ⟨t, w⟩ ⟨rfl, hw⟩
      refine fst_lt_len fun e => ?_
      rw [hf0 w hw] at e ⊢
      exact ha w hw ((mul_eq_zero.1 e).resolve_left (hc0 w hw)))
    (by rintro ⟨t, w⟩ ⟨rfl, hw⟩; simp [hf1 w hw])
  refine ⟨fun w => μ (0, w) * c w, (hμ.comp (f := fun w : D.Surface => ((0 : ℝ), w)) (by fun_prop)
    fun w hw => ⟨rfl, hw⟩).mul hc, fun w hw => mul_ne_zero (hμ0 _ ⟨rfl, hw⟩) (hc0 w hw),
    fun w hw => ?_⟩
  rw [hμτ (0, w) ⟨rfl, hw⟩, hf0 w hw, mul_assoc]

/-- **The turn near a bubble of the last field.**  Where the first field is that of the diagram, the
turn is the conjugate of the coordinate of the last field along the surface, up to a factor without
zeros. -/
theorem IsFieldTurn.exists_mul_conj_snd (hτ : IsFieldTurn D Θ F K τ) (h : IsDiagramFlow D v Θ s)
    (hξ' : ContinuousOn (fun p => (⟨p, ξ' p⟩ : TangentBundle 𝓘(ℝ, ℂ) D.Surface)) W')
    (hBW : B ⊆ W') (hξ0' : ∀ p ∈ B, ξ' p ≠ 0) (hBK : ∀ w ∈ B, ((0 : ℝ), w) ∈ K)
    (ha : ∀ w ∈ B, (a w).2 = 0 → (a w).1 < 0)
    (hF0 : ∀ w ∈ B, F 0 (flowMap D Θ (0, w)) = readout D Θ ξ' (0, w) (1, 0))
    (hF1 : ∀ w ∈ B, F 1 (flowMap D Θ (0, w)) = readout D Θ ξ' (0, w) (a w)) :
    ∃ μ : D.Surface → ℂ, ContinuousOn μ B ∧ (∀ w ∈ B, μ w ≠ 0) ∧
      ∀ w ∈ B, τ (0, w) = μ w * conj (a w).2 := by
  obtain ⟨W, ξ, f, hξ, hξ0, hKW, hf, hfF, hτ⟩ := hτ
  obtain ⟨c, hc, hc0, hce⟩ := exists_frame_factor h hξ hξ' (fun w hw => hKW _ (hBK w hw)) hBW
    (fun w hw => hξ0 w (hKW _ (hBK w hw))) hξ0'
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hf0 := fun w hw => hce w hw _ _ ((hfF 0 h01.1 _ (hBK w hw)).trans (hF0 w hw))
  have hf1 := fun w hw => hce w hw _ _ ((hfF 1 h01.2 _ (hBK w hw)).trans (hF1 w hw))
  obtain ⟨μ, hμ, hμ0, hμτ⟩ := hτ.exists_mul_conj_snd (A := {0} ×ˢ B)
    (by rintro ⟨t, w⟩ ⟨rfl, hw⟩; exact hBK w hw)
    (hf.comp (f := fun x : ℝ × D.Surface => ((1 : ℝ), x)) (by fun_prop)
      (by rintro ⟨t, w⟩ ⟨rfl, hw⟩; exact ⟨h01.2, hBK w hw⟩))
    (by
      rintro ⟨t, w⟩ ⟨rfl, hw⟩
      refine fst_lt_len fun e => ?_
      rw [hf1 w hw] at e ⊢
      exact ha w hw ((mul_eq_zero.1 e).resolve_left (hc0 w hw)))
    (by rintro ⟨t, w⟩ ⟨rfl, hw⟩; simp [hf0 w hw])
  refine ⟨fun w => μ (0, w) * conj (c w), (hμ.comp (f := fun w : D.Surface => ((0 : ℝ), w))
    (by fun_prop) fun w hw => ⟨rfl, hw⟩).mul (Complex.continuous_conj.comp_continuousOn hc),
    fun w hw => mul_ne_zero (hμ0 _ ⟨rfl, hw⟩) ((map_ne_zero _).2 (hc0 w hw)), fun w hw => ?_⟩
  rw [hμτ (0, w) ⟨rfl, hw⟩, hf1 w hw, map_mul, mul_assoc]

end FurtherNotions.SuturedTransfer

end
