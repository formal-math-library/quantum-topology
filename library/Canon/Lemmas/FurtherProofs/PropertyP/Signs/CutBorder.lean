/-
Relative signs of operators with conditions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.BorderPath
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.CutSign

/-!
# Relative signs of operators with conditions

The relative sign of two operators with conditions does not change with the conditions if those of
each operator are close to the old ones on its kernel.  If the operators only differ on one of two
pieces of a manifold, it is that of the operators on this piece.

## Main results

* `FurtherProofs.PropertyP.relSign_border_eq_one_of_near`: conditions which are close.
* `FurtherProofs.PropertyP.eventually_relSign_border_eq`: operators which are close.
* `FurtherProofs.PropertyP.relSign_border_comp`: isomorphisms.
* `FurtherProofs.PropertyP.relSign_border_eq_of_cut`: operators which differ on one piece.
-/

open Set
open scoped Topology

noncomputable section

namespace FurtherProofs.PropertyP

section Change

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {S S' T T' : E →L[ℝ] F}

/-- The relative sign does not change if both operators are replaced by operators of the same
sign. -/
theorem relSign_eq_of_eq_one (hS : S.IsInvertible) (hS' : S'.IsInvertible) (hT : T.IsInvertible)
    (hT' : T'.IsInvertible) (hSS : S' - S ∈ approximable E F) (hTT : T' - T ∈ approximable E F)
    (hST : T - S ∈ approximable E F) (h : relSign S S' = 1) (h' : relSign T T' = 1) :
    relSign S' T' = relSign S T := by
  have h1 : T' - S ∈ approximable E F := by
    rw [← sub_add_sub_cancel T' T S]
    exact add_mem hTT hST
  have h2 : T' - S' ∈ approximable E F := by
    rw [← sub_sub_sub_cancel_right T' S' S]
    exact sub_mem h1 hSS
  rw [← one_mul (relSign S' T'), ← h, relSign_mul_relSign hS hS' hT' hSS h2,
    ← relSign_mul_relSign hS hT hT' hST hTT, h', mul_one]

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [FiniteDimensional ℝ V] {D D' : E →L[ℝ] F} {l l' : E →L[ℝ] V}
  {m m' : W →L[ℝ] V}

/-- **Conditions which are close to each other** on the kernel have the same sign. -/
theorem relSign_border_eq_one_of_near [CompleteSpace E] [CompleteSpace F] [CompleteSpace W]
    (h : (border D l m).IsInvertible)
    (hnear : ∀ x w, D x = 0 → ‖l' x + m' w - (l x + m w)‖ ≤ 1 / 2 * ‖l x + m w‖) :
    relSign (border D l m) (border D l' m') = 1 := by
  have h1 := relSign_eq_one_of_path
    (T := fun t => border D (l + t • (l' - l)) (m + t • (m' - m)))
    (by simpa using (continuous_border_segment D 0 l (l' - l) m (m' - m)).continuousOn)
    (fun t ht => isInvertible_border_segment_conditions h hnear ht)
    fun t _ => border_sub_mem_approximable (by rw [sub_self]; exact zero_mem _) _ _ _ _
  simpa using h1

omit [FiniteDimensional ℝ V] in
theorem eventually_norm_border_le {β : ℝ} (h : ‖border D l m‖ < β) :
    ∀ᶠ D' in 𝓝 D, ‖border D' l m‖ ≤ β :=
  (continuous_border.comp (f := fun D' : E →L[ℝ] F => (D', l, m))
    (by fun_prop)).norm.continuousAt.eventually_le_const h

/-- **Relative signs are locally constant**, also for other conditions of the same sign. -/
theorem eventually_relSign_border_eq [CompleteSpace E] [CompleteSpace W] {l₁ l₁' : E →L[ℝ] V}
    (h : (border D l m).IsInvertible) (h₁ : (border D l₁ m).IsInvertible)
    (hl : relSign (border D l₁ m) (border D l m) = 1) (h' : (border D' l' m').IsInvertible)
    (h₁' : (border D' l₁' m').IsInvertible)
    (hl' : relSign (border D' l₁' m') (border D' l' m') = 1) (hD : D' - D ∈ approximable E F) :
    ∀ᶠ p : (E →L[ℝ] F) × (E →L[ℝ] F) in 𝓝 (D, D'), p.2 - p.1 ∈ approximable E F →
      relSign (border p.1 l₁ m) (border p.2 l₁' m') =
        relSign (border D l m) (border D' l' m') := by
  have h0 : ∀ {D : E →L[ℝ] F}, D - D ∈ approximable E F := fun {D} => by
    rw [sub_self]
    exact zero_mem _
  have h2 : Continuous fun p : (E →L[ℝ] F) × (E →L[ℝ] F) => (border p.1 l₁ m, border p.2 l₁' m') :=
    (continuous_border.comp (f := fun p : (E →L[ℝ] F) × (E →L[ℝ] F) => (p.1, l₁, m))
      (by fun_prop)).prodMk (continuous_border.comp
        (f := fun p : (E →L[ℝ] F) × (E →L[ℝ] F) => (p.2, l₁', m')) (by fun_prop))
  filter_upwards [h2.continuousAt.eventually (eventually_relSign_eq h₁ h₁'
    (border_sub_mem_approximable hD _ _ _ _))] with p hp hpD
  rw [hp (border_sub_mem_approximable hpD _ _ _ _), relSign_eq_of_eq_one h₁ h h₁' h'
    (border_sub_mem_approximable h0 _ _ _ _) (border_sub_mem_approximable h0 _ _ _ _)
    (border_sub_mem_approximable hD _ _ _ _) hl hl']

variable {E₁ F₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] {u : E₁ →L[ℝ] E} {v : F →L[ℝ] F₁} {B B' : V →L[ℝ] V}

/-- Operators which differ by limits of operators of finite rank after isomorphisms. -/
theorem sub_mem_approximable_of_comp (hu : u.IsInvertible) (hv : v.IsInvertible)
    (hD : v ∘L D' ∘L u - v ∘L D ∘L u ∈ approximable E₁ F₁) : D' - D ∈ approximable E F := by
  have h0 := comp_mem_approximable v.inverse (mem_approximable_comp hD u.inverse)
  convert h0 using 1
  ext x
  simp [hu, hv]

/-- **Isomorphisms** do not change relative signs, nor do changes of the values which preserve
orientations. -/
theorem relSign_border_comp (h : (border D l m).IsInvertible) (h' : (border D' l' m').IsInvertible)
    (hD : D' - D ∈ approximable E F) (hu : u.IsInvertible) (hv : v.IsInvertible)
    (hB : 0 < LinearMap.det B.toLinearMap) (hB' : 0 < LinearMap.det B'.toLinearMap) :
    relSign (border (v ∘L D ∘L u) (B ∘L l ∘L u) (B ∘L m))
      (border (v ∘L D' ∘L u) (B' ∘L l' ∘L u) (B' ∘L m')) =
        relSign (border D l m) (border D' l' m') := by
  have h1 : ∀ {D : E →L[ℝ] F} {l : E →L[ℝ] V} {m : W →L[ℝ] V} {B : V →L[ℝ] V},
      (border D l m).IsInvertible → 0 < LinearMap.det B.toLinearMap →
      (ContinuousLinearMap.prodMap (.id ℝ F) B ∘L border D l m).IsInvertible ∧
      ContinuousLinearMap.prodMap (.id ℝ F) B ∘L border D l m - border D l m ∈ approximable _ _ ∧
      relSign (border D l m) (ContinuousLinearMap.prodMap (.id ℝ F) B ∘L border D l m) = 1 ∧
      border (v ∘L D ∘L u) (B ∘L l ∘L u) (B ∘L m) = v.prodMap (.id ℝ V) ∘L
        (ContinuousLinearMap.prodMap (.id ℝ F) B ∘L border D l m) ∘L u.prodMap (.id ℝ W) :=
    fun {D l m B} h hB => by
    obtain ⟨e1, e2, e3⟩ := relSign_id_prodMap F hB
    have e4 := relSign_comp_right (S := .id ℝ (F × V)) ⟨.refl ℝ (F × V), rfl⟩ e1 e2 h
    rw [ContinuousLinearMap.id_comp, e3] at e4
    refine ⟨e1.comp h, ?_, e4, by ext <;> simp⟩
    have e5 := mem_approximable_comp e2 (border D l m)
    rwa [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp] at e5
  obtain ⟨e1, e2, e3, e4⟩ := h1 h hB
  obtain ⟨e1', e2', e3', e4'⟩ := h1 h' hB'
  have hV : (.id ℝ V : V →L[ℝ] V).IsInvertible := ⟨.refl ℝ V, rfl⟩
  have hW : (.id ℝ W : W →L[ℝ] W).IsInvertible := ⟨.refl ℝ W, rfl⟩
  have h2 := border_sub_mem_approximable hD l l' m m'
  rw [e4, e4', relSign_comp_left (hv.prodMap hV), relSign_comp_right e1 e1' ?_ (hu.prodMap hW),
    relSign_eq_of_eq_one h e1 h' e1' e2 e2' h2 e3 e3']
  have h3 := add_mem e2' h2
  rw [sub_add_sub_cancel] at h3
  have h4 := sub_mem h3 e2
  rwa [sub_sub_sub_cancel_right] at h4

end Change

section Border

variable {E F E₁ F₁ V W ι₁ ι₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype ι₁] [Fintype ι₂] {D D' : E →L[ℝ] F}
  {D₁ D₁' : E₁ →L[ℝ] F₁} {cut : E →L[ℝ] E₁} {glue : E₁ →L[ℝ] E} {glueF : F₁ →L[ℝ] F}
  {l l' : E →L[ℝ] ι₁ ⊕ ι₂ → V} {m m' : (ι₁ ⊕ ι₂ → W) →L[ℝ] ι₁ ⊕ ι₂ → V} {l₁ l₁' : E₁ →L[ℝ] ι₁ → V}
  {m₁ m₁' : (ι₁ → W) →L[ℝ] ι₁ → V} {b c c' θ : ℝ}

/-- **Relative signs of operators with conditions** which only differ on one of two pieces. -/
theorem relSign_border_eq_of_cut (hcut : D' - D = glueF ∘L (D₁' - D₁) ∘L cut)
    (hglue : (D₁' - D₁) ∘L cut ∘L glue = D₁' - D₁) (hcut2 : ∀ u, ‖cut u‖ ≤ 2 * ‖u‖)
    (hθ : ∀ v, ‖D (glue v) - glueF (D₁ v)‖ ≤ θ * ‖v‖)
    (hl : ∀ x a, l x (.inl a) = l₁ (cut x) a) (hl' : ∀ x a, l' x (.inl a) = l₁' (cut x) a)
    (hll : ∀ x a, l' x (.inr a) = l x (.inr a)) (hl0 : ∀ x a, l (glue x) (.inr a) = 0)
    (hl₁ : ∀ x, l₁ (cut (glue x)) = l₁ x) (hl₁' : ∀ x, l₁' (cut (glue x)) = l₁' x)
    (hm : ∀ w a, m w (.inl a) = m₁ (fun k => w (.inl k)) a)
    (hm' : ∀ w a, m' w (.inl a) = m₁' (fun k => w (.inl k)) a)
    (hmm : ∀ w a, m' w (.inr a) = m w (.inr a))
    (hm0 : ∀ w a, (∀ k, w (.inr k) = 0) → m w (.inr a) = 0)
    (hU : (border D l m).IsInvertible) (hU' : (border D' l' m').IsInvertible)
    (hV : (border D₁ l₁ m₁).IsInvertible) (hV' : (border D₁' l₁' m₁').IsInvertible)
    (h : border D₁' l₁' m₁' - border D₁ l₁ m₁ ∈ approximable _ _) (hb : 0 < b) (hc : 0 < c)
    (hc' : 0 < c') (hθ0 : 0 ≤ θ) (hVb : ∀ x, ‖border D₁ l₁ m₁ x‖ ≤ b * ‖x‖)
    (hVb' : ∀ x, ‖border D₁' l₁' m₁' x‖ ≤ b * ‖x‖) (hUc : ∀ x, ‖x‖ ≤ c' * ‖border D l m x‖)
    (hVc : ∀ x, ‖x‖ ≤ c * ‖border D₁ l₁ m₁ x‖) (hVc' : ∀ x, ‖x‖ ≤ c * ‖border D₁' l₁' m₁' x‖)
    (hsmall : 4 * b ^ 2 * c ^ 2 * c' * θ < 1) :
    relSign (border D l m) (border D' l' m') = relSign (border D₁ l₁ m₁) (border D₁' l₁' m₁') := by
  set eW := ContinuousLinearEquiv.sumPiEquivProdPi ℝ ι₁ ι₂ (fun _ => W)
  set eV := ContinuousLinearEquiv.sumPiEquivProdPi ℝ ι₁ ι₂ (fun _ => V)
  set inW : (ι₁ → W) →L[ℝ] ι₁ ⊕ ι₂ → W := eW.symm.toContinuousLinearMap ∘L .inl ℝ _ _
  set inV : (ι₁ → V) →L[ℝ] ι₁ ⊕ ι₂ → V := eV.symm.toContinuousLinearMap ∘L .inl ℝ _ _
  set outW : (ι₁ ⊕ ι₂ → W) →L[ℝ] ι₁ → W := .fst ℝ _ _ ∘L eW.toContinuousLinearMap
  have hinW : ∀ w a, inW w (.inl a) = w a := fun w a => rfl
  have hinW' : ∀ w a, inW w (.inr a) = 0 := fun w a => rfl
  have hinV : ∀ w a, inV w (.inl a) = w a := fun w a => rfl
  have hinV' : ∀ w a, inV w (.inr a) = 0 := fun w a => rfl
  have houtW : ∀ w, outW w = fun a => w (.inl a) := fun w => rfl
  have hoi : ∀ w, outW (inW w) = w := fun w => rfl
  clear_value inW inV outW
  refine relSign_eq_of_cut (cut := cut.prodMap outW) (glue := glue.prodMap inW)
    (glueF := glueF.prodMap inV) hU hU' hV hV' h (ContinuousLinearMap.ext fun x => ?_)
    (ContinuousLinearMap.ext fun x => ?_) (c := (b * c)⁻¹) (fun x => ?_) ?_
  · refine Prod.ext (DFunLike.congr_fun hcut x.1) (funext fun a => ?_)
    rcases a with a | a
    · simp [hinV, hl, hl', hm, hm', houtW]
    · simp [hinV', hll, hmm]
  · refine Prod.ext (DFunLike.congr_fun hglue x.1) ?_
    simp [hl₁, hl₁', hoi]
  · rw [inv_mul_le_iff₀ (by positivity), mul_assoc]
    exact (hVb x).trans (mul_le_mul_of_nonneg_left (hVc' x) hb.le)
  · have h1 : ∀ z, ‖border D l m (glue.prodMap inW z) - glueF.prodMap inV (border D₁ l₁ m₁ z)‖ ≤
        θ * ‖z‖ := fun z => by
      have h2 : border D l m (glue.prodMap inW z) - glueF.prodMap inV (border D₁ l₁ m₁ z) =
          (D (glue z.1) - glueF (D₁ z.1), 0) := by
        refine Prod.ext rfl (funext fun a => ?_)
        rcases a with a | a
        · simp [hinV, hl, hl₁, hm, hinW]
        · simp [hinV', hl0, hm0 (inW z.2) a (hinW' z.2)]
      rw [h2, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
      exact (hθ z.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le z) hθ0)
    have h2 : ∀ v, ‖cut.prodMap outW v‖ ≤ 2 * ‖v‖ := fun v => by
      refine max_le ((hcut2 v.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le v) zero_le_two)) ?_
      refine le_trans ?_ ((norm_snd_le v).trans (le_mul_of_one_le_left (norm_nonneg v) one_le_two))
      exact (congrArg norm (houtW v.2)).trans_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
        fun a => norm_le_pi_norm v.2 _)
    refine (ContinuousLinearMap.opNorm_le_bound _ (M := 4 * b * c * c' * θ) (by positivity)
      fun y => ?_).trans_lt ?_
    · have h3 := hVc ((border D₁ l₁ m₁).inverse y)
      rw [hV.self_apply_inverse] at h3
      set z := (border D₁ l₁ m₁).inverse y
      set u := (border D l m ∘L glue.prodMap inW - glueF.prodMap inV ∘L border D₁ l₁ m₁) z
      have h4 : ‖u‖ ≤ θ * ‖z‖ := h1 z
      have h5 := hUc ((border D l m).inverse u)
      rw [hU.self_apply_inverse] at h5
      set v := (border D l m).inverse u
      have h6 := norm_sub_le (border D₁' l₁' m₁' (cut.prodMap outW v))
        (border D₁ l₁ m₁ (cut.prodMap outW v))
      have h7 := hVb (cut.prodMap outW v)
      have h7' := hVb' (cut.prodMap outW v)
      calc ‖border D₁' l₁' m₁' (cut.prodMap outW v) - border D₁ l₁ m₁ (cut.prodMap outW v)‖
          ≤ 2 * b * ‖cut.prodMap outW v‖ := by linarith
        _ ≤ 2 * b * (2 * (c' * (θ * (c * ‖y‖)))) := by
          gcongr
          refine (h2 v).trans ?_
          gcongr
          refine h5.trans ?_
          gcongr
          exact h4.trans (by gcongr)
        _ = 4 * b * c * c' * θ * ‖y‖ := by ring
    · rw [← one_div, lt_div_iff₀ (by positivity)]
      exact lt_of_eq_of_lt (by ring) hsmall

end Border

end FurtherProofs.PropertyP
