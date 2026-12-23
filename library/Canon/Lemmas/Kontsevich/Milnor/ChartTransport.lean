/-
The holonomy of a system of charts of the connection of a string picture.
-/
import Canon.Lemmas.Kontsevich.Milnor.ConnectionChart
import Canon.Lemmas.Kontsevich.Milnor.SeriesCoeff

/-!
# The holonomy of a system of charts

Let `c` be a system of local primitives on the complement of a string link with values in the
units of the completed free algebra, each of whose local primitives is given, in coefficients,
by a chart of the connection of a family `Θ` on a string picture (`StringPicture.IsChart`).
Then `c` is a holonomy system of `Θ` (`StringPicture.IsHolonomy`): along a path, the
coefficients of the group element of the lift of the path are, near every time, a constant left
multiple of a chart along the path, so they are continuous and satisfy the transport equation
wherever the chart is differentiable along the path.

## Main results

* `isWordTransport_lift`: the coefficients of the lift of a path along a system of local
  primitives form a transport, if the local primitives are continuous along the path and
  satisfy the transport equation along it.
* `StringPicture.isHolonomy_of_isChart`: a system of local primitives given by charts is a
  holonomy system.
-/

open Set unitInterval GradedCompletion FreeAlgebra NilpotentConnection

noncomputable section

namespace Kontsevich

namespace Milnor

open TangleB

variable {m : ℕ}

/-- Along a path, the coefficients of the group element of the lift of the path along a system
of local primitives with values in the units of the completed free algebra form a transport of
the family `ϑ`, off the set `S` of parameters: it is enough that the coefficients of every
local primitive are continuous along the path where the path is in its domain, and have the
derivative `g * ϑ` along the path at the parameters of `(0, 1)` outside `S`. -/
theorem isWordTransport_lift {X ι : Type*} [TopologicalSpace X]
    (c : Topology.LocalPrimitives ι X (GradedCompletion (gradedPart ℂ (Fin m)))ˣ) {x y : X}
    (γ : Path x y) {ϑ : ℝ → List (Fin m) → ℂ} {S : Set ℝ}
    (hcont : ∀ a (t₀ : I), γ t₀ ∈ c.U a → ∀ v, ContinuousAt (fun t : I =>
      seriesCoeff (c.g a (γ t) : GradedCompletion (gradedPart ℂ (Fin m))) v) t₀)
    (hderiv : ∀ s ∈ Ioo (0 : ℝ) 1 \ S, ∀ a, γ (projIcc 0 1 zero_le_one s) ∈ c.U a → ∀ v,
      HasDerivAt (fun s' : ℝ => seriesCoeff
          (c.g a (γ (projIcc 0 1 zero_le_one s')) : GradedCompletion (gradedPart ℂ (Fin m))) v)
        (wordMul (seriesCoeff
          (c.g a (γ (projIcc 0 1 zero_le_one s)) : GradedCompletion (gradedPart ℂ (Fin m))))
          (ϑ s) v) s) :
    IsWordTransport ϑ (fun s => seriesCoeff
      ((c.lift γ (projIcc 0 1 zero_le_one s)).val :
        GradedCompletion (gradedPart ℂ (Fin m)))) 0 1 S := by
  -- near every time the lift is a constant left multiple of a local primitive
  have hloc : ∀ (t₀ : I) (a : ι), γ t₀ ∈ c.U a → ∀ᶠ t in nhds t₀, ∀ w,
      seriesCoeff ((c.lift γ t).val : GradedCompletion (gradedPart ℂ (Fin m))) w =
        ∑ i ∈ Finset.range (w.length + 1),
          seriesCoeff (((c.lift γ t₀).val * (c.g a (γ t₀))⁻¹ : (GradedCompletion
            (gradedPart ℂ (Fin m)))ˣ) : GradedCompletion (gradedPart ℂ (Fin m))) (w.take i) *
          seriesCoeff (c.g a (γ t) : GradedCompletion (gradedPart ℂ (Fin m))) (w.drop i) := by
    intro t₀ a ha
    filter_upwards [c.eventually_lift_val_eq γ t₀ a ha] with t ht w
    rw [ht, Units.val_mul, seriesCoeff_mul]
    rfl
  refine ⟨?_, fun w => ?_, fun s hs w => ?_⟩
  · funext w
    simp only [projIcc_left]
    rw [show (c.lift γ (⟨0, left_mem_Icc.2 zero_le_one⟩ : I)).val = 1 from c.lift_zero_val γ,
      Units.val_one, seriesCoeff_one]
  · have h : Continuous fun t : I =>
        seriesCoeff ((c.lift γ t).val : GradedCompletion (gradedPart ℂ (Fin m))) w := by
      refine continuous_iff_continuousAt.2 fun t₀ => ?_
      obtain ⟨a, ha⟩ := c.exists_mem_U (γ t₀)
      have h1 : ContinuousAt (fun t : I => ∑ i ∈ Finset.range (w.length + 1),
          seriesCoeff (((c.lift γ t₀).val * (c.g a (γ t₀))⁻¹ : (GradedCompletion
            (gradedPart ℂ (Fin m)))ˣ) : GradedCompletion (gradedPart ℂ (Fin m))) (w.take i) *
          seriesCoeff (c.g a (γ t) : GradedCompletion (gradedPart ℂ (Fin m))) (w.drop i)) t₀ :=
        tendsto_finsetSum _ fun i _ => (hcont a t₀ ha (w.drop i)).const_mul _
      exact h1.congr ((hloc t₀ a ha).mono fun t ht => (ht w).symm)
    exact (h.comp continuous_projIcc).continuousOn
  · obtain ⟨a, ha⟩ := c.exists_mem_U (γ (projIcc 0 1 zero_le_one s))
    have hev := (continuous_projIcc (a := (0 : ℝ)) (b := 1)
      (h := zero_le_one)).continuousAt.eventually (hloc (projIcc 0 1 zero_le_one s) a ha)
    have hs' := hev.self_of_nhds
    have h1 : HasDerivAt (fun s' : ℝ => ∑ i ∈ Finset.range (w.length + 1),
        seriesCoeff (((c.lift γ (projIcc 0 1 zero_le_one s)).val *
          (c.g a (γ (projIcc 0 1 zero_le_one s)))⁻¹ : (GradedCompletion
            (gradedPart ℂ (Fin m)))ˣ) : GradedCompletion (gradedPart ℂ (Fin m))) (w.take i) *
        seriesCoeff (c.g a (γ (projIcc 0 1 zero_le_one s')) :
          GradedCompletion (gradedPart ℂ (Fin m))) (w.drop i))
        (∑ i ∈ Finset.range (w.length + 1),
          seriesCoeff (((c.lift γ (projIcc 0 1 zero_le_one s)).val *
            (c.g a (γ (projIcc 0 1 zero_le_one s)))⁻¹ : (GradedCompletion
              (gradedPart ℂ (Fin m)))ˣ) : GradedCompletion (gradedPart ℂ (Fin m))) (w.take i) *
          wordMul (seriesCoeff (c.g a (γ (projIcc 0 1 zero_le_one s)) :
            GradedCompletion (gradedPart ℂ (Fin m)))) (ϑ s) (w.drop i)) s :=
      HasDerivAt.fun_sum fun i _ => (hderiv s hs a ha (w.drop i)).const_mul _
    have h2 := h1.congr_of_eventuallyEq (hev.mono fun s' hs'' => hs'' w)
    -- associativity, through the series
    have e : (c.lift γ (projIcc 0 1 zero_le_one s)).val =
        (c.lift γ (projIcc 0 1 zero_le_one s)).val *
          (c.g a (γ (projIcc 0 1 zero_le_one s)))⁻¹ * c.g a (γ (projIcc 0 1 zero_le_one s)) := by
      rw [inv_mul_cancel_right]
    have e2 : wordMul (seriesCoeff ((c.lift γ (projIcc 0 1 zero_le_one s)).val :
        GradedCompletion (gradedPart ℂ (Fin m)))) (ϑ s) =
        wordMul (seriesCoeff (((c.lift γ (projIcc 0 1 zero_le_one s)).val *
          (c.g a (γ (projIcc 0 1 zero_le_one s)))⁻¹ : (GradedCompletion
            (gradedPart ℂ (Fin m)))ˣ) : GradedCompletion (gradedPart ℂ (Fin m))))
          (wordMul (seriesCoeff (c.g a (γ (projIcc 0 1 zero_le_one s)) :
            GradedCompletion (gradedPart ℂ (Fin m)))) (ϑ s)) := by
      conv_lhs => rw [e, Units.val_mul, ← seriesCoeff_ofSeriesCoeff (ϑ s), ← seriesCoeff_mul,
        mul_assoc, seriesCoeff_mul, seriesCoeff_mul, seriesCoeff_ofSeriesCoeff]
    rw [e2]
    exact h2

/-- Along a straight segment in a horizontal plane, a primitive of the planar connection of a
face, read in that plane, has the derivative `g * ϑ`, where `ϑ` is the planar connection along
the segment. -/
theorem hasDerivAt_planeLevel_segPoint_of_isPrimitiveOn {p : Fin m → ℝ}
    {r : Fin m → List (Fin m) → ℂ} {G : List (Fin m) → ℂ × ℝ → ℂ} {B : Set ℂ} {h₀ : ℝ}
    (hB : IsOpen B) (hG : IsPrimitiveOn (faceForm p r) (fun w z => G w (z, h₀)) B)
    {x y : ℝ × ℝ × ℝ} (hx : x.2.2 = h₀) (hy : y.2.2 = h₀) {s : ℝ}
    (hs : planePhase 0 (segPoint x y s) ∈ B) (v : List (Fin m)) :
    HasDerivAt (fun s' : ℝ => G v (planeLevel (segPoint x y s')))
      (wordMul (fun u => G u (planeLevel (segPoint x y s))) (faceRate p r x y s) v) s := by
  have hpl : ∀ s' : ℝ, planeLevel (segPoint x y s') = (planePhase 0 (segPoint x y s'), h₀) := by
    intro s'
    refine Prod.ext rfl ?_
    change (1 - s') * x.2.2 + s' * y.2.2 = h₀
    rw [hx, hy]
    ring
  have hz : HasDerivAt (fun s' : ℝ => planePhase 0 (segPoint x y s'))
      (planePhase 0 y - planePhase 0 x) s := by
    have h1 : HasDerivAt (fun s' : ℝ => (s' : ℂ)) 1 s := by
      simpa using (hasDerivAt_id s).ofReal_comp
    have h2 := (((hasDerivAt_const s (1 : ℂ)).sub h1).mul_const (planePhase 0 x)).add
      (h1.mul_const (planePhase 0 y))
    exact (h2.congr_deriv (by ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s' => planePhase_segPoint 0 x y s')
  have hD := (hG.hasFDerivAt v (hB.mem_nhds hs)).comp_hasDerivAt s hz
  have e : wordMul (fun u => G u (planeLevel (segPoint x y s))) (faceRate p r x y s) v =
      (∑ i ∈ Finset.range (v.length + 1), G (v.take i) (planePhase 0 (segPoint x y s), h₀) •
        faceForm p r (v.drop i) (planePhase 0 (segPoint x y s)))
        (planePhase 0 y - planePhase 0 x) := by
    rw [wordMul, _root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hpl, faceRate_eq_faceForm, smul_apply, smul_eq_mul]
  rw [e]
  exact hD.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s' => congrArg (G v) (hpl s'))

namespace StringPicture

variable {M : StringPicture m} {Θ : Fin M.c → ℝ → List (Fin m) → ℂ} {T : TangleB m 0}
  {p : Fin m → ℝ} {ι : Type*}
  {c : Topology.LocalPrimitives ι ↥T.complement (GradedCompletion (gradedPart ℂ (Fin m)))ˣ}

/-- Along a straight segment in the complement of a string link, the coefficients of the
holonomy of a system of local primitives given by charts are the end value of a transport of
the family `ϑ`, off the set `S` of parameters, as soon as every chart has the derivative `G * ϑ`
along the segment at the parameters of `(0, 1)` outside `S`. -/
theorem exists_isWordTransport_segPath
    (hc : ∀ a, ∃ G B J, IsOpen B ∧ M.IsChart Θ T.height p G B J ∧
      c.U a = {q : T.complement | planeLevel q ∈ B ×ˢ J} ∧ ∀ (q : T.complement) (w : List (Fin m)),
        wordCoeff ℂ w (c.g a q : GradedCompletion (gradedPart ℂ (Fin m))) = G w (planeLevel q))
    (x y : ℝ × ℝ × ℝ) (h : ∀ t : I, segPoint x y t ∈ T.complement)
    {ϑ : ℝ → List (Fin m) → ℂ} {S : Set ℝ}
    (hderiv : ∀ s ∈ Ioo (0 : ℝ) 1 \ S, ∀ G B J, IsOpen B → M.IsChart Θ T.height p G B J →
      planeLevel (segPoint x y s) ∈ B ×ˢ J → ∀ v,
        HasDerivAt (fun s' : ℝ => G v (planeLevel (segPoint x y s')))
          (wordMul (fun u => G u (planeLevel (segPoint x y s))) (ϑ s) v) s) :
    ∃ Γ, IsWordTransport ϑ Γ 0 1 S ∧ ∀ w, Γ 1 w =
      wordCoeff ℂ w (c.hol (segPath x y h) : GradedCompletion (gradedPart ℂ (Fin m))) := by
  refine ⟨_, isWordTransport_lift c (segPath x y h) (ϑ := ϑ) (S := S) ?_ ?_, fun w => ?_⟩
  · intro a t₀ ha v
    obtain ⟨G, B, J, -, hG, hU, hg⟩ := hc a
    have hf : Continuous fun t : I => planeLevel (segPath x y h t : ℝ × ℝ × ℝ) :=
      continuous_planeLevel.comp (continuous_subtype_val.comp (segPath x y h).continuous)
    have hopen : IsOpen ((fun t : I => planeLevel (segPath x y h t : ℝ × ℝ × ℝ)) ⁻¹' B ×ˢ J) := by
      have e : (fun t : I => planeLevel (segPath x y h t : ℝ × ℝ × ℝ)) ⁻¹' B ×ˢ J =
          segPath x y h ⁻¹' c.U a := by
        rw [hU]
        rfl
      rw [e]
      exact (c.isOpen_U a).preimage (segPath x y h).continuous
    have hmem : t₀ ∈ (fun t : I => planeLevel (segPath x y h t : ℝ × ℝ × ℝ)) ⁻¹' B ×ˢ J := by
      rw [hU] at ha
      exact ha
    have hcomp := ((hG.continuousOn v).comp hf.continuousOn (mapsTo_preimage _ _)).continuousAt
      (hopen.mem_nhds hmem)
    exact hcomp.congr (Filter.Eventually.of_forall fun t => (hg _ v).symm)
  · intro s hs a ha v
    obtain ⟨G, B, J, hB, hG, hU, hg⟩ := hc a
    have hsI : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs.1
    have hval : ∀ s' ∈ Icc (0 : ℝ) 1,
        (segPath x y h (projIcc 0 1 zero_le_one s') : ℝ × ℝ × ℝ) = segPoint x y s' := by
      intro s' hs'
      rw [projIcc_of_mem zero_le_one hs']
      rfl
    have hmem : planeLevel (segPoint x y s) ∈ B ×ˢ J := by
      rw [hU] at ha
      rw [← hval s hsI]
      exact ha
    have e : seriesCoeff (c.g a (segPath x y h (projIcc 0 1 zero_le_one s)) :
        GradedCompletion (gradedPart ℂ (Fin m))) =
        fun u => G u (planeLevel (segPoint x y s)) := by
      funext u
      rw [← hval s hsI]
      exact hg _ u
    rw [e]
    refine (hderiv s hs G B J hB hG hmem v).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hs.1.1 hs.1.2] with s' hs'
    rw [← hval s' hs']
    exact hg _ v
  · simp only [projIcc_right]
    rfl

/-- A system of local primitives on the complement of a string link, each of whose local
primitives is given in coefficients by a chart of the connection of the family `Θ` on an open
set of positions, is a holonomy system of `Θ`. -/
theorem isHolonomy_of_isChart
    (c : Topology.LocalPrimitives ι ↥T.complement (GradedCompletion (gradedPart ℂ (Fin m)))ˣ)
    (hc : ∀ a, ∃ G B J, IsOpen B ∧ M.IsChart Θ T.height p G B J ∧
      c.U a = {q : T.complement | planeLevel q ∈ B ×ˢ J} ∧ ∀ (q : T.complement) (w : List (Fin m)),
        wordCoeff ℂ w (c.g a q : GradedCompletion (gradedPart ℂ (Fin m))) = G w (planeLevel q)) :
    M.IsHolonomy T p Θ c where
  component_zero a x _ := by
    obtain ⟨G, B, J, -, hG, -, hg⟩ := hc a
    rw [component_zero_eq_one_iff]
    exact (hg x []).trans (hG.nil _)
  top x y h hx hy := by
    refine exists_isWordTransport_segPath hc x y h fun s _ G B J hB hG hmem v => ?_
    have hJ : T.height ∈ J := by
      have h2 := hmem.2
      rwa [planeLevel_snd, show (segPoint x y s).2.2 = (1 - s) * x.2.2 + s * y.2.2 from rfl, hx,
        hy, show (1 - s) * T.height + s * T.height = T.height by ring] at h2
    exact hasDerivAt_planeLevel_segPoint_of_isPrimitiveOn hB (hG.top hJ) hx hy hmem.1 v
  bottom x y h hx hy := by
    refine exists_isWordTransport_segPath hc x y h fun s _ G B J hB hG hmem v => ?_
    have hJ : (0 : ℝ) ∈ J := by
      have h2 := hmem.2
      rwa [planeLevel_snd, show (segPoint x y s).2.2 = (1 - s) * x.2.2 + s * y.2.2 from rfl, hx,
        hy, show (1 - s) * (0 : ℝ) + s * 0 = 0 by ring] at h2
    exact hasDerivAt_planeLevel_segPoint_of_isPrimitiveOn hB (hG.bottom hJ) hx hy hmem.1 v
  front := by
    have hT := T.height_pos
    have hpl : ∀ s' : ℝ, planeLevel (segPoint (T.width / 2, -1, T.height) (T.width / 2, -1, 0) s') =
        (((T.width / 2 : ℝ) : ℂ) - Complex.I, T.height * (1 - s')) := by
      intro s'
      refine Prod.ext ?_ ?_
      · rw [planeLevel_fst, planePhase_segPoint]
        simp only [planePhase]
        push_cast
        ring
      · change (1 - s') * T.height + s' * 0 = T.height * (1 - s')
        ring
    have hfin : ((fun s : ℝ => T.height * (1 - s)) ⁻¹' ⋃ f, {M.lo f, M.hi f}).Finite := by
      refine Set.Finite.preimage (fun s _ s' _ hss' => ?_)
        (Set.finite_iUnion fun f => Set.toFinite _)
      have := mul_left_cancel₀ hT.ne' hss'
      linarith
    obtain ⟨Γ, hΓ, hΓ1⟩ := exists_isWordTransport_segPath hc (T.width / 2, -1, T.height)
      (T.width / 2, -1, 0) (fun t => (T.frontEdge t).2)
      (ϑ := M.frontRate Θ T.width T.height)
      (S := (fun s : ℝ => T.height * (1 - s)) ⁻¹' ⋃ f, {M.lo f, M.hi f})
      (fun s hs G B J _ hG hmem v => by
        rw [hpl] at hmem
        have hI : T.height * (1 - s) ∈ Ioo 0 T.height :=
          ⟨mul_pos hT (by linarith [hs.1.2]), by nlinarith [hs.1.1]⟩
        have hreg : ∀ f, T.height * (1 - s) ≠ M.lo f ∧ T.height * (1 - s) ≠ M.hi f := by
          intro f
          have hsS := hs.2
          simp only [mem_preimage, mem_iUnion, mem_insert_iff, mem_singleton_iff, not_exists,
            not_or] at hsS
          exact hsS f
        have hcurve : HasDerivAt (fun s' : ℝ =>
            ((((T.width / 2 : ℝ) : ℂ) - Complex.I, T.height * (1 - s')) : ℂ × ℝ))
            ((0, -T.height) : ℂ × ℝ) s :=
          (hasDerivAt_const s _).prodMk
            ((((hasDerivAt_id s).const_sub 1).const_mul T.height).congr_deriv (by ring))
        have hD := (hG.hasFDerivAt v _ hmem hI hreg).comp_hasDerivAt s hcurve
        have e : wordMul (fun u => G u (planeLevel (segPoint (T.width / 2, -1, T.height)
            (T.width / 2, -1, 0) s))) (M.frontRate Θ T.width T.height s) v =
            (∑ i ∈ Finset.range (v.length + 1),
              G (v.take i) (((T.width / 2 : ℝ) : ℂ) - Complex.I, T.height * (1 - s)) •
                M.connection Θ (v.drop i)
                  (((T.width / 2 : ℝ) : ℂ) - Complex.I, T.height * (1 - s)))
              ((0, -T.height) : ℂ × ℝ) := by
          rw [wordMul, _root_.sum_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hpl, smul_apply, smul_eq_mul]
          rfl
        rw [e]
        exact hD.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s' => congrArg (G v) (hpl s')))
    exact ⟨Γ, _, hfin.countable, hΓ, hΓ1⟩

end StringPicture

end Milnor

end Kontsevich

end
