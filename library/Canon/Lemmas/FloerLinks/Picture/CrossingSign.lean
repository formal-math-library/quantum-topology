/-
The sign of a crossing of a drawn diagram, read on the link.
-/
import Canon.Lemmas.FloerLinks.Picture.Existence
import Canon.Lemmas.FoamCategories.Lasagna.DrawingCode.Match

/-!
# The sign of a crossing on the link

A diagram drawn on a link is carried by a chart that is isotopic to the identity.  So at a
crossing the directions of the two segments form a positive basis exactly when the velocities of
the two branches of the projection do: both are compared with a tight polygon of the link, whose
edges at a crossing are close to the velocities.

## Main results

* `FloerLinks.Picture.det2_pos_iff_planeDet`: the statement.
-/

open Set Filter Topology GlFoam FoamCat FoamCat.DrawingCode

open Diagram (planeDet)

open scoped Manifold

noncomputable section

namespace FloerLinks.Picture

/-- The plane. -/
private abbrev E₂ : Type := EuclideanSpace ℝ (Fin 2)

/-- Vectors close to a frame form a frame of its orientation. -/
theorem planeDet_pos_iff_of_near {A B a b : E₂} {μ ε : ℝ} (hμ : ε < μ)
    (hA : ‖a - A‖ ≤ ε) (hB : ‖b - B‖ ≤ ε)
    (hframe : ∀ σ τ : ℝ, μ * (|σ| + |τ|) ≤ ‖σ • A + τ • B‖) :
    planeDet a b ≠ 0 ∧ (0 < planeDet a b ↔ 0 < planeDet A B) := by
  let U : ℝ → E₂ := fun s => (1 - s) • A + s • a
  let V : ℝ → E₂ := fun s => (1 - s) • B + s • b
  have hnear : ∀ s ∈ Icc (0 : ℝ) 1, ∀ σ τ : ℝ, σ • U s + τ • V s = 0 → σ = 0 ∧ τ = 0 := by
    intro s hs σ τ h
    have e : σ • A + τ • B = (-(s * σ)) • (a - A) + (-(s * τ)) • (b - B) := by
      rw [← sub_eq_zero]
      refine Eq.trans ?_ h
      simp only [U, V]
      module
    have h1 : ‖σ • A + τ • B‖ ≤ (|σ| + |τ|) * ε := by
      rw [e, add_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
        rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1]
      · exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg σ) hs.2) hA (norm_nonneg _)
          (abs_nonneg σ)
      · exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg τ) hs.2) hB (norm_nonneg _)
          (abs_nonneg τ)
    have h2 := hframe σ τ
    have h3 : |σ| + |τ| ≤ 0 := by nlinarith [abs_nonneg σ, abs_nonneg τ]
    exact ⟨abs_eq_zero.1 (le_antisymm (by linarith [abs_nonneg τ]) (abs_nonneg σ)),
      abs_eq_zero.1 (le_antisymm (by linarith [abs_nonneg σ]) (abs_nonneg τ))⟩
  have hne : ∀ s ∈ Icc (0 : ℝ) 1, planeDet (U s) (V s) ≠ 0 := by
    intro s hs h0
    have hk := hnear s hs
    simp only [planeDet] at h0
    have hrow : ∀ j : Fin 2, V s j = 0 ∧ U s j = 0 := by
      intro j
      have := hk (V s j) (-(U s j)) (by
        ext l
        fin_cases j <;> fin_cases l <;> simp <;> linarith)
      exact ⟨this.1, neg_eq_zero.1 this.2⟩
    have := hk 1 0 (by ext l; fin_cases l <;> simp [(hrow _).2])
    exact one_ne_zero this.1
  have hcont : ContinuousOn (fun s => planeDet (U s) (V s)) (Icc 0 1) := by
    simp only [planeDet, U, V]
    exact Continuous.continuousOn (by fun_prop)
  have e0 : planeDet (U 0) (V 0) = planeDet A B := by simp [U, V]
  have e1 : planeDet (U 1) (V 1) = planeDet a b := by simp [U, V]
  refine ⟨e1 ▸ hne 1 (right_mem_Icc.2 zero_le_one), ?_⟩
  rw [← e0, ← e1]
  constructor <;> intro hp <;> by_contra hn <;> rw [not_lt] at hn
  · obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc zero_le_one hcont ⟨hn, hp.le⟩
    exact hne s hs hs0
  · obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' zero_le_one hcont ⟨hn, hp.le⟩
    exact hne s hs hs0

/-- The determinant of the shadows. -/
theorem det2_toPlane (a b : E₂) : det2 (toPlane a) (toPlane b) = planeDet a b := rfl

variable {n : ℕ} {D : DrawnDiagram} {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {comp : Fin D.numEdges → Fin n} {u : Fin D.numEdges → ℝ → ℝ}

/-- Points of two continuous motions along the link over one crossing segment agree at the
crossing if they agree in the shadow. -/
theorem eq_of_planeProj_eq (H : IsTracing D L h comp u) {e : Fin D.numEdges} {i : Fin n}
    {f : ℝ → ℝ} (hf : Continuous f)
    (hproj : ∀ s ∈ Icc (0 : ℝ) 1, planeProj (L i (f s)) = planeProj (L (comp e) (u e s)))
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hd : IsDouble L (L (comp e) (u e s))) :
    L i (f s) = L (comp e) (u e s) := by
  have hone : ∀ t ∈ Icc (0 : ℝ) 1, IsDouble L (L (comp e) (u e t)) → t = s := by
    intro t ht htd
    obtain ⟨c, hc, -, hcp⟩ := H.exists_crossing_of_isDouble ht htd
    obtain ⟨c', hc', -, hcp'⟩ := H.exists_crossing_of_isDouble (Ioo_subset_Icc_self hs) hd
    have hcc : c = c' := by
      rcases hc with e₁ | e₁ <;> rcases hc' with e₂ | e₂
      · exact Sum.inl_injective (D.crossing_injective (a₁ := .inl c) (a₂ := .inl c')
          (e₁.trans e₂.symm))
      · exact absurd (D.crossing_injective (a₁ := .inl c) (a₂ := .inr c') (e₁.trans e₂.symm))
          (by simp)
      · exact absurd (D.crossing_injective (a₁ := .inr c) (a₂ := .inl c') (e₁.trans e₂.symm))
          (by simp)
      · exact Sum.inr_injective (D.crossing_injective (a₁ := .inr c) (a₂ := .inr c')
          (e₁.trans e₂.symm))
    exact AffineMap.lineMap_injective ℝ (D.tail_ne_head e)
      (Placement.crossPoint_unique (hcc ▸ hcp) hcp')
  have hoff : ∀ᶠ t in 𝓝[≠] s, L i (f t) = L (comp e) (u e t) := by
    filter_upwards [nhdsWithin_le_nhds (Icc_mem_nhds hs.1 hs.2), self_mem_nhdsWithin] with t ht hts
    by_contra hne
    exact hts (hone t ht ⟨mem_iUnion.2 ⟨_, _, rfl⟩, _, mem_iUnion.2 ⟨_, _, rfl⟩, hne, hproj t ht⟩)
  have h1 : Tendsto (fun t => L i (f t)) (𝓝[≠] s) (𝓝 (L i (f s))) :=
    ((L.contDiff i).continuous.comp hf).continuousWithinAt
  have h2 : Tendsto (fun t => L (comp e) (u e t)) (𝓝[≠] s) (𝓝 (L (comp e) (u e s))) :=
    ((L.contDiff _).continuous.continuousAt.comp ((H.continuousOn e).continuousAt
      (Icc_mem_nhds hs.1 hs.2))).tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique (h1.congr' hoff) h2

/-- **The sign of a crossing on the link.**  The directions of the two segments at a crossing form
a positive basis exactly when the velocities of the two branches of the projection do. -/
theorem det2_pos_iff_planeDet (H : IsTracing D L h comp u) {P : Diagram.PlaneDiagram n}
    (hP : P.IsProjectionOf L) (c : Fin D.numCrossings) (l : Bool) :
    0 < det2 (D.head (D.strand (c, l)) - D.tail (D.strand (c, l)))
        (D.head (D.strand (c, !l)) - D.tail (D.strand (c, !l))) ↔
      0 < planeDet
        (deriv (P (comp (D.strand (c, l)))) (u (D.strand (c, l)) (H.crossParam (c, l))))
        (deriv (P (comp (D.strand (c, !l)))) (u (D.strand (c, !l)) (H.crossParam (c, !l)))) := by
  obtain ⟨c₀, m, M, δ, ε, ρ, b, N₀, -, hT⟩ := exists_shift_forall_isTight hP
  have T := hT N₀ le_rfl
  obtain ⟨ψ, hψ⟩ := T.exists_chart
  have hdraws := T.draws hP (τ := fun _ t => t + c₀) (fun _ => by fun_prop)
    (fun _ => fun a b hab => by simpa using hab) (fun _ t => by ring) ψ hψ
  obtain ⟨comp', u', H'⟩ := exists_isTracing hdraws
  set v := tightVertices (fun i t => L i (t + c₀)) N₀
  set E := fun e => IsDrawable.edgeAt (fun _ : Fin n => N₀) e
  obtain ⟨φ, σ, hφ, -, hσ⟩ := Placement.exists_renumbering H.draws hdraws
  obtain ⟨p, hp, -⟩ := Placement.exists_crossPoint c
  -- each branch is an edge of the polygon, near whose velocity its direction is
  have key : ∀ b : Bool, ∃ (i : Fin n) (θ : ℝ) (e : Σ _j : Fin n, Fin (N₀ + 1)),
      L i θ = H.strandPoint (c, b) ∧
      deriv (P (comp (D.strand (c, b)))) (u (D.strand (c, b)) (H.crossParam (c, b))) =
        deriv (shadowCurves (fun i t => L i (t + c₀)) i) (θ - c₀) ∧
      ‖edgeVector v e - step N₀ • deriv (shadowCurves (fun i t => L i (t + c₀)) i) (θ - c₀)‖ ≤
        ε * step N₀ ∧
      CarriesLine (φ.toFun 1) p (D.head (D.strand (c, b)) - D.tail (D.strand (c, b)))
        (toPlane (edgeVector v e)) := by
    intro b
    obtain ⟨e', s', hs', he'⟩ := H'.cover (comp (D.strand (c, b)))
      (u (D.strand (c, b)) (H.crossParam (c, b)))
    have hd : IsDouble L (L (comp' e') (u' e' s')) := he' ▸ H.isDouble_strandPoint (c, b)
    obtain ⟨c', -, hs'', -⟩ := H'.exists_crossing_of_isDouble hs' hd
    have hline : ∀ s ∈ Icc (0 : ℝ) 1,
        AffineMap.lineMap (T.isDrawable.drawing.tail e') (T.isDrawable.drawing.head e') s =
          toPlane (polygonShadows v (E e').1 (angleOf (E e', s))) := fun s hs => by
      rw [← polygonShadow_polygonPoint (E e') hs, shadow_polygonPoint]
      rfl
    have hsame : L (E e').1 (angleOf (E e', s') + c₀) = L (comp' e') (u' e' s') :=
      eq_of_planeProj_eq H' (f := fun s => angleOf (E e', s) + c₀)
        (by simp only [angleOf_eq]; fun_prop) (fun s hs => by
          rw [H'.proj e' s hs, hline s hs, hψ]; rfl) hs'' hd
    have hdir : T.isDrawable.drawing.head e' - T.isDrawable.drawing.tail e' =
        toPlane (edgeVector v (E e')) := by
      rw [edgeVector, map_sub, ← shadowStart_eq, ← shadowStart_next_eq]
      rfl
    refine ⟨(E e').1, angleOf (E e', s') + c₀, E e', hsame.trans he'.symm, ?_, ?_, ?_⟩
    · obtain ⟨hi, z, hz⟩ := L.injective (he'.trans hsame.symm)
      rw [hi, show shadowCurves (fun i t => L i (t + c₀)) (E e').1 =
        fun t => P (E e').1 (t + c₀) from funext fun t => (hP.1 _ _).symm, deriv_comp_add_const,
        sub_add_cancel, show u (D.strand (c, b)) (H.crossParam (c, b)) =
          angleOf (E e', s') + c₀ + z * (2 * Real.pi) by linarith]
      have hper : (fun t => P (E e').1 (t + z * (2 * Real.pi))) = P (E e').1 :=
        funext fun t => (P.periodic' (E e').1).int_mul z t
      conv_rhs => rw [← hper, deriv_comp_add_const]
    · rw [add_sub_cancel_right]
      exact T.edgeVector_near (E e') hs'
    · have := carriesLine H H' hφ (H.crossParam_mem (c, b)) hs'' he'
      rw [hdir] at this
      rwa [show AffineMap.lineMap (D.tail (D.strand (c, b))) (D.head (D.strand (c, b)))
        (H.crossParam (c, b)) = p from h.injective (by
          rw [← H.proj _ _ (Ioo_subset_Icc_self (H.crossParam_mem (c, b)))]
          exact H.planeProj_strandPoint (c, b) hp)] at this
  obtain ⟨i, θ, e, hθ, hPi, hi, hl⟩ := key l
  obtain ⟨j, θ', e', hθ', hPj, hj, hl'⟩ := key (!l)
  rw [hPi, hPj]
  have hne : H.strandPoint (c, l) ≠ H.strandPoint (c, !l) :=
    fun h => absurd (congrArg Prod.snd (H.strandPoint_injective h)) (by simp)
  have hdouble : IsDoublePair (shadowCurves fun i t => L i (t + c₀)) i j (θ - c₀) (θ' - c₀) := by
    refine ⟨?_, fun hs => hne ?_⟩
    · have e1 := H.planeProj_strandPoint (c, l) hp
      have e2 := H.planeProj_strandPoint (c, !l) hp
      rw [← hθ] at e1
      rw [← hθ'] at e2
      have e3 := e1.trans e2.symm
      simp only [planeProj, Prod.mk.injEq] at e3
      simp only [shadowCurves, sub_add_cancel]
      ext a
      fin_cases a
      · simpa [Diagram.vertProj] using e3.1
      · simpa [Diagram.vertProj] using e3.2
    · obtain ⟨rfl, z, hz⟩ := hs
      rw [← hθ, ← hθ', show θ = θ' + z * (2 * Real.pi) by linarith]
      exact (L.periodic i).int_mul z θ'
  have hstep := step_pos N₀
  have hm : ε * step N₀ < m * step N₀ :=
    mul_lt_mul_of_pos_right (by linarith [T.eps_le, T.eps_pos]) hstep
  obtain ⟨hdet, hiff⟩ := planeDet_pos_iff_of_near hm hi hj fun σ τ => by
    have h1 := T.bounds.frame _ _ _ _ hdouble (σ * step N₀) (τ * step N₀)
    rw [mul_smul, mul_smul, abs_mul, abs_mul, abs_of_pos hstep] at h1
    linarith
  have hscale : ∀ A B : E₂, planeDet (step N₀ • A) (step N₀ • B) =
      step N₀ * step N₀ * planeDet A B := fun A B => by simp [planeDet]; ring
  rw [det2_pos_iff_of_isotopy φ (fun _ => rfl)
    (U := D.head (D.strand (c, l)) - D.tail (D.strand (c, l)))
    (V := D.head (D.strand (c, !l)) - D.tail (D.strand (c, !l))) ?_
    (det2_toPlane _ _ ▸ hdet) hl hl', det2_toPlane, hiff, hscale, mul_pos_iff_of_pos_left
      (mul_pos hstep hstep)]
  rcases D.strands c with ⟨-, hL, hR⟩ | ⟨-, hL, hR⟩ <;> cases l <;>
    simp only [Bool.not_false, Bool.not_true, DrawnDiagram.strand, cond_true, cond_false, hL, hR] <;>
    intro h0 <;> refine (D.crosses c).1 ?_ <;> simp only [det2] at h0 ⊢ <;> linarith

end FloerLinks.Picture
