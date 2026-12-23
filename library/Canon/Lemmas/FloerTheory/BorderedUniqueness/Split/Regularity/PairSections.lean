/-
Chart families along a glued triangle and the parts of their sections.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Regularity.PairCoefficients
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Regularity.Recentre
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Regularity.SectionMap
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Regularity.ThinData

/-!
# Chart families along glued triangles

A triangle of a piece in a chart family and the product of thin triangles, both smooth off the
vertices, have chart families of one small radius whose product is a chart family along the glued
triangle; there the further factor stays near the thin triangles.  The values of a section of the
product are the pairs of those of its parts.

## Main results

* `FloerTheory.BorderedUniqueness.IsTriangleBlock.exists_pairChart_glueTriangle`: the families.
* `FloerTheory.BorderedUniqueness.contMDiffWithinAt_of_gluePair_comp`: the factors are smooth.
* `FloerTheory.BorderedUniqueness.section_eq_zero_of_parts`: parts determine a section.
-/

open Set Metric Filter MeasureTheory SymmetricProductSpace HeegaardFloer FloerAnalysis
open FloerAnalysis.Punctured
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- Parts of small norm make a small vector. -/
theorem norm_le_of_parts {d m : ℕ} {w : Fin (d + m) → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h₁ : ‖leftVec w‖ ≤ r) (h₂ : ‖rightVec w‖ ≤ r) : ‖w‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg hr).2 (Fin.addCases (fun k => (norm_le_pi_norm (leftVec w) k).trans h₁)
    fun k => (norm_le_pi_norm (rightVec w) k).trans h₂)

/-- The first part is not longer. -/
theorem norm_leftVec_le {d m : ℕ} (w : Fin (d + m) → ℂ) : ‖leftVec w‖ ≤ ‖w‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _ => norm_le_pi_norm w _

/-- The last part is not longer. -/
theorem norm_rightVec_le {d m : ℕ} (w : Fin (d + m) → ℂ) : ‖rightVec w‖ ≤ ‖w‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun _ => norm_le_pi_norm w _

/-- A compact set has a distance from a closed set that it misses. -/
theorem exists_margin {X : Type*} [MetricSpace X] {K Z : Set X} (hK : IsCompact K) (hZ : IsClosed Z)
    (hd : Disjoint Z K) : ∃ δ > 0, ∀ z ∈ K, ∀ z', dist z' z < δ → z' ∉ Z := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hZ.isOpen_compl (disjoint_right.1 hd)
  exact ⟨δ, hδ, fun z hz z' h => hsub (mem_thickening_iff.2 ⟨z, hz, h⟩)⟩

/-- Near a map of the disc the graph over the strip stays in an open set around its graph. -/
theorem exists_graph_margin {X : Type*} [MetricSpace X] (g : C(closedBall (0 : ℂ) 1, X))
    {O : Set (ℂ × X)} (hO : IsOpen O) (hg : ∀ z : closedBall (0 : ℂ) 1, ((z : ℂ), g z) ∈ O) :
    ∃ δ > 0, ∀ q ∈ triangleStrip, ∀ z, dist z (stripForm g q) < δ → (trianglePoint q, z) ∈ O := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_range (continuous_subtype_val.prodMk
    g.continuous)).exists_thickening_subset_open hO (range_subset_iff.2 hg)
  refine ⟨δ, hδ, fun q hq z hz => hsub (mem_thickening_iff.2 ⟨_,
    ⟨⟨trianglePoint q, (trianglePoint_mem hq).1⟩, rfl⟩, ?_⟩)⟩
  have hval : stripForm g q = g ⟨trianglePoint q, (trianglePoint_mem hq).1⟩ :=
    StripDisc.diskExtension_apply (trianglePoint_mem hq).1
  rw [hval] at hz
  rw [Prod.dist_eq, dist_self, max_lt_iff]
  exact ⟨hδ, hz⟩

/-- The torus of circles is compact. -/
theorem isCompact_torus_range {X : Type*} [TopologicalSpace X] {n : ℕ} {f : Fin n → Circle → X}
    (hf : ∀ j, Continuous (f j)) : IsCompact (torus (range ∘ f)) := by
  refine (show torus (range ∘ f) = SymmetricProductSpace.mk '' Set.pi univ (range ∘ f) from ?_) ▸
    (isCompact_univ_pi fun j => isCompact_range (hf j)).image SymmetricProductSpace.mk.continuous
  ext z
  exact ⟨fun ⟨q, hq, e⟩ => ⟨q, fun j _ => hq j, e⟩,
    fun ⟨q, hq, e⟩ => ⟨q, fun j => hq j trivial, e⟩⟩

section Parts

variable {d m : ℕ} {C : Finset ℝ} {hC : IsSpaced C} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- An element of `L^p` is zero when its parts are. -/
theorem Lp_eq_zero_of_parts (f : Lp (Fin (d + m) → ℂ) p (puncturedMeasure C))
    (h₁ : (leftCLM d m).compLpL p (puncturedMeasure C) f = 0)
    (h₂ : (rightCLM d m).compLpL p (puncturedMeasure C) f = 0) : f = 0 := by
  refine Lp.ext ?_
  filter_upwards [(leftCLM d m).coeFn_compLpL f, (rightCLM d m).coeFn_compLpL f,
    Lp.coeFn_zero (Fin (d + m) → ℂ) p (puncturedMeasure C),
    Lp.coeFn_zero (Fin d → ℂ) p (puncturedMeasure C),
    Lp.coeFn_zero (Fin m → ℂ) p (puncturedMeasure C)] with x e₁ e₂ z z₁ z₂
  rw [h₁] at e₁
  rw [h₂] at e₂
  rw [z]
  exact eq_of_parts (e₁.symm.trans z₁) (e₂.symm.trans z₂)

/-- A section is zero when its parts are. -/
theorem section_eq_zero_of_parts {P₁ : PuncturedSections (d + m) hC p →L[ℝ]
      PuncturedSections d hC p}
    {P₂ : PuncturedSections (d + m) hC p →L[ℝ] PuncturedSections m hC p}
    (hR : ∀ η, ⇑(P₁ η : Lp (TR.Jet d) p (puncturedMeasure C)) =ᵐ[puncturedMeasure C]
      fun x => Stab.jetLift (leftCLM d m) ((η : Lp (TR.Jet (d + m)) p (puncturedMeasure C)) x))
    (hL : ∀ η, ⇑(P₂ η : Lp (TR.Jet m) p (puncturedMeasure C)) =ᵐ[puncturedMeasure C]
      fun x => Stab.jetLift (rightCLM d m) ((η : Lp (TR.Jet (d + m)) p (puncturedMeasure C)) x))
    {η : PuncturedSections (d + m) hC p} (h₁ : P₁ η = 0) (h₂ : P₂ η = 0) : η = 0 := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [hR η, hL η, Lp.coeFn_zero (TR.Jet (d + m)) p (puncturedMeasure C),
    Lp.coeFn_zero (TR.Jet d) p (puncturedMeasure C),
    Lp.coeFn_zero (TR.Jet m) p (puncturedMeasure C)] with x e₁ e₂ z z₁ z₂
  rw [h₁, ZeroMemClass.coe_zero, z₁] at e₁
  rw [h₂, ZeroMemClass.coe_zero, z₂] at e₂
  rw [ZeroMemClass.coe_zero, z]
  exact Prod.ext (eq_of_parts (congrArg Prod.fst e₁).symm (congrArg Prod.fst e₂).symm)
    (Prod.ext (eq_of_parts (congrArg (fun j => j.2.1) e₁).symm (congrArg (fun j => j.2.1) e₂).symm)
      (eq_of_parts (congrArg (fun j => j.2.2) e₁).symm (congrArg (fun j => j.2.2) e₂).symm))

end Parts

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {d m : ℕ} {e : OpenPartialHomeomorph S S'} {U : Set S'}

/-- The factors of a map into the block that is smooth within a set are smooth within it. -/
theorem contMDiffWithinAt_of_gluePair_comp
    (he : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e e.source) (hes : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω e.symm e.target)
    (hU : IsOpen U) (hd : Disjoint e.target U)
    {f : ℂ → SymmetricProductSpace S d × SymmetricProductSpace S' m}
    (hf : ∀ y, f y ∈ blockPairs e U)
    {s : Set ℂ} {z : ℂ}
    (h : ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + m) → ℂ) ∞ (fun y => gluePair e (f y)) s z) :
    ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (fun y => (f y).1) s z ∧
      ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ (fun y => (f y).2) s z := by
  set P := pairHomeo (d := d) (m := m) e hU hd
  have hsrc : ∀ y, f y ∈ P.source := fun y => (mem_pairHomeo_source e hU hd).1.2 (hf y)
  have hval : ∀ y, P.symm (gluePair e (f y)) = f y := fun y => P.left_inv (hsrc y)
  have hs := ((contMDiffOn_pairHomeo_symm e hU hd he hes).contMDiffAt
    (P.open_target.mem_nhds (P.map_source (hsrc z)))).comp_contMDiffWithinAt z
      (show ContMDiffWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + m) → ℂ) ∞ (fun y => gluePair e (f y)) s z
        from h)
  have hs' : ContMDiffWithinAt 𝓘(ℝ, ℂ) ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, Fin m → ℂ)) ∞ f s z :=
    hs.congr (fun y _ => (hval y).symm) (hval z).symm
  exact ⟨contMDiffAt_fst.comp_contMDiffWithinAt z hs', contMDiffAt_snd.comp_contMDiffWithinAt z hs'⟩

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [ChartedSpace ℂ S'] [RiemannSurface S']
  [Nonempty S'] in
/-- The value on the strip of a glued triangle. -/
theorem stripForm_glueTriangle {Ψ : Fin m → C(closedBall (0 : ℂ) 1, S')}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hs : ∀ z, ∀ r ∈ points (u z), r ∈ e.source) (q : ℝ × ℝ) :
    stripForm (glueTriangle e Ψ u) q = gluePair e (stripForm u q, stripForm (thinPart Ψ) q) := by
  simp only [stripForm, diskExtension]
  split_ifs <;> exact glueTriangle_apply hs _

variable [CompactSpace S] [CompactSpace S'] {a b c : Fin d → Circle → S} {k' : ℕ} {wR : Fin k' → S}
  {A B C : Fin (d + m) → Circle → S'} {k : ℕ} {w : Fin k → S'}
  {α β γ : Fin m → Circle → S'} {xL yL vL : Fin m → S'}
  {Ψ : Fin m → C(closedBall (0 : ℂ) 1, S')}
  {KR : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {J : ℂ → ∀ x : SymmetricProductSpace S' (d + m),
      TangentSpace 𝓘(ℝ, Fin (d + m) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + m) → ℂ) x}
  {xR yR vR : SymmetricProductSpace S d}
  {uR : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

/-- **Chart families along a glued triangle.**  A chart family that reads the triangle of the
piece inside its radius and one along the thin triangles give families of one radius whose product
is a chart family along the glued triangle reading it small, with the further factor near enough to
the thin triangles that the structures are the product there. -/
theorem IsTriangleBlock.exists_pairChart_glueTriangle
    (h : IsTriangleBlock e U a b c wR A B C w α β γ xL yL vL Ψ KR J)
    (hW : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) xR yR vR uR)
    (hs : ∀ z, ∀ r ∈ points (uR z), r ∈ e.source)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension uR) puncturedTriangle)
    (hsmL : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin m → ℂ) ∞ (diskExtension (thinPart Ψ)) puncturedTriangle)
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
    {Θ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace S d)} {ρ R r : ℝ}
    (hΦ : IsTriangleChart (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) xR yR vR
      Φ Θ V W ρ R) (hr : r < ρ)
    (hread : ∀ q ∈ triangleStrip, (q, stripForm uR q) ∈ W ∧ ‖Θ (q, stripForm uR q)‖ ≤ r) :
    ∃ ΦR ΨR VR WR RR ΦL ΨL VL WL RL ρ₀ ΨD VD WD RD,
      IsTriangleChart (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) xR yR vR
        ΦR ΨR VR WR ρ₀ RR ∧
      IsTriangleChart (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
        (SymmetricProductSpace.mk xL) (SymmetricProductSpace.mk yL) (SymmetricProductSpace.mk vL)
        ΦL ΨL VL WL ρ₀ RL ∧
      IsTriangleChart (torus (range ∘ A)) (torus (range ∘ B)) (torus (range ∘ C))
        (gluePair e (xR, SymmetricProductSpace.mk xL))
        (gluePair e (yR, SymmetricProductSpace.mk yL))
        (gluePair e (vR, SymmetricProductSpace.mk vL)) (pairChart e ΦR ΦL) ΨD VD WD ρ₀ RD ∧
      (∀ q ∈ triangleStrip, ∀ v ∈ ball (0 : Fin d → ℂ) ρ₀, ∀ x ∈ points (ΦR (q, v)), x ∈ e.source) ∧
      (∀ q ∈ triangleStrip, ∀ v ∈ ball (0 : Fin m → ℂ) ρ₀,
        (∀ x ∈ points (ΦL (q, v)), x ∈ U) ∧
          IsProductOn e {ΦL (q, v)} (fun _ => KR (trianglePoint q))
            fun _ => J (trianglePoint q)) ∧
      ∀ q ∈ triangleStrip, (q, stripForm (glueTriangle e Ψ uR) q) ∈ WD ∧
        ‖ΨD (q, stripForm (glueTriangle e Ψ uR) q)‖ ≤ ρ₀ / 4 := by
  have : CompactSpace (SymmetricProductSpace S d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : SecondCountableTopology (SymmetricProductSpace S d) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin d → ℂ) _
  let _ := TopologicalSpace.metrizableSpaceMetric (SymmetricProductSpace S d)
  have : CompactSpace (SymmetricProductSpace S' m) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : SecondCountableTopology (SymmetricProductSpace S' m) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin m → ℂ) _
  let _ := TopologicalSpace.metrizableSpaceMetric (SymmetricProductSpace S' m)
  have hWL := h.thin.isWhitneyTriangle_thinPart
  obtain ⟨Φ', Θ', V', W', ρ', R', hΦ', hread'⟩ := h.thin.exists_chart hsmL
  obtain ⟨hα, hβ, hγ⟩ := h.thin.isCurveFamily
  obtain ⟨ZA, hA⟩ := h.exists_lower
  obtain ⟨ZB, hB⟩ := h.exists_middle
  obtain ⟨ZC, hC⟩ := h.exists_upper
  -- how near the further factor has to be
  obtain ⟨δA, hδA, hZA⟩ := exists_margin (isCompact_torus_range hα.continuous) hA.isClosed
    hA.disjoint
  obtain ⟨δB, hδB, hZB⟩ := exists_margin (isCompact_torus_range hβ.continuous) hB.isClosed
    hB.disjoint
  obtain ⟨δC, hδC, hZC⟩ := exists_margin (isCompact_torus_range hγ.continuous) hC.isClosed
    hC.disjoint
  obtain ⟨O, hO, hOz, hprod⟩ := h.product
  obtain ⟨δO, hδO, hOnear⟩ := exists_graph_margin (thinPart Ψ) hO hOz
  set ε := min (min δA δB) (min δC δO) / 2
  have hε : 0 < ε := half_pos (lt_min (lt_min hδA hδB) (lt_min hδC hδO))
  have hεδ : ε < δA ∧ ε < δB ∧ ε < δC ∧ ε < δO := by
    have h2 : ε * 2 = min (min δA δB) (min δC δO) := div_mul_cancel₀ _ two_ne_zero
    obtain ⟨h3, h4⟩ := le_min_iff.1 h2.le
    obtain ⟨h5, h6⟩ := le_min_iff.1 h3
    obtain ⟨h7, h8⟩ := le_min_iff.1 h4
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  -- the recentred families of one radius
  obtain ⟨ρR, hρR, hR⟩ := exists_recentred_chart hΦ hW hsm hr hread
    (N := {z | ∀ x ∈ points z, x ∈ e.source}) (isOpen_setOf_forall_mem e.open_source) hs one_pos
  obtain ⟨ρL, hρL, hL⟩ := exists_recentred_chart hΦ' hWL hsmL
    (show ρ' / 4 < ρ' by linarith [hΦ'.radius_pos]) hread'
    (N := {z | ∀ x ∈ points z, x ∈ U}) (isOpen_setOf_forall_mem h.isOpen)
    (points_thinPart_subset h.thin.mem) hε
  set ρ₀ := min ρR ρL
  have hρ₀ : 0 < ρ₀ := lt_min hρR hρL
  obtain ⟨ΦR, ΨR, VR, WR, RR, hcR, hmR, -, hreR⟩ := hR ρ₀ ⟨hρ₀, min_le_left _ _⟩
  obtain ⟨ΦL, ΨL, VL, WL, RL, hcL, hmL, hclose, hreL⟩ := hL ρ₀ ⟨hρ₀, min_le_right _ _⟩
  have hnear : ∀ j, ∀ q ∈ openEdge j, ∀ v ∈ ball (0 : Fin m → ℂ) ρ₀,
      dist (ΦL (q, v)) (stripForm (thinPart Ψ) q) ≤ ε ∧
        stripForm (thinPart Ψ) q ∈
          ![torus (range ∘ α), torus (range ∘ β), torus (range ∘ γ)] j :=
    fun j q hq v hv => ⟨hclose q (openEdge_subset j hq).2 v hv, stripForm_mem_openEdge hWL j hq⟩
  obtain ⟨ΨD, VD, WD, RD, hcD, hreD⟩ := exists_pairChart h.contMDiffOn h.contMDiffOn_symm h.isOpen
    h.disjointU hcR hcL hmR hmL hA hB hC fun v hv => ⟨fun q hq => hZA _ (hnear 0 q hq v hv).2 _
      ((hnear 0 q hq v hv).1.trans_lt hεδ.1), fun q hq => hZB _ (hnear 1 q hq v hv).2 _
      ((hnear 1 q hq v hv).1.trans_lt hεδ.2.1), fun q hq => hZC _ (hnear 2 q hq v hv).2 _
      ((hnear 2 q hq v hv).1.trans_lt hεδ.2.2.1)⟩
  refine ⟨ΦR, ΨR, VR, WR, RR, ΦL, ΨL, VL, WL, RL, ρ₀, ΨD, VD, WD, RD, hcR, hcL, hcD,
    fun q hq v hv => hmR (q, v) (hcR.subset_source ⟨hq, hv⟩), fun q hq v hv => ?_, fun q hq => ?_⟩
  · have hpts := hmL (q, v) (hcL.subset_source ⟨hq, hv⟩)
    have hz := trianglePoint_mem hq
    have hmem := hOnear q hq _ ((hclose q hq v hv).trans_lt hεδ.2.2.2)
    refine ⟨hpts, fun s hs' z hz₁ hz₂ => ?_⟩
    rw [mem_singleton_iff] at hz₂
    exact hprod _ hz s hs' z hz₁ (by rw [hz₂]; exact ⟨hmem, hpts⟩)
  · obtain ⟨h₁, h₁'⟩ := hreR q hq
    obtain ⟨h₂, h₂'⟩ := hreL q hq
    obtain ⟨h₃, h₄⟩ := hreD q hq _ _ h₁ h₂
    rw [stripForm_glueTriangle hs, h₄]
    refine ⟨h₃, norm_le_of_parts (by linarith) ?_ ?_⟩
    · rw [show leftVec (Fin.append _ _) = _ from funext fun k => Fin.append_left _ _ k]
      exact h₁'
    · rw [show rightVec (Fin.append _ _) = _ from funext fun k => Fin.append_right _ _ k]
      exact h₂'

end FloerTheory.BorderedUniqueness

end
