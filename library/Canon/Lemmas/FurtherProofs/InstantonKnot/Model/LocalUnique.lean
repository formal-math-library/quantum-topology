/-
Two singular models of a link with an arc are gauge equivalent near each of its points.
-/
import Canon.InstantonFloer.Homology
import Canon.Knot.Complement
import Canon.Lemmas.InstantonFloer.ArcLinkLocus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Model.Cone
import Canon.Lemmas.FurtherProofs.InstantonKnot.Model.Coordinates
import Canon.Lemmas.FurtherProofs.InstantonKnot.Model.LineMonodromy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Model.Monodromy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Model.Patch

/-!
# Singular models are locally unique

A singular model of a link with an arc is flat near the link and the arc, with prescribed
holonomies round small discs.  In coordinates near a point these determine its monodromy up to
conjugation, so that two models are gauge equivalent near the point: there are even two sections of
the bundle of the gauge transformations between them which are pointwise orthonormal.

## Main results

* `FurtherProofs.InstantonKnot.Model.exists_isIntertwinerPair_near`: two orthonormal intertwiners
  of two singular models near a point of the link or the arc.
* `FurtherProofs.InstantonKnot.Model.exists_isIntertwinerPair_near_of_eventually`: the same for
  two links which agree near the point.
* `SingularInstanton.IsSingularModel.exists_gaugeTransform_eq`: a gauge transformation near the
  point which takes one model to the other.
-/

open scoped ContDiff Manifold Quaternion Topology
open Metric Set SingularInstanton GaugeAnalysis.HopfFlat FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot.Model

/-- Near each of its points a link is a coordinate line of a chart. -/
theorem exists_chart_link {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] {n : ℕ}
    (L : Knot.Link (𝓡 3) M n) (i : Fin n) (t₀ : ℝ) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, L i t₀ ∈ φ.source ∧
      ∀ y ∈ φ.source, y ∈ L.carrier ↔ φ y 1 = 0 ∧ φ y 2 = 0 := by
  obtain ⟨φ, hφ, hx, hx0, δ, hδ, h⟩ := Manifold.exists_chart_curve (L.contMDiff i)
    (L.mfderiv_ne_zero i t₀)
  obtain ⟨B, hB, hxB, hB'⟩ := ArcLink.exists_isClosed_link_sdiff L i t₀ hδ
  set S := (φ.source ∩ φ ⁻¹' {v | |v 0| < δ}) ∩ Bᶜ
  have hS : IsOpen S :=
    (φ.isOpen_inter_preimage (isOpen_lt (by fun_prop) continuous_const)).inter hB.isOpen_compl
  refine ⟨φ.restr S, restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡 3)) hφ hS, ?_, fun y hy => ?_⟩
  · rw [OpenPartialHomeomorph.restr_source, hS.interior_eq]
    exact ⟨hx, ⟨hx, by simp [hx0, hδ]⟩, hxB⟩
  rw [OpenPartialHomeomorph.restr_source, hS.interior_eq] at hy
  change y ∈ L.carrier ↔ φ y 1 = 0 ∧ φ y 2 = 0
  constructor
  · intro hK
    obtain ⟨r, hr, rfl⟩ := hB' y hK hy.2.2
    simp [(h r hr).2]
  · rintro ⟨h1, h2⟩
    obtain ⟨hsrc, hval⟩ := h (φ y 0) hy.2.1.2
    have heq : φ y = EuclideanSpace.single 0 (φ y 0) := by
      ext k
      fin_cases k <;> simp [h1, h2]
    rw [φ.injOn hy.1 hsrc (heq.trans hval.symm)]
    exact mem_iUnion.2 ⟨i, mem_range_self _⟩

variable {m n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {Γ' : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {A A' : Form} {x : ℍ[ℝ]}
  {q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

private theorem toQuaternion_inj {p q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    toQuaternion p = toQuaternion q ↔ p = q :=
  ⟨fun h => Subtype.ext (by
    rw [toQuaternion_eq_symm, toQuaternion_eq_symm] at h
    exact LinearIsometryEquiv.injective _ h), fun h => h ▸ rfl⟩

private theorem exists_eq_link_iff :
    (∃ i t, toQuaternion q = toQuaternion (Γ.link i t)) ↔ q ∈ Γ.link.carrier := by
  simp only [toQuaternion_inj, Knot.Link.carrier, mem_iUnion, mem_range, eq_comm]

private theorem exists_eq_arc_iff :
    (∃ s ∈ Icc (0 : ℝ) 1, toQuaternion q = toQuaternion (Γ.arcCoe s)) ↔ q ∈ Γ.arc '' Icc 0 1 :=
  exists_congr fun _ => and_congr_right fun _ => toQuaternion_inj.trans eq_comm

/-- The points of the link and the arc. -/
theorem toQuaternion_mem_singularSet :
    toQuaternion q ∈ Γ.singularSet ↔ q ∈ Γ.link.carrier ∨ q ∈ Γ.arc '' Icc 0 1 :=
  or_congr exists_eq_link_iff exists_eq_arc_iff

/-- Near each point of the link and the arc there are coordinates in which they are lines. -/
theorem exists_isPatch_of_mem (hq : toQuaternion q ∈ Γ.singularSet)
    {W : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hW : W ∈ 𝓝 q) :
    ∃ P Φ O, ∃ r > 0, IsPatch P Φ O r ∧ P 0 = toQuaternion q ∧
      (∀ v ∈ ball 0 r, ∃ y ∈ W, P v = toQuaternion y) ∧
      ((∃ b, IsLinkPatch Γ b P r) ∨ IsArcPatch Γ P r) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hP0 : ∀ {φ : OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (EuclideanSpace ℝ (Fin 3))} {y}, q ∈ φ.source → y ∈ φ.source → φ y = φ q + 0 → y = q :=
    fun {φ y} hq hy h => φ.injOn hy hq (by rw [h, add_zero])
  obtain ⟨hCc, hCK, hCK'⟩ := Γ.isLinkLocus_arc
  have hKc : IsClosed Γ.link.carrier := Γ.link.isClosed_carrier
  by_cases hqC : q ∈ Γ.arc '' Icc 0 1
  · by_cases hqK : q ∈ Γ.link.carrier
    · -- an end of the arc
      obtain ⟨φ, hφ, hqφ, h⟩ := hCK' q ⟨hqC, hqK⟩
      obtain ⟨P, Φ, O, r, hr, hP, hv⟩ := exists_isPatch hφ hqφ hW
      have h0 := (h q hqφ).1.1 hqK
      have h0' := (h q hqφ).2.1 hqC
      refine ⟨P, Φ, O, r, hr, hP, ?_, fun v hv' => ?_, .inl ⟨True, fun {v} hv' => ?_,
        fun {v} hv' => ?_⟩⟩
      · obtain ⟨y, hy, e, e'⟩ := hv 0 (mem_ball_self hr)
        rw [e, hP0 hqφ hy.1 e']
      · obtain ⟨y, hy, e, -⟩ := hv v hv'
        exact ⟨y, hy.2, e⟩
      · obtain ⟨y, hy, e, e'⟩ := hv v hv'
        rw [e, exists_eq_link_iff, (h y hy.1).1, e']
        simp [h0.1, h0.2]
      · obtain ⟨y, hy, e, e'⟩ := hv v hv'
        rw [e, exists_eq_arc_iff, (h y hy.1).2, e']
        simp [h0.1, h0.2, h0'.1]
    · -- an inner point of the arc
      obtain ⟨φ, hφ, hqφ, h⟩ := hCK q ⟨hqC, hqK⟩
      obtain ⟨P, Φ, O, r, hr, hP, hv⟩ := exists_isPatch hφ hqφ
        (Filter.inter_mem hW (hKc.isOpen_compl.mem_nhds hqK))
      have h0 := (h q hqφ).1 hqC
      refine ⟨P, Φ, O, r, hr, hP, ?_, fun v hv' => ?_, .inr ⟨fun {v} i t hv' he => ?_,
        fun {v} hv' => ?_⟩⟩
      · obtain ⟨y, hy, e, e'⟩ := hv 0 (mem_ball_self hr)
        rw [e, hP0 hqφ hy.1 e']
      · obtain ⟨y, hy, e, -⟩ := hv v hv'
        exact ⟨y, hy.2.1, e⟩
      · obtain ⟨y, hy, e, e'⟩ := hv v hv'
        exact hy.2.2 (exists_eq_link_iff.1 ⟨i, t, e ▸ he⟩)
      · obtain ⟨y, hy, e, e'⟩ := hv v hv'
        rw [e, exists_eq_arc_iff, h y hy.1, e']
        simp [h0.1, h0.2]
  · -- a point of the link off the arc
    obtain ⟨i, t, rfl⟩ : ∃ i t, Γ.link i t = q := by
      simpa [Knot.Link.carrier] using (toQuaternion_mem_singularSet.1 hq).resolve_right hqC
    obtain ⟨φ, hφ, hqφ, h⟩ := exists_chart_link Γ.link i t
    obtain ⟨P, Φ, O, r, hr, hP, hv⟩ := exists_isPatch hφ hqφ
      (Filter.inter_mem hW (hCc.isOpen_compl.mem_nhds hqC))
    have h0 := (h _ hqφ).1 ((toQuaternion_mem_singularSet.1 hq).resolve_right hqC)
    refine ⟨P, Φ, O, r, hr, hP, ?_, fun v hv' => ?_, .inl ⟨False, fun {v} hv' => ?_,
      fun {v} hv' => ?_⟩⟩
    · obtain ⟨y, hy, e, e'⟩ := hv 0 (mem_ball_self hr)
      rw [e, hP0 hqφ hy.1 e']
    · obtain ⟨y, hy, e, -⟩ := hv v hv'
      exact ⟨y, hy.2.1, e⟩
    · obtain ⟨y, hy, e, e'⟩ := hv v hv'
      rw [e, exists_eq_link_iff, h y hy.1, e']
      simp [h0.1, h0.2]
    · obtain ⟨y, hy, e, e'⟩ := hv v hv'
      rw [e, exists_eq_arc_iff]
      exact iff_of_false hy.2.2 fun h => h.1

/-- Pairs of intertwiners in other coordinates. -/
theorem IsIntertwinerPair.comp {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {α β : F → F →L[ℝ] ℍ[ℝ]}
    {α' β' : F' → F' →L[ℝ] ℍ[ℝ]} {e f : F → ℍ[ℝ]} {U : Set F} {W : Set F'} {φ : F' → F}
    (h : IsIntertwinerPair α β U e f) (hU : IsOpen U) (hW : IsOpen W) (hφ : ContDiffOn ℝ ∞ φ W)
    (hWU : MapsTo φ W U) (hα : ∀ x ∈ W, α' x = (α (φ x)).comp (fderiv ℝ φ x))
    (hβ : ∀ x ∈ W, β' x = (β (φ x)).comp (fderiv ℝ φ x)) :
    IsIntertwinerPair α' β' W (e ∘ φ) (f ∘ φ) :=
  ⟨h.left.comp hU hW hφ hWU hα hβ, h.right.comp hU hW hφ hWU hα hβ,
    fun hx => h.norm_left (hWU hx), fun hx => h.norm_right (hWU hx),
    fun hx => h.inner_eq_zero (hWU hx)⟩

/-- In the coordinates of a piece of the sphere a form is the pullback of its pullback. -/
theorem IsPatch.radialForm_eq {P : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]}
    {Φ : ℍ[ℝ] → EuclideanSpace ℝ (Fin 3)} {O : Set ℍ[ℝ]} {r : ℝ} (hP : IsPatch P Φ O r)
    (A : Form) {y : ℍ[ℝ]} (hy : y ∈ O) (hy0 : y ≠ 0) :
    radialForm A y = (pullForm A P (Φ y)).comp (fderiv ℝ Φ y) := by
  have h1 : P ∘ Φ =ᶠ[𝓝 y] fun z => ‖z‖⁻¹ • z :=
    Filter.eventually_of_mem (hP.isOpen.mem_nhds hy) fun z hz => hP.apply_apply hz
  rw [← radialForm_comp_fderiv hy0, ← h1.fderiv_eq, fderiv_comp y
    ((hP.contDiff.differentiable (by simp)) _)
    ((hP.contDiffOn.contDiffAt (hP.isOpen.mem_nhds hy)).differentiableAt (by simp)), pullForm,
    hP.apply_apply hy]
  rfl

/-- **Two intertwiners near a point of the link or the arc** between singular models of two links
with arcs which agree near the point. -/
theorem exists_isIntertwinerPair_near_of_eventually (hA : IsSingularModel Γ A)
    (hA' : IsSingularModel Γ' A') (hq : toQuaternion q ∈ Γ.singularSet)
    (hΓ : ∀ᶠ y in 𝓝 q, (y ∈ Γ.link.carrier ↔ y ∈ Γ'.link.carrier) ∧
      (y ∈ Γ.arc '' Icc 0 1 ↔ y ∈ Γ'.arc '' Icc 0 1)) : ∃ R > 0, ∃ e f,
      IsIntertwinerPair (radialForm A) (radialForm A') (conePart Γ (toQuaternion q) R) e f := by
  obtain ⟨ε₁, hε₁, h₁⟩ := exists_isLineMonodromy_link hA
  obtain ⟨ε₂, hε₂, h₂⟩ := exists_isLineMonodromy_link hA'
  obtain ⟨ε₃, hε₃, h₃⟩ := exists_isLineMonodromy_arc hA
  obtain ⟨ε₄, hε₄, h₄⟩ := exists_isLineMonodromy_arc hA'
  have hq' : toQuaternion q ∈ Γ'.singularSet := toQuaternion_mem_singularSet.2
    ((or_congr hΓ.self_of_nhds.1 hΓ.self_of_nhds.2).1 (toQuaternion_mem_singularSet.1 hq))
  have hnhds {S : Set ℍ[ℝ]} (hS : toQuaternion q ∈ S) {ε : ℝ} (hε : 0 < ε) :
      {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | toQuaternion y ∈ thickening ε S} ∈ 𝓝 q :=
    (isOpen_thickening.preimage (continuous_toQuaternion.comp continuous_subtype_val)).mem_nhds
      (self_subset_thickening hε _ hS)
  obtain ⟨P, Φ, O, r, hr, hP, hP0, hW, hP'⟩ := exists_isPatch_of_mem hq (Filter.inter_mem hΓ
    (Filter.inter_mem (hnhds hq (lt_min hε₁ hε₃)) (hnhds hq' (lt_min hε₂ hε₄))))
  have hth {ε : ℝ} (hε : min ε₁ ε₃ ≤ ε) (v) (hv : v ∈ ball 0 r) :
      P v ∈ thickening ε Γ.singularSet := by
    obtain ⟨y, hy, e⟩ := hW v hv
    exact e ▸ thickening_mono hε _ hy.2.1
  have hth' {ε : ℝ} (hε : min ε₂ ε₄ ≤ ε) (v) (hv : v ∈ ball 0 r) :
      P v ∈ thickening ε Γ'.singularSet := by
    obtain ⟨y, hy, e⟩ := hW v hv
    exact e ▸ thickening_mono hε _ hy.2.2
  obtain ⟨b, e, f, hS, hef⟩ : ∃ b e f, (∀ v ∈ ball 0 r, P v ∈ Γ.singularSet ↔ v ∈ corner b) ∧
      IsIntertwinerPair (pullForm A P) (pullForm A' P) (ball 0 r \ corner b) e f := by
    rcases hP' with ⟨b, hb⟩ | hb
    · have hb' : IsLinkPatch Γ' b P r := by
        refine ⟨fun {v} hv => ?_, fun {v} hv => ?_⟩ <;> obtain ⟨y, hy, e⟩ := hW v hv
        · rw [← hb.link hv, e, exists_eq_link_iff, exists_eq_link_iff, hy.1.1]
        · rw [← hb.arc hv, e, exists_eq_arc_iff, exists_eq_arc_iff, hy.1.2]
      obtain ⟨-, g₀, g, k, hmon, hk, hk'⟩ := h₁ hP hr hb (hth (min_le_left _ _))
      obtain ⟨hα, g₀', g', k', hmon', hl, hl'⟩ := h₂ hP hr hb' (hth' (min_le_left _ _))
      obtain ⟨e, f, hef⟩ := hmon.exists_isIntertwinerPair hα hmon'
        (.inl ⟨hk, hl, fun hb => ⟨hk' hb, hl' hb⟩⟩)
      exact ⟨b, e, f, fun v hv => hb.mem_iff hv, hef⟩
    · have hb' : IsArcPatch Γ' P r := by
        refine ⟨fun {v} i t hv he => ?_, fun {v} hv => ?_⟩ <;> obtain ⟨y, hy, e⟩ := hW v hv
        · obtain ⟨i, t, h⟩ := exists_eq_link_iff.2
            (hy.1.1.2 (exists_eq_link_iff.1 ⟨i, t, e.symm.trans he⟩))
          exact hb.link i t hv (e.trans h)
        · rw [← hb.arc hv, e, exists_eq_arc_iff, exists_eq_arc_iff, hy.1.2]
      obtain ⟨-, g₀, g, k, hmon, hk⟩ := h₃ hP hr hb (hth (min_le_right _ _))
      obtain ⟨hα, g₀', g', k', hmon', hl⟩ := h₄ hP hr hb' (hth' (min_le_right _ _))
      obtain ⟨e, f, hef⟩ := hmon.exists_isIntertwinerPair hα hmon' (.inr ⟨id, hk, hl⟩)
      exact ⟨False, e, f, fun v hv => hb.mem_iff hv, hef⟩
  rw [← hP0]
  obtain ⟨R, hR, hRO⟩ := Metric.isOpen_iff.1 hP.isOpen _ (hP.mem (mem_ball_self hr))
  exact ⟨R, hR, _, _, hef.comp isOpen_ball_diff_corner isOpen_conePart
    (hP.contDiffOn.mono fun y hy => hRO hy.1) (fun y hy => ⟨hP.mem_ball (hRO hy.1), fun hc =>
      hy.2.2 (hP.apply_apply (hRO hy.1) ▸ (hS _ (hP.mem_ball (hRO hy.1))).2 hc)⟩)
    (fun y hy => hP.radialForm_eq A (hRO hy.1) (ne_zero_of_mem_conePart hy))
    fun y hy => hP.radialForm_eq A' (hRO hy.1) (ne_zero_of_mem_conePart hy)⟩

/-- **Two intertwiners near a point of the link or the arc** between two singular models. -/
theorem exists_isIntertwinerPair_near (hA : IsSingularModel Γ A) (hA' : IsSingularModel Γ A')
    (hx : x ∈ Γ.singularSet) : ∃ R > 0, ∃ e f,
      IsIntertwinerPair (radialForm A) (radialForm A') (conePart Γ x R) e f := by
  obtain ⟨q, rfl⟩ : ∃ q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, toQuaternion q = x := by
    rcases hx with ⟨i, t, rfl⟩ | ⟨s, -, rfl⟩
    exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  exact exists_isIntertwinerPair_near_of_eventually hA hA' hx (.of_forall fun _ => ⟨.rfl, .rfl⟩)

/-- The derivatives along the frame of a function which intertwines two connections. -/
theorem frameDeriv_of_isIntertwiner {W : Set ℍ[ℝ]} {u : ℍ[ℝ] → ℍ[ℝ]}
    (hu : IsIntertwiner (radialForm A) (radialForm A') W u) (hW : IsOpen W) {y : ℍ[ℝ]} (hy : y ∈ W)
    (h1 : ‖y‖ = 1) (b : Fin 3) : frameDeriv b u y = u y * A' b y - A b y * u y := by
  rw [frameDeriv_eq_of_hasFDerivAt b ((hu.contDiffOn.contDiffAt (hW.mem_nhds hy)).differentiableAt
    (by simp)).hasFDerivAt, hu.fderiv_eq _ _ hy, radialForm_frame A b h1, radialForm_frame A' b h1]

end FurtherProofs.InstantonKnot.Model

namespace SingularInstanton

open FurtherProofs.InstantonKnot.Model

/-- Every point of the link and the arc has a neighbourhood in which two model connections are
gauge equivalent. -/
theorem IsSingularModel.exists_gaugeTransform_eq {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {A A' : Form}
    (hA : IsSingularModel Γ A) (hA' : IsSingularModel Γ A') {x : ℍ[ℝ]} (hx : x ∈ Γ.singularSet) :
    ∃ r > 0, ∃ g : ℍ[ℝ] → ℍ[ℝ], g ∈ gaugeGroup (Γ.complement ∩ ball x r) ∧
      ∀ b, ∀ y ∈ Γ.complement ∩ ball x r, gaugeTransform g A b y = A' b y := by
  obtain ⟨R, hR, g, _, hg⟩ := exists_isIntertwinerPair_near hA hA' hx
  refine ⟨R, hR, g, ⟨fun y hy => ?_, fun y hy => hg.norm_left (mem_conePart hy.1 hy.2)⟩,
    fun b y hy => ?_⟩
  · have hy0 := ne_zero_of_mem_cone (fun _ hx => hx.1.1) hy
    exact (ContDiffAt.comp (f := fun z : ℍ[ℝ] => ‖z‖⁻¹ • z) y (hg.left.contDiffOn.contDiffAt
      (isOpen_conePart.mem_nhds (mem_conePart hy.1 hy.2)))
      (contDiffAt_inv_norm_smul hy0)).contDiffWithinAt
  · have h0 : g y ≠ 0 := norm_ne_zero_iff.1 (by simp [hg.norm_left (mem_conePart hy.1 hy.2)])
    rw [gaugeTransform, frameDeriv_of_isIntertwiner hg.left isOpen_conePart
      (mem_conePart hy.1 hy.2) hy.1.1, mul_sub, inv_mul_cancel_left₀ h0, mul_assoc]
    abel

end SingularInstanton
