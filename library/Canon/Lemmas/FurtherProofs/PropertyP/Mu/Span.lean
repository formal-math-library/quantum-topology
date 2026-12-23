/-
The transports of an irreducible connection from a base point to a point span the quaternions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Paths
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Segments

/-!
# Transports that span the quaternions

The transports of a connection `A` from a base point to a point, along paths in an open set which is
connected up to the group, either span the quaternions or commute with the values of an imaginary
section which is parallel for `A`.  So if there is no such section, four paths with linearly
independent transports lead to each point.

## Main definitions

* `FurtherProofs.PropertyP.transportsIn`: the transports along paths in a set.
* `FurtherProofs.PropertyP.IsIrreducibleOn I e q A O`: no section over `O` is parallel.

## Main results

* `FurtherProofs.PropertyP.span_transportsIn_eq_top`: the transports span the quaternions.
* `FurtherProofs.PropertyP.exists_linearIndependent_transports`: four independent transports.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Module

noncomputable section

namespace FurtherProofs.PropertyP

/-- Two quaternions which do not commute generate the quaternions. -/
theorem eq_top_of_mul_ne {V : Submodule ℝ ℍ[ℝ]} (h1 : 1 ∈ V) (hmul : ∀ a ∈ V, ∀ b ∈ V, a * b ∈ V)
    {a b : ℍ[ℝ]} (ha : a ∈ V) (hb : b ∈ V) (hab : a * b ≠ b * a) : V = ⊤ := by
  set n₁ := a.imJ * b.imK - a.imK * b.imJ with hn₁
  set n₂ := a.imK * b.imI - a.imI * b.imK with hn₂
  set n₃ := a.imI * b.imJ - a.imJ * b.imI with hn₃
  have hD : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 ≠ 0 := fun h => hab <| by
    have e1 : n₁ = 0 := by nlinarith [sq_nonneg n₁, sq_nonneg n₂, sq_nonneg n₃]
    have e2 : n₂ = 0 := by nlinarith [sq_nonneg n₁, sq_nonneg n₂, sq_nonneg n₃]
    have e3 : n₃ = 0 := by nlinarith [sq_nonneg n₁, sq_nonneg n₂, sq_nonneg n₃]
    ext <;> simp <;> linarith
  refine eq_top_iff.2 fun x _ => (V.smul_mem_iff hD).1 ?_
  set α := x.imI * (b.imJ * n₃ - b.imK * n₂) + x.imJ * (b.imK * n₁ - b.imI * n₃) +
    x.imK * (b.imI * n₂ - b.imJ * n₁)
  set β := x.imI * (n₂ * a.imK - n₃ * a.imJ) + x.imJ * (n₃ * a.imI - n₁ * a.imK) +
    x.imK * (n₁ * a.imJ - n₂ * a.imI)
  have h2 : (n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2) • x = α • a + β • b +
      ((x.imI * n₁ + x.imJ * n₂ + x.imK * n₃) / 2) • (a * b - b * a) +
        ((n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2) * x.re - α * a.re - β * b.re) • (1 : ℍ[ℝ]) := by
    ext <;> simp [α, β, hn₁, hn₂, hn₃] <;> ring
  rw [h2]
  exact V.add_mem (V.add_mem (V.add_mem (V.smul_mem _ ha) (V.smul_mem _ hb)) (V.smul_mem _
    (V.sub_mem (hmul a ha b hb) (hmul b hb a ha)))) (V.smul_mem _ h1)

/-- A proper subalgebra of the quaternions commutes with an imaginary quaternion. -/
theorem exists_commute_of_ne_top {V : Submodule ℝ ℍ[ℝ]} (h1 : 1 ∈ V)
    (hmul : ∀ a ∈ V, ∀ b ∈ V, a * b ∈ V) (hV : V ≠ ⊤) :
    ∃ ξ : ℍ[ℝ], ξ ≠ 0 ∧ ξ.re = 0 ∧ ∀ v ∈ V, v * ξ = ξ * v := by
  have hc : ∀ a ∈ V, ∀ b ∈ V, a * b = b * a := fun a ha b hb => by
    by_contra h
    exact hV (eq_top_of_mul_ne h1 hmul ha hb h)
  by_cases h : ∃ a ∈ V, a.im ≠ 0
  · obtain ⟨a, ha, ha'⟩ := h
    refine ⟨a.im, ha', rfl, fun v hv => ?_⟩
    have h2 : a.im = a - (a.re : ℍ[ℝ]) := eq_sub_of_add_eq' (Quaternion.re_add_im a)
    rw [h2, mul_sub, sub_mul, hc v hv a ha, Quaternion.coe_commutes]
  · push Not at h
    refine ⟨⟨0, 1, 0, 0⟩, fun h0 => one_ne_zero (congrArg (fun x : ℍ[ℝ] => x.imI) h0), rfl,
      fun v hv => ?_⟩
    rw [← Quaternion.re_add_im v, h v hv, add_zero]
    exact Quaternion.coe_commutes _ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {x₀ x y : M} {O : Set M}

/-- The paths run in the set `O`. -/
def PathSystem.RunsIn (γ : PathSystem e G x₀) (O : Set M) : Prop :=
  ∀ y ∈ γ.source, ∀ s, γ.point (s, y) ∈ O

theorem PathSystem.RunsIn.append {g : G} {δ : SmoothPath e x₀ (g • y)} {ε : PathSystem e G y}
    (hδ : ∀ s, δ.point s ∈ O) (hε : ε.RunsIn O) (hO : ∀ (g : G), ∀ x ∈ O, g • x ∈ O)
    (ht : IsTwist e q) : (append δ ε ht).RunsIn O := fun x hx s => by
  show appendPoint δ ε (s, x) ∈ O
  rw [appendPoint]
  split_ifs
  · exact hδ _
  · exact hO _ _ (hε x hx _)

/-- The values at `x` of the transports from `x₀` along paths in the set `O`. -/
def transportsIn (e : ι → (x : M) → TangentSpace I x) (q : G → ℍ[ℝ]) (A : ι → M → ℍ[ℝ]) (O : Set M)
    (x₀ x : M) : Set ℍ[ℝ] :=
  {a | ∃ γ : PathSystem e G x₀, x ∈ γ.source ∧ γ.RunsIn O ∧ γ.holonomy q A x = a}

variable {A : ι → M → ℍ[ℝ]} {a b : ℍ[ℝ]}

theorem norm_eq_one_of_mem_transportsIn (ht : IsTwist e q) (hA : IsConnection I q A)
    (ha : a ∈ transportsIn e q A O x₀ x) : ‖a‖ = 1 := by
  obtain ⟨γ, -, -, rfl⟩ := ha
  exact PathSystem.norm_holonomy (ht.norm_eq_one _) (fun i => (hA i).2.1) x

/-- The transports are composed. -/
theorem mul_mem_transportsIn (ht : IsTwist e q) (hA : IsConnection I q A)
    (hO : ∀ (g : G), ∀ x ∈ O, g • x ∈ O) (ha : a ∈ transportsIn e q A O x₀ y)
    (hb : b ∈ transportsIn e q A O y x) :
    b * a ∈ transportsIn e q A O x₀ x ∨ -(b * a) ∈ transportsIn e q A O x₀ x := by
  obtain ⟨δ, hy, hδ, rfl⟩ := ha
  obtain ⟨ε, hx, hε, rfl⟩ := hb
  rcases PathSystem.holonomy_append (δ := δ.path hy) hA ht hx with h | h
  · exact Or.inl ⟨_, hx, .append (hδ y hy) hε hO ht, h⟩
  · exact Or.inr ⟨_, hx, .append (hδ y hy) hε hO ht, h⟩

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Small convex parts of charts. -/
theorem exists_isConvexPart (hO : IsOpen O) (hx : x ∈ O) :
    ∃ B : Set E, IsConvexPart I x B ∧ x ∈ chartPart I x B ∧ chartPart I x B ⊆ O := by
  have h1 : (extChartAt I x).target ∈ 𝓝 (extChartAt I x x) := mem_interior_iff_mem_nhds.1
    (I.isInteriorPoint_iff.1 (BoundarylessManifold.isInteriorPoint (x := x)))
  have h2 : (extChartAt I x).symm ⁻¹' O ∈ 𝓝 (extChartAt I x x) :=
    (continuousAt_extChartAt_symm x).preimage_mem_nhds
      (hO.mem_nhds ((extChartAt_to_inv (I := I) x).symm ▸ hx))
  obtain ⟨r, hr, h3⟩ := Metric.mem_nhds_iff.1 (inter_mem h1 h2)
  refine ⟨Metric.ball (extChartAt I x x) r, ⟨convex_ball _ _, Metric.isOpen_ball, fun v hv =>
    (h3 hv).1⟩, ⟨mem_extChartAt_source x, Metric.mem_ball_self hr⟩, fun y hy => ?_⟩
  have h4 := (h3 hy.2).2
  rwa [mem_preimage, (extChartAt I x).left_inv hy.1] at h4

variable (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) {x₁ : M} {B : Set E}

theorem PathSystem.runsIn_segment (hB : IsConvexPart I x₁ B) (hy : y ∈ chartPart I x₁ B)
    (hBO : chartPart I x₁ B ⊆ O) (g : G) : (segment he ht hB hy g).RunsIn O := fun x hx s => by
  have h := hB.segmentCoord_mem (z := (s, x)) hy hx
  refine hBO ⟨(extChartAt I x₁).map_target (hB.subset_target h), ?_⟩
  rw [mem_preimage]
  show extChartAt I x₁ ((extChartAt I x₁).symm (segmentCoord I x₁ y g (s, x))) ∈ B
  rwa [(extChartAt I x₁).right_inv (hB.subset_target h)]

include he ht in
/-- Near points are joined by paths. -/
theorem exists_nhds_transportsIn_nonempty (hO : IsOpen O) (hx : x ∈ O) (A : ι → M → ℍ[ℝ]) :
    ∃ W ∈ 𝓝 x, ∀ y ∈ W, ∀ z ∈ W, (transportsIn e q A O y z).Nonempty := by
  obtain ⟨B, hB, hxB, hBO⟩ := exists_isConvexPart (I := I) hO hx
  refine ⟨chartPart I x B, (isOpen_extChartAt_preimage' x hB.isOpen).mem_nhds hxB,
    fun y hy z hz => ⟨_, PathSystem.segment he ht hB hy 1, ?_,
      PathSystem.runsIn_segment he ht hB hy hBO 1, rfl⟩⟩
  show (1 : G) • z ∈ chartPart I x B
  rwa [one_smul]

include he ht in
/-- The constant path from a translate of a point. -/
theorem inv_mem_transportsIn (hO : IsOpen O) {g : G} (hx : g • x ∈ O) (A : ι → M → ℍ[ℝ]) :
    (q g)⁻¹ ∈ transportsIn e q A O (g • x) x := by
  obtain ⟨B, hB, hxB, hBO⟩ := exists_isConvexPart (I := I) hO hx
  exact ⟨PathSystem.segment he ht hB hxB g, hxB, PathSystem.runsIn_segment he ht hB hxB hBO g,
    PathSystem.holonomy_segment_self hB hxB rfl⟩

section Span

variable (hA : IsConnection I q A) (hO : ∀ (g : G), ∀ x ∈ O, g • x ∈ O)
include ht hA hO

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- Transport maps the span of the transports to a point to that at another point. -/
theorem map_span_transportsIn_le (hb : b ∈ transportsIn e q A O y x) :
    (Submodule.span ℝ (transportsIn e q A O x₀ y)).map (LinearMap.mulLeft ℝ b) ≤
      Submodule.span ℝ (transportsIn e q A O x₀ x) := by
  rw [Submodule.map_span_le]
  intro a ha
  rcases mul_mem_transportsIn ht hA hO ha hb with h | h
  · exact Submodule.subset_span h
  · exact (Submodule.neg_mem_iff _).1 (Submodule.subset_span h)

theorem finrank_span_transportsIn_le (h : (transportsIn e q A O y x).Nonempty) :
    finrank ℝ (Submodule.span ℝ (transportsIn e q A O x₀ y)) ≤
      finrank ℝ (Submodule.span ℝ (transportsIn e q A O x₀ x)) := by
  obtain ⟨b, hb⟩ := h
  have hb0 : b ≠ 0 := norm_ne_zero_iff.1 (by simp [norm_eq_one_of_mem_transportsIn ht hA hb])
  rw [(Submodule.equivMapOfInjective (LinearMap.mulLeft ℝ b) (mul_right_injective₀ hb0)
    (Submodule.span ℝ (transportsIn e q A O x₀ y))).finrank_eq]
  exact Submodule.finrank_mono (map_span_transportsIn_le ht hA hO hb)

end Span

omit [FiniteDimensional ℝ E] in
/-- Transports along paths are smooth in the point. -/
theorem PathSystem.contMDiffAt_holonomy_of_isConnection (hA : IsConnection I q A)
    {γ : PathSystem e G x₀} (hx : x ∈ γ.source) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (γ.holonomy q A) x := by
  rw [contMDiffAt_infty]
  intro n
  have h := contMDiffAt_holonomy (q := q) (A := fun _ : ℝ => A) (z := 0) n
    (Eventually.of_forall fun _ i => (hA i).1.continuous)
    (Eventually.of_forall fun _ i => (hA i).2.1) hx fun s _ i =>
      (((hA i).1.of_le (mod_cast le_top)).comp contMDiff_snd).contMDiffAt
  exact h.comp x (contMDiffAt_const.prodMk contMDiffAt_id)

/-- A function which is transported along the short paths from a point is parallel there. -/
theorem covDeriv_eq_zero_of_eventuallyEq (hA : IsConnection I q A) (hB : IsConvexPart I x₁ B)
    (hy : y ∈ chartPart I x₁ B) {f : M → ℍ[ℝ]} (h : f =ᶠ[𝓝 y] fun x =>
      (PathSystem.segment he ht hB hy 1).holonomy q A x * f y *
        star ((PathSystem.segment he ht hB hy 1).holonomy q A x)) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ f y ∧ ∀ i, covDeriv e A f i y = 0 := by
  set u := (PathSystem.segment he ht hB hy 1).holonomy q A with hu
  have hy1 : (1 : G) • y = y := one_smul G y
  have hus : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u y :=
    PathSystem.contMDiffAt_holonomy_of_isConnection hA (show (1 : G) • y ∈ _ by rwa [hy1])
  have hu1 : u y = (q 1)⁻¹ := PathSystem.holonomy_segment_self hB hy hy1
  have hstar : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => star (u x)) y :=
    conjugation.contDiff.contDiffAt.contMDiffAt.comp y hus
  have hconst : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => u x * f y) y :=
    contDiff_mul.contDiffAt.contMDiffAt.comp y (hus.prodMk_space contMDiffAt_const)
  refine ⟨(contDiff_mul.contDiffAt.contMDiffAt.comp y
    (hconst.prodMk_space hstar)).congr_of_eventuallyEq h, fun i => ?_⟩
  have hd : ∀ {f : M → ℍ[ℝ]}, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ f y → MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f y :=
    fun h => h.mdifferentiableAt (by simp)
  have h1 : frameDeriv e i u y = -((q 1)⁻¹ * A i y) :=
    PathSystem.frameDeriv_holonomy_segment hB hy hA i
  have h2 : frameDeriv e i f y = frameDeriv e i (fun x => u x * f y * star (u x)) y := by
    unfold frameDeriv
    rw [h.mfderiv_eq]
    rfl
  have h3 : frameDeriv e i (fun x => star (u x)) y = star (frameDeriv e i u y) :=
    frameDeriv_clm_apply e i conjugation (hd hus)
  have h4 : star (A i y) = -A i y := Quaternion.star_eq_neg.2 ((hA i).2.1 y)
  rw [covDeriv, h2, frameDeriv_fun_mul e i (hd hconst) (hd hstar),
    frameDeriv_fun_mul e i (hd hus) mdifferentiableAt_const, frameDeriv_fun_const, h3, h1, hu1,
    Ring.lie_def]
  rcases ht.apply_one with h5 | h5 <;> rw [h5] <;> simp [h4, inv_neg] <;> abel

variable (I) in
/-- No imaginary section over the set `O` is parallel for the connection `A`. -/
def IsIrreducibleOn (e : ι → (x : M) → TangentSpace I x) (q : G → ℍ[ℝ]) (A : ι → M → ℍ[ℝ])
    (O : Set M) : Prop :=
  ∀ f : M → ℍ[ℝ], ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ f O →
    (∀ (g : G), ∀ x ∈ O, f (g • x) = q g * f x * (q g)⁻¹) → (∀ x ∈ O, (f x).re = 0) →
      (∀ i, ∀ x ∈ O, covDeriv e A f i x = 0) → ∀ x ∈ O, f x = 0

section Connected

variable (hO : IsOpen O) (hGO : ∀ (g : G), ∀ x ∈ O, g • x ∈ O) {U : Set M} (hU : IsPreconnected U)
  (hUO : U ⊆ O) (hcover : ∀ x ∈ O, ∃ g : G, g • x ∈ U)
include he ht hO hGO hU hUO hcover

/-- The transports span a space of the same dimension at all points. -/
theorem finrank_span_transportsIn_eq (hA : IsConnection I q A) (hx : x ∈ O) (hy : y ∈ O) :
    finrank ℝ (Submodule.span ℝ (transportsIn e q A O x₀ x)) =
      finrank ℝ (Submodule.span ℝ (transportsIn e q A O x₀ y)) := by
  set V : M → Submodule ℝ ℍ[ℝ] := fun x => Submodule.span ℝ (transportsIn e q A O x₀ x)
  have hle : ∀ {y x}, (transportsIn e q A O y x).Nonempty → finrank ℝ (V y) ≤ finrank ℝ (V x) :=
    fun h => finrank_span_transportsIn_le ht hA hGO h
  have hsmul : ∀ x ∈ O, ∀ g : G, finrank ℝ (V (g • x)) = finrank ℝ (V x) := fun x hx g => by
    refine le_antisymm (hle ⟨_, inv_mem_transportsIn he ht hO (hGO g x hx) A⟩) ?_
    have h := inv_mem_transportsIn he ht hO (g := g⁻¹) (x := g • x) (by rwa [inv_smul_smul]) A
    rw [inv_smul_smul] at h
    exact hle ⟨_, h⟩
  have hloc : ContinuousOn (fun x => finrank ℝ (V x)) O := fun x hx => by
    obtain ⟨W, hW, h⟩ := exists_nhds_transportsIn_nonempty (q := q) he ht hO hx A
    refine (continuousAt_const.congr (f := fun _ => finrank ℝ (V x)) ?_).continuousWithinAt
    filter_upwards [hW] with y hy
    exact le_antisymm (hle (h x (mem_of_mem_nhds hW) y hy)) (hle (h y hy x (mem_of_mem_nhds hW)))
  obtain ⟨g, hg⟩ := hcover x hx
  obtain ⟨g', hg'⟩ := hcover y hy
  show finrank ℝ (V x) = finrank ℝ (V y)
  rw [← hsmul x hx g, ← hsmul y hy g']
  exact hU.constant (hloc.mono hUO) hg hg'

/-- **Any two points are joined by paths.** -/
theorem transportsIn_nonempty (hA : IsConnection I q A) (hx : x ∈ O) (hy : y ∈ O) :
    (transportsIn e q A O x y).Nonempty := by
  by_contra h
  have h1 := finrank_span_transportsIn_eq (x₀ := x) he ht hO hGO hU hUO hcover hA hx hy
  rw [not_nonempty_iff_eq_empty.1 h, Submodule.span_empty, finrank_bot,
    Submodule.finrank_eq_zero] at h1
  have h2 := inv_mem_transportsIn he ht hO (g := (1 : G)) (x := x) (by rwa [one_smul]) A
  rw [one_smul] at h2
  have h3 : (q 1)⁻¹ ∈ Submodule.span ℝ (transportsIn e q A O x x) := Submodule.subset_span h2
  rw [h1, Submodule.mem_bot, inv_eq_zero] at h3
  exact ht.ne_zero 1 h3

/-- **The transports of an irreducible connection span the quaternions.** -/
theorem span_transportsIn_eq_top (hA : IsConnection I q A) (hirr : IsIrreducibleOn I e q A O)
    (hx₀ : x₀ ∈ O) (hx : x ∈ O) : Submodule.span ℝ (transportsIn e q A O x₀ x) = ⊤ := by
  set V : M → Submodule ℝ ℍ[ℝ] := fun x => Submodule.span ℝ (transportsIn e q A O x₀ x) with hV
  have hconst : ∀ x ∈ O, finrank ℝ (V x) = finrank ℝ (V x₀) := fun x hx =>
    finrank_span_transportsIn_eq he ht hO hGO hU hUO hcover hA hx hx₀
  by_contra htop
  have htop₀ : V x₀ ≠ ⊤ := fun h => htop <| Submodule.eq_top_of_finrank_eq <| by
    rw [← finrank_top ℝ ℍ[ℝ], ← h]
    exact hconst x hx
  have h1 : (1 : ℍ[ℝ]) ∈ V x₀ := by
    have h := inv_mem_transportsIn he ht hO (g := (1 : G)) (x := x₀) (by rwa [one_smul]) A
    rw [one_smul] at h
    have h2 : (q 1)⁻¹ ∈ V x₀ := Submodule.subset_span h
    rcases ht.apply_one with h3 | h3 <;> rw [h3] at h2
    · simpa using h2
    · simpa [inv_neg] using h2
  have hmul : ∀ a ∈ V x₀, ∀ b ∈ V x₀, a * b ∈ V x₀ := fun a ha b hb => by
    refine Submodule.span_induction (p := fun a _ => a * b ∈ V x₀) (fun a ha => ?_) (by simp)
      (fun a c _ _ ha hc => ?_) (fun r a _ ha => ?_) ha
    · exact map_span_transportsIn_le ht hA hGO ha (Submodule.mem_map_of_mem hb)
    · rw [add_mul]
      exact (V x₀).add_mem ha hc
    · rw [smul_mul_assoc]
      exact (V x₀).smul_mem r ha
  obtain ⟨ξ, hξ0, hξre, hξ⟩ := exists_commute_of_ne_top h1 hmul htop₀
  have hmem : ∀ x ∈ O, (transportsIn e q A O x₀ x).Nonempty := fun x hx =>
    transportsIn_nonempty he ht hO hGO hU hUO hcover hA hx₀ hx
  choose! a ha using hmem
  have ha0 : ∀ x ∈ O, a x ≠ 0 := fun x hx =>
    norm_ne_zero_iff.1 (by simp [norm_eq_one_of_mem_transportsIn ht hA (ha x hx)])
  have hf : ∀ x ∈ O, ∀ b ∈ transportsIn e q A O x₀ x, a x * ξ * (a x)⁻¹ = b * ξ * b⁻¹ :=
    fun x hx b hb => by
      have hb0 : b ≠ 0 := norm_ne_zero_iff.1 (by simp [norm_eq_one_of_mem_transportsIn ht hA hb])
      have h2 : (V x₀).map (LinearMap.mulLeft ℝ b) = V x :=
        Submodule.eq_of_le_of_finrank_eq (map_span_transportsIn_le ht hA hGO hb) <| by
          rw [hconst x hx, (Submodule.equivMapOfInjective (LinearMap.mulLeft ℝ b)
            (mul_right_injective₀ hb0) (V x₀)).finrank_eq]
      obtain ⟨v, hv, hva⟩ : a x ∈ (V x₀).map (LinearMap.mulLeft ℝ b) :=
        h2 ▸ Submodule.subset_span (ha x hx)
      have hva' : b * v = a x := hva
      have hv0 : v ≠ 0 := fun h => ha0 x hx (by rw [← hva', h, mul_zero])
      rw [← hva', mul_assoc b v, hξ v hv, mul_inv_rev]
      simp only [mul_assoc, mul_inv_cancel_left₀ hv0]
  set f : M → ℍ[ℝ] := fun x => a x * ξ * (a x)⁻¹ with hfdef
  -- transports act on the section
  have htrans : ∀ y ∈ O, ∀ x ∈ O, ∀ b ∈ transportsIn e q A O y x, f x = b * f y * b⁻¹ :=
    fun y hy x hx b hb => by
      rcases mul_mem_transportsIn ht hA hGO (ha y hy) hb with h | h
      · rw [hfdef]
        simp only [hf x hx _ h, mul_inv_rev, mul_assoc]
      · rw [hfdef]
        simp only [hf x hx _ h, inv_neg, mul_inv_rev, mul_assoc, neg_mul, mul_neg, neg_neg]
  have hpar : ∀ y ∈ O, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ f y ∧ ∀ i, covDeriv e A f i y = 0 :=
    fun y hy => by
      obtain ⟨B, hB, hyB, hBO⟩ := exists_isConvexPart (I := I) hO hy
      refine covDeriv_eq_zero_of_eventuallyEq he ht hA hB hyB ?_
      filter_upwards [(isOpen_extChartAt_preimage' y hB.isOpen).mem_nhds hyB] with x hx
      have h : (PathSystem.segment he ht hB hyB 1).holonomy q A x ∈ transportsIn e q A O y x :=
        ⟨_, show (1 : G) • x ∈ chartPart I y B by rwa [one_smul],
          PathSystem.runsIn_segment he ht hB hyB hBO 1, rfl⟩
      have h2 := htrans y hy x (hBO hx) _ h
      have h3 := norm_eq_one_of_mem_transportsIn ht hA h
      rwa [inv_eq_of_mul_eq_one_left (a := star _) (by
        rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, h3]
        simp)] at h2
  refine mul_ne_zero (mul_ne_zero (ha0 x₀ hx₀) hξ0) (inv_ne_zero (ha0 x₀ hx₀))
    (hirr f (fun y hy => (hpar y hy).1.contMDiffWithinAt) (fun g x hx => ?_) (fun x hx => ?_)
      (fun i y hy => (hpar y hy).2 i) x₀ hx₀)
  · have h := htrans (g • x) (hGO g x hx) x hx _ (inv_mem_transportsIn he ht hO (hGO g x hx) A)
    rw [h]
    simp [mul_assoc, ht.ne_zero g]
  · rw [hfdef, re_mul_comm, ← mul_assoc, inv_mul_cancel₀ (ha0 x hx), one_mul, hξre]

/-- **Four independent transports** lead to each point. -/
theorem exists_linearIndependent_transports (hA : IsConnection I q A)
    (hirr : IsIrreducibleOn I e q A O) (hx₀ : x₀ ∈ O) (hx : x ∈ O) :
    ∃ γ : Fin 4 → PathSystem e G x₀, (∀ k, x ∈ (γ k).source ∧ (γ k).RunsIn O) ∧
      LinearIndependent ℝ fun k => (γ k).holonomy q A x := by
  have h := span_transportsIn_eq_top he ht hO hGO hU hUO hcover hA hirr hx₀ hx
  obtain ⟨f, hf, -, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (transportsIn e q A O x₀ x)
  have h4 : 4 = finrank ℝ (Submodule.span ℝ (transportsIn e q A O x₀ x)) := by
    rw [h, finrank_top, Quaternion.finrank_eq_four]
  choose γ hγ hγO hγf using fun k => hf (Fin.cast h4 k)
  refine ⟨γ, fun k => ⟨hγ k, hγO k⟩, ?_⟩
  simp only [hγf]
  exact hli.comp _ (Fin.cast_injective h4)

end Connected

end FurtherProofs.PropertyP
