/-
A dotted circle split from the framed circles gives a map to the circle that does not lift.
-/
import Canon.Lemmas.HandleCalculus.KirbyDiagram.CircleLift
import Canon.Lemmas.HandleCalculus.KirbyDiagram.HollowExtension
import Canon.Lemmas.Kirby.SurgeryFilling
import Canon.Lemmas.Kirby.Trace
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.TubeTopology
import Canon.WRT.LinkTrace

/-!
# A dotted circle split from the framed circles

If each circle without a dot bounds a disc, not necessarily embedded, off a dotted circle, the
angle round the dot extends over the 2-handles and over the closing piece to a map of the
presented manifold to the circle, which does not lift to the line.

* `Kirby.IsDottedPresentation.exists_map_circle_no_lift`: the map.
* `Kirby.IsDottedPresentation.not_simplyConnectedSpace`: so the manifold is not simply connected.
-/

open HandleCalculus Metric Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Kirby

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

private abbrev D2 := closedBall (0 : ℂ) 1

/-- The direction of a complex number, with the value `1` at `0`. -/
private def direction (z : ℂ) : Circle :=
  if hz : z = 0 then 1 else ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [hz])⟩

/-- The value of the direction off `0`. -/
private theorem coe_direction {z : ℂ} (hz : z ≠ 0) : (direction z : ℂ) = z / (‖z‖ : ℂ) := by
  have h : direction z = ⟨z / (‖z‖ : ℂ), mem_sphere_zero_iff_norm.2 (by simp [hz])⟩ := dif_neg hz
  exact congrArg (fun u : Circle => (u : ℂ)) h

/-- The direction is continuous off `0`. -/
private theorem continuousOn_direction : ContinuousOn direction {z | z ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine IsInducing.subtypeVal.continuous_iff.2 ?_
  refine Continuous.congr (f := fun z : {z : ℂ | z ≠ 0} => (z : ℂ) / (‖(z : ℂ)‖ : ℂ))
    (continuous_subtype_val.div (Complex.continuous_ofReal.comp continuous_subtype_val.norm)
      fun z => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 z.2)) fun z => ?_
  exact (coe_direction z.2).symm

/-- The direction of a positive multiple of a point of the circle is the point. -/
private theorem direction_mul {r : ℝ} (hr : 0 < r) (u : Circle) :
    direction ((r : ℂ) * u) = u := by
  refine Subtype.ext ?_
  rw [coe_direction (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') u.coe_ne_zero), norm_mul,
    Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr.le,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]

/-- A map to the circle of `S¹ × D²` that lifts on the core extends over `D² × D²`. -/
private theorem exists_extension_handle
    (f : C(Circle × closedBall (0 : ℂ) 1, Circle)) (l : C(Circle, ℝ))
    (hl : ∀ z, Circle.exp (l z) = f (z, ⟨0, by simp⟩)) :
    ∃ F : C(closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1, Circle), ∀ a b,
      F (⟨(a : Circle), mem_closedBall_zero_iff.2 a.norm_coe.le⟩, b) = f (a, b) := by
  obtain ⟨Γ, hΓ, -⟩ := exists_lift_of_contraction
    (⟨fun q => (q.2.1, ⟨_, smul_mem_closedBall q.1 q.2.2⟩), by fun_prop⟩ :
      C(unitInterval × (Circle × closedBall (0 : ℂ) 1), _))
    f (fun q => by ext <;> simp) (l.comp ContinuousMap.fst)
    (fun q => (hl q.1).trans (congrArg f (Prod.ext rfl (Subtype.ext (by simp)))))
  let att : C(Circle × closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1 × closedBall (0 : ℂ) 1) :=
    ⟨fun p => (⟨p.1, mem_closedBall_zero_iff.2 p.1.norm_coe.le⟩, p.2), by fun_prop⟩
  have hatt : IsClosedEmbedding att := att.continuous.isClosedEmbedding fun p q h =>
    Prod.ext (Subtype.ext (congrArg (fun x => (x.1 : ℂ)) h :)) (congrArg (fun x => x.2) h :)
  obtain ⟨Ext, hExt⟩ := ContinuousMap.exists_extension hatt Γ
  refine ⟨Circle.exp.comp Ext, fun a b => ?_⟩
  show Circle.exp (Ext (att (a, b))) = _
  rw [show Ext (att (a, b)) = Γ (a, b) from DFunLike.congr_fun hExt (a, b), hΓ]

/-- Outside a tube of a knot whose closed solid torus is a round one, a point is no nearer to the
centre than the torus. -/
private theorem le_norm_of_mem_exterior {L₁ : Knot.Link (𝓡 3) S3 1} (T : Knot.Tube L₁) {a : ℂ}
    {ε : ℝ} (hT : T 0 '' (univ ×ˢ closedBall (0 : ℂ) 1) =
      {x : S3 | ‖secondCoord (x : E4) - a‖ ≤ ε}) {x : S3} (hx : x ∈ T.exterior) :
    ε ≤ ‖secondCoord (x : E4) - a‖ := by
  by_contra hlt
  obtain ⟨⟨t, v⟩, ⟨-, hv⟩, rfl⟩ := hT.symm.subset (le_of_not_ge hlt)
  have hv1 : ‖v‖ = 1 :=
    le_antisymm (mem_closedBall_zero_iff.1 hv) (T.apply_mem_exterior_iff.1 hx)
  have hc : Continuous fun s : ℝ => ‖secondCoord (T 0 (t, s • v) : E4) - a‖ :=
    ((continuous_secondCoord.comp (continuous_subtype_val.comp ((T.contMDiff 0).continuous.comp
      (continuous_const.prodMk (continuous_id.smul continuous_const))))).sub continuous_const).norm
  have hev : ∀ᶠ s in 𝓝 (1 : ℝ), ‖secondCoord (T 0 (t, s • v) : E4) - a‖ < ε :=
    hc.continuousAt.eventually_lt continuousAt_const (by simpa using lt_of_not_ge hlt)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hs := hball (y := 1 + δ / 2)
    (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos] <;> linarith)
  obtain ⟨⟨t', v'⟩, ⟨-, hv'⟩, he⟩ := hT.symm.subset hs.le
  have h1 := mem_closedBall_zero_iff.1 hv'
  rw [(T.injective he).2.1, norm_smul, hv1, mul_one, Real.norm_of_nonneg (by linarith)] at h1
  linarith

/-- The direction from a dot extends over a handle whose core bounds a disc off the dotted
component. -/
private theorem exists_extension_framed {n : ℕ} {L : Knot.Link (𝓡 3) S3 n} (T : Knot.Tube L)
    {i k : Fin n} (hik : i ≠ k) {a : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hT : T i '' (univ ×ˢ closedBall (0 : ℂ) 1) = {x : S3 | ‖secondCoord (x : E4) - a‖ ≤ ε})
    (δ : C(D2, S3))
    (hδ : ∀ θ : ℝ, δ ⟨Circle.exp θ, mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩ = L k θ)
    (hmiss : ∀ z t, δ z ≠ L i t) (att : C(Circle × D2, Circle))
    (hatt : ∀ p, att p = direction (secondCoord (attachingMap T k p : E4) - a)) :
    ∃ F : C(D2 × D2, Circle), ∀ z b,
      F (⟨(z : Circle), mem_closedBall_zero_iff.2 z.norm_coe.le⟩, b) = att (z, b) := by
  let e₁ : Fin 1 ↪ Fin n := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  let T₁ := T.sublink e₁
  let δ' : C(D2, (L.sublink e₁).complement) :=
    ⟨fun z => ⟨δ z, (Knot.Link.mem_complement _ _).2 fun _ θ => fun e => hmiss z θ e.symm⟩,
      δ.continuous.subtype_mk _⟩
  have hext : ∀ x : T₁.exterior, secondCoord ((x : S3) : E4) - a ≠ 0 := fun x h => by
    have := le_norm_of_mem_exterior T₁ hT x.2
    rw [h, norm_zero] at this
    linarith
  let G : C(D2, Circle) :=
    ⟨fun z => direction (secondCoord ((T₁.exteriorRetraction (δ' z) : S3) : E4) - a),
      continuousOn_direction.comp_continuous
        (((continuous_secondCoord.comp continuous_subtype_val).comp
          (continuous_subtype_val.comp (T₁.exteriorRetraction.continuous.comp δ'.continuous))).sub
            continuous_const) fun z => hext _⟩
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective (G ⟨0, by simp⟩)
  obtain ⟨l, hl, -⟩ := exists_lift_of_contraction
    (⟨fun q => ⟨_, smul_mem_closedBall q.1 q.2⟩, by fun_prop⟩ : C(unitInterval × D2, D2))
    G (fun z => by ext; simp) (ContinuousMap.const _ θ₀)
    (fun z => hθ₀.trans (congrArg G (by ext; simp)))
  refine exists_extension_handle att (l.comp Circle.toClosedBall) fun z => ?_
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  have h1 : attachingMap T k (Circle.exp θ, ⟨0, by simp⟩) = L k θ :=
    (attachingMap_exp T k θ _).trans (T.core k θ)
  have h2 : δ (Circle.toClosedBall (Circle.exp θ)) = L k θ := hδ θ
  have h3 : (δ' (Circle.toClosedBall (Circle.exp θ)) : S3) ∈ T₁.exterior := by
    show δ _ ∈ _
    rw [h2, ← T.core k θ]
    intro hmem
    obtain ⟨j, p, -, he⟩ := mem_iUnion.1 hmem
    exact hik (T.injective (he : T i (p.1, p.2) = T k (θ, 0))).1
  rw [ContinuousMap.comp_apply, hl, hatt, h1]
  show direction (secondCoord ((T₁.exteriorRetraction (T₁.exteriorInclusion ⟨_, h3⟩) : S3) : E4)
    - a) = _
  rw [Knot.Tube.exteriorRetraction_exteriorInclusion]
  exact congrArg (fun x : S3 => direction (secondCoord (x : E4) - a)) h2

/-- Maps on the hollow ball and on the handles that agree on the attaching regions give a map on
the hollowed trace. -/
private theorem exists_map_hollow {m : ℕ} {t : Fin m → Circle × D2 → S3}
    (htc : ∀ j, Continuous (t j)) {S : Set ℂ} {ε : ℝ}
    (ht : ∀ j p, ((t j p : S3) : E4) ∈ hollowBall S ε) (qB : C(hollowBall S ε, Circle))
    (FH : Fin m → C(D2 × D2, Circle))
    (hFH : ∀ j z b, FH j (⟨(z : Circle), mem_closedBall_zero_iff.2 z.norm_coe.le⟩, b) =
      qB ⟨_, ht j (z, b)⟩) :
    ∃ G : C(Trace.hollow t S ε, Circle), ∀ (p : closedBall (0 : E4) 1)
      (hp : (p : E4) ∈ hollowBall S ε) (hx : Trace.ball t p ∈ Trace.hollow t S ε),
        G ⟨Trace.ball t p, hx⟩ = qB ⟨p, hp⟩ := by
  classical
  let gT : closedBall (0 : E4) 1 ⊕ Fin m × D2 × D2 → Circle :=
    Sum.elim (fun p => if hp : (p : E4) ∈ hollowBall S ε then qB ⟨p, hp⟩ else 1)
      fun q => FH q.1 q.2
  let GT : Trace t → Circle := Quot.lift gT (by
    rintro _ _ ⟨i, z, b, rfl, rfl⟩
    exact (dif_pos (ht i (z, b))).trans (hFH i z b).symm)
  let B : Set (closedBall (0 : E4) 1 ⊕ Fin m × D2 × D2) :=
    Sum.inl '' {p | (p : E4) ∈ hollowBall S ε}
  have hB : IsCompact B :=
    ((isClosed_hollowBall _ _).preimage continuous_subtype_val).isCompact.image continuous_inl
  have hgT : ContinuousOn gT (B ∪ range Sum.inr) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ hB.isClosed
      (isCompact_range continuous_inr).isClosed
    · rw [continuousOn_iff_continuous_domRestrict]
      have hcs : ∀ x : B, Sum.elim (fun p : closedBall (0 : E4) 1 => (p : E4)) (fun _ => (0 : E4))
          x.1 ∈ hollowBall S ε := by
        rintro ⟨_, p, hp, rfl⟩
        exact hp
      refine Continuous.congr (f := fun x => qB ⟨_, hcs x⟩) (qB.continuous.comp
        (((continuous_subtype_val.sumElim continuous_const).comp
          continuous_subtype_val).subtype_mk hcs)) ?_
      rintro ⟨_, p, hp, rfl⟩
      show qB ⟨(p : E4), _⟩ = dite _ _ _
      rw [dif_pos (show (p : E4) ∈ hollowBall S ε from hp)]
    · refine ContinuousOn.congr (f := Sum.elim (fun _ => 1) fun q => FH q.1 q.2)
        (continuous_const.sumElim
          (continuous_prod_of_discrete_left.2 fun i => (FH i).continuous)).continuousOn ?_
      rintro _ ⟨q, rfl⟩
      rfl
  have himg : Trace.hollow t S ε = Trace.mk t '' (B ∪ range Sum.inr) :=
    Trace.hollow_eq_image t _ ε ht
  have : CompactSpace ↥(B ∪ range Sum.inr) :=
    isCompact_iff_compactSpace.1 (hB.union (isCompact_range continuous_inr))
  have := Trace.t2Space t htc
  let π : ↥(B ∪ range Sum.inr) → Trace.hollow t S ε :=
    fun z => ⟨Trace.mk t z.1, himg.symm.subset ⟨z.1, z.2, rfl⟩⟩
  have hπ : Continuous π := ((Trace.continuous_mk t).comp continuous_subtype_val).subtype_mk _
  have hπs : Function.Surjective π := fun x => by
    obtain ⟨z, hz, hzx⟩ := himg.subset x.2
    exact ⟨⟨z, hz⟩, Subtype.ext hzx⟩
  exact ⟨⟨fun x => GT x, (hπ.isClosedMap.isQuotientMap hπ hπs).continuous_iff.2
    (continuousOn_iff_continuous_domRestrict.1 hgT)⟩, fun p hp _ => dif_pos hp⟩

/-- A map on a handlebody extends over a hollow ball glued to it along its boundary. -/
private theorem exists_extension_closing {W : Type*} [TopologicalSpace W] {X : Type*}
    [TopologicalSpace X] {φ : X → W} (hφ : IsClosedEmbedding φ) (G : C(X, Circle))
    {S : Set ℂ} {ε : ℝ} (hS : IsDotConfiguration S ε) {ψ : hollowBall S ε → W}
    (hψ : IsClosedEmbedding ψ) (hun : range φ ∪ range ψ = univ)
    (hin : range φ ∩ range ψ = ψ '' {p | (p : E4) ∈ hollowSphere S ε}) :
    ∃ P : C(W, Circle), ∀ x, P (φ x) = G x := by
  classical
  let eφ := hφ.isEmbedding.toHomeomorph
  let pX : C(range φ, Circle) := ⟨fun w => G (eφ.symm w), G.continuous.comp eφ.symm.continuous⟩
  have hbd : ∀ y : hollowSphere S ε, ψ ⟨y.1, y.2.1⟩ ∈ range φ := fun y =>
    (hin.symm.subset ⟨⟨y.1, y.2.1⟩, y.2, rfl⟩).1
  obtain ⟨pY, hpY⟩ := exists_extension_hollowBall hS ⟨fun y => pX ⟨_, hbd y⟩,
    pX.continuous.comp
      ((hψ.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _)⟩
  let eψ := hψ.isEmbedding.toHomeomorph
  let P : W → Circle := fun w => if h : w ∈ range φ then pX ⟨w, h⟩ else
    if h' : w ∈ range ψ then pY (eψ.symm ⟨w, h'⟩) else 1
  have hPψ : ∀ (w : W) (h' : w ∈ range ψ), P w = pY (eψ.symm ⟨w, h'⟩) := fun w h' => by
    by_cases h : w ∈ range φ
    · obtain ⟨q, hq, rfl⟩ := hin.subset ⟨h, h'⟩
      rw [show eψ.symm ⟨ψ q, h'⟩ = q from eψ.symm_apply_apply q]
      exact (dif_pos h).trans (hpY ⟨q.1, hq⟩).symm
    · rw [show P w = _ from dif_neg h, dif_pos h']
  refine ⟨⟨P, ?_⟩, fun x => (dif_pos (mem_range_self x)).trans
    (congrArg G (eφ.symm_apply_apply x))⟩
  rw [← continuousOn_univ, ← hun]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hφ.isClosed_range hψ.isClosed_range <;>
    rw [continuousOn_iff_continuous_domRestrict]
  · exact pX.continuous.congr fun w => Eq.symm (dif_pos (α := Circle) w.2 :)
  · exact (pY.continuous.comp eψ.symm.continuous).congr fun w => (hPψ w.1 w.2).symm

/-- The point over the point `u` of the circle round the dot `a`. -/
private def dotLoop (a : ℂ) (ε : ℝ) : C(Circle, E4) :=
  ⟨fun u => overDisc (0, a + ε * u), continuous_overDisc.comp (by fun_prop)⟩

/-- The loop round a dot lies in the hollow ball. -/
private theorem dotLoop_mem {S : Set ℂ} {ε : ℝ} (hS : IsDotConfiguration S ε) {a : ℂ} (ha : a ∈ S)
    (u : Circle) : dotLoop a ε u ∈ hollowBall S ε := by
  have h1 : ‖(ε : ℂ) * u‖ = ε := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hS.2.1.le]
  refine (hollowBall_eq_image S ε).symm.subset
    ⟨(0, a + ε * u), ⟨by simp, ?_, fun b hb => ?_⟩, rfl⟩
  · refine (norm_add_le _ _).trans ?_
    rw [h1]
    exact (hS.2.2.1 a ha).le
  · by_cases hab : b = a
    · show ε ≤ ‖a + (ε : ℂ) * u - b‖
      rw [hab, add_sub_cancel_left, h1]
    · have h2 := norm_sub_le_norm_sub_add_norm_sub b (a + ε * (u : ℂ)) a
      rw [add_sub_cancel_left, h1] at h2
      show ε ≤ ‖a + (ε : ℂ) * u - b‖
      rw [norm_sub_rev]
      linarith [hS.2.2.2 b hb a ha hab]

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I 1 W] {o : Manifold.Orientation I W}
  {L : Knot.IntFramedLink (𝓡 3) S3 n} {d : Set (Fin n)}

/-- **A split dot.**  If every component without a dot bounds a disc that misses the dotted
component `i₀`, the presented manifold has a map to the circle that does not lift to the line. -/
theorem IsDottedPresentation.exists_map_circle_no_lift (h : IsDottedPresentation L d W o)
    {i₀ : Fin n} (hi₀ : i₀ ∈ d)
    (hdisc : ∀ j ∉ d, ∃ δ : C(closedBall (0 : ℂ) 1, S3),
      (∀ θ : ℝ, δ ⟨Circle.exp θ, mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩ =
        L.toLink j θ) ∧ ∀ z t, δ z ≠ L.toLink i₀ t) :
    ∃ p : C(W, Circle), ¬ ∃ Γ : C(W, ℝ), ∀ x, Circle.exp (Γ x) = p x := by
  obtain ⟨-, T, c, ε, m, f, hS, hf, hd, -, φ, g, η, hφ, -, -, -, -, -, -, hW⟩ := h
  set a := c i₀
  have ha : a ∈ c '' d := ⟨i₀, hi₀, rfl⟩
  have hfd : ∀ j, f j ∉ d := fun j => hf.subset (mem_range_self j)
  have hz : ∀ p : hollowBall (c '' d) ε, secondCoord p.1 - a ≠ 0 := fun p h => by
    have h1 := p.2.2 a ha
    rw [h, norm_zero] at h1
    linarith [hS.2.1]
  let qB : C(hollowBall (c '' d) ε, Circle) :=
    ⟨fun p => direction (secondCoord p.1 - a), continuousOn_direction.comp_continuous
      ((continuous_secondCoord.comp continuous_subtype_val).sub continuous_const) hz⟩
  let t := fun j => attachingMap T (f j)
  have ht : ∀ j p, ((t j p : S3) : E4) ∈ hollowBall (c '' d) ε := fun j p =>
    attachingMap_mem_hollowBall T (fun i hi => (hd i hi).2) (hfd j) p
  have hhandle : ∀ j, ∃ F : C(D2 × D2, Circle), ∀ z b,
      F (⟨(z : Circle), mem_closedBall_zero_iff.2 z.norm_coe.le⟩, b) = qB ⟨_, ht j (z, b)⟩ :=
    fun j => by
      obtain ⟨δ, hδ, hmiss⟩ := hdisc (f j) (hfd j)
      exact exists_extension_framed T (ne_of_mem_of_not_mem hi₀ (hfd j)) hS.2.1 (hd i₀ hi₀).2 δ hδ
        hmiss
        (qB.comp ⟨fun p => ⟨_, ht j p⟩,
          (continuous_subtype_val.comp (continuous_attachingMap T (f j))).subtype_mk _⟩)
        fun p => rfl
  choose FH hFH using hhandle
  obtain ⟨G, hG⟩ := exists_map_hollow (t := t) (fun j => continuous_attachingMap T (f j)) ht qB
    FH hFH
  obtain ⟨p, hp⟩ : ∃ p : C(W, Circle), ∀ x, p (φ x) = G x := by
    rcases hW with ⟨hun, -⟩ | ⟨-, S', ε', ψ, hS', hψ, hun, -, hin, -⟩
    · let e := hφ.isEmbedding.toHomeomorph
      exact ⟨⟨fun w => G (e.symm ⟨w, hun.symm.subset trivial⟩), G.continuous.comp
        (e.symm.continuous.comp (continuous_id.subtype_mk _))⟩,
        fun x => congrArg G (e.symm_apply_apply x)⟩
    · exact exists_extension_closing hφ G hS' hψ hun hin
  refine ⟨p, fun ⟨Γ, hΓ⟩ => ?_⟩
  have hv := dotLoop_mem hS ha
  let x : C(Circle, Trace.hollow t (c '' d) ε) :=
    ⟨fun u => ⟨Trace.ball t ⟨dotLoop a ε u, mem_closedBall_zero_iff.2 (hv u).1⟩, fun q hq => by
      rw [Trace.ball_injective t hq]; exact hv u⟩,
      ((Trace.continuous_ball t).comp ((dotLoop a ε).continuous.subtype_mk _)).subtype_mk _⟩
  refine Circle.not_exists_continuous_section_exp ⟨fun u => Γ (φ (x u)),
    Γ.continuous.comp (hφ.continuous.comp x.continuous), fun u => ?_⟩
  refine ((hΓ _).trans ((hp _).trans
    (hG ⟨dotLoop a ε u, mem_closedBall_zero_iff.2 (hv u).1⟩ (hv u) (x u).2))).trans ?_
  show direction (secondCoord (dotLoop a ε u) - a) = u
  rw [show secondCoord (dotLoop a ε u) = a + ε * u from rfl, add_sub_cancel_left,
    direction_mul hS.2.1]

/-- A manifold presented by a link with a dotted component split from the framed ones is not
simply connected. -/
theorem IsDottedPresentation.not_simplyConnectedSpace (h : IsDottedPresentation L d W o)
    [LocallyPathConnectedSpace W] {i₀ : Fin n} (hi₀ : i₀ ∈ d)
    (hdisc : ∀ j ∉ d, ∃ δ : C(closedBall (0 : ℂ) 1, S3),
      (∀ θ : ℝ, δ ⟨Circle.exp θ, mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩ =
        L.toLink j θ) ∧ ∀ z t, δ z ≠ L.toLink i₀ t) :
    ¬ SimplyConnectedSpace W := fun hW => by
  obtain ⟨p, hp⟩ := h.exists_map_circle_no_lift hi₀ hdisc
  obtain ⟨x₀⟩ := h.nonempty
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (p x₀)
  obtain ⟨Γ, ⟨-, hΓ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts p x₀ θ hθ
  exact hp ⟨Γ, fun x => congr_fun hΓ x⟩

end Kirby
