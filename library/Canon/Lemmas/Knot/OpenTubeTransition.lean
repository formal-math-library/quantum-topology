/-
Two open tubes around one core: the change of coordinates near the core.
-/
import Canon.Knot.SolidTorusOrientation
import Canon.Lemmas.Knot.OpenTubeMeridian
import Canon.Lemmas.Topology.CircleWindingComp
import Canon.Lemmas.Topology.LocalDegreeFibred
import Canon.Lemmas.Topology.LocalDegreeTransport
import Canon.Lemmas.Topology.AnnulusCore

/-!
# Two open tubes around one core

Let `ν` and `ν'` be open embeddings of `S¹ × ℂ` with the same core map. Near the core `ν'` is
`ν ∘ G` for a map `G` that fixes the core and takes the other points off it. The direction of the
plane coordinate of `G` on a small torus gives a fibred self-map of the torus.

* `Knot.OpenTube.exists_transition`: the change of coordinates.
* `Knot.OpenTube.exists_fibred_homotopic`: off the core, the boundary torus of `ν'` is homotopic
  to that of `ν` composed with a fibred self-map of the torus.
* `Knot.OpenTube.degree_transition_ne_neg_one`: if both tubes preserve orientation in the
  3-sphere, the degree of this self-map on a fibre is not `-1`.
-/

open Set Metric Filter Topology
open scoped Real ComplexConjugate

noncomputable section

namespace Knot.OpenTube

variable {M : Type*} [TopologicalSpace M] {ν ν' : Circle × ℂ → M}

/-- Near the common core the second tube is the first after a change of coordinates that fixes
the core and takes the other points off it. -/
theorem exists_transition (hν : IsOpenEmbedding ν) (hν' : IsOpenEmbedding ν')
    (hcore : ∀ z, ν (z, 0) = ν' (z, 0)) :
    ∃ G : Circle × ℂ → Circle × ℂ, ∃ ε : ℝ, 0 < ε ∧ ContinuousOn G {q | ‖q.2‖ < ε} ∧
      (∀ q, ‖q.2‖ < ε → ν (G q) = ν' q) ∧ (∀ z, G (z, 0) = (z, 0)) ∧
      ∀ q, ‖q.2‖ < ε → q.2 ≠ 0 → (G q).2 ≠ 0 := by
  let P := hν.toOpenPartialHomeomorph ν
  have hP : ∀ x, P.symm (ν x) = x := fun x => hν.toOpenPartialHomeomorph_left_inv ν
  have hW : IsOpen (ν' ⁻¹' range ν) := hν.isOpen_range.preimage hν'.continuous
  have hsub : (univ : Set Circle) ×ˢ ({0} : Set ℂ) ⊆ ν' ⁻¹' range ν := by
    rintro ⟨z, w⟩ ⟨-, hw⟩
    obtain rfl : w = 0 := hw
    exact ⟨(z, 0), hcore z⟩
  obtain ⟨U, V, -, hV, hU, h0, hUV⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hW hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV 0 (h0 rfl)
  have hmem : ∀ q : Circle × ℂ, ‖q.2‖ < ε → ν' q ∈ range ν := fun q hq =>
    hUV ⟨hU trivial, hball (mem_ball_zero_iff.2 hq)⟩
  have hG : ∀ q, ‖q.2‖ < ε → ν (P.symm (ν' q)) = ν' q := fun q hq => by
    obtain ⟨x, hx⟩ := hmem q hq
    rw [← hx, hP]
  refine ⟨fun q => P.symm (ν' q), ε, hε, ?_, hG, fun z => ?_, fun q hq hq0 h => hq0 ?_⟩
  · refine (P.continuousOn_symm.comp hν'.continuous.continuousOn fun q hq => ?_)
    show ν' q ∈ P.target
    rw [hν.toOpenPartialHomeomorph_target ν]
    exact hmem q hq
  · show P.symm (ν' (z, 0)) = (z, 0)
    rw [← hcore, hP]
  · have h1 : P.symm (ν' q) = ((P.symm (ν' q)).1, 0) := Prod.ext rfl h
    have h2 : ν' ((P.symm (ν' q)).1, 0) = ν' q := by
      rw [← hcore, ← h1, hG q hq]
    exact (congrArg Prod.snd (hν'.injective h2)).symm

/-- Off the core, the boundary torus of the second tube is homotopic to that of the first
composed with a fibred self-map of the torus whose degree on a fibre is that of the change of
coordinates. -/
theorem exists_fibred_homotopic {K : Set M} (hν : IsOpenEmbedding ν) (hν' : IsOpenEmbedding ν')
    (hK : ν '' {q | q.2 = 0} = K) (hK' : ν' '' {q | q.2 = 0} = K)
    {G : Circle × ℂ → Circle × ℂ} {ε r : ℝ} (hr : 0 < r) (hrε : r < ε)
    (hGc : ContinuousOn G {q | ‖q.2‖ < ε}) (hG : ∀ q, ‖q.2‖ < ε → ν (G q) = ν' q)
    (hG0 : ∀ z, G (z, 0) = (z, 0)) (hGne : ∀ q, ‖q.2‖ < ε → q.2 ≠ 0 → (G q).2 ≠ 0)
    (T T' : C(Circle × Circle, ↥Kᶜ)) (hT : ∀ p, (T p : M) = ν (p.1, (p.2 : ℂ)))
    (hT' : ∀ p, (T' p : M) = ν' (p.1, (p.2 : ℂ))) :
    ∃ D : C(Circle, Circle), (∀ u, D u = Jordan.dir (G (1, r * u)).2) ∧
      ∃ Φ : C(Circle × Circle, Circle × Circle), Φ (1, 1) = (1, 1) ∧ (∀ p, (Φ p).1 = p.1) ∧
        Circle.degree ⟨fun w => (Φ (1, w)).2, by fun_prop⟩ = Circle.degree D ∧
        (T.comp Φ).Homotopic T' := by
  have hoff : ∀ q : Circle × ℂ, q.2 ≠ 0 → ν q ∈ Kᶜ := fun q hq h => by
    rw [← hK] at h
    exact apply_notMem_core hν.injective hq h
  have hoff' : ∀ q : Circle × ℂ, q.2 ≠ 0 → ν' q ∈ Kᶜ := fun q hq h => by
    rw [← hK'] at h
    exact apply_notMem_core hν'.injective hq h
  have hnorm : ∀ (s : ℝ) (w : Circle), 0 ≤ s → ‖(s : ℂ) * w‖ = s := fun s w hs => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs, Circle.norm_coe, mul_one]
  have hrw : ∀ w : Circle, ‖(r : ℂ) * w‖ < ε ∧ (r : ℂ) * w ≠ 0 := fun w =>
    ⟨by rw [hnorm r w hr.le]; exact hrε, mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne')
      (Circle.coe_ne_zero w)⟩
  let B : C(Circle × Circle, ℂ) := ⟨fun p => (G (p.1, (r : ℂ) * p.2)).2,
    continuous_snd.comp (hGc.comp_continuous (by fun_prop) fun p => (hrw p.2).1)⟩
  have hB : ∀ p, B p ≠ 0 := fun p => hGne _ (hrw p.2).1 (hrw p.2).2
  let d : C(Circle × Circle, Circle) :=
    ⟨fun p => Jordan.dir (B p), Jordan.continuousOn_dir.comp_continuous B.continuous hB⟩
  obtain ⟨a, ha⟩ := Circle.exp_surjective (d (1, 1))
  let Φ : C(Circle × Circle, Circle × Circle) :=
    ⟨fun p => (p.1, Circle.exp (-a) * d p), by fun_prop⟩
  refine ⟨d.comp ⟨fun u => (1, u), by fun_prop⟩, fun u => rfl, Φ, Prod.ext rfl ?_, fun p => rfl,
    Circle.degree_eq_of_homotopic ⟨⟨⟨fun x => Circle.exp (-((1 - (x.1 : ℝ)) * a)) * d (1, x.2),
      by fun_prop⟩, fun u => by simp [Φ], fun u => by simp⟩⟩, ?_⟩
  · show Circle.exp (-a) * d (1, 1) = 1
    rw [← ha, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero]
  -- first the radius of the second tube shrinks, then its circle coordinate straightens, then
  -- the plane coordinate is pushed to the unit circle, and last the base point is turned back
  have hpos : ∀ (s : unitInterval) (c : ℝ), 0 < c → 0 < (1 - (s : ℝ)) + s * c := fun s c hc => by
    rcases s.2.2.lt_or_eq with h | h
    · nlinarith [s.2.1]
    · rw [h]; linarith
  let T₁ : C(Circle × Circle, ↥Kᶜ) :=
    ⟨fun p => ⟨ν' (p.1, (r : ℂ) * p.2), hoff' _ (hrw p.2).2⟩,
      (hν'.continuous.comp (by fun_prop)).subtype_mk _⟩
  let T₂ : C(Circle × Circle, ↥Kᶜ) :=
    ⟨fun p => ⟨ν (p.1, B p), hoff _ (hB p)⟩, (hν.continuous.comp (by fun_prop)).subtype_mk _⟩
  let T₃ : C(Circle × Circle, ↥Kᶜ) :=
    ⟨fun p => ⟨ν (p.1, (d p : ℂ)), hoff _ (Circle.coe_ne_zero _)⟩,
      (hν.continuous.comp (by fun_prop)).subtype_mk _⟩
  have h₁ : T'.Homotopic T₁ := by
    refine ⟨⟨⟨fun x => ⟨ν' (x.2.1, ((1 - (x.1 : ℝ)) + x.1 * r : ℝ) * (x.2.2 : ℂ)),
      hoff' _ (mul_ne_zero (Complex.ofReal_ne_zero.2 (hpos _ _ hr).ne') (Circle.coe_ne_zero _))⟩,
        (hν'.continuous.comp (by fun_prop)).subtype_mk _⟩, fun p => Subtype.ext ?_,
        fun p => Subtype.ext ?_⟩⟩
    · show ν' _ = (T' p : M)
      rw [hT']
      simp
    · show ν' _ = ν' _
      simp
  have h₂ : T₁.Homotopic T₂ := by
    have hle : ∀ x : unitInterval × Circle × Circle,
        ‖((1 - (x.1 : ℝ)) : ℝ) * ((r : ℂ) * x.2.2)‖ < ε := fun x => by
      rw [← mul_assoc, ← Complex.ofReal_mul,
        hnorm _ _ (mul_nonneg (sub_nonneg.2 x.1.2.2) hr.le)]
      nlinarith [x.1.2.1, x.1.2.2]
    let A : C(unitInterval × Circle × Circle, Circle) :=
      ⟨fun x => (G (x.2.1, ((1 - (x.1 : ℝ)) : ℝ) * ((r : ℂ) * x.2.2))).1,
        continuous_fst.comp (hGc.comp_continuous (by fun_prop) hle)⟩
    refine ⟨⟨⟨fun x => ⟨ν (A x, B x.2), hoff _ (hB _)⟩,
      (hν.continuous.comp (by fun_prop)).subtype_mk _⟩, fun p => Subtype.ext ?_,
        fun p => Subtype.ext ?_⟩⟩
    · show ν ((G (p.1, ((1 - ((0 : unitInterval) : ℝ)) : ℝ) * ((r : ℂ) * p.2))).1,
        (G (p.1, (r : ℂ) * p.2)).2) = ν' (p.1, (r : ℂ) * p.2)
      rw [Icc.coe_zero, sub_zero, Complex.ofReal_one, one_mul]
      exact hG _ (hrw p.2).1
    · show ν ((G (p.1, ((1 - ((1 : unitInterval) : ℝ)) : ℝ) * ((r : ℂ) * p.2))).1, B p) =
        ν (p.1, B p)
      rw [Icc.coe_one, sub_self, Complex.ofReal_zero, zero_mul, hG0]
  have h₃ : T₂.Homotopic T₃ := by
    refine ⟨⟨⟨fun x => ⟨ν (x.2.1, ((1 - (x.1 : ℝ)) + x.1 * ‖B x.2‖⁻¹ : ℝ) * B x.2),
      hoff _ (mul_ne_zero (Complex.ofReal_ne_zero.2
        (hpos _ _ (inv_pos.2 (norm_pos_iff.2 (hB _)))).ne') (hB _))⟩,
      (hν.continuous.comp ?_).subtype_mk _⟩, fun p => Subtype.ext ?_, fun p => Subtype.ext ?_⟩⟩
    · have hi : Continuous fun x : unitInterval × Circle × Circle => ‖B x.2‖⁻¹ :=
        (B.continuous.comp continuous_snd).norm.inv₀ fun x => norm_ne_zero_iff.2 (hB x.2)
      fun_prop
    · show ν _ = ν (p.1, B p)
      simp
    · show ν _ = ν (p.1, (Jordan.dir (B p) : ℂ))
      rw [Jordan.coe_dir (hB p)]
      simp [div_eq_inv_mul]
  have h₄ : T₃.Homotopic (T.comp Φ) := by
    refine ⟨⟨⟨fun x => ⟨ν (x.2.1, ((Circle.exp (-((x.1 : ℝ) * a)) * d x.2 : Circle) : ℂ)),
      hoff _ (Circle.coe_ne_zero _)⟩, (hν.continuous.comp (by fun_prop)).subtype_mk _⟩,
        fun p => Subtype.ext ?_, fun p => Subtype.ext ?_⟩⟩
    · show ν _ = ν _
      simp
    · show ν _ = (T (Φ p) : M)
      rw [hT]
      simp [Φ]
  exact (((h₁.trans h₂).trans h₃).trans h₄).symm

end Knot.OpenTube

namespace Knot.OpenTube

variable {ν ν' : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- Coordinates of `ℝ⁴`: the plane of the last two, then the first two. -/
private theorem exists_coneCoordinates :
    ∃ L : (ℂ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4), ∀ q,
      L q 0 = q.2.1 ∧ L q 1 = q.2.2 ∧ L q 2 = q.1.re ∧ L q 3 = q.1.im :=
  ⟨({ toFun := fun q => !₂[q.2.1, q.2.2, q.1.re, q.1.im]
      invFun := fun v => (⟨v 2, v 3⟩, v 0, v 1)
      map_add' := fun q q' => by ext i; fin_cases i <;> simp
      map_smul' := fun c q => by ext i; fin_cases i <;> simp
      left_inv := fun q => by simp
      right_inv := fun v => by ext i; fin_cases i <;> simp } :
        (ℂ × ℝ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4)).toContinuousLinearEquiv,
    fun q => ⟨by simp, by simp, by simp, by simp⟩⟩

/-- Between two orientation-preserving tubes around one core in the 3-sphere the change of
coordinates does not have degree `-1` on the circles around the core. -/
theorem degree_transition_ne_neg_one (hν : IsOpenEmbedding ν)
    (hν' : IsOpenEmbedding ν')
    (hor : PreservesOrientation fun p => ν (p.1, (p.2 : ℂ)))
    (hor' : PreservesOrientation fun p => ν' (p.1, (p.2 : ℂ)))
    {G : Circle × ℂ → Circle × ℂ} {ε r : ℝ} (hr : 0 < r) (hrε : r < ε)
    (hGc : ContinuousOn G {q | ‖q.2‖ < ε}) (hG : ∀ q, ‖q.2‖ < ε → ν (G q) = ν' q)
    (hG0 : ∀ z, G (z, 0) = (z, 0)) (hGne : ∀ q, ‖q.2‖ < ε → q.2 ≠ 0 → (G q).2 ≠ 0)
    (D : C(Circle, Circle)) (hD : ∀ u, D u = Jordan.dir (G (1, r * u)).2) :
    Circle.degree D ≠ -1 := by
  intro hdeg
  obtain ⟨L, hL⟩ := exists_coneCoordinates
  let p₀ : ℂ × ℝ × ℝ := (0, 1, 0)
  -- the two cone maps, in these coordinates, have local degree one over the core
  let c : (Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ℂ × ℝ × ℝ → ℂ × ℝ × ℝ :=
    fun f q => L.symm (q.2.1 • (f (Circle.exp q.2.2, q.1) : EuclideanSpace ℝ (Fin 4)))
  have hc : ∀ f : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      PreservesOrientation (fun p => f (p.1, (p.2 : ℂ))) →
      IsOrientationPreservingAt (c f) p₀ := fun f hf => by
    have h := (hf (L p₀) (by rw [(hL p₀).1]; exact one_pos)
      (by rw [(hL p₀).2.2.1, (hL p₀).2.2.2]; simp [p₀])).conj L.symm
    rw [L.symm_apply_apply] at h
    refine h.congr ?_
    have hn : ∀ᶠ q : ℂ × ℝ × ℝ in 𝓝 p₀, ‖q.1‖ < 1 :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (show ‖p₀.1‖ < 1 by simp [p₀])
    filter_upwards [hn] with q hq
    have e : (⟨L q 2, L q 3⟩ : ℂ) = q.1 := by rw [(hL q).2.2.1, (hL q).2.2.2]
    simp only [Function.comp_apply, ContinuousLinearEquiv.symm_symm, (hL q).1, (hL q).2.1, e, c,
      discPoint, max_eq_left hq.le, Complex.ofReal_one, div_one]
  let Ψ : ℂ × ℝ × ℝ → ℂ × ℝ × ℝ := fun q =>
    ((G (Circle.exp q.2.2, q.1)).2, q.2.1, Complex.arg ((G (Circle.exp q.2.2, q.1)).1 : ℂ))
  have hΨ0 : Ψ p₀ = p₀ := by simp [Ψ, p₀, hG0]
  let O : Set (ℂ × ℝ × ℝ) := {q | ‖q.1‖ < ε}
  have hO : IsOpen O := isOpen_lt (by fun_prop) continuous_const
  have hGq : ContinuousOn (fun q : ℂ × ℝ × ℝ => G (Circle.exp q.2.2, q.1)) O :=
    hGc.comp (by fun_prop) fun q hq => hq
  let O' : Set (ℂ × ℝ × ℝ) :=
    O ∩ (fun q => ((G (Circle.exp q.2.2, q.1)).1 : ℂ)) ⁻¹' Complex.slitPlane
  have hO' : IsOpen O' :=
    ((continuous_subtype_val.comp continuous_fst).comp_continuousOn hGq).isOpen_inter_preimage hO
      Complex.isOpen_slitPlane
  have hp₀ : p₀ ∈ O' := ⟨by simp [O, p₀, hr.trans hrε], by simp [p₀, hG0, Complex.one_mem_slitPlane]⟩
  have hΨc : ContinuousOn Ψ O' := fun q hq => by
    have h1 : ContinuousAt (fun q : ℂ × ℝ × ℝ => G (Circle.exp q.2.2, q.1)) q :=
      hGq.continuousAt (hO.mem_nhds hq.1)
    have h2 : ContinuousAt Complex.arg ((G (Circle.exp q.2.2, q.1)).1 : ℂ) :=
      Complex.continuousAt_arg hq.2
    exact (h1.snd.prodMk (continuous_snd.fst.continuousAt.prodMk
      (ContinuousAt.comp (g := Complex.arg) h2
        (continuous_subtype_val.continuousAt.comp h1.fst)))).continuousWithinAt
  have hcomp : ∀ q ∈ O, c ν (Ψ q) = c ν' q := fun q hq => by
    show L.symm (q.2.1 • ((ν (Circle.exp (Complex.arg ((G (Circle.exp q.2.2, q.1)).1 : ℂ)),
      (G (Circle.exp q.2.2, q.1)).2)) : EuclideanSpace ℝ (Fin 4))) = _
    rw [Circle.exp_arg, Prod.mk.eta, hG _ (show ‖(Circle.exp q.2.2, q.1).2‖ < ε from hq)]
  -- the cone map of the first tube is injective near the core
  let U : Set (ℂ × ℝ × ℝ) := {q | 0 < q.2.1} ∩ {q | q.2.2 ∈ Ioo (-π) π}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop))
  have hp₀U : p₀ ∈ U := ⟨show (0 : ℝ) < 1 from one_pos,
    show (0 : ℝ) ∈ Ioo (-π) π from ⟨by simp [Real.pi_pos], Real.pi_pos⟩⟩
  have hinj : ∀ f : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Function.Injective f →
      InjOn (c f) U := fun f hf q hq q' hq' e => by
    have e' := L.symm.injective e
    have hn := congrArg norm e'
    rw [norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, mul_one,
      Real.norm_of_nonneg hq.1.le, Real.norm_of_nonneg hq'.1.le] at hn
    rw [hn] at e'
    have e'' := hf (Subtype.ext (smul_right_injective _ hq'.1.ne' e'))
    refine Prod.ext (congrArg Prod.snd e'') (Prod.ext hn ?_)
    have h1 := congrArg (fun x : Circle × ℂ => Complex.arg (x.1 : ℂ)) e''
    simpa only [Circle.arg_exp hq.2.1 hq.2.2.le, Circle.arg_exp hq'.2.1 hq'.2.2.le] using h1
  have hcc : ∀ f : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Continuous f →
      Continuous (c f) := fun f hf =>
    L.symm.continuous.comp ((continuous_snd.fst).smul
      (continuous_subtype_val.comp (hf.comp (by fun_prop))))
  have hev : ∀ᶠ q in 𝓝 p₀, q ∈ O' := hO'.mem_nhds hp₀
  have hΨat : ContinuousAt Ψ p₀ := hΨc.continuousAt hev
  have hΨpos : IsOrientationPreservingAt Ψ p₀ :=
    IsOrientationPreservingAt.of_comp_left (g := c ν)
      ((hc ν' hor').congr (hev.mono fun q hq => (hcomp q hq.1).symm))
      (by rw [hΨ0]; exact hc ν hor) hU (hcc ν hν.continuous).continuousOn (hinj ν hν.injective)
      (by rw [hΨ0]; exact hp₀U) hΨat
  have hΨinj : InjOn Ψ (O' ∩ U) := fun q hq q' hq' e =>
    hinj ν' hν'.injective hq.2 hq'.2 (by rw [← hcomp q hq.1.1, ← hcomp q' hq'.1.1, e])
  -- reflecting the plane coordinate would give local degree one as well
  let R : ℂ × ℝ × ℝ →L[ℝ] ℂ × ℝ × ℝ :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).prodMap (ContinuousLinearMap.id ℝ (ℝ × ℝ))
  have hRdet : R.det < 0 := by
    show LinearMap.det
      ((Complex.conjAe.toLinearMap : ℂ →ₗ[ℝ] ℂ).prodMap (LinearMap.id : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)) < 0
    rw [LinearMap.det_prodMap, Complex.det_conjAe, LinearMap.det_id]
    norm_num
  refine not_isOrientationPreservingAt_of_hasFDerivAt_of_det_neg (R.hasFDerivAt (x := Ψ p₀))
    hRdet (IsOrientationPreservingAt.of_comp_right (f := Ψ) ?_ hΨpos (hO'.inter hU)
      (hΨc.mono inter_subset_left) hΨinj ⟨hp₀, hp₀U⟩)
  refine isOrientationPreservingAt_of_fibred ?_ ?_ ?_ ?_
  · filter_upwards [hev] with q hq
    exact R.continuous.continuousAt.comp (hΨc.continuousAt (hO'.mem_nhds hq))
  · filter_upwards [hev] with q hq h
    change conj (G (Circle.exp q.2.2, q.1)).2 = conj (G (Circle.exp p₀.2.2, p₀.1)).2 at h
    rw [show p₀.1 = 0 from rfl, hG0, (starRingEnd ℂ).injective.eq_iff] at h
    by_contra h0
    exact hGne (Circle.exp q.2.2, q.1) hq.1 h0 h
  · -- on the plane through the core the reflected map winds once positively
    show IsOrientationPreservingAt
      (fun w : ℂ => conj (G (Circle.exp p₀.2.2, w)).2) p₀.1
    have hz : G (1, 0) = (1, 0) := hG0 1
    refine Complex.isOrientationPreservingAt_of_homotopic_id_circle (f := Circle.invMap.comp D)
      hr hrε ?_ ?_ (fun u => ?_) (Circle.homotopic_of_degree_eq ?_)
    · simp only [p₀, Circle.exp_zero]
      refine Complex.continuous_conj.comp_continuousOn (continuous_snd.comp_continuousOn
        (hGc.comp (by fun_prop) fun w hw => ?_))
      rw [mem_ball_zero_iff] at hw
      exact hw
    · rintro y ⟨hy, hy0⟩ h
      simp only [p₀, Circle.exp_zero, hz, (starRingEnd ℂ).injective.eq_iff] at h
      exact hGne (1, y) (mem_ball_zero_iff.1 hy) hy0 h
    · have hne : (G (1, (r : ℂ) * u)).2 ≠ 0 := hGne _
        (show ‖(r : ℂ) * u‖ < ε by simpa [abs_of_pos hr, Circle.norm_coe] using hrε)
        (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _))
      simp only [p₀, Circle.exp_zero, zero_add, hz, map_zero, sub_zero, ContinuousMap.comp_apply,
        Circle.invMap_apply, Circle.coe_inv_eq_conj, hD, Complex.norm_conj]
      conv_lhs => rw [← Jordan.norm_mul_dir hne]
      simp
    · rw [Circle.degree_id, Circle.degree_comp, hdeg]
      have h1 : Circle.degree Circle.invMap = -1 := by
        rw [show Circle.invMap = ⟨fun z : Circle => z ^ (-1 : ℤ), continuous_zpow (-1)⟩ from
          ContinuousMap.ext fun z => (zpow_neg_one z).symm, Circle.degree_zpow]
      rw [h1]
      norm_num
  · -- on the core the map is the identity
    refine (isOrientationPreservingAt_id _).congr ?_
    have hI : ∀ᶠ y : ℝ × ℝ in 𝓝 p₀.2, y.2 ∈ Ioo (-π) π :=
      (isOpen_Ioo.preimage continuous_snd).mem_nhds ⟨by simp [p₀, Real.pi_pos],
        by simp [p₀, Real.pi_pos]⟩
    filter_upwards [hI] with y hy
    show y = (y.1, Complex.arg ((G (Circle.exp y.2, (0 : ℂ))).1 : ℂ))
    rw [hG0, Circle.arg_exp hy.1 hy.2.le]

end Knot.OpenTube

end
