/-
Standard Morse functions on surface bordisms: the version of the proofs and the official one.
-/
import Canon.Lemmas.Bordism.MorseChart
import Canon.Lemmas.Links2.Proofs.Morse.Adapted
import Canon.Other.Proofs.Lemmas.TQFT.Surface.Straighten

/-!
# Standard Morse functions on surface bordisms

The proofs cut a surface bordism along the levels of a standard Morse function: an adapted Morse
function that is the collar coordinate near both ends and a signed sum of squares, in positive
coordinates, near each critical point.  The official notion is that of an adapted Morse function.
A standard Morse function is an official one with the given values near the two ends; the last
condition holds for all of them, by the lemma of Morse.

## Main results

* `Published2.Links.Morse.isStandardMorse_iff`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open BordismB.ClosedOrientedManifold (ofOther)

noncomputable section

namespace Published2.Links.Morse

open Bordism

variable {X Y : Canon.ClosedOrientedManifold 1}

/-- A smooth chart of the complex plane onto an open part of a bordism, read in real coordinates, is
a local diffeomorphism of the plane. -/
private theorem isLocalDiffeomorphAt_plane {W : Canon.Bordism X Y}
    {χ : OpenPartialHomeomorph (official W).carrier ℂ}
    (h : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ χ χ.source)
    (h' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ χ.symm χ.target) {q : ℝ × ℝ}
    (hq : Complex.equivRealProdCLM.symm q ∈ χ.target) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (Canon.collarModel 1) ∞
      ((officialPoint W).symm ∘ χ.symm ∘ Complex.equivRealProdCLM.symm) q := by
  let L := Complex.equivRealProdCLM.symm
  let e : OpenPartialHomeomorph (ℝ × ℝ) (official W).carrier :=
    L.toHomeomorph.toOpenPartialHomeomorph.trans χ.symm
  have he : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ e e.source :=
    Canon.contMDiffOn_plane_iff.2 (h'.comp (L : ℝ × ℝ →L[ℝ] ℂ).contDiff.contMDiff.contMDiffOn
      fun q hq => hq.2)
  have he' : ContMDiffOn (𝓡∂ 2) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ e.symm e.target :=
    Canon.contMDiffOn_to_plane_iff.2 ((L.symm : ℂ →L[ℝ] ℝ × ℝ).contDiff.contMDiff.comp_contMDiffOn
      (h.mono fun x hx => hx.1))
  have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ e q :=
    Manifold.isLocalDiffeomorphAt_of_contMDiffOn he he' ⟨mem_univ _, hq⟩
  exact h1.comp _ _ ((officialDiffeomorph W).symm.isLocalDiffeomorph _)

/-- The reflection of the plane in the second axis. -/
private def reflection : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)

/-- The reflection of the plane is a local diffeomorphism. -/
private theorem isLocalDiffeomorphAt_reflection (q : ℝ × ℝ) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ reflection q := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact reflection.toDiffeomorph.isLocalDiffeomorph q

/-- The reflection of the plane reverses its orientation. -/
private theorem reverses_reflection (q : ℝ × ℝ) :
    Canon.PreservesOrientationAt Canon.TQFT.planeOrientation (-Canon.TQFT.planeOrientation)
      reflection q := by
  have hdet : LinearMap.det ((reflection : ℝ × ℝ →L[ℝ] ℝ × ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) < 0 := by
    have h : ((reflection : ℝ × ℝ →L[ℝ] ℝ × ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) =
        LinearMap.prodMap (-LinearMap.id) LinearMap.id := rfl
    rw [h, LinearMap.det_prodMap, LinearMap.det_id, mul_one, ← neg_one_smul ℝ LinearMap.id,
      LinearMap.det_smul]
    simp
  have h := Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg
    (o := Manifold.Orientation.ofOther Canon.TQFT.planeOrientation)
    (o₂ := Manifold.Orientation.ofOther Canon.TQFT.planeOrientation) (f := reflection) (x := q)
    rfl rfl (D := (reflection : ℝ × ℝ →L[ℝ] ℝ × ℝ)) (by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
      exact reflection.fderiv) hdet
  exact (Manifold.Orientation.preservesAt_iff_other _ _ _ _).1 h

/-- The official Morse chart at a critical point, read in positive real coordinates. -/
private theorem exists_quadratic (W : Canon.Bordism X Y) {g : (official W).carrier → ℝ}
    (h : (official W).IsMorseOn g 0 1) {z : W.carrier}
    (hz : Manifold.IsCriticalPoint (𝓡∂ 2) g (officialPoint W z)) :
    ∃ (r : ℝ) (φ : ℝ × ℝ → W.carrier) (σ τ : ℝ), 0 < r ∧ (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
      φ (0, 0) = z ∧ InjOn φ (Metric.ball 0 r) ∧
      IsLocalDiffeomorphOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (Canon.collarModel 1) ∞ φ (Metric.ball 0 r) ∧
      (∀ q ∈ Metric.ball (0 : ℝ × ℝ) r,
        Canon.PreservesOrientationAt Canon.TQFT.planeOrientation W.orientation φ q) ∧
      ∀ q ∈ Metric.ball (0 : ℝ × ℝ) r,
        g (officialPoint W (φ q)) = g (officialPoint W z) + σ * q.1 ^ 2 + τ * q.2 ^ 2 := by
  obtain ⟨χ, σ, τ, r, hp, hχ, hr, ht, -, hs, hs', hσ, hτ, -, hq, -⟩ := h.exists_morseChart hz
  let L := Complex.equivRealProdCLM.symm
  let P : ℝ × ℝ → W.carrier := (officialPoint W).symm ∘ χ.symm ∘ L
  have hL : ∀ q ∈ Metric.ball (0 : ℝ × ℝ) (r / 2), L q ∈ χ.target := fun q hq => by
    rw [ht, mem_ball_zero_iff]
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hq
    calc ‖L q‖ ≤ |(L q).re| + |(L q).im| := Complex.norm_le_abs_re_add_abs_im _
      _ < r := by
        have h1 : |(L q).re| < r / 2 := hq.1
        have h2 : |(L q).im| < r / 2 := hq.2
        linarith
  have hP : ∀ q ∈ Metric.ball (0 : ℝ × ℝ) (r / 2),
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (Canon.collarModel 1) ∞ P q := fun q hq =>
    isLocalDiffeomorphAt_plane hs hs' (hL q hq)
  have hinj : InjOn P (Metric.ball 0 (r / 2)) := fun q hq q' hq' e =>
    L.injective (χ.symm.injOn (hL q hq) (hL q' hq') ((officialPoint W).symm.injective e))
  have h0 : P (0, 0) = z := by
    have : χ.symm (L (0, 0)) = officialPoint W z := by
      rw [show L (0, 0) = 0 from map_zero L, ← hχ, χ.left_inv hp]
    exact (congrArg _ this).trans ((officialPoint W).symm_apply_apply z)
  have hv : ∀ q ∈ Metric.ball (0 : ℝ × ℝ) (r / 2),
      g (officialPoint W (P q)) = g (officialPoint W z) + σ * q.1 ^ 2 + τ * q.2 ^ 2 := fun q hq' =>
    (congrArg g ((officialPoint W).apply_symm_apply _)).trans (hq _ (hL q hq'))
  have hpos : 0 < r / 2 := half_pos hr
  have hconn : IsPreconnected (Metric.ball (0 : ℝ × ℝ) (r / 2)) :=
    (convex_ball _ _).isPreconnected
  have hball : ∀ q, reflection q ∈ Metric.ball (0 : ℝ × ℝ) (r / 2) ↔
      q ∈ Metric.ball (0 : ℝ × ℝ) (r / 2) := fun q => by
    rw [mem_ball_zero_iff, mem_ball_zero_iff, Prod.norm_def, Prod.norm_def]
    exact iff_of_eq (congrArg (fun t => max t ‖q.2‖ < r / 2) (norm_neg q.1))
  have key : ∀ φ : ℝ × ℝ → W.carrier, (∀ q ∈ Metric.ball (0 : ℝ × ℝ) (r / 2),
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (Canon.collarModel 1) ∞ φ q) →
      Canon.PreservesOrientationAt Canon.TQFT.planeOrientation W.orientation φ 0 →
      ∀ q ∈ Metric.ball (0 : ℝ × ℝ) (r / 2),
        Canon.PreservesOrientationAt Canon.TQFT.planeOrientation W.orientation φ q :=
    fun φ hφ ho q hq => ho.of_isPreconnected hconn
      (fun y hy => (hφ y hy).contMDiffAt.of_le (by simp))
      (fun y hy => Canon.bijective_differential (hφ y hy) (by simp)) (Metric.mem_ball_self hpos) hq
  rcases Canon.preservesOrientationAt_or_neg (o := Canon.TQFT.planeOrientation)
    (o' := W.orientation) (Canon.bijective_differential (hP 0 (Metric.mem_ball_self hpos))
      (by simp)) with ho | ho
  · exact ⟨r / 2, P, σ, τ, hpos, hσ, hτ, h0, hinj, fun q => hP q q.2, key P hP ho, hv⟩
  · have hd : ∀ q ∈ Metric.ball (0 : ℝ × ℝ) (r / 2),
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (Canon.collarModel 1) ∞ (P ∘ reflection) q :=
      fun q hq => (isLocalDiffeomorphAt_reflection q).comp _ _ (hP _ ((hball q).2 hq))
    refine ⟨r / 2, P ∘ reflection, σ, τ, hpos, hσ, hτ, ?_, ?_, fun q => hd q q.2, key _ hd ?_, ?_⟩
    · exact (congrArg P (map_zero reflection)).trans h0
    · exact fun q hq q' hq' e =>
        reflection.injective (hinj ((hball q).2 hq) ((hball q').2 hq') e)
    · refine Canon.PreservesOrientationAt.comp (o' := -Canon.TQFT.planeOrientation) ?_
        (reverses_reflection 0) ?_ ((isLocalDiffeomorphAt_reflection 0).mdifferentiableAt (by simp))
      · rw [map_zero, Canon.preservesOrientationAt_neg_left_iff]
        exact ho
      · rw [map_zero]
        exact (hP 0 (Metric.mem_ball_self hpos)).mdifferentiableAt (by simp)
    · intro q hq'
      refine (hv _ ((hball q).2 hq')).trans ?_
      rw [show (reflection q).1 = -q.1 from rfl, show (reflection q).2 = q.2 from rfl, neg_sq]

/-- **Standard Morse functions.**  A function on an oriented surface bordism is a standard Morse
function in the sense of the proofs exactly when it is an official adapted Morse function which is
the collar coordinate near the incoming end and one minus it near the outgoing end.  The positive
coordinates in which it is a signed sum of squares near a critical point exist by the lemma of
Morse. -/
theorem isStandardMorse_iff (W : Canon.Bordism X Y) (f : W.carrier → ℝ) :
    Canon.TQFT.IsStandardMorse W f ↔
      ∃ g : BordismB.AdaptedMorseFunction (official W), g.toFun ∘ officialPoint W = f ∧
        (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (ofOther X).carrier, p.1.1 0 < ε →
          g.toFun ((official W).inCollar p) = p.1.1 0) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (ofOther Y).carrier, p.1.1 0 < ε →
          g.toFun ((official W).outCollar p) = 1 - p.1.1 0 := by
  constructor
  · intro h
    obtain ⟨g, rfl⟩ := (isAdaptedMorseFunction_iff W f).1 h.adapted
    exact ⟨g, rfl, Unoriented.BordismB.exists_strip_of_eventually (m := 1) h.eq_inCollar,
      Unoriented.BordismB.exists_strip_of_eventually (m := 1) h.eq_outCollar⟩
  · rintro ⟨g, rfl, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩
    have hM : (official W).IsMorseOn g.toFun 0 1 := by
      refine ⟨g.contMDiff_toFun, zero_lt_one, ⟨ε, hε, fun p hp => ?_⟩, ⟨δ, hδ, hout⟩,
        fun x hx => ?_, g.nondegenerate⟩
      · rw [hin p hp, zero_add]
      · rw [(official W).boundary_eq, ← g.preimage_zero, ← g.preimage_one] at hx
        exact ⟨(g.mem_Icc x).1.lt_of_ne fun h => hx (Or.inl h.symm),
          (g.mem_Icc x).2.lt_of_ne fun h => hx (Or.inr h)⟩
    exact ⟨(isAdaptedMorseFunction_iff W _).2 ⟨g, rfl⟩,
      Unoriented.BordismB.eventually_of_strip hε hin,
      Unoriented.BordismB.eventually_of_strip hδ hout, fun {z} hz =>
      exists_quadratic W hM ((Canon.isCriticalPoint_comp_diffeomorph_iff
        (officialDiffeomorph W)).1 hz)⟩

end Published2.Links.Morse
