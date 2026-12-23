/-
The preferred closures of a knot are circle closures.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.SliceIso
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ExteriorClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.PreferredClosure
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.Proofs.GenericFibre
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.Proofs.StandardBetti
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.CurvePieces

/-!
# Preferred closures are circle closures

The data of instanton knot homology on a preferred closure belong to a closed manifold that is
diffeomorphic to the standard closure of the knot.  Its surface is turned a little, so that the
curve of the bundle is transverse to it.

## Main results

* `InstantonKnot.exists_isDiffeo_closes`
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP InstantonFloer.Admissible Marked
open GaugeAnalysis GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior

attribute [local instance] finrank_real_complex_fact' Manifold.fact_finrank_euclideanSpace_succ

/-- The degree along a closed curve only depends on the class. -/
theorem SameClassOn.hasDegree {Y : Type*} [TopologicalSpace Y] {f g : Y → ℂ} {c : ℝ → Y} {m : ℤ}
    (h : SameClassOn univ f g) (hc : Continuous c) (hp : Periodic c 1) (hm : HasDegree f c m) :
    HasDegree g c m := by
  obtain ⟨l, hl, hfg⟩ := h
  obtain ⟨θ, hθ, hθ1, hf⟩ := hm
  rw [continuousOn_univ] at hl
  refine ⟨fun t => θ t + l (c t) / (2 * Real.pi), by fun_prop, fun t => ?_, fun t => ?_⟩
  · simp only [hθ1, hp t]
    ring
  · rw [hfg _ trivial, hf, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

variable {T : Knot.Tube K} {F : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {δ : ℝ}
  {θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ} {G : Sutured.KnotClosure K}

/-- A preferred closure is diffeomorphic to the standard one, with its surface, and the capped
Seifert surface crosses each meridian once. -/
theorem exists_diffeomorph_closed (h : IsSeifertMap T F δ θ) (hG : IsPreferredClosure G) :
    ∃ f : Closed T ≃ₘ⟮𝓡 3, 𝓡 3⟯ G.Y, (seifertClosure h).orientation.Preserves G.orientation f ∧
      SameClassOn univ (surfaceDual T) (G.closure.dual ∘ f) ∧ ∀ (r : ℝ) (hr : 1 < r),
        SameClassOn univ (fun c : Circle => (c : ℂ))
          fun c => G.cappedDual (f ((gluing T).inl (meridianPoint T hr c))) := by
  have hr : (1 : ℝ) < 3 / 2 := by norm_num
  let p : Circle → Shell T := fun c => (⟨(meridianPoint T hr c).1,
    (mem_exterior_iff T _).2 (le_of_lt (meridianPoint T hr c).2)⟩ : ↥T.exterior)
  have hp : Continuous p := Shell.isEmbedding_val.continuous_iff.2
    ((T.continuous 0).comp (by fun_prop))
  -- the comparison of the exteriors
  obtain ⟨μ, e, Ξ, hμ, hΞ, hK, hμΞ, -⟩ :=
    exists_isSuturedDiffeo G.isKnotExterior (seifertClosure h).isKnotExterior
  obtain ⟨T₁, _, ⟨hr₁, hT₁⟩, -, -, ⟨hs₁, hn₁, -, -⟩, ht₁⟩ := G.isSeifertCapping
  obtain ⟨T₂, _, ⟨hr₂, hT₂⟩, -, -, ⟨hs₂, hn₂, -, -⟩, ht₂⟩ := (seifertClosure h).isSeifertCapping
  obtain ⟨_, hj, -⟩ := (seifertClosure h).isKnotExterior
  have hc := sameClassOn_comp_of_turnsPositively hΞ hK hμΞ hj hT₁ hT₂ hr₁ hr₂
    (hs₁.continuous.comp G.closure.inclM.continuous) (fun _ => hn₁ _)
    (hs₂.continuous.comp (seifertClosure h).closure.inclM.continuous) (fun _ => hn₂ _) ht₁ ht₂
  have := connectedSpace_knotClosure G
  obtain ⟨f, hf, hs, hfp⟩ := exists_diffeomorph_of_isSuturedDiffeo h.preservesOrientation
    (preserves_seifertClosure h) h.isStraight hG hμ hc (P := range p)
    (isCompact_range hp) (by
      rintro _ ⟨c, rfl⟩
      by_contra h1
      have h2 := (Shell.mem_boundary_iff (p c)).1
        (((𝓡∂ 3).isBoundaryPoint_iff_not_isInteriorPoint _).2 h1)
      exact (show 0 < levelFn T _ from (meridianPoint T hr c).2).ne' h2) (range_nonempty p)
  refine ⟨f, hf, hs, fun r hr' => ?_⟩
  -- the radius does not matter
  have hd := isCircleMap_cappedDual G
  have : PreconnectedSpace (Ioi (1 : ℝ)) := Subtype.preconnectedSpace isPreconnected_Ioi
  have h1 := SameClassOn.of_continuous
    (F := fun (r : Ioi (1 : ℝ)) (c : Circle) =>
      G.cappedDual (f ((gluing T).inl (meridianPoint T r.2 c))))
    (hd.contMDiff.continuous.comp (f.continuous.comp ((gluing T).continuous_inl.comp
      (((T.continuous 0).comp (by fun_prop)).subtype_mk _)))) (fun _ _ => hd.norm_eq_one _)
    ⟨3 / 2, hr⟩ ⟨r, hr'⟩
  -- the meridian of radius `3/2`
  obtain ⟨l, hl, hlδ⟩ := exists_log_collapse h.pos h.le_one
  have h2 : SameClassOn univ (fun c : Circle => (c : ℂ)) fun c => cappedDual T δ θ (inclM (p c)) :=
    ⟨l, hl.continuousOn, fun c _ => by
      have h3 : ‖((3 / 2 : ℝ) : ℂ) * c‖ = 3 / 2 := by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by norm_num)]
      rw [← hlδ]
      refine (h.cappedDual_inclM (p c)).trans ?_
      refine (h.apply_tube 0 (((3 / 2 : ℝ) : ℂ) * c) (norm_pos_iff.1 (by rw [h3]; norm_num))
        (by rw [h3]; norm_num)).trans (congrArg _ ?_)
      rw [h3, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (by norm_num))]⟩
  have h4 := (hc.symm.comp (μ.symm.continuous.comp hp).continuousOn (fun c (_ : c ∈ univ) => trivial)).congr
    (fun c _ => (congrArg (cappedDual T δ θ ∘ inclM) (μ.apply_symm_apply (p c)))) fun c _ =>
      congrArg G.cappedDual (hfp (p c) ⟨c, rfl⟩).symm
  refine (h2.trans h4).trans (h1.congr (fun c _ => ?_) fun _ _ => rfl)
  have h3 : inclM (p c) = (gluing T).inl (meridianPoint T hr c) := dif_pos (meridianPoint T hr c).2
  exact congrArg (fun y => G.cappedDual (f y)) h3.symm

/-- **Preferred closures are circle closures**, up to the choice of the surface in its class. -/
theorem exists_isDiffeo_closes (D : KnotData K) (hD : IsPreferredClosure D.geometry) :
    ∃ A, (ofKnotData D).IsDiffeo A ∧ A.Closes K ∧ A.betti = 3 := by
  obtain ⟨T, F, δ, θ, h⟩ := exists_isSeifertMap K
  obtain ⟨f, hf, hs, hd⟩ := exists_diffeomorph_closed h hD
  -- the curve in the standard closure
  obtain ⟨n, c, hc1, hc2, hc3, hc4⟩ := D.isOddCurve.1
  have hc : IsCircles D.curve c := ⟨hc1, hc2, hc3, fun k t => (hc4 k t).1⟩
  obtain ⟨c', hcc', hc'⟩ := hc.exists_image (φ := f.symm) (fun x _ => f.symm.isLocalDiffeomorph x)
    f.symm.injective.injOn
  -- the surface
  have hE : IsCircleMap (surfaceDual T) := ⟨contMDiff_surfaceDual T, norm_surfaceDual T⟩
  obtain ⟨χ, hχ, hχE, hEχ, hχr, hχ1, hχw⟩ := exists_transverse_turn hE
    (seifertClosure h).closure.dual_regular (by
      rw [show {y | surfaceDual T y = 1} = (seifertClosure h).closure.surface from
        Set.ext (seifertClosure h).closure.dual_eq_one]
      exact (seifertClosure h).closure.isConnected_surface
        (meets_annuli_of_isKnotExterior (seifertClosure h).isKnotExterior)) hc'
  have := connectedSpace_knotClosure (seifertClosure h)
  have hθ : IsCircleMap (D.geometry.cappedDual ∘ f) :=
    ⟨(isCircleMap_cappedDual D.geometry).contMDiff.comp f.contMDiff,
      fun y => (isCircleMap_cappedDual D.geometry).norm_eq_one _⟩
  have hclass : SameClassOn univ D.geometry.closure.dual ((χ ∘ surfaceDual T) ∘ f.symm) :=
    ((hs.symm.trans hEχ).comp f.symm.continuous.continuousOn (mapsTo_univ _ _)).congr
      (fun y _ => congrArg D.geometry.closure.dual (f.apply_symm_apply y)) fun _ _ => rfl
  have hodd : Odd (f.symm '' D.curve ∩ {y | (χ ∘ surfaceDual T) y = 1}).ncard := by
    have hdual : IsCircleMap D.geometry.closure.dual :=
      ⟨D.geometry.closure.contMDiff_dual, D.geometry.closure.norm_dual⟩
    choose m hm using fun k => exists_hasDegree_circle hdual (c k)
    refine (hc'.odd_ncard_iff hχE hχw fun k => ?_).2
      ((hc.odd_ncard_iff hdual D.isOddCurve.1 hm).1 ?_)
    · obtain ⟨a, ha, ha1, haE⟩ := hclass.hasDegree ((c k).contMDiff.continuous.comp (by fun_prop))
        (fun t => congrArg (c k) (by rw [mul_add, mul_one, Circle.exp_add_two_pi])) (hm k)
      exact ⟨a, ha, ha1, fun t => (congrArg _ (hcc' k _)).trans (haE t)⟩
    · rw [show {y | D.geometry.closure.dual y = 1} = D.geometry.closure.surface from
        Set.ext D.geometry.closure.dual_eq_one]
      exact D.isOddCurve.2
  let A : Marked := .mk (Y := (seifertClosure h).Y) (seifertClosure h).orientation
    (χ ∘ surfaceDual T) hχE.contMDiff hχE.norm_eq_one hχr (D.geometry.cappedDual ∘ f) hθ.contMDiff
    hθ.norm_eq_one (f.symm '' D.curve) hχw hodd 1
  refine ⟨A, ⟨PreferredClosure.genus_eq_one hD, f.symm,
    Manifold.Orientation.Preserves.diffeomorph_symm hf, hclass, ?_, ?_⟩, ?_,
    finrank_integralH1_closed h⟩
  · refine (SameClassOn.refl univ D.geometry.cappedDual).congr (fun _ _ => rfl) fun y _ => ?_
    exact congrArg D.geometry.cappedDual (f.apply_symm_apply y).symm
  · show BoundsModTwo (symmDiff (f.symm '' D.curve) (f.symm '' D.curve))
    rw [symmDiff_self]
    exact boundsModTwo_empty
  · exact closes_of_diffeomorph (A := A) h.preservesOrientation (preserves_seifertClosure h)
      (Diffeomorph.refl (𝓡 3) (Closed T) ∞) (seifertClosure h).orientation.preservesAt_id hχ
      (fun _ => rfl) hχ1 rfl hd

end FurtherProofs.InstantonKnot

end
