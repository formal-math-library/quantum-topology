/-
Transversality of strips in terms of Sobolev spaces.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.SobolevEquation
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Charts
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.Kahler
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ComplexStructure

/-!
# Regular paths and Sobolev spaces

That a strip between two Lagrangian submanifolds is cut out transversally is asked in terms of
smooth sections that decay exponentially.  It says the same for sections of class `W^{1,p}` and
right-hand sides in `L^p`, for every `2 < p < ∞`.

## Main results

* `EmbeddedKahler.isCutOutWithIndex_iff_sobolev`
* `EmbeddedKahler.isRegularPath_iff_sobolev`
-/

open scoped Manifold ContDiff ENNReal
open Set MeasureTheory HeegaardFloer FloerAnalysis SeidelSmith

noncomputable section

namespace EmbeddedKahler

/-- A linear map on a subspace is onto with kernel of dimension `n` exactly when the solutions for
every right-hand side form an affine space with `n` fixed independent directions. -/
theorem surjective_and_finrank_ker_iff {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {W : Submodule ℝ X} (L : W →ₗ[ℝ] Y)
    [FiniteDimensional ℝ L.ker] (n : ℕ) :
    Function.Surjective L ∧ Module.finrank ℝ L.ker = n ↔
      ∃ v : Fin n → X, LinearIndependent ℝ v ∧ ∀ g, ∃ ξ₀, ∀ ξ,
        (∃ h : ξ ∈ W, L ⟨ξ, h⟩ = g) ↔ ξ - ξ₀ ∈ Submodule.span ℝ (range v) := by
  set f : L.ker →ₗ[ℝ] X := W.subtype ∘ₗ L.ker.subtype with hf
  have hfi : Function.Injective f := fun a b h => Subtype.ext (Subtype.ext h)
  have hmem : ∀ x, x ∈ LinearMap.range f ↔ ∃ h : x ∈ W, L ⟨x, h⟩ = 0 := fun x =>
    ⟨fun ⟨k, hk⟩ => hk ▸ ⟨k.1.2, k.2⟩, fun ⟨h, h0⟩ => ⟨⟨⟨x, h⟩, h0⟩, rfl⟩⟩
  constructor
  · rintro ⟨hs, rfl⟩
    let b := Module.finBasis ℝ L.ker
    have hspan : Submodule.span ℝ (range (f ∘ b)) = LinearMap.range f := by
      rw [range_comp, Submodule.span_image, b.span_eq, LinearMap.range_eq_map]
    refine ⟨f ∘ b, b.linearIndependent.map' f (LinearMap.ker_eq_bot.2 hfi), fun g => ?_⟩
    obtain ⟨w, rfl⟩ := hs g
    refine ⟨w, fun ξ => ?_⟩
    rw [hspan, hmem]
    refine ⟨fun ⟨h, he⟩ => ⟨W.sub_mem h w.2, ?_⟩, fun ⟨h, he⟩ => ?_⟩
    · exact (map_sub L ⟨ξ, h⟩ w).trans (sub_eq_zero.2 he)
    · have h1 : ξ ∈ W := (W.sub_mem_iff_left w.2).1 h
      exact ⟨h1, sub_eq_zero.1 ((map_sub L ⟨ξ, h1⟩ w).symm.trans he)⟩
  · rintro ⟨v, hv, h⟩
    refine ⟨fun g => (h g).elim fun ξ₀ h₀ => ((h₀ ξ₀).2 (by simp)).elim fun _ h2 => ⟨_, h2⟩, ?_⟩
    obtain ⟨ξ₀, h₀⟩ := h 0
    have h1 : ξ₀ ∈ Submodule.span ℝ (range v) := by
      simpa using (h₀ 0).1 ⟨W.zero_mem, map_zero L⟩
    have hr : LinearMap.range f = Submodule.span ℝ (range v) := Submodule.ext fun ξ =>
      (hmem ξ).trans ((h₀ ξ).trans (Submodule.sub_mem_iff_left _ h1))
    rw [← LinearMap.finrank_range_of_inj hfi, hr, finrank_span_eq_card hv, Fintype.card_fin]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℝ E]
  {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
  {L₀ L₁ : Set E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {x y : M}
  {φ : WhitneyClass (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y}

section Tamed

variable (hp : 2 < p) (hp' : p ≠ ⊤) (hι : IsKahlerEmbedding (d := d) ι)
  (hJ : Orientation.IsTamedPath (ι ⁻¹' L₀) (ι ⁻¹' L₁) J)
  (hL : ∀ L ∈ ({L₀, L₁} : Set (Set E)), HigherBord.IsSubmanifold d L ∧ L ⊆ range ι)
  (htr : ∀ y ∈ L₀ ∩ L₁, tangent L₀ y ⊓ tangent L₁ y = ⊥) (hx : ι x ∈ L₀ ∩ L₁)
  (hy : ι y ∈ L₀ ∩ L₁)
include hp hp' hι hJ hL htr hx hy

/-- The operator of a strip between transverse submanifolds is realised by a Fredholm operator, when
the structures are tamed by forms that vanish on the submanifolds. -/
theorem realises_isFredholm_of_isTamedPath {r : StripRep d M} (hr : r.IsOver φ) :
    (Orientation.stripRealisation (d := d) hp hp').Realises (r.operator J)
        (TR.linOperator (Orientation.lead r J) r.potential) ∧
      (TR.linOperator (Orientation.lead r J) r.potential : TR.StripSections d p →L[ℝ]
        Lp (Fin d → ℂ) p Orientation.stripVolume).IsFredholm :=
  have h₀ := hL L₀ (by simp)
  have h₁ := hL L₁ (by simp)
  (isStraightPair_preimage hι h₀.1 h₁.1 h₀.2 h₁.2 htr).realises_isFredholm hJ
    (isAlmostComplexPath_complexStructurePath hι) hp hp' hr hx hy

/-- **Transversality of a strip in terms of Sobolev spaces.**  Let `2 < p < ∞`, and let `u` be a disc
between two transverse submanifolds, the structures being tamed by forms that vanish on them.  It is
cut out transversally with index `n` exactly when the linearised equation
`∂ξ/∂s + J ∂ξ/∂t + (D_ξ J) ∂u/∂t = g` has, for every `g` of class `L^p`, an `n`-dimensional affine
space of solutions `ξ` of class `W^{1,p}` that are tangent to the two submanifolds on the edges of
the strip.  The equation is written in a frame of the tangent spaces along `u`, in which the tangent
spaces of the submanifolds are `ℝ^d`. -/
theorem isCutOutWithIndex_iff_sobolev_of_isTamedPath (u : C(Metric.closedBall (0 : ℂ) 1, M))
    (n : ℕ) :
    IsCutOutWithIndex J φ u n ↔ ∃ r : StripRep d M, r.IsOver φ ∧
      (∀ q ∈ strip, r.map q = diskExtension u (stripPoint q)) ∧ r.IsLinearization J ∧
      ∃ v : Fin n → Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip),
        LinearIndependent ℝ v ∧ ∀ g : Lp (Fin d → ℂ) p (volume.restrict strip), ∃ ξ₀, ∀ ξ,
          (ξ ∈ stripBoundarySpace (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d) p ∧
            ∀ᵐ q ∂volume.restrict strip,
              (ξ q).2.1 + r.coframe q (J q.1 (r.map q) (r.frame q (ξ q).2.2)) +
                r.potential q (ξ q).1 = g q) ↔ ξ - ξ₀ ∈ Submodule.span ℝ (range v) := by
  have hc := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  refine Iff.trans (b := ∃ r : StripRep d M, r.IsOver φ ∧
    (∀ q ∈ strip, r.map q = diskExtension u (stripPoint q)) ∧ r.IsLinearization J ∧
      ∃ b : StripBorder d, b.m = 0 ∧ b.n = n ∧
        b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    ⟨fun ⟨r, b, hr, hm, hl, hb⟩ => ⟨r, hr, hm, hl, b, hb⟩,
      fun ⟨r, hr, hm, hl, b, hb⟩ => ⟨r, b, hr, hm, hl, hb⟩⟩
    (exists_congr fun r => and_congr_right fun hr => and_congr_right fun _ =>
      and_congr_right fun _ => ?_)
  obtain ⟨hR, hF⟩ := realises_isFredholm_of_isTamedPath hp hp' hι hJ hL htr hx hy hr
  have := hF.finite_ker
  exact (StripIndex.exists_isFraming_iff _ hR hF n).trans
    ((surjective_and_finrank_ker_iff _ n).trans (exists_congr fun v => and_congr_right fun _ =>
      forall_congr' fun g => exists_congr fun ξ₀ => forall_congr' fun ξ => iff_congr
        ⟨fun ⟨hξ, h⟩ => ⟨hξ, (Orientation.linOperator_lead_eq_iff hJ.1 hr ⟨ξ, hξ⟩ g).1 h⟩,
          fun ⟨hξ, h⟩ => ⟨hξ, (Orientation.linOperator_lead_eq_iff hJ.1 hr ⟨ξ, hξ⟩ g).2 h⟩⟩
        Iff.rfl))

/-- A disc between two transverse submanifolds is cut out transversally exactly when the linearised
equation has a solution of class `W^{1,p}` for every right-hand side of class `L^p`. -/
theorem exists_isCutOutWithIndex_iff_sobolev (u : C(Metric.closedBall (0 : ℂ) 1, M)) :
    (∃ n, IsCutOutWithIndex J φ u n) ↔ ∃ r : StripRep d M, r.IsOver φ ∧
      (∀ q ∈ strip, r.map q = diskExtension u (stripPoint q)) ∧ r.IsLinearization J ∧
      ∀ g : Lp (Fin d → ℂ) p (volume.restrict strip),
        ∃ ξ ∈ stripBoundarySpace (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d) p,
          ∀ᵐ q ∂volume.restrict strip,
            (ξ q).2.1 + r.coframe q (J q.1 (r.map q) (r.frame q (ξ q).2.2)) +
              r.potential q (ξ q).1 = g q := by
  have hc := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp hp'
    (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d)
  refine ⟨fun ⟨n, r, b, hr, hm, hl, hb⟩ => ⟨r, hr, hm, hl, fun g => ?_⟩,
    fun ⟨r, hr, hm, hl, h⟩ => ?_⟩
  all_goals obtain ⟨hR, hF⟩ := realises_isFredholm_of_isTamedPath hp hp' hι hJ hL htr hx hy hr
  · obtain ⟨ξ, hξ⟩ := ((StripIndex.exists_isFraming_iff _ hR hF n).1 ⟨b, hb⟩).1 g
    exact ⟨ξ, ξ.2, (Orientation.linOperator_lead_eq_iff hJ.1 hr ξ g).1 hξ⟩
  · obtain ⟨b, hb⟩ := (StripIndex.exists_isFraming_iff _ hR hF _).2 ⟨fun g => (h g).elim
      fun ξ hξ => ⟨⟨ξ, hξ.1⟩, (Orientation.linOperator_lead_eq_iff hJ.1 hr _ g).2 hξ.2⟩, rfl⟩
    exact ⟨_, r, b, hr, hm, hl, hb⟩

end Tamed

/-- **Transversality of a strip in terms of Sobolev spaces.**  Let `2 < p < ∞`, and let `u` be a disc
between two transverse Lagrangian submanifolds.  It is cut out transversally with index `n` exactly
when the linearised equation `∂ξ/∂s + J ∂ξ/∂t + (D_ξ J) ∂u/∂t = g` has, for every `g` of class
`L^p`, an `n`-dimensional affine space of solutions `ξ` of class `W^{1,p}` that are tangent to the
two submanifolds on the edges of the strip.  The equation is written in a frame of the tangent
spaces along `u`, in which the tangent spaces of the submanifolds are `ℝ^d`. -/
theorem isCutOutWithIndex_iff_sobolev (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : IsFloerPath ι J)
    (hL : ∀ L ∈ ({L₀, L₁} : Set (Set E)), HigherBord.IsSubmanifold d L ∧ L ⊆ range ι ∧
      ∀ y ∈ L, ∀ v ∈ tangent L y, ∀ w ∈ tangent L y, symplecticForm v w = 0)
    (htr : ∀ y ∈ L₀ ∩ L₁, tangent L₀ y ⊓ tangent L₁ y = ⊥) (hx : ι x ∈ L₀ ∩ L₁)
    (hy : ι y ∈ L₀ ∩ L₁) (u : C(Metric.closedBall (0 : ℂ) 1, M)) (n : ℕ) :
    IsCutOutWithIndex J φ u n ↔ ∃ r : StripRep d M, r.IsOver φ ∧
      (∀ q ∈ strip, r.map q = diskExtension u (stripPoint q)) ∧ r.IsLinearization J ∧
      ∃ v : Fin n → Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p (volume.restrict strip),
        LinearIndependent ℝ v ∧ ∀ g : Lp (Fin d → ℂ) p (volume.restrict strip), ∃ ξ₀, ∀ ξ,
          (ξ ∈ stripBoundarySpace (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d) p ∧
            ∀ᵐ q ∂volume.restrict strip,
              (ξ q).2.1 + r.coframe q (J q.1 (r.map q) (r.frame q (ξ q).2.2)) +
                r.potential q (ξ q).1 = g q) ↔ ξ - ξ₀ ∈ Submodule.span ℝ (range v) :=
  isCutOutWithIndex_iff_sobolev_of_isTamedPath hp hp' hJ.2.2.2
    (isTamedPath_of_isFloerPath hJ.2.2.2 hJ (hL L₀ (by simp)).2.2 (hL L₁ (by simp)).2.2)
    (fun L h => ⟨(hL L h).1, (hL L h).2.1⟩) htr hx hy u n

/-- **Regular paths in terms of Sobolev spaces.**  Let `2 < p < ∞`, and let `L₀`, `L₁` be Lagrangian
submanifolds.  An admissible path is regular exactly when they are transverse and at every
holomorphic strip `u` between them the linearised equation
`∂ξ/∂s + J ∂ξ/∂t + (D_ξ J) ∂u/∂t = g` has, for every `g` of class `L^p`, a solution `ξ` of class
`W^{1,p}` that is tangent to the two submanifolds on the edges of the strip.  The equation is
written in a frame of the tangent spaces along `u`, in which the tangent spaces of the submanifolds
are `ℝ^d`. -/
theorem isRegularPath_iff_sobolev (hp : 2 < p) (hp' : p ≠ ⊤)
    (hL : ∀ L ∈ ({L₀, L₁} : Set (Set E)), HigherBord.IsSubmanifold d L ∧ L ⊆ range ι ∧
      ∀ y ∈ L, ∀ v ∈ tangent L y, ∀ w ∈ tangent L y, symplecticForm v w = 0) :
    IsRegularPath ι J L₀ L₁ ↔ IsFloerPath ι J ∧
      (∀ y ∈ L₀ ∩ L₁, tangent L₀ y ⊓ tangent L₁ y = ⊥) ∧
      ∀ x ∈ ι ⁻¹' (L₀ ∩ L₁), ∀ y ∈ ι ⁻¹' (L₀ ∩ L₁),
      ∀ φ : WhitneyClass (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y,
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (ι ⁻¹' L₀) (ι ⁻¹' L₁) x y φ, ∃ r : StripRep d M,
        r.IsOver φ ∧ (∀ q ∈ strip, r.map q = diskExtension u (stripPoint q)) ∧
        r.IsLinearization J ∧ ∀ g : Lp (Fin d → ℂ) p (volume.restrict strip),
          ∃ ξ ∈ stripBoundarySpace (fun _ => CR.realSubspace d) (fun _ => CR.realSubspace d) p,
            ∀ᵐ q ∂volume.restrict strip,
              (ξ q).2.1 + r.coframe q (J q.1 (r.map q) (r.frame q (ξ q).2.2)) +
                r.potential q (ξ q).1 = g q :=
  and_congr_right fun hJ => and_congr_right fun htr => forall₂_congr fun _ hx =>
    forall₂_congr fun _ hy => forall_congr' fun _ => forall₂_congr fun u _ =>
      exists_isCutOutWithIndex_iff_sobolev hp hp' hJ.2.2.2
        (isTamedPath_of_isFloerPath hJ.2.2.2 hJ (hL L₀ (by simp)).2.2 (hL L₁ (by simp)).2.2)
        (fun L h => ⟨(hL L h).1, (hL L h).2.1⟩) htr hx hy u

end EmbeddedKahler
