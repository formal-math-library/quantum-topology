import Canon.Bridge.Proofs.Skein.Ribbon.StraightLevels.LevelGraphs
import Canon.Lemmas.Links2.Proofs.RibbonSlices.PictureSlices
import Canon.Lemmas.Links2.RibbonSlices.Curves

/-!
# Pictures of ribbon graphs are regular curves

The links between the two ways to slice a ribbon graph are stated for pictures whose ribbons are
regular curves.  So are the pictures of all ribbon graphs.

## Main statements

* `Published2.Links.RibbonLayers.isRegularCurve_spacePicture`: what a closed ribbon graph in a
  3-manifold shows in a space embedded there consists of regular curves.
-/

noncomputable section

open CategoryTheory Set Topology
open Canon (TangleEnd ClosedEmbeddedRibbonGraph ManifoldOrientation)
open Canon.Skein (IsFramedLeft IsPositiveEmbedding SpacePicture coord flatCoupon)
open Published2.Links.RibbonLevel (Coupon piece slice)
open Published2.RibbonSlices (IsRegularCurve exists_chord_le exists_nhds_chord_le exists_nhds_param)
open RibbonSkein.OtherBridge (spacePicture exists_directedArc isClosed_strandSet
  ribbonSet_spacePicture)
open scoped Manifold ContDiff

universe v u

namespace Published2.Links.RibbonLayers

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {P : SpacePicture V (Coupon V)}

/-- A picture whose ribbons are compact and near each point one smooth directed arc of one colour
consists of regular curves. -/
theorem isRegularCurve_of_arcs (hl : ∀ d ∈ P.ribbons, IsFramedLeft d) (hc : IsCompact P.ribbonSet)
    (harc : ∀ q ∈ P.ribbonSet, ∃ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (J : Set ℝ)
      (N : Set (EuclideanSpace ℝ (Fin 3))) (k : V), ContDiff ℝ ∞ γ ∧ γ 0 = q ∧ Convex ℝ J ∧
        IsCompact J ∧ (0 : ℝ) ∈ J ∧ N ∈ 𝓝 q ∧ InjOn γ J ∧ P.ribbonSet ∩ N ⊆ γ '' J ∧
        ∀ d ∈ P.ribbons, ∀ t ∈ J, d.framed.proj = γ t → d.colour = k ∧ ∃ r : ℝ, 0 < r ∧
          (d.direction.2 : EuclideanSpace ℝ (Fin 3)) = r • deriv γ t) :
    IsRegularCurve (pictureFigure P) where
  isCompact := by
    have : Prod.fst '' (pictureFigure P).1 = place '' P.ribbonSet := by
      ext p
      constructor
      · rintro ⟨_, ⟨d, hd, n, -, rfl⟩, rfl⟩
        exact ⟨_, ⟨d, hd, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
        exact ⟨_, mem_pictureFigure hd (hl d hd), rfl⟩
    rw [this]
    exact hc.image place.continuous
  tangent := by
    rintro _ ⟨d, hd, n, -, rfl⟩ - h0 ε hε
    obtain ⟨γ, J, N, k, hγ, h1, hJ, hJc, hJ0, hN, hinj, hsub, hdir⟩ := harc _ ⟨d, hd, rfl⟩
    obtain ⟨-, r, hr, hv⟩ := hdir d hd 0 hJ0 h1.symm
    have hv' : place d.direction.2 = r • place (deriv γ 0) :=
      (congrArg place hv).trans (map_smul place r _)
    obtain ⟨N', hN', h⟩ := exists_nhds_chord_le (D := fun _ : Unit => J)
      (c := fun _ t => place (γ t)) (i₀ := ()) (t₀ := 0) (fun _ => hJc)
      (fun _ => (place.continuous.comp hγ.continuous).continuousOn)
      (fun _ t ht he => ⟨rfl, hinj ht hJ0 (place.injective he)⟩) (v := place (deriv γ 0))
      (fun h => h0 (by simp [hv', h]))
      (fun η hη => exists_chord_le hJ (fun t _ => place.hasFDerivAt.comp_hasDerivWithinAt t
        ((hγ.differentiable (by simp)) t).hasDerivAt.hasDerivWithinAt)
        (place.continuous.comp (hγ.continuous_deriv (by simp))).continuousWithinAt hη) hε
    rw [h1] at hN'
    have hmem : ∀ p ∈ Prod.fst '' (pictureFigure P).1 ∩ (N' ∩ place.symm ⁻¹' N),
        p ∈ (⋃ _ : Unit, (fun t => place (γ t)) '' J) ∩ N' := by
      rintro _ ⟨⟨_, ⟨d', hd', n', -, rfl⟩, rfl⟩, hp, hp'⟩
      obtain ⟨t, ht, he⟩ := hsub ⟨⟨d', hd', rfl⟩, by simpa using hp'⟩
      exact ⟨mem_iUnion.2 ⟨(), t, ht, congrArg place he⟩, hp⟩
    refine ⟨_, Filter.inter_mem hN' (place.symm.continuous.continuousAt.preimage_mem_nhds
      (by simpa using hN)), fun p hp q hq => ?_⟩
    convert h p (hmem p hp) q (hmem q hq) using 3
    rw [show ((place d.framed.proj, place d.direction.2, place n, d.colour) :
      (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V).2.1 = r • place (deriv γ 0) from hv', smul_smul]
    congr 1
    simp only [Prod.smul_snd, smul_eq_mul]
    field_simp
  oriented := by
    rintro _ ⟨d, hd, n, -, rfl⟩ - h0
    obtain ⟨γ, J, N, k, hγ, h1, hJ, hJc, hJ0, hN, hinj, hsub, hdir⟩ := harc _ ⟨d, hd, rfl⟩
    obtain ⟨hk, r, hr, hv⟩ := hdir d hd 0 hJ0 h1.symm
    have hv1 {t s : ℝ} {d' : Canon.Skein.RibbonPoint V (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
        (h : (d'.direction.2 : EuclideanSpace ℝ (Fin 3)) = s • deriv γ t) :
        (place d'.direction.2).2.2 = s * deriv γ t 1 :=
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    have hpos : 0 < deriv γ 0 1 * deriv γ 0 1 := mul_self_pos.2 fun h => h0 (by
      show (place d.direction.2).2.2 = 0
      rw [hv1 hv, h, mul_zero])
    have hcont : Continuous fun t => deriv γ t 1 * deriv γ 0 1 := by
      have := hγ.continuous_deriv (by simp)
      fun_prop
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
      (hcont.continuousAt.eventually (lt_mem_nhds hpos))
    obtain ⟨N', hN', h⟩ := exists_nhds_param (D := fun _ : Unit => J) (c := fun _ => γ) (i₀ := ())
      (t₀ := 0) (fun _ => hJc) (fun _ => hγ.continuous.continuousOn)
      (fun _ t ht he => ⟨rfl, hinj ht hJ0 he⟩) hδ
    rw [h1] at hN'
    refine ⟨place.symm ⁻¹' (N ∩ N'), place.symm.continuous.continuousAt.preimage_mem_nhds
      (by simpa using ⟨hN, hN'⟩), ?_⟩
    rintro _ ⟨d', hd', n', -, rfl⟩ hp
    have hp' : d'.framed.proj ∈ N ∩ N' := by simpa using hp
    obtain ⟨t, ht, he⟩ := hsub ⟨⟨d', hd', rfl⟩, hp'.1⟩
    obtain ⟨hk', r', hr', hv'⟩ := hdir d' hd' t ht he.symm
    refine ⟨hk'.trans hk.symm, ?_⟩
    show 0 < (place d'.direction.2).2.2 * (place d.direction.2).2.2
    rw [hv1 hv, hv1 hv', mul_mul_mul_comm]
    exact mul_pos (mul_pos hr' hr) (hball (h () t ht (he ▸ hp'.2)).2)
  coherent := by
    rintro _ ⟨d, hd, n, -, rfl⟩ - _ ⟨d', hd', n', -, rfl⟩ he
    obtain ⟨γ, J, N, k, hγ, h1, hJ, hJc, hJ0, hN, hinj, hsub, hdir⟩ := harc _ ⟨d, hd, rfl⟩
    obtain ⟨hk, r, hr, hv⟩ := hdir d hd 0 hJ0 h1.symm
    obtain ⟨hk', r', hr', hv'⟩ := hdir d' hd' 0 hJ0 ((place.injective he).symm.trans h1.symm)
    refine ⟨hk.trans hk'.symm, r' / r, div_pos hr' hr, ?_⟩
    have e : r' • deriv γ 0 = (r' / r) • r • deriv γ 0 := by
      rw [smul_smul, div_mul_cancel₀ _ hr.ne']
    have : (d'.direction.2 : EuclideanSpace ℝ (Fin 3)) =
        (r' / r) • (d.direction.2 : EuclideanSpace ℝ (Fin 3)) :=
      hv'.trans (e.trans (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (r' / r) • v) hv.symm))
    exact (congrArg place this).trans (map_smul place _ _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **Pictures of ribbon graphs consist of regular curves**: what a closed ribbon graph in a
3-manifold shows in a bounded part of a space embedded there. -/
theorem isRegularCurve_spacePicture {o : ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsPositiveEmbedding o φ) (T : ClosedEmbeddedRibbonGraph V (Coupon V) I M)
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    (hl : ∀ d ∈ ((spacePicture φ T).restrict K).ribbons, IsFramedLeft d) :
    IsRegularCurve (pictureFigure ((spacePicture φ T).restrict K)) := by
  have hset : ((spacePicture φ T).restrict K).ribbonSet = (spacePicture φ T).ribbonSet ∩ K :=
    RibbonSkein.OtherBridge.ribbonSet_restrict _ K
  refine isRegularCurve_of_arcs hl ?_ fun q hq => ?_
  · rw [hset, ribbonSet_spacePicture hφ]
    exact hK.inter_left (isClosed_strandSet hφ T)
  · rw [hset] at hq ⊢
    obtain ⟨γ, J, N, k, h1, h2, -, h3, h4, h5, -, -, h6, h7, h8, h9, h10⟩ :=
      exists_directedArc hφ T hq.1
    exact ⟨γ, J, N, k, h1, h2, h3, h4, h5, h6.mem_nhds h7, h8,
      fun z hz => (h9.subset ⟨hz.1.1, hz.2⟩).1, fun d hd => h10 d hd.1⟩

end Published2.Links.RibbonLayers
