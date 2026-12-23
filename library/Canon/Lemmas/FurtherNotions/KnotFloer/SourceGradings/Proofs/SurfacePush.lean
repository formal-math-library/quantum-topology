/-
Knots on a Heegaard surface pushed into the two handlebodies.
-/
import Canon.HeegaardFloer.AbsoluteGrading
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SurfaceCollar
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Manifold.EuclideanModel
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.Manifold.SmoothIsotopyRefl
import Canon.Lemmas.Manifold.SupportedExtension
import Canon.Lemmas.Manifold.TrackFunction
import Canon.Lemmas.Manifold3.CosineArc
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.TorusShear
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Knots pushed off a Heegaard surface

A knot on the surface of a Heegaard diagram consists of two arcs, of which one misses the lower
circles and the other the upper circles.  Their interiors are pushed into the lower and into the
upper handlebody.  The pushed knot is isotopic to the first one, and with the two ends of the arcs
as basepoints the diagram is one of the pushed knot.

## Main results

* `FurtherNotions.KnotFloer.exists_surfaceCollar`: the collar over the Riemann surface.
* `FurtherNotions.KnotFloer.exists_isotopic_collar`: isotopies of the collar.
* `FurtherNotions.KnotFloer.exists_isotopic_extension`: isotopies of the surface extend.
* `FurtherNotions.KnotFloer.exists_isKnotDiagram_pushed`: the pushed knot.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer Manifold3 FloerAnalysis

noncomputable section

namespace FurtherNotions.KnotFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}

/-- **The collar of the surface of a diagram**, with the two handlebodies on its two sides. -/
theorem exists_surfaceCollar (D : AnalyticDiagram o) :
    ∃ C : D.Surface × ℝ → Y, IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) ∞ C ∧ Injective C ∧
      (∀ p, C (p, 0) = D.inclusion p) ∧ (∀ p t, C (p, t) ∈ D.lowerBody ↔ t ≤ 0) ∧
      ∀ p t, C (p, t) ∈ D.upperBody ↔ 0 ≤ t := by
  have hι := D.isDiagram.complexStructure
  obtain ⟨Z, _, _, _, ⟨Ψ⟩⟩ := Manifold.exists_diffeomorph_euclideanSpace 𝓘(ℝ, ℂ)
    Complex.finrank_real_complex ∞ D.Surface
  obtain ⟨C, hC, hinj, hC0, h₁, h₂⟩ := MOV.exists_surfaceCollar hι.isHeegaardSplitting
    (hι.contMDiff.comp Ψ.symm.contMDiff) (hι.isEmbedding.comp Ψ.symm.toHomeomorph.isEmbedding)
    (fun p => by
      rw [mfderiv_comp p (hι.contMDiff.mdifferentiable (by simp) _)
        (Ψ.symm.contMDiff.mdifferentiable (by simp) _)]
      exact (hι.injective_mfderiv _).comp
        (Ψ.symm.mfderivToContinuousLinearEquiv (n := ∞) (by simp) p).injective)
    (by rw [(show Surjective Ψ.symm from Ψ.symm.surjective).range_comp, hι.range_eq])
  refine ⟨fun q => C (Ψ q.1, q.2), fun q => ?_, fun p q h => ?_, fun p => ?_, fun p t => h₁ _ t,
    fun p t => h₂ _ t⟩
  · exact ((Ψ.prodCongr (Diffeomorph.refl 𝓘(ℝ) ℝ ∞)).isLocalDiffeomorph q).comp _ _ (hC _)
  · have h' := hinj h
    exact Prod.ext (Ψ.injective (congrArg Prod.fst h')) (congrArg Prod.snd h' :)
  · exact (hC0 _).trans (congrArg D.inclusion (Ψ.symm_apply_apply p))

/-- **Isotopies of a collar.**  A smooth family of diffeomorphisms of a collar over a compact
surface that starts at the identity and rests away from the surface ends at the restriction of a
diffeomorphism of the manifold isotopic to the identity. -/
theorem exists_isotopic_collar {S : Type*} [TopologicalSpace S] [CompactSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] {C : S × ℝ → Y}
    (hC : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) ∞ C) (hi : Injective C)
    {T T' : ℝ → S × ℝ → S × ℝ}
    (hT : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ))) (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) ∞
      fun q : ℝ × S × ℝ => T q.1 q.2)
    (hT' : ∀ s, ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) ∞ (T' s))
    (hl : ∀ s, LeftInverse (T' s) (T s)) (hr : ∀ s, RightInverse (T' s) (T s))
    (h0 : ∀ z, T 0 z = z) {r : ℝ} (hfix : ∀ s p t, r < |t| → T s (p, t) = (p, t)) :
    ∃ Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y, Manifold.IsSmoothlyIsotopicRefl Φ ∧ ∀ z, Φ (C z) = C (T 1 z) := by
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨_, Manifold.IsSmoothlyIsotopicRefl.refl, fun z => hS.elim z.1⟩
  let e : ℝ → (S × ℝ) ≃ₘ⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ), 𝓘(ℝ, ℂ).prod 𝓘(ℝ)⟯ (S × ℝ) := fun s =>
    { toFun := T s
      invFun := T' s
      left_inv := hl s
      right_inv := hr s
      contMDiff_toFun := hT.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hT' s }
  obtain ⟨Φ, hΦ, hΦC, hΦid, -⟩ := Manifold.exists_diffeomorph_family_extend (P := ℝ)
    (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hC.contMDiff.continuous hi
      hC.isOpenMap) hC.contMDiff
    (fun p => ((hC p).mfderivToContinuousLinearEquiv (by simp)).bijective) hT
    (fun s => (e s).bijective)
    (fun s p => ((e s).mfderivToContinuousLinearEquiv (n := ∞) (by simp) p).bijective)
    (C := univ ×ˢ Icc (-r) r) (isCompact_univ.prod isCompact_Icc) fun s p hp => by
      refine hfix s p.1 p.2 (not_le.1 fun h => hp ⟨mem_univ _, abs_le.1 h⟩)
  exact ⟨Φ 1, .of_family hΦ (hΦid 0 (funext h0)) fun _ => rfl, hΦC 1⟩

/-- The surface of a diagram is compact. -/
theorem compactSpace_surface (D : AnalyticDiagram o) : CompactSpace D.Surface :=
  have hι := D.isDiagram.complexStructure
  (hι.isHeegaardSplitting.isOfType_inter.of_homeomorph
    (hι.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hι.range_eq)).symm).compactSpace

/-- **Isotopies of the surface of a diagram extend** to the manifold. -/
theorem exists_isotopic_extension (D : AnalyticDiagram o)
    {φ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface} (hφ : Manifold.IsSmoothlyIsotopicRefl φ) :
    ∃ Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y, Manifold.IsSmoothlyIsotopicRefl Φ ∧
      ∀ p, Φ (D.inclusion p) = D.inclusion (φ p) := by
  have := compactSpace_surface D
  obtain ⟨C, hC, hi, hC0, -, -⟩ := exists_surfaceCollar D
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1⟩ := hφ.exists_family
  have hΨ' : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      fun q : ℝ × D.Surface => (Ψ q.1).symm q.2 := fun q =>
    Manifold.contMDiffAt_symm_family hΨ BoundarylessManifold.isInteriorPoint
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ))) 𝓘(ℝ) ∞
      fun q : ℝ × D.Surface × ℝ => q.1 * χ q.2.2 :=
    ((contDiff_fst.mul (χ.contDiff.comp contDiff_snd)).contMDiff (f := fun r : ℝ × ℝ =>
      r.1 * χ r.2)).comp (contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd))
  have hs : ∀ {E : ℝ → D.Surface → D.Surface},
      ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun q : ℝ × D.Surface => E q.1 q.2) →
      ContMDiff (𝓘(ℝ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ))) (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) ∞
        fun q : ℝ × D.Surface × ℝ => (E (q.1 * χ q.2.2) q.2.1, q.2.2) := fun hE =>
    (hE.comp (hχ.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd)
  obtain ⟨Φ, hΦ, h⟩ := exists_isotopic_collar hC hi (T := fun s z => (Ψ (s * χ z.2) z.1, z.2))
    (T' := fun s z => ((Ψ (s * χ z.2)).symm z.1, z.2)) (hs (E := fun s => Ψ s) hΨ)
    (fun s => (hs (E := fun s => (Ψ s).symm) hΨ').comp (contMDiff_const.prodMk contMDiff_id))
    (fun s z => Prod.ext ((Ψ _).symm_apply_apply _) rfl)
    (fun s z => Prod.ext ((Ψ _).apply_symm_apply _) rfl)
    (fun z => Prod.ext (by simp only [zero_mul, hΨ0]) rfl) (r := 2) fun s p t ht => by
      simp only [χ.zero_of_le_dist (x := t) (by simpa [Real.dist_eq, χ] using ht.le), mul_zero,
        hΨ0]
  refine ⟨Φ, hΦ, fun p => ?_⟩
  rw [← hC0, h, ← hC0]
  simp only [one_mul, χ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one), hΨ1]

/-- **Smooth functions on an embedded circle** of a closed surface extend to the surface. -/
theorem exists_contMDiff_comp_eq {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {γ : Circle → S}
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ) {f : Circle → ℝ}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ f) :
    ∃ h : S → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ h ∧ ∀ u, h (γ u) = f u := by
  obtain ⟨n, e, he, hemb, hed⟩ :=
    exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, ℂ)) (M := S)
  obtain ⟨g, hg, hgf⟩ := Manifold.exists_contDiff_eq_on_track (F := fun q : ℝ × Circle => e (γ q.2))
    ((he.comp hγ.contMDiff).comp contMDiff_snd) (isCompact_singleton (x := (0 : ℝ)))
    (fun t _ => hemb.injective.comp hγ.isEmbedding.injective) (fun t _ x => by
      have := mfderiv_comp x (he.mdifferentiableAt (by simp))
        (hγ.contMDiff.mdifferentiableAt (x := x) (by simp))
      exact this ▸ (hed _).comp ((hγ.isImmersion.isImmersionAt x).mfderiv_injective (by simp))) hf
  exact ⟨fun p => g (0, e p), hg.contMDiff.comp (contMDiff_const.prodMk_space he),
    fun u => hgf 0 rfl u⟩

/-- The knot on a smoothly embedded circle of the surface. -/
theorem exists_surfaceKnot (D : AnalyticDiagram o) {γ : Circle → D.Surface}
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ) :
    ∃ K : Knot.Link (𝓡 3) Y 1, ∀ t, K 0 t = D.inclusion (γ (Circle.exp t)) := by
  have hC := D.isDiagram.complexStructure
  have hb := hγ.comp_circleExp (by simp)
  exact ⟨⟨fun _ => D.inclusion ∘ γ ∘ Circle.exp, fun _ => hC.contMDiff.comp hb.1,
    fun _ => hb.2.1.comp D.inclusion, fun _ t h => by
      rw [mfderiv_comp t (hC.contMDiff.mdifferentiableAt (by simp))
        (hb.1.mdifferentiableAt (by simp))] at h
      refine hb.2.2.1 t (ContinuousLinearMap.ext fun v => hC.injective_mfderiv _ ?_)
      have := DFunLike.congr_fun h v
      exact this.trans (map_zero _).symm,
    fun i j s t h => ⟨Subsingleton.elim i j, hb.2.2.2 s t (hC.isEmbedding.injective h)⟩⟩,
    fun t => rfl⟩

/-- **Raising the surface** in its collar: the point over `p` goes to the height `h p`. -/
theorem exists_isotopic_raise {S : Type*} [TopologicalSpace S] [CompactSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] {C : S × ℝ → Y}
    (hC : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) (𝓡 3) ∞ C) (hi : Injective C) {h : S → ℝ}
    (hh : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ h) :
    ∃ Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y, Manifold.IsSmoothlyIsotopicRefl Φ ∧
      ∀ p, |h p| < 1 / 2 → Φ (C (p, 0)) = C (p, h p) := by
  obtain ⟨φ, hφ, h0, hadd, hfix, htr⟩ := FurtherProofs.FloerNaturality.exists_lineFlow
  have hs : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ))) (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) ∞
      fun q : ℝ × S × ℝ => (q.2.1, φ (q.1 * h q.2.1) q.2.2) :=
    (contMDiff_fst.comp contMDiff_snd).prodMk (hφ.contMDiff.comp
      ((contMDiff_fst.mul (hh.comp (contMDiff_fst.comp contMDiff_snd))).prodMk_space
        (contMDiff_snd.comp contMDiff_snd)))
  have hinv : ∀ a x, φ (-a) (φ a x) = x := fun a x => by rw [← hadd, neg_add_cancel, h0]
  obtain ⟨Φ, hΦ, hT⟩ := exists_isotopic_collar hC hi (T := fun s z => (z.1, φ (s * h z.1) z.2))
    (T' := fun s z => (z.1, φ (-s * h z.1) z.2)) hs
    (fun s => hs.comp (contMDiff_const.prodMk contMDiff_id))
    (fun s z => Prod.ext rfl (by simp only [neg_mul, hinv]))
    (fun s z => Prod.ext rfl (by
      have := hinv (-(s * h z.1)) z.2
      rwa [neg_neg, ← neg_mul] at this))
    (fun z => by simp only [zero_mul, h0]) (r := 1)
    fun s p t ht => Prod.ext rfl (hfix _ _ ht.le)
  exact ⟨Φ, hΦ, fun p hp => by rw [hT]; simp only [one_mul, htr _ hp]⟩

/-- **The pushed knot.**  A circle of the surface consists of an arc that misses the lower circles
and of one that misses the upper circles.  The knot on it is isotopic to a knot of which the diagram
with the two common ends of the arcs as basepoints is a diagram. -/
theorem exists_isKnotDiagram_pushed (D : AnalyticDiagram o) {γ : Circle → D.Surface}
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ) {a b : ℝ} (hab : a < b)
    (hba : b < a + 2 * π) (h₁ : ∀ t ∈ Icc a b, γ (Circle.exp t) ∉ circleSet D.lower)
    (h₂ : ∀ t ∈ Icc b (a + 2 * π), γ (Circle.exp t) ∉ circleSet D.upper)
    {K : Knot.Link (𝓡 3) Y 1} (hK : ∀ t, K 0 t = D.inclusion (γ (Circle.exp t))) :
    ∃ Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y, Manifold.IsSmoothlyIsotopicRefl Φ ∧
      IsKnotDiagram D.genus 1 D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
        (fun i => D.inclusion ∘ D.upper i) (fun _ => D.inclusion (γ (Circle.exp b)))
        (fun _ => D.inclusion (γ (Circle.exp a))) (K.mapDiffeo Φ) := by
  have := compactSpace_surface D
  obtain ⟨C, hC, hi, hC0, hl, hu⟩ := exists_surfaceCollar D
  -- the height of the points of the knot
  obtain ⟨t₀, c, rfl, rfl⟩ : ∃ t₀ c, a = t₀ - c ∧ b = t₀ + c :=
    ⟨(a + b) / 2, (b - a) / 2, by ring, by ring⟩
  have hc0 : 0 < c := by linarith
  have hcπ : c < π := by linarith
  let f : Circle → ℝ := fun u =>
    (Real.cos c - ((u : ℂ) * Complex.exp (-(t₀ * Complex.I))).re) / 4
  have hfe : ∀ t, f (Circle.exp t) = -1 * (Real.cos (t - t₀) - Real.cos c) / 4 := fun t => by
    simp only [f, Circle.coe_exp, ← Complex.exp_add]
    rw [show (t : ℂ) * Complex.I + -(t₀ * Complex.I) = ((t - t₀ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_re]
    ring
  have hf : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ f := by
    have h : ContDiff ℝ ∞ fun u : ℂ =>
        (Real.cos c - (u * Complex.exp (-(t₀ * Complex.I))).re) / 4 := (contDiff_const.sub
      (Complex.reCLM.contDiff.comp (contDiff_id.mul contDiff_const))).div_const _
    exact h.contMDiff.comp Manifold.contMDiff_circle_coe
  have hlt : ∀ t, |f (Circle.exp t)| < 1 / 2 := fun t => by
    have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hcπ.le hc0
    have h2 := Real.cos_lt_cos_of_nonneg_of_le_pi hc0.le le_rfl hcπ
    rw [Real.cos_zero] at h1
    rw [Real.cos_pi] at h2
    rw [hfe, abs_lt]
    constructor <;> linarith [Real.cos_le_one (t - t₀), Real.neg_one_le_cos (t - t₀)]
  obtain ⟨h, hh, hhf⟩ := exists_contMDiff_comp_eq hγ hf
  obtain ⟨Φ, hΦ, hΦC⟩ := exists_isotopic_raise hC hi hh
  let P : ℝ → ℝ → Y := fun t δ => C (γ (Circle.exp t), δ)
  have hP : (K.mapDiffeo Φ 0 : ℝ → Y) =
      fun t => P t (-1 * (Real.cos (t - t₀) - Real.cos c) / 4) := funext fun t => by
    rw [Knot.Link.mapDiffeo_apply, hK, ← hC0, hΦC _ (by rw [hhf]; exact hlt t), hhf, hfe]
  have hPc : Continuous fun p : ℝ × ℝ => P p.1 p.2 := hC.contMDiff.continuous.comp
    ((hγ.contMDiff.continuous.comp (Circle.exp.continuous.comp continuous_fst)).prodMk
      continuous_snd)
  have hPi : ∀ {t t' δ δ' : ℝ}, |δ| ≤ 1 / 2 → |δ'| ≤ 1 / 2 → P t δ = P t' δ' →
      δ = δ' ∧ ∃ k : ℤ, t - t' = k * (2 * π) := fun {t t' δ δ'} _ _ h => by
    have h' := hi h
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hγ.isEmbedding.injective (congrArg Prod.fst h'))
    exact ⟨congrArg Prod.snd h', k, by rw [hk]; ring⟩
  -- the diagram
  obtain ⟨hd, htr, -⟩ := isPointedHeegaardDiagram_one_iff.1 D.isDiagram.isPointed
  have hmem : ∀ p, D.inclusion p ∈ D.lowerBody ∩ D.upperBody := fun p => by
    rw [← hC0]
    exact ⟨(hl p 0).2 le_rfl, (hu p 0).2 le_rfl⟩
  have hι := D.isDiagram.complexStructure.isEmbedding.injective
  have hcs : ∀ {n : ℕ} (δ : Fin n → Circle → D.Surface) (p : D.Surface),
      D.inclusion p ∈ circleSet (fun i => D.inclusion ∘ δ i) ↔ p ∈ circleSet δ := fun δ p => by
    simp only [circleSet, mem_iUnion, mem_range, comp_apply, hι.eq_iff]
  have hper : Circle.exp (t₀ - c + 2 * π) = Circle.exp (t₀ - c) := Circle.periodic_exp _
  have hz₁ := h₁ (t₀ - c) ⟨le_rfl, hab.le⟩
  have hz₂ := hper ▸ h₂ (t₀ - c + 2 * π) ⟨hba.le, le_rfl⟩
  have hw₁ := h₁ (t₀ + c) ⟨hab.le, le_rfl⟩
  have hw₂ := h₂ (t₀ + c) ⟨le_rfl, hba.le⟩
  have hends : ∀ t, Real.cos (t - t₀) = Real.cos c →
      K.mapDiffeo Φ 0 t = D.inclusion (γ (Circle.exp t)) := fun t ht => by
    rw [hP, ← hC0]
    simp only [P, ht, sub_self, mul_zero, zero_div]
  have arc₁ := Manifold3.isPushedArc_of_cosine hPc hPi (H := D.lowerBody) (H' := D.upperBody)
    (C := circleSet fun i => D.inclusion ∘ D.lower i) (t₀ := t₀) hc0 hcπ (σ := -1) (by norm_num)
    (fun t δ h _ => (hl _ _).2 (by linarith))
    (fun t δ h _ => (hu _ _).trans ⟨fun h' => by linarith, fun h' => h'.ge⟩) fun x hx => by
      rw [show P (t₀ + c * x) 0 = D.inclusion _ from hC0 _, hcs]
      obtain ⟨hx₁, hx₂⟩ := abs_le.1 hx
      exact h₁ _ ⟨by nlinarith, by nlinarith⟩
  have arc₂ := Manifold3.isPushedArc_of_cosine hPc hPi (H := D.upperBody) (H' := D.lowerBody)
    (C := circleSet fun i => D.inclusion ∘ D.upper i) (t₀ := t₀ + π) (c := π - c) (by linarith)
    (by linarith) (σ := 1) (by norm_num) (fun t δ h _ => (hu _ _).2 (by linarith))
    (fun t δ h _ => (hl _ _).trans ⟨fun h' => by linarith, fun h' => h'.le⟩) fun x hx => by
      rw [show P (t₀ + π + (π - c) * x) 0 = D.inclusion _ from hC0 _, hcs]
      obtain ⟨hx₁, hx₂⟩ := abs_le.1 hx
      exact h₂ _ ⟨by nlinarith, by nlinarith⟩
  have hP₂ : (K.mapDiffeo Φ 0 : ℝ → Y) =
      fun t => P t (1 * (Real.cos (t - (t₀ + π)) - Real.cos (π - c)) / 4) := by
    rw [hP]
    funext t
    rw [← sub_sub, Real.cos_sub_pi, Real.cos_pi_sub]
    congr 1
    ring
  rw [← hP] at arc₁
  rw [← hP₂, show t₀ + π - (π - c) = t₀ + c by ring,
    show t₀ + π + (π - c) = t₀ - c + 2 * π by ring] at arc₂
  have e₁ : P (t₀ - c) 0 = D.inclusion (γ (Circle.exp (t₀ - c))) := hC0 _
  have e₂ : P (t₀ + c) 0 = D.inclusion (γ (Circle.exp (t₀ + c))) := hC0 _
  have e₃ : P (t₀ - c + 2 * π) 0 = D.inclusion (γ (Circle.exp (t₀ - c))) :=
    (hC0 _).trans (by rw [hper])
  have key := Manifold3.isKnotDiagram_one_of_isPushedArc (K := K.mapDiffeo Φ) hd htr
    (w := D.inclusion (γ (Circle.exp (t₀ + c)))) (z := D.inclusion (γ (Circle.exp (t₀ - c))))
    ⟨hmem _, fun h => h.elim (fun h => hw₁ ((hcs _ _).1 h)) fun h => hw₂ ((hcs _ _).1 h)⟩
    ⟨hmem _, fun h => h.elim (fun h => hz₁ ((hcs _ _).1 h)) fun h => hz₂ ((hcs _ _).1 h)⟩
    (fun h => by
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hγ.isEmbedding.injective (hι h))
      have h1 : (0 : ℝ) < k := by nlinarith
      have h2 : (k : ℝ) < 1 := by nlinarith
      exact (Int.cast_pos.1 h1).not_ge (Int.lt_add_one_iff.1 (by exact_mod_cast h2)))
    hab hba (hends _ (by rw [show t₀ - c - t₀ = -c by ring, Real.cos_neg]))
    (hends _ (by rw [add_sub_cancel_left])) (e₁ ▸ e₂ ▸ arc₁) (e₂ ▸ e₃ ▸ arc₂)
  refine ⟨Φ, hΦ, ?_⟩
  convert key using 1 <;> funext i <;> rw [Subsingleton.elim i 0] <;> rfl

end FurtherNotions.KnotFloer

end
