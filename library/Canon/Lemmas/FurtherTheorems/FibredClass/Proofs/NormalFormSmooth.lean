/-
Disjoint curves of a compact surface with boundary are made smooth by a homeomorphism.
-/
import Canon.Lemmas.Checks.SurfaceCurves.Straightening
import Canon.Lemmas.Surface.NormalCurve.SubSystem
import Canon.Surface.NielsenThurstonTypes.Proofs.ClosedReduction.CurveHomotopic

/-!
# Smooth curves in the classes of given curves

Disjoint simple closed curves in the interior of a compact oriented surface, given as topological
curves, are carried onto smooth ones by a homeomorphism of the surface which keeps the free
homotopy class of each of them.

## Main result

* `FurtherTheorems.FibredClass.exists_homeomorph_curveSystem`.
-/

open scoped Manifold ContDiff
open Set Function Topology TopologicalSpace Surface

noncomputable section

namespace FurtherTheorems.FibredClass

/-- A homeomorphism of the annulus keeps the free homotopy class of the core. -/
theorem curveHomotopic_core (e : Circle × ℝ ≃ₜ Circle × ℝ) :
    CurveHomotopic (e '' {q | q.2 = 0}) {q : Circle × ℝ | q.2 = 0} := by
  have hl : IsEmbedding (FiniteOrderSimple.levelCircle 0) :=
    .of_comp (FiniteOrderSimple.levelCircle 0).continuous continuous_fst IsEmbedding.id
  have hr : range (FiniteOrderSimple.levelCircle 0) = {q : Circle × ℝ | q.2 = 0} := by
    ext q
    exact ⟨fun ⟨z, hz⟩ => hz ▸ rfl, fun hq => ⟨q.1, Prod.ext rfl hq.symm⟩⟩
  have hr' : range ((e : C(Circle × ℝ, Circle × ℝ)).comp (FiniteOrderSimple.levelCircle 0)) =
      e '' {q | q.2 = 0} := by
    rw [← hr, ← range_comp]
    rfl
  rcases FiniteOrderSimple.homotopic_levelCircle_or_inv e with h | h
  · exact ⟨_, _, e.isEmbedding.comp hl, hr', hl, hr, h⟩
  · refine ⟨_, (FiniteOrderSimple.levelCircle 0).comp Circle.invMap, e.isEmbedding.comp hl, hr',
      hl.comp (Homeomorph.inv Circle).isEmbedding, ?_, h⟩
    rw [← hr]
    exact (Homeomorph.inv Circle).surjective.range_comp (FiniteOrderSimple.levelCircle 0)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A change of speed keeps a velocity from vanishing. -/
theorem mfderiv_comp_mul_ne_zero {f : ℝ → S} {k t : ℝ} (hk : k ≠ 0)
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) f (k * t))
    (h : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) f (k * t) ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => f (k * t)) t ≠ 0 := by
  have hlin : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => k * s) t
      (k • ContinuousLinearMap.id ℝ ℝ) :=
    ((hasFDerivAt_id (𝕜 := ℝ) t).const_mul k).hasMFDerivAt
  intro h0
  have hd : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (f ∘ fun s : ℝ => k * s) t = 0 := h0
  rw [mfderiv_comp t hf hlin.mdifferentiableAt, hlin.mfderiv] at hd
  refine h (ContinuousLinearMap.ext fun v => ?_)
  have hv := DFunLike.congr_fun hd (k⁻¹ • v)
  refine Eq.trans ?_ hv
  exact congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) f (k * t)) (smul_inv_smul₀ hk v).symm

/-- A level circle of a smooth annulus is a smooth closed curve. -/
theorem isCurveSystem_level [BoundarylessManifold (𝓡∂ 2) S] {U : Opens S}
    (Ψ : (Circle × ℝ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ U) (r : ℝ) :
    IsCurveSystem fun (_ : Fin 1) (t : ℝ) => (Ψ (Circle.exp (2 * Real.pi * t), r) : S) := by
  have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => 2 * Real.pi * t :=
    (contDiff_const.mul contDiff_id).contMDiff
  have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun t : ℝ => (Ψ (Circle.exp t, r) : S) :=
    (Checks.contMDiff_level Ψ r).comp contMDiff_circleExp
  refine ⟨fun _ => h1.comp h2, fun _ t => ?_, fun _ t h => ?_, fun i j t t' h => ?_,
    fun _ t => BoundarylessManifold.isInteriorPoint⟩
  · simp [mul_add, Circle.exp_add]
  · exact mfderiv_comp_mul_ne_zero (by positivity) (h1.mdifferentiableAt (by simp))
      (Manifold.mfderiv_comp_circleExp_ne_zero
        ((Checks.contMDiff_level Ψ r).mdifferentiableAt (by simp))
        (Checks.injective_mfderiv_level Ψ r _)) h
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst (Ψ.injective (Subtype.ext h)))
    exact ⟨Subsingleton.elim i j, -m,
      mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) (by push_cast; linarith)⟩

variable [T2Space S]

/-- A topological curve in an open part of the interior lies in an annulus there, which has a
homeomorphism with compact support carrying the curve onto a smooth one of the same class. -/
theorem exists_annulus_straightening (o : Manifold.Orientation (𝓡∂ 2) S) {c G : Set S}
    (hc : IsSimpleClosedCurve c) (hG : IsOpen G) (hcG : c ⊆ G)
    (hGi : G ⊆ (𝓡∂ 2).interior S) :
    ∃ (ψ : Circle × ℝ → S) (g : Circle × ℝ ≃ₜ Circle × ℝ) (A C : Set (Circle × ℝ))
      (γ : Fin 1 → ℝ → S), IsOpenEmbedding ψ ∧ range ψ ⊆ G ∧
      IsCompact A ∧ (∀ q ∉ A, g q = q) ∧ ψ '' C = c ∧ IsCurveSystem γ ∧
      ψ '' (g '' C) = range (γ 0) ∧ CurveHomotopic C (g '' C) := by
  obtain ⟨γ, hγ, hγc⟩ := hc
  have hγG : ∀ z, γ z ∈ G := fun z => hcG (hγc ▸ mem_range_self z)
  let V : Opens S := ⟨G, hG⟩
  have : BoundarylessManifold (𝓡∂ 2) V :=
    ⟨fun x => ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 (hGi x.2)⟩
  obtain ⟨b, hb, hb0⟩ := FiniteOrderSimple.exists_collar (o.restrictOpens V)
    (γ₀ := ⟨fun z => ⟨γ z, hγG z⟩, hγ.continuous.subtype_mk _⟩) (hγ.codRestrict _ hγG)
  obtain ⟨U, Ψ, e, he⟩ := FiniteOrderSimple.exists_smooth_annulus_of_isOpenEmbedding
    (o.restrictOpens V) hb
  set C : Set (Circle × ℝ) := e '' {q | q.2 = 0} with hCdef
  have hC : IsSimpleClosedCurve C :=
    (isSimpleClosedCurve_image_homeomorph e _).2 (isSimpleClosedCurve_circle_prod_level 0)
  have hCd : ¬ BoundsDisk C := fun h => not_isContractibleCurve_circle_prod_level (0 : ℝ)
    ((boundsDisk_image_homeomorph e _).1 h).isContractibleCurve
  obtain ⟨g, r, A, hA, hgA, hgC⟩ := Checks.exists_homeomorph_level hC hCd
  refine ⟨fun q => ((Ψ q : V) : S), g, A, C, _, V.isOpenEmbedding'.comp
    (U.isOpenEmbedding'.comp Ψ.toHomeomorph.isOpenEmbedding), ?_, hA, hgA, ?_,
    (isCurveSystem_level Ψ r).coe_opens, ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact (Ψ q : V).2
  · rw [image_image]
    simp only [he]
    rw [← hγc]
    ext x
    constructor
    · rintro ⟨⟨z, t⟩, rfl : t = 0, rfl⟩
      exact ⟨z, (congrArg Subtype.val (hb0 z)).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(z, 0), rfl, congrArg Subtype.val (hb0 z)⟩
  · rw [hgC, ← range_comp]
    refine (Surjective.range_comp (f := fun t : ℝ => Circle.exp (2 * Real.pi * t)) (fun z => ?_)
      fun z => ((Ψ (z, r) : V) : S)).symm
    obtain ⟨a, rfl⟩ := Circle.exp_surjective z
    exact ⟨a / (2 * Real.pi), congrArg Circle.exp (mul_div_cancel₀ a (by positivity))⟩
  · have h1 := curveHomotopic_core e
    have h2 := curveHomotopic_core (e.trans g)
    rw [show ⇑(e.trans g) = g ∘ e from rfl, image_comp] at h2
    exact h1.trans h2.symm

/-- **Making curves smooth.**  A homeomorphism of the surface carries disjoint simple closed curves
of its interior onto smooth ones in the same free homotopy classes. -/
theorem exists_homeomorph_curveSystem [CompactSpace S] (o : Manifold.Orientation (𝓡∂ 2) S)
    {n : ℕ} {c : Fin n → Set S} (hc : ∀ i, IsSimpleClosedCurve (c i))
    (hd : Pairwise (Disjoint on c)) (hi : ∀ i, c i ⊆ (𝓡∂ 2).interior S) :
    ∃ (f : S ≃ₜ S) (γ : Fin n → ℝ → S), IsCurveSystem γ ∧ ∀ i, f '' c i = range (γ i) ∧
      CurveHomotopic (c i) (range (γ i)) := by
  obtain ⟨G, hG, hcG, hGG⟩ := MarkedSurface.exists_isOpen_pairwise_disjoint_of_isCompact
    (K := c) (fun i => (hc i).isCompact) fun i j hij => hd hij
  choose ψ g A C γ hψ hψG hA hgA hψC hγ hgC hh using fun i =>
    exists_annulus_straightening o (hc i)
      ((hG i).inter ((𝓡∂ 2).isOpen_interior (M := S) (n := ∞) (by simp)))
      (subset_inter (hcG i) (hi i)) inter_subset_right
  have hψd : ∀ {i j p q}, ψ i p = ψ j q → i = j := fun {i j p q} h => by
    by_contra hne
    exact (hGG i j hne).le_bot ⟨(hψG i ⟨p, rfl⟩).1, h ▸ (hψG j ⟨q, rfl⟩).1⟩
  -- one open embedding of the disjoint union of the annuli
  let j : Fin n × Circle × ℝ → S := fun q => ψ q.1 q.2
  have hj : IsOpenEmbedding j := by
    refine .of_continuous_injective_isOpenMap
      (continuous_prod_of_discrete_left.2 fun i => (hψ i).continuous) ?_
      (isOpenMap_prod_of_discrete_left.2 fun i => (hψ i).isOpenMap)
    rintro ⟨i, q⟩ ⟨i', q'⟩ h
    obtain rfl : i = i' := hψd h
    exact Prod.ext rfl ((hψ i).injective h)
  obtain ⟨f, hf⟩ := Manifold3.exists_homeomorph_extend hj (g := fun q => (q.1, g q.1 q.2))
    (A := ⋃ i, {i} ×ˢ A i)
    (continuous_prod_of_discrete_left.2 fun i => continuous_const.prodMk (g i).continuous)
    ⟨fun ⟨i, q⟩ ⟨i', q'⟩ h => by
      obtain rfl : i = i' := congrArg Prod.fst h
      exact Prod.ext rfl ((g i).injective (congrArg Prod.snd h)),
      fun ⟨i, q⟩ => ⟨(i, (g i).symm q), Prod.ext rfl ((g i).apply_symm_apply q)⟩⟩
    (isCompact_iUnion fun i => isCompact_singleton.prod (hA i))
    fun ⟨i, q⟩ hq => Prod.ext rfl (hgA i q fun h => hq (mem_iUnion.2 ⟨i, rfl, h⟩))
  refine ⟨f, fun i => γ i 0, ⟨fun i => (hγ i).contMDiff 0, fun i => (hγ i).periodic 0,
    fun i => (hγ i).mfderiv_ne_zero 0, fun i i' t t' h => ?_, fun i => (hγ i).isInteriorPoint 0⟩,
    fun i => ⟨?_, ?_⟩⟩
  · have hmem : ∀ i t, γ i 0 t ∈ range (ψ i) := fun i t =>
      image_subset_range _ _ ((hgC i).symm.subset (mem_range_self t))
    obtain ⟨p, hp⟩ := hmem i t
    obtain ⟨q, hq⟩ := hmem i' t'
    obtain rfl : i = i' := hψd (hp.trans (h.trans hq.symm))
    exact ⟨rfl, ((hγ i).eq_imp 0 0 t t' h).2⟩
  · rw [← hψC i, image_image, ← hgC i, image_image]
    exact image_congr fun q _ => hf (i, q)
  · rw [← hψC i, ← hgC i]
    exact (hh i).image (hψ i).isEmbedding

end FurtherTheorems.FibredClass
