/-
Closed curves beside a surface and the top summand of instanton homology.
-/
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.MarkedTorus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ReglueExcision
import Canon.Lemmas.FurtherProofs.InstantonKnot.Fibred.Duality
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.DoubleExcision

/-!
# Closed curves beside a surface

The bundle over a three-manifold is changed along closed curves that lie in a surface parallel to
the fibre of a map to the circle.  By excision with the product of the surface and the circle this
does not enlarge the top summand of instanton homology.

## Main results

* `FurtherProofs.InstantonKnot.Laws.finrank_topEigenspace_union_le`
* `FurtherProofs.InstantonKnot.Laws.finrank_topEigenspace_conj_union_le`: with the other
  orientation.
-/

noncomputable section

open Set Filter Function Topology Complex Module
open scoped Manifold ContDiff ComplexConjugate TensorProduct

namespace FurtherProofs.InstantonKnot

open PropertyP InstantonFloer.Admissible

/-- A tensor product with at most a line is not larger than the first factor. -/
theorem finrank_le_of_bijOn {A P B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup P]
    [Module ℂ P] [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ A] [FiniteDimensional ℂ P]
    {U : Submodule ℂ A} {U' : Submodule ℂ P} {V : Submodule ℂ B} {e : A →ₗ[ℂ] P →ₗ[ℂ] B}
    (he : BijOn (TensorProduct.lift e) (Submodule.map₂ (TensorProduct.mk ℂ A P) U U') V)
    (h : finrank ℂ U' ≤ 1) : finrank ℂ V ≤ finrank ℂ U := by
  obtain ⟨y, hy⟩ := (Submodule.finrank_le_one_iff_isPrincipal U').1 h
  rw [← map_flip he hy]
  exact Submodule.finrank_map_le _ _

/-- The preimage of a curve under a local diffeomorphism. -/
theorem IsCurveAt.preimage {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M']
    [ChartedSpace H' M'] {w : Set M'} {φ : M → M'} {x : M} (h : IsCurveAt I' w (φ x))
    (hφ : IsLocalDiffeomorphAt I I' ∞ φ x) : IsCurveAt I (φ ⁻¹' w) x := by
  have h1 := hφ.contMDiffAt.continuousAt
  refine h.imp (fun h => h1.eventually h) fun ⟨f, hf, hf', h⟩ =>
    ⟨f ∘ φ, hf.comp x hφ.contMDiffAt, ?_, h1.eventually h⟩
  rw [mfderiv_comp x (hf.mdifferentiableAt (by simp)) (hφ.contMDiffAt.mdifferentiableAt (by simp))]
  exact hf'.comp (hφ.mfderivToContinuousLinearEquiv (by simp)).surjective

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] {oS : Manifold.Orientation (𝓡 2) S} {g : ℕ}
  {F : Set S}

/-- **The product of a surface with the circle,** with a closed curve that runs straight over the
points of `F` and has a part `L` beside the surface. -/
theorem exists_marked_product (oS : Manifold.Orientation (𝓡 2) S) (hg : Surface.IsOfType S g 0 0)
    (hF : F.Finite) (hodd : Odd F.ncard) {L : Set (S × ℝ)} (hL : L ⊆ univ ×ˢ Ioo (1 / 4) (3 / 4))
    (hW : ∀ p, IsCurveAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F ×ˢ univ ∪ L) p) :
    ∃ (C : Marked) (q : S × ℝ → C.Y), Manifold3.IsMappingTorusMap oS (.refl _ S ∞) C.orientation q ∧
      (∀ p t, C.surface (q (p, t)) = exp (2 * Real.pi * t * I)) ∧
      C.curve = q '' (F ×ˢ univ ∪ L) ∧ IsOddSurface C.curve C.surface g ∧
        IsProduct S C.surface := by
  obtain ⟨A, q, hq, hθ, -, -, -, -⟩ := exists_marked_of_diffeomorph (f := .refl (𝓡 2) S ∞)
    (e := fun _ => 1) hg (Manifold.Orientation.Preserves.id oS) hF hodd (fun _ _ => rfl)
    contMDiff_const (fun _ => norm_one) (fun _ => rfl) (.inl rfl)
  have h1 : ∀ p, ∀ t ∈ Ioo (-(1 / 4) : ℝ) (5 / 4),
      q (p, t) ∈ q '' (F ×ˢ univ ∪ L) ↔ (p, t) ∈ F ×ˢ univ ∪ L := fun p t ht => by
    rw [apply_mem_image_iff hq (fun _ _ => rfl) hL p ht]
    simp
  have h2 : ∀ y, IsCurveAt (𝓡 3) (q '' (F ×ˢ univ ∪ L)) y := fun y => by
    obtain ⟨p, t, ht, rfl⟩ := exists_mem_Ioc_apply_eq hq y
    refine (hW (p, t)).of_isLocalDiffeomorphAt (hq.isLocalDiffeomorph _) ?_
    filter_upwards [continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds
      (show (p, t).2 ∈ Ioo (-(1 / 4) : ℝ) (5 / 4) from ⟨by linarith [ht.1], by linarith [ht.2]⟩))]
      with x hx
    exact h1 x.1 x.2 hx
  obtain ⟨n, c, hc⟩ := exists_isCircles_of_isCurveAt h2
  have hd := isDual_of_height hq A.contMDiff_surface.continuous hθ
  have h3 : IsOddSurface (q '' (F ×ˢ univ ∪ L)) A.surface g := by
    refine hc.isOddSurface (m := fun t => 2 * Real.pi * t) ⟨A.contMDiff_surface, A.norm_surface⟩
      (fun s => hq.isLocalDiffeomorph _) (fun s s' h => congrArg Prod.fst
        (eq_of_apply_eq hq (by simp) h)) hd.eq_one_iff ((hasDerivAt_id 0).const_mul _)
      (by positivity) (fun s => .of_forall fun p => ?_) hg hF hodd fun s => ?_
    · rw [← Prod.mk.eta (p := p), hθ]
      push_cast
      rfl
    · filter_upwards [continuous_snd.continuousAt.eventually (isOpen_Ioo.mem_nhds
        (show (s, (0 : ℝ)).2 ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) by norm_num))] with x hx
      rw [← Prod.mk.eta (p := x), h1 x.1 x.2 ⟨hx.1, hx.2.trans (by norm_num)⟩, mem_union,
        or_iff_left fun h => (hL h).2.1.not_gt hx.2]
      simp
  refine ⟨h3.marked A.orientation, q, hq, hθ, rfl, h3, q, hq.isLocalDiffeomorph,
    hq.apply_apply_add_one, ?_, hθ⟩
  have h4 := hq.isPresentation.bijOn_Ico 0
  rwa [univ_prod, ← zero_add (1 : ℝ)]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  {o : Manifold.Orientation (𝓡 3) N} {E : N → ℂ} {J : S × ℝ → N} {ρ δ t₀ : ℝ} {w β : Set N}
  {n m : ℕ} {c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯} {b : Fin m → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯}

/-- An increasing function with values below `δ` and the value `t₀` at a half. -/
theorem exists_level_function (ht₀ : t₀ ∈ Ioo 0 δ) : ∃ l : ℝ → ℝ, ContDiff ℝ ∞ l ∧
    (∀ t, 0 < deriv l t) ∧ l 0 = 0 ∧ l (1 / 2) = t₀ ∧ ∀ t, |l t| < δ := by
  have hδ : 0 < δ := ht₀.1.trans ht₀.2
  have hπ := Real.pi_pos
  let x := t₀ / δ * (Real.pi / 2)
  have hx : 0 < x ∧ x < Real.pi / 2 := ⟨mul_pos (div_pos ht₀.1 hδ) (by positivity),
    mul_lt_of_lt_one_left (by positivity) ((div_lt_one hδ).2 ht₀.2)⟩
  have hk : 0 < 2 * Real.tan x := mul_pos two_pos (Real.tan_pos_of_pos_of_lt_pi_div_two hx.1 hx.2)
  have hd : ∀ t, HasDerivAt (fun t => δ / (Real.pi / 2) * Real.arctan (2 * Real.tan x * t))
      (δ / (Real.pi / 2) * (1 / (1 + (2 * Real.tan x * t) ^ 2) * (2 * Real.tan x))) t := fun t => by
    have h1 := (hasDerivAt_id t).const_mul (2 * Real.tan x)
    rw [mul_one] at h1
    exact h1.arctan.const_mul _
  refine ⟨fun t => δ / (Real.pi / 2) * Real.arctan (2 * Real.tan x * t), contDiff_const.mul
    (Real.contDiff_arctan.comp (contDiff_const.mul contDiff_id)), fun t => ?_, by simp, ?_,
    fun t => ?_⟩
  · rw [(hd t).deriv]
    positivity
  · have h1 : 2 * Real.tan x * (1 / 2) = Real.tan x := by ring
    simp only [h1, Real.arctan_tan (by linarith [hx.1]) hx.2, x]
    field_simp
  · rw [abs_mul, abs_of_pos (by positivity)]
    refine (mul_lt_mul_of_pos_left (abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan _,
      Real.arctan_lt_pi_div_two _⟩) (by positivity)).trans_eq ?_
    field_simp

/-- **Closed curves beside a surface** do not enlarge the top summand. -/
theorem Laws.finrank_topEigenspace_union_le (L : Laws) (hE : IsCircleMap E) (hJ : IsCollar E J ρ)
    (hρ : ρ < Real.pi) (hg : Surface.IsOfType S g 0 0) (hg0 : 0 < g) (hc : IsCircles w c)
    (hF : F.Finite) (hodd : Odd F.ncard) (hδ : δ ≤ ρ)
    (hw : ∀ t, |t| < δ → ∀ s, J (s, t) ∈ w ↔ s ∈ F) (hb : IsCircles β b) (hwβ : Disjoint w β)
    (ht₀ : t₀ ∈ Ioo 0 δ) (hβ : β ⊆ range fun s => J (s, t₀)) {a : FloerData o w}
    (d : OrientationData a) {a' : FloerData o (w ∪ β)} (d' : OrientationData a') :
    finrank ℂ ↥(topEigenspace (d'.muOfMap E) d'.muPoint g) ≤
      finrank ℂ ↥(topEigenspace (d.muOfMap E) d.muPoint g) := by
  have := hg.connectedSpace
  have hδ0 : 0 < δ := ht₀.1.trans ht₀.2
  obtain ⟨l, hl, hl', hl0, hl1, hlδ⟩ := exists_level_function ht₀
  have hlm : StrictMono l := strictMono_of_deriv_pos hl'
  have hlρ : ∀ t, l t ∈ Ioo (-ρ) ρ := fun t => abs_lt.1 ((hlδ t).trans_le hδ)
  let u : S × ℝ → N := fun p => J (p.1, l p.2)
  have hu : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ u := fun p =>
    (isLocalDiffeomorph_stretch (.refl (𝓡 2) S ∞) hl hl' p).comp _ _
      (hJ.isLocalDiffeomorphAt _ _ (hlρ p.2))
  have hui : Injective u := fun p p' h => by
    have h1 := Prod.ext_iff.1 (hJ.injOn (mk_mem_prod (mem_univ _) (hlρ p.2))
      (mk_mem_prod (mem_univ _) (hlρ p'.2)) h)
    exact Prod.ext h1.1 (hlm.injective h1.2)
  have huw : ∀ p, u p ∈ w ↔ p.1 ∈ F := fun p => hw _ (hlδ p.2) p.1
  -- the curves in the collar
  let X : Set (S × ℝ) := u ⁻¹' β
  have hX : X ⊆ univ ×ˢ Ioo (1 / 4) (3 / 4) := fun p hp => by
    obtain ⟨s, hs⟩ := hβ hp
    have h1 := congrArg Prod.snd (hJ.injOn (mk_mem_prod (mem_univ s) (hl1 ▸ hlρ (1 / 2)))
      (mk_mem_prod (mem_univ p.1) (hlρ p.2)) hs)
    rw [← hl1] at h1
    have h2 : 1 / 2 = p.2 := hlm.injective h1
    exact ⟨mem_univ _, by rw [← h2]; norm_num⟩
  have hXβ : u '' X = β := image_preimage_eq_of_subset fun y hy => by
    obtain ⟨s, rfl⟩ := hβ hy
    exact ⟨(s, 1 / 2), by simp only [u, hl1]⟩
  have hpre : F ×ˢ univ ∪ X = u ⁻¹' (w ∪ β) := by
    ext p
    simp [X, huw]
  obtain ⟨oS, hoS⟩ : ∃ oS : Manifold.Orientation (𝓡 2) S,
      (oS.prod Manifold3.realLine).Preserves o u := by
    obtain ⟨oS⟩ := hJ.nonempty_orientation hρ.le hE.contMDiff o
    rcases (oS.prod Manifold3.realLine).forall_preservesAt_or_forall_neg o (n := ∞) (by simp)
      isPreconnected_univ fun p _ => hu p with h | h
    · exact ⟨oS, fun p => h p trivial⟩
    · refine ⟨-oS, fun p => ?_⟩
      rw [Manifold.Orientation.neg_prod]
      exact (h p trivial).of_neg_right
  obtain ⟨C, q, hq, hθ, hC, hC1, hP⟩ := exists_marked_product oS hg hF hodd hX fun p => by
    rw [hpre]
    exact ((hc.union hb hwβ).isCurveAt (u p)).preimage (hu p)
  have h₁ := hc.isOddSurface_of_isCollar hE hJ hg hF hodd hδ0 hw
  have h₂ : IsOddSurface (w ∪ β) E g := (hc.union hb hwβ).isOddSurface_of_isCollar hE hJ hg hF hodd
    ht₀.1 fun t ht s => by
      rw [mem_union, hw t (ht.trans ht₀.2), or_iff_left fun h => ?_]
      obtain ⟨s', hs'⟩ := hβ h
      have h1 := congrArg Prod.snd (hJ.injOn (mk_mem_prod (mem_univ s') (hl1 ▸ hlρ (1 / 2)))
        (mk_mem_prod (mem_univ s) (abs_lt.1 ((ht.trans ht₀.2).trans_le hδ))) hs')
      exact ht.not_ge (h1.le.trans (le_abs_self t))
  have hR : IsSmoothlyReglued o o u u (.refl (𝓡 2) S ∞) (.refl N) :=
    { IsReglued.refl (hu.isLocalHomeomorph.isOpenEmbedding_of_injective hui) with
      isLocalDiffeomorph_source := hu
      isLocalDiffeomorph_target := hu
      isLocalDiffeomorphAt := fun y _ => (Diffeomorph.refl (𝓡 3) N ∞).isLocalDiffeomorph y
      preservesAt := fun y _ => o.preservesAt_id y }
  have hd : IsDual E u := isDual_of_isCollar hJ hE hρ hlm hl0 fun t => abs_lt.2 (hlρ t)
  obtain ⟨Y, hYg, hYl, hYr, hYd, -, -⟩ := hR.exists_excision (A := h₁.marked o) (B := h₂.marked o)
    (C := C) (P := F) (L := X) hg hoS hd hd (Set.ext fun p => (huw p).trans (by simp))
    (fun _ _ => rfl) hq hθ hX hC (congrArg₂ (· ∪ ·) (image_id w) hXβ).symm
  obtain ⟨ac, ⟨dc⟩⟩ := L.exists_data C
  obtain ⟨e, -, he, -⟩ := L.excision Y d dc d'
  rw [hYg, hYl, hYr, hYd] at he
  have : FiniteDimensional ℂ d.homology :=
    Marked.finiteDimensional_homology (A := h₁.marked o) d
  have := Marked.finiteDimensional_homology dc
  exact finrank_le_of_bijOn he (L.finrank_topEigenspace hg0 hC1 hP dc).le

/-- The same for the other orientation. -/
theorem Laws.finrank_topEigenspace_conj_union_le (L : Laws) (D : DualityLaw) (hE : IsCircleMap E)
    (hJ : IsCollar E J ρ) (hρ : ρ < Real.pi) (hg : Surface.IsOfType S g 0 0) (hg0 : 0 < g)
    (hc : IsCircles w c) (hF : F.Finite) (hodd : Odd F.ncard) (hδ : δ ≤ ρ)
    (hw : ∀ t, |t| < δ → ∀ s, J (s, t) ∈ w ↔ s ∈ F) (hb : IsCircles β b) (hwβ : Disjoint w β)
    (ht₀ : t₀ ∈ Ioo (-δ) 0) (hβ : β ⊆ range fun s => J (s, t₀)) {a : FloerData o w}
    (d : OrientationData a) {a' : FloerData (-o) (w ∪ β)} (d' : OrientationData a') :
    finrank ℂ ↥(topEigenspace (d'.muOfMap fun y => conj (E y)) d'.muPoint g) ≤
      finrank ℂ ↥(topEigenspace (d.muOfMap E) d.muPoint g) := by
  have := hg.connectedSpace
  have hδ0 : 0 < δ := by linarith [ht₀.1, ht₀.2]
  have hJ' := hJ.reverse hρ.le
  have hw' : ∀ t, |t| < δ → ∀ s, J (s, -t) ∈ w ↔ s ∈ F := fun t ht => hw _ (by rwa [abs_neg])
  have h₁ := hc.isOddSurface_of_isCollar hE hJ hg hF hodd hδ0 hw
  have h₂ := hc.isOddSurface_of_isCollar hE.star hJ' hg hF hodd hδ0 hw'
  obtain ⟨a₂, ⟨d₂⟩⟩ : ∃ a₂ : FloerData (-o) w, Nonempty (OrientationData a₂) :=
    L.exists_data (h₂.marked (-o))
  exact (L.finrank_topEigenspace_union_le hE.star hJ' hρ hg hg0 hc hF hodd hδ hw' hb hwβ
    (t₀ := -t₀) ⟨neg_pos.2 ht₀.2, neg_lt.1 ht₀.1⟩ (by simpa using hβ) d₂ d').trans
      (D.finrank_topEigenspace_eq L h₁ h₂ d d₂).symm.le

end FurtherProofs.InstantonKnot

end
