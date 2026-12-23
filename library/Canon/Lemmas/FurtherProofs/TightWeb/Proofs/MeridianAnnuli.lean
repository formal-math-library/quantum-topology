/-
The parts between the sutures of the exterior of a link are annuli.
-/
import Canon.Bridge.Proofs.Sutured.PieceBridge.Copy
import Canon.Lemmas.FurtherProofs.TightWeb.Exterior
import Canon.Lemmas.Surface.ChiMinus
import Canon.Lemmas.Surface.ClosedType
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.TopManifold.Basic.Basic
import Canon.Lemmas.TopManifold.FlatModels
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The annuli between meridians

In a copy of the exterior of a link, with two meridians of every component as sutures, the surface
`R` consists of two annuli for every component.  Each is a product of a meridian and an interval.

## Main results

* `FurtherProofs.TightWeb.exists_homeomorph_surfaceR`
* `FurtherProofs.TightWeb.hasChiMinus_surfaceR`
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

/-- The annulus is a surface. -/
private theorem isTopologicalManifold_annulus :
    TopManifold.IsTopologicalManifold 2 (unitInterval × Circle) := by
  have hcoe : Topology.IsEmbedding ((↑) : Circle → ℂ) := Topology.IsEmbedding.subtypeVal
  have := hcoe.secondCountableTopology
  have := hcoe.t2Space
  let P : ℝ × EuclideanSpace ℝ (Fin 1) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    ((Homeomorph.refl ℝ).prodCongr ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
      (Homeomorph.funUnique (Fin 1) ℝ))).trans
        (Homeomorph.finTwoArrow.symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm.toHomeomorph)
  have hP : ∀ p, P p 0 = p.1 := fun _ => rfl
  have hP' : ∀ x, x 0 = (P.symm x).1 := fun x => by
    rw [← hP (P.symm x), P.apply_symm_apply]
  have hs : Continuous fun q : EuclideanHalfSpace 2 => P.symm q.1 :=
    P.symm.continuous.comp continuous_subtype_val
  let K : Ici (0 : ℝ) × EuclideanSpace ℝ (Fin 1) ≃ₜ EuclideanHalfSpace 2 :=
    { toFun := fun p => ⟨P (p.1.1, p.2), le_of_le_of_eq p.1.2 (hP (p.1.1, p.2)).symm⟩
      invFun := fun q => (⟨(P.symm q.1).1, le_of_le_of_eq q.2 (hP' q.1)⟩, (P.symm q.1).2)
      left_inv := fun p => Prod.ext
        (Subtype.ext (congrArg Prod.fst (P.symm_apply_apply (p.1.1, p.2))))
        (congrArg Prod.snd (P.symm_apply_apply (p.1.1, p.2)) :)
      right_inv := fun q => Subtype.ext (P.apply_symm_apply q.1)
      continuous_toFun := Continuous.subtype_mk (P.continuous.comp
        (Continuous.prodMk (continuous_subtype_val.comp continuous_fst) continuous_snd)) _
      continuous_invFun := Continuous.prodMk
        (Continuous.subtype_mk (continuous_fst.comp hs) _) (continuous_snd.comp hs) }
  let l : OpenPartialHomeomorph unitInterval (Ici (0 : ℝ)) :=
    { toFun := fun t => ⟨t.1, t.2.1⟩
      invFun := fun s => projIcc (0 : ℝ) 1 zero_le_one s.1
      source := Subtype.val ⁻¹' Iio (1 : ℝ)
      target := Subtype.val ⁻¹' Iio (1 : ℝ)
      map_source' := fun _ h => h
      map_target' := fun s hs => by
        have h : s.1 ∈ Icc (0 : ℝ) 1 := ⟨s.2, le_of_lt hs⟩
        show (projIcc (0 : ℝ) 1 zero_le_one s.1 : ℝ) < 1
        rw [projIcc_of_mem _ h]
        exact hs
      left_inv' := fun t _ => projIcc_val _ t
      right_inv' := fun s hs => by
        have h : s.1 ∈ Icc (0 : ℝ) 1 := ⟨s.2, le_of_lt hs⟩
        exact Subtype.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one h) :)
      open_source := isOpen_Iio.preimage continuous_subtype_val
      open_target := isOpen_Iio.preimage continuous_subtype_val
      continuousOn_toFun :=
        Continuous.continuousOn (Continuous.subtype_mk continuous_subtype_val _)
      continuousOn_invFun :=
        Continuous.continuousOn (continuous_projIcc.comp continuous_subtype_val) }
  let m : OpenPartialHomeomorph unitInterval ℝ :=
    { toFun := fun t => t.1
      invFun := fun s => projIcc (0 : ℝ) 1 zero_le_one s
      source := Subtype.val ⁻¹' Ioo (0 : ℝ) 1
      target := Ioo (0 : ℝ) 1
      map_source' := fun _ h => h
      map_target' := fun s hs => by
        show (projIcc (0 : ℝ) 1 zero_le_one s : ℝ) ∈ Ioo (0 : ℝ) 1
        rw [projIcc_of_mem _ (Ioo_subset_Icc_self hs)]
        exact hs
      left_inv' := fun t _ => projIcc_val _ t
      right_inv' := fun s hs =>
        congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs))
      open_source := isOpen_Ioo.preimage continuous_subtype_val
      open_target := isOpen_Ioo
      continuousOn_toFun := Continuous.continuousOn continuous_subtype_val
      continuousOn_invFun := Continuous.continuousOn continuous_projIcc }
  have hb (k : OpenPartialHomeomorph unitInterval (Ici (0 : ℝ))) (t : unitInterval) (z : Circle)
      (ht : t ∈ k.source) (h0 : (k t).1 = 0) :
      ∃ Φ : OpenPartialHomeomorph (unitInterval × Circle) (EuclideanHalfSpace 2),
        (t, z) ∈ Φ.source ∧ (Φ (t, z)).1 0 = 0 := by
    refine ⟨(k.prod (chartAt (EuclideanSpace ℝ (Fin 1)) z)).trans K.toOpenPartialHomeomorph,
      ?_, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source]
      exact ⟨⟨ht, mem_chart_source _ z⟩, trivial⟩
    · exact (hP ((k t).1, chartAt (EuclideanSpace ℝ (Fin 1)) z z)).trans h0
  refine TopManifold.isTopologicalManifold_iff.2 ⟨inferInstance, inferInstance, ?_⟩
  rintro ⟨t, z⟩
  rcases t.2.1.eq_or_lt with h0 | h0
  · exact Or.inr (hb l t z (show t.1 < 1 from h0.symm.trans_lt one_pos) h0.symm)
  rcases t.2.2.eq_or_lt with h1 | h1
  · have h2 : (unitInterval.symm t : ℝ) = 0 := by
      rw [unitInterval.coe_symm_eq, h1, sub_self]
    refine Or.inr (hb (unitInterval.symmHomeomorph.toOpenPartialHomeomorph.trans l) t z ?_ h2)
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨trivial, show (unitInterval.symm t : ℝ) < 1 from h2.trans_lt one_pos⟩
  · refine Or.inl ⟨(m.prod (chartAt (EuclideanSpace ℝ (Fin 1)) z)).trans
      P.toOpenPartialHomeomorph, ?_⟩
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨⟨⟨h0, h1⟩, mem_chart_source _ z⟩, trivial⟩

/-- Finitely many copies of a surface form a surface. -/
private theorem isTopologicalManifold_discrete_prod {K X : Type} [TopologicalSpace K]
    [DiscreteTopology K] [Finite K] [TopologicalSpace X]
    (h : TopManifold.IsTopologicalManifold 2 X) : TopManifold.IsTopologicalManifold 2 (K × X) := by
  have := h.secondCountableTopology
  have := h.t2Space
  refine TopManifold.isTopologicalManifold_iff.2 ⟨inferInstance, inferInstance, ?_⟩
  rintro ⟨k, x⟩
  have : Nonempty X := ⟨x⟩
  have hr : range (Prod.mk k : X → K × X) = Prod.fst ⁻¹' {k} := by
    ext ⟨i, z⟩; simp [eq_comm]
  have hk : Topology.IsOpenEmbedding (Prod.mk k : X → K × X) :=
    ⟨isEmbedding_prodMkRight k, hr ▸ (isOpen_discrete {k}).preimage continuous_fst⟩
  let e := hk.toOpenPartialHomeomorph (Prod.mk k)
  have hx : x ∈ e.source := by simp [e]
  have he : e.symm (k, x) = x := e.left_inv hx
  have hs {H : Type} [TopologicalSpace H] (Φ : OpenPartialHomeomorph X H) (hΦ : x ∈ Φ.source) :
      (k, x) ∈ (e.symm.trans Φ).source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨e.map_source hx, by rw [mem_preimage, he]; exact hΦ⟩
  rcases h.exists_chart x with ⟨Φ, hΦ⟩ | ⟨Φ, hΦ, h0⟩
  · exact Or.inl ⟨e.symm.trans Φ, hs Φ hΦ⟩
  · exact Or.inr ⟨e.symm.trans Φ, hs Φ hΦ, (congrArg (fun y => (Φ y).1 0) he).trans h0⟩

variable {N : Type} [TopologicalSpace N] [ChartedSpace Space N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  {n : ℕ} {L : Knot.Link (𝓡 3) N n} {T : Knot.Tube L} {oN : Manifold.Orientation (𝓡 3) N}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M} {γ : Sutured.SuturedManifold o}
  {e : M → N}

omit [T2Space N] in
/-- The surface `R` of a copy consists of the points of the edge where the sign is not small. -/
private theorem exists_mem_surfaceR_iff {h s : N → ℝ} (hc : γ.IsSideCopy oN h s e) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ x, x ∈ γ.surfaceR ↔ h (e x) = 0 ∧ δ ≤ |s (e x)| := by
  obtain ⟨δ, hδ, hA, hP, hm⟩ := hc.exists_width
  refine ⟨δ, hδ, fun x => ⟨fun hx => ⟨?_, ?_⟩, fun ⟨h0, hs⟩ => ?_⟩⟩
  · exact hc.image_boundary.subset
      (mem_image_of_mem e (γ.boundary_eq.superset (Or.inl (Or.inl hx))))
  · exact hx.elim (fun hx => (hP x hx).trans (le_abs_self _)) fun hx =>
      (le_neg.1 (hm x hx)).trans (neg_le_abs _)
  · obtain ⟨y, hy, hyx⟩ := hc.image_boundary.superset h0
    obtain rfl := hc.isEmbedding.injective hyx
    rcases γ.boundary_eq.subset hy with (hx | hx) | hx
    · exact hx
    · exact absurd hx (hc.tori_eq ▸ notMem_empty y)
    · obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 hx
      rw [hA i z t ⟨ht.1.le, ht.2.le⟩, abs_mul, abs_of_pos hδ.1] at hs
      exact absurd hs (not_le.2 (mul_lt_of_lt_one_right hδ.1 (abs_lt.2 ht)))

/-- The numbers whose cosine is not less than `c`. -/
private theorem le_cos_iff {c : ℝ} (hc : -1 ≤ c) (hc' : c ≤ 1) (τ : ℝ) :
    c ≤ Real.cos τ ↔ ∃ k : ℤ, |τ - k * (2 * Real.pi)| ≤ Real.arccos c := by
  have h (k : ℤ) : Real.cos |τ - k * (2 * Real.pi)| = Real.cos τ := by
    rw [Real.cos_abs, Real.cos_sub_int_mul_two_pi]
  constructor
  · intro h0
    refine ⟨round (τ / (2 * Real.pi)), ?_⟩
    rw [← Real.arccos_cos (abs_nonneg (τ - round (τ / (2 * Real.pi)) * (2 * Real.pi))) ?_, h]
    · exact Real.antitone_arccos h0
    · have h1 := abs_sub_round (τ / (2 * Real.pi))
      rw [← div_mul_cancel₀ τ Real.two_pi_pos.ne', mul_div_cancel_right₀ _ Real.two_pi_pos.ne',
        ← sub_mul, abs_mul, abs_of_pos Real.two_pi_pos]
      nlinarith [Real.pi_pos]
  · rintro ⟨k, hk⟩
    rw [← h k, ← Real.cos_arccos hc hc']
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (Real.arccos_le_pi c) hk

/-- The numbers whose sine is not small. -/
private theorem le_abs_sin_iff {c : ℝ} (hc : -1 ≤ c) (hc' : c ≤ 1) (τ : ℝ) :
    c ≤ |Real.sin τ| ↔
      ∃ (s : Fin 2) (k : ℤ), |τ - (s + 1 / 2) * Real.pi - k * (2 * Real.pi)| ≤ Real.arccos c := by
  have h0 : Real.cos (τ - (0 + 1 / 2) * Real.pi) = Real.sin τ := by
    rw [← Real.cos_sub_pi_div_two]
    congr 1
    ring
  have h1 : Real.cos (τ - (1 + 1 / 2) * Real.pi) = -Real.sin τ := by
    rw [← Real.cos_add_pi_div_two, ← Real.cos_sub_two_pi (τ + _)]
    congr 1
    ring
  simp only [← le_cos_iff hc hc', Fin.exists_fin_two, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one, h0, h1, le_abs]

/-- **The annuli.**  They are the parts of the boundary tori where the sign is not small. -/
theorem exists_homeomorph_surfaceR (hc : γ.IsSideCopy oN (level T) (meridianSign T) e) :
    ∃ θ ∈ Ioo 0 (Real.pi / 2), ∃ Φ : (Fin 2 × Fin n) × Circle × Icc (-θ) θ ≃ₜ γ.surfaceR,
      ∀ (s : Fin 2) (i : Fin n) (z : Circle) (t : Icc (-θ) θ),
        e (Φ ((s, i), z, t)) = T i (t + (s + 1 / 2) * Real.pi, z) := by
  obtain ⟨δ, hδ, hR⟩ := exists_mem_surfaceR_iff hc
  set θ := Real.arccos (δ / 2)
  have hθ : θ ∈ Ioo 0 (Real.pi / 2) :=
    ⟨Real.arccos_pos.2 (by linarith [hδ.2]), Real.arccos_lt_pi_div_two.2 (half_pos hδ.1)⟩
  let F : (Fin 2 × Fin n) × Circle × Icc (-θ) θ → N := fun q =>
    T q.1.2 (q.2.2 + (q.1.1 + 1 / 2) * Real.pi, q.2.1)
  have hF : Continuous F := continuous_prod_of_discrete_left.2 fun k =>
    (T.contMDiff_self k.2).continuous.comp (by fun_prop)
  have hinj : Function.Injective F := by
    rintro ⟨⟨s, i⟩, z, t, ht⟩ ⟨⟨s', i'⟩, z', t', ht'⟩ h
    obtain ⟨hi, hz, k, hk⟩ := T.injective h
    have h1 : t - t' = (2 * k + s' - s : ℤ) * Real.pi := by
      push_cast
      linear_combination hk
    have h2 : (2 * k + s' - s : ℤ) = 0 := by
      rw [← Int.abs_lt_one_iff, ← Int.cast_lt (R := ℝ), Int.cast_abs, Int.cast_one,
        ← mul_lt_mul_iff_left₀ Real.pi_pos, one_mul, ← abs_of_pos Real.pi_pos, ← abs_mul, ← h1,
        abs_of_pos Real.pi_pos, abs_lt]
      constructor <;> linarith [ht.1, ht.2, ht'.1, ht'.2, hθ.2]
    rw [h2, Int.cast_zero, zero_mul, sub_eq_zero] at h1
    obtain rfl : s = s' := Fin.ext (by omega)
    exact Prod.ext (Prod.ext rfl hi) (Prod.ext (Circle.ext hz) (Subtype.ext h1))
  have hrange : range F = e '' γ.surfaceR := by
    have hc₁ : -1 ≤ δ / 2 := by linarith [hδ.1]
    have hc₂ : δ / 2 ≤ 1 := by linarith [hδ.2]
    have hs (τ : ℝ) : δ ≤ |2 * Real.sin τ| ↔ δ / 2 ≤ |Real.sin τ| := by
      rw [abs_mul, abs_two, div_le_iff₀' two_pos]
    refine subset_antisymm (range_subset_iff.2 ?_) (image_subset_iff.2 fun x hx => ?_)
    · rintro ⟨⟨s, i⟩, z, t⟩
      have h0 : level T (F ((s, i), z, t)) = 0 :=
        (level_eq_zero_iff T _).2 ⟨i, _, z, z.norm_coe, rfl⟩
      obtain ⟨x, -, hx⟩ := hc.image_boundary.superset h0
      refine ⟨x, (hR x).2 ?_, hx⟩
      rw [hx, meridianSign_apply T i _ z.norm_coe, hs, le_abs_sin_iff hc₁ hc₂]
      exact ⟨h0, s, 0, by simpa using abs_le.2 t.2⟩
    · obtain ⟨h0, h1⟩ := (hR x).1 hx
      obtain ⟨i, τ, w, hw, hx'⟩ := (level_eq_zero_iff T _).1 h0
      rw [← hx', meridianSign_apply T i _ hw, hs, le_abs_sin_iff hc₁ hc₂] at h1
      obtain ⟨s, k, hk⟩ := h1
      refine ⟨((s, i), ⟨w, mem_sphere_zero_iff_norm.2 hw⟩, ⟨_, abs_le.1 hk⟩), ?_⟩
      rw [← hx', ← T.apply_add_int_mul i τ (-k)]
      exact congrArg (fun r => T i (r, w)) (by push_cast; ring)
  let Φ := (hF.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr hrange).trans (hc.isEmbedding.homeomorphImage γ.surfaceR).symm)
  refine ⟨θ, hθ, Φ, fun s i z t => ?_⟩
  exact congrArg Subtype.val ((hc.isEmbedding.homeomorphImage γ.surfaceR).apply_symm_apply
    ⟨F ((s, i), z, t), hrange.subset (mem_range_self _)⟩)

/-- The annuli form a surface of norm zero, and none of them is a sphere. -/
theorem hasChiMinus_surfaceR (hc : γ.IsSideCopy oN (level T) (meridianSign T) e) :
    TopManifold.IsTopologicalManifold 2 γ.surfaceR ∧ Surface.HasChiMinus γ.surfaceR 0 ∧
      ∀ x ∈ γ.surfaceR, ¬ Nonempty
        (connectedComponentIn γ.surfaceR x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨θ, hθ, Φ, -⟩ := exists_homeomorph_surfaceR hc
  let A : Circle × unitInterval ≃ₜ Circle × Icc (-θ) θ :=
    (Homeomorph.refl Circle).prodCongr (iccHomeoI (-θ) θ (by linarith [hθ.1])).symm
  have hA : Surface.IsOfType (Circle × Icc (-θ) θ) 0 2 0 :=
    Surface.isOfType_cylinder.of_homeomorph A
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · exact (isTopologicalManifold_discrete_prod
      (isTopologicalManifold_annulus.of_homeomorph
        ((Homeomorph.prodComm _ _).trans A))).of_homeomorph Φ
  · have h := Surface.hasChiMinus_of_fintype
      (fun k => (Prod.fst ⁻¹' {k} : Set ((Fin 2 × Fin n) × Circle × Icc (-θ) θ))) (fun _ => 0)
      (fun _ => 2) (fun k => (isOpen_discrete {k}).preimage continuous_fst)
      (fun j k hjk => disjoint_left.2 fun q hj hk => hjk (hj.symm.trans hk))
      (eq_univ_of_forall fun q => mem_iUnion.2 ⟨q.1, rfl⟩) fun k => hA.of_homeomorph
        ((isEmbedding_prodMkRight k).toHomeomorph.trans (Homeomorph.setCongr (by
          ext ⟨i, z⟩; simp [eq_comm])))
    simpa [Surface.chiMinusOfType] using h.of_homeomorph Φ
  · rintro ⟨f⟩
    have := hA.connectedSpace
    have hj := Topology.IsEmbedding.subtypeVal.comp
      (Φ.isEmbedding.comp (isEmbedding_prodMkRight (Φ.symm ⟨x, hx⟩).1))
    have hC : connectedComponentIn γ.surfaceR x =
        range (Subtype.val ∘ Φ ∘ Prod.mk (Φ.symm ⟨x, hx⟩).1) := by
      refine subset_antisymm ?_ ((isPreconnected_range hj.continuous).subset_connectedComponentIn
        ⟨(Φ.symm ⟨x, hx⟩).2, congrArg Subtype.val (Φ.apply_symm_apply ⟨x, hx⟩)⟩
          (range_subset_iff.2 fun p => (Φ _).2))
      rw [connectedComponentIn_eq_image hx]
      rintro _ ⟨y, hy, rfl⟩
      have h : (Φ.symm y).1 = (Φ.symm ⟨x, hx⟩).1 := isPreconnected_connectedComponent.constant
        (continuous_fst.comp Φ.symm.continuous).continuousOn hy mem_connectedComponent
      exact ⟨(Φ.symm y).2, congrArg Subtype.val ((congrArg (fun k => Φ (k, _)) h.symm).trans
        (Φ.apply_symm_apply y))⟩
    refine (hA.of_homeomorph (hj.toHomeomorph.trans
      ((Homeomorph.setCongr hC.symm).trans f))).not_closed_of_pos two_ne_zero 0 ?_
    exact Surface.isOfType_of_homeomorph_standard
      (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm)

end FurtherProofs.TightWeb
