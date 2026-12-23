import Canon.Bridge.Proofs.Surgery.VectorFramed
import Canon.Lemmas.Links3.Proofs.Skein.Thickening
import Canon.Other.Proofs.Knot.Framed.Sphere
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedTubes
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LinkPresentation
import Canon.Topology.ThreeManifold.ReshetikhinTuraev.Basic

/-!
# Sublinks of framed links

`Canon.SpatialFramedLink.restrictTo` keeps some components of a framed link of `ℝ³`, given by curves
with a vector field along them.  It is the official sublink of the curves, `Knot.Link.sublink`, with
the same vectors.  The official `FramedLink.sublink` keeps some components of a framed link given by
tubes, and the two agree when tubes are compared with the curves that they run round: every framed
link has such tubes, and the annuli of a sublink of the tubes are a thickening of the framed link of
the components in `C` exactly when the sublink consists of the tubes round these components.

## Main definitions and results

* `Published3.Links.Sublink.RunRound`: tubes run round a framed link.
* `Published3.Links.Sublink.exists_runRound`: every framed link has such tubes.
* `Published3.Links.Sublink.isThickening_sublink_iff`: the agreement with `FramedLink.sublink`.
* `Published3.Links.Sublink.ofPeriodOneFramed_restrictTo`: the agreement with `Knot.Link.sublink`.
-/

open Set Function unitInterval
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.Sublink

/-- The annulus of a component of a framed link given by tubes. -/
def annulus {M : Type*} [TopologicalSpace M] (T : FramedLink M) (k : T.ι) : Set M :=
  range fun x : Circle × I => T.ribbonMap (k, x)

/-- The tubes `T` run round the framed link `F`, the tube of the component `k` round the component
`e k`: a family of bands, one for each component of `F`, has the annuli of `T` as its images, and
each band has the curve of its component as core and points across the core in the direction of the
framing. -/
def RunRound (T : FramedLink (EuclideanSpace ℝ (Fin 3))) (F : Canon.SpatialFramedLink)
    (e : T.ι ≃ Fin F.numComponents) : Prop :=
  ∃ b : Fin F.numComponents → ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
    Skein.IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b ∧
    (∀ k, annulus T k = {x | ∃ s t, |t| ≤ 1 ∧ b (e k) (s, t) = x}) ∧
    ∀ i t, b i (t, 0) = F.curve i t ∧
      ∃ c : ℝ, 0 < c ∧ fderiv ℝ (b i) (t, 0) (0, c) = F.framing i t

variable {T : FramedLink (EuclideanSpace ℝ (Fin 3))} {F : Canon.SpatialFramedLink}
  {e : T.ι ≃ Fin F.numComponents}

/-- A framed link given by tubes is the union of the annuli of its components. -/
theorem ribbon_eq_iUnion {M : Type*} [TopologicalSpace M] (T : FramedLink M) :
    T.ribbon = ⋃ k, annulus T k := by
  ext x
  simp only [FramedLink.ribbon, mem_ofPred_eq, annulus, FramedLink.ribbonMap, mem_iUnion, mem_range,
    Prod.exists]

/-- The annuli of tubes that run round a framed link are a thickening of the link. -/
theorem RunRound.isThickening (h : RunRound T F e) : IsThickening F.toFramedLink T.ribbon := by
  obtain ⟨b, hb, hT, hF⟩ := h
  refine ⟨b, hb, ?_, fun i t => ?_⟩
  · rw [ribbon_eq_iUnion]
    ext x
    simp only [hT, mem_iUnion, mem_ofPred_eq, Skein.bandSet]
    exact (e.surjective.exists (p := fun i => ∃ s t, |t| ≤ 1 ∧ b i (s, t) = x)).symm
  · obtain ⟨h0, c, hc, hd⟩ := hF i t
    refine ⟨c, hc, ?_⟩
    refine Bundle.TotalSpace.ext h0 (heq_of_eq ?_)
    show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (b i) (t, 0) ((0 : ℝ), c) = _
    rw [mfderiv_eq_fderiv]
    exact hd

/-- Tubes run round every framed link. -/
theorem exists_runRound (F : Canon.SpatialFramedLink) :
    ∃ (T : FramedLink (EuclideanSpace ℝ (Fin 3))) (e : T.ι ≃ Fin F.numComponents),
      RunRound T F e := by
  obtain ⟨δ, f, hδ, -, hf, hfv, -, hg⟩ := F.toLink.exists_tubeMaps_along
    (v := F.framing) (fun i => (F.isFraming i).smooth) (fun i => (F.isFraming i).periodic)
    (fun i => (F.isFraming i).ne_smul_deriv) one_pos
  choose g hgs hfg hgb using hg
  let w : I × I → ℂ := fun x => ⟨2 * (x.1 : ℝ) - 1, 2 * (x.2 : ℝ) - 1⟩
  have hw : Continuous w := by
    have : w = fun x : I × I => ((2 * (x.1 : ℝ) - 1 : ℝ) : ℂ) + ((2 * (x.2 : ℝ) - 1 : ℝ) : ℂ) *
      Complex.I := funext fun x => Complex.ext (by simp [w]) (by simp [w])
    rw [this]
    fun_prop
  let T : FramedLink (EuclideanSpace ℝ (Fin 3)) :=
    { ι := Fin F.numComponents
      toFun := fun i => ⟨fun x => f i (x.1, w x.2), hf.continuous.comp
        (continuous_const.prodMk (continuous_fst.prodMk (hw.comp continuous_snd)))⟩
      injective := fun x y h => by
        have h := hf.injective (a₁ := (x.1, x.2.1, w x.2.2)) (a₂ := (y.1, y.2.1, w y.2.2)) h
        simp only [Prod.mk.injEq, w, Complex.mk.injEq] at h
        exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext (Subtype.ext (by linarith [h.2.2.1]))
          (Subtype.ext (by linarith [h.2.2.2])))) }
  let b : Fin F.numComponents → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun i p =>
    f i (Circle.exp (2 * Real.pi * p.1), ((p.2 / 2 : ℝ) : ℂ))
  let L : ℝ × ℝ →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (Complex.ofRealCLM.comp ((2 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hL : ∀ p, L p = (p.1, ((p.2 / 2 : ℝ) : ℂ)) := fun p =>
    Prod.ext rfl (congrArg Complex.ofReal (by rw [div_eq_inv_mul]; rfl))
  have hbL : ∀ i, b i = g i ∘ L := fun i => funext fun p => by
    rw [comp_apply, hL]
    exact hfg i (p.1, ((p.2 / 2 : ℝ) : ℂ))
  refine ⟨T, Equiv.refl _, b, ⟨fun i => ?_, fun i s t => ?_, fun i s t _ => ?_, ?_,
    fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩, ?_, ?_⟩
  · rw [hbL]
    exact ((hgs i).comp L.contDiff).contMDiff
  · show f i (Circle.exp (2 * Real.pi * (s + 1)), _) = f i (Circle.exp (2 * Real.pi * s), _)
    simp [mul_add, Circle.exp_add]
  · rw [mfderiv_eq_fderiv, hbL, fderiv_comp _ ((hgs i).differentiable (by simp) _)
      L.differentiableAt, L.fderiv]
    have hinj : Injective L := fun x y h => by
      rw [hL, hL, Prod.mk.injEq, Complex.ofReal_inj] at h
      exact Prod.ext h.1 (by linarith [h.2])
    exact (hgb i _).injective.comp hinj
  · intro i j s t s' t' _ _ h
    have h := hf.injective (a₁ := (i, _, _)) (a₂ := (j, _, _)) h
    simp only [Prod.mk.injEq, Complex.ofReal_inj] at h
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h.2.1.symm
    exact ⟨h.1, by linarith [h.2.2], k,
      mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination hk)⟩
  · intro k
    have hT : ∀ (θ : Circle) (s : I), T.ribbonMap (k, θ, s) =
        f k (θ, (((2 * (s : ℝ) - 1) / 2 : ℝ) : ℂ)) := fun θ s => by
      refine congrArg (fun z => f k (θ, z)) (Complex.ext ?_ ?_)
      · simp [w, FramedLink.band]
        ring
      · simp [w]
    ext x
    constructor
    · rintro ⟨⟨θ, s⟩, rfl⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective θ
      refine ⟨t / (2 * Real.pi), 2 * s - 1, abs_le.2 ⟨by linarith [s.2.1], by linarith [s.2.2]⟩, ?_⟩
      show f k _ = T.ribbonMap (k, _, s)
      rw [hT, mul_div_cancel₀ _ Real.two_pi_pos.ne']
    · rintro ⟨s, t, ht, rfl⟩
      obtain ⟨h1, h2⟩ := abs_le.1 ht
      refine ⟨(Circle.exp (2 * Real.pi * s), ⟨(t + 1) / 2, by linarith, by linarith⟩), ?_⟩
      show T.ribbonMap (k, _, _) = f k _
      rw [hT]
      simp only
      ring_nf
  · intro i t
    have hform : ∀ x : ℝ, b i (t, x) =
        F.curve i t + (Canon.squeeze δ ((x / 2 : ℝ) : ℂ)).re • F.framing i t := fun x => by
      show f i (Circle.exp (2 * Real.pi * (t, ((x / 2 : ℝ) : ℂ)).1), _) = _
      rw [hfv i (t, ((x / 2 : ℝ) : ℂ)), Canon.tubeCoordinates,
        show OpenPartialHomeomorph.univBall (0 : ℂ) δ ((x / 2 : ℝ) : ℂ) =
          Canon.squeeze δ ((x / 2 : ℝ) : ℂ) from rfl, Canon.squeeze_eq hδ]
      simp
    have h0 : b i (t, 0) = F.curve i t := by
      rw [hform]
      simp [Canon.squeeze_zero]
    refine ⟨h0, 2 / δ, by positivity, ?_⟩
    have hd : Differentiable ℝ (b i) := by
      rw [hbL]
      exact ((hgs i).differentiable (by simp)).comp L.differentiable
    have h1 : HasDerivAt (fun x : ℝ => b i (t, x)) (fderiv ℝ (b i) (t, 0) (0, 1)) 0 :=
      (hd (t, 0)).hasFDerivAt.comp_hasDerivAt_of_eq 0
        ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ))) rfl
    have h2 : HasDerivAt (fun x : ℝ => (Canon.squeeze δ ((x / 2 : ℝ) : ℂ)).re) (δ * (1 / 2)) 0 :=
      HasDerivAt.comp_of_eq (h₂ := fun x : ℝ => (Canon.squeeze δ (x : ℂ)).re) (0 : ℝ)
        (Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (Canon.hasDerivAt_squeeze_ofReal hδ))
        ((hasDerivAt_id (0 : ℝ)).div_const 2) (by simp)
    rw [show (fun x : ℝ => b i (t, x)) = _ from funext hform] at h1
    have h3 := h1.unique ((h2.smul_const (F.framing i t)).const_add (F.curve i t))
    rw [show ((0 : ℝ), 2 / δ) = (2 / δ) • ((0 : ℝ), (1 : ℝ)) by simp, map_smul, h3, smul_smul,
      show 2 / δ * (δ * (1 / 2)) = 1 by field_simp, one_smul]

/-- The components of the sublink of the tubes round the components in `C`, numbered like `C`. -/
def sublinkEquiv (e : T.ι ≃ Fin F.numComponents) (C : Finset (Fin F.numComponents)) :
    (T.sublink {k | e k ∈ C}).ι ≃ Fin (F.restrictTo C).numComponents :=
  (e.subtypeEquiv fun _ => Iff.rfl).trans (C.orderIsoOfFin rfl).symm.toEquiv

/-- The numbers of the components of a sublink. -/
theorem orderEmbOfFin_sublinkEquiv (e : T.ι ≃ Fin F.numComponents)
    (C : Finset (Fin F.numComponents)) (k : (T.sublink {k | e k ∈ C}).ι) :
    C.orderEmbOfFin rfl (sublinkEquiv e C k) = e k.1 :=
  congrArg Subtype.val ((C.orderIsoOfFin rfl).apply_symm_apply
    (e.subtypeEquiv (q := fun i => i ∈ C) (fun _ => Iff.rfl) k))

/-- If the tubes `T` run round the framed link `F`, then the official sublink of the tubes round the
components in `C` runs round the framed link of these components. -/
theorem RunRound.sublink (h : RunRound T F e) (C : Finset (Fin F.numComponents)) :
    RunRound (T.sublink {k | e k ∈ C}) (F.restrictTo C) (sublinkEquiv e C) := by
  obtain ⟨b, ⟨h1, h2, h3, h4, h5⟩, hT, hF⟩ := h
  refine ⟨fun j => b (C.orderEmbOfFin rfl j), ⟨fun _ => h1 _, fun _ => h2 _, fun _ => h3 _,
    fun i j s t s' t' ht ht' h => ?_, fun _ => h5 _⟩, fun k => ?_, fun i t => hF _ t⟩
  · obtain ⟨hij, h⟩ := h4 _ _ s t s' t' ht ht' h
    exact ⟨(C.orderEmbOfFin rfl).injective hij, h⟩
  · exact (hT k.1).trans (congrArg (fun i => {x | ∃ s t, |t| ≤ 1 ∧ b i (s, t) = x})
      (orderEmbOfFin_sublinkEquiv e C k).symm)

/-- The annuli of different components are disjoint. -/
theorem eq_of_mem_annulus {M : Type*} [TopologicalSpace M] {T : FramedLink M} {k k' : T.ι} {x : M}
    (h : x ∈ annulus T k) (h' : x ∈ annulus T k') : k = k' := by
  obtain ⟨y, rfl⟩ := h
  obtain ⟨y', hy⟩ := h'
  exact (congrArg Prod.fst (@T.injective (k', _) (k, _) hy)).symm

/-- The annuli are closed. -/
theorem isClosed_annulus {M : Type*} [TopologicalSpace M] [T2Space M] (T : FramedLink M) (k : T.ι) :
    IsClosed (annulus T k) := by
  refine (isCompact_range ?_).isClosed
  refine (T.toFun k).continuous.comp (continuous_fst.prodMk (Continuous.prodMk ?_ continuous_const))
  exact Continuous.subtype_mk (by fun_prop) _

/-- **Sublinks.**  Let the tubes `T` run round the framed link `F`, the tube of the component `k`
round the component `e k`.  The annuli of an official sublink of `T` are a thickening of the framed
link of the components in `C` exactly when the sublink consists of the tubes round the components in
`C`. -/
theorem isThickening_sublink_iff (h : RunRound T F e) (C : Finset (Fin F.numComponents))
    (S : Set T.ι) :
    IsThickening (F.restrictTo C).toFramedLink (T.sublink S).ribbon ↔ S = {k | e k ∈ C} := by
  refine ⟨fun hS => ?_, fun hS => hS ▸ (h.sublink C).isThickening⟩
  have hmem : ∀ i t, F.curve i t ∈ annulus T (e.symm i) := fun i t => by
    obtain ⟨b, -, hT, hF⟩ := h
    rw [hT, e.apply_symm_apply]
    exact ⟨t, 0, by simp, (hF i t).1⟩
  have hr : ∀ x, x ∈ (T.sublink S).ribbon ↔ ∃ k ∈ S, x ∈ annulus T k := fun x => by
    rw [ribbon_eq_iUnion, mem_iUnion]
    exact ⟨fun ⟨k, hk⟩ => ⟨k.1, k.2, hk⟩, fun ⟨k, hk, hx⟩ => ⟨⟨k, hk⟩, hx⟩⟩
  obtain ⟨b, hb, hset, hband⟩ := hS
  have hcore : ∀ j t, b j (t, 0) = F.curve (C.orderEmbOfFin rfl j) t := fun j t => by
    obtain ⟨c, -, h⟩ := hband j t
    exact congrArg Bundle.TotalSpace.proj h
  have hin : ∀ j s t, |t| ≤ 1 → ∃ k ∈ S, b j (s, t) ∈ annulus T k := fun j s t ht =>
    (hr _).1 (hset ▸ ⟨j, s, t, ht, rfl⟩)
  ext k
  constructor
  · intro hk
    have hek := hmem (e k) 0
    rw [e.symm_apply_apply] at hek
    obtain ⟨j, s, t, ht, hx⟩ : F.curve (e k) 0 ∈ Skein.bandSet b := hset ▸ (hr _).2 ⟨k, hk, hek⟩
    have hconn : IsPreconnected (b j '' (univ ×ˢ Icc (-1) 1)) :=
      (isPreconnected_univ.prod isPreconnected_Icc).image _ (hb.1 j).continuous.continuousOn
    have hclosed : IsClosed (⋃ k' : {k' // k' ≠ k}, annulus T k'.1) :=
      isClosed_iUnion_of_finite fun k' => isClosed_annulus T _
    have hdisj : Disjoint (annulus T k) (⋃ k' : {k' // k' ≠ k}, annulus T k'.1) :=
      disjoint_left.2 fun x hx hx' => by
        obtain ⟨k', hk'⟩ := mem_iUnion.1 hx'
        exact k'.2 (eq_of_mem_annulus hk' hx)
    have hsub : b j '' (univ ×ˢ Icc (-1) 1) ⊆
        annulus T k ∪ ⋃ k' : {k' // k' ≠ k}, annulus T k'.1 := by
      rintro _ ⟨⟨u, v⟩, ⟨-, hv⟩, rfl⟩
      obtain ⟨k', -, hk'⟩ := hin j u v (abs_le.2 hv)
      by_cases hkk : k' = k
      · exact Or.inl (hkk ▸ hk')
      · exact Or.inr (mem_iUnion.2 ⟨⟨k', hkk⟩, hk'⟩)
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hconn _ _ (isClosed_annulus T k) hclosed
      hsub (by rw [hdisj.inter_eq, inter_empty]) with h | h
    · have h0 := h ⟨(0, 0), ⟨mem_univ _, by norm_num⟩, rfl⟩
      rw [hcore] at h0
      have := eq_of_mem_annulus (hmem _ 0) h0
      rw [mem_ofPred_eq, ← this, e.apply_symm_apply]
      exact C.orderEmbOfFin_mem rfl j
    · exact absurd (h ⟨(s, t), ⟨mem_univ _, abs_le.1 ht⟩, hx⟩) (disjoint_left.1 hdisj hek)
  · intro hk
    obtain ⟨j, hj⟩ : e k ∈ range (C.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hk
    obtain ⟨k', hk', hx⟩ := hin j 0 0 (by simp)
    have hx' : F.curve (C.orderEmbOfFin rfl j) 0 ∈ annulus T k' := hcore j 0 ▸ hx
    rw [hj] at hx'
    have := eq_of_mem_annulus (hmem _ 0) hx'
    rw [e.symm_apply_apply] at this
    exact this ▸ hk'

/-- **Sublinks of curves with vector fields.**  Read in period `2π`, the framed link of the
components in `C` is the official sublink of the curves with these numbers, and each component keeps
its framing vectors. -/
theorem ofPeriodOneFramed_restrictTo (F : Canon.SpatialFramedLink)
    (C : Finset (Fin F.numComponents)) :
    (Knot.FramedLink.ofPeriodOneFramed (F.restrictTo C) (Equiv.refl (Fin C.card))).toLink =
        (Knot.FramedLink.ofPeriodOneFramed F (Equiv.refl _)).toLink.sublink
          (C.orderEmbOfFin rfl).toEmbedding ∧
      ∀ j,
        (Knot.FramedLink.ofPeriodOneFramed (F.restrictTo C) (Equiv.refl (Fin C.card))).framing j =
          (Knot.FramedLink.ofPeriodOneFramed F (Equiv.refl _)).framing (C.orderEmbOfFin rfl j) :=
  ⟨rfl, fun _ => rfl⟩

end Published3.Links.Sublink
