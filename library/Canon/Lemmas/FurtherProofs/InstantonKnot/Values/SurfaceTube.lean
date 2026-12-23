/-
The tube about a surface, as a bordism.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.TubeIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.SurfaceNeck

/-!
# The tube about a surface

A bordism is cut along the boundary of a tube about a surface.  The tube is then a bordism of its
own, whose index of real one-forms is even.

## Main results

* `FurtherProofs.InstantonKnot.exists_diffeomorph_of_tubeNeck`: the slice of the neck.
* `FurtherProofs.InstantonKnot.Bordism.IsNeck.even_formIndex`: the index of the tube.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [Nonempty S]
  {M : Type} [TopologicalSpace M] [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
  {K : FloerSlice} {Φ : S × ℂ → M} {e : K.Space ≃ₜ S × Circle}

open Join

/-- The slice of the neck about a tube is the product of the circle and the surface. -/
theorem exists_diffeomorph_of_tubeNeck (hΦ : IsOpenEmbedding Φ)
    (hs : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ)
    (hc : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (tubeNeck hΦ e)
      (tubeNeck hΦ e).source)
    (hc' : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (tubeNeck hΦ e).symm
      (tubeNeck hΦ e).target) :
    ∃ D : K.Space ≃ₘ⟮𝓡 3, (𝓡 1).prod (𝓡 2)⟯ (Circle × S), ∀ y, D y = ((e y).2, (e y).1) := by
  let c := tubeNeck hΦ e
  let φ := hΦ.toOpenPartialHomeomorph Φ
  have h0 (y : K.Space) : (0, y) ∈ c.source :=
    (source_tubeNeck hΦ e).ge ⟨⟨neg_one_lt_zero, one_pos⟩, trivial⟩
  have h1 (y : K.Space) : c (0, y) = φ ((e y).1, (e y).2) := by simp [c, φ, tubeNeck_apply]
  have h2 : ContMDiff (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℂ)) ∞ fun y => ((e y).1, ((e y).2 : ℂ)) := by
    have h3 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡 2).prod 𝓘(ℝ, ℂ)) ∞ φ.symm φ.target :=
      contMDiffOn_symm_of_isLocalDiffeomorphAt fun p _ => hs p
    exact (h3.comp_contMDiff (hc.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) h0)
      fun y => (congrArg (· ∈ φ.target) (h1 y)).mpr (φ.map_source trivial)).congr fun y =>
        ((congrArg φ.symm (h1 y)).trans (φ.left_inv trivial)).symm
  have h3 (p : Circle × S) : c (0, e.symm (p.2, p.1)) = Φ (p.2, p.1) := by
    rw [h1, e.apply_symm_apply]
    rfl
  have h4 : ContMDiff ((𝓡 1).prod (𝓡 2)) (𝓡 3) ∞ fun p : Circle × S => (c.symm (Φ (p.2, p.1))).2 :=
    contMDiff_snd.comp (hc'.comp_contMDiff (hs.contMDiff.comp (contMDiff_snd.prodMk
      (contMDiff_coe_sphere.comp contMDiff_fst))) fun p => h3 p ▸ c.map_source (h0 _))
  have h5 := h2.fst
  have h6 : ContMDiff (𝓡 3) (𝓡 1) ∞ fun y => (e y).2 :=
    (contMDiff_snd.comp h2).codRestrict_sphere fun y => (e y).2.2
  exact ⟨⟨e.toEquiv.trans (.prodComm S Circle), h6.prodMk h5, h4.congr fun p =>
    (congrArg Prod.snd ((congrArg c.symm (h3 p).symm).trans (c.left_inv (h0 _)))).symm⟩,
    fun _ => rfl⟩

/-- **The tube about a surface** in a bordism has even index. -/
theorem Bordism.IsNeck.even_formIndex [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
    (o : Manifold.Orientation (𝓡 2) S) {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}
    {X : Bordism N N'} {Φ : S × ℂ → X.Space} {hΦ : IsOpenEmbedding Φ}
    (hs : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ)
    {L : Bordism (Sum.elim noSlice noSlice) (Sum.elim noSlice fun _ : Unit => K)} {R : Type}
    [TopologicalSpace R] {left : OpenPartialHomeomorph L.Space X.Space}
    {right : OpenPartialHomeomorph R X.Space} {e' : OpenPartialHomeomorph (ℝ × K.Space) R}
    (h : X.IsNeck left right (L.outgoing (.inr ())) e' (tubeNeck hΦ e)) (hl : left.source = univ)
    (hl' : left.target = Φ '' {q | ‖q.2‖ < 1})
    (hL : L.bundle.AgreesAlong X.bundle.toMetricBundle left) {i : ℤ} (hi : L.HasFormIndex i) :
    Even i := by
  obtain ⟨D, hD⟩ := exists_diffeomorph_of_tubeNeck hΦ hs h.agreesAlong.isPositive.contMDiffOn
    h.agreesAlong.isPositive.contMDiffOn_symm
  have : T2Space S := (hΦ.isEmbedding.comp (isEmbedding_prodMkLeft 0)).t2Space
  have : ConnectedSpace K.Space := K.marked.connectedSpace
  let φ := hΦ.toOpenPartialHomeomorph Φ
  let F : OpenPartialHomeomorph (ℂ × S) L.Space :=
    ((Homeomorph.prodComm ℂ S).toOpenPartialHomeomorph.trans φ).trans left.symm
  have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡 2).prod 𝓘(ℝ, ℂ)) ∞ φ.symm φ.target :=
    contMDiffOn_symm_of_isLocalDiffeomorphAt fun p _ => hs p
  refine even_formIndex_of_tube (D := D) (F := F) o (Set.ext fun p => ?_)
    (eq_univ_of_forall fun x => ?_) ?_ ?_ (fun t ht y => ?_) hi
  · refine ⟨fun hp => ?_, fun hp => ⟨⟨trivial, trivial⟩, hl'.ge ⟨(p.2, p.1), hp, rfl⟩⟩⟩
    exact hΦ.injective.mem_set_image.1 (hl'.le hp.2)
  · have hx : x ∈ left.source := hl ▸ trivial
    obtain ⟨q, -, hq⟩ := hl'.le (left.map_source hx)
    exact ⟨hx, hq ▸ φ.map_source trivial, trivial⟩
  · exact hL.isPositive.contMDiffOn_symm.comp (hs.contMDiff.comp
      (contMDiff_snd.prodMk contMDiff_fst)).contMDiffOn fun p hp => hp.2
  · exact (contMDiff_snd.prodMk contMDiff_fst).comp_contMDiffOn (h1.comp
      (hL.isPositive.contMDiffOn.mono fun x hx => hx.1) fun x hx => hx.2.1)
  · have h2 : 1 < 1 + t := by linarith
    have h3 := h.apply_neg (1 + t)⁻¹ y (by positivity) (inv_lt_one_of_one_lt₀ h2)
    rw [one_div, inv_inv, add_sub_cancel_left] at h3
    exact ((congrArg left.symm h3).trans (left.left_inv (hl ▸ trivial))).symm.trans (congrArg
      (fun z : Circle × S => F (Real.exp (2 * Real.pi * -(1 + t)⁻¹) * z.1, z.2)) (hD y).symm)

end FurtherProofs.InstantonKnot
