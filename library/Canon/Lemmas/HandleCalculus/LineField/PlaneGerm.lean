/-
Plane germs in a polyhedron.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.DiscKind
import Canon.Lemmas.Topology.PiecewiseLinear.OctahedronShadow
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Topology.PiecewiseLinear.Shadow.Embedding
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Plane germs

By invariance of domain, at a point with a plane neighbourhood every plane embedded in the
polyhedron through the point covers a neighbourhood.  So a point that lies on a plane with other
points of the polyhedron arbitrarily near it is not a disc point.

## Main results

* `HandleCalculus.LineField.plane_image_mem_nhdsWithin`: the covering.
* `HandleCalculus.LineField.image_mem_nhdsWithin_of_mem_discPoints`: at disc points.
* `HandleCalculus.LineField.regionAt_mem_nhdsWithin`: regions are neighbourhoods of their points.
-/

noncomputable section

open Set Topology Filter Metric Geometry Geometry.SimplicialComplex SpineModel

namespace HandleCalculus.LineField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E}

omit [NormedSpace ℝ E] in
/-- A continuous injection of a domain of a finite-dimensional space (in the uses the plane or
`ℝ⁴`) into a set that has at the image of `u` such a germ `Φ₀` covers a neighbourhood of that
image. -/
theorem plane_image_mem_nhdsWithin {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {Φ₀ Φ : P → E} {u₀ u : P} {ρ : ℝ} (hρ : 0 < ρ)
    (hc₀ : ContinuousOn Φ₀ (closedBall u₀ ρ)) (hi₀ : InjOn Φ₀ (closedBall u₀ ρ))
    (hopen : ∀ V ∈ 𝓝 u₀, Φ₀ '' V ∈ 𝓝[X] Φ₀ u₀) (he : Φ u = Φ₀ u₀) {O : Set P} (hO : IsOpen O)
    (hu : u ∈ O) (hc : ContinuousOn Φ O) (hi : InjOn Φ O) (hX : MapsTo Φ O X) :
    Φ '' O ∈ 𝓝[X] Φ u := by
  set K := closedBall u₀ ρ
  have hK : Φ₀ '' K ∈ 𝓝[X] Φ u := he ▸ hopen K (closedBall_mem_nhds _ hρ)
  obtain ⟨W, hW, huW, hWK⟩ := mem_nhdsWithin.1 hK
  set O' := O ∩ Φ ⁻¹' W
  have hO' : IsOpen O' := hc.isOpen_inter_preimage hO hW
  have hmem : ∀ z ∈ O', Φ z ∈ Φ₀ '' K := fun z hz => hWK ⟨hz.2, hX hz.1⟩
  let ψ : P → P := fun z => Function.invFunOn Φ₀ K (Φ z)
  have hψ : ∀ z ∈ O', ψ z ∈ K ∧ Φ₀ (ψ z) = Φ z := fun z hz =>
    ⟨Function.invFunOn_mem (hmem z hz), Function.invFunOn_eq (hmem z hz)⟩
  have hinv : ContinuousOn (Function.invFunOn Φ₀ K) (Φ₀ '' K) := by
    refine continuousOn_iff_isClosed.2 fun t ht => ⟨Φ₀ '' (K ∩ t),
      (((isCompact_closedBall u₀ ρ).inter_right ht).image_of_continuousOn
        (hc₀.mono inter_subset_left)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨hy, p, hp, rfl⟩
      exact ⟨⟨p, ⟨hp, by simpa [hi₀.leftInvOn_invFunOn hp] using hy⟩, rfl⟩, p, hp, rfl⟩
    · rintro ⟨⟨p, ⟨hp, hpt⟩, rfl⟩, -⟩
      exact ⟨by simpa [hi₀.leftInvOn_invFunOn hp] using hpt, p, hp, rfl⟩
  have hψc : ContinuousOn ψ O' := hinv.comp (hc.mono inter_subset_left) hmem
  have hψi : InjOn ψ O' := fun a ha b hb h =>
    hi ha.1 hb.1 (by rw [← (hψ a ha).2, ← (hψ b hb).2, h])
  have hψu : ψ u = u₀ := by
    show Function.invFunOn Φ₀ K (Φ u) = u₀
    rw [he]
    exact hi₀.leftInvOn_invFunOn (mem_closedBall_self hρ.le)
  have himg : IsOpen (ψ '' O') :=
    Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hO' hψc hψi
  refine mem_of_superset (he ▸ hopen _ (himg.mem_nhds ⟨u, ⟨hu, huW⟩, hψu⟩)) ?_
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  exact ⟨z, hz.1, (hψ z hz).2.symm⟩

/-- At a disc point every plane embedded in the polyhedron covers a neighbourhood. -/
theorem image_mem_nhdsWithin_of_mem_discPoints {Φ : ℂ → E} {u : ℂ}
    (hp : Φ u ∈ discPoints X) {O : Set ℂ} (hO : IsOpen O) (hu : u ∈ O) (hc : ContinuousOn Φ O)
    (hi : InjOn Φ O) (hX : MapsTo Φ O X) : Φ '' O ∈ 𝓝[X] Φ u := by
  obtain ⟨-, f, hf, h0, -, hn⟩ := hp
  let ι : ℂ → Fin 3 → ℝ := fun w => ![w.re, w.im, 0]
  have hιc : Continuous ι := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [ι] <;> fun_prop
  have hιd : MapsTo ι (closedBall 0 1) disc := fun w hw => by
    rw [mem_closedBall_zero_iff] at hw
    exact ⟨rfl, (Complex.abs_re_le_norm w).trans hw, (Complex.abs_im_le_norm w).trans hw⟩
  have hιi : InjOn ι univ := fun a _ b _ h =>
    Complex.ext (congrFun h 0) (congrFun h 1)
  have hι0 : ι 0 = 0 := by ext i; fin_cases i <;> simp [ι]
  refine plane_image_mem_nhdsWithin (Φ₀ := f ∘ ι) (u₀ := 0) one_pos
    (hf.continuousOn.comp hιc.continuousOn hιd)
    (hf.1.comp (hιi.mono (subset_univ _)) hιd) (fun V hV => ?_)
    (by simp [Function.comp_apply, hι0, h0]) hO hu hc hi hX
  rw [Function.comp_apply, hι0, image_comp]
  have h00 : (0 : Fin 3 → ℝ) ∈ disc := by simp [disc]
  refine nhdsWithin_le_of_mem (h0.symm ▸ hn)
    (image_mem_nhdsWithin_image (disc_eq_Icc ▸ isCompact_Icc) hf.continuousOn hf.1 h00 ?_)
  have hproj : Continuous fun x : Fin 3 → ℝ => (⟨x 0, x 1⟩ : ℂ) :=
    (Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_apply (0 : Fin 3)).prodMk (continuous_apply (1 : Fin 3)))).congr fun x => by
        apply Complex.ext <;> simp
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hproj.continuousAt.preimage_mem_nhds
    (show V ∈ 𝓝 (⟨(0 : Fin 3 → ℝ) 0, (0 : Fin 3 → ℝ) 1⟩ : ℂ) from hV)),
    self_mem_nhdsWithin] with x hx hxd
  refine ⟨_, hx, ?_⟩
  ext i
  fin_cases i <;> simp [ι, hxd.1]

/-- A region is a neighbourhood in the polyhedron of each of its points. -/
theorem regionAt_mem_nhdsWithin {x y : E} (hy : y ∈ regionAt X x) : regionAt X x ∈ 𝓝[X] y := by
  obtain ⟨N, hN, hc, hyN, hNX, hk⟩ :=
    exists_nhds_kind_disc (connectedComponentIn_subset _ _ hy).2
  refine mem_of_superset hN fun z hz => ?_
  show z ∈ connectedComponentIn (discPoints X) x
  rw [connectedComponentIn_eq hy]
  exact hc.subset_connectedComponentIn hyN (s := N) (F := discPoints X)
    (fun w hw => (⟨hNX hw, hk w hw⟩ : w ∈ X ∧ IsPLPointOfKind X disc w)) hz

end HandleCalculus.LineField

end
