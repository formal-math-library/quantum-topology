/-
A sphere on a cocore beside a standard body.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Cores
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Lens.Germ
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Lens.Lower
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Lens.Push

/-!
# A sphere on a cocore beside a standard body

The body of a sphere centred on a cocore is made standard by an isotopy with compact support.  The
sphere gets out of its way: it is shrunk and pushed along the cocore towards the rim, waits there,
and is pushed back to the middle of the arc between the two new points of the cable of the body.

## Main results

* `Lasagna.HandleChart.IsLensSphere.exists_besideStandard`: the sphere at the middle of the arc.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Filter

noncomputable section

namespace Lasagna

open BornSphere FoldModel

universe v w

variable {R' : Type w} [CommRing R'] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}
  {ι : Type} [Fintype ι] [LinearOrder ι] {Ls : ι → SphereLink}

/-- The points of a filling form a closed set. -/
theorem Filling.isClosed_points {κ : Type} [Finite κ] {Ks : κ → SphereLink}
    (G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ks) :
    IsClosed {x | x ∈ G.surface.carrier ∨ ∃ j, x ∈ (G.ball j).image} := by
  have e : {x | x ∈ G.surface.carrier ∨ ∃ j, x ∈ (G.ball j).image} =
      G.surface.carrier ∪ ⋃ j, (G.ball j).image := Set.ext fun x => by simp
  rw [e]
  exact G.surface.isCompact_carrier'.isClosed.union
    (isClosed_iUnion_of_finite fun j => (G.ball j).isCompact_image.isClosed)

namespace HandleChart

variable {H : HandleChart o g η T}

omit [LinearOrder ι] in
/-- A standard filling meets a cocore only in the points of its cable. -/
theorem IsStandard.eq_point_of_mem_cocore {k : (Fin m → ℕ) × (Fin m → ℕ)} {r : ℝ}
    {D : Diagram Ls (cable T k)} {G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}
    (hG : H.IsStandard r D G) {i : Fin m} {z : ℂ} (hz : ‖z‖ < 1)
    (h : H i (0, z) ∈ G.surface.carrier) : ∃ a : Strand k, a.1 = i ∧ z = a.point := by
  rw [hG.2.2.1] at h
  rcases h with ⟨a, w, hw, e⟩ | ⟨y, hy, e⟩
  · obtain ⟨e1, e2⟩ := H.injective' i a.1 (0, z) ⟨by simp, mem_ball_zero_iff.2 hz⟩ _
      (mem_handleDomain (by linarith [hG.1.1]) a.norm_point_lt) e
    exact ⟨a, e1.symm, congrArg Prod.snd e2⟩
  · refine absurd ⟨r • y, ?_, e⟩ (H.notMem_ball' i 0 z (by simp) hz)
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hG.1.1.le]
    nlinarith [mem_closedBall_zero_iff.1 (D.carrier_subset' hy), hG.1.2, hG.1.1, norm_nonneg y]

variable {i : Fin m} {q : Space → W} {c : Space} {ρ R : ℝ}
  {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun j : Option ι => j.elim roundUnknot Ls}
  {F₀ : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}
  {A : Theory.{v} R' N} {d : ι → ℤ × ℤ} {v : ∀ j, A.space (Ls j) (d j)}
  {x : ⨁ α : Fin m → ℤ, CabledHomology A T α}

/-- **A sphere at the middle of the arc beside a standard body.** -/
theorem IsLensSphere.exists_besideStandard (h : H.IsLensSphere i q c ρ R F)
    (hm : IsHandleMaps o T g η)
    (hF : H.IsTransverse (fun j => (F.ball j).image) F.surface.frames)
    (hb : IsBody q c R F₀ F)
    (huniq : ∀ y, H.HasValue A F₀ d v y → y = x) :
    ∃ (k : (Fin m → ℕ) × (Fin m → ℕ)) (r : ℝ) (D₀ : Diagram Ls (cable T k))
      (G₀ : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls) (q' : Space → W) (ρ' R'' : ℝ)
      (F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W)
        fun j : Option ι => j.elim roundUnknot Ls),
      r ∈ Ioo (0 : ℝ) 1 ∧ H.IsStandard (r / 2) D₀ G₀ ∧ x = cabledValue A D₀ d v ∧
      q' c = H i (bornTube k i ((0 : ℂ), ((1 / 2 : ℝ) : ℂ))) ∧
      H.IsLensSphere i q' c ρ' R'' F' ∧ IsBody q' c R'' G₀ F' ∧ H.TransverseIsotopic F F' := by
  have hR0 : 0 < R := by linarith [h.pos, h.two_mul_lt]
  have hg : IsOpen (g '' ball (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Manifold.isOpen_image_of_isLocalDiffeomorphAt isOpen_ball fun p hp =>
      hm.isLocalDiffeomorphAt_ball (mem_ball_zero_iff.1 hp)
  -- the standard body
  obtain ⟨k, r₁, D₀, G₁, hiso₁, hD₁⟩ :=
    H.exists_isStandard_supportedIsotopic hm F₀ (hb.isTransverse hF)
  obtain ⟨G₀, hiso₂, hD₀⟩ := hD₁.exists_lower hm
    (r' := min r₁ (1 / 4)) (lt_min hD₁.1.1 (by norm_num)) (min_le_left _ _)
  set r := 2 * min r₁ (1 / 4) with hr
  have hr01 : r ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity [hD₁.1.1], by linarith [min_le_right r₁ (1 / 4 : ℝ)]⟩
  have hr2 : r / 2 = min r₁ (1 / 4) := by rw [hr]; ring
  rw [← hr2] at hD₀
  have hiso := hiso₁.trans hiso₂
  have hval : x = cabledValue A D₀ d v :=
    (huniq _ ⟨k, r / 2, D₀, G₀, hiso.transverseIsotopic, hD₀, rfl⟩).symm
  obtain ⟨ψB, hψB, htrB, C, hC, hCi, hCfix⟩ := hiso
  obtain ⟨rC, hrC, hCrim⟩ := H.exists_disjoint_cocore_of_compact hg hC hCi
  -- the points of the bodies on the cocore
  obtain ⟨z₀, hz₀, hqc⟩ := (h.cocore_iff c (mem_ball_self hR0) i).2 ⟨rfl, rfl, rfl⟩
  set S₀ := {z : ℂ | ‖z‖ < 1 ∧ H i (0, z) ∈ F₀.surface.carrier}
  set S₁ := {z : ℂ | ‖z‖ < 1 ∧ H i (0, z) ∈ G₀.surface.carrier}
  have htr₀ := hb.isTransverse hF
  have htr₁ : H.IsTransverse (fun j => (G₀.ball j).image) G₀.surface.frames :=
    (TransverseIsotopic.isTransverse ⟨ψB, hψB, htrB⟩).2
  have hS₀ : S₀.Finite := H.finite_cocore_inter hm F₀ htr₀ i
  have hS₁ : S₁.Finite := H.finite_cocore_inter hm G₀ htr₁ i
  have hsurf : ∀ {G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls},
      H.IsTransverse (fun j => (G.ball j).image) G.surface.frames → ∀ z : ℂ, ‖z‖ < 1 →
      H i (0, z) ∈ {x | x ∈ G.surface.carrier ∨ ∃ j, x ∈ (G.ball j).image} →
      z ∈ {z : ℂ | ‖z‖ < 1 ∧ H i (0, z) ∈ G.surface.carrier} := by
    rintro G hG z hz (hx | ⟨j, hx⟩)
    · exact ⟨hz, hx⟩
    · exact (disjoint_left.1 (hG.1 j) hx
        (mem_iUnion.2 ⟨i, z, mem_ball_zero_iff.2 hz, rfl⟩)).elim
  have hz₀S : z₀ ∉ S₀ := fun hz =>
    (hb.notMem h.toIsDottedSphere (mem_ball_self hR0)).1 (hqc ▸ hz.2)
  set z₂ := arcTube k i ((1 / 2 : ℝ) : ℂ) with hz₂
  have hz₂1 : ‖z₂‖ < 1 := by
    rw [hz₂, arcTube_ofReal]
    exact norm_bornArc_lt_one k i ⟨by norm_num, by norm_num⟩
  have hz₂S : z₂ ∉ S₁ := fun hz => by
    obtain ⟨a, ha, e⟩ := hD₀.eq_point_of_mem_cocore hz.1 hz.2
    rw [hz₂, arcTube_ofReal] at e
    exact bornArc_ne_point k i ⟨by norm_num, by norm_num⟩ ha e
  obtain ⟨_, ⟨t, ht, rfl⟩, hz₁S⟩ : ∃ z ∈ ((↑) : ℝ → ℂ) '' Ioo (max rC 0) 1, z ∉ S₀ ∪ S₁ := by
    have hinf := (Ioo_infinite (max_lt hrC zero_lt_one)).image
      (f := ((↑) : ℝ → ℂ)) Complex.ofReal_injective.injOn
    obtain ⟨z, hz, hzS⟩ := (hinf.sdiff (hS₀.union hS₁)).nonempty
    exact ⟨z, hz, hzS⟩
  set z₁ : ℂ := (t : ℂ)
  have ht0 : 0 < t := (le_max_right _ _).trans_lt ht.1
  have hz₁1 : ‖z₁‖ < 1 := by simpa [z₁, abs_of_pos ht0] using ht.2
  have hz₁C : H i (0, z₁) ∉ C :=
    hCrim i z₁ (by simpa [z₁, abs_of_pos ht0] using (le_max_left _ _).trans_lt ht.1) hz₁1
  simp only [mem_union, not_or] at hz₁S
  -- out to the rim
  obtain ⟨ψP, hP, hP0, hPb, hPk, hPfix, hPmove⟩ := H.exists_cocoreMove i F₀.isClosed_points hS₀
    (fun z hz hx => hsurf htr₀ z hz hx) hz₀ hz₁1 hz₀S hz₁S.1
  have hq₁ : ContinuousAt (ψP 1 ∘ q) c :=
    (ψP 1).continuous.continuousAt.comp
      (h.isLocalDiffeomorphAt (mem_ball_self hR0)).contMDiffAt.continuousAt
  obtain ⟨R₀, hR₀, hR₀C⟩ := Metric.eventually_nhds_iff_ball.1
    (hq₁.preimage_mem_nhds (hC.isClosed.isOpen_compl.mem_nhds
      (show ψP 1 (q c) ∈ Cᶜ by rw [hqc, hPmove]; exact hz₁C)))
  set R₁ := min R₀ R
  have hR₁ : 0 < R₁ := lt_min hR₀ hR0
  have h2 : 2 * (R₁ / 4) < R₁ := by linarith
  obtain ⟨F₁, h₁, hb₁, hi₁, hiso₁⟩ := h.exists_resized hF hb (ρ' := R₁ / 4) (by linarith)
    (h2.trans_le (min_le_right _ _)) (O := ball c R₁) isOpen_ball
    fun y hy _ _ => mem_ball_iff_norm.2 (hy.trans_lt (by linarith))
  obtain ⟨F₂, h₂, hb₂, hiso₂, -⟩ :=
    (h₁.mono (min_le_right _ _) h2 (hi₁.trans (image_mono inter_subset_left))).exists_pushed
      hiso₁.isTransverse.2 (hb₁.mono h₁.toIsDottedSphere (min_le_right _ _) h2) hP hP0 hPb hPk
      (F₀.isIsotopyTo_self hP hP0 hPb fun y hy => hPfix 1 y hy)
  -- the body moves
  obtain ⟨F₃, h₃, hb₃, hiso₃, -⟩ := h₂.exists_bodyMoved hiso₂.isTransverse.2 hb₂
    (ψ := ψB) (fun u y hy => by
      obtain ⟨y, hy, rfl⟩ := hy
      exact hCfix u _ (hR₀C y (ball_subset_ball (min_le_left _ _) hy))) hψB htrB
  -- and back
  obtain ⟨ψQ, hQ, hQ0, hQb, hQk, hQfix, hQmove⟩ := H.exists_cocoreMove i G₀.isClosed_points hS₁
    (fun z hz hx => hsurf htr₁ z hz hx) hz₁1 hz₂1 hz₁S.2 hz₂S
  obtain ⟨F₄, h₄, hb₄, hiso₄, -⟩ := h₃.exists_pushed hiso₃.isTransverse.2 hb₃ hQ hQ0 hQb hQk
    (G₀.isIsotopyTo_self hQ hQ0 hQb fun y hy => hQfix 1 y hy)
  refine ⟨k, r, D₀, G₀, _, _, _, F₄, hr01, hD₀, hval, ?_, h₄, hb₄,
    ((hiso₁.trans hiso₂).trans hiso₃).trans hiso₄⟩
  show ψQ 1 (ψP 1 (q c)) = _
  rw [hqc, hPmove, hQmove]
  rfl

end HandleChart

end Lasagna

end
