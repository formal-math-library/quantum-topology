/-
Lasagna diagrams with a ball reshaped off its link.
-/
import Canon.Lemmas.FurtherTheory.TreeChart.Moved
import Canon.Lemmas.Lasagna.Transport.Pushforward
import Canon.Lemmas.Lasagna.Twist.Base.FlatCylinder
import Canon.Lemmas.Manifold.SupportedFamilyConj

/-!
# Diagrams with a reshaped ball

An isotopy of `ℝ⁴` that hardly leaves the unit ball and is still near the link of an input ball of
a lasagna diagram is carried by the parametrisation of this ball to an isotopy of the diagram that
keeps the surface and the other balls.

## Main results

* `FurtherTheory.TreeChart.exists_reshaped`: the diagram with the reshaped ball.
-/

open Set Function Filter Metric Lasagna
open scoped ContDiff Topology Manifold DirectSum

noncomputable section

namespace FurtherTheory.TreeChart

universe v w

/-- A map which is the identity near a surface keeps it. -/
theorem surface_eq_of_eventually {S S' : Surface (𝓡 4) R4} {f : R4 → R4}
    (hc : f '' S.carrier = S'.carrier)
    (hf : Prod.map (tangentMap (𝓡 4) (𝓡 4) f) (tangentMap (𝓡 4) (𝓡 4) f) '' S.frames = S'.frames)
    (hn : tangentMap (𝓡 4) (𝓡 4) f '' S.normal = S'.normal)
    (hb : S'.boundary = f '' S.boundary) (hbc : S.boundary ⊆ S.carrier)
    (h : ∀ x ∈ S.carrier, f =ᶠ[𝓝 x] id) : S' = S := by
  have ht : ∀ v : TangentBundle (𝓡 4) R4, v.proj ∈ S.carrier → tangentMap (𝓡 4) (𝓡 4) f v = v :=
    fun v hv => by
      have h1 := (h _ hv).mfderiv_eq (I := 𝓡 4) (I' := 𝓡 4)
      have h2 : f v.proj = v.proj := (h _ hv).eq_of_nhds
      refine Bundle.TotalSpace.ext h2 (heq_of_eq ?_)
      show mfderiv (𝓡 4) (𝓡 4) f v.proj v.2 = v.2
      rw [h1, mfderiv_id]
      rfl
  refine Surface.ext (hc.symm.trans ?_) (hb.trans ?_) (hf.symm.trans ?_) (hn.symm.trans ?_)
  · exact (image_congr fun x hx => (h x hx).eq_of_nhds).trans (image_id _)
  · exact (image_congr fun x hx => (h x (hbc hx)).eq_of_nhds).trans (image_id _)
  · refine (image_congr fun q hq => ?_).trans (image_id _)
    have h1 := S.proj_mem_carrier_of_mem_frames hq
    exact Prod.ext (ht _ h1.1) (ht _ h1.2)
  · exact (image_congr fun v hv => ht _ (S.proj_mem_carrier_of_mem_normal hv)).trans (image_id _)

/-- A ball goes on a little beyond its sphere, inside any neighbourhood. -/
theorem exists_beyond (b : Ball (Manifold.Orientation.euclidean 4)) {V : Set R4} (hV : IsOpen V)
    (hbV : b.image ⊆ V) :
    ∃ ε > 0, ContDiffOn ℝ ∞ b.toFun (ball 0 (1 + ε)) ∧ InjOn b.toFun (ball 0 (1 + ε)) ∧
      (∀ x ∈ ball (0 : R4) (1 + ε), Bijective (fderiv ℝ b.toFun x)) ∧
      b.toFun '' ball 0 (1 + ε) ⊆ V := by
  obtain ⟨U, hU, hcU, hs, hi, hp, -⟩ := b.exists_open'
  have hs' : ContDiffOn ℝ ∞ b.toFun U := contMDiffOn_iff_contDiffOn.1 hs
  have hO : IsOpen (U ∩ b.toFun ⁻¹' V) := hs'.continuousOn.isOpen_inter_preimage hU hV
  obtain ⟨ε, hε, h⟩ := (isCompact_closedBall (0 : R4) 1).exists_thickening_subset_open hO
    fun x hx => ⟨hcU hx, hbV (mem_image_of_mem _ hx)⟩
  have hsub : ball (0 : R4) (1 + ε) ⊆ U ∩ b.toFun ⁻¹' V := by
    rw [add_comm]
    rwa [thickening_closedBall hε zero_le_one] at h
  refine ⟨ε, hε, hs'.mono fun x hx => (hsub hx).1, hi.mono fun x hx => (hsub hx).1, fun x hx => ?_,
    image_subset_iff.2 fun x hx => (hsub hx).2⟩
  obtain ⟨B, hB, -⟩ := hp x (hsub hx).1
  rw [← mfderiv_eq_fderiv]
  exact (show ⇑(mfderiv (𝓡 4) (𝓡 4) b.toFun x) = B from funext fun v => (hB v).symm) ▸ B.bijective

section

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}

/-- A ball of a diagram is closed. -/
theorem isClosed_image (b : Ball (Manifold.Orientation.euclidean 4)) : IsClosed b.image := by
  obtain ⟨ε, hε, hs, -⟩ := exists_beyond b isOpen_univ (subset_univ _)
  exact ((isCompact_closedBall (0 : R4) 1).image_of_continuousOn
    (hs.continuousOn.mono (closedBall_subset_ball (by linarith)))).isClosed

/-- The room of a ball of a diagram, where it may be moved by isotopies still on `W`. -/
theorem exists_room (D : Lasagna.Diagram L T) (i : ι) {W : Set R4} (hW : IsOpen W)
    (hLW : ∀ p ∈ (L i).carrier, (p : R4) ∈ W) :
    ∃ ε > 0, ContDiffOn ℝ ∞ (D.ball i).toFun (ball 0 (1 + ε)) ∧
      InjOn (D.ball i).toFun (ball 0 (1 + ε)) ∧
      (∀ x ∈ ball (0 : R4) (1 + ε), Bijective (fderiv ℝ (D.ball i).toFun x)) ∧
      (D.ball i).toFun '' ball 0 (1 + ε) ⊆ ball 0 1 ∧
      (∀ j ≠ i, Disjoint (D.ball j).image ((D.ball i).toFun '' ball 0 (1 + ε))) ∧
      ∃ V, IsOpen V ∧ D.surface.carrier ∩ (D.ball i).toFun '' ball 0 (1 + ε) ⊆ V ∧
        V ∩ (D.ball i).toFun '' ball 0 (1 + ε) ⊆ (D.ball i).toFun '' (W ∩ ball 0 (1 + ε)) := by
  have hScl := D.surface.isClosed_carrier_and_boundary_subset.1
  obtain ⟨ε₀, hε₀, hs₀, hi₀, hd₀, -⟩ := exists_beyond (D.ball i) isOpen_univ (subset_univ _)
  have hcG₀ : closedBall (0 : R4) 1 ⊆ ball 0 (1 + ε₀) := closedBall_subset_ball (by linarith)
  obtain ⟨B, hB⟩ : ∃ B, B = (D.ball i).toFun '' (W ∩ ball 0 (1 + ε₀)) := ⟨_, rfl⟩
  have hBo : IsOpen B := hB ▸
    (Manifold.contDiffOn_invFunOn_of_bijective_fderiv (hW.inter isOpen_ball)
      (hs₀.mono inter_subset_right) (hi₀.mono inter_subset_right) fun x hx => hd₀ x hx.2).1
  obtain ⟨V, hVo, hbV, hV1, hVj, hVS⟩ : ∃ V : Set R4, IsOpen V ∧ (D.ball i).image ⊆ V ∧
      V ⊆ ball 0 1 ∧ (∀ j ≠ i, Disjoint (D.ball j).image V) ∧ D.surface.carrier ∩ V ⊆ B := by
    have ho : IsOpen (⋂ j : {j // j ≠ i}, ((D.ball j.1).image)ᶜ) :=
      isOpen_iInter_of_finite fun j => (isClosed_image (D.ball j.1)).isOpen_compl
    have hSB : IsOpen (D.surface.carrier \ B)ᶜ := (hScl.sdiff hBo).isOpen_compl
    refine ⟨ball 0 1 ∩ (⋂ j : {j // j ≠ i}, ((D.ball j.1).image)ᶜ) ∩ (D.surface.carrier \ B)ᶜ,
      (isOpen_ball.inter ho).inter hSB, fun x hx => ⟨⟨D.image_subset' i hx, ?_⟩, fun hS => ?_⟩,
      fun x hx => hx.1.1, fun j hj => ?_, fun x hx => ?_⟩
    · exact mem_iInter.2 fun j hj => disjoint_left.1 (D.disjoint' j.2) hj hx
    · obtain ⟨p, hp, e⟩ := (D.inter_image' i).subset ⟨hS.1, hx⟩
      refine hS.2 ?_
      rw [hB, ← e]
      exact ⟨p, ⟨hLW p hp, hcG₀ (sphere_subset_closedBall p.2)⟩, rfl⟩
    · exact disjoint_left.2 fun x hx hx' => mem_iInter.1 hx'.1.2 ⟨j, hj⟩ hx
    · by_contra h
      exact hx.2.2 ⟨hx.1, h⟩
  obtain ⟨ε₁, hε₁, -, -, -, hV₁⟩ := exists_beyond (D.ball i) hVo hbV
  obtain ⟨ε, hε, h0, h1⟩ : ∃ ε > 0, ball (0 : R4) (1 + ε) ⊆ ball 0 (1 + ε₀) ∧
      ball (0 : R4) (1 + ε) ⊆ ball 0 (1 + ε₁) :=
    ⟨min ε₀ ε₁, lt_min hε₀ hε₁, ball_subset_ball (add_le_add_right (min_le_left _ _) _),
      ball_subset_ball (add_le_add_right (min_le_right _ _) _)⟩
  have hGV : (D.ball i).toFun '' ball (0 : R4) (1 + ε) ⊆ V := (image_mono h1).trans hV₁
  refine ⟨ε, hε, hs₀.mono h0, hi₀.mono h0, fun x hx => hd₀ x (h0 hx), hGV.trans hV1,
    fun j hj => (hVj j hj).mono_right hGV, B, hBo, fun x hx => hVS ⟨hx.1, hGV hx.2⟩, ?_⟩
  rintro x ⟨hx, w', hw', e⟩
  rw [hB] at hx
  obtain ⟨w, hw, rfl⟩ := hx
  exact ⟨w, ⟨hw.1, hi₀ (h0 hw') hw.2 e ▸ hw'⟩, rfl⟩

end

variable {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N) {ι : Type} [Fintype ι]
  [LinearOrder ι] {L : ι → SphereLink} {T : SphereLink}

/-- **A ball of a diagram is reshaped** by every isotopy near enough to the unit ball which is
still near the link: the surface, the other balls and the value stay. -/
theorem exists_reshaped (D : Lasagna.Diagram L T) (i : ι) {W : Set R4} (hW : IsOpen W)
    (hLW : ∀ p ∈ (L i).carrier, (p : R4) ∈ W) :
    ∃ ε > 0, ∀ Θ : ℝ → R4 → R4, Manifold.IsSupportedFamily (ball 0 (1 + ε)) Θ →
      (∀ t, ∀ x ∈ W, Θ t x = x) → ∃ D' : Lasagna.Diagram L T, D'.surface = D.surface ∧
        (∀ j ≠ i, EqOn (D'.ball j).toFun (D.ball j).toFun (closedBall 0 1)) ∧
        EqOn (D'.ball i).toFun ((D.ball i).toFun ∘ Θ 1) (closedBall 0 1) ∧
        ∀ (d : ι → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)),
          DirectSum.of (fun p => A.space T p) (D'.surface.degree N d) (A.evaluate D' d v) =
            DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d v) := by
  obtain ⟨ε, hε, hs, hi, hd, hG1, hGj, V, hV, hSV, hVG⟩ := exists_room D i hW hLW
  refine ⟨ε, hε, fun Θ hΘ hΘW => ?_⟩
  obtain ⟨Ψ, hΨ, hΨb⟩ := hΘ.exists_conj isOpen_ball hs hi hd
  have hfix : ∀ t x, ‖x‖ = 1 → Ψ t x = x := fun t x hx => hΨ.eq_of_notMem t fun hx' =>
    (mem_ball_zero_iff.1 (hG1 hx')).ne hx
  obtain ⟨D', hD', hDb, hev⟩ := exists_moved A D hΨ hfix
  refine ⟨D', ?_, fun j hj p hp => ?_, fun p hp => ?_, hev⟩
  · refine surface_eq_of_eventually hD'.2.1 hD'.2.2.1 hD'.2.2.2 hDb
      D.surface.isClosed_carrier_and_boundary_subset.2 fun x hx => ?_
    by_cases hxG : x ∈ (D.ball i).toFun '' ball 0 (1 + ε)
    · filter_upwards [hV.mem_nhds (hSV ⟨hx, hxG⟩)] with y hy
      by_cases hyG : y ∈ (D.ball i).toFun '' ball 0 (1 + ε)
      · obtain ⟨w, hw, rfl⟩ := hVG ⟨hy, hyG⟩
        rw [hΨb 1 w hw.2, hΘW 1 w hw.1]
        rfl
      · exact hΨ.eq_of_notMem 1 hyG
    · obtain ⟨-, -, -, C, hC, hCO, hid⟩ := id hΨ
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun hxC => hxG (hCO hxC)] with y hy
      exact hid 1 y hy
  · rw [hD'.1 j p hp]
    exact hΨ.eq_of_notMem 1 (disjoint_left.1 (hGj j hj) (mem_image_of_mem _ hp))
  · rw [hD'.1 i p hp, hΨb 1 p (closedBall_subset_ball (by linarith) hp)]
    rfl

end FurtherTheory.TreeChart

end
