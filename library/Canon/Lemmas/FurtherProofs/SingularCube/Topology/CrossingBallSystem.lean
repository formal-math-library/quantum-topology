/-
Crossing charts in disjoint crossing balls, and a diffeomorphism of the 3-sphere between them.
-/
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.CrossingBallChart
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Shrink
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.SqueezeChart
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.SqueezeDiffeomorph
import Canon.Lemmas.Skein.Fibred.Implant

/-!
# Crossing charts in crossing balls

## Main results

* `FurtherProofs.SingularCube.exists_diffeomorph_extend_balls`: compactly supported
  diffeomorphisms of space extend along several disjoint balls at once.
* `FurtherProofs.SingularCube.exists_isChartSystem_of_isCrossingBall`: in disjoint crossing balls
  of a link there are small crossing charts, and a diffeomorphism of the 3-sphere carries them into
  the balls.
-/

open Diagram Filter Metric Set Topology
open scoped Manifold ContDiff
open InstantonFloer.CubeExample

noncomputable section

namespace FurtherProofs.SingularCube

/-- **Several balls at once.**  Diffeomorphisms of space with compact supports extend along balls
that are disjoint on the supports, to one diffeomorphism which preserves every orientation and is
fixed off the balls. -/
theorem exists_diffeomorph_extend_balls {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
    {ι : Type*} [Finite ι] {f : ι → EuclideanSpace ℝ (Fin n) → M}
    (hf : ∀ i, IsLocalDiffeomorph (𝓡 n) I ∞ (f i)) (hinj : ∀ i, Function.Injective (f i))
    (g : ι → EuclideanSpace ℝ (Fin n) ≃ₘ^∞⟮𝓡 n, 𝓡 n⟯ EuclideanSpace ℝ (Fin n))
    {C : ι → Set (EuclideanSpace ℝ (Fin n))} (hC : ∀ i, IsCompact (C i))
    (hg : ∀ i, ∀ p ∉ C i, g i p = p)
    (hd : Pairwise fun i j => Disjoint (f i '' C i) (f j '' C j)) :
    ∃ G : M ≃ₘ^∞⟮I, I⟯ M, (∀ o : Manifold.Orientation I M, o.Preserves o G) ∧
      (∀ i, ∀ p ∈ C i, G (f i p) = f i (g i p)) ∧ ∀ x, (∀ i, x ∉ f i '' C i) → G x = x := by
  classical
  have := Fintype.ofFinite ι
  have hgC : ∀ i, ∀ p ∈ C i, g i p ∈ C i := fun i p hp => by
    by_contra h
    have h1 : g i p = p := (g i).injective (hg i _ h)
    rw [h1] at h
    exact h hp
  suffices key : ∀ s : Finset ι, ∃ G : M ≃ₘ^∞⟮I, I⟯ M,
      (∀ o : Manifold.Orientation I M, o.Preserves o G) ∧
      (∀ i ∈ s, ∀ p ∈ C i, G (f i p) = f i (g i p)) ∧ ∀ x, (∀ i ∈ s, x ∉ f i '' C i) → G x = x by
    obtain ⟨G, h1, h2, h3⟩ := key Finset.univ
    exact ⟨G, h1, fun i => h2 i (Finset.mem_univ i), fun x hx => h3 x fun i _ => hx i⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨Diffeomorph.refl I M ∞, Manifold.Orientation.Preserves.id,
      fun i hi => absurd hi (Finset.notMem_empty i), fun _ _ => rfl⟩
  | insert a s ha ih =>
    obtain ⟨G, h1, h2, h3⟩ := ih
    obtain ⟨F, hFo, hF, hFout⟩ :=
      Manifold.exists_diffeomorph_extend_ball (hf a) (hinj a) (g a) (hC a) (hg a)
    refine ⟨F.trans G, fun o => ?_, fun i hi p hp => ?_, fun x hx => ?_⟩
    · exact (h1 o).comp (hFo o) (G.contMDiff.mdifferentiable (by simp))
        (F.contMDiff.mdifferentiable (by simp))
    · show G (F (f i p)) = _
      rcases Finset.mem_insert.1 hi with rfl | his
      · rw [hF]
        exact h3 _ fun j hj => disjoint_left.1 (hd (ne_of_mem_of_not_mem hj ha).symm)
          (mem_image_of_mem _ (hgC i p hp))
      · rw [hFout _ (disjoint_left.1 (hd (ne_of_mem_of_not_mem his ha)) (mem_image_of_mem _ hp))]
        exact h2 i his p hp
    · show G (F x) = x
      rw [hFout x (hx a (Finset.mem_insert_self a s))]
      exact h3 x fun i hi => hx i (Finset.mem_insert_of_mem hi)

/-- The centres of disjoint crossing balls lie over different points of the plane. -/
theorem IsCrossingBall.eq_of_vertProj_eq {n N : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {φ : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : ∀ i, IsCrossingBall L (φ i))
    (hd : Pairwise fun i j => Disjoint (φ i '' closedBall 0 1) (φ j '' closedBall 0 1))
    {i j : Fin N} (hij : vertProj (φ i 0) = vertProj (φ j 0)) : i = j := by
  by_contra hne
  set q : EuclideanSpace ℝ (Fin 3) := 0 + pictureHeight 0 • EuclideanSpace.single 0 1 with hq
  have hqL : q ∈ longArcs := (mem_longArcs_iff q).2 (Or.inl (by simp [hq]))
  have hq1 : ‖q‖ ≤ 1 := (norm_le_one_iff_of_mem_longArcs hqL).2 (by simp [hq])
  obtain ⟨p, hp, hpq⟩ := (h i).exists_eq (φ j q) (((h j).mem_iff q hq1).2 hqL) (by
    rw [((h j).isVerticalChart 0 _ (pictureHeight_pos 0)).1, ← hij]
    exact mem_image_of_mem _ (mem_image_of_mem _ fun k => by simp))
  exact disjoint_left.1 (hd hne) ⟨p, mem_closedBall_zero_iff.2 hp, hpq⟩
    ⟨q, mem_closedBall_zero_iff.2 hq1, rfl⟩

/-- Diffeomorphisms of space with compact supports that keep a set in disjoint balls extend to a
diffeomorphism of the 3-sphere that keeps this set. -/
private theorem exists_diffeomorph_sphere {ι : Type*} [Finite ι]
    {f : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : ∀ i, Skein.IsOrientedBall (Manifold.Orientation.euclidean 3) (f i))
    (hinj : ∀ i, Function.Injective (f i))
    (g : ι → EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3))
    {C : ι → Set (EuclideanSpace ℝ (Fin 3))} (hC : ∀ i, IsCompact (C i))
    (hg : ∀ i, ∀ p ∉ C i, g i p = p)
    (hd : Pairwise fun i j => Disjoint (f i '' C i) (f j '' C j))
    {S : Set (EuclideanSpace ℝ (Fin 3))} (hS : ∀ i, ∀ p ∈ C i, f i (g i p) ∈ S ↔ f i p ∈ S) :
    ∃ G : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ o : Manifold.Orientation (𝓡 3) _, o.Preserves o G) ∧
      (∀ i, ∀ p ∈ C i, G (Knot.stereoInv (f i p)) = Knot.stereoInv (f i (g i p))) ∧
        G '' (Knot.stereoInv '' S) = Knot.stereoInv '' S := by
  have hst : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Knot.stereoInv := fun x =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 3))
      (.of_forall fun y => Knot.contMDiff_stereoInv y) (Knot.mfderiv_stereoInv_bijective x)
  obtain ⟨G, hGo, hG, hGout⟩ := exists_diffeomorph_extend_balls (I := 𝓡 3)
    (M := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (f := fun i => Knot.stereoInv ∘ f i)
    (fun i q => IsLocalDiffeomorphAt.comp _ _
      (Skein.isLocalDiffeomorph_of_preserves (hf i).1 (hf i).2.1 q) (hst _))
    (fun i => Knot.stereoInv_injective.comp (hinj i)) g hC hg fun i j hij => by
      simp only [image_comp]
      exact (disjoint_image_iff Knot.stereoInv_injective).2 (hd hij)
  have hGS : G ⁻¹' (Knot.stereoInv '' S) = Knot.stereoInv '' S := by
    ext x
    by_cases hx : ∃ i, x ∈ (Knot.stereoInv ∘ f i) '' C i
    · obtain ⟨i, p, hp, rfl⟩ := hx
      rw [mem_preimage, hG i p hp]
      exact Knot.stereoInv_injective.mem_set_image.trans
        ((hS i p hp).trans Knot.stereoInv_injective.mem_set_image.symm)
    · rw [mem_preimage, hGout x (not_exists.1 hx)]
  exact ⟨G, hGo, hG, (congrArg (G '' ·) hGS.symm).trans (image_preimage_eq _ G.surjective)⟩

/-- **Crossing charts in crossing balls.**  In disjoint crossing balls of a link there are
arbitrarily small crossing charts, and a diffeomorphism of the 3-sphere that preserves the link
carries balls in the charts into the crossing balls along the rays. -/
theorem exists_isChartSystem_of_isCrossingBall {n N : ℕ} {D : PlaneDiagram n}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hL : D.IsProjectionOf L)
    {φ : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : ∀ i, IsCrossingBall L (φ i))
    (hd : Pairwise fun i j => Disjoint (φ i '' closedBall 0 1) (φ j '' closedBall 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : Fin N → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsChartSystem L ψ ∧
      (∀ i, vertProj (ψ i 0) = vertProj (φ i 0)) ∧
      (∀ i q, dist (vertProj (ψ i q)) (vertProj (ψ i 0)) < ε) ∧
      ∃ (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
          sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (c : EuclideanSpace ℝ (Fin 3) → ℝ),
        (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ ∧
        Φ '' L.toSphere.carrier = L.toSphere.carrier ∧
        (∀ i q, ‖q‖ ≤ 2 → Φ (Knot.stereoInv (ψ i q)) = Knot.stereoInv (φ i (c q • q))) ∧
        (∀ q, 0 < c q) ∧ (∀ q, ‖q‖ ≤ 15 / 16 → c q = 1) ∧
        (∀ q, 15 / 16 ≤ ‖q‖ → 15 / 16 ≤ ‖c q • q‖) ∧
          ∀ q, ‖q‖ ≤ 2 → ‖c q • q‖ ≤ 31 / 32 := by
  obtain ⟨ε', ⟨hsep, hεε⟩, hε'⟩ : ∃ ε' : ℝ, ((∀ i j, i ≠ j →
      2 * ε' < dist (vertProj (φ i 0)) (vertProj (φ j 0))) ∧ ε' < ε) ∧ 0 < ε' := by
    have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j →
        2 * ρ < dist (vertProj (φ i 0)) (vertProj (φ j 0)) := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
      by_cases hij : i = j
      · exact .of_forall fun _ h => absurd hij h
      · have h1 : ∀ᶠ ρ in 𝓝 (0 : ℝ), ρ < dist (vertProj (φ i 0)) (vertProj (φ j 0)) / 2 :=
          eventually_lt_nhds (half_pos (dist_pos.2 fun e =>
            hij (IsCrossingBall.eq_of_vertProj_eq h hd e)))
        exact nhdsWithin_le_nhds (h1.mono fun ρ h _ => by linarith)
    exact ((h1.and (nhdsWithin_le_nhds (eventually_lt_nhds hε))).and self_mem_nhdsWithin).exists
  choose δ ψ hδ0 hδ1 hψ hdist hproj harc using fun i => (h i).exists_isCrossingChart hL hε'
  have h0 : ∀ i, vertProj (ψ i 0) = vertProj (φ i 0) := fun i => by
    rw [hproj i 0 (by simp) (by simp)]
    congr 2
    ext k
    fin_cases k <;> simp [squeeze]
  have hsys : IsChartSystem L ψ := ⟨hψ, fun i j p q hpq => by
    by_contra hne
    have h1 := hdist i p
    rw [hpq, dist_comm] at h1
    linarith [hsep i j hne, hdist j q, dist_triangle (vertProj (φ i 0)) (vertProj (ψ j q))
      (vertProj (φ j 0))]⟩
  refine ⟨ψ, hsys, h0, fun i q => by rw [h0]; exact (hdist i q).trans hεε, ?_⟩
  obtain ⟨ρ, K, hK, hρK, hρ1, hρ2, hρr⟩ := exists_diffeomorph_shrink
  choose Θ C hC hΘC hΘarc hΘ using fun i => exists_diffeomorph_apply_eq_squeeze
    (hψ i).toIsColumnChart (h i).isOrientedBall (h i).isVerticalChart (hproj i) (harc i)
  choose Γ B hB hB1 hΓB hΓarc hΓ using fun i => exists_diffeomorph_squeeze (hδ0 i) (hδ1 i)
  -- the shrinking map keeps the arcs
  have hρ3 : ∀ q, 15 / 16 ≤ ‖q‖ → 15 / 16 ≤ ‖ρ q‖ := fun q hq => by
    by_contra! hlt
    have h1 : ρ q = q := ρ.injective (hρ1 _ hlt.le)
    rw [h1] at hlt
    exact hlt.not_ge hq
  have hρarc : ∀ q, ρ q ∈ longArcs ↔ q ∈ longArcs := fun q => by
    rcases le_total ‖q‖ (15 / 16) with hq | hq
    · rw [hρ1 q hq]
    · have hq' := hρ3 q hq
      obtain ⟨c, hc, hcq⟩ := hρr q
      refine (ballEquation_eq_zero_iff_ray (by nlinarith)).trans ?_
      rw [hcq, isRayPoint_smul hc]
      exact (ballEquation_eq_zero_iff_ray (by nlinarith)).symm
  -- the diffeomorphism in the charts
  obtain ⟨G, hGo, hG, hGS⟩ := exists_diffeomorph_sphere (fun i => (hψ i).isOrientedBall)
    (fun i => (hψ i).injective) (fun i => ρ.trans (Θ i)) (C := fun i => K ∪ C i ∪ closedBall 0 2)
    (fun i => (hK.union (hC i)).union (isCompact_closedBall 0 2))
    (fun i p hp => by
      simp only [mem_union, not_or] at hp
      show Θ i (ρ p) = p
      rw [hρK p hp.1.1, hΘC i p hp.1.2])
    (fun i j hij => disjoint_left.2 fun x => by
      rintro ⟨p, -, rfl⟩ ⟨q, -, hpq⟩
      exact hij (hsys.eq_of_apply_eq hpq).1.symm)
    (S := L.carrier) fun i p _ => ((hψ i).mem_iff _).trans
      ((hΘarc i _).trans ((hρarc p).trans ((hψ i).mem_iff p).symm))
  -- the diffeomorphism in the balls
  choose χ hχ hχi hχφ using fun i => (h i).isOrientedBall.exists_injective
  replace hχφ : ∀ i q, ‖q‖ ≤ 1 → χ i q = φ i q := fun i q hq => hχφ i q fun k =>
    ((PiLp.norm_apply_le q k).trans hq).trans (by norm_num)
  have hΓ1 : ∀ i p, ‖p‖ ≤ 1 → ‖Γ i p‖ ≤ 1 := fun i p hp => by
    by_contra! hlt
    have h1 : Γ i p = p := (Γ i).injective (hΓB i _ fun h1 =>
      hlt.not_gt (mem_ball_zero_iff.1 (hB1 i h1)))
    rw [h1] at hlt
    exact hlt.not_ge hp
  have hχL : ∀ i q, ‖q‖ ≤ 1 → (χ i q ∈ L.carrier ↔ q ∈ longArcs) := fun i q hq => by
    rw [hχφ i q hq, (h i).mem_iff q hq]
  obtain ⟨F, hFo, hF, hFS⟩ := exists_diffeomorph_sphere hχ hχi Γ (C := fun _ => closedBall 0 1)
    (fun _ => isCompact_closedBall 0 1)
    (fun i p hp => hΓB i p fun h1 => hp (ball_subset_closedBall (hB1 i h1)))
    (fun i j hij => by
      have h1 : ∀ i, χ i '' closedBall 0 1 = φ i '' closedBall 0 1 := fun i =>
        image_congr fun q hq => hχφ i q (mem_closedBall_zero_iff.1 hq)
      simpa only [h1] using hd hij)
    (S := L.carrier) fun i p hp => by
      have hp1 := mem_closedBall_zero_iff.1 hp
      rw [hχL i _ (hΓ1 i p hp1), hχL i p hp1, hΓarc]
  choose c hc hcρ using hρr
  have hc1 : ∀ q, (if ‖q‖ ≤ 15 / 16 then 1 else c q) • q = ρ q := fun q => by
    split_ifs with hq
    · rw [one_smul, hρ1 q hq]
    · exact (hcρ q).symm
  refine ⟨G.trans F.symm, fun q => if ‖q‖ ≤ 15 / 16 then 1 else c q, ?_, ?_, fun i q hq => ?_,
    fun q => ?_, fun q hq => if_pos hq, fun q hq => ?_, fun q hq => ?_⟩
  · exact ((hFo _).of_inverse F.apply_symm_apply (F.contMDiff.mdifferentiable (by simp))
      (F.symm.contMDiff.mdifferentiable (by simp))).comp (hGo _)
        (F.symm.contMDiff.mdifferentiable (by simp)) (G.contMDiff.mdifferentiable (by simp))
  · rw [show L.toSphere.carrier = Knot.stereoInv '' L.carrier from Knot.Link.carrier_map _ _ _ _ _]
    refine (image_comp F.symm G _).trans ?_
    rw [hGS]
    exact (congrArg (F.symm '' ·) hFS.symm).trans (F.symm_image_image _)
  · have h1 : ‖ρ q‖ ≤ 31 / 32 := hρ2 q hq
    have h2 : ‖ρ q‖ ≤ 1 := h1.trans (by norm_num)
    have h3 : G (Knot.stereoInv (ψ i q)) = F (Knot.stereoInv (φ i (ρ q))) := by
      rw [← hχφ i _ h2, hG i q (Or.inr (mem_closedBall_zero_iff.2 hq)),
        hF i (ρ q) (mem_closedBall_zero_iff.2 h2), hχφ i _ (hΓ1 i _ h2), hΓ i _ h1, ← hΘ i _ h1]
      rfl
    show F.symm (G (Knot.stereoInv (ψ i q))) = _
    rw [hc1, h3, F.symm_apply_apply]
  · dsimp only
    split_ifs
    exacts [one_pos, hc q]
  · rw [hc1]
    exact hρ3 q hq
  · rw [hc1]
    exact hρ2 q hq

end FurtherProofs.SingularCube
