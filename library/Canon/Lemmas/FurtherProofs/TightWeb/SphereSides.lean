/-
Smooth spheres in the 3-sphere bound balls on both sides.
-/
import Canon.InstantonFloer.Webs.SharpWeb
import Canon.Lemmas.Port.Manifold.Chartwise.LevelSphere

/-!
# The two sides of a sphere in the 3-sphere

Stereographic projection from a point off a smooth sphere makes the sphere the unit sphere of a
chart onto space.

## Main results

* `FurtherProofs.TightWeb.exists_sphereCharts`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

open InstantonWeb

/-- The outside of a ball in space is connected. -/
theorem isPreconnected_one_lt_norm : IsPreconnected {x : Space | 1 < ‖x‖} := by
  have h : IsPreconnected (sphere (0 : Space) 1) := isPreconnected_sphere (by
    rw [← Module.finrank_eq_rank ℝ Space, finrank_euclideanSpace_fin]; norm_num) 0 1
  convert ((isPreconnected_Ioi (a := (1 : ℝ))).prod h).image (fun p => p.1 • p.2)
    (by fun_prop) using 1
  ext x
  constructor
  · intro hx
    have h0 : ‖x‖ ≠ 0 := (one_pos.trans hx).ne'
    exact ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨hx, by simp [norm_smul, h0]⟩, smul_inv_smul₀ h0 x⟩
  · rintro ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
    have ht' : (1 : ℝ) < t := ht
    simpa [norm_smul, mem_sphere_zero_iff_norm.1 hy, abs_of_pos (one_pos.trans ht')] using ht'

/-- The outside of a ball in the 3-sphere is connected. -/
theorem isPreconnected_compl_ball {Φ : OpenPartialHomeomorph ThreeSphere Space} {p : ThreeSphere}
    (hs : Φ.source = {p}ᶜ) (ht : Φ.target = univ) :
    IsPreconnected (Φ.symm '' closedBall 0 1)ᶜ := by
  have hi (x y : Space) (h : Φ.symm x = Φ.symm y) : x = y :=
    Φ.symm.injOn (by simp [ht]) (by simp [ht]) h
  have hK : IsClosed (Φ.symm '' closedBall 0 1) :=
    ((isCompact_closedBall (0 : Space) 1).image_of_continuousOn
      (Φ.continuousOn_symm.mono (by simp [ht]))).isClosed
  have hp : p ∉ Φ.symm '' closedBall 0 1 := by
    rintro ⟨x, -, hx⟩
    have := Φ.map_target (ht ▸ mem_univ x)
    rw [hx, hs] at this
    exact this rfl
  have hY (y) (hy : y ∉ Φ.symm '' closedBall 0 1) (hyp : y ≠ p) : y ∈ Φ.symm '' {x | 1 < ‖x‖} := by
    have h : y ∈ Φ.source := hs ▸ hyp
    exact ⟨Φ y, lt_of_not_ge fun h' => hy ⟨Φ y, mem_closedBall_zero_iff.2 h', Φ.left_inv h⟩,
      Φ.left_inv h⟩
  refine (isPreconnected_one_lt_norm.image Φ.symm
    (Φ.continuousOn_symm.mono (by simp [ht]))).subset_closure ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩ ⟨z, hz, h⟩
    rw [hi _ _ h] at hz
    exact (mem_closedBall_zero_iff.1 hz).not_gt hx
  · by_cases h : y = p
    · subst h
      have : ConnectedSpace ThreeSphere := isConnected_iff_connectedSpace.1 (isConnected_sphere (by
        rw [← Module.finrank_eq_rank ℝ, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
      have : Nontrivial ThreeSphere := ⟨y, -y, ne_neg_of_mem_unit_sphere ℝ y⟩
      refine mem_closure_iff_frequently.2 ?_
      have h1 : ∃ᶠ z in 𝓝 y, z ≠ y := mem_closure_iff_frequently.1
        (mem_closure_iff_nhdsWithin_neBot.2 (inferInstanceAs (𝓝[≠] y).NeBot))
      exact (h1.and_eventually (hK.isOpen_compl.mem_nhds hy)).mono fun z hz => hY z hz.2 hz.1
    · exact subset_closure (hY y hy h)

/-- Every point off a smooth sphere in the 3-sphere is the point at infinity of a chart in which the
sphere is the unit sphere. -/
theorem exists_chart_of_notMem {Z : Set ThreeSphere} (hZ : Port.IsLevelSphere Z) {p : ThreeSphere}
    (hp : p ∉ Z) : ∃ Φ : OpenPartialHomeomorph ThreeSphere Space,
      (ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ Φ.source ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ.symm Φ.target ∧
        Φ.target = univ ∧ Φ.symm '' sphere 0 1 = Z) ∧ Φ.source = {p}ᶜ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hs : (chartAt Space (-p)).source = {p}ᶜ :=
    (stereographic'_source (n := 3) (- -p)).trans (by rw [neg_neg])
  have ht : (chartAt Space (-p)).target = univ := stereographic'_target (n := 3) (- -p)
  obtain ⟨Φ, h₁, h₂, h₃, h₄, h₅⟩ := hZ.exists_chart (contMDiffOn_chart (x := -p))
    (contMDiffOn_chart_symm (x := -p)) ht (by rw [hs]; rintro x hx rfl; exact hp hx)
  exact ⟨Φ, ⟨h₁, h₂, h₃, h₅.symm⟩, h₄.trans hs⟩

/-- **A smooth sphere in the 3-sphere** is the unit sphere of two charts onto space, one for each
side. -/
theorem exists_sphereCharts {Z : Set ThreeSphere} (hZ : Port.IsLevelSphere Z) :
    ∃ Φ : Bool → OpenPartialHomeomorph ThreeSphere (EuclideanSpace ℝ (Fin 3)),
      (∀ s, ContMDiffOn (𝓡 3) (𝓡 3) ∞ (Φ s) (Φ s).source ∧
        ContMDiffOn (𝓡 3) (𝓡 3) ∞ (Φ s).symm (Φ s).target ∧ (Φ s).target = univ ∧
          (Φ s).symm '' sphere 0 1 = Z) ∧
      ∀ s, (Φ (!s)).symm '' ball 0 1 = ((Φ s).symm '' closedBall 0 1)ᶜ := by
  obtain ⟨p, hp⟩ : ∃ p, p ∉ Z := by
    by_contra! h
    obtain ⟨-, U, f, hU, -, hd, hZf⟩ := hZ
    have hf : f = fun _ => 0 := funext fun x => (hZf ▸ h x : x ∈ {x | x ∈ U ∧ f x = 0}).2
    let x := toSphere 0
    exact hd x (hZf ▸ h x : x ∈ {x | x ∈ U ∧ f x = 0}).1 (congrFun hf x) (hf ▸ mfderiv_const)
  obtain ⟨Φ, hΦ, hs⟩ := exists_chart_of_notMem hZ hp
  have hi {Φ : OpenPartialHomeomorph ThreeSphere Space} (h : Φ.target = univ) :
      InjOn Φ.symm univ := by
    simpa [h] using Φ.symm.injOn
  have hq : Φ.symm 0 ∉ Z := by
    rw [← hΦ.2.2.2]
    rintro ⟨x, hx, h⟩
    rw [hi hΦ.2.2.1 (mem_univ _) (mem_univ _) h] at hx
    simp at hx
  obtain ⟨Ψ, hΨ, hs'⟩ := exists_chart_of_notMem hZ hq
  have hqΨ (A : Set Space) : Φ.symm 0 ∉ Ψ.symm '' A := by
    rintro ⟨x, -, h⟩
    have := Ψ.map_target (hΨ.2.2.1 ▸ mem_univ x)
    rw [h, hs'] at this
    exact this rfl
  have hqΦ : Φ.symm 0 ∈ Φ.symm '' ball 0 1 := mem_image_of_mem _ (mem_ball_self one_pos)
  have h₁ : Φ.symm '' ball 0 1 = (Ψ.symm '' closedBall 0 1)ᶜ := by
    refine Subset.antisymm ?_ ?_
    · refine (Port.subset_ball_or_compl_closedBall hΨ.2.2.1 ((convex_ball 0 1).isPreconnected.image
        _ (Φ.continuousOn_symm.mono (by simp [hΦ.2.2.1]))) ?_).resolve_left fun h => hqΨ _ (h hqΦ)
      rw [hΨ.2.2.2, ← hΦ.2.2.2, disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, h⟩
      rw [hi hΦ.2.2.1 (mem_univ _) (mem_univ _) h] at hy
      exact sphere_disjoint_ball.le_bot ⟨hy, hx⟩
    · refine (Port.subset_ball_or_compl_closedBall hΦ.2.2.1 (isPreconnected_compl_ball hs' hΨ.2.2.1)
        ?_).resolve_right fun h => h (hqΨ _) (image_mono ball_subset_closedBall hqΦ)
      rw [hΦ.2.2.2, ← hΨ.2.2.2]
      exact disjoint_compl_left.mono_right (image_mono sphere_subset_closedBall)
  refine ⟨fun s => bif s then Ψ else Φ, Bool.forall_bool.2 ⟨hΦ, hΨ⟩, Bool.forall_bool.2 ⟨?_, h₁⟩⟩
  change Ψ.symm '' ball 0 1 = (Φ.symm '' closedBall 0 1)ᶜ
  rw [← ball_union_sphere (ε := 1) (x := (0 : Space)), image_union, hΦ.2.2.2, h₁, ← hΨ.2.2.2,
    compl_union, compl_compl, ← sdiff_eq,
    ← ((hi hΨ.2.2.1).mono (subset_univ _)).image_sdiff_subset sphere_subset_closedBall,
    closedBall_sdiff_sphere]

end FurtherProofs.TightWeb
