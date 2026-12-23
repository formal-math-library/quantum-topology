/-
Isotopies between fillings by parallel cores with different profiles.
-/
import Canon.Lemmas.Lasagna.CoreFilling.Sheet
import Canon.Lemmas.Lasagna.TwoHandle.Moves
import Canon.Lemmas.Manifold.GraphShear

/-!
# The position of the cores

Two fillings by parallel cores with the same ball differ inside the handles only, by the profiles
of their graphs.  One sheet after the other is moved along the straight segments in its tube,
read in an open extension of the handle, so that the surface of the first filling comes to lie on
that of the second.

## Main results

* `Lasagna.IsHandleMaps.exists_isotopy_profile`: one strand moved.
* `Lasagna.IsHandleMaps.exists_isIsotopyTo_carrier`: the surfaces brought to coincide.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

variable {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

/-- The points of the radial cylinders over `[r, 1]` and of the graphs of the profile `z`. -/
def profileCarrier (g : EuclideanSpace ℝ (Fin 4) → W) (η : Fin m → ℂ × ℂ → W) (T : Knot.Tube L)
    (r : ℝ) (z : Strand k → ℂ → ℂ) : Set W :=
  {x | ∃ (a : Strand k) (t : ℝ), ∃ ρ ∈ Icc r 1,
      x = g (ρ • (T a.1 (t, a.point) : EuclideanSpace ℝ (Fin 4)))} ∪
    {x | ∃ a : Strand k, ∃ w ∈ closedBall (0 : ℂ) 1, x = η a.1 (w, z a w)}

/-- The maps `z` of the disc are profiles within the radii `δ`: continuous, smooth inside, the
coordinates of the strands on the rim and closer to them than `δ`. -/
def IsProfileWithin (k : (Fin m → ℕ) × (Fin m → ℕ)) (δ : Strand k → ℝ)
    (z : Strand k → ℂ → ℂ) : Prop :=
  (∀ a, ContinuousOn (z a) (closedBall 0 1) ∧ ContDiffOn ℝ ∞ (z a) (ball 0 1)) ∧
    (∀ a, ∀ w ∈ sphere (0 : ℂ) 1, z a w = a.point) ∧
    ∀ a, ∀ w ∈ closedBall (0 : ℂ) 1, ‖z a w - a.point‖ < δ a

/-- The larger of two separating distances separates. -/
theorem IsSeparating.max {δ δ' : ℝ} (h : IsSeparating k δ) (h' : IsSeparating k δ') :
    IsSeparating k (max δ δ') := by
  rcases le_total δ δ' with hle | hle
  · rwa [max_eq_right hle]
  · rwa [max_eq_left hle]

/-- **One strand moved.**  If the surfaces `S` and `S'` are made of the cylinders and of the
graphs of the profiles `z` and `z'`, there is an isotopy that fixes the boundary and the ball of
radius `r` and carries the points of `S` to those of the cylinders and of the profile `z` with
its `a`-th entry replaced by that of `z'`. -/
theorem IsHandleMaps.exists_isotopy_profile (h : IsHandleMaps o T g η) {S S' : Surface (𝓡∂ 4) W}
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {δ : Strand k → ℝ} (hδ : IsSeparatingRadii k δ)
    {z z' : Strand k → ℂ → ℂ} (hz : IsProfileWithin k δ z)
    (hz' : IsProfileWithin k δ z') (hS : S.carrier = profileCarrier g η T r z)
    (hS' : S'.carrier = profileCarrier g η T r z') (hbd : S.boundary ⊆ g '' closedBall 0 r)
    (hbd' : S'.boundary ⊆ g '' closedBall 0 r) (a : Strand k) :
    ∃ ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ (fun q : ℝ × W => ψ q.1 q.2) ∧
      (∀ x, ψ 0 x = x) ∧ (∀ u, ∀ x ∈ (𝓡∂ 4).boundary W, ψ u x = x) ∧
      (∀ u, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) r, ψ u (g p) = g p) ∧
      ψ 1 '' S.carrier = profileCarrier g η T r (update z a (z' a)) := by
  classical
  obtain ⟨hzs, hz1, hzδ⟩ := hz
  obtain ⟨hzs', hz1', hzδ'⟩ := hz'
  have hn1 : ∀ {b : Strand k} {u : ℂ}, ‖u - b.point‖ < δ b → ‖u‖ < 1 := fun {b u} hu => by
    have := norm_le_norm_add_norm_sub' u b.point
    linarith [hδ.2.1 b]
  -- a disc containing both graphs
  obtain ⟨R, hR1, hR⟩ : ∃ R < (1 : ℝ), ∀ w ∈ closedBall (0 : ℂ) 1, ‖z a w‖ ≤ R ∧ ‖z' a w‖ ≤ R := by
    obtain ⟨w₁, hw₁, hm₁⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
      ⟨0, mem_closedBall_self zero_le_one⟩ ((hzs a).1.norm)
    obtain ⟨w₂, hw₂, hm₂⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_isMaxOn
      ⟨0, mem_closedBall_self zero_le_one⟩ ((hzs' a).1.norm)
    exact ⟨Max.max ‖z a w₁‖ ‖z' a w₂‖, max_lt (hn1 (hzδ a w₁ hw₁)) (hn1 (hzδ' a w₂ hw₂)),
      fun w hw => ⟨(hm₁ hw).trans (le_max_left _ _), (hm₂ hw).trans (le_max_right _ _)⟩⟩
  obtain ⟨U₀, Γ, hU₀, hDU₀, hΓd, hΓi, -, hΓη, hext⟩ := h.exists_handleExtension a.1 hR1
  set D : Set (ℂ × ℂ) := closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1
  have hball : g '' closedBall 0 r ⊆ g '' closedBall 0 1 :=
    image_mono (closedBall_subset_closedBall hr.2.le)
  have hbadc : IsClosed ((⋃ j ∈ {j | j ≠ a.1}, η j '' D) ∪ g '' closedBall 0 r) :=
    (Set.Finite.isClosed_biUnion (Set.toFinite _) fun j _ =>
      (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image_of_continuousOn
        (h.continuousOn_handle j)).isClosed).union
      ((isCompact_closedBall _ _).image_of_continuousOn (h.continuousOn_ball.mono
        (closedBall_subset_closedBall hr.2.le))).isClosed
  set U : Set (ℂ × ℂ) := U₀ ∩ Γ ⁻¹' ((⋃ j ∈ {j | j ≠ a.1}, η j '' D) ∪ g '' closedBall 0 r)ᶜ
    with hUdef
  have hΓc : ContinuousOn Γ U₀ := fun y hy =>
    (hΓd y hy).contMDiffAt.continuousAt.continuousWithinAt
  have hU : IsOpen U := hΓc.isOpen_inter_preimage hU₀ hbadc.isOpen_compl
  have hUU : U ⊆ U₀ := inter_subset_left
  have hDU : closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) R ⊆ U := by
    rintro y hy
    have hyD : y ∈ D := ⟨hy.1, closedBall_subset_closedBall hR1.le hy.2⟩
    refine ⟨hDU₀ hy, ?_⟩
    rw [mem_preimage, hΓη ⟨hDU₀ hy, hyD⟩]
    rintro (hj | ⟨p, hp, e⟩)
    · obtain ⟨j, hj, q, hq, e⟩ := mem_iUnion₂.1 hj
      exact hj ((h.handle_eq_handle_iff hq hyD).1 e).1
    · have hp1 : ‖p‖ ≤ 1 := by linarith [mem_closedBall_zero_iff.1 hp, hr.2]
      have hpT := ((h.ball_eq_handle_iff hp1 hyD).1 e).2
      have : ‖p‖ = 1 := hpT ▸ mem_sphere_zero_iff_norm.1 (T a.1 _).2
      linarith [mem_closedBall_zero_iff.1 hp, hr.2]
  have hgr : ∀ w ∈ closedBall (0 : ℂ) 1, (w, z a w) ∈ U ∧ (w, z' a w) ∈ U := fun w hw =>
    ⟨hDU ⟨hw, mem_closedBall_zero_iff.2 (hR w hw).1⟩,
      hDU ⟨hw, mem_closedBall_zero_iff.2 (hR w hw).2⟩⟩
  have hΓdU : ∀ y ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Γ y := fun y hy =>
    hΓd y (hUU hy)
  obtain ⟨V, zt, N, hV, hDV, hzt, hzte, hztS, hN, -, hgN, huniq⟩ :=
    h.exists_sheet hr hδ (fun b => (hzs b).1) (fun b => (hzs b).2) hz1 hzδ hS hbd a hU
      (fun w hw => (hgr w hw).1) hΓdU (hΓi.mono hUU) (hΓη.mono (inter_subset_inter_left _ hUU))
  obtain ⟨V', zt', -, hV', hDV', hzt', hzte', hztS', -, -, -, -⟩ :=
    h.exists_sheet hr hδ (fun b => (hzs' b).1) (fun b => (hzs' b).2) hz1' hzδ' hS' hbd' a hU
      (fun w hw => (hgr w hw).2) hΓdU (hΓi.mono hUU) (hΓη.mono (inter_subset_inter_left _ hUU))
  -- outside the handle both surfaces are made of the same cylinders
  have hcyl : ∀ (z₀ : Strand k → ℂ → ℂ), (∀ b, ∀ w ∈ closedBall (0 : ℂ) 1,
      ‖z₀ b w - b.point‖ < δ b) → ∀ y ∈ U, 1 < ‖y.1‖ → Γ y ∈ profileCarrier g η T r z₀ →
      Γ y ∈ profileCarrier g η T r z := by
    rintro z₀ hz₀ y hy h1 (hc | ⟨b, w, hw, e⟩)
    · exact Or.inl hc
    have hbD : (w, z₀ b w) ∈ D :=
      ⟨hw, mem_closedBall_zero_iff.2 (hn1 (hz₀ b w hw)).le⟩
    by_cases hb : b.1 = a.1
    · rw [hb] at e
      have := hext y (hUU hy) _ hbD e
      rw [this] at h1
      exact absurd (mem_closedBall_zero_iff.1 hw) (not_le.2 h1)
    · exact absurd (Or.inl (mem_biUnion (t := fun j => η j '' D) hb
          (⟨_, hbD, e.symm⟩ : Γ y ∈ η b.1 '' D))) hy.2
  set V₀ : Set ℂ := V ∩ (ball (0 : ℂ) 1 ∪ V' ∩ (fun w => (w, zt' w)) ⁻¹' N) ∩ V' with hV₀def
  have hV₀ : IsOpen V₀ := (hV.inter (isOpen_ball.union
    ((continuousOn_id.prodMk hzt'.continuousOn).isOpen_inter_preimage hV' hN))).inter hV'
  have hDV₀ : closedBall (0 : ℂ) 1 ⊆ V₀ := fun w hw => by
    refine ⟨⟨hDV hw, ?_⟩, hDV' hw⟩
    rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with hlt | heq
    · exact Or.inl (mem_ball_zero_iff.2 hlt)
    · have hs := mem_sphere_zero_iff_norm.2 heq
      refine Or.inr ⟨hDV' hw, ?_⟩
      show (w, zt' w) ∈ N
      rw [hzte' hw, hz1' a w hs, ← hz1 a w hs]
      exact hgN w hw
  have hagree : ∀ w ∈ V₀, 1 ≤ ‖w‖ → zt w = zt' w := by
    intro w hw h1
    rcases h1.lt_or_eq with hlt | heq
    · have hwN : (w, zt' w) ∈ N := hw.1.2.elim
        (fun hb => absurd (mem_ball_zero_iff.1 hb) (not_lt.2 h1)) And.right
      obtain ⟨hyU, hyS⟩ := hztS' w hw.2
      rw [hS'] at hyS
      exact (huniq _ hwN (by rw [hS]; exact hcyl z' hzδ' _ hyU hlt hyS)).2
    · have hwD : w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 heq.ge
      have hs := mem_sphere_zero_iff_norm.2 heq.symm
      rw [hzte hwD, hzte' hwD, hz1 a w hs, hz1' a w hs]
  set O : Set (ℂ × ℂ) :=
    U ∩ V₀ ×ˢ ball a.point (δ a) ∩ ({y | ‖y.1‖ < 1} ∪ N) with hOdef
  have hO : IsOpen O := (hU.inter (hV₀.prod isOpen_ball)).inter
    ((isOpen_lt continuous_fst.norm continuous_const).union hN)
  have hseg : ∀ w ∈ closedBall (0 : ℂ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      (w, zt w + s • (zt' w - zt w)) ∈ O := by
    intro w hw s hs
    rw [hzte hw, hzte' hw]
    refine ⟨⟨hDU ⟨hw, ?_⟩, hDV₀ hw, ?_⟩, ?_⟩
    · exact (convex_closedBall (0 : ℂ) R).add_smul_sub_mem
        (mem_closedBall_zero_iff.2 (hR w hw).1) (mem_closedBall_zero_iff.2 (hR w hw).2) hs
    · exact (convex_ball a.point (δ a)).add_smul_sub_mem (mem_ball_iff_norm.2 (hzδ a w hw))
        (mem_ball_iff_norm.2 (hzδ' a w hw)) hs
    · rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with hlt | heq
      · exact Or.inl hlt
      · have hsp := mem_sphere_zero_iff_norm.2 heq
        right
        rw [hz1' a w hsp, ← hz1 a w hsp, sub_self, smul_zero, add_zero]
        exact hgN w hw
  have hgnp : ∀ (f : ℂ → ℂ) (w : ℂ), Manifold.graphNormalPart f w ((0, 1) : ℂ × ℂ) = 1 :=
    fun f w => by simp [Manifold.graphNormalPart]
  obtain ⟨Θ, C', -, -, hΘ, hΘw⟩ := Manifold.exists_supportedFamily_graphShear hV₀
    (z := zt) (z' := zt') (ℓ := fun _ => 0) (ν := fun _ => ((0 : ℂ), (1 : ℂ)))
    (ν' := fun _ => ((0 : ℂ), (1 : ℂ))) (hzt.mono fun w hw => hw.1.1)
    (hzt'.mono fun w hw => hw.2) contDiffOn_const contDiffOn_const contDiffOn_const
    (fun w _ => by rw [hgnp]; exact one_ne_zero) (fun w _ => by simp [hgnp])
    (isCompact_closedBall _ _) hDV₀
    (fun w hw => ⟨(hagree w hw.1 (le_of_lt (not_le.1 fun h' =>
      hw.2 (mem_closedBall_zero_iff.2 h')))).symm, rfl, rfl⟩) hO hseg
  obtain ⟨ψ, hψs, hψ0, hψb, ⟨C, -, hCO, -, hfix⟩, hψq, -⟩ :=
    exists_isotopy_implant hU hΓdU (hΓi.mono hUU) (fun y hy => hy.1.1)
      (hΘ.mono inter_subset_left)
  refine ⟨ψ, hψs, hψ0, hψb, fun u p hp => hfix u _ ?_, ?_⟩
  · rintro ⟨y, hy, e⟩
    exact (hCO hy).1.1.2 (Or.inr ⟨p, hp, e.symm⟩)
  -- the moved points
  have hfix1 : ∀ x ∈ S.carrier, (∀ y ∈ O, Γ y = x → 1 ≤ ‖y.1‖) → ψ 1 x = x := by
    intro x hx hy1
    by_cases hxC : x ∈ Γ '' C
    · obtain ⟨y, hyC, rfl⟩ := hxC
      have hyO := hCO hyC
      have h1 := hy1 y hyO rfl
      obtain ⟨-, hzy⟩ := huniq y (hyO.2.resolve_left (not_lt.2 h1)) hx
      rw [hψq 1 y hyO.1.1]
      congr 1
      conv_lhs => rw [show y = (y.1, zt y.1) from Prod.ext rfl hzy.symm]
      rw [(hΘw y.1 hyO.1.2.1).1, ← hagree y.1 hyO.1.2.1 h1, hzy]
    · exact hfix 1 x hxC
  have hcylfix : ∀ (b : Strand k) (t : ℝ), ∀ ρ ∈ Icc r 1,
      ψ 1 (g (ρ • (T b.1 (t, b.point) : EuclideanSpace ℝ (Fin 4)))) =
        g (ρ • (T b.1 (t, b.point) : EuclideanSpace ℝ (Fin 4))) := by
    intro b t ρ hρ
    refine hfix1 _ (by rw [hS]; exact Or.inl ⟨b, t, ρ, hρ, rfl⟩) fun y hy e => le_of_not_gt
      fun h1 => ?_
    have hyD : y ∈ D := ⟨mem_closedBall_zero_iff.2 h1.le,
      mem_closedBall_zero_iff.2 (hn1 (mem_ball_iff_norm.1 hy.1.2.2)).le⟩
    rw [hΓη ⟨hUU hy.1.1, hyD⟩] at e
    refine h.ball_ne_handle ?_ hyD h1 e.symm
    rw [norm_smul, Real.norm_of_nonneg (hr.1.le.trans hρ.1),
      mem_sphere_zero_iff_norm.1 (T b.1 (t, b.point)).2, mul_one]
    exact hρ.2
  have hgraph : ∀ (b : Strand k), ∀ w ∈ closedBall (0 : ℂ) 1,
      ψ 1 (η b.1 (w, z b w)) = η b.1 (w, update z a (z' a) b w) := by
    intro b w hw
    have hbD : (w, z b w) ∈ D := ⟨hw, mem_closedBall_zero_iff.2 (hn1 (hzδ b w hw)).le⟩
    rcases eq_or_ne b a with rfl | hne
    · rw [update_self, ← hΓη ⟨hUU (hgr w hw).1, hbD⟩,
        ← hΓη ⟨hUU (hgr w hw).2, hw, mem_closedBall_zero_iff.2 (hn1 (hzδ' b w hw)).le⟩,
        hψq 1 _ (hgr w hw).1]
      conv_lhs => rw [← hzte hw]
      rw [(hΘw w (hDV₀ hw)).1, hzte' hw]
    · rw [update_of_ne hne]
      refine hfix 1 _ ?_
      rintro ⟨y, hyC, e⟩
      have hyO := hCO hyC
      by_cases hb : b.1 = a.1
      · rw [hb] at e
        have := hext y (hUU hyO.1.1) _ hbD e
        rw [this] at hyO
        exact hne (hδ.eq_of_near hb (hzδ b w hw) (mem_ball_iff_norm.1 hyO.1.2.2))
      · exact hyO.1.1.2 (Or.inl (mem_biUnion (t := fun j => η j '' D) hb
          (⟨_, hbD, e.symm⟩ : Γ y ∈ η b.1 '' D)))
  rw [hS]
  ext x
  constructor
  · rintro ⟨_, ⟨b, t, ρ, hρ, rfl⟩ | ⟨b, w, hw, rfl⟩, rfl⟩
    · exact Or.inl ⟨b, t, ρ, hρ, hcylfix b t ρ hρ⟩
    · exact Or.inr ⟨b, w, hw, hgraph b w hw⟩
  · rintro (⟨b, t, ρ, hρ, rfl⟩ | ⟨b, w, hw, rfl⟩)
    · exact ⟨_, Or.inl ⟨b, t, ρ, hρ, rfl⟩, hcylfix b t ρ hρ⟩
    · exact ⟨_, Or.inr ⟨b, w, hw, rfl⟩, hgraph b w hw⟩

/-- The boundary of the surface of a filling with one ball `g (r B)` lies on that ball. -/
theorem Filling.boundary_subset_of_ball {r : ℝ} (hr : 0 < r) {K : SphereLink}
    {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => K}
    (hF : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (F.ball 0).toFun p = g (r • p)) :
    F.surface.boundary ⊆ g '' closedBall 0 r := by
  rw [F.boundary_eq', show (OrientedFramedLink.empty (𝓡∂ 4) W).carrier = ∅ by
    simp [OrientedFramedLink.empty, OrientedFramedLink.carrier], empty_union, iUnion_subset_iff]
  rintro i _ ⟨p, -, rfl⟩
  rw [Subsingleton.elim i 0]
  refine ⟨r • (p : EuclideanSpace ℝ (Fin 4)), ?_, (hF p (sphere_subset_closedBall p.2)).symm⟩
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.1 p.2,
    mul_one]

/-- **The surfaces brought to coincide.**  A filling by parallel cores is isotopic, by an isotopy
that fixes its ball, to a filling whose surface has the points of any other with the same ball. -/
theorem IsHandleMaps.exists_isIsotopyTo_carrier_of_within (h : IsHandleMaps o T g η) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1)
    {F F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k}
    (hF : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (F.ball 0).toFun p = g (r • p))
    (hF' : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (F'.ball 0).toFun p = g (r • p))
    {δ : Strand k → ℝ} (hδ : IsSeparatingRadii k δ) {z z' : Strand k → ℂ → ℂ}
    (hz : IsProfileWithin k δ z) (hz' : IsProfileWithin k δ z')
    (hS : F.surface.carrier = profileCarrier g η T r z)
    (hS' : F'.surface.carrier = profileCarrier g η T r z') :
    ∃ (ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W)
      (G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k),
      F.IsIsotopyTo ψ G ∧
      (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (G.ball 0).toFun p = g (r • p)) ∧
      G.surface.carrier = F'.surface.carrier := by
  classical
  have : Fintype (Strand k) := Fintype.ofFinite _
  suffices ∀ s : Finset (Strand k), ∃ (ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W)
      (G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k),
      F.IsIsotopyTo ψ G ∧
      (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (G.ball 0).toFun p = g (r • p)) ∧
      IsProfileWithin k δ (s.piecewise z' z) ∧
      G.surface.carrier = profileCarrier g η T r (s.piecewise z' z) by
    obtain ⟨ψ, G, h1, h2, -, h3⟩ := this Finset.univ
    exact ⟨ψ, G, h1, h2, by rw [h3, hS', Finset.piecewise_univ]⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨_, F, Filling.isIsotopyTo_refl F, hF, by simpa using hz, by simpa using hS⟩
  | @insert a s ha ih =>
    obtain ⟨ψ, G, hψ, hG, hp, hc⟩ := ih
    obtain ⟨χ, hχ, hχ0, hχb, hχball, hχc⟩ := h.exists_isotopy_profile hr hδ hp hz' hc hS'
      (Filling.boundary_subset_of_ball hr.1 hG) (Filling.boundary_subset_of_ball hr.1 hF') a
    obtain ⟨G', hG', -, -⟩ := G.exists_isIsotopyTo hχ hχ0 hχb
    refine ⟨_, G', hψ.trans hG', fun p hp' => ?_, ?_, ?_⟩
    · rw [← hG'.2.2.2.1 0 p hp', hG p hp']
      refine hχball 1 _ ?_
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr.1.le]
      exact mul_le_of_le_one_right hr.1.le (mem_closedBall_zero_iff.1 hp')
    · rw [Finset.piecewise_insert]
      obtain ⟨h1, h2, h3⟩ := hp
      obtain ⟨h1', h2', h3'⟩ := hz'
      refine ⟨fun b => ?_, fun b => ?_, fun b w hw => ?_⟩
      · rcases eq_or_ne b a with rfl | hne
        · rw [update_self]; exact h1' b
        · rw [update_of_ne hne]; exact h1 b
      · rcases eq_or_ne b a with rfl | hne
        · rw [update_self]; exact h2' b
        · rw [update_of_ne hne]; exact h2 b
      · rcases eq_or_ne b a with rfl | hne
        · rw [update_self]; exact h3' b w hw
        · rw [update_of_ne hne]; exact h3 b w hw
    · rw [← hG'.2.2.2.2.1, hχc, Finset.piecewise_insert]

/-- **The surfaces of two profiles brought to coincide.**  A filling by parallel cores is isotopic, by an isotopy
that fixes its ball, to a filling whose surface has the points of any other with the same ball. -/
theorem IsHandleMaps.exists_isIsotopyTo_carrier (h : IsHandleMaps o T g η) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1)
    {F F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k}
    (hF : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (F.ball 0).toFun p = g (r • p))
    (hF' : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (F'.ball 0).toFun p = g (r • p))
    {z z' : Strand k → ℂ → ℂ} (hz : IsCoreProfile k z) (hz' : IsCoreProfile k z')
    (hS : F.surface.carrier = profileCarrier g η T r z)
    (hS' : F'.surface.carrier = profileCarrier g η T r z') :
    ∃ (ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W)
      (G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k),
      F.IsIsotopyTo ψ G ∧
      (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (G.ball 0).toFun p = g (r • p)) ∧
      G.surface.carrier = F'.surface.carrier := by
  obtain ⟨δ₁, hδ₁, h₁, h₁', h₁''⟩ := hz
  obtain ⟨δ₂, hδ₂, h₂, h₂', h₂''⟩ := hz'
  exact h.exists_isIsotopyTo_carrier_of_within hr hF hF' (hδ₁.max hδ₂).radii
    ⟨h₁, h₁', fun b w hw => (h₁'' b w hw).trans_le (le_max_left _ _)⟩
    ⟨h₂, h₂', fun b w hw => (h₂'' b w hw).trans_le (le_max_right _ _)⟩ hS hS'

end Lasagna

end
