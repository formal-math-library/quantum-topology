import Canon.Lemmas.FusionFieldTheory.Closed.GridExtension
import Canon.Lemmas.Topology.PrincipalBundle

/-!
# Equivariant maps from bundles over compact manifolds to weakly contractible spaces

A principal bundle over a compact space that is locally homeomorphic to `ℝ^d` has a continuous
equivariant map to every space with a continuous action of the group and trivial homotopy groups:
the map is extended over one closed coordinate cube after another.

## Main results

* `FusionFieldTheory.exists_continuousMap_smul_eqOn`: the map, given near a compact set.
* `FusionFieldTheory.exists_continuousMap_smul_of_subsingleton_homotopyGroup`: the map.
-/

open Set Metric Topology Bundle

namespace FusionFieldTheory

variable {G P M Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace M] [T2Space M] [TopologicalSpace Y]
  [MulAction G Y] [ContinuousSMul G Y] {p : P → M} {d : ℕ}

omit [IsTopologicalGroup G] in
/-- An equivariant map given near a compact set of the base extends, unchanged over that set, to a
neighbourhood of the union of the set with a coordinate cube over which the bundle is trivial.
The coordinates may take their values in a retract of `ℝ^d`, such as a half-space. -/
theorem exists_extend_cube (hp : IsPrincipalBundle G p) [Nonempty Y]
    (hπ : ∀ (k : ℕ) (y : Y), Subsingleton (HomotopyGroup.Pi k Y y))
    (c : Trivialization G p)
    (hc : ∀ q ∈ c.source, ∀ g : G, g • q ∈ c.source ∧ c (g • q) = ((c q).1, g * (c q).2))
    {H : Type*} [TopologicalSpace H] {ι : H → Fin d → ℝ} {r : (Fin d → ℝ) → H}
    (hι : Continuous ι) (hr : Continuous r) (hrι : Function.LeftInverse r ι)
    (e : OpenPartialHomeomorph M H) (z : Fin d → ℝ) {R : ℝ} (hR : 0 < R)
    (hzR : ι ⁻¹' closedBall z R ⊆ e.target)
    (hzc : ∀ y, ι y ∈ closedBall z R → e.symm y ∈ c.baseSet)
    {K V : Set M} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) {f : P → Y}
    (hf : ContinuousOn f (p ⁻¹' V)) (hfg : ∀ q, p q ∈ V → ∀ g : G, f (g • q) = g • f q) :
    ∃ (V' : Set M) (f' : P → Y), IsOpen V' ∧ K ∪ e.symm '' (ι ⁻¹' ball z R) ⊆ V' ∧
      ContinuousOn f' (p ⁻¹' V') ∧ (∀ q, p q ∈ V' → ∀ g : G, f' (g • q) = g • f' q) ∧
      EqOn f' f (p ⁻¹' K) := by
  classical
  have hsec : ∀ b ∈ c.baseSet, c.toOpenPartialHomeomorph.symm (b, (1 : G)) ∈ c.source ∧
      p (c.toOpenPartialHomeomorph.symm (b, (1 : G))) = b := fun b hb =>
    ⟨c.toOpenPartialHomeomorph.symm.map_source (c.mem_target.2 hb), c.proj_symm_apply' hb⟩
  set sec : M → P := fun b => c.toOpenPartialHomeomorph.symm (b, (1 : G)) with hsecdef
  have hsecc : ContinuousOn sec c.baseSet :=
    c.toOpenPartialHomeomorph.symm.continuousOn.comp
      (continuousOn_id.prodMk continuousOn_const) fun b hb => c.mem_target.2 hb
  have hq : ∀ q ∈ c.source, q = (c q).2 • sec (p q) := fun q hq => by
    have hb := c.mem_source.1 hq
    obtain ⟨h1, h2⟩ := hc _ (hsec _ hb).1 (c q).2
    refine c.toOpenPartialHomeomorph.injOn hq h1 (h2.trans ?_).symm
    have : c (sec (p q)) = (p q, (1 : G)) := c.apply_symm_apply' hb
    rw [this, mul_one]
    exact Prod.ext (c.coe_fst hq).symm rfl
  -- the cube as a set of the base
  set C := e.symm '' (ι ⁻¹' closedBall z R) with hCdef
  have hball : IsCompact (ι ⁻¹' closedBall z R) := by
    have h : ι ⁻¹' closedBall z R = r '' (closedBall z R ∩ {y | ι (r y) = y}) := Subset.antisymm
      (fun y hy => ⟨ι y, ⟨hy, congrArg ι (hrι y)⟩, hrι y⟩) (by
        rintro _ ⟨y, ⟨hy, hyr⟩, rfl⟩
        rwa [mem_preimage, hyr])
    rw [h]
    exact ((isCompact_closedBall z R).inter_right
      (isClosed_eq (hι.comp hr) continuous_id)).image hr
  have hCc : IsCompact C := hball.image_of_continuousOn (e.continuousOn_symm.mono hzR)
  set B := e.symm '' (ι ⁻¹' ball z R) with hBdef
  have hBC : B ⊆ C := image_mono (preimage_mono ball_subset_closedBall)
  have hB : IsOpen B := e.symm.isOpen_image_of_subset_source (isOpen_ball.preimage hι)
    ((preimage_mono ball_subset_closedBall).trans hzR)
  have hCb : C ⊆ c.baseSet := by
    rintro _ ⟨y, hy, rfl⟩
    exact hzc y hy
  -- the map in the chart near the part of the compact set in the cube
  set W : Set (Fin d → ℝ) := r ⁻¹' (e.target ∩ e.symm ⁻¹' (V ∩ c.baseSet)) with hWdef
  have hW : IsOpen W := (e.continuousOn_symm.isOpen_inter_preimage e.open_target
    (hV.inter c.open_baseSet)).preimage hr
  have hu₀ : ContinuousOn (fun y => f (sec (e.symm (r y)))) W := by
    refine hf.comp (hsecc.comp (e.continuousOn_symm.comp hr.continuousOn fun y hy => hy.1)
      fun y hy => hy.2.2) ?_
    intro y hy
    change p (sec (e.symm (r y))) ∈ V
    rw [(hsec _ hy.2.2).2]
    exact hy.2.1
  have hKC : K ∩ C ⊆ e.source := by
    rintro _ ⟨-, y, hy, rfl⟩
    exact e.map_target (hzR hy)
  have hK' : IsCompact ((ι ∘ e) '' (K ∩ C)) :=
    (hK.inter hCc).image_of_continuousOn (hι.comp_continuousOn (e.continuousOn.mono hKC))
  have hK'W : (ι ∘ e) '' (K ∩ C) ⊆ W := by
    rintro _ ⟨b, hb, rfl⟩
    rw [hWdef, mem_preimage, Function.comp_apply, hrι]
    refine ⟨e.map_source (hKC hb), ?_⟩
    rw [mem_preimage, e.left_inv (hKC hb)]
    exact ⟨hKV hb.1, hCb hb.2⟩
  obtain ⟨u, O, hO, hKO, -, hu, hueq⟩ := exists_extend_closedBall hπ z hR hK' hW hK'W hu₀
  set O' := e.source ∩ (ι ∘ e) ⁻¹' O with hO'def
  have hO' : IsOpen O' :=
    (hι.comp_continuousOn e.continuousOn).isOpen_inter_preimage e.open_source hO
  let f' : P → Y := fun q => if p q ∈ B then (c q).2 • u (ι (e (p q))) else f q
  have hKB : K ⊆ V ∩ (C \ O')ᶜ := fun b hb => ⟨hKV hb, fun h =>
    h.2 ⟨hKC ⟨hb, h.1⟩, hKO ⟨b, ⟨hb, h.1⟩, rfl⟩⟩⟩
  -- the two definitions agree
  have hagree : ∀ q, p q ∈ B → p q ∈ V ∩ (C \ O')ᶜ → f' q = f q := by
    intro q hqB hqV
    have hqC := hBC hqB
    have hqO : p q ∈ O' := by_contra fun h => hqV.2 ⟨hqC, h⟩
    have hqs : q ∈ c.source := c.mem_source.2 (hCb hqC)
    have hmem : ι (e (p q)) ∈ closedBall z R := by
      obtain ⟨y, hy, hye⟩ := hqC
      rw [← hye, e.right_inv (hzR hy)]
      exact hy
    simp only [f', if_pos hqB]
    have hu' : u (ι (e (p q))) = f (sec (e.symm (r (ι (e (p q)))))) := hueq ⟨hqO.2, hmem⟩
    rw [hu']
    rw [hrι, e.left_inv hqO.1,
      ← hfg (sec (p q)) (mem_of_eq_of_mem (hsec _ (hCb hqC)).2 hqV.1) (c q).2,
      ← hq q hqs]
  refine ⟨V ∩ (C \ O')ᶜ ∪ B, f', ?_, union_subset_union hKB subset_rfl, ?_, ?_, fun q hq => ?_⟩
  · exact (hV.inter (by
      rw [Set.sdiff_eq, compl_inter, compl_compl]
      exact hCc.isClosed.isOpen_compl.union hO')).union hB
  · rw [preimage_union]
    refine ContinuousOn.union_of_isOpen ?_ ?_ ((hV.inter (by
      rw [Set.sdiff_eq, compl_inter, compl_compl]
      exact hCc.isClosed.isOpen_compl.union hO')).preimage hp.continuous)
      (hB.preimage hp.continuous)
    · refine (hf.mono fun q hq => hq.1).congr fun q hq => ?_
      by_cases hqB : p q ∈ B
      · exact hagree q hqB hq
      · exact if_neg hqB
    · have h1 : ContinuousOn (fun q => (c q).2) (p ⁻¹' B) :=
        continuous_snd.comp_continuousOn (c.toOpenPartialHomeomorph.continuousOn.mono
          fun q (hq : p q ∈ B) => c.mem_source.2 (hCb (hBC hq)))
      have h2 : ContinuousOn (fun q => u (ι (e (p q)))) (p ⁻¹' B) := by
        refine hu.comp (hι.comp_continuousOn
          (e.continuousOn.comp hp.continuous.continuousOn fun q hq => ?_)) fun q hq => ?_
        · obtain ⟨y, hy, hye⟩ := hq
          rw [← hye]
          exact e.map_target (hzR (preimage_mono ball_subset_closedBall hy))
        · obtain ⟨y, hy, hye⟩ := hq
          rw [← hye, e.right_inv (hzR (preimage_mono ball_subset_closedBall hy))]
          exact ball_subset_closedBall hy
      exact (h1.smul h2).congr fun q hq => if_pos hq
  · intro q hqV' g
    have hpg : p (g • q) = p q := hp.map_smul g q
    by_cases hqB : p q ∈ B
    · have hqs : q ∈ c.source := c.mem_source.2 (hCb (hBC hqB))
      simp only [f', hpg, if_pos hqB]
      rw [(hc q hqs g).2, mul_smul]
    · simp only [f', hpg, if_neg hqB]
      exact hfg q (hqV'.resolve_right hqB).1 g
  · by_cases hqB : p q ∈ B
    · exact hagree q hqB (hKB hq)
    · exact if_neg hqB

/-- An equivariant map given near a compact set of a compact base that is locally homeomorphic to
`ℝ^d` extends, unchanged over that set, to the whole bundle, when the target has trivial homotopy
groups. -/
theorem exists_continuousMap_smul_eqOn (hp : IsPrincipalBundle G p)
    [CompactSpace M] (hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M (Fin d → ℝ), x ∈ e.source)
    [Nonempty Y] (hπ : ∀ (k : ℕ) (y : Y), Subsingleton (HomotopyGroup.Pi k Y y))
    {K V₀ : Set M} (hK : IsCompact K) (hV₀ : IsOpen V₀) (hKV₀ : K ⊆ V₀) {f₀ : P → Y}
    (hf₀ : ContinuousOn f₀ (p ⁻¹' V₀))
    (hfg₀ : ∀ q, p q ∈ V₀ → ∀ g : G, f₀ (g • q) = g • f₀ q) :
    ∃ f : C(P, Y), (∀ (g : G) q, f (g • q) = g • f q) ∧ EqOn f f₀ (p ⁻¹' K) := by
  classical
  choose e he using hM
  choose c hxc hc using hp.exists_leftChart
  have hRex : ∀ x, ∃ R > 0, closedBall (e x x) R ⊆ (e x).target ∩ (e x).symm ⁻¹' (c x).baseSet := by
    intro x
    refine nhds_basis_closedBall.mem_iff.1 (((e x).continuousOn_symm.isOpen_inter_preimage
      (e x).open_target (c x).open_baseSet).mem_nhds ⟨(e x).map_source (he x), ?_⟩)
    rw [mem_preimage, (e x).left_inv (he x)]
    exact hxc x
  choose R hR hRsub using hRex
  suffices ∀ T : Finset M, ∃ (V : Set M) (f : P → Y), IsOpen V ∧
      K ∪ (⋃ x ∈ T, (e x).symm '' closedBall (e x x) (R x / 2)) ⊆ V ∧
      ContinuousOn f (p ⁻¹' V) ∧ (∀ q, p q ∈ V → ∀ g : G, f (g • q) = g • f q) ∧
      EqOn f f₀ (p ⁻¹' K) by
    -- shrink the cubes once more
    obtain ⟨T', hT'⟩ := isCompact_univ.elim_finite_subcover
      (fun x => (e x).symm '' ball (e x x) (R x / 2))
      (fun x => (e x).symm.isOpen_image_of_subset_source isOpen_ball
        ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith [hR x]))).trans
          fun y hy => (hRsub x hy).1))
      fun x _ => mem_iUnion.2 ⟨x, e x x, mem_ball_self (by linarith [hR x]), (e x).left_inv (he x)⟩
    obtain ⟨V, f, -, hTV, hf, hfg, hfK⟩ := this T'
    have hV : V = univ := eq_univ_of_univ_subset (hT'.trans ((iUnion₂_mono fun x _ =>
      image_mono ball_subset_closedBall).trans (subset_union_right.trans hTV)))
    subst hV
    exact ⟨⟨f, by simpa using hf⟩, fun g q => hfg q trivial g, hfK⟩
  intro T
  induction T using Finset.induction with
  | empty => exact ⟨V₀, f₀, hV₀, by simpa using hKV₀, hf₀, hfg₀, fun q _ => rfl⟩
  | insert x T hx ih =>
    obtain ⟨V, f, hV, hTV, hf, hfg, hfK⟩ := ih
    have hsub : ∀ y, closedBall (e y y) (R y / 2) ⊆ closedBall (e y y) (R y) := fun y =>
      closedBall_subset_closedBall (by linarith [hR y])
    obtain ⟨V', f', hV', hsub', hf', hfg', hff'⟩ := exists_extend_cube hp hπ (c x)
      (hc x) continuous_id continuous_id (fun _ => rfl) (e x) (e x x) (hR x)
      (fun y hy => (hRsub x hy).1) (fun y hy => (hRsub x hy).2)
      (hK.union (T.finite_toSet.isCompact_biUnion fun y _ =>
        (isCompact_closedBall _ _).image_of_continuousOn
          ((e y).continuousOn_symm.mono ((hsub y).trans fun w hw => (hRsub y hw).1)))) hV hTV hf hfg
    refine ⟨V', f', hV', ?_, hf', hfg', fun q hq => (hff' (Or.inl hq)).trans (hfK hq)⟩
    rw [Finset.set_biUnion_insert, union_comm ((e x).symm '' _), ← union_assoc]
    refine (union_subset_union subset_rfl (image_mono ?_)).trans hsub'
    exact closedBall_subset_ball (by linarith [hR x])

/-- A principal bundle over a compact space locally homeomorphic to `ℝ^d` has a continuous
equivariant map to every nonempty space with trivial homotopy groups and a continuous action. -/
theorem exists_continuousMap_smul_of_subsingleton_homotopyGroup (hp : IsPrincipalBundle G p)
    [CompactSpace M] (hM : ∀ x : M, ∃ e : OpenPartialHomeomorph M (Fin d → ℝ), x ∈ e.source)
    [Nonempty Y] (hπ : ∀ (k : ℕ) (y : Y), Subsingleton (HomotopyGroup.Pi k Y y)) :
    ∃ f : C(P, Y), ∀ (g : G) q, f (g • q) = g • f q := by
  obtain ⟨f, hf, -⟩ := exists_continuousMap_smul_eqOn (f₀ := fun _ => Classical.arbitrary Y) hp hM hπ
    isCompact_empty isOpen_empty subset_rfl continuousOn_const fun q hq => absurd hq (notMem_empty _)
  exact ⟨f, hf⟩

end FusionFieldTheory
