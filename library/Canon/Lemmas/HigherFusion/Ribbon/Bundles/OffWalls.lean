import Canon.Lemmas.HigherFusion.Ribbon.Bundles.FoldCharts
import Canon.Lemmas.Topology.Conical.Folds.Basic
import Canon.Lemmas.Topology.ProperSheets

/-!
# Link maps are finite coverings off the walls

Off the walls the derivative of a link map of manifolds with walls is invertible, and the map is
proper.  So every point has a neighbourhood over which there are finitely many sheets.

## Main results

* `HigherFusion.WalledFamily.IsLinkMap.exists_local_inverse`
* `HigherFusion.WalledFamily.IsLinkMap.isEvenAt`
-/

open Set Filter Topology Topology.Fold
open scoped ContDiff

noncomputable section

namespace HigherFusion.WalledFamily

variable {Q : ParameterSpace} {W W' : WalledFamily Q} {q : Q.Point} {x : Fin W.dim → ℝ}
  {b : Fin W'.dim → ℝ} {f : Q.Points W.dim → Fin W'.dim → ℝ} {m' : Set ℝ × Set ℝ}
  {φ' : (Fin W'.dim → ℝ) × Q.Vec → Fin 3 → ℝ} {κ' : (Fin 3 → ℝ) × Q.Vec → Fin W'.dim → ℝ}

/-- **Off the walls a link map is a local diffeomorphism.** -/
theorem IsLinkMap.exists_local_inverse [FiniteDimensional ℝ Q.Vec] (hf : W.IsLinkMap W' id {q} f)
    (hW : W.IsManifold {q}) (hW' : W'.wall ⊆ W'.space) (hfs : Q.IsSmoothOn f W.space)
    (hx : (x, q) ∈ W.space) (hxb : f (x, q) = b) (hb : (b, q) ∉ W'.wall)
    (h' : (W'.withFrame 0).IsChartAt {q} (b, q) m' φ' κ') :
    ∃ s : (Fin 3 → ℝ) → Fin W.dim → ℝ, (∀ᶠ a in 𝓝 (φ' (b, Q.vec q)), ContDiffAt ℝ ∞ s a ∧
      (s a, q) ∈ W.space ∧ f (s a, q) = κ' (a, Q.vec q)) ∧
        ∀ᶠ y in 𝓝 x, (y, q) ∈ W.space → s (φ' (f (y, q), Q.vec q)) = y := by
  subst hxb
  obtain ⟨m, φ, κ, h⟩ := hW.exists_isChartAt _ hx
  obtain ⟨g, hg, hfg⟩ := hfs _ hx
  have hxw : (x, q) ∉ W.wall := fun hxw => hb (hf.mapsTo_wall _ hxw rfl)
  have hF := eventually_contDiffAt_inCharts h h' hx hg (hfg.self_of_nhdsWithin hx)
  have hs : Function.Surjective fun a =>
      fderiv ℝ (inCharts κ φ' g) (φ (Q.toVec (x, q)), Q.vec q) (a, 0) := fun u => by
    obtain ⟨a, -, ha⟩ := hf.exists_fderiv_eq (u := u) (mem_singleton q) h h' hW.subset hW' hx
      hg.self_of_nhds (hfg.mono fun y hy _ => hy) fun h => (hb h).elim
    exact ⟨a, ha⟩
  have hm : ∀ᶠ v in 𝓝 (φ (Q.toVec (x, q)), Q.vec q), v.1 2 ∈ m.1 ∧ v.1 2 ∉ m.2 := by
    have h1 : Continuous fun v : (Fin 3 → ℝ) × Q.Vec => v.1 2 := by fun_prop
    exact h1.continuousAt.eventually (FramedFamily.eventually_mem_wallModels h.mem_wallModels
      (h.mem_space.self_of_nhds.1 hx).2.1 fun h2 => hxw (h.mem_wall.self_of_nhds.2 ⟨hx, h2⟩))
  obtain ⟨κ₁, h₁⟩ := h.exists_comp (m' := (univ, ∅)) (.inl rfl) hF
    ⟨LinearMap.injective_iff_surjective (f := (fderiv ℝ (inCharts κ φ' g)
      (φ (Q.toVec (x, q)), Q.vec q)).toLinearMap ∘ₗ .inl ℝ (Fin 3 → ℝ) Q.Vec) |>.2 hs, hs⟩
        (hm.mono fun v hv => ⟨iff_of_true trivial hv.1, iff_of_false id hv.2⟩)
  have hφ : ∀ᶠ z in 𝓝 (x, q), z ∈ W.space →
      inCharts κ φ' g (φ (Q.toVec z), Q.vec z.2) = φ' (Q.toVec (f z, z.2)) := by
    filter_upwards [h.mem_space, eventually_nhdsWithin_iff.1 hfg] with z h2 h3 hz
    rw [inCharts, (h2.1 hz).2.2, h3 hz]
    rfl
  have h0 : inCharts κ φ' g (φ (Q.toVec (x, q)), Q.vec q) = φ' (f (x, q), Q.vec q) :=
    hφ.self_of_nhds hx
  have hv : Tendsto (fun a : Fin 3 → ℝ => (a, Q.vec q)) (𝓝 (φ' (f (x, q), Q.vec q)))
      (𝓝 (inCharts κ φ' g (φ (Q.toVec (x, q)), Q.vec q), Q.vec q)) := by
    rw [h0]
    exact (Continuous.prodMk_left (Q.vec q)).tendsto _
  have hκ₁ : Tendsto (fun a => (κ₁ (a, Q.vec q), q)) (𝓝 (φ' (f (x, q), Q.vec q))) (𝓝 (x, q)) := by
    have h2 := h₁.contDiffAt_symm.self_of_nhds.continuousAt.tendsto
    rw [(h₁.mem_space.self_of_nhds.1 hx).2.2] at h2
    exact (h2.comp hv).prodMk_nhds tendsto_const_nhds
  refine ⟨fun a => κ₁ (a, Q.vec q), ?_, ?_⟩
  · have hfw : Tendsto (fun z => (f z, z.2)) (𝓝[W.space] (x, q)) (𝓝 (f (x, q), q)) :=
      (hfs.continuousOn _ hx).tendsto.prodMk_nhds continuous_snd.continuousWithinAt
    filter_upwards [hv.eventually h₁.contDiffAt_symm, hv.eventually h₁.left_inv,
      hκ₁.eventually h₁.mem_space, hκ₁.eventually hφ,
      hκ₁.eventually (eventually_nhdsWithin_iff.1 (hfw.eventually h'.mem_space))]
      with a h2 h3 h4 h5 h6
    have h7 : (κ₁ (a, Q.vec q), q) ∈ W.space :=
      h4.2 ⟨rfl, trivial, congrArg (fun a => κ₁ (a, Q.vec q)) h3⟩
    refine ⟨ContDiffAt.comp a (g := κ₁) h2 (contDiffAt_id.prodMk contDiffAt_const), h7, ?_⟩
    have h8 := ((h6 h7).1 (hf.mapsTo _ h7 rfl)).2.2
    exact h8.symm.trans (congrArg (fun a => κ' (a, Q.vec q)) ((h5 h7).symm.trans h3))
  · filter_upwards [(Continuous.prodMk_left q).continuousAt.eventually h₁.mem_space,
      (Continuous.prodMk_left q).continuousAt.eventually hφ] with y h2 h3 hy
    exact (congrArg (fun a => κ₁ (a, Q.vec q)) (h3 hy).symm).trans (h2.1 hy).2.2

/-- **Off the walls link maps are finite coverings.** -/
theorem IsLinkMap.isEvenAt [FiniteDimensional ℝ Q.Vec] (hf : W.IsLinkMap W' id {q} f)
    (hW : W.IsManifold {q}) (hW' : W'.IsManifold {q}) (hfs : Q.IsSmoothOn f W.space)
    (hb : (b, q) ∈ W'.space \ W'.wall) :
    IsEvenAt 3 {y | (y, q) ∈ W'.space} {y | (y, q) ∈ W.space} (fun y => f (y, q)) b := by
  obtain ⟨m', φ', κ', h'⟩ := hW'.exists_isChartAt _ hb.1
  let a₀ : Fin 3 → ℝ := φ' (b, Q.vec q)
  let c : (Fin 3 → ℝ) → Fin W'.dim → ℝ := fun a => κ' (a, Q.vec q)
  have hc0 : c a₀ = b := (h'.mem_space.self_of_nhds.1 hb.1).2.2
  have hv : Tendsto (fun a : Fin 3 → ℝ => (a, Q.vec q)) (𝓝 a₀) (𝓝 (a₀, Q.vec q)) :=
    (Continuous.prodMk_left (Q.vec q)).tendsto _
  have hcs : ∀ᶠ a in 𝓝 a₀, ContDiffAt ℝ ∞ c a := by
    filter_upwards [hv.eventually h'.contDiffAt_symm] with a ha
    exact ContDiffAt.comp a (g := κ') ha (contDiffAt_id.prodMk contDiffAt_const)
  have hφc : ∀ᶠ a in 𝓝 a₀, φ' (c a, Q.vec q) = a := hv.eventually h'.left_inv
  have hct : Tendsto c (𝓝 a₀) (𝓝 b) := by
    have h1 := hcs.self_of_nhds.continuousAt.tendsto
    rwa [hc0] at h1
  have hm : ∀ᶠ a in 𝓝 a₀, a 2 ∈ m'.1 :=
    ((continuous_apply 2).continuousAt.eventually (FramedFamily.eventually_mem_wallModels
      h'.mem_wallModels (h'.mem_space.self_of_nhds.1 hb.1).2.1 fun h2 =>
        hb.2 (h'.mem_wall.self_of_nhds.2 ⟨hb.1, h2⟩))).mono fun a ha => ha.1
  have hcX : ∀ᶠ a in 𝓝 a₀, (c a, q) ∈ W'.space := by
    filter_upwards [(hct.prodMk_nhds tendsto_const_nhds).eventually h'.mem_space, hφc, hm]
      with a h1 h2 h3
    exact h1.2 ⟨rfl, h2.symm ▸ h3, congrArg c h2⟩
  choose! s hs hs' using fun x (hx : (x, q) ∈ W.space ∧ f (x, q) = b) =>
    hf.exists_local_inverse hW hW'.subset hfs hx.1 hx.2 hb.2 h'
  obtain ⟨K, ⟨hK, hKc⟩, hKX⟩ := (compact_basis_nhds a₀).mem_iff.1 (hcs.and hcX)
  have hKU : IsCompact {y ∈ {y | (y, q) ∈ W.space} | f (y, q) ∈ c '' K} := by
    have h1 := hf.proper ((fun a => (c a, q)) '' K) (by
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨(hKX ha).2, rfl⟩) (hKc.image_of_continuousOn fun a ha =>
        ((hKX ha).1.continuousAt.prodMk continuousAt_const).continuousWithinAt)
    convert h1.image continuous_fst
    ext y
    constructor
    · rintro ⟨hy, a, ha, hya⟩
      exact ⟨(y, q), ⟨hy, rfl, a, ha, Prod.ext hya rfl⟩, rfl⟩
    · rintro ⟨⟨y, _⟩, ⟨hy, rfl, a, ha, hya⟩, rfl⟩
      exact ⟨hy, a, ha, congrArg Prod.fst hya⟩
  have hp : ContinuousOn (fun y => f (y, q)) {y | (y, q) ∈ W.space} :=
    hfs.continuousOn.comp (Continuous.prodMk_left q).continuousOn fun y hy => hy
  obtain ⟨hF, hcov⟩ := finite_and_eventually_exists_sheet (r := fun y => φ' (y, Q.vec q)) hp
    hcs.self_of_nhds.continuousAt hφc hK hKU fun x hx hxa =>
      eventually_nhdsWithin_iff.2 (hs' x ⟨hx, hxa.trans hc0⟩)
  rw [hc0] at hF hcov
  have hinj : ∀ᶠ a in 𝓝 a₀, ∀ x ∈ {x ∈ {y | (y, q) ∈ W.space} | f (x, q) = b},
      ∀ x' ∈ {x ∈ {y | (y, q) ∈ W.space} | f (x, q) = b}, s x a = s x' a → x = x' := by
    have hsx : ∀ x ∈ {x ∈ {y | (y, q) ∈ W.space} | f (x, q) = b}, Tendsto (s x) (𝓝 a₀) (𝓝 x) :=
      fun x hx => by
        have h1 := (hs x hx).self_of_nhds.1.continuousAt.tendsto
        have h2 := (hs' x hx).self_of_nhds hx.1
        rw [hx.2] at h2
        rwa [h2] at h1
    refine (eventually_all_finite hF).2 fun x hx => (eventually_all_finite hF).2 fun x' hx' => ?_
    by_cases hxx : x = x'
    · exact .of_forall fun _ _ => hxx
    · filter_upwards [((hsx x hx).prodMk_nhds (hsx x' hx')).eventually
        (isClosed_diagonal.isOpen_compl.mem_nhds hxx)] with a ha h1
      exact (ha h1).elim
  obtain ⟨N, hN, hNo, hbN⟩ := eventually_nhds_iff.1
    (((Continuous.prodMk_left q).continuousAt.eventually h'.mem_space).and
      ((Continuous.prodMk_left (Q.vec q)).continuousAt.eventually h'.contDiffAt))
  have hφN : ∀ y ∈ N, ContDiffAt ℝ ∞
      (fun y => (WithLp.toLp 2 (φ' (y, Q.vec q)) : EuclideanSpace ℝ (Fin 3))) y := fun y hy =>
    PiLp.contDiff_toLp.contDiffAt.comp y (ContDiffAt.comp y (g := φ') (f := fun y => (y, Q.vec q))
      (hN y hy).2 (contDiffAt_id.prodMk contDiffAt_const))
  let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 a₀
  have hl : Tendsto (fun z : EuclideanSpace ℝ (Fin 3) => z.ofLp) (𝓝 e₀) (𝓝 a₀) :=
    (PiLp.continuous_ofLp 2 _).tendsto' _ _ rfl
  obtain ⟨r, hr, hall⟩ := Metric.eventually_nhds_iff_ball.1 (hl.eventually (hcs.and (hφc.and
    ((hct.eventually (hNo.mem_nhds hbN)).and (hcX.and
      (((eventually_all_finite hF).2 hs).and (hcov.and hinj)))))))
  let θ := OpenPartialHomeomorph.univBall e₀ r
  have hθ : ∀ z, θ z ∈ Metric.ball e₀ r := fun z => by
    rw [← OpenPartialHomeomorph.univBall_target _ hr]
    exact θ.map_source (by simp [θ])
  have hθc : ContDiff ℝ ∞ fun z => (θ z).ofLp :=
    PiLp.contDiff_ofLp.comp OpenPartialHomeomorph.contDiff_univBall
  have hθl : ∀ z, θ.symm (θ z) = z := fun z => θ.left_inv (by simp [θ])
  have hθr : ∀ z ∈ Metric.ball e₀ r,
      θ (θ.symm z) = z := fun z hz => θ.right_inv (by
    rwa [OpenPartialHomeomorph.univBall_target _ hr])
  have := hF.to_subtype
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin
    {x | x ∈ {y | (y, q) ∈ W.space} ∧ f (x, q) = b}
  refine ⟨fun z => c (θ z).ofLp, fun y => θ.symm (WithLp.toLp 2 (φ' (y, Q.vec q))), k,
    fun j z => s (e.symm j) (θ z).ofLp, ?_, ?_, fun z => ?_, ?_, ⟨0, ?_⟩, fun j => ?_,
      fun z i j h => ?_, fun y z => ?_⟩
  · exact contDiff_iff_contDiffAt.2 fun z => ContDiffAt.comp z (g := c) (f := fun z => (θ z).ofLp)
      (hall _ (hθ z)).1 hθc.contDiffAt
  · rintro _ ⟨z, rfl⟩
    obtain ⟨-, h1, h2, -⟩ := hall _ (hθ z)
    have h3 : ContDiffAt ℝ ∞ θ.symm (WithLp.toLp 2 (φ' (c (θ z).ofLp, Q.vec q))) := by
      rw [h1]
      exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt
        (Metric.isOpen_ball.mem_nhds (hθ z))
    exact (ContDiffAt.comp (c (θ z).ofLp) (g := θ.symm) h3 (hφN _ h2)).contDiffWithinAt
  · change θ.symm (WithLp.toLp 2 (φ' (c (θ z).ofLp, Q.vec q))) = z
    rw [(hall _ (hθ z)).2.1]
    exact hθl z
  · refine ⟨_, ContinuousOn.isOpen_inter_preimage
      (fun y hy => (hφN y hy).continuousAt.continuousWithinAt) hNo
        (Metric.isOpen_ball (x := e₀) (ε := r)), ?_⟩
    ext y
    constructor
    · rintro ⟨hy, hyN, hyr⟩
      refine ⟨θ.symm (WithLp.toLp 2 (φ' (y, Q.vec q))), ?_⟩
      change c (θ (θ.symm (WithLp.toLp 2 (φ' (y, Q.vec q))))).ofLp = y
      rw [hθr _ hyr]
      exact ((hN y hyN).1.1 hy).2.2
    · rintro ⟨z, rfl⟩
      obtain ⟨-, h1, h2, h3, -⟩ := hall _ (hθ z)
      refine ⟨h3, h2, ?_⟩
      change WithLp.toLp 2 (φ' (c (θ z).ofLp, Q.vec q)) ∈ Metric.ball e₀ r
      rw [h1]
      exact hθ z
  · change c (θ 0).ofLp = b
    rw [OpenPartialHomeomorph.univBall_apply_zero]
    exact hc0
  · exact contDiff_iff_contDiffAt.2 fun z => ContDiffAt.comp z (g := s (e.symm j))
      (f := fun z => (θ z).ofLp) ((hall _ (hθ z)).2.2.2.2.1 _ (e.symm j).2).1 hθc.contDiffAt
  · exact e.symm.injective (Subtype.ext
      ((hall _ (hθ z)).2.2.2.2.2.2 _ (e.symm i).2 _ (e.symm j).2 h))
  · obtain ⟨-, -, -, -, h1, h2, -⟩ := hall _ (hθ z)
    constructor
    · rintro ⟨hy, hyz⟩
      obtain ⟨x, hx, hxb, hxy⟩ := h2 y hy hyz
      exact ⟨e ⟨x, hx, hxb⟩, by simpa using hxy⟩
    · rintro ⟨j, rfl⟩
      exact (h1 _ (e.symm j).2).2

end HigherFusion.WalledFamily

end
