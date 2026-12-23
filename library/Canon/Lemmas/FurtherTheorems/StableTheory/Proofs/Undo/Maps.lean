/-
Maps to a space which are onto on paths, and surgeries on two points.
-/
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Avoid
import Canon.Lemmas.FundamentalGroup.PathClassCancel
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Connected
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.LoopSteps

/-!
# Surgeries on two points and the maps to a space

A surgery on two points of a connected four-manifold over a space `K` is undone by one on a circle
if the map to `K` is onto on fundamental groups.  This file has the part of it that is about the
maps to `K`.

## Main definitions

* `FurtherTheorems.StableTheory.SurjectiveOnPaths`: maps which are onto on classes of paths.

## Main results

* `FurtherTheorems.StableTheory.IsPointStep.surjectiveOnPaths`: the surgery keeps this property.
-/

open Set Function Topology Metric
open HandleCalculus.Wall (ClosedFour CircleModel SphereModel IsExchange circleCore)
open Path.Homotopic.Quotient
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.StableTheory

variable {U X K : Type*} [TopologicalSpace U] [TopologicalSpace X] [TopologicalSpace K]

/-- Paths between images of points are images of paths, up to homotopy. -/
def SurjectiveOnPaths (f : C(X, K)) : Prop :=
  ∀ (x y : X) (p : Path (f x) (f y)), ∃ σ : Path x y, (σ.map f.continuous).Homotopic p

namespace SurjectiveOnPaths

/-- Composites. -/
theorem comp {f : C(X, K)} {i : C(U, X)} (hf : SurjectiveOnPaths f) (hi : SurjectiveOnPaths i) :
    SurjectiveOnPaths (f.comp i) := fun x y p => by
  obtain ⟨σ, hσ⟩ := hf (i x) (i y) p
  obtain ⟨τ, hτ⟩ := hi x y σ
  exact ⟨τ, (hτ.map f).trans hσ⟩

/-- The property is one of the homotopy class. -/
theorem of_homotopic {f g : C(X, K)} (hf : SurjectiveOnPaths f) (h : f.Homotopic g) :
    SurjectiveOnPaths g := fun x y p => by
  obtain ⟨H⟩ := h
  obtain ⟨σ, hσ⟩ := hf x y (((H.evalAt x).trans p).trans (H.evalAt y).symm)
  have h1 := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt H σ)
  refine ⟨σ, Path.Homotopic.Quotient.exact ?_⟩
  rw [mk_trans, mk_trans, Path.Homotopic.Quotient.eq.2 hσ] at h1
  simp only [mk_trans, mk_symm, trans_assoc, symm_trans, trans_refl] at h1
  rw [← symm_trans_trans (mk (H.evalAt x)) (mk p), h1, symm_trans_trans]

/-- It is enough to consider the loops at one point. -/
theorem of_loops [PathConnectedSpace X] {f : C(X, K)} {x₀ : X}
    (h : ∀ p : Path (f x₀) (f x₀), ∃ σ : Path x₀ x₀, (σ.map f.continuous).Homotopic p) :
    SurjectiveOnPaths f := fun x y p => by
  let α := PathConnectedSpace.somePath x₀ x
  let β := PathConnectedSpace.somePath x₀ y
  obtain ⟨σ, hσ⟩ := h (((α.map f.continuous).trans p).trans (β.map f.continuous).symm)
  refine ⟨(α.symm.trans σ).trans β, Path.Homotopic.Quotient.exact ?_⟩
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm, mk_trans, mk_trans,
    Path.Homotopic.Quotient.eq.2 hσ]
  simp only [mk_trans, mk_symm, trans_assoc, symm_trans, trans_refl, symm_trans_trans]

/-- Maps of path connected spaces which are onto on fundamental groups. -/
theorem of_surjective [PathConnectedSpace X] {f : C(X, K)} {x : X}
    (h : Surjective (FundamentalGroup.map f x)) : SurjectiveOnPaths f :=
  of_loops fun p => by
    obtain ⟨g, hg⟩ := h (FundamentalGroup.fromPath (mk p))
    induction g using Quotient.inductionOn with
    | _ σ => exact ⟨σ, Quotient.exact hg⟩

/-- The second factor of a composite. -/
theorem of_comp [PathConnectedSpace X] [Nonempty U] {f : C(X, K)} {i : C(U, X)}
    (h : SurjectiveOnPaths (f.comp i)) : SurjectiveOnPaths f := by
  obtain ⟨u⟩ := ‹Nonempty U›
  refine of_loops (x₀ := i u) fun p => ?_
  obtain ⟨σ, hσ⟩ := h u u p
  exact ⟨σ.map i.continuous, hσ⟩

end SurjectiveOnPaths

variable {A B : FourOver K} {Z M : ClosedFour}

/-- Maps which are homotopic off a set, on its complement. -/
theorem AgreeOff.homotopic {h : A.space.carrier → B.space.carrier} {S : Set A.space.carrier}
    (hm : AgreeOff A B h S) {k : C(↥Sᶜ, B.space.carrier)} (hk : ∀ z, k z = h z) :
    (A.map.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Sᶜ, A.space.carrier))).Homotopic
      (B.map.comp k) := by
  obtain ⟨H, hH, h0, h1⟩ := hm
  exact ⟨⟨⟨fun p => H (p.1, p.2), hH.comp_continuous (by fun_prop) fun p => p.2.2⟩,
    fun z => h0 _ z.2, fun z => (h1 _ z.2).trans (congrArg B.map (hk z).symm)⟩⟩

/-- Tubes are open embeddings. -/
theorem isOpenEmbedding_tube {p q : ℕ} {T : TubeModel p q → Z.carrier}
    (hT : IsLocalDiffeomorph ((𝓡 p).prod (𝓡 (q + 1))) (𝓡∂ 4) ∞ T) (hTi : Injective T) :
    IsOpenEmbedding T :=
  .of_continuous_injective_isOpenMap hT.contMDiff.continuous hTi hT.isOpenMap

/-- Paths are pushed off two points of a connected four-manifold. -/
theorem surjectiveOnPaths_compl_core [ConnectedSpace Z.carrier] {T : TubeModel 0 3 → Z.carrier}
    (hT : IsOpenEmbedding T) : PathConnectedSpace ↥(core T)ᶜ ∧
      SurjectiveOnPaths (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(core T)ᶜ, Z.carrier)) := by
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 4) Z.carrier
  have : DiscreteTopology (sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) :=
    ChartedSpace.discreteTopology (EuclideanSpace ℝ (Fin 0)) _
  have : Finite (sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) := finite_of_compact_of_discrete
  have hf : (core T).Finite := by
    rw [core, show {x : TubeModel 0 3 | x.2 = 0} = univ ×ˢ {0} by ext; simp]
    exact (finite_univ.prod (finite_singleton 0)).image T
  have hu : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1,
      IsOpenEmbedding (Prod.mk u : EuclideanSpace ℝ (Fin (3 + 1)) → TubeModel 0 3) := fun u =>
    ⟨isEmbedding_prodMkRight u, by
      rw [show range (Prod.mk u : EuclideanSpace ℝ (Fin (3 + 1)) → TubeModel 0 3) = {u} ×ˢ univ by
        ext ⟨v, w⟩; simp [eq_comm]]
      exact (isOpen_discrete _).prod isOpen_univ⟩
  obtain ⟨hc, hs⟩ := DiscEmbedding.isPathConnected_and_bijective_map_compl_finite
    (E := EuclideanSpace ℝ (Fin (3 + 1))) (by simp) hf fun p ⟨⟨u, v⟩, _, hp⟩ =>
      ⟨fun v => T (u, v), hT.comp (hu u), v, hp⟩
  have := isPathConnected_iff_pathConnectedSpace.1 hc
  exact ⟨this, .of_surjective (hs (Classical.arbitrary _)).2⟩

/-- **Surgeries on two points keep maps onto** on paths. -/
theorem IsPointStep.surjectiveOnPaths [ConnectedSpace A.space.carrier] (hs : IsPointStep A B)
    (hA : SurjectiveOnPaths A.map) : SurjectiveOnPaths B.map := by
  have := hs.connectedSpace
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 4) B.space.carrier
  obtain ⟨T, F, h, e, hm⟩ := hs
  obtain ⟨_, hi⟩ := surjectiveOnPaths_compl_core
    (isOpenEmbedding_tube e.isLocalDiffeomorph_source e.injective_source)
  let k : C(↥(core T)ᶜ, B.space.carrier) := ⟨fun z => h z, continuous_iff_continuousAt.2 fun z =>
    (e.isLocalDiffeomorphAt z z.2).contMDiffAt.continuousAt.comp continuousAt_subtype_val⟩
  exact .of_comp ((hA.comp hi).of_homotopic (hm.homotopic (k := k) fun _ => rfl))

/-- Paths which are constant at their ends. -/
theorem trans_homotopic_refl {k x₀ x₁ x₂ x₃ : K} {α : Path x₀ x₁} {β : Path x₁ x₂}
    {γ : Path x₂ x₃} (hα : ∀ t, α t = k) (hγ : ∀ t, γ t = k) (h₀ : x₀ = k) (h₁ : x₁ = k)
    (h₂ : x₂ = k) (h₃ : x₃ = k) (hβ : β.Homotopic ((Path.refl k).cast h₁ h₂)) :
    ((α.trans β).trans γ).Homotopic ((Path.refl k).cast h₀ h₃) := by
  subst h₀ h₁ h₂ h₃
  obtain rfl : α = Path.refl _ := Path.ext (funext hα)
  obtain rfl : γ = Path.refl _ := Path.ext (funext hγ)
  exact (Path.Homotopic.trans_refl _).trans ((Path.Homotopic.refl_trans _).trans hβ)

/-- **Maps made constant near the surgered points**: of two four-manifolds over `K` which differ by
a surgery on two points, the maps to `K` are homotopic to ones which correspond to one another and
are constant on the cores, and some path between the two points is null in `K`. -/
theorem exists_maps_const [ConnectedSpace A.space.carrier] {T : TubeModel 0 3 → A.space.carrier}
    {F : TubeModel 3 0 → B.space.carrier} {h : A.space.carrier → B.space.carrier}
    (e : IsTubeExchange 0 3 A.space B.space T F h) (hm : AgreeOff A B h (core T))
    (hA : SurjectiveOnPaths A.map) (a : sphere (0 : EuclideanSpace ℝ (Fin (0 + 1))) 1) :
    ∃ (φ : C(B.space.carrier, K)) (ψ : C(A.space.carrier, K)) (k : K)
      (σ : Path (T (-a, 0)) (T (a, 0))) (h₀ : ψ (T (-a, 0)) = k) (h₁ : ψ (T (a, 0)) = k),
      B.map.Homotopic φ ∧ (∀ z ∉ core T, ψ z = φ (h z)) ∧ (∀ y ∈ core F, φ y = k) ∧
        (σ.map ψ.continuous).Homotopic ((Path.refl k).cast h₀ h₁) := by
  have hT := isOpenEmbedding_tube e.isLocalDiffeomorph_source e.injective_source
  have hF := isOpenEmbedding_tube e.isLocalDiffeomorph_target e.injective_target
  obtain ⟨_, hi⟩ := surjectiveOnPaths_compl_core hT
  let j : C(↥(core T)ᶜ, B.space.carrier) := ⟨fun z => h z, continuous_iff_continuousAt.2 fun z =>
    (e.isLocalDiffeomorphAt z z.2).contMDiffAt.continuousAt.comp continuousAt_subtype_val⟩
  have hj := hm.homotopic (k := j) fun _ => rfl
  -- the map is null on the new sphere, which bounds a ball about a surgered point
  let k := A.map (T (a, 0))
  have hv : ∀ v : sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1, T (a, v) ∉ core T := fun v hc =>
    ne_zero_of_mem_unit_sphere v ((mem_core_iff e.injective_source).1 hc)
  let s : C(sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1, ↥(core T)ᶜ) :=
    ⟨fun v => ⟨T (a, v), hv v⟩, (hT.continuous.comp (by fun_prop)).subtype_mk _⟩
  have h₁ : (B.map.comp ⟨fun v => F (v, 0), hF.continuous.comp (by fun_prop)⟩).Homotopic
      (.const _ k) := by
    refine ContinuousMap.Homotopic.trans (g := (B.map.comp j).comp s) ⟨⟨⟨fun p =>
      B.map (F (p.2, (p.1 : ℝ) • (a : EuclideanSpace ℝ (Fin (0 + 1))))),
      B.map.continuous.comp (hF.continuous.comp (by fun_prop))⟩, fun v => by simp, fun v => ?_⟩⟩
      ((hj.symm.comp (.refl s)).trans ⟨⟨⟨fun p =>
        A.map (T (a, (1 - p.1 : ℝ) • (p.2 : EuclideanSpace ℝ (Fin (3 + 1))))),
        A.map.continuous.comp (hT.continuous.comp (by fun_prop))⟩, fun v => ?_, fun v => ?_⟩⟩)
    · show B.map (F (v, (1 : ℝ) • (a : EuclideanSpace ℝ (Fin (0 + 1))))) = B.map (h (T (a, v)))
      rw [← e.map_tube a v 1 one_pos, one_smul]
    · show A.map (T (a, (1 - 0 : ℝ) • (v : EuclideanSpace ℝ (Fin (3 + 1))))) = A.map (T (a, v))
      rw [sub_zero, one_smul]
    · show A.map (T (a, (1 - 1 : ℝ) • (v : EuclideanSpace ℝ (Fin (3 + 1))))) = A.map (T (a, 0))
      rw [sub_self, zero_smul]
  obtain ⟨φ, hφ, hφk⟩ := exists_homotopic_const_near (T := fun p : EuclideanSpace ℝ (Fin (0 + 1)) ×
    sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1 => F (p.2, p.1))
    (hF.comp (Homeomorph.prodComm _ _).isOpenEmbedding) B.map h₁
  -- the map of the first manifold which corresponds to it
  classical
  let ψ : A.space.carrier → K := fun z => if z ∈ core T then k else φ (h z)
  have hψ : ∀ z ∉ core T, ψ z = φ (h z) := fun z hz => if_neg hz
  have hψT : ∀ q : TubeModel 0 3, ‖q.2‖ ≤ 1 → ψ (T q) = k := fun ⟨u, w⟩ hw => by
    by_cases h0 : w = 0
    · exact if_pos ⟨_, h0, rfl⟩
    · have hw' := norm_pos_iff.2 h0
      have h2 := e.map_tube u ⟨‖w‖⁻¹ • w, by simp [norm_smul, hw'.ne']⟩ ‖w‖ hw'
      rw [smul_smul, mul_inv_cancel₀ hw'.ne', one_smul] at h2
      rw [hψ _ fun hc => h0 ((mem_core_iff e.injective_source).1 hc), h2]
      exact hφk (_, _) (by simpa [norm_smul] using hw)
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun z => by
    by_cases hz : z ∈ core T
    · obtain ⟨q, hq, rfl⟩ := hz
      have ho : T '' {q | ‖q.2‖ < 1} ∈ 𝓝 (T q) :=
        (hT.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)).mem_nhds
          ⟨q, by simp [show q.2 = 0 from hq], rfl⟩
      exact continuousAt_const.congr (Filter.eventually_of_mem ho fun _ ⟨q', hq', hy'⟩ =>
        hy' ▸ (hψT q' (le_of_lt hq')).symm)
    · exact (φ.continuous.continuousAt.comp (e.isLocalDiffeomorphAt z hz).contMDiffAt.continuousAt
        ).congr (Filter.eventually_of_mem ((isClosed_core hT.continuous).isOpen_compl.mem_nhds hz)
          fun w hw => (hψ w hw).symm)
  have hs := (hA.comp hi).of_homotopic (hj.trans (hφ.comp (.refl j)))
  rw [show φ.comp j = (⟨ψ, hψc⟩ : C(A.space.carrier, K)).comp ⟨Subtype.val, continuous_subtype_val⟩
    from ContinuousMap.ext fun z => (hψ z z.2).symm] at hs
  -- a path between the two points which is null
  let v₀ : EuclideanSpace ℝ (Fin (3 + 1)) := EuclideanSpace.single 0 1
  have hv₀ : ‖v₀‖ = 1 := by simp [v₀]
  have hp : ∀ u, T (u, v₀) ∉ core T := fun u hc =>
    norm_ne_zero_iff.1 (hv₀.trans_ne one_ne_zero) ((mem_core_iff e.injective_source).1 hc)
  have hk : ∀ u, ψ (T (u, v₀)) = k := fun u => hψT _ hv₀.le
  obtain ⟨τ, hτ⟩ := hs ⟨_, hp (-a)⟩ ⟨_, hp a⟩ ((Path.refl k).cast (hk _) (hk _))
  let r : ∀ u, Path (T (u, 0)) (T (u, v₀)) := fun u =>
    { toFun := fun t => T (u, (t : ℝ) • v₀)
      continuous_toFun := hT.continuous.comp (by fun_prop)
      source' := by simp
      target' := by simp }
  have hr : ∀ u t, ψ (r u t) = k := fun u t => hψT _ (by
    show ‖(t : ℝ) • v₀‖ ≤ 1
    rw [norm_smul, hv₀, mul_one, Real.norm_of_nonneg t.2.1]
    exact t.2.2)
  refine ⟨φ, ⟨ψ, hψc⟩, k, ((r (-a)).trans (τ.map continuous_subtype_val)).trans (r a).symm,
    hψT _ (by simp), hψT _ (by simp), hφ, hψ, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact hφk (q.2, q.1) (by simp [show q.2 = 0 from hq])
  · rw [Path.map_trans, Path.map_trans]
    exact trans_homotopic_refl (hr _) (fun t => hr a _) _ _ _ _ hτ

/-- **The maps after the surgery on a circle**: if a surgery on a circle which is null in `K` undoes
one on two points outside a ball, it is a surgery over `K`. -/
theorem sameOnLoops_of_undo [ConnectedSpace A.space.carrier]
    {T : TubeModel 0 3 → A.space.carrier} {F : TubeModel 3 0 → B.space.carrier}
    {h : A.space.carrier → B.space.carrier} (e : IsTubeExchange 0 3 A.space B.space T F h)
    (hm : AgreeOff A B h (core T)) {T' : CircleModel → B.space.carrier}
    {F' : SphereModel → A.space.carrier} {h' : B.space.carrier → A.space.carrier}
    (e' : IsExchange B.space A.space T' F' h')
    (hn : (B.map.comp e'.circleTube.coreMap).Nullhomotopic)
    {i : EuclideanSpace ℝ (Fin 4) → A.space.carrier} (hi : IsOpenEmbedding i) {r : ℝ} (hr : 0 ≤ r)
    (hT : core T ⊆ i '' closedBall 0 r)
    (hh : ∀ z ∉ i '' closedBall 0 r, h z ∉ circleCore T' ∧ h' (h z) = z) :
    SameOnLoops B.map A.map h' (circleCore T') := by
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 4) A.space.carrier
  obtain ⟨g, hg⟩ := exists_sameOnLoops e' hn
  intro γ δ hγ hδ
  obtain ⟨δ', hδ', hoff⟩ := exists_homotopic_off_ball
    (Module.one_lt_rank_of_one_lt_finrank (by simp)) hi hr δ
  let γ' : C(Circle, B.space.carrier) := ⟨fun θ => h (δ' θ), continuous_iff_continuousAt.2 fun θ =>
    (e.isLocalDiffeomorphAt _ fun hc => hoff θ (hT hc)).contMDiffAt.continuousAt.comp
      δ'.continuous.continuousAt⟩
  have h₁ := hg γ' δ' (fun θ => (hh _ (hoff θ)).1) fun θ => (hh _ (hoff θ)).2.symm
  have h₂ := hm.sameOnLoops δ' γ' (fun θ hc => hoff θ (hT hc)) fun θ => rfl
  exact ((hg γ δ hγ hδ).trans ((ContinuousMap.Homotopic.refl g).comp hδ')).trans
    (h₁.symm.trans (h₂.symm.trans ((ContinuousMap.Homotopic.refl A.map).comp hδ'.symm)))

end FurtherTheorems.StableTheory

end
