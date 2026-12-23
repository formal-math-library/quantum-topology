/-
The paths of connected sums with moving parameters depend smoothly on the parameter.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.PairMap
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.SmoothPaths
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.JoinedPaths

/-!
# Paths of connected sums with moving parameters

Let connected sums with moving parameters be marked by one surface sewn to the torus, through the
inclusions of the two summands off the discs.  The paths on their symmetric products that are built
from one interpolation depend smoothly on the parameter: near the core of the product region they
are carried from one sum to the others, and off it they are the complex structures.

## Main results

* `FurtherProofs.FloerNaturality.map_mem_joinedCore_iff`: the core in the surface of the model.
* `FurtherProofs.FloerNaturality.dependsSmoothly_joinedPath`: the smooth dependence.
-/

open Set Metric Function Filter FloerAnalysis FloerAnalysis.Stab HeegaardFloer SymmetricProductSpace
open FloerAnalysis.PairBlend FurtherTheory.FloerNaturality FloerTheory.StageEdges
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]
  {z : OpenPartialHomeomorph S ℂ} {w : OpenPartialHomeomorph T ℂ} {d : ℕ}
  {V : Set (SymmetricProductSpace S d)} {c : BoundaryCoordinates S 1}
  {ψ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T}
  (hψw : ∀ ζ ∈ closedBall (0 : ℂ) 1, ψ (centredProj ((3 : ℝ) * ζ)) = w.symm ζ)
  (hVK : ∀ x : SymmetricProductSpace S d,
    (∃ a ∈ points x, a ∈ z.symm '' closedBall 0 1) → x ∈ V)

omit [RiemannSurface T] in
include hψw in
/-- Points off a disc of the torus are off a disc about the puncture. -/
theorem lt_norm_centredLift_symm {y : T} {r : ℝ} (hr : r ≤ 1)
    (hy : y ∉ w.symm '' closedBall 0 r) : 3 * r < ‖centredLift (ψ.symm y)‖ := by
  by_contra! hn
  have h1 : ‖centredLift (ψ.symm y) / 3‖ ≤ r := by
    rw [norm_div, show ‖(3 : ℂ)‖ = 3 by norm_num]
    linarith
  have h2 := hψw _ (mem_closedBall_zero_iff.2 (h1.trans hr))
  rw [Complex.ofReal_ofNat, mul_div_cancel₀ _ three_ne_zero, centredProj_centredLift,
    ψ.apply_symm_apply] at h2
  exact hy ⟨_, mem_closedBall_zero_iff.2 h1, h2.symm⟩

section One

variable {R : Type} [TopologicalSpace R] {e₁ : S → R} {e₂ : T → R} {h : ModelSurface c → R}
  (hold : ∀ x ∉ z.symm '' ball 0 1, h (oldMap c x) = e₁ x)
  (hnew : ∀ y, 3 / 4 < ‖centredLift y‖ → h (newMap c y) = e₂ (ψ y))

omit [RiemannSurface T] [Nonempty S] in
include hψw hold hnew in
/-- The image of a tuple of the model under the marking of a sum. -/
theorem map_appendPoint_of_marking {x : SymmetricProductSpace S d} {y : T}
    (hx : ∀ a ∈ points x, a ∉ z.symm '' ball 0 1) {r : ℝ} (hr : 1 / 4 ≤ r) (hr' : r ≤ 1)
    (hy : y ∉ w.symm '' closedBall 0 r) :
    SymmetricProductSpace.map h (appendPoint (SymmetricProductSpace.map (oldMap c) x,
      newMap c (ψ.symm y))) = appendPoint (SymmetricProductSpace.map e₁ x, e₂ y) := by
  obtain ⟨p, rfl⟩ := mk_surjective x
  rw [map_mk, map_mk, appendPoint_mk, appendPoint_mk, map_mk]
  refine congrArg SymmetricProductSpace.mk (funext fun i => ?_)
  refine Fin.cases ?_ (fun k => ?_) i
  · show h (newMap c (ψ.symm y)) = e₂ y
    rw [hnew _ (by linarith [lt_norm_centredLift_symm hψw hr' hy]), ψ.apply_symm_apply]
  · exact hold _ (hx _ (mem_points_mk.2 ⟨k, rfl⟩))

omit [RiemannSurface T] [Nonempty S] in
include hψw hVK hold hnew in
/-- The marking carries the core of the model to that of the sum. -/
theorem map_mem_joinedCore_iff (hh : Injective h)
    {q : SymmetricProductSpace (ModelSurface c) (d + 1)} :
    SymmetricProductSpace.map h q ∈ joinedCore w e₁ e₂ V ↔
      q ∈ joinedCore w (oldMap c) (newMap c ∘ ψ.symm) V := by
  have key : ∀ a ∈ Vᶜ ×ˢ (w.symm '' ball 0 (1 / 2))ᶜ, SymmetricProductSpace.map h (appendPoint
      (SymmetricProductSpace.map (oldMap c) a.1, newMap c (ψ.symm a.2))) =
        appendPoint (SymmetricProductSpace.map e₁ a.1, e₂ a.2) := fun a ha =>
    map_appendPoint_of_marking hψw hold hnew (fun b hb hn => ha.1 (hVK _
      ⟨b, hb, image_mono ball_subset_closedBall hn⟩)) le_rfl (by norm_num)
      fun hn => ha.2 (image_mono (closedBall_subset_ball (by norm_num)) hn)
  constructor
  · rintro ⟨a, ha, he⟩
    refine ⟨a, ha, ?_⟩
    have h1 := (key a ha).trans he
    obtain ⟨p, rfl⟩ := mk_surjective q
    obtain ⟨r, hr⟩ := mk_surjective (appendPoint
      (SymmetricProductSpace.map (oldMap c) a.1, newMap c (ψ.symm a.2)))
    rw [← hr, map_mk, map_mk, mk_eq_mk_iff] at h1
    obtain ⟨σ, hσ⟩ := h1
    refine hr.symm.trans ((mk_eq_mk_iff _ _).2 ⟨σ, funext fun i => hh (congrFun hσ i)⟩)
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, (key a ha).symm⟩

end One

section Family

variable [CompactSpace S] [CompactSpace T] {R : ℝ → Type} [∀ t, TopologicalSpace (R t)]
  [∀ t, ChartedSpace ℂ (R t)] [∀ t, RiemannSurface (R t)] [∀ t, Nonempty (R t)] {ε : ℝ → ℝ} {r : ℝ}
  {e₁ : ∀ t, OpenPartialHomeomorph S (R t)} {e₂ : ∀ t, OpenPartialHomeomorph T (R t)}
  {h : ∀ t, ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R t}
  {interp : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {J : ∀ t, EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace (R t) (d + 1))}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

include hψw hVK in
/-- **The paths of connected sums with moving parameters** depend smoothly on the parameter, off the
tuples with a repeated point. -/
theorem dependsSmoothly_joinedPath (hz : closedBall (0 : ℂ) 1 ⊆ z.target)
    (hw : closedBall (0 : ℂ) 1 ⊆ w.target) (hε : ∀ t, ε t ∈ Ioo (0 : ℝ) (1 / 4))
    (hr : 1 / 4 ≤ r) (hr' : r < 1 / 2) (hεr : ∀ t, Real.sqrt (ε t) ≤ r)
    (hp : ∀ t, IsPlumbing z w (ε t) (e₁ t) (e₂ t))
    (hJ : ∀ t, IsJoinedPath z w (ε t) interp (e₁ t) (e₂ t) (J t))
    (hi : ∀ r, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (interp r))
    (hi' : ∀ r ≤ 1 / 2, ∀ s ∈ Icc (0 : ℝ) 1,
      interp r s = complexStructure (SymmetricProductSpace S d)) (hV : IsOpen V)
    (hold : ∀ t, ∀ x ∉ z.symm '' ball 0 1, h t (oldMap c x) = e₁ t x)
    (hnew : ∀ t, ∀ y, 3 / 4 < ‖centredLift y‖ → h t (newMap c y) = e₂ t (ψ y))
    (hh : IsSurfaceFamily univ h) (hJ0 : IsAlmostComplexPath 𝓘(ℝ, Fin (d + 1) → ℂ) (J 0)) :
    DependsSmoothly (E := Fin (d + 1) → ℂ) (E' := fun _ : ℝ × ℝ => Fin (d + 1) → ℂ)
      (Y := fun p => SymmetricProductSpace (R p.1) (d + 1))
      (fun p => SymmetricProductSpace.map (h p.1)) (fun p => J p.1 p.2) (univ ×ˢ Icc (0 : ℝ) 1)
      (repeatedTuples (ModelSurface c) (d + 1))ᶜ := by
  refine .of_forall (fun p _ q hq => ((isLocalDiffeomorphAt_map (h p.1)
    hq).mfderivToContinuousLinearEquiv (by simp)).injective) fun q hq => ?_
  set C := joinedCore w (oldMap c) (newMap c ∘ ψ.symm) V with hC
  have hcore : ∀ t (q : SymmetricProductSpace (ModelSurface c) (d + 1)),
      SymmetricProductSpace.map (h t) q ∈ joinedCore w (e₁ t) (e₂ t) V ↔ q ∈ C := fun t q =>
    map_mem_joinedCore_iff hψw hVK (hold t) (hnew t) (h t).injective
  have hCc : IsClosed C := by
    have h1 := (isClosed_joinedCore hw (hε 0) (hp 0) hVK hV).preimage (continuousOn_univ.1
      ((continuousOn_map isOpen_univ (h 0).continuous.continuousOn).mono fun _ _ _ _ => mem_univ _))
    rwa [show SymmetricProductSpace.map (h 0) ⁻¹' joinedCore w (e₁ 0) (e₂ 0) V = C from
      Set.ext (hcore 0)] at h1
  by_cases hqC : q ∈ C
  swap
  · refine ⟨Cᶜ, hCc.isOpen_compl.mem_nhds hqC, ?_⟩
    have h1 := (hh.dependsSmoothly_map (d + 1)).comp_param (φ := fun p : ℝ × ℝ => p.1)
      (T' := univ ×ˢ Icc (0 : ℝ) 1) contDiff_fst fun _ _ => mem_univ _
    refine (h1.mono subset_rfl inter_subset_left).congr (fun _ _ _ _ => EventuallyEq.rfl)
      fun p hp' q hq v => ?_
    exact joinedPath_apply_of_notMem hz hw (hε p.1) (hp p.1) (hJ p.1) hi hi' hp'.2
      (fun hn => hq.2 ((hcore p.1 q).1 hn)) v
  · -- near the core the structures are carried from the first sum
    set u₀ : Set (SymmetricProductSpace (R 0) (d + 1)) := appendPoint ''
      ({b : SymmetricProductSpace (R 0) d | ∀ a ∈ points b, a ∈ e₁ 0 '' (z.symm '' closedBall 0 1)ᶜ}
        ×ˢ (e₂ 0 '' (w.symm '' closedBall 0 r)ᶜ)) with hu₀
    have hu₀o : IsOpen u₀ := by
      refine isOpenMap_appendPoint _ (.prod (isOpen_setOf_forall_mem ?_) ?_)
      · exact (e₁ 0).isOpen_image_of_subset_source (isOpen_compl_disc hz le_rfl)
          ((compl_subset_compl.2 (image_mono (closedBall_subset_closedBall
            (by linarith [hεr 0])))).trans (mem_source_of_notMem (hε 0) (hp 0)).1)
      · exact (e₂ 0).isOpen_image_of_subset_source (isOpen_compl_disc hw (by linarith))
          ((compl_subset_compl.2 (image_mono (closedBall_subset_closedBall (hεr 0)))).trans
            (mem_source_of_notMem (hε 0) (hp 0)).2)
    set u := SymmetricProductSpace.map (h 0) ⁻¹' u₀ with hu
    have huo : IsOpen u := hu₀o.preimage (continuousOn_univ.1
      ((continuousOn_map isOpen_univ (h 0).continuous.continuousOn).mono fun _ _ _ _ => mem_univ _))
    have hqu : q ∈ u := by
      obtain ⟨a, ha, rfl⟩ := hqC
      have ha1 : ∀ b ∈ points a.1, b ∉ z.symm '' closedBall 0 1 := fun b hb hn =>
        ha.1 (hVK _ ⟨b, hb, hn⟩)
      have ha2 : a.2 ∉ w.symm '' closedBall 0 r := fun hn =>
        ha.2 (image_mono (closedBall_subset_ball hr') hn)
      refine ⟨(SymmetricProductSpace.map (e₁ 0) a.1, e₂ 0 a.2), ⟨fun b hb => ?_,
        mem_image_of_mem _ ha2⟩, (map_appendPoint_of_marking hψw (hold 0) (hnew 0) (fun b hb hn =>
          ha1 b hb (image_mono ball_subset_closedBall hn)) hr (by linarith) ha2).symm⟩
      obtain ⟨p, hpa⟩ := mk_surjective a.1
      rw [← hpa, map_mk] at hb
      obtain ⟨k, rfl⟩ := mem_points_mk.1 hb
      exact mem_image_of_mem _ (ha1 _ (hpa ▸ mem_points_mk.2 ⟨k, rfl⟩))
    refine ⟨u, huo.mem_nhds hqu, ?_⟩
    have h0 : DependsSmoothly (E := Fin (d + 1) → ℂ) (E' := fun _ : ℝ × ℝ => Fin (d + 1) → ℂ)
        (Y := fun _ => SymmetricProductSpace (R 0) (d + 1)) (fun _ => id) (fun p => J 0 p.2)
        (univ ×ˢ Icc (0 : ℝ) 1) univ := by
      refine ⟨fun p => J 0 p.2, fun p _ z _ v => ?_, ?_⟩
      · rw [mfderiv_id]
        rfl
      · exact hJ0.2.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk
          contMDiff_snd).contMDiffOn fun q hq => ⟨hq.1.2, mem_univ _⟩
    obtain ⟨L, hL, hLs⟩ := h0.comp (E₁ := Fin (d + 1) → ℂ) (E' := fun _ => Fin (d + 1) → ℂ)
      (m := SymmetricProductSpace.map (h 0))
      (A₁ := (repeatedTuples (ModelSurface c) (d + 1))ᶜ ∩ u) (mapsTo_univ _ _)
      (fun x hx => isLocalDiffeomorphAt_map (h 0) hx.1) fun p _ z _ => mdifferentiableAt_id
    refine ⟨L, fun p hp' q hq v => ?_, hLs⟩
    obtain ⟨⟨b, y'⟩, ⟨hb, y, hy, rfl⟩, he⟩ := hq.2
    obtain ⟨x, hx, rfl⟩ : ∃ x : SymmetricProductSpace S d,
        (∀ a ∈ points x, a ∉ z.symm '' closedBall 0 1) ∧
          SymmetricProductSpace.map (e₁ 0) x = b := by
      obtain ⟨p, rfl⟩ := mk_surjective b
      choose x hx hxp using fun k => hb (p k) (mem_points_mk.2 ⟨k, rfl⟩)
      refine ⟨SymmetricProductSpace.mk x, fun a ha => ?_, ?_⟩
      · obtain ⟨k, rfl⟩ := mem_points_mk.1 ha
        exact hx k
      · rw [map_mk]
        exact congrArg SymmetricProductSpace.mk (funext hxp)
    set G := (h 0).symm.trans (h p.1) with hG
    have hGh : (SymmetricProductSpace.map (h p.1) :
        SymmetricProductSpace (ModelSurface c) (d + 1) → SymmetricProductSpace (R p.1) (d + 1)) =
          SymmetricProductSpace.map G ∘ SymmetricProductSpace.map (h 0) := by
      funext q
      obtain ⟨q, rfl⟩ := mk_surjective q
      rw [comp_apply, map_mk, map_mk, map_mk]
      exact congrArg SymmetricProductSpace.mk
        (funext fun k => (congrArg (h p.1) ((h 0).symm_apply_apply _)).symm)
    have hc : ∀ w : Fin (d + 1) → ℂ, (show Fin (d + 1) → ℂ from mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ)
          𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace.map (h p.1)) q w) =
        mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace.map G)
          (SymmetricProductSpace.map (h 0) q) (mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ)
            𝓘(ℝ, Fin (d + 1) → ℂ) (SymmetricProductSpace.map (h 0)) q w) := fun w => by
      rw [hGh]
      exact DFunLike.congr_fun (mfderiv_comp q ((isLocalDiffeomorphAt_map G
        (map_notMem_repeatedTuples (h 0).injective hq.1)).mdifferentiableAt (by simp))
        ((isLocalDiffeomorphAt_map (h 0) hq.1).mdifferentiableAt (by simp))) w
    have hxm : ∀ a ∈ points x, ∀ t, a ∉ z.symm '' closedBall 0 (Real.sqrt (ε t)) := fun a ha t hn =>
      hx a ha (image_mono (closedBall_subset_closedBall (by linarith [hεr t])) hn)
    have hym : ∀ t, y ∉ w.symm '' closedBall 0 (Real.sqrt (ε t)) := fun t hn =>
      hy (image_mono (closedBall_subset_closedBall (hεr t)) hn)
    have hGx : ∀ a ∉ z.symm '' ball 0 1, G (e₁ 0 a) = e₁ p.1 a := fun a ha => by
      rw [← hold 0 a ha, ← hold p.1 a ha]
      exact congrArg (h p.1) ((h 0).symm_apply_apply _)
    have hGy : ∀ y ∉ w.symm '' closedBall 0 r, G (e₂ 0 y) = e₂ p.1 y := fun y hy => by
      have h1 : 3 / 4 < ‖centredLift (ψ.symm y)‖ := by
        linarith [lt_norm_centredLift_symm hψw (by linarith) hy]
      have h2 := hnew 0 _ h1
      have h3 := hnew p.1 _ h1
      rw [ψ.apply_symm_apply] at h2 h3
      rw [← h2, ← h3]
      exact congrArg (h p.1) ((h 0).symm_apply_apply _)
    have he' : appendPoint (SymmetricProductSpace.map (e₁ p.1) x, e₂ p.1 y) =
        SymmetricProductSpace.map (h p.1) q := by
      rw [hGh, comp_apply, ← he]
      obtain ⟨x, rfl⟩ := mk_surjective x
      rw [map_mk, map_mk, appendPoint_mk, appendPoint_mk, map_mk]
      refine congrArg SymmetricProductSpace.mk (funext fun i => ?_)
      refine Fin.cases (hGy y hy).symm (fun k => ?_) i
      exact (hGx _ fun hn => hx _ (mem_points_mk.2 ⟨k, rfl⟩)
        (image_mono ball_subset_closedBall hn)).symm
    have key := mfderiv_map_joinedPath hz hw (hε 0) (hp 0) (hε p.1) (hp p.1) (hJ 0) (hJ p.1)
      (fun r => (hi r).1) hp'.2 G (fun a ha => ⟨hxm a ha 0, hxm a ha p.1⟩) ⟨hym 0, hym p.1⟩
      (fun a ha => ?_) ?_ (he ▸ map_notMem_repeatedTuples (h 0).injective hq.1)
    · rw [he, he'] at key
      refine (hc _).trans ((congrArg _ (hL p hp' q hq v)).trans (Eq.trans ?_
        (congrArg _ (hc v).symm)))
      exact key _
    · filter_upwards [(isOpen_compl_disc hz le_rfl).mem_nhds (hx a ha)] with a' ha'
      exact hGx a' fun hn => ha' (image_mono ball_subset_closedBall hn)
    · filter_upwards [(isOpen_compl_disc hw (by linarith)).mem_nhds hy] with y' hy'
      exact hGy y' hy'

end Family

end FurtherProofs.FloerNaturality
