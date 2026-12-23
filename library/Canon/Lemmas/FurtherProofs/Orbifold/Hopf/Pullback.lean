/-
Hopf maps and their bundles, pulled back along isomorphisms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineSections
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Extend
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Positive
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Basic

/-!
# Pull-backs of Hopf maps

A Hopf map can be pulled back along a diffeomorphism.  If this is an isomorphism of orbifolds, and
the orbifold on its target is that of the Hopf map, then so is the one on its source.  Frames which
belong to the orientation and bundles of Hopf maps pull back likewise.

## Main results

* `FurtherProofs.Orbifold.IsHopfMap.comp`, `FurtherProofs.Orbifold.IsHopfSpace.comp`: the map
  and the orbifold.
* `FurtherProofs.Orbifold.MetricFrame.IsOver.comp`: the frames.
* `FurtherProofs.Orbifold.QuaternionBundle.IsHopfBy.comp`: the bundle.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Module Filter

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] {N : Type*} [TopologicalSpace N]
  {ψ : M → ℂ × ℂ}

/-- Hopf maps pull back along local diffeomorphisms. -/
theorem IsHopfMap.comp [ChartedSpace H M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [ChartedSpace H' N]
    (hψ : IsHopfMap I ψ) {j : N → M} (hj : IsLocalDiffeomorph J I ∞ j) :
    IsHopfMap J fun x => ψ (j x) := by
  have h1 {f : M → ℂ} {x : N} (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f)
      (h : Surjective (mfderiv I 𝓘(ℝ, ℂ) f (j x))) :
      Surjective (mfderiv J 𝓘(ℝ, ℂ) (f ∘ j) x) := by
    rw [mfderiv_comp x (hf.mdifferentiableAt (by simp)) (hj.contMDiff.mdifferentiableAt (by simp))]
    exact h.comp ((hj x).mfderivToContinuousLinearEquiv (by simp)).surjective
  exact
  { contMDiff := hψ.contMDiff.comp hj.contMDiff
    ne_zero := fun x => hψ.ne_zero (j x)
    surjective_fst := fun hx => h1 (f := fun y => (ψ y).1)
      (contDiff_fst.contMDiff.comp hψ.contMDiff) (hψ.surjective_fst hx)
    surjective_snd := fun hx => h1 (f := fun y => (ψ y).2)
      (contDiff_snd.contMDiff.comp hψ.contMDiff) (hψ.surjective_snd hx) }

variable [FiniteDimensional ℝ E] [OrbifoldSpace I M] [OrbifoldSpace I N]
  {j : OpenPartialHomeomorph N M}

/-- A map which lifts at the chosen point over a given one does so at all points over it. -/
private theorem exists_lift {y : Cover I N} {e : OpenPartialHomeomorph (Cover I N) (Cover I M)}
    (h : OrbifoldSpace.IsLift j (proj y) e) : ∃ d : OpenPartialHomeomorph (Cover I N) (Cover I M),
      y ∈ d.source ∧ ContMDiffOn I I ∞ d d.source ∧ ContMDiffOn I I ∞ d.symm d.target ∧
        (∀ z ∈ d.source, proj (d z) = j (proj z)) ∧
          ∀ z ∈ d.source, d z ∈ regular ↔ z ∈ regular := by
  have h1 := OrbifoldSpace.lift_mem_source y
  set m := move (base y) with hm
  have h2 : y ∈ m.target := by
    have h4 := m.map_source h1
    rwa [hm, move_base] at h4
  have h3 : m.symm y = lift (proj y) := by
    have h4 := m.left_inv h1
    rwa [hm, move_base] at h4
  refine ⟨m.symm.trans e, ⟨h2, ?_⟩, h.contMDiffOn.comp' (contMDiffOn_move_symm _),
    (contMDiffOn_move _).comp' h.contMDiffOn_symm, fun z hz => ?_, fun z hz => ?_⟩
  · show m.symm y ∈ e.source
    rw [h3]
    exact h.lift_mem_source
  · have h4 := proj_move _ (m.map_target hz.1)
    rw [← hm, m.right_inv hz.1] at h4
    exact (h.proj_apply hz.2).trans (congrArg j h4.symm)
  · have h4 := move_mem_regular_iff _ (m.map_target hz.1)
    rw [← hm, m.right_inv hz.1] at h4
    exact (h.mem_regular_iff hz.2).trans h4.symm

section Space

variable [ChartedSpace H M] [ChartedSpace H N]

/-- **The orbifold of a Hopf map pulls back.** -/
theorem IsHopfSpace.comp (h : IsHopfSpace I ψ) (hj : ContMDiffOn I I ∞ j j.source)
    (hj' : ContMDiffOn I I ∞ j.symm j.target) (hs : j.source = univ)
    (he : ∀ x, ∃ e, OrbifoldSpace.IsLift (I := I) (I' := I) j x e) :
    IsHopfSpace I fun x => ψ (j x) := by
  have hm (x : N) : x ∈ j.source := hs ▸ mem_univ x
  have hp : ContMDiff I I ∞ (proj : Cover I N → N) := fun y => by
    obtain ⟨e, he⟩ := he (proj y)
    obtain ⟨d, hy, hd, -, h1, -⟩ := exists_lift he
    have h2 := j.map_source (hm (proj y))
    rw [← h1 y hy] at h2
    refine ((hj'.contMDiffAt (j.open_target.mem_nhds h2)).comp y (h.contMDiff_proj.contMDiffAt.comp
      y (hd.contMDiffAt (d.open_source.mem_nhds hy)))).congr_of_eventuallyEq ?_
    filter_upwards [d.open_source.mem_nhds hy] with z hz
    exact (j.left_inv (hm _)).symm.trans (congrArg j.symm (h1 z hz).symm)
  refine ⟨hp, fun {y} => ?_, fun y => ?_⟩
  · obtain ⟨e, he⟩ := he (proj y)
    obtain ⟨d, hy, -, -, h1, h2⟩ := exists_lift he
    rw [← h2 y hy, h.mem_regular_iff, h1 y hy]
  · obtain ⟨e, he⟩ := he (proj y)
    obtain ⟨d, hy, hd, hd', h1, -⟩ := exists_lift he
    obtain ⟨W, r, hW, hr, hi⟩ := h.exists_isRoot (d y)
    refine ⟨d.source ∩ d ⁻¹' W, r ∘ d, ⟨hy, hW⟩, ⟨d.isOpen_inter_preimage hr.isOpen,
      hr.contMDiffOn.comp (hd.mono inter_subset_left) fun z hz => hz.2, fun {z} hz =>
        (hr.sq_eq hz.2).trans (congrArg ψ (h1 z hz.1))⟩, fun z hz => ?_⟩
    have hdm : d.MDifferentiable I I :=
      ⟨hd.mdifferentiableOn (by simp), hd'.mdifferentiableOn (by simp)⟩
    have hrz : MDifferentiableAt I 𝓘(ℝ, ℂ × ℂ) r (d z) :=
      (hr.contMDiffOn.contMDiffAt (hr.isOpen.mem_nhds hz.2)).mdifferentiableAt (by simp)
    have hjz : MDifferentiableAt I I j (proj z) :=
      (hj.contMDiffAt (j.open_source.mem_nhds (hm _))).mdifferentiableAt (by simp)
    have h2 := mfderiv_comp z ((h.contMDiff_proj.mdifferentiableAt (by simp)).prodMk hrz)
      (hdm.mdifferentiableAt hz.1)
    have h3 := mfderiv_comp z (g := Prod.map j (id : ℂ × ℂ → ℂ × ℂ))
      (f := fun z => (proj z, r (d z))) (hjz.prodMap' mdifferentiableAt_id)
      ((hp.mdifferentiableAt (by simp)).prodMk (hrz.comp z (hdm.mdifferentiableAt hz.1)))
    have h4 : (fun w => (proj w, r w)) ∘ d =ᶠ[𝓝 z]
        Prod.map j (id : ℂ × ℂ → ℂ × ℂ) ∘ fun z => (proj z, r (d z)) := by
      filter_upwards [d.open_source.mem_nhds hz.1] with w hw using Prod.ext (h1 w hw) rfl
    have h5 := h2.symm.trans (h4.mfderiv_eq.trans h3)
    exact fun v w hvw => (hi (d z) hz.2).comp (hdm.mfderiv_injective hz.1)
      ((congrArg (fun L : E →L[ℝ] E × ℂ × ℂ => L v) h5).trans
        ((congrArg (mfderiv (I.prod 𝓘(ℝ, ℂ × ℂ)) (I.prod 𝓘(ℝ, ℂ × ℂ))
          (Prod.map j (id : ℂ × ℂ → ℂ × ℂ)) _) hvw).trans
            (congrArg (fun L : E →L[ℝ] E × ℂ × ℂ => L w) h5).symm))

end Space

variable {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I N n}

/-- **Frames which belong to an orientation** pull back along maps which keep the orientations. -/
theorem MetricFrame.IsOver.comp [ChartedSpace H M] [IsManifold I ∞ M] [ChartedSpace H N]
    [IsManifold I ∞ N] {o : Manifold.Orientation I M} {o' : Manifold.Orientation I N}
    (hT : T.IsOver o) (hp : ContMDiff I I ∞ (proj : Cover I M → M))
    (hp' : ContMDiff I I ∞ (proj : Cover I N → N)) (h : T'.IsPositive T j)
    (hj : ContMDiffOn I I ∞ j j.source) (hs : j.source = univ) (ho : ∀ x, o'.PreservesAt o j x) :
    T'.IsOver o' := by
  obtain ⟨rfl, h1⟩ := hT
  have key {y : Cover I N} (hy : y ∈ regular) {x : N} {e}
      (he : OrbifoldSpace.IsLift (I := I) (I' := I) j x e) (he' : T'.cover.IsPositive T.cover e)
      (hye : y ∈ e.source) : Manifold.frameSign (o'.toFun (proj y))
        (fun i => mfderiv I I proj y (T'.cover.frame i y)) = 1 := by
    obtain ⟨B, hB, h2⟩ := he'.exists_matrix _ hye
    let w : Fin (finrank ℝ E) → E := fun i => mfderiv I I proj (e y) (T.cover.frame i (e y))
    let v : Fin (finrank ℝ E) → E := fun i => mfderiv I I proj y (T'.cover.frame i y)
    have h3 : Manifold.frameSign (V := E) (o.toFun (j (proj y))) w = 1 :=
      (congrArg (fun z => Manifold.frameSign (V := E) (o.toFun z) w) (he.proj_apply hye)).symm.trans
        (h1 (e y) ((he.mem_regular_iff hye).2 hy))
    have h4 (i : Fin (finrank ℝ E)) : mfderiv I I j (proj y) (v i) = ∑ l, B i l • w l := by
      have e1 := mfderiv_comp y ((hj.contMDiffAt (j.open_source.mem_nhds
        (hs ▸ mem_univ (proj y)))).mdifferentiableAt (by simp)) (hp'.mdifferentiableAt (by simp))
      have e2 := mfderiv_comp y (hp.mdifferentiable (by simp) (e y))
        ((he.contMDiffAt hye).mdifferentiableAt (by simp))
      have e3 : (mfderiv I I (j ∘ proj) y : E →L[ℝ] E) = mfderiv I I (proj ∘ e) y :=
        (he.comp_eventuallyEq id hye).mfderiv_eq
      refine (congrArg (fun L : E →L[ℝ] E => L (T'.cover.frame i y))
        (e1.symm.trans (e3.trans e2))).trans ?_
      refine (congrArg (mfderiv I I proj (e y)) (h2 i)).trans ?_
      exact (map_sum (mfderiv I I proj (e y)) _ _).trans
        (Finset.sum_congr rfl fun l _ => map_smul (mfderiv I I proj (e y)) _ _)
    exact (Manifold.frameSign_mfderiv_of_preservesAt (ho (proj y)) rfl v).symm.trans
      ((congrArg (Manifold.frameSign (V := E) (o.toFun (j (proj y)))) (funext h4)).trans
        (InstantonKnot.frameSign_sum_smul h3 hB))
  refine ⟨rfl, fun y hy => ?_⟩
  have hm := isMatched_base y
  obtain ⟨e, he, he'⟩ := h (proj y) (hs ▸ mem_univ _)
  have h2 := key ((move_mem_regular_iff _ hm.1).1 (by rwa [move_base])) he he' he.lift_mem_source
  have h3 (i : Fin (finrank ℝ E)) : (mfderiv I I proj (move (base y) (lift (proj y)))
      (T'.cover.frame i (move (base y) (lift (proj y)))) : E) =
        mfderiv I I proj (lift (proj y)) (T'.cover.frame i (lift (proj y))) := by
    have e1 := mfderiv_comp (lift (proj y)) (hp'.mdifferentiableAt (by simp))
      (((contMDiffOn_move (base y)).contMDiffAt ((move (base y)).open_source.mem_nhds
        hm.1)).mdifferentiableAt (by simp))
    have e2 : proj ∘ move (base y) =ᶠ[𝓝 (lift (proj y))] (proj : Cover I N → N) := by
      filter_upwards [(move (base y)).open_source.mem_nhds hm.1] with z hz using proj_move _ hz
    exact (congrArg (mfderiv I I proj _) (T'.mfderiv_frame i hm).symm).trans
      (congrArg (fun L : E →L[ℝ] E => L (T'.cover.frame i _)) (e1.symm.trans e2.mfderiv_eq))
  have h4 := (congrArg₂ (fun q (u : Fin (finrank ℝ E) → E) =>
    Manifold.frameSign (V := E) (o'.toFun q) u) (proj_move _ hm.1) (funext h3)).trans h2
  rwa [move_base] at h4

/-- **The bundle of a Hopf map pulls back** along isomorphisms of bundles. -/
theorem QuaternionBundle.IsHopfBy.comp {F : QuaternionBundle T} {F' : QuaternionBundle T'}
    {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {V : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : F.IsHopfBy ψ U)
    (hV : ∀ x p q, V x (p * q) = V x p * V x q) (hF : F'.IsCovered F.toMetricBundle j V)
    (hs : j.source = univ) :
    F'.IsHopfBy (fun x => ψ (j x)) fun x => (U (j x)).trans (V x).symm where
  map_mul x p q := (V x).injective (by simp [hV, h.map_mul])
  exists_frame x := by
    obtain ⟨e, R, he⟩ := hF x (hs ▸ mem_univ x)
    obtain ⟨W, r, P, hW, hr, hP, hPU⟩ := h.exists_frame (j x)
    refine ⟨e.source ∩ e ⁻¹' W, r ∘ e, fun z => (P (e z)).trans (R z).symm,
      ⟨he.lift_mem_source, by rwa [mem_preimage, he.apply_lift]⟩,
      ⟨e.isOpen_inter_preimage hr.isOpen, hr.contMDiffOn.comp (he.contMDiffOn.mono
        inter_subset_left) fun z hz => hz.2, fun {z} hz => (hr.sq_eq hz.2).trans
          (congrArg ψ (he.proj_apply hz.1))⟩, fun p y hy => ?_, fun y hy hy' => ?_⟩
    · refine ((he.isCovered.symm he.contMDiffOn_symm).isSmoothAt (f := fun z => P z p) (y := y)
        he.contMDiffOn hy.1 (hP p (e y) hy.2)).congr_of_eventuallyEq ?_
      filter_upwards [e.open_source.mem_nhds hy.1] with z hz
      exact congrArg (fun u => (R u).symm (P (e z) p)) (e.left_inv hz).symm
    · have h1 : e y ∈ insert (lift (j x)) regular :=
        hy'.imp (fun h2 : y = lift x => by rw [h2, he.apply_lift]) (he.mem_regular_iff hy.1).2
      refine LinearIsometryEquiv.ext fun p => ?_
      show (R y).symm (P (e y) p) = _
      rw [hPU (e y) hy.2 h1, he.apply_eq hy.1 hy', he.proj_apply hy.1]
      rfl

end FurtherProofs.Orbifold
