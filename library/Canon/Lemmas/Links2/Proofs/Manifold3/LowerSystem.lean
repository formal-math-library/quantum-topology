import Canon.Bridge.Proofs.Surface.CutSystem.Vertices
import Canon.Lemmas.Links2.MeridianSystem
import Canon.Lemmas.Links2.Proofs.Manifold3.BoundingDiscs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.AnnulusMeridians

/-!
# Lower systems of a collar are cut-systems

A collar `F × ℝ` of a closed connected surface in space has a lower side `U`, the open set that
contains the negative levels and has the level zero as its frontier.  A maximal system of disjoint
curves of the surface is a lower system, `Canon.LayerCollar.IsLowerSystem`, when its curves bound
discs below the collar and any two disjoint curves that cross one curve of the system once and miss
the others cobound an annulus there.  The official cut-systems of the closed lower side,
`Published2.MeridianSystem.CutSystem`, are the isotopy classes of systems with discs only.  The two
notions agree, because the discs give the annuli.

## Main results

* `Published2.Links.LowerSystem.exists_isMeridianDisk_iff`: the meridian curves of the lower side.
* `Published2.Links.LowerSystem.coboundAnnulusBelow`: the annuli.
* `Published2.Links.LowerSystem.isLowerSystem_iff`: the two notions agree.
-/

open Function Metric Set Topology
open scoped ContDiff Manifold

namespace Published2.Links.LowerSystem

open Canon (CutVertex IsSideCollar LayerCollar SignedBand SimpleClosedCurve)

section Disc

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {c : LayerCollar F} {U : Set (EuclideanSpace ℝ (Fin 3))}

/-- A curve at level zero bounds a disc below the collar exactly when it bounds a disc in the lower
side. -/
theorem boundsDiscBelow_iff (h : IsSideCollar c.toFun U) {γ : SimpleClosedCurve (𝓡 2) F} :
    c.BoundsDiscBelow γ ↔
      Canon.BoundsSmoothDiscIn U ((fun p => c.toFun (p, 0)) '' γ.range) := by
  have hdiff : ∀ (d : ℂ → EuclideanSpace ℝ (Fin 3)) (z : ℂ),
      Canon.differential 𝓘(ℝ, ℂ) (𝓡 3) d z = fderiv ℝ d z := fun d z => mfderiv_eq_fderiv
  constructor
  · rintro ⟨d, hd, himm, hinj, hrim, hin⟩
    refine ⟨d, hd.contMDiff, fun z hz => (hdiff d z).symm ▸ himm z hz, hinj, hrim, ?_⟩
    have hfr : d '' ball 0 1 ⊆ U ∪ (closure U)ᶜ := by
      rintro _ ⟨z, hz, rfl⟩
      by_contra hx
      rw [mem_union, not_or, mem_compl_iff, not_not] at hx
      have hf : d z ∈ frontier U := h.isOpen.frontier_eq.superset hx.symm
      obtain ⟨⟨p, t⟩, ⟨-, ht : t = 0⟩, e⟩ := h.frontier_eq.subset hf
      exact disjoint_left.1 hin (mem_image_of_mem d hz) ⟨(p, t), ⟨mem_univ _, ht.ge⟩, e⟩
    obtain ⟨⟨p, t⟩, hp⟩ : d 1 ∈ range c.toFun := by
      obtain ⟨p, -, hp⟩ := hrim.subset (mem_image_of_mem d (by simp : (1 : ℂ) ∈ sphere 0 1))
      exact ⟨(p, 0), hp⟩
    have ho : IsOpen (range c.toFun) := (IsLocalHomeomorph.isOpenEmbedding_of_injective
      c.isLocalDiffeomorph.isLocalHomeomorph c.injective).isOpen_range
    have h1 : (1 : ℂ) ∈ closure (ball 0 1) := by
      rw [closure_ball _ one_ne_zero]
      simp
    obtain ⟨z, hz, hzb⟩ := mem_closure_iff.1 h1 _ (ho.preimage hd.continuous) ⟨_, hp⟩
    obtain ⟨⟨q, s⟩, hq⟩ := hz
    have hs : s < 0 := lt_of_not_ge fun hs =>
      disjoint_left.1 hin (mem_image_of_mem d hzb) ⟨(q, s), ⟨mem_univ _, hs⟩, hq⟩
    exact ((convex_ball (0 : ℂ) 1).isPreconnected.image d
      hd.continuous.continuousOn).subset_left_of_subset_union h.isOpen
        isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) hfr
        ⟨d z, mem_image_of_mem d hzb, hq ▸ (h.mem_iff q s).2 hs⟩
  · rintro ⟨d, hd, himm, hinj, hrim, hin⟩
    refine ⟨d, contMDiff_iff_contDiff.1 hd, fun z hz => hdiff d z ▸ himm z hz, hinj, hrim, ?_⟩
    rw [disjoint_left]
    rintro x hx ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩
    exact not_lt.2 ht ((h.mem_iff p t).1 (hin hx))

/-- The closed lower side has the same frontier. -/
theorem frontier_closure (h : IsSideCollar c.toFun U) : frontier (closure U) = frontier U := by
  rw [← frontier_compl, h.turn.frontier_eq, h.frontier_eq, prod_singleton, image_image, image_image]
  simp only [neg_zero]

/-- A curve on the frontier of the lower side bounds a disc in this side exactly when it is a
meridian curve of the closed side. -/
theorem exists_isMeridianDisk_iff (h : IsSideCollar c.toFun U) {α : Set (EuclideanSpace ℝ (Fin 3))}
    (hα : α ⊆ frontier U) : (∃ D, MeridianSystem.IsMeridianDisk (closure U) D α) ↔
      BoundingDiscs.BoundsDiscIn U α := by
  simp only [MeridianSystem.IsMeridianDisk, frontier_closure h]
  constructor
  · rintro ⟨D, hD, hDU, rfl⟩
    exact ⟨D, hD, fun x hx => by_contra fun hxU =>
      hx.2 ⟨hx.1, h.isOpen.frontier_eq.superset ⟨hDU hx.1, hxU⟩⟩⟩
  · rintro ⟨D, hD, hDα⟩
    have hαD : α ⊆ D := by
      obtain ⟨f, -, -, -, rfl, rfl⟩ := hD
      exact image_mono sphere_subset_closedBall
    refine ⟨D, hD, fun x hx => ?_, Subset.antisymm (fun x hx => by_contra fun hxα => ?_)
      (subset_inter hαD hα)⟩
    · by_cases hxα : x ∈ α
      exacts [frontier_subset_closure (hα hxα), subset_closure (hDα ⟨hx, hxα⟩)]
    · exact (h.isOpen.frontier_eq.subset hx.2).2 (hDα ⟨hx.1, hxα⟩)

end Disc

variable {S : Canon.ClosedOrientedManifold 2} {n : ℕ} {c : LayerCollar S.carrier}
  {x : CutVertex n S.carrier}

/-- When the curves of a maximal system and all curves that miss the system bound discs below the
collar, two disjoint curves that cross one curve of the system once and miss the others cobound an
annulus below. -/
theorem coboundAnnulusBelow (hx : ∀ i, c.BoundsDiscBelow (x.curve i))
    (hoff : ∀ γ : SimpleClosedCurve (𝓡 2) S.carrier,
      (∀ i, Disjoint (x.curve i).range γ.range) → c.BoundsDiscBelow γ) (i : Fin n)
    {p q : SimpleClosedCurve (𝓡 2) S.carrier} (hpq : Disjoint p.range q.range)
    (hp : (x.curve i).MeetsOnce p) (hq : (x.curve i).MeetsOnce q)
    (hp' : ∀ j, j ≠ i → Disjoint (x.curve j).range p.range)
    (hq' : ∀ j, j ≠ i → Disjoint (x.curve j).range q.range) : c.CoboundAnnulusBelow p q := by
  refine ⟨hpq, ?_⟩
  let o := S.orientation
  have hV := x.isOpen_complExcept i
  obtain ⟨a, ha, has, haV, hac⟩ := SignedBand.exists_isPositive_subset o hV
    (γ := x.curve i) (x.range_subset_complExcept i) 1
  obtain ⟨b, hb, hbs, hbV, hbc⟩ := SignedBand.exists_isPositive_subset o
    (hV.inter q.isCompact_range.isClosed.isOpen_compl) (γ := p)
    (subset_inter (CutVertex.subset_complExcept_iff.2 hp') hpq.subset_compl_right) 1
  have hbV' := hbV.trans inter_subset_left
  have hab : a.core.MeetsOnce b.core :=
    ((hp.of_range_eq hac.symm).symm.of_range_eq hbc.symm).symm
  obtain ⟨h, hh, hhfix, him⟩ := ha.exists_isotopy_image_eq hb (has.trans hbs.symm) hab hV
    (hac.trans_le (x.range_subset_complExcept i))
    (hbc.trans_le (CutVertex.subset_complExcept_iff.2 hp'))
    (a.eqOn_twist_compl haV) (b.eqOn_twist_compl hbV')
  have hho := Canon.IsCompactlyIsotopicToId.isOrientationPreserving (o := o) hh
  obtain ⟨Ψ, -, hΨ, hΨ0, rfl, -⟩ := hh
  -- a diffeomorphism that carries the curve of the system to `p` and moves no other one
  let A := (b.twist.trans a.twist).trans (Ψ 1)
  have hA : Canon.IsOrientationPreserving o o A :=
    hho.comp ((SignedBand.isOrientationPreserving_twist o a).comp
      (SignedBand.isOrientationPreserving_twist o b) (a.twist.mdifferentiable (by simp))
      (b.twist.mdifferentiable (by simp)))
      ((Ψ 1).mdifferentiable (by simp)) ((b.twist.trans a.twist).mdifferentiable (by simp))
  have hAp : A.symm '' p.range = a.core.range := by
    rw [← hbc, ← him, image_image, image_image, image_image]
    exact (image_congr fun y _ => A.symm_apply_apply y).trans (image_id' _)
  have hAj : ∀ j, j ≠ i → A.symm '' (x.curve j).range = (x.curve j).range := fun j hj => by
    refine (image_congr fun y hy => ?_).trans (image_id' _)
    have hy : y ∉ x.complExcept i := fun h => h (mem_biUnion (mem_compl_singleton_iff.2 hj) hy)
    refine A.symm_apply_eq.2 ?_
    show y = Ψ 1 (a.twist (b.twist y))
    rw [b.eqOn_twist_compl hbV' hy, id, a.eqOn_twist_compl haV hy, id, hhfix hy, id]
  -- it carries `q` to a curve that misses the system
  have hd := hoff (q.mapDiffeomorph A.symm) fun j => by
    rw [SimpleClosedCurve.range_mapDiffeomorph]
    by_cases hj : j = i
    · rw [hj, ← hac, ← hAp]
      exact disjoint_image_of_injective A.symm.injective hpq
    · rw [← hAj j hj]
      exact disjoint_image_of_injective A.symm.injective (hq' j hj)
  obtain ⟨a', ha', has', -, hac'⟩ := SignedBand.exists_isPositive_subset o isOpen_univ
    (γ := q.mapDiffeomorph A.symm) (subset_univ _) 1
  -- the twist along the image of the curve of the system carries both images back
  let e := a.map A.symm
  have he : e.IsPositive o := ha.map hA.diffeomorph_symm
  have hcross : ∀ {f : SignedBand S.carrier} {r : SimpleClosedCurve (𝓡 2) S.carrier},
      a.core.MeetsOnce r → f.core.range = A.symm '' r.range → f.core.MeetsOnce e.core :=
    fun {f r} hr hf => by
      rw [show e.core = _ from a.core_map A.symm]
      exact (hr.mapDiffeomorph A.symm).symm.of_range_eq
        ((SimpleClosedCurve.range_mapDiffeomorph _ _).trans hf.symm)
  have hback : ∀ {f : SignedBand S.carrier} {r : SimpleClosedCurve (𝓡 2) S.carrier},
      f.IsPositive o → f.sign = a.sign → f.core.MeetsOnce e.core → c.BoundsDiscBelow f.core →
      f.core.range = A.symm '' r.range → b.twist '' r.range = r.range →
      c.IsMovedBelow e.core r := fun {f r} hf hs hfe hfd hfr hbr => by
    refine (c.isMovedBelow_twist_disc hf he hs hfe hfd (q := f.core.mapDiffeomorph e.twist)
      (SimpleClosedCurve.range_mapDiffeomorph _ _)).trans (.symm (.of_family (p := r)
        (fun u => a.twist.trans ((b.twist.trans a.twist).trans (Ψ u)).symm)
        ((b.twist.symm.contMDiff.comp a.twist.symm.contMDiff).comp
          (hΨ.comp (contMDiff_fst.prodMk (a.twist.contMDiff.comp contMDiff_snd)))) ?_ ?_))
    · conv_lhs => rw [← hbr, image_image]
      exact (image_congr fun y _ => ((b.twist.trans a.twist).trans (Ψ 0)).symm_apply_eq.2
        (hΨ0 _).symm).trans (image_id' _)
    · rw [SimpleClosedCurve.range_mapDiffeomorph, hfr, image_image]
      exact image_congr fun y _ => (a.twist_map_apply A.symm y).symm
  have hap := hp.of_range_eq hac.symm
  have haq := hq.of_range_eq hac.symm
  refine (hback ha rfl (hcross hap hAp.symm) ((hx i).of_range_eq hac.symm) hAp.symm
    (hbc ▸ b.image_twist_range_core)).symm.trans ?_
  have hc := hac'.trans (SimpleClosedCurve.range_mapDiffeomorph _ _)
  refine hback ha' (has'.trans has.symm) (hcross haq hc) (hd.of_range_eq hac'.symm) hc ?_
  exact (image_congr fun y hy => Canon.Band.twist_of_notMem (fun h => (hbV h).2 hy) _).trans
    (image_id' _)

/-- **Lower systems are cut-systems.**  For every collar of a closed connected surface in space and
every maximal system of disjoint curves of the surface, the system is a lower system of the collar
exactly when its curves at level zero are a collection of meridian curves of the closed lower side,
whose isotopy class is officially a cut-system, without distinguished disks. -/
theorem isLowerSystem_iff [ConnectedSpace S.carrier] {U : Set (EuclideanSpace ℝ (Fin 3))}
    (h : IsSideCollar c.toFun U) :
    c.IsLowerSystem x ↔ MeridianSystem.IsCollection n (closure U) ∅
      (range fun i => (↑) ⁻¹' ((fun p => c.toFun (p, 0)) '' (x.curve i).range)) := by
  have hc : Continuous fun p => c.toFun (p, 0) :=
    c.isLocalDiffeomorph.contMDiff.continuous.comp (continuous_id.prodMk continuous_const)
  have hi : Injective fun p => c.toFun (p, 0) := fun p q hpq =>
    congrArg Prod.fst (c.injective hpq)
  have hfr : frontier U = (fun p => c.toFun (p, 0)) '' univ := by
    rw [h.frontier_eq, prod_singleton, image_image]
  have hd : ∀ γ : SimpleClosedCurve (𝓡 2) S.carrier, c.BoundsDiscBelow γ ↔
      ∃ D, MeridianSystem.IsMeridianDisk (closure U) D ((fun p => c.toFun (p, 0)) '' γ.range) :=
    fun γ => (boundsDiscBelow_iff h).trans (BoundingDiscs.boundsSmoothDiscIn_iff.trans
      (exists_isMeridianDisk_iff h (hfr ▸ image_mono (subset_univ _))).symm)
  -- the surface is the frontier of the closed lower side
  let e : S.carrier ≃ₜ frontier (closure U) :=
    (hc.isClosedEmbedding hi).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (by rw [frontier_closure h, hfr, image_univ]))
  have he : ∀ s : Set S.carrier, ((↑) : frontier (closure U) → EuclideanSpace ℝ (Fin 3)) ⁻¹'
      ((fun p => c.toFun (p, 0)) '' s) = e '' s := fun s =>
    Set.ext fun y => exists_congr fun p => and_congr_right fun _ =>
      (@Subtype.ext_iff _ _ (e p) y).symm
  have hes : ∀ s : Set S.carrier, ((↑) : frontier (closure U) → EuclideanSpace ℝ (Fin 3)) ''
      (e '' s) = (fun p => c.toFun (p, 0)) '' s := fun s => image_image _ _ _
  simp only [he, Links.MeridianSystem.isCollection_range_iff, hes, disjoint_empty, and_true,
    ← hd, ← image_iUnion, ← e.image_compl, e.isConnected_image]
  constructor
  · exact fun hx => ⟨(x.isOfType_of_cutVertex S.orientation).of_homeomorph e, hx.boundsDiscBelow,
      fun i j hij => disjoint_image_of_injective e.injective (x.isCutSystem.1 hij),
      x.isCutSystem.2⟩
  · rintro ⟨-, hlow, -⟩
    refine ⟨hlow, fun i p q hpq hp hq hp' hq' =>
      coboundAnnulusBelow hlow (fun γ hγ => (boundsDiscBelow_iff h).2 ?_) i hpq hp hq hp' hq'⟩
    obtain ⟨D, hD, hDs, hDt⟩ := x.exists_disc_of_disjoint (f := fun p => c.toFun (p, 0))
      (s := closure U) hc (fun p => frontier_subset_closure (hfr ▸ mem_image_of_mem _ trivial))
      (fun i => h.exists_coreDisc S.orientation _ ((boundsDiscBelow_iff h).1 (hlow i))) hγ
    exact h.boundsSmoothDiscIn_of_singularDisc S.orientation γ hD hDs hDt

end Published2.Links.LowerSystem
