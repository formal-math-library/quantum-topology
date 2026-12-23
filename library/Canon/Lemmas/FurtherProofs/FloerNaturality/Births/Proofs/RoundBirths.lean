/-
Births along the two round dual circles of a handle on a band that bounds.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ArchBirths
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ExchangeSystems

/-!
# Births along the halves of a band

The feet of a handle cut a circle of a band into two halves. When the core of the band bounds in the
upper handlebody, the two dual circles along the halves give the same birth, before and after
another handle stands on the band.

## Main results

* `FurtherProofs.FloerNaturality.Cut.Dual.near_of_curve`: dual circles along the two halves of a
  circle;
* `FurtherProofs.FloerNaturality.BendTheory.CommutesUpTo.birth_eq_of_round`.
-/

noncomputable section

open CategoryTheory Set Filter Topology Canon
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

/-- The two halves of a closed curve, one after the other. -/
theorem trans_symm_of_halves {X : Type*} [TopologicalSpace X] {x y : X} {c : ℝ → X}
    {a a' : Path x y} (ha : ∀ t : unitInterval, a t = c (t / 2))
    (ha' : ∀ t : unitInterval, a' t = c (1 - t / 2)) (t : unitInterval) :
    (a.trans a'.symm) t = c t := by
  rw [Path.trans_apply]
  split_ifs with ht
  · rw [ha]
    exact congrArg c (mul_div_cancel_left₀ _ two_ne_zero)
  · refine (ha' _).trans (congrArg c ?_)
    rw [unitInterval.coe_symm_eq]
    ring

/-- The image of a path that is made of two paths. -/
theorem trans_apply_of_forall {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    {x y z : X} {p : Path x y} {q : Path y z} {p' : Path (f x) (f y)} {q' : Path (f y) (f z)}
    (hp : ∀ t, p' t = f (p t)) (hq : ∀ t, q' t = f (q t)) (t : unitInterval) :
    (p'.trans q') t = f ((p.trans q) t) := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  exacts [hp _, hq _]

open BasedSurface

variable {F : BasedSurface}

/-- **Dual circles along the two halves of a circle** that bounds. -/
theorem Cut.Dual.near_of_curve {K : Cut F} {e e' : K.Dual} {V : Body K.base} (hV : V.Normal)
    {c : SimpleClosedCurve (𝓡 2) K.base} (hc : V.Bounds c) (h₁ : c 0 = K.cap.disc₁ 0)
    (h₂ : c (1 / 2) = K.cap.disc₂ 0) (he : ∀ t ∈ Icc (0 : ℝ) (1 / 2), c t ∈ e.arc)
    (he' : ∀ t ∈ Icc (1 / 2 : ℝ) 1, c t ∈ e'.arc) : e.Near V e' := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) K.base
  have : PathConnectedSpace K.base := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hcc : Continuous c := c.contMDiff_toFun.continuous
  have hc1 : c 1 = K.cap.disc₁ 0 := by rw [← h₁, ← c.periodic 0, zero_add]
  let a : Path (K.cap.disc₁ 0 : K.base) (K.cap.disc₂ 0) :=
    ⟨⟨fun t => c (t / 2), hcc.comp (by fun_prop)⟩, (congrArg c (by simp)).trans h₁,
      (congrArg c (by simp)).trans h₂⟩
  let a' : Path (K.cap.disc₁ 0 : K.base) (K.cap.disc₂ 0) :=
    ⟨⟨fun t => c (1 - t / 2), hcc.comp (by fun_prop)⟩, (congrArg c (by simp)).trans hc1,
      (congrArg c (by norm_num)).trans h₂⟩
  let u : Path K.base.point (K.cap.disc₁ 0) := PathConnectedSpace.somePath _ _
  refine ⟨u, a, a', fun t => he _ ⟨by linarith [t.2.1], by linarith [t.2.2]⟩,
    fun t => he' _ ⟨by linarith [t.2.2], by linarith [t.2.1]⟩, ?_⟩
  have h3 := (Body.bounds_iff_tied_mem hV (a.trans a'.symm)
    (Path.segment 0 (0 + 1)) (fun t => ?_) u).1 hc
  · refine (congrArg (FundamentalGroup.fromPath · ∈ V) (Path.Homotopic.Quotient.eq.2 ?_)).mpr h3
    exact (Path.Homotopic.trans_assoc u a a'.symm).hcomp (.refl _)
  · exact (trans_symm_of_halves (c := c) (fun _ => rfl) (fun _ => rfl) t).trans
      (congrArg c (by simp [AffineMap.lineMap_apply]))

/-- **Round dual circles** are near when the core of their band bounds. -/
theorem Cut.Dual.IsRound.near {K : Cut F} {a a' : K.Dual} {B : ℝ × ℝ → K.base} (h : a.IsRound a' B)
    {X : Body K.base} (hX : X.Normal) (hb : X.Bounds (h.isAnnularBand.parallel 0)) :
    a.Near X a' := by
  refine Cut.Dual.near_of_curve hX hb ((h.disc_zero true).symm) ((h.disc_zero false).symm)
    (fun t ht => ?_) fun t ht => ?_
  · rw [h.arc]
    exact ⟨(t, 0), ⟨ht, rfl⟩, rfl⟩
  · rw [h.arc']
    exact ⟨(t, 0), ⟨ht, rfl⟩, rfl⟩

/-- The parallel circles of a band bound together. -/
theorem Body.Bounds.parallel {V : Body F} {b : ℝ × ℝ → F} {hb : IsAnnularBand (𝓡 2) b} {s : ℝ}
    (h : V.Bounds (hb.parallel s)) (s' : ℝ) : V.Bounds (hb.parallel s') := by
  obtain ⟨g, hg, hgs⟩ := Body.bounds_iff.1 h
  let H : C(ℝ × ℝ, F) := ⟨fun p => b (p.2, (1 - p.1) * s + p.1 * s'),
    hb.contMDiff.continuous.comp (by fun_prop)⟩
  have h0 : (fun t => H (0, t)) = (hb.parallel s).toFun := funext fun t => congrArg b (by simp)
  have h1 : (fun t => H (1, t)) = (hb.parallel s').toFun := funext fun t => congrArg b (by simp)
  exact Body.bounds_iff.2 ⟨g, hg, h1 ▸ LoopRepresents.of_homotopy
    (fun _ t => hb.periodic t _) (h0.symm ▸ hgs)⟩

/-- A circle off the circle of a cut that bounds after surgery bounds before it. -/
theorem Cut.Adds.bounds_of_bounds {K : Cut F} {V : Body K.base} {V' : Body F}
    {δ : SimpleClosedCurve (𝓡 2) F} (h : K.Adds V δ K.curve.range V') (hV : V.Normal)
    {γ : SimpleClosedCurve (𝓡 2) F} {γ' : SimpleClosedCurve (𝓡 2) K.base}
    (hγ : Disjoint γ.range K.curve.range) (hγ' : ∀ t, γ' t = K.cap.toFun (γ t))
    (hb : V.Bounds γ') : V'.Bounds γ := by
  have hoff : ∀ t, γ t ∉ K.curve.range := fun t => Set.disjoint_left.1 hγ ⟨t, rfl⟩
  obtain ⟨u, hu⟩ := K.exists_path K.notMem (hoff 0)
  let l : Path (γ 0) (γ 0) := ⟨⟨fun t => γ t, γ.contMDiff_toFun.continuous.comp
    continuous_subtype_val⟩, by simp, by simpa using γ.periodic 0⟩
  obtain ⟨u', hu'⟩ := K.exists_image u hu
  obtain ⟨l', hl'⟩ := K.exists_image l fun t => hoff t
  refine ⟨u, l, fun _ => rfl, (h.mem_iff _ ((u'.trans l').trans u'.symm) ?_ ?_).2 ?_⟩
  · exact Path.trans_mem (s := K.curve.rangeᶜ) (Path.trans_mem hu fun t => hoff t)
      (Path.symm_mem hu)
  · exact trans_apply_of_forall (trans_apply_of_forall hu' hl') fun t => hu' _
  · exact (Body.bounds_iff_tied_mem hV l' (Path.segment 0 (0 + 1)) (fun t => (hl' t).trans (by
      rw [hγ']
      simp [l, AffineMap.lineMap_apply])) u').1 hb

/-- A shift of a part of a band. -/
theorem image_shift {X : Type*} (f : ℝ × ℝ → X) {R : Set ℝ} {s : ℝ} :
    f '' (R ×ˢ {s}) = (fun q : ℝ × ℝ => f (q.1, q.2 + s)) '' (R ×ˢ {0}) := by
  ext y
  simp

variable {K K' : Cut F} {L' : Cut K.base} {L : Cut K'.base} {h : Diffeo L'.base L.base}
  {B : ℝ × ℝ → L.base} {m m' : K'.Dual} {μ μ' : L'.Dual}

section Stacked

variable (hS : K.IsStacked K' L' L h B) (hm : m.IsCarried μ) (hm' : m'.IsCarried μ')
  (ha : m.arc = L.cap.invFun '' (B '' (Icc 0 (1 / 2) ×ˢ {-1})))
  (ha' : m'.arc = L.cap.invFun '' (B '' (Icc (1 / 2) 1 ×ˢ {-1})))
include hS hm hm' ha ha'

/-- The two dual circles of the second handle along the band are in round position before the first
handle is added. -/
theorem Cut.IsStacked.isRound : μ.IsRound μ' fun q => h.symm (B (q.1, q.2 + -1)) where
  isAnnularBand := (Surface.DehnLickorish.isAnnularBand_parallel hS.isAnnularBand
    (-1)).diffeomorph_comp h.symm.toDiffeomorph
  notMem := by
    rintro ⟨q, hq⟩
    refine (hS.range_subset ⟨(q.1, q.2 + -1), rfl⟩).1 ?_
    rw [← h.map_point, ← hq]
    exact (h.toDiffeomorph.apply_symm_apply _).symm
  disc₁ := (hS.eventually_disc' true).mono fun v hv => by
    refine (h.toDiffeomorph.symm_apply_apply _).symm.trans (congrArg h.symm (hv.trans ?_))
    exact congrArg B (by simp [foot, add_comm])
  disc₂ := (hS.eventually_disc' false).mono fun v hv => by
    refine (h.toDiffeomorph.symm_apply_apply _).symm.trans (congrArg h.symm (hv.trans ?_))
    exact congrArg B (by simp [foot, add_comm])
  arc := (hS.arc_round hm ha).trans (image_shift _)
  arc' := (hS.arc_round hm' ha').trans (image_shift _)

/-- The two dual circles of the second handle along the band are disjoint. -/
theorem Cut.IsStacked.disjoint_halves : Disjoint m.curve.range m'.curve.range := by
  refine Set.disjoint_left.2 fun x hx hx' => Set.disjoint_left.1
    (hS.isRound hm hm' ha ha').disjoint ?_ (hm'.image_curve.subset ⟨x, hx', rfl⟩)
  exact hm.image_curve.subset ⟨x, hx, rfl⟩

end Stacked

variable {C : Type u} [Category.{v} C] {T : BendTheory C}
  {ε : ∀ {F : BasedSurface} (P : T.Pair F), T.obj P ≅ T.obj P}

/-- **The two halves of a band that bounds** give the same birth of the second handle, before and
after the first one is added. -/
theorem BendTheory.CommutesUpTo.birth_eq_of_round (hT : T.CommutesUpTo ε)
    (hS : K.IsStacked K' L' L h B) (hm : m.IsCarried μ) (hm' : m'.IsCarried μ')
    (ha : m.arc = L.cap.invFun '' (B '' (Icc 0 (1 / 2) ×ˢ {-1})))
    (ha' : m'.arc = L.cap.invFun '' (B '' (Icc (1 / 2) 1 ×ˢ {-1}))) (P : T.Pair L'.base)
    (hP : (T.upper (T.move h P)).Bounds (hS.isAnnularBand.parallel 0)) :
    T.birth L' μ P = T.birth L' μ' P ∧
      T.birth K' m (T.sum L (T.move h P)) = T.birth K' m' (T.sum L (T.move h P)) := by
  have hr := hS.isRound hm hm' ha ha'
  refine ⟨hT.birth_eq_of_isRound hr (hr.near (T.normal_upper _) ?_),
    hT.birth_eq_of_disjoint (hS.disjoint_halves hm hm' ha ha') ?_⟩
  · have h1 := hP.parallel (-1)
    rw [T.upper_move] at h1
    refine (Body.bounds_map_iff (T.normal_upper _) h ?_).1 h1
    refine (range_comp _ _).symm.trans (congrArg range (funext fun t => ?_))
    exact (h.toDiffeomorph.apply_symm_apply _).trans (congrArg B (by simp))
  · obtain ⟨c, hcL, hc⟩ := exists_curve_invFun L.cap (hS.isAnnularBand.parallel (-1))
      (Set.disjoint_left.2 fun z hz ⟨t, ht⟩ => hS.apply_notMem (q := (t, -1)) (by simp)
        (mem_of_eq_of_mem ht hz))
    have hct : ∀ t, c t = L.cap.invFun (B (t, -1)) := fun t =>
      (L.cap.leftInvOn fun h' => Set.disjoint_left.1 hcL ⟨t, rfl⟩ h').symm.trans
        (congrArg L.cap.invFun (hc t).symm)
    refine Cut.Dual.near_of_curve (T.normal_upper _) ((T.adds_upper_sum L _).bounds_of_bounds
      (T.normal_upper _) hcL hc (hP.parallel (-1))) ?_ ?_ (fun t ht => ?_) fun t ht => ?_
    · exact (hct 0).trans ((hS.isBelow true).self_of_nhds.trans (by simp [Cut.foot])).symm
    · exact (hct _).trans ((hS.isBelow false).self_of_nhds.trans (by simp [Cut.foot])).symm
    · rw [ha, hct]
      exact ⟨_, ⟨(t, -1), ⟨ht, rfl⟩, rfl⟩, rfl⟩
    · rw [ha', hct]
      exact ⟨_, ⟨(t, -1), ⟨ht, rfl⟩, rfl⟩, rfl⟩

end FurtherProofs.FloerNaturality

end
