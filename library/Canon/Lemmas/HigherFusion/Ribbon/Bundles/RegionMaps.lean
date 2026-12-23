import Canon.Lemmas.Analysis.TangentConeDerivative
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.PullBack
import Canon.Lemmas.HigherFusion.Ribbon.Strata.Operators

/-!
# Regions of `ℝ³` as families of framed manifolds with walls

The regions of `ℝ³` with horizontal walls are families of manifolds with walls, framed by the
identity, and the framed maps of regions are the framed maps of these families.

## Main definitions

* `HigherFusion.Region.family`: the family of manifolds given by a family of regions.
* `HigherFusion.Region.IsBoundedManifold`: the regions that are bounded manifolds with walls.

## Main results

* `HigherFusion.Region.isFramedMap_unzip_iff`: the two notions of framed maps agree.
-/

open Set Filter Topology
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion.Region

open ParameterSpace (cube IsSmooth isSmooth_fst)

variable {P : ParameterSpace} {i j : ℕ}

/-- The family of framed manifolds with walls given by a family of regions of `ℝ³`. -/
abbrev family (R : Region P) : FramedFamily P where
  dim := 3
  space := R.space
  wall := R.space ∩ R.wall
  frame := R.space.indicator 1

/-- A family of regions that is a fibre bundle of bounded manifolds with horizontal walls. -/
structure IsBoundedManifold (R : Region P) : Prop where
  isManifold : R.family.IsManifold univ
  isFibreBundle : R.family.IsFibreBundle univ
  wallPlane_eq : ∀ x ∈ R.space, x ∈ R.wall → R.family.wallPlane x = {v | v 2 = 0}
  box_eq : R.box = univ
  bounded : ∀ K : Set P.Point, IsCompact K → ∃ L : Set (Fin 3 → ℝ), IsCompact L ∧
    ∀ x ∈ R.space, x.2 ∈ K → x.1 ∈ L

/-- The family over the cube given by a part of the product of the cube with a region. -/
abbrev unzipFamily (D : Region P) (U : Set (P.prod (cube j)).Space) :
    FramedFamily (P.prod (cube j)) :=
  (D.family.pull Prod.fst).inter U

/-- The set `U` is an open part of the product of the cube with a region. -/
def IsOpenPart (D : Region P) (U : Set (P.prod (cube j)).Space) : Prop :=
  ∃ O, IsOpen O ∧ U = O ∩ {x | (x.1, x.2.1) ∈ D.space ∧ ∀ k, x.2.2 k ∈ Icc 0 1}

variable {D E : Region P} {U S : Set (P.prod (cube j)).Space} {V : Set (P.prod (cube i)).Space}

/-- Near a point of an open part it contains everything over the cube. -/
theorem IsOpenPart.eventually (hU : IsOpenPart D U) {x : (P.prod (cube j)).Space} (hx : x ∈ U) :
    ∀ᶠ z in 𝓝 x, z ∈ U ↔ (z.1, z.2.1) ∈ D.space ∧ z.2 ∈ overCube P j := by
  obtain ⟨O, hO, rfl⟩ := hU
  filter_upwards [hO.mem_nhds hx.1] with z hz
  exact and_iff_right hz

/-- Open parts of the product of the cube with a bounded manifold are families of manifolds. -/
theorem IsBoundedManifold.isManifold_unzip (hD : D.IsBoundedManifold) (hU : IsOpenPart D U) :
    (unzipFamily D U).IsManifold (overCube P j) := by
  have h := (hD.isManifold.pull (isSmooth_fst (Q := cube j))).inter (S := U) (C := overCube P j)
    fun w hw => eventually_nhdsWithin_iff.2 ((hU.eventually hw.2).mono fun z hz hzD =>
      hz.trans (and_iff_right hzD))
  rwa [preimage_univ, univ_inter] at h

/-- Parts of the product of the cube with a bounded manifold that contain everything over the
stratum are fibre bundles over the stratum. -/
theorem IsBoundedManifold.isFibreBundle_unzip (hD : D.IsBoundedManifold)
    (h : ∀ x : (P.prod (cube j)).Space, (x.1, x.2.1) ∈ D.space → (∀ k, x.2.2 k ∈ Ioc 0 1) → x ∈ U) :
    (unzipFamily D U).IsFibreBundle (overStratum P j) :=
  (hD.isFibreBundle.pull (isSmooth_fst (Q := cube j))).inter (subset_univ _) h

/-- The framing is the identity. -/
theorem unzip_frame {x : (P.prod (cube j)).Space} (hx : x ∈ (unzipFamily D U).space) :
    (unzipFamily D U).frame x = 1 :=
  (indicator_of_mem hx.2 _).trans (indicator_of_mem (s := D.space) hx.1 1)

/-- The walls are horizontal. -/
theorem IsBoundedManifold.wallPlane_unzip (hD : D.IsBoundedManifold) (hU : IsOpenPart D U)
    {x : (P.prod (cube j)).Space} (hx : x ∈ (unzipFamily D U).wall) :
    (unzipFamily D U).wallPlane x = {v | v 2 = 0} := by
  have hc : Continuous fun y : Fin 3 → ℝ => (y, x.2) := by fun_prop
  have e : 𝓝[{y | (y, x.2) ∈ (unzipFamily D U).wall}] x.1 =
      𝓝[{y | (y, x.2.1) ∈ D.family.wall}] x.1 := by
    refine nhdsWithin_eq_iff_eventuallyEq.2 (eventuallyEq_set.2 ?_)
    filter_upwards [(hc.tendsto x.1).eventually (hU.eventually hx.2)] with y hy
    exact ⟨fun h => h.1, fun h => ⟨h, hy.2 ⟨h.1, (hU.eventually hx.2).self_of_nhds.1 hx.2 |>.2⟩⟩⟩
  rw [← hD.wallPlane_eq (x.1, x.2.1) hx.1.1 hx.1.2]
  simp only [FramedFamily.wallPlane, tangentConeAt_congr e]
  rw [indicator_of_mem hx.2]

/-- A linear map takes a set onto the horizontal plane if it takes it to this plane and its first
two coordinates are onto. -/
theorem image_mulVec_eq_iff {M : Matrix (Fin 3) (Fin 3) ℝ} {T : Set (Fin 3 → ℝ)} :
    (M *ᵥ ·) '' T = {v | v 2 = 0} ↔ (∀ v ∈ T, (M *ᵥ v) 2 = 0) ∧
      ∀ w : Fin 3 → ℝ, ∃ v ∈ T, (M *ᵥ v) 0 = w 0 ∧ (M *ᵥ v) 1 = w 1 := by
  refine ⟨fun h => ⟨fun v hv => h.le (mem_image_of_mem _ hv), fun w => ?_⟩, fun ⟨h, h'⟩ => ?_⟩
  · obtain ⟨v, hv, hw⟩ := h.ge (show Function.update w 2 0 2 = 0 from Function.update_self ..)
    exact ⟨v, hv, (congrFun hw 0).trans (Function.update_of_ne (by decide) ..),
      (congrFun hw 1).trans (Function.update_of_ne (by decide) ..)⟩
  · refine Subset.antisymm (image_subset_iff.2 h) fun w hw => ?_
    obtain ⟨v, hv, h0, h1⟩ := h' w
    refine ⟨v, hv, funext fun k => ?_⟩
    fin_cases k
    exacts [h0, h1, (h v hv).trans hw.symm]

variable {ρ : (Fin j → ℝ) → Fin i → ℝ} {C : Set (P.prod (cube j)).Point}
  {f : (P.prod (cube j)).Space → Fin 3 → ℝ}
  {F : (P.prod (cube j)).Space → unitInterval → Matrix (Fin 3) (Fin 3) ℝ}

/-- **The framed maps of regions are the framed maps of the families that they give.** -/
theorem isFramedMap_unzip_iff (hD : D.IsBoundedManifold) (hE : E.IsBoundedManifold)
    (hU : IsOpenPart D U) (hV : IsOpenPart E V) (hC : IsClosed C)
    (hS : ∃ O, IsOpen O ∧ U ∩ {x | x.2 ∈ C} = O ∩ (resolved D S).space) :
    IsFramedMap (resolved D S) ((resolved E V).pull (Prod.map id ρ)) (U ∩ {x | x.2 ∈ C}) f F ↔
      (unzipFamily D U).IsFramedMap (unzipFamily E V) (Prod.map id ρ) C f F := by
  have hUD : ∀ x ∈ U, x ∈ (unzipFamily D U).space := fun x hx =>
    ⟨((hU.eventually hx).self_of_nhds.1 hx).1, hx⟩
  have e : {x ∈ (unzipFamily D U).space | x.2 ∈ C} = U ∩ {x | x.2 ∈ C} :=
    Set.ext fun x => ⟨fun hx => ⟨hx.1.2, hx.2⟩, fun hx => ⟨hUD x hx.1, hx.2⟩⟩
  have hbox : ∀ {A : Region P} {k : ℕ} (x : (P.prod (cube k)).Space), A.IsBoundedManifold →
      (x.1, x.2.1) ∈ A.box := fun x hA => hA.box_eq.ge (mem_univ _)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine ⟨fun w hw => h.eq_zero w fun hwU => hw (e.ge hwU), fun w hw hwC =>
      h.mapsTo w ⟨hw.2, hwC⟩, ?_, ?_, fun w hw hwC => ⟨_, (h.hasFDerivWithinAt w ⟨hw.2, hwC⟩).mono
        fun y hy => ?_, fun v _ => ?_⟩, fun w hw hwC => h.det_pos w ⟨hw.2, hwC⟩,
      fun w hw hwC => h.frame_one w ⟨hw.2, hwC⟩, fun w hw hwC hd => ?_, fun w hw hwC => ?_,
      fun K hK hKc => ?_⟩
    · rw [e]
      exact h.contDiffOn
    · rw [e]
      exact h.continuousOn
    · obtain ⟨O, -, hO⟩ := hS
      exact (hO.le ⟨hy.2, hwC⟩).2
    · have hm : (f w, Prod.map id ρ w.2) ∈ (unzipFamily E V).space := h.mapsTo w ⟨hw.2, hwC⟩
      rw [unzip_frame hw, unzip_frame hm, Matrix.one_mulVec, Matrix.one_mulVec]
      exact Matrix.toLin'_apply _ v
    · have hm := h.mapsTo w ⟨hw.2, hwC⟩
      have hs := h.singular w ⟨hw.2, hwC⟩ hd
      have hm' : (f w, Prod.map id ρ w.2) ∈ (unzipFamily E V).wall := ⟨⟨hm.1, hs.1⟩, hm.2⟩
      refine ⟨hm', ?_⟩
      rw [hE.wallPlane_unzip hV hm', ← image_univ, image_mulVec_eq_iff]
      exact ⟨fun v _ => hs.2 v, fun v => by
        simpa only [mem_univ, true_and] using h.submersion w ⟨hw.2, hwC⟩ v⟩
    · have hm := h.mapsTo w ⟨hw.2, hwC⟩
      have hs := h.cut w ⟨hw.2, hwC⟩ hw.1.2
      have hm' : (f w, Prod.map id ρ w.2) ∈ (unzipFamily E V).wall := ⟨⟨hm.1, hs.1⟩, hm.2⟩
      refine ⟨hm', ?_⟩
      rw [hE.wallPlane_unzip hV hm', hD.wallPlane_unzip hU hw, image_mulVec_eq_iff]
      exact hs.2
    · have hT : IsCompact (Prod.snd '' K) := hKc.image continuous_snd
      obtain ⟨L, hL, hLD⟩ := hD.bounded _ (hT.image continuous_fst)
      refine (congrArg IsCompact (Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩)).mp
        (h.proper (L ×ˢ (Prod.snd '' K)) (fun x _ => hbox x hD) (hL.prod hT) K
          (fun x hx => (hK hx).1) hKc)
      · exact ⟨hUD x hx.1.1, hx.1.2, hx.2.2⟩
      · have hxK := mem_image_of_mem Prod.snd hx.2.2
        exact ⟨⟨hx.1.2, hx.2.1⟩, ⟨hLD (x.1, x.2.1) hx.1.1 (mem_image_of_mem Prod.fst hxK), hxK⟩,
          hx.2.2⟩
  · have hd : ∀ x ∈ U ∩ {x | x.2 ∈ C}, HasFDerivWithinAt (fun y => f (y, x.2))
        (Matrix.toLin' (F x 0)).toContinuousLinearMap {y | (y, x.2) ∈ (resolved D S).space}
          x.1 := by
      intro x hx
      obtain ⟨L, hL, hL'⟩ := h.hasFDerivWithinAt x (hUD x hx.1) hx.2
      have H := hL.congr_of_tangentConeAt (L' := (Matrix.toLin' (F x 0)).toContinuousLinearMap)
        fun v hv => by
          have := hL' v hv
          rwa [unzip_frame (hUD x hx.1), unzip_frame (h.mapsTo x (hUD x hx.1) hx.2),
            Matrix.one_mulVec, Matrix.one_mulVec] at this
      obtain ⟨O, hO, hUO⟩ := hS
      have ht : {y | (y, x.2) ∈ O} ∈ 𝓝 x.1 := (hO.preimage (by fun_prop)).mem_nhds (hUO.le hx).1
      refine (hasFDerivWithinAt_inter ht).1 (H.mono fun y hy => hUD _ (hUO.ge ⟨hy.2, hy.1⟩).1)
    refine ⟨hS, fun w hw => h.eq_zero w fun hwU => hw (e.le hwU), fun w hw =>
      h.mapsTo w (hUD w hw.1) hw.2, ?_, ?_, hd, fun w hw => h.det_pos w (hUD w hw.1) hw.2,
      fun w hw => h.frame_one w (hUD w hw.1) hw.2, fun w hw => ?_, fun w hw hdet => ?_,
      fun w hw hwD => ?_, fun L _ hLc => ?_, fun L _ hLc K hK hKc => ?_⟩
    · rw [← e]
      exact h.contDiffOn
    · rw [← e]
      exact h.continuousOn
    · by_cases hdet : (F w 0).det = 0
      · obtain ⟨hm, hr⟩ := h.singular w (hUD w hw.1) hw.2 hdet
        rw [hE.wallPlane_unzip hV hm, ← image_univ, image_mulVec_eq_iff] at hr
        simpa only [mem_univ, true_and] using hr.2
      · intro v
        refine ⟨(F w 0)⁻¹ *ᵥ v, ?_⟩
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit hdet), Matrix.one_mulVec]
        exact ⟨rfl, rfl⟩
    · obtain ⟨hm, hr⟩ := h.singular w (hUD w hw.1) hw.2 hdet
      rw [hE.wallPlane_unzip hV hm, ← image_univ, image_mulVec_eq_iff] at hr
      exact ⟨hm.1.2, fun v => hr.1 v (mem_univ v)⟩
    · have hw' : w ∈ (unzipFamily D U).wall := ⟨⟨(hUD w hw.1).1, hwD⟩, hw.1⟩
      obtain ⟨hm, hr⟩ := h.wall w hw' hw.2
      rw [hE.wallPlane_unzip hV hm, hD.wallPlane_unzip hU hw', image_mulVec_eq_iff] at hr
      exact ⟨hm.1.2, hr⟩
    · have hT : IsCompact (Prod.snd '' L) := hLc.image continuous_snd
      obtain ⟨K, hK, hKE⟩ := hE.bounded _ (hT.image continuous_fst)
      refine ⟨K ×ˢ (Prod.snd '' L), fun x _ => hbox (x.1, Prod.map id ρ x.2) hE, hK.prod hT,
        fun x hx hxL => ?_⟩
      have hxL := mem_image_of_mem Prod.snd hxL
      have hxE := (h.mapsTo x (hUD x hx.1) hx.2).1
      exact ⟨hKE (f x, x.2.1) hxE (mem_image_of_mem Prod.fst hxL), hxL⟩
    · have := P.t2Space
      refine (congrArg IsCompact (Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩)).mp
        (hLc.inter (h.proper (K ∩ {z | z.2 ∈ C}) (fun z hz => ⟨hK hz.1, hz.2⟩)
          (hKc.inter_right (hC.preimage continuous_snd))))
      · exact ⟨⟨hx.2.1.2, hx.2.2.1⟩, hx.1, hx.2.2.2.1⟩
      · exact ⟨hx.2.1, hUD x hx.1.1, hx.1.2, hx.2.2, hx.1.2⟩

/-- The framed maps over the cube of open parts of regions are the framed maps of the families that
they give. -/
theorem isFramedMap_unzip_iff_id {V : Set (P.prod (cube j)).Space} (hD : D.IsBoundedManifold)
    (hE : E.IsBoundedManifold) (hU : IsOpenPart D U) (hV : IsOpenPart E V) :
    IsFramedMap (resolved D U) (resolved E V) U f F ↔
      (unzipFamily D U).IsFramedMap (unzipFamily E V) id (overCube P j) f F := by
  have hUC : ∀ x ∈ U, (x.1, x.2.1) ∈ D.space ∧ x.2 ∈ overCube P j := fun x hx =>
    (hU.eventually hx).self_of_nhds.1 hx
  have e : U ∩ {x | x.2 ∈ overCube P j} = U := inter_eq_left.2 fun x hx => (hUC x hx).2
  have h := isFramedMap_unzip_iff (S := U) (ρ := id) (f := f) (F := F) hD hE hU hV
    (isClosed_overCube P j) ⟨univ, isOpen_univ, e.trans ((univ_inter _).trans
      (inter_eq_right.2 fun x hx => (hUC x hx).1)).symm⟩
  rwa [e] at h

end HigherFusion.Region

end
