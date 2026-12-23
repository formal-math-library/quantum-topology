import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Basic

/-!
# Framed maps of families of manifolds with walls

Framed maps of families of manifolds with walls compose, restrict to parts of the parameters and to
open parts of the manifolds, and pull back along smooth maps of the parameters.

## Main results

* `HigherFusion.FramedFamily.IsFramedMap.id`, `HigherFusion.FramedFamily.IsFramedMap.comp`
* `HigherFusion.FramedFamily.IsFramedMap.mono`, `HigherFusion.FramedFamily.IsFramedMap.inter`
* `HigherFusion.FramedFamily.IsFramedMap.pull`, `HigherFusion.FramedFamily.IsFramedMap.pullOn`
-/

open Set Filter Topology
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion

variable {Q Q' Q'' : ParameterSpace}

namespace FramedFamily

variable {W : FramedFamily Q} {W' : FramedFamily Q'} {W'' : FramedFamily Q''}
  {ρ : Q.Point → Q'.Point} {ρ' : Q'.Point → Q''.Point} {C D : Set Q.Point} {C' : Set Q'.Point}
  {f : Q.Points W.dim → Fin W'.dim → ℝ} {g : Q'.Points W'.dim → Fin W''.dim → ℝ}
  {F : Q.Points W.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ}
  {G : Q'.Points W'.dim → unitInterval → Matrix (Fin 3) (Fin 3) ℝ}

/-- An open part of a family is open in every fibre. -/
theorem slice_mem_nhdsWithin {S : Set (Q.Points W.dim)}
    (hS : ∀ w ∈ W.space ∩ S, ∀ᶠ z in 𝓝[W.space] w, z ∈ S ↔ z.2 ∈ C) {w : Q.Points W.dim}
    (hw : w ∈ W.space ∩ S) : {y | (y, w.2) ∈ S} ∈ 𝓝[{y | (y, w.2) ∈ W.space}] w.1 := by
  have hC : w.2 ∈ C := ((hS w hw).self_of_nhdsWithin hw.1).1 hw.2
  have ht : Tendsto (fun y => (y, w.2)) (𝓝[{y | (y, w.2) ∈ W.space}] w.1) (𝓝[W.space] w) :=
    (continuous_id.prodMk continuous_const).continuousWithinAt.tendsto_nhdsWithin fun _ h => h
  filter_upwards [ht.eventually (hS w hw)] with y hy
  exact hy.2 hC

/-- The tangent spaces of an open part. -/
theorem tangent_inter {S : Set (Q.Points W.dim)}
    (hS : ∀ w ∈ W.space ∩ S, ∀ᶠ z in 𝓝[W.space] w, z ∈ S ↔ z.2 ∈ C) {w : Q.Points W.dim}
    (hw : w ∈ W.space ∩ S) : (W.inter S).tangent w = W.tangent w :=
  tangentConeAt_congr (nhdsWithin_inter_of_mem' (slice_mem_nhdsWithin hS hw))

/-- The tangent planes of the walls of an open part. -/
theorem wallPlane_inter {S : Set (Q.Points W.dim)}
    (hS : ∀ w ∈ W.space ∩ S, ∀ᶠ z in 𝓝[W.space] w, z ∈ S ↔ z.2 ∈ C) (hW : W.wall ⊆ W.space)
    {w : Q.Points W.dim} (hw : w ∈ W.space ∩ S) : (W.inter S).wallPlane w = W.wallPlane w := by
  have h := nhdsWithin_mono w.1 (fun y (hy : (y, w.2) ∈ W.wall) => hW hy)
    (slice_mem_nhdsWithin hS hw)
  exact congrArg₂ (fun A V => (A *ᵥ ·) '' V) (indicator_of_mem hw.2 W.frame)
    (tangentConeAt_congr (nhdsWithin_inter_of_mem' h))

namespace IsFramedMap

/-- Framed maps are continuous. -/
theorem continuousOn_map (hf : W.IsFramedMap W' ρ C f F) :
    ContinuousOn f {w ∈ W.space | w.2 ∈ C} := by
  have e : ∀ w : Q.Points W.dim, Q.ofVec (Q.toVec w) = w := fun w =>
    Prod.ext rfl (Q.retract_vec w.2)
  refine (hf.contDiffOn.continuousOn.comp (f := Q.toVec) (continuous_fst.prodMk
    (Q.continuous_vec.comp' continuous_snd)).continuousOn fun w hw => ?_).congr fun w _ =>
      congrArg f (e w).symm
  exact (congrArg (· ∈ {w ∈ W.space | w.2 ∈ C}) (e w)).mpr hw

/-- The identity is a framed map. -/
theorem id (W : FramedFamily Q) (C : Set Q.Point) (hW : W.wall ⊆ W.space) :
    W.IsFramedMap W _root_.id C ({w ∈ W.space | w.2 ∈ C}.indicator Prod.fst)
      ({w ∈ W.space | w.2 ∈ C}.indicator 1) := by
  set S : Set (Q.Points W.dim) := {w ∈ W.space | w.2 ∈ C}
  have hψ : ∀ w ∈ S, S.indicator Prod.fst w = w.1 := fun w hw => indicator_of_mem hw _
  have hF : ∀ w ∈ S, S.indicator 1 w = (1 : unitInterval → Matrix (Fin 3) (Fin 3) ℝ) :=
    fun w hw => indicator_of_mem hw _
  have hm : ∀ V : Set (Fin 3 → ℝ), ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ·) '' V = V := fun V => by
    simp only [Matrix.one_mulVec, image_id']
  constructor
  case eq_zero =>
    exact fun w hw => ⟨indicator_of_notMem (s := S) hw _, indicator_of_notMem (s := S) hw _⟩
  case mapsTo => exact fun w hw hC => (hψ w ⟨hw, hC⟩).symm ▸ hw
  case contDiffOn => exact contDiff_fst.contDiffOn.congr fun v hv => hψ _ hv
  case continuousOn =>
    exact (continuousOn_const (c := 1)).congr fun z hz => congrFun (hF _ hz.1) z.2
  case hasFDerivWithinAt =>
    intro w hw hC
    refine ⟨.id ℝ _, (hasFDerivWithinAt_id _ _).congr (fun y hy => hψ (y, w.2) ⟨hy, hC⟩)
      (hψ w ⟨hw, hC⟩), fun v _ => ?_⟩
    rw [hψ w ⟨hw, hC⟩, hF w ⟨hw, hC⟩]
    exact (Matrix.one_mulVec _).symm
  case det_pos =>
    intro w hw hC t _
    rw [hF w ⟨hw, hC⟩]
    exact zero_lt_one.trans_eq Matrix.det_one.symm
  case frame_one => exact fun w hw hC => congrFun (hF w ⟨hw, hC⟩) 1
  case singular =>
    intro w hw hC hd
    rw [hF w ⟨hw, hC⟩] at hd
    exact absurd ((Matrix.det_one (R := ℝ) (n := Fin 3)).symm.trans hd) one_ne_zero
  case wall =>
    intro w hw hC
    rw [hψ w ⟨hW hw, hC⟩, hF w ⟨hW hw, hC⟩]
    exact ⟨hw, hm _⟩
  case proper =>
    intro K hK hKc
    refine (congrArg IsCompact (Set.ext fun w => ⟨fun hw => ?_, fun hw => ?_⟩)).mp hKc
    · exact ⟨(hK hw).1, (hK hw).2, (hψ w (hK hw)).symm ▸ hw⟩
    · have := hw.2.2
      rwa [hψ w ⟨hw.1, hw.2.1⟩] at this

/-- The composite of two framed maps is a framed map. -/
theorem comp (hf : W.IsFramedMap W' ρ C f F) (hg : W'.IsFramedMap W'' ρ' C' g G)
    (hρ : ParameterSpace.IsSmooth ρ) (h : MapsTo ρ C C') (hW : W.wall ⊆ W.space) :
    W.IsFramedMap W'' (ρ' ∘ ρ) C ({w ∈ W.space | w.2 ∈ C}.indicator fun w => g (f w, ρ w.2))
      ({w ∈ W.space | w.2 ∈ C}.indicator fun w t => G (f w, ρ w.2) t * F w t) := by
  set S : Set (Q.Points W.dim) := {w ∈ W.space | w.2 ∈ C} with hS
  have hψ : ∀ w ∈ S, S.indicator (fun w => g (f w, ρ w.2)) w = g (f w, ρ w.2) :=
    fun w hw => indicator_of_mem hw _
  have hF : ∀ w ∈ S, S.indicator (fun w t => G (f w, ρ w.2) t * F w t) w =
      fun t => G (f w, ρ w.2) t * F w t := fun w hw => indicator_of_mem hw _
  have hT : ContinuousOn (fun w : Q.Points W.dim => ((f w, ρ w.2) : Q'.Points W'.dim)) S :=
    hf.continuousOn_map.prodMk (hρ.continuous.comp' continuous_snd).continuousOn
  have hcomp : ∀ (A B : Matrix (Fin 3) (Fin 3) ℝ) (V : Set (Fin 3 → ℝ)),
      (A *ᵥ ·) '' ((B *ᵥ ·) '' V) = ((A * B) *ᵥ ·) '' V := fun A B V => by
    simp only [image_image, Matrix.mulVec_mulVec]
  have hrange : ∀ A B : Matrix (Fin 3) (Fin 3) ℝ,
      range ((A * B) *ᵥ ·) = (A *ᵥ ·) '' range (B *ᵥ ·) := fun A B => by
    rw [← image_univ, ← image_univ, hcomp]
  constructor
  case eq_zero =>
    exact fun w hw => ⟨indicator_of_notMem (s := S) hw _, indicator_of_notMem (s := S) hw _⟩
  case mapsTo => exact fun w hw hC => (hψ w ⟨hw, hC⟩).symm ▸ hg.mapsTo _ (hf.mapsTo w hw hC) (h hC)
  case contDiffOn =>
    have hρ' : ContDiff ℝ ∞ fun v : (Fin W.dim → ℝ) × Q.Vec => Q'.vec (ρ (Q.retract v.2)) :=
      ContDiff.comp (g := fun v => Q'.vec (ρ (Q.retract v))) hρ contDiff_snd
    have e : ∀ v : (Fin W.dim → ℝ) × Q.Vec, Q'.ofVec (f (Q.ofVec v), Q'.vec (ρ (Q.retract v.2))) =
        (f (Q.ofVec v), ρ (Q.retract v.2)) := fun v => Prod.ext rfl (Q'.retract_vec _)
    refine (hg.contDiffOn.comp (hf.contDiffOn.prodMk hρ'.contDiffOn) fun v hv => ?_).congr
      fun v hv => (hψ _ hv).trans (congrArg g (e v).symm)
    exact (congrArg (· ∈ {w ∈ W'.space | w.2 ∈ C'}) (e v)).mpr ⟨hf.mapsTo _ hv.1 hv.2, h hv.2⟩
  case continuousOn =>
    refine ((hg.continuousOn.comp (f := fun z : Q.Points W.dim × unitInterval =>
      (((f z.1, ρ z.1.2) : Q'.Points W'.dim), z.2))
        ((hT.comp continuous_fst.continuousOn fun z hz => hz.1).prodMk continuous_snd.continuousOn)
          fun z hz => ⟨⟨hf.mapsTo _ hz.1.1 hz.1.2, h hz.1.2⟩, mem_univ _⟩).mul
            hf.continuousOn).congr fun z hz => congrFun (hF z.1 hz.1) z.2
  case hasFDerivWithinAt =>
    intro w hw hC
    obtain ⟨L, hL, hLf⟩ := hf.hasFDerivWithinAt w hw hC
    obtain ⟨M, hM, hMg⟩ := hg.hasFDerivWithinAt _ (hf.mapsTo w hw hC) (h hC)
    have hm : MapsTo (fun y => f (y, w.2)) {y | (y, w.2) ∈ W.space} {y | (y, ρ w.2) ∈ W'.space} :=
      fun y hy => hf.mapsTo _ hy hC
    refine ⟨M.comp L, ?_, fun v hv => ?_⟩
    · exact (HasFDerivWithinAt.comp (g := fun y => g (y, ρ w.2)) w.1 hM hL hm).congr
        (fun y hy => hψ _ ⟨hy, hC⟩) (hψ w ⟨hw, hC⟩)
    · rw [hF w ⟨hw, hC⟩, hψ w ⟨hw, hC⟩, ← Matrix.mulVec_mulVec, ← hLf v hv]
      exact hMg _ (tangentConeAt_mono hm.image_subset (hL.mapsTo_tangent_cone hv))
  case det_pos =>
    intro w hw hC t ht
    rw [hF w ⟨hw, hC⟩, Matrix.det_mul]
    exact mul_pos (hg.det_pos _ (hf.mapsTo w hw hC) (h hC) t ht) (hf.det_pos w hw hC t ht)
  case frame_one =>
    intro w hw hC
    rw [hF w ⟨hw, hC⟩]
    exact (congrArg₂ (· * ·) (hg.frame_one _ (hf.mapsTo w hw hC) (h hC))
      (hf.frame_one w hw hC)).trans (one_mul 1)
  case singular =>
    intro w hw hC hd
    rw [hF w ⟨hw, hC⟩, Matrix.det_mul, mul_eq_zero] at hd
    rw [hψ w ⟨hw, hC⟩, hF w ⟨hw, hC⟩]
    have hm := hf.mapsTo w hw hC
    by_cases hd' : (F w 0).det = 0
    · obtain ⟨hw', hr⟩ := hf.singular w hw hC hd'
      obtain ⟨hw'', hr'⟩ := hg.wall _ hw' (h hC)
      exact ⟨hw'', (hrange _ _).trans ((congrArg _ hr).trans hr')⟩
    · obtain ⟨hw'', hr⟩ := hg.singular _ hm (h hC) (hd.resolve_right hd')
      refine ⟨hw'', (hrange _ _).trans ((congrArg _ ?_).trans (image_univ.trans hr))⟩
      exact (Matrix.mulVec_surjective_iff_isUnit.2
        ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit hd'))).range_eq
  case wall =>
    intro w hw hC
    obtain ⟨hw', hr⟩ := hf.wall w hw hC
    obtain ⟨hw'', hr'⟩ := hg.wall _ hw' (h hC)
    have := hW hw
    rw [hψ w ⟨this, hC⟩, hF w ⟨this, hC⟩]
    exact ⟨hw'', (hcomp _ _ _).symm.trans ((congrArg _ hr).trans hr')⟩
  case proper =>
    intro K hK hKc
    have := Q.t2Space
    have := Q'.t2Space
    have hρc : ∀ N : ℕ, Continuous fun z : Q.Points N => ((z.1, ρ z.2) : Q'.Points N) := fun N =>
      continuous_fst.prodMk (hρ.continuous.comp' continuous_snd)
    have hA := hg.proper ((fun z => (z.1, ρ z.2)) '' K)
      (image_subset_iff.2 fun z hz => ⟨(hK hz).1, h (hK hz).2⟩) (hKc.image (hρc _))
    have hB := hf.proper _ (fun z hz => ⟨hz.2.1, ?_⟩) (((hA.image continuous_fst).prod
      (hKc.image continuous_snd)).inter_right (hA.isClosed.preimage (hρc _)))
    · refine (congrArg IsCompact (Set.ext fun w => ⟨fun hw => ?_, fun hw => ?_⟩)).mp
        (hB.of_isClosed_subset ((((hg.continuousOn_map.comp hT fun w hw =>
          ⟨hf.mapsTo w hw.1 hw.2, h hw.2⟩).prodMk continuous_snd.continuousOn).mono
            fun w hw => ⟨hw.1, hw.2.1⟩).preimage_isClosed_of_isClosed hB.isClosed hKc.isClosed)
              inter_subset_left)
      · exact ⟨hw.1.1, hw.1.2.1, (hψ w ⟨hw.1.1, hw.1.2.1⟩).symm ▸ hw.2⟩
      · have hk := hw.2.2
        rw [hψ w ⟨hw.1, hw.2.1⟩] at hk
        have hA' : ((f w, ρ w.2) : Q'.Points W'.dim) ∈ {w ∈ W'.space | w.2 ∈ C' ∧
            (g w, w.2) ∈ (fun z : Q.Points W''.dim => (z.1, ρ z.2)) '' K} :=
          ⟨hf.mapsTo w hw.1 hw.2.1, h hw.2.1, _, hk, rfl⟩
        exact ⟨⟨hw.1, hw.2.1, ⟨⟨_, hA', rfl⟩, _, hk, rfl⟩, hA'⟩, hk⟩
    · obtain ⟨y, hy, hyz⟩ := hz.1.2
      exact hyz ▸ (hK hy).2

/-- Framed maps restrict to parts of the parameters. -/
theorem mono (hf : W.IsFramedMap W' ρ C f F) (h : D ⊆ C) (hW : W.wall ⊆ W.space) :
    W.IsFramedMap W' ρ D ({w ∈ W.space | w.2 ∈ D}.indicator f)
      ({w ∈ W.space | w.2 ∈ D}.indicator F) := by
  set S : Set (Q.Points W.dim) := {w ∈ W.space | w.2 ∈ D}
  have hψ : ∀ w ∈ S, S.indicator f w = f w := fun w hw => indicator_of_mem hw _
  have hF : ∀ w ∈ S, S.indicator F w = F w := fun w hw => indicator_of_mem hw _
  have hS : ∀ w ∈ S, w ∈ {w ∈ W.space | w.2 ∈ C} := fun w hw => ⟨hw.1, h hw.2⟩
  constructor
  case eq_zero =>
    exact fun w hw => ⟨indicator_of_notMem (s := S) hw _, indicator_of_notMem (s := S) hw _⟩
  case mapsTo => exact fun w hw hD => (hψ w ⟨hw, hD⟩).symm ▸ hf.mapsTo w hw (h hD)
  case contDiffOn => exact (hf.contDiffOn.mono fun v hv => hS _ hv).congr fun v hv => hψ _ hv
  case continuousOn =>
    exact (hf.continuousOn.mono fun z hz => ⟨hS _ hz.1, hz.2⟩).congr
      fun z hz => congrFun (hF _ hz.1) z.2
  case hasFDerivWithinAt =>
    intro w hw hD
    obtain ⟨L, hL, hLf⟩ := hf.hasFDerivWithinAt w hw (h hD)
    refine ⟨L, hL.congr (fun y hy => hψ _ ⟨hy, hD⟩) (hψ w ⟨hw, hD⟩), ?_⟩
    rwa [hψ w ⟨hw, hD⟩, hF w ⟨hw, hD⟩]
  case det_pos => exact fun w hw hD => (hF w ⟨hw, hD⟩).symm ▸ hf.det_pos w hw (h hD)
  case frame_one => exact fun w hw hD => (hF w ⟨hw, hD⟩).symm ▸ hf.frame_one w hw (h hD)
  case singular =>
    intro w hw hD
    rw [hψ w ⟨hw, hD⟩, hF w ⟨hw, hD⟩]
    exact hf.singular w hw (h hD)
  case wall =>
    intro w hw hD
    rw [hψ w ⟨hW hw, hD⟩, hF w ⟨hW hw, hD⟩]
    exact hf.wall w hw (h hD)
  case proper =>
    intro K hK hKc
    refine (congrArg IsCompact (Set.ext fun w => ⟨fun hw => ?_, fun hw => ?_⟩)).mp
      (hf.proper K (fun z hz => ⟨(hK hz).1, h (hK hz).2⟩) hKc)
    · have hD : w.2 ∈ D := (hK hw.2.2).2
      exact ⟨hw.1, hD, (hψ w ⟨hw.1, hD⟩).symm ▸ hw.2.2⟩
    · exact ⟨hw.1, h hw.2.1, hψ w ⟨hw.1, hw.2.1⟩ ▸ hw.2.2⟩

/-- Framed maps pull back along squares of smooth maps of the parameters. -/
theorem pullOn {R R' : ParameterSpace} {q : R.Point → Q.Point} {q' : R'.Point → Q'.Point}
    {σ : R.Point → R'.Point} {E : Set R.Point} (hf : W.IsFramedMap W' ρ C f F)
    (hq : ParameterSpace.IsSmooth q) (h : ∀ b ∈ E, q b ∈ C ∧ q' (σ b) = ρ (q b))
    (hW : W.wall ⊆ W.space) :
    (W.pull q).IsFramedMap (W'.pull q') σ E
      ({w ∈ (W.pull q).space | w.2 ∈ E}.indicator fun w => f (w.1, q w.2))
      ({w ∈ (W.pull q).space | w.2 ∈ E}.indicator fun w => F (w.1, q w.2)) := by
  set S : Set (R.Points W.dim) := {w ∈ (W.pull q).space | w.2 ∈ E}
  have hψ : ∀ w ∈ S, S.indicator (fun w => f (w.1, q w.2)) w = f (w.1, q w.2) :=
    fun w hw => indicator_of_mem hw _
  have hF : ∀ w ∈ S, S.indicator (fun w => F (w.1, q w.2)) w = F (w.1, q w.2) :=
    fun w hw => indicator_of_mem hw _
  have hqc : ∀ N : ℕ, Continuous fun z : R.Points N => ((z.1, q z.2) : Q.Points N) := fun N =>
    continuous_fst.prodMk (hq.continuous.comp' continuous_snd)
  have hS : ∀ w ∈ S, ((w.1, q w.2) : Q.Points W.dim) ∈ {w ∈ W.space | w.2 ∈ C} := fun w hw =>
    ⟨hw.1, (h _ hw.2).1⟩
  constructor
  case eq_zero =>
    exact fun w hw => ⟨indicator_of_notMem (s := S) hw _, indicator_of_notMem (s := S) hw _⟩
  case mapsTo =>
    intro w hw hE
    change (_, q' (σ w.2)) ∈ W'.space
    rw [hψ w ⟨hw, hE⟩, (h _ hE).2]
    exact hf.mapsTo _ hw (h _ hE).1
  case contDiffOn =>
    have e : ∀ v : (Fin W.dim → ℝ) × R.Vec, Q.ofVec (v.1, Q.vec (q (R.retract v.2))) =
        (v.1, q (R.retract v.2)) := fun v => Prod.ext rfl (Q.retract_vec _)
    have hq' : ContDiff ℝ ∞ fun v : (Fin W.dim → ℝ) × R.Vec => (v.1, Q.vec (q (R.retract v.2))) :=
      contDiff_fst.prodMk (ContDiff.comp (g := fun v => Q.vec (q (R.retract v))) hq contDiff_snd)
    refine (hf.contDiffOn.comp hq'.contDiffOn fun v hv => ?_).congr
      fun v hv => (hψ _ hv).trans (congrArg f (e v).symm)
    exact (congrArg (· ∈ {w ∈ W.space | w.2 ∈ C}) (e v)).mpr (hS _ hv)
  case continuousOn =>
    exact (hf.continuousOn.comp (((hqc _).comp' continuous_fst).prodMk
      continuous_snd).continuousOn fun z hz => ⟨hS _ hz.1, hz.2⟩).congr
        fun z hz => congrFun (hF _ hz.1) z.2
  case hasFDerivWithinAt =>
    intro w hw hE
    obtain ⟨L, hL, hLf⟩ := hf.hasFDerivWithinAt _ hw (h _ hE).1
    refine ⟨L, hL.congr (fun y hy => hψ (y, w.2) ⟨hy, hE⟩) (hψ w ⟨hw, hE⟩), ?_⟩
    rw [hψ w ⟨hw, hE⟩, hF w ⟨hw, hE⟩]
    change ∀ v ∈ W.tangent (w.1, q w.2), W'.frame (f (w.1, q w.2), q' (σ w.2)) *ᵥ L v = _
    rwa [(h _ hE).2]
  case det_pos => exact fun w hw hE => (hF w ⟨hw, hE⟩).symm ▸ hf.det_pos _ hw (h _ hE).1
  case frame_one => exact fun w hw hE => (hF w ⟨hw, hE⟩).symm ▸ hf.frame_one _ hw (h _ hE).1
  case singular =>
    intro w hw hE hd
    rw [hF w ⟨hw, hE⟩] at hd
    rw [hψ w ⟨hw, hE⟩, hF w ⟨hw, hE⟩]
    change (_, q' (σ w.2)) ∈ W'.wall ∧ _ = W'.wallPlane (_, q' (σ w.2))
    rw [(h _ hE).2]
    exact hf.singular _ hw (h _ hE).1 hd
  case wall =>
    intro w hw hE
    rw [hψ w ⟨hW hw, hE⟩, hF w ⟨hW hw, hE⟩]
    change (_, q' (σ w.2)) ∈ W'.wall ∧ _ = W'.wallPlane (_, q' (σ w.2))
    rw [(h _ hE).2]
    exact hf.wall _ hw (h _ hE).1
  case proper =>
    intro K hK hKc
    have := R.t2Space
    have := Q.t2Space
    have hK' : ∀ z ∈ K, (z.1, ρ (q z.2)) ∈ W'.space ∧ q z.2 ∈ C := fun z hz =>
      ⟨(h _ (hK hz).2).2 ▸ (hK hz).1, (h _ (hK hz).2).1⟩
    have hB := hf.proper ((fun z : R.Points W'.dim => ((z.1, q z.2) : Q.Points W'.dim)) '' K)
      (image_subset_iff.2 hK') (hKc.image (hqc _))
    have hB' := ((hB.image continuous_fst).prod (hKc.image continuous_snd)).inter_right
      (hB.isClosed.preimage (hqc _))
    refine (congrArg IsCompact (Set.ext fun w => ⟨fun hw => ?_, fun hw => ?_⟩)).mp
      (hB'.of_isClosed_subset ((((hf.continuousOn_map.comp (hqc _).continuousOn fun _ h => h).prodMk
        continuous_snd.continuousOn).mono fun w hw =>
          ⟨hw.2.1, hw.2.2.1⟩).preimage_isClosed_of_isClosed hB'.isClosed hKc.isClosed)
            inter_subset_left)
    · have hE : w.2 ∈ E := (hK hw.2).2
      exact ⟨hw.1.2.1, hE, (hψ w ⟨hw.1.2.1, hE⟩).symm ▸ hw.2⟩
    · have hk := hw.2.2
      rw [hψ w ⟨hw.1, hw.2.1⟩] at hk
      have hB'' : ((w.1, q w.2) : Q.Points W.dim) ∈ {w ∈ W.space | w.2 ∈ C ∧
          (f w, w.2) ∈ (fun z : R.Points W'.dim => (z.1, q z.2)) '' K} :=
        ⟨hw.1, (h _ hw.2.1).1, _, hk, rfl⟩
      exact ⟨⟨⟨⟨_, hB'', rfl⟩, _, hk, rfl⟩, hB''⟩, hk⟩

/-- Framed maps pull back along smooth maps of the parameters. -/
theorem pull {R R' : ParameterSpace} {q : R.Point → Q.Point} {q' : R'.Point → Q'.Point}
    {σ : R.Point → R'.Point} (hf : W.IsFramedMap W' ρ C f F) (hq : ParameterSpace.IsSmooth q)
    (h : ∀ b, q b ∈ C → q' (σ b) = ρ (q b)) (hW : W.wall ⊆ W.space) :
    (W.pull q).IsFramedMap (W'.pull q') σ (q ⁻¹' C) (fun w => f (w.1, q w.2))
      fun w => F (w.1, q w.2) := by
  have := hf.pullOn (σ := σ) (q' := q') hq (fun b (hb : q b ∈ C) => ⟨hb, h b hb⟩) hW
  rwa [indicator_eq_self.2 fun w hw => ?_, indicator_eq_self.2 fun w hw => ?_] at this
  · exact by_contra fun h => hw (hf.eq_zero _ h).2
  · exact by_contra fun h => hw (hf.eq_zero _ h).1

/-- Framed maps restrict to open parts that correspond to each other. -/
theorem inter (hf : W.IsFramedMap W' ρ C f F) {S : Set (Q.Points W.dim)}
    {S' : Set (Q'.Points W'.dim)}
    (hS : ∀ w ∈ W.space ∩ S, ∀ᶠ z in 𝓝[W.space] w, z ∈ S ↔ z.2 ∈ D)
    (hS' : ∀ w ∈ W'.space ∩ S', ∀ᶠ z in 𝓝[W'.space] w, z ∈ S' ↔ z.2 ∈ C')
    (h : ∀ w ∈ W.space, w.2 ∈ C → (w ∈ S ↔ (f w, ρ w.2) ∈ S')) (hW : W.wall ⊆ W.space)
    (hW' : W'.wall ⊆ W'.space) :
    (W.inter S).IsFramedMap (W'.inter S') ρ C (S.indicator f) (S.indicator F) := by
  have hψ : ∀ w ∈ S, S.indicator f w = f w := fun w hw => indicator_of_mem hw _
  have hF : ∀ w ∈ S, S.indicator F w = F w := fun w hw => indicator_of_mem hw _
  have hm : ∀ w ∈ W.space ∩ S, w.2 ∈ C → (f w, ρ w.2) ∈ W'.space ∩ S' := fun w hw hC =>
    ⟨hf.mapsTo w hw.1 hC, (h w hw.1 hC).1 hw.2⟩
  constructor
  case eq_zero =>
    intro w hw
    by_cases hwS : w ∈ S
    · rw [hψ w hwS, hF w hwS]
      exact hf.eq_zero w fun h => hw ⟨⟨h.1, hwS⟩, h.2⟩
    · exact ⟨indicator_of_notMem hwS _, indicator_of_notMem hwS _⟩
  case mapsTo => exact fun w hw hC => (hψ w hw.2).symm ▸ hm w hw hC
  case contDiffOn =>
    exact (hf.contDiffOn.mono fun v hv => ⟨hv.1.1, hv.2⟩).congr fun v hv => hψ _ hv.1.2
  case continuousOn =>
    exact (hf.continuousOn.mono fun z hz => ⟨⟨hz.1.1.1, hz.1.2⟩, hz.2⟩).congr
      fun z hz => congrFun (hF _ hz.1.1.2) z.2
  case hasFDerivWithinAt =>
    intro w hw hC
    obtain ⟨L, hL, hLf⟩ := hf.hasFDerivWithinAt w hw.1 hC
    refine ⟨L, (hL.mono fun y hy => hy.1).congr (fun y hy => hψ (y, w.2) hy.2) (hψ w hw.2), ?_⟩
    rw [hψ w hw.2, hF w hw.2, tangent_inter hS hw]
    simp only [indicator_of_mem hw.2, indicator_of_mem (hm w hw hC).2]
    exact hLf
  case det_pos => exact fun w hw hC => (hF w hw.2).symm ▸ hf.det_pos w hw.1 hC
  case frame_one => exact fun w hw hC => (hF w hw.2).symm ▸ hf.frame_one w hw.1 hC
  case singular =>
    intro w hw hC hd
    rw [hF w hw.2] at hd
    rw [hψ w hw.2, hF w hw.2, wallPlane_inter hS' hW' (hm w hw hC)]
    obtain ⟨h₁, h₂⟩ := hf.singular w hw.1 hC hd
    exact ⟨⟨h₁, (hm w hw hC).2⟩, h₂⟩
  case wall =>
    intro w hw hC
    have hw' : w ∈ W.space ∩ S := ⟨hW hw.1, hw.2⟩
    rw [hψ w hw.2, hF w hw.2, wallPlane_inter hS' hW' (hm w hw' hC), wallPlane_inter hS hW hw']
    obtain ⟨h₁, h₂⟩ := hf.wall w hw.1 hC
    exact ⟨⟨h₁, (hm w hw' hC).2⟩, h₂⟩
  case proper =>
    intro K hK hKc
    refine (congrArg IsCompact (Set.ext fun w => ⟨fun hw => ?_, fun hw => ?_⟩)).mp
      (hf.proper K (fun z hz => ⟨(hK hz).1.1, (hK hz).2⟩) hKc)
    · have hwS : w ∈ S := (h w hw.1 hw.2.1).2 (hK hw.2.2).1.2
      exact ⟨⟨hw.1, hwS⟩, hw.2.1, (hψ w hwS).symm ▸ hw.2.2⟩
    · exact ⟨hw.1.1, hw.2.1, hψ w hw.1.2 ▸ hw.2.2⟩

end IsFramedMap

end FramedFamily

end HigherFusion

end
