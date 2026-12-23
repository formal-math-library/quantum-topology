import Canon.Lemmas.HigherFusion.Ribbon.Bun.Basic
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Vectors

/-!
# The total spaces of resolved bundles are constructible bundles

Over a stratum of the simplex the total space of a resolved bundle is the part of the unzip over the
open cube, with the same walls and the same smooth maps.  So the total space is a constructible
bundle.

## Main results

* `HigherFusion.WalledBundle.mem_smooth_iff`: the smooth maps over a stratum.
* `HigherFusion.WalledBundle.HasConstructibleLinks.isConstructibleBundle`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)

variable {P Q : ParameterSpace} {k n : ℕ}

/-- The position of a place in the space `ℝ^N`. -/
def Place.position (N : ℕ) (y : Place) : Fin N → ℝ :=
  fun i => if h : (i : ℕ) < y.1 then y.2 ⟨i, h⟩ else 0

/-- The position of a point of the space `ℝ^N`. -/
theorem Place.position_mk {N : ℕ} (p : Fin N → ℝ) : Place.position N ⟨N, p⟩ = p :=
  funext fun i => dif_pos i.2

/-- A smooth function of the points with parameters along a smooth map. -/
theorem ParameterSpace.contDiffOn_of_contDiffOn {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {N : ℕ} {f : Q.Points N → F}
    {S : Set (Q.Points N)} (hf : ContDiffOn ℝ ∞ (fun v => f (Q.ofVec v)) (Q.ofVec ⁻¹' S))
    {U : Set E} {y : E → Fin N → ℝ} {b : E → Q.Point} (hy : ContDiffOn ℝ ∞ y U)
    (hb : ContDiffOn ℝ ∞ (fun v => Q.vec (b v)) U) (h : ∀ v ∈ U, (y v, b v) ∈ S) :
    ContDiffOn ℝ ∞ (fun v => f (y v, b v)) U := by
  have e (v : E) : Q.ofVec (y v, Q.vec (b v)) = (y v, b v) := Q.ofVec_toVec (y v, b v)
  refine (hf.comp (hy.prodMk hb) fun v hv => ?_).congr fun v _ => congrArg f (e v).symm
  exact mem_preimage.2 ((e v).symm ▸ h v hv)

open Classical in
/-- Every space is isomorphic to itself. -/
theorem SmoothSpace.isIsomorphic_refl (X : SmoothSpace P n) : X.IsIsomorphic X := by
  let f (x : P.Places n) : Place := if x ∈ X.space then x.2 else default
  have hf {x} (h : x ∈ X.space) : f x = x.2 := if_pos h
  have h : X.IsSmoothMap X f := ⟨fun _ h => if_neg h, fun x h => (hf h).symm ▸ h,
    fun x h => (hf (X.wall_subset h)).symm ▸ h, fun j k c hc => X.mem_smooth j k _ fun v _ =>
      ⟨c, hc, eventually_mem_nhdsWithin.mono fun w hw =>
        ⟨hw, rfl, (hf (X.mem_space j k c hc w hw)).symm⟩⟩⟩
  exact ⟨f, f, h, h, fun x h => (congrArg (fun y => f (x.1, y)) (hf h)).trans (hf h),
    fun x h => (congrArg (fun y => f (x.1, y)) (hf h)).trans (hf h)⟩

namespace WalledBundle

variable {B : WalledBundle P n} {j : Fin (n + 1)}

/-- The place of a point of the total space determines it. -/
theorem toPlaces_injective : Function.Injective (toPlaces (B := B)) := by
  rintro ⟨i, w, hw⟩ ⟨j, w', hw'⟩ h
  obtain ⟨hb, hp⟩ := Prod.mk.inj h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hb
  obtain rfl : i = j := Region.eq_of_mem_stratum (Region.cubeStratum i ⟨w.2.2, hw.2⟩).2
    (h₂ ▸ (Region.cubeStratum j ⟨w'.2.2, hw'.2⟩).2)
  have h₃ := congrArg Subtype.val ((Region.cubeStratum i).injective (Subtype.ext h₂))
  exact congrArg (Sigma.mk i) (Subtype.ext (Prod.ext (eq_of_heq (Sigma.mk.inj hp).2)
    (Prod.ext h₁ h₃)))

/-- Open sets of the total space are open for the smooth maps. -/
theorem isOpen_image_toPlaces {U : Set B.TotalSpace} (hU : IsOpen U) :
    B.smoothSpace.IsOpen (toPlaces '' U) := by
  intro j k c hc v hv hvU
  obtain ⟨F, V, hV, hF, h⟩ := hc v hv
  let S := V ∩ c.domain
  have hS : v ∈ S := ⟨mem_of_mem_nhdsWithin hv hV, hv⟩
  have hb : ContinuousOn (fun w => (c.base w).1) S :=
    (((P.prod (cube j)).continuous_retract.comp_continuousOn c.contDiffOn.continuousOn).congr
      fun w _ => ((P.prod (cube j)).retract_vec _).symm).mono inter_subset_right
  let x (w : S) : (B.unzip j).space := ⟨(F w, (c.base w).1), (h w w.2.1).1⟩
  have hx : Continuous x := Continuous.subtype_mk
    ((continuousOn_iff_continuous_domRestrict.1 (hF.continuousOn.mono inter_subset_left)).prodMk
      (continuousOn_iff_continuous_domRestrict.1 hb)) _
  have hw (w : S) : toPlaces (toTotal (x w)) = c.point w := (h w w.2.1).2
  have hvU' : toTotal (x ⟨v, hS⟩) ∈ U := by
    obtain ⟨z, hz, hzv⟩ := hvU
    exact toPlaces_injective (hzv.trans (hw ⟨v, hS⟩).symm) ▸ hz
  rw [← nhdsWithin_inter_of_mem hV]
  exact (eventually_nhds_subtype_iff S ⟨v, hS⟩ fun w => c.point w ∈ toPlaces '' U).1
    (((continuous_toTotal.comp hx).continuousAt.eventually (hU.mem_nhds hvU')).mono fun w hw' =>
      ⟨_, hw', hw w⟩)

/-- The points over the stratum `j` are those of the unzip over the open cube. -/
theorem exists_ofStratum_eq {z : B.TotalSpace} {b : overCube P j} (hb : b.1 ∈ overStratum P j)
    (h : base z = overSimplex j b) :
    ∃ p, ∃ hp : (p, b.1) ∈ (B.unzip j).space, B.ofStratum j ⟨(p, b.1), hp, hb⟩ = z := by
  obtain ⟨w, rfl⟩ := range_ofStratum.ge (show (base z).2 ∈ Region.stratum j from
    h ▸ (Region.cubeStratum j ⟨b.1.2, hb⟩).2)
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  have h₃ := congrArg Subtype.val ((Region.cubeStratum j).injective
    (a₁ := ⟨w.1.2.2, w.2.2⟩) (a₂ := ⟨b.1.2, hb⟩) (Subtype.ext h₂))
  obtain ⟨⟨p, b'⟩, hp, hb'⟩ := w
  obtain rfl : b' = b.1 := Prod.ext h₁ h₃
  exact ⟨p, hp, rfl⟩

/-- The places over the stratum `j` are those of the unzip over the open cube. -/
theorem mem_smoothSpace_iff {b : overCube P j} (hb : b.1 ∈ overStratum P j) {y : Place} :
    (overSimplex j b, y) ∈ B.smoothSpace.space ↔
      ∃ p, (p, b.1) ∈ (B.unzip j).space ∧ ⟨(B.unzip j).dim, p⟩ = y := by
  refine ⟨fun ⟨z, hz⟩ => ?_, fun ⟨p, hp, hy⟩ => ⟨B.ofStratum j ⟨_, hp, hb⟩, Prod.ext rfl hy⟩⟩
  obtain ⟨h, hy⟩ := Prod.mk.inj hz
  obtain ⟨p, hp, rfl⟩ := exists_ofStratum_eq hb h
  exact ⟨p, hp, hy⟩

/-- The walls over the stratum `j` are those of the unzip over the open cube. -/
theorem mem_wall_smoothSpace_iff {b : overCube P j} (hb : b.1 ∈ overStratum P j)
    {p : Fin (B.unzip j).dim → ℝ} :
    (overSimplex j b, ⟨_, p⟩) ∈ B.smoothSpace.wall ↔ (p, b.1) ∈ (B.unzip j).wall := by
  refine ⟨fun ⟨z, hw, hz⟩ => ?_, fun h =>
    ⟨B.ofStratum j ⟨_, (B.isManifold j).subset h, hb⟩, h, rfl⟩⟩
  obtain ⟨h, hy⟩ := Prod.mk.inj hz
  obtain ⟨p', hp, rfl⟩ := exists_ofStratum_eq hb h
  exact eq_of_heq (Sigma.mk.inj hy).2 ▸ hw

/-- The smooth maps over the stratum `j` are those to the unzip. -/
theorem mem_smooth_iff {c : Plot P j k} (hc : ∀ v ∈ c.domain, (c.base v).1 ∈ overStratum P j) :
    c ∈ B.smoothSpace.smooth j k ↔ ∃ p, ContDiffOn ℝ ∞ p c.domain ∧ ∀ v ∈ c.domain,
      (p v, (c.base v).1) ∈ (B.unzip j).space ∧ ⟨(B.unzip j).dim, p v⟩ = c.place v := by
  have key {F : Fin (B.unzip j).dim → ℝ} {v} (hv : v ∈ c.domain)
      (h : (F, (c.base v).1) ∈ (B.unzip j).space) :
      toPlaces (toTotal ⟨_, h⟩) = (overSimplex j (c.base v), ⟨_, F⟩) :=
    congrArg toPlaces (toTotal_eq_totalPoint (x := ⟨_, h⟩) (hc v hv))
  constructor
  · intro h
    have h₁ v (hv : v ∈ c.domain) := (mem_smoothSpace_iff (hc v hv)).1
      (B.smoothSpace.mem_space j k c h v hv)
    choose! p hp using h₁
    refine ⟨p, fun v hv => ?_, hp⟩
    obtain ⟨F, U, hU, hF, hc'⟩ := h v hv
    have he w (hU : w ∈ U) (hw : w ∈ c.domain) : p w = F w := by
      obtain ⟨h₂, h₃⟩ := hc' w hU
      have h₄ := (Prod.mk.inj ((key hw h₂).symm.trans h₃)).2
      exact (eq_of_heq (Sigma.mk.inj (h₄.trans (hp w hw).2.symm)).2).symm
    have hv' := mem_of_mem_nhdsWithin hv hU
    exact ((hF v hv').mono_of_mem_nhdsWithin hU).congr_of_eventuallyEq
      (by filter_upwards [hU, self_mem_nhdsWithin] using he) (he v hv' hv)
  · rintro ⟨p, hp, h⟩ v hv
    exact ⟨p, c.domain, self_mem_nhdsWithin, hp, fun w hw =>
      ⟨(h w hw).1, (key hw _).trans (Prod.ext rfl (h w hw).2)⟩⟩

/-- **The total space of a resolved bundle is a constructible bundle.** -/
theorem HasConstructibleLinks.isConstructibleBundle (h : B.HasConstructibleLinks) :
    B.smoothSpace.IsConstructibleBundle where
  separated x hx y hy hxy := by
    obtain ⟨z, rfl⟩ := hx
    obtain ⟨z', rfl⟩ := hy
    obtain ⟨U, U', hU, hU', hz, hz', hd⟩ := t2_separation fun h => hxy (congrArg toPlaces h)
    exact ⟨_, _, isOpen_image_toPlaces hU, isOpen_image_toPlaces hU', ⟨z, hz, rfl⟩, ⟨z', hz', rfl⟩,
      (disjoint_image_iff toPlaces_injective).2 hd⟩
  exists_models := by
    have hu : B.smoothSpace.IsOpen univ := fun _ _ _ _ _ _ _ => .of_forall fun _ => trivial
    exact ⟨fun _ => univ, fun _ _ => mem_iUnion.2 ⟨0, trivial⟩, fun _ =>
      ⟨hu, B, h, univ, hu, SmoothSpace.isIsomorphic_refl _⟩⟩
  isFibreBundle j b hb := by
    obtain ⟨O, hO, τ, σ, hτ, hσ, h₁, h₂⟩ := B.isFibreBundle j b.1 hb
    let T : P.Places n → Place := Function.extend (fun w => toPlaces (B.ofStratum j w))
      (fun w => ⟨(B.unzip j).dim, τ w.1⟩) fun _ => default
    have hT {b' : overCube P j} (hb' : b'.1 ∈ overStratum P j) {p}
        (hp : (p, b'.1) ∈ (B.unzip j).space) :
        T (overSimplex j b', ⟨_, p⟩) = ⟨_, τ (p, b'.1)⟩ :=
      (toPlaces_injective.comp isEmbedding_ofStratum.injective).extend_apply _ _
        ⟨(p, b'.1), hp, hb'⟩
    refine ⟨Subtype.val ⁻¹' O, continuous_subtype_val.continuousAt.preimage_mem_nhds hO, T,
      fun b' hbO hb' => ⟨⟨fun y hy => ?_, fun y hy y' hy' e => ?_, fun y hy => ?_⟩, fun y hy => ?_⟩,
        fun k c hc => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := (mem_smoothSpace_iff hb').1 hy
      exact (mem_smoothSpace_iff hb).2 ⟨_, (h₁ _ hp ⟨hbO, hb'⟩).1, (hT hb' hp).symm⟩
    · obtain ⟨p, hp, rfl⟩ := (mem_smoothSpace_iff hb').1 hy
      obtain ⟨p', hp', rfl⟩ := (mem_smoothSpace_iff hb').1 hy'
      have e' := eq_of_heq (Sigma.mk.inj (((hT hb' hp).symm.trans e).trans (hT hb' hp'))).2
      refine congrArg _ ((h₁ _ hp ⟨hbO, hb'⟩).2.1.symm.trans (Eq.trans ?_
        (h₁ _ hp' ⟨hbO, hb'⟩).2.1))
      exact congrArg (fun q => σ (q, b'.1)) e'
    · obtain ⟨p, hp, rfl⟩ := (mem_smoothSpace_iff hb).1 hy
      obtain ⟨h₃, h₄⟩ := h₂ (p, b'.1) hp ⟨hbO, hb'⟩
      exact ⟨_, (mem_smoothSpace_iff hb').2 ⟨_, h₃, rfl⟩, (hT hb' h₃).trans (congrArg _ h₄)⟩
    · obtain ⟨p, hp, rfl⟩ := (mem_smoothSpace_iff hb').1 hy
      rw [hT hb' hp, mem_wall_smoothSpace_iff hb, mem_wall_smoothSpace_iff hb']
      exact (h₁ _ hp ⟨hbO, hb'⟩).2.2
    · rw [mem_smooth_iff fun v hv => (hc v hv).2.1, mem_smooth_iff fun _ _ => hb]
      constructor
      · rintro ⟨p, hp, hpc⟩
        refine ⟨fun v => τ (p v, c.base v), ParameterSpace.contDiffOn_of_contDiffOn hτ.contDiffOn hp
          c.contDiffOn fun v hv => ⟨(hpc v hv).1, (hc v hv).1, (hc v hv).2.1⟩, fun v hv => ?_⟩
        refine ⟨(h₁ _ (hpc v hv).1 ⟨(hc v hv).1, (hc v hv).2.1⟩).1, ?_⟩
        exact (hT (hc v hv).2.1 (hpc v hv).1).symm.trans
          (congrArg (fun y => T (overSimplex j (c.base v), y)) (hpc v hv).2)
      · rintro ⟨p, hp, hpc⟩
        refine ⟨fun v => σ (p v, c.base v), ParameterSpace.contDiffOn_of_contDiffOn hσ.contDiffOn hp
          c.contDiffOn fun v hv => ⟨(hpc v hv).1, (hc v hv).1, (hc v hv).2.1⟩, fun v hv => ?_⟩
        refine ⟨(h₂ (p v, (c.base v).1) (hpc v hv).1 ⟨(hc v hv).1, (hc v hv).2.1⟩).1, ?_⟩
        obtain ⟨q, hq, hqc⟩ := (mem_smoothSpace_iff (hc v hv).2.1).1 (hc v hv).2.2
        have e : p v = τ (q, (c.base v).1) := eq_of_heq (Sigma.mk.inj ((hpc v hv).2.trans
          ((congrArg (fun y => T (overSimplex j (c.base v), y)) hqc.symm).trans
            (hT (hc v hv).2.1 hq)))).2
        refine Eq.trans ?_ hqc
        exact congrArg _ ((congrArg (fun p => σ (p, (c.base v).1)) e).trans
          (h₁ _ hq ⟨(hc v hv).1, (hc v hv).2.1⟩).2.1)

end WalledBundle

end HigherFusion

end
