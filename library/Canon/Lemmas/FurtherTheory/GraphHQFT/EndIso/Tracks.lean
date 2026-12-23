/-
The tracks of arcs given by tracks of marked points on an end of a coloured G-graph.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Coordinates
import Canon.Lemmas.FurtherTheory.GraphHQFT.ImageTrack
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Tracks

/-!
# Tracks of arcs given by tracks of marked points

Let a surface be an end of a coloured `G`-graph.  A path that arrives in a marked point from its
direction is finally above the arc that ends there, so it can be led to the parallel copy of the
arc.  The track of the arc that it gives depends only on its homotopy class.

## Main results

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.mapsTrack_iff`: every track of a marked point
  gives exactly one track of the arc.
-/

open Set Filter Topology CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The second half of a product of paths. -/
theorem trans_apply_of_le {Y : Type*} [TopologicalSpace Y] {y y' y'' : Y} (ρ : Path y y')
    (ρ' : Path y' y'') {s : I} (hs : (1 / 2 : ℝ) ≤ s) :
    (ρ.trans ρ') s = ρ' ⟨2 * s - 1, by linarith, by linarith [s.2.2]⟩ := by
  rw [Path.trans_apply]
  split_ifs with h
  · have h' : (s : ℝ) = 1 / 2 := le_antisymm h hs
    have h₁ : (⟨2 * s, by linarith, by linarith⟩ : I) = 1 := Subtype.ext (by simp [h'])
    have h₂ : (⟨2 * s - 1, by linarith, by linarith⟩ : I) = 0 := Subtype.ext (by simp [h'])
    rw [h₁, h₂, ρ.target, ρ'.source]
  · rfl

/-- A path is homotopic to the product of its parts. -/
theorem homotopic_parts {Y : Type*} [TopologicalSpace Y] {q d y : Y} {δ : Path q y} {α : Path q d}
    {β : Path d y} {t : I} (hα : ∀ s, α s = δ (t * s)) (hβ : ∀ s, β s = δ (mix t 1 s)) :
    δ.Homotopic (α.trans β) := by
  obtain rfl : d = δ t := α.target.symm.trans ((hα 1).trans (congrArg δ (mul_one t)))
  have h := (Path.Homotopic.pathCast ⟨Path.Homotopy.subpathTransSubpath δ 0 t 1⟩ δ.source.symm
    δ.target.symm).symm
  have h₁ : (δ.subpath 0 1).cast δ.source.symm δ.target.symm = δ := by
    rw [Path.subpath_zero_one]
    rfl
  have h₂ : ((δ.subpath 0 t).trans (δ.subpath t 1)).cast δ.source.symm δ.target.symm =
      α.trans β := by
    refine Path.ext (funext fun s => ?_)
    rw [Path.cast_coe, Path.trans_apply, Path.trans_apply]
    split_ifs
    · rw [hα]
      refine congrArg δ (Subtype.ext ?_)
      simp [mul_comm]
    · rw [hβ]
      refine congrArg δ (Subtype.ext ?_)
      simp [mix]
  rwa [h₁, h₂] at h

/-- A path that follows another one until this is above a stratum, and then stays above it, can
leave the other path later. -/
theorem RibbonGraph.homotopic_follow {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) (e : Γ.Stratum)
    {q w y : ↥Γ.supportᶜ} {δ : Path q y} {c : Path q w} {ρ : Path w y} {t u : I}
    (h : ∀ s, δ (t * s) = c (u * s)) (hδ : ∀ s ≥ t, (δ s : W.W) ∈ Γ.above e)
    (hc : ∀ s ≥ u, (c s : W.W) ∈ Γ.above e) (hρ : ∀ s, (ρ s : W.W) ∈ Γ.above e) :
    δ.Homotopic (c.trans ρ) := by
  let α : Path q (δ t) := ⟨⟨fun s => δ (t * s), by fun_prop⟩, by simp, by simp⟩
  let β : Path (δ t) y :=
    ⟨⟨fun s => δ (mix t 1 s), by unfold mix; fun_prop⟩, by simp [mix], by simp [mix]⟩
  let β' : Path (δ t) w := ⟨⟨fun s => c (mix u 1 s), by unfold mix; fun_prop⟩, by
    simpa [mix] using (h 1).symm, by simp [mix]⟩
  have h₁ : δ.Homotopic (α.trans β) := homotopic_parts (fun _ => rfl) fun _ => rfl
  have h₂ : c.Homotopic (α.trans β') := homotopic_parts h fun _ => rfl
  have h₃ : β.Homotopic (β'.trans ρ) := Γ.homotopic_of_above e _ _
    (fun s => hδ _ (le_mix le_rfl le_top))
    (Γ.trans_mem_above (fun s => hc _ (le_mix le_rfl le_top)) hρ)
  exact h₁.trans (((Path.Homotopic.refl α).hcomp h₃).trans
    (.trans ⟨(Path.Homotopy.transAssoc _ _ _).symm⟩ (h₂.symm.hcomp (.refl ρ))))

namespace ColouredSurface.EndIso

variable {M : ColouredSurface S φ} {P : ColouredXGraph S φ} {o : Bool} (r : M.EndIso P o)
  {p : M.Point} {a : M.marks}

/-- The map off the marked points. -/
def offMarks : C(↥M.marksᶜ, ↥P.graph.supportᶜ) :=
  ⟨fun m => ⟨r.toFun m, fun h => m.2 ((r.mem_marks m).1 h)⟩,
    (r.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem toFun_mem_boundaryPoints {m : M.M} (hm : m ∈ M.basepoints) :
    r.toFun m ∈ boundaryPoints P.space := by
  have h : r.toDiffeomorph m ∈ (endSurface P.space o).basepoints :=
    r.image_basepoints ▸ mem_image_of_mem _ hm
  cases o
  exacts [.inl ⟨_, h, rfl⟩, .inr ⟨_, h, rfl⟩]

/-- The image of a base point. -/
def point (p : M.Point) : P.Point :=
  ⟨r.offMarks p.1, .inl (r.toFun_mem_boundaryPoints p.2)⟩

/-- Points that approach a marked point from its direction are finally above the arc. -/
theorem eventually_mem_above (a : M.marks) : ∀ᶠ m in approach (a : M.M) (M.direction a),
    r.toFun m ∈ P.graph.above (.inl (r.tip a).1) := by
  obtain ⟨χ, hχ, hχa, h, hv, hd⟩ := r.exists_coordinates a
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡 2) χ (a : M.M)
  let u : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hu : u ≠ 0 := fun h => by
    simpa [u] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  let w : Module.Ray ℝ (EuclideanSpace ℝ (Fin 2)) := rayOfNeZero ℝ u hu
  have hw : SameRay ℝ u w.someVector := (ray_eq_iff hu w.someVector_ne_zero).1 w.someVector_ray.symm
  have hD : D (M.direction a).someVector ≠ 0 := fun h₀ => by
    have hi := (LinearMap.equivOfDetNeZero D.toLinearMap (right_ne_zero_of_mul hd.ne')).injective
    exact (M.direction a).someVector_ne_zero (hi (h₀.trans (map_zero _).symm))
  have ht := tendsto_approach hχ (v := M.direction a) (w := w) hD
    (hv.trans hw fun h₀ => absurd h₀ hu)
  have h₁ : ∀ᶠ q in approach (χ a) w, 0 < (q - χ a) 1 := by
    have h₂ : {v : EuclideanSpace ℝ (Fin 2) | 0 < v 1} ∈
        𝓝 (NormedSpace.normalize (show EuclideanSpace ℝ (Fin 2) from w.someVector)) := by
      refine (isOpen_lt continuous_const (by fun_prop)).mem_nhds ?_
      obtain ⟨c, hc, e⟩ := hw.exists_pos_left hu w.someVector_ne_zero
      have h₃ := NormedSpace.normalize_smul_of_pos hc u
      rw [e] at h₃
      change 0 < NormedSpace.normalize (V := EuclideanSpace ℝ (Fin 2)) w.someVector 1
      rw [h₃]
      simp [NormedSpace.normalize, u]
    filter_upwards [mem_inf_of_right (preimage_mem_comap h₂)] with q hq
    exact pos_of_mul_pos_right hq (inv_nonneg.2 (norm_nonneg (q - χ a)))
  have h₂ : ∀ᶠ q : EuclideanSpace ℝ (Fin 2) in 𝓝 (χ a),
      q 0 ∈ Icc (0 : ℝ) 1 ∧ q 1 ∈ Icc (-1 : ℝ) 1 := by
    have hc : ∀ i, Continuous fun q : EuclideanSpace ℝ (Fin 2) => q i := fun i => by fun_prop
    rw [hχa]
    exact inter_mem ((hc 0).continuousAt (Icc_mem_nhds (by norm_num) (by norm_num)))
      ((hc 1).continuousAt (Icc_mem_nhds (by norm_num) (by norm_num)))
  filter_upwards [ht h₁, ht (mem_inf_of_left h₂), mem_inf_of_left h] with m h₃ h₄ h₅
  have h₆ : 0 < χ m 1 := by simpa [hχa] using h₃
  exact ⟨_, ⟨⟨h₄.1, RibbonGraph.level_mem _, h₄.2⟩, h₆⟩, h₅.2.symm⟩

/-- A path that follows the image of a path to a marked point until this is finally above the arc
and stays there from then on is homotopic to any other one. -/
theorem homotopic_cut (γ : M.Arrival p a) {t : I} (ht : t < 1) {w : ↥P.graph.supportᶜ}
    {ρ : Path (r.offMarks ⟨γ.1 t, γ.2.1 t ht⟩) w}
    (hρ : ∀ s, (ρ s : P.space.W) ∈ P.graph.above (.inl (r.tip a).1)) {δ : Path (r.point p).1 w}
    (h : ∀ s ≤ t, (δ s : P.space.W) = r.toFun (γ.1 s))
    (h' : ∀ s ≥ t, (δ s : P.space.W) ∈ P.graph.above (.inl (r.tip a).1)) :
    δ.Homotopic (((γ.cut t ht).map r.offMarks.continuous).trans ρ) := by
  refine P.graph.homotopic_follow _ (u := 1) (fun s => Subtype.ext ?_) h' (fun s hs => ?_) hρ
  · exact (h _ unitInterval.mul_le_left).trans (by rw [one_mul]; rfl)
  · obtain rfl : s = 1 := unitInterval.le_one'.antisymm hs
    exact (congrArg (fun w : ↥P.graph.supportᶜ => (w : P.space.W) ∈ P.graph.above _)
      ((Path.target _).trans ρ.source.symm)).mpr (hρ 0)

/-- From the time `t` on the image of the path is above the arc. -/
def IsAbove (γ : M.Arrival p a) (t : I) : Prop :=
  t < 1 ∧ ∀ s ≥ t, s < 1 → r.toFun (γ.1 s) ∈ P.graph.above (.inl (r.tip a).1)

theorem eventually_isAbove (γ : M.Arrival p a) : ∀ᶠ t in 𝓝[<] (1 : I), r.IsAbove γ t := by
  obtain ⟨u, hu, h⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (zero_lt_one (α := I))).1
    (γ.2.2 (r.eventually_mem_above a))
  filter_upwards [Ioo_mem_nhdsLT (mem_Iio.1 hu)] with t ht
  exact ⟨ht.2, fun s hs hs' => h ⟨ht.1.trans_le hs, hs'⟩⟩

/-- The image of a path to a marked point, led to the parallel copy of the arc when it is above the
arc. -/
theorem exists_led (γ : M.Arrival p a) : ∃ (t : I) (ht : r.IsAbove γ t)
    (ρ : Path (r.offMarks ⟨γ.1 t, γ.2.1 t ht.1⟩) (P.graph.copy (.inl (r.tip a).1))),
    ∀ s, (ρ s : P.space.W) ∈ P.graph.above (.inl (r.tip a).1) := by
  have := nhdsLT_neBot_of_exists_lt (b := (1 : I)) ⟨0, zero_lt_one⟩
  obtain ⟨t, ht⟩ := (r.eventually_isAbove γ).exists
  exact ⟨t, ht, P.graph.exists_path_above _ (ht.2 t le_rfl ht.1) (P.graph.copy_mem_above _)⟩

/-- Homotopic paths to a marked point, led to the parallel copy of the arc, are homotopic. -/
theorem homotopic_led {γ γ' : M.Arrival p a} (hγ : γ.Homotopic γ') {t t' : I} (ht : r.IsAbove γ t)
    (ht' : r.IsAbove γ' t')
    {ρ : Path (r.offMarks ⟨γ.1 t, γ.2.1 t ht.1⟩) (P.graph.copy (.inl (r.tip a).1))}
    {ρ' : Path (r.offMarks ⟨γ'.1 t', γ'.2.1 t' ht'.1⟩) (P.graph.copy (.inl (r.tip a).1))}
    (hρ : ∀ s, (ρ s : P.space.W) ∈ P.graph.above (.inl (r.tip a).1))
    (hρ' : ∀ s, (ρ' s : P.space.W) ∈ P.graph.above (.inl (r.tip a).1)) :
    (((γ.cut t ht.1).map r.offMarks.continuous).trans ρ).Homotopic
      (((γ'.cut t' ht'.1).map r.offMarks.continuous).trans ρ') := by
  obtain ⟨κ, hκ, h⟩ := hγ.exists_bridge (r.eventually_mem_above a) ht.1 ht'.1 ht.2 ht'.2
  have h₁ : ρ.Homotopic ((κ.map r.offMarks.continuous).trans ρ') :=
    P.graph.homotopic_of_above _ _ _ hρ (P.graph.trans_mem_above hκ hρ')
  have h₂ := (h.map r.offMarks).hcomp (.refl ρ')
  rw [Path.map_trans] at h₂
  exact ((Path.Homotopic.refl _).hcomp h₁).trans
    (.trans ⟨(Path.Homotopy.transAssoc _ _ _).symm⟩ h₂)

/-- The track of the arc given by a track of a marked point. -/
def track (γ : M.Track p a) : P.Track (r.point p) (.inl (r.tip a).1) :=
  Quot.lift (fun γ => Path.Homotopic.Quotient.mk
    (((γ.cut _ (r.exists_led γ).choose_spec.choose.1).map r.offMarks.continuous).trans
      (r.exists_led γ).choose_spec.choose_spec.choose))
    (fun γ γ' h => Path.Homotopic.Quotient.eq.2 (r.homotopic_led h
      (r.exists_led γ).choose_spec.choose (r.exists_led γ').choose_spec.choose
      (r.exists_led γ).choose_spec.choose_spec.choose_spec
      (r.exists_led γ').choose_spec.choose_spec.choose_spec)) γ

theorem track_eq (γ : M.Arrival p a) {t : I} (ht : r.IsAbove γ t)
    {ρ : Path (r.offMarks ⟨γ.1 t, γ.2.1 t ht.1⟩) (P.graph.copy (.inl (r.tip a).1))}
    (hρ : ∀ s, (ρ s : P.space.W) ∈ P.graph.above (.inl (r.tip a).1)) :
    r.track γ.track = .mk (((γ.cut t ht.1).map r.offMarks.continuous).trans ρ) :=
  Path.Homotopic.Quotient.eq.2 (r.homotopic_led (.refl γ) (r.exists_led γ).choose_spec.choose ht
    (r.exists_led γ).choose_spec.choose_spec.choose_spec hρ)

/-- Every track of a marked point determines exactly one track of the arc. -/
theorem mapsTrack_iff {γ : M.Track p a} {τ : P.Track (r.point p) (.inl (r.tip a).1)} :
    MarkedSurface.MapsTrack r.toFun γ τ ↔ r.track γ = τ := by
  constructor
  · rintro ⟨δ, δ', t, ht, rfl, rfl, h, h'⟩
    have ht' : r.IsAbove δ t := ⟨ht, fun s hs => (h' s hs).2⟩
    obtain ⟨ρ, hρ⟩ := P.graph.exists_path_above (.inl (r.tip a).1)
      (x := r.offMarks ⟨δ.1 t, δ.2.1 t ht⟩) (ht'.2 t le_rfl ht) (P.graph.copy_mem_above _)
    exact (r.track_eq δ ht' hρ).trans (Path.Homotopic.Quotient.eq.2 (r.homotopic_cut δ ht hρ h
      fun s hs => (h' s hs).1)).symm
  · rintro rfl
    induction γ using Quot.ind with | mk γ =>
    obtain ⟨t, ht, ρ, hρ⟩ := r.exists_led γ
    have ht₁ : (t : ℝ) < 1 := ht.1
    let κ : I → I := fun s => projIcc 0 1 zero_le_one (((s : ℝ) - t) / (1 - t))
    have hκ : κ t = 0 := by simp [κ]
    have hκ' : κ 1 = 1 :=
      (congrArg (projIcc 0 1 zero_le_one) (div_self (sub_pos.2 ht₁).ne')).trans
        (projIcc_right _)
    let g : I → P.space.W := fun s => if s ≤ t then r.toFun (γ.1 s) else ρ (κ s)
    have hg : Continuous g :=
      Continuous.if_le (r.contMDiff.continuous.comp γ.1.continuous)
        (continuous_subtype_val.comp (ρ.continuous.comp (continuous_projIcc.comp (by fun_prop))))
        continuous_id continuous_const (by
          rintro s rfl
          exact (congrArg Subtype.val ((congrArg ρ hκ).trans ρ.source)).symm)
    have hg₁ : ∀ s ≤ t, g s = r.toFun (γ.1 s) := fun s hs => if_pos hs
    have hg₂ : ∀ s ≥ t, g s = ρ (κ s) := fun s hs => by
      rcases hs.eq_or_lt with rfl | hs
      · rw [hg₁ _ le_rfl, hκ, ρ.source]
        rfl
      · exact if_neg hs.not_ge
    have hg₃ : ∀ s, g s ∈ P.graph.supportᶜ := fun s => by
      rcases le_total s t with hs | hs
      · rw [hg₁ s hs]
        exact (r.offMarks ⟨γ.1 s, γ.2.1 s (hs.trans_lt ht.1)⟩).2
      · rw [hg₂ s hs]
        exact (ρ _).2
    let δ : Path (r.point p).1 (P.graph.copy (.inl (r.tip a).1)) :=
      { toFun := fun s => ⟨g s, hg₃ s⟩
        continuous_toFun := hg.subtype_mk _
        source' := Subtype.ext ((hg₁ 0 bot_le).trans (congrArg r.toFun γ.1.source))
        target' := Subtype.ext ((hg₂ 1 le_top).trans (by rw [hκ', ρ.target])) }
    have hδ : ∀ s ≥ t, (δ s : P.space.W) ∈ P.graph.above (.inl (r.tip a).1) := fun s hs =>
      (congrArg (· ∈ P.graph.above _) (hg₂ s hs)).mpr (hρ _)
    refine ⟨γ, δ, t, ht.1, rfl, ?_, hg₁, fun s hs => ⟨hδ s hs, ht.2 s hs⟩⟩
    exact (Path.Homotopic.Quotient.eq.2 (r.homotopic_cut γ ht.1 hρ hg₁ hδ)).trans
      (r.track_eq γ ht hρ).symm

/-- A track of a marked point determines tracks from the image of its base point only. -/
theorem eq_point {γ : M.Track p a} {q : P.Point} {τ : P.Track q (.inl (r.tip a).1)}
    (h : MarkedSurface.MapsTrack r.toFun γ τ) : q = r.point p := by
  obtain ⟨δ, δ', t, -, -, -, h, -⟩ := h
  have h₀ := h 0 bot_le
  rw [δ'.source, δ.1.source] at h₀
  exact Subtype.ext (Subtype.ext h₀)

/-- The image of a class of loops. -/
def loop (β : M.Loop p) : P.Detour (r.point p) (r.point p) :=
  β.map r.offMarks

theorem mapsLoop_iff {β : M.Loop p} {β' : P.Detour (r.point p) (r.point p)} :
    MarkedSurface.MapsLoop r.toFun β β' ↔ r.loop β = β' := by
  constructor
  · rintro ⟨δ, δ', rfl, rfl, h⟩
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun s => Subtype.ext (h s).symm))
  · rintro rfl
    induction β using Path.Homotopic.Quotient.ind with | mk β =>
    exact ⟨β, β.map r.offMarks.continuous, rfl, rfl, fun _ => rfl⟩

/-- The track that `β γ` determines. -/
theorem track_comp (β : M.Loop p) (γ : M.Track p a) :
    r.track (γ.comp β) = (r.loop β).trans (r.track γ) := by
  induction β using Path.Homotopic.Quotient.ind with | mk β =>
  obtain ⟨δ, δ', t, ht, rfl, h, h₁, h₂⟩ := r.mapsTrack_iff.2 (rfl : r.track γ = _)
  have ht' : (t : ℝ) < 1 := ht
  let β' : Path (r.point p).1 (r.point p).1 := β.map r.offMarks.continuous
  let β'' : Path (p.1 : M.M) p.1 := β.map continuous_subtype_val
  refine r.mapsTrack_iff.1 ⟨δ.comp β, β'.trans δ', ⟨(1 + t) / 2, by linarith [t.2.1], by linarith⟩,
    ?_, rfl, ?_, fun s hs => ?_, fun s hs => ?_⟩
  · exact Subtype.coe_lt_coe.1 (by change (1 + t : ℝ) / 2 < 1; linarith)
  · exact congrArg (r.loop (.mk β)).trans h
  · have hs : (s : ℝ) ≤ (1 + t) / 2 := hs
    change ((β'.trans δ') s : P.space.W) = r.toFun ((β''.trans δ.1) s)
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs with h₀
    · rfl
    · exact h₁ _ (Subtype.coe_le_coe.1 (by change 2 * (s : ℝ) - 1 ≤ t; linarith))
  · have hs : (1 + t : ℝ) / 2 ≤ s := hs
    have hs' : (1 / 2 : ℝ) ≤ s := by linarith [t.2.1]
    change _ ∧ (_ → r.toFun ((β''.trans δ.1) s) ∈ _)
    rw [trans_apply_of_le β' δ' hs', trans_apply_of_le β'' δ.1 hs']
    refine (h₂ _ (Subtype.coe_le_coe.1 (by change (t : ℝ) ≤ 2 * s - 1; linarith))).imp_right
      fun h₃ h₄ => h₃ (Subtype.coe_lt_coe.1 ?_)
    have h₄ : (s : ℝ) < 1 := h₄
    change 2 * (s : ℝ) - 1 < 1
    linarith

end ColouredSurface.EndIso

end FurtherTheory.GraphHQFT
