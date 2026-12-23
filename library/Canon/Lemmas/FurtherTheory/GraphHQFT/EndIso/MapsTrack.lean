/-
Isomorphisms of coloured G-graphs at the boundary.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Tips
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Tracks
import Canon.Lemmas.FurtherTheory.GraphHQFT.IsoGroupoid

/-!
# Isomorphisms of coloured `G`-graphs at the boundary

Let a surface be an end of a coloured `G`-graph that is isomorphic with another `G`-graph.  A track
of a marked point of the surface determines tracks of arcs in both graphs, and the isomorphism
carries these to each other.

## Main results

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.mapsTrack_map`: the tracks of the arcs correspond
  to each other.
-/

open Set Filter Topology CategoryTheory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- Points of the plane that approach a point upwards are finally in every cone over it. -/
theorem eventually_abs_le {q₀ : EuclideanSpace ℝ (Fin 2)}
    {w : Module.Ray ℝ (EuclideanSpace ℝ (Fin 2))}
    (hw : SameRay ℝ (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) w.someVector) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ q in approach q₀ w, |(q - q₀) 0| ≤ η * (q - q₀) 1 ∧ 0 < (q - q₀) 1 := by
  let u : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hu : u ≠ 0 := fun h => by
    simpa [u] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  have h₂ : {v : EuclideanSpace ℝ (Fin 2) | |v 0| < η * v 1 ∧ 0 < v 1} ∈
      𝓝 (NormedSpace.normalize (show EuclideanSpace ℝ (Fin 2) from w.someVector)) := by
    have hc₀ : Continuous fun v : EuclideanSpace ℝ (Fin 2) => |v 0| := by fun_prop
    have hc₁ : Continuous fun v : EuclideanSpace ℝ (Fin 2) => v 1 := by fun_prop
    refine ((isOpen_lt hc₀ (hc₁.const_mul η)).inter (isOpen_lt continuous_const hc₁)).mem_nhds ?_
    obtain ⟨c, hc, e⟩ := hw.exists_pos_left hu w.someVector_ne_zero
    have h₃ := NormedSpace.normalize_smul_of_pos hc u
    rw [e] at h₃
    change _ ∈ {v : EuclideanSpace ℝ (Fin 2) | |v 0| < η * v 1} ∩ {v | 0 < v 1}
    rw [h₃]
    simp [NormedSpace.normalize, u, hη]
  filter_upwards [mem_inf_of_right (preimage_mem_comap h₂)] with q hq
  have hq₁ : |‖q - q₀‖⁻¹ * (q - q₀) 0| < η * (‖q - q₀‖⁻¹ * (q - q₀) 1) := hq.1
  have hq₂ : 0 < ‖q - q₀‖⁻¹ * (q - q₀) 1 := hq.2
  have hi := inv_nonneg.2 (norm_nonneg (q - q₀))
  have hq₃ := pos_of_mul_pos_right hq₂ hi
  refine ⟨?_, hq₃⟩
  rw [abs_mul, abs_of_nonneg hi, mul_left_comm] at hq₁
  exact (lt_of_mul_lt_mul_left hq₁ hi).le

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredSurface.EndIso

variable {M : ColouredSurface S φ} {P : ColouredXGraph S φ} {o : Bool} (r : M.EndIso P o)

/-- Points that approach a marked point from its direction are finally in every wedge above the end
of the arc. -/
theorem eventually_mem_wedge (a : M.marks) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m in approach (a : M.M) (M.direction a), r.toFun m ∈ P.graph.thick (.inl (r.tip a).1) ''
      P.graph.wedge (.inl (r.tip a).1) (1 / 2, level (r.tip a).2) η := by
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
  have h₂ : ∀ᶠ q : EuclideanSpace ℝ (Fin 2) in 𝓝 (χ a),
      q 0 ∈ Icc (0 : ℝ) 1 ∧ q 1 ∈ Icc (-1 : ℝ) 1 ∧ |q 0 - 1 / 2| < η ∧ |q 1| < η := by
    have hc : ∀ i, Continuous fun q : EuclideanSpace ℝ (Fin 2) => q i := fun i => by fun_prop
    have hc' : Continuous fun q : EuclideanSpace ℝ (Fin 2) => |q 0 - 1 / 2| := by fun_prop
    have hc'' : Continuous fun q : EuclideanSpace ℝ (Fin 2) => |q 1| := by fun_prop
    rw [hχa]
    exact inter_mem ((hc 0).continuousAt (Icc_mem_nhds (by norm_num) (by norm_num)))
      (inter_mem ((hc 1).continuousAt (Icc_mem_nhds (by norm_num) (by norm_num)))
        (inter_mem (hc'.continuousAt.eventually_lt_const (by simpa using hη))
          (hc''.continuousAt.eventually_lt_const (by simpa using hη))))
  filter_upwards [ht (eventually_abs_le hw hη), ht (mem_inf_of_left h₂), mem_inf_of_left h]
    with m h₃ h₄ h₅
  obtain ⟨h₆, h₇⟩ : |(χ m - χ a) 0| ≤ η * (χ m - χ a) 1 ∧ 0 < (χ m - χ a) 1 := h₃
  obtain ⟨h₈, h₉, h₁₀, h₁₁⟩ := h₄
  have e₀ : (χ m - χ a) 0 = χ m 0 - 1 / 2 := by simp [hχa]
  have e₁ : (χ m - χ a) 1 = χ m 1 := by simp [hχa]
  rw [e₀, e₁] at h₆
  rw [e₁] at h₇
  refine ⟨_, ⟨⟨h₈, RibbonGraph.level_mem _, h₉⟩, h₇, ?_, (1 / 2, level (r.tip a).2),
    ⟨rfl, RibbonGraph.level_mem _⟩, ?_⟩, h₅.2.symm⟩
  · simp only [Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, sub_self, abs_zero]
    exact ⟨h₁₀, hη, h₁₁⟩
  · simp only [Prod.dist_eq, max_le_iff, Real.dist_eq, sub_self, abs_zero]
    exact ⟨h₆, by positivity⟩


/-- An isomorphism carries the end of an arc at a marked point to that of its image. -/
theorem tip_eq_map {Q : ColouredXGraph S φ} (s : M.EndIso Q o) (f : P.toXGraph.Iso Q.toXGraph)
    (h : ∀ m, s.toFun m = f.toDiffeomorph (r.toFun m)) (a : M.marks) :
    s.tip a = Prod.map f.arc id (r.tip a) :=
  Q.graph.end_injective ((s.toFun_mark a).symm.trans ((h a).trans
    ((congrArg f.toDiffeomorph (r.toFun_mark a)).trans (f.map_end (r.tip a).1 (r.tip a).2))))

/-- **Isomorphisms and ends.**  An isomorphism carries the track of an arc that a track of a marked
point determines to the one that it determines in the image. -/
theorem mapsTrack_map {Q : GGraph X x} (f : P.toXGraph.Iso Q) {i : M.M → Q.space.W}
    (hi : ∀ m, i m = f.toDiffeomorph (r.toFun m)) {p : M.Point} {a : M.marks} {γ : M.Track p a}
    {q : Q.Point} {b : Fin Q.graph.arcs} (hb : b = f.arc (r.tip a).1) {τ : Q.Track q (.inl b)}
    (h : MarkedSurface.MapsTrack i γ τ) : f.MapsTrack (r.track γ) τ := by
  subst hb
  obtain rfl : i = fun m => f.toDiffeomorph (r.toFun m) := funext hi
  obtain ⟨δ, δ', t₀, ht₀, rfl, rfl, h₁, h₂⟩ := h
  have hf : ∀ c top, (f.arc (r.tip a).1, (r.tip a).2) ∉ Q.graph.legs c top := fun c top hc => by
    obtain ⟨c, rfl⟩ := f.coupon.surjective c
    rw [f.legs_eq, List.mem_map] at hc
    obtain ⟨⟨b, l⟩, hb, e⟩ := hc
    obtain ⟨e₁, rfl : l = _⟩ := Prod.ext_iff.1 e
    obtain rfl := f.arc.injective e₁
    exact r.tip_notMem a c top hb
  have hl := RibbonGraph.level_mem (r.tip a).2
  obtain ⟨η, hη, H⟩ := f.exists_wedge (e := .inl (r.tip a).1) rfl (a := (1 / 2, level (r.tip a).2))
    (b := (1 / 2, level (r.tip a).2)) ⟨rfl, hl⟩ ⟨rfl, hl⟩ (f.map_end _ _)
    (Q.graph.image_box_mem_nhds_end hf) one_pos
  have := nhdsLT_neBot_of_exists_lt (b := (1 : I)) ⟨0, zero_lt_one⟩
  obtain ⟨t, ⟨ht₁, ht₂⟩, ht₃⟩ := (((r.eventually_isAbove δ).and (Ioo_mem_nhdsLT ht₀)).and
    (δ.2.2 (r.eventually_mem_wedge a hη))).exists
  let m : ↥M.marksᶜ := ⟨δ.1 t, δ.2.1 t ht₁.1⟩
  obtain ⟨ρ, hρ⟩ := P.graph.exists_path_above (.inl (r.tip a).1) (x := r.offMarks m)
    (ht₁.2 t le_rfl ht₁.1) (P.graph.copy_mem_above _)
  obtain ⟨ρ', hρ'⟩ := Q.graph.exists_path_above (.inl (f.arc (r.tip a).1))
    (x := f.mapCompl (r.offMarks m)) ((h₂ t ht₂.1.le).2 ht₁.1) (Q.graph.copy_mem_above _)
  obtain ⟨t₁, ht₄, ht₅⟩ : ∃ t₁ ∈ Ioo (0 : ℝ) 1, dist (level (r.tip a).2) t₁ < η :=
    Metric.mem_closure_iff.1 (by rwa [closure_Ioo zero_ne_one]) η hη
  have ha₁ : ((1 / 2, t₁) : ℝ × ℝ) ∈ P.graph.face (.inl (r.tip a).1) :=
    ⟨rfl, Ioo_subset_Icc_self ht₄⟩
  obtain ⟨b₁, hb₁, hab₁⟩ := f.exists_place rfl ha₁
  obtain ⟨h₃, h₄⟩ := f.place_mem_Ioo rfl ha₁ hb₁ hab₁ (by norm_num) ht₄
  obtain ⟨q, hq⟩ := q
  obtain rfl : q = f.mapCompl (r.point p).1 := Subtype.ext (by
    have := h₁ 0 t₀.2.1
    rwa [δ'.source, δ.1.source] at this)
  have key := f.mapsTrack_of_wedge (p := r.point p) (q := ⟨_, hq⟩)
    (fun p hp => image_mono (Q.graph.wedge_subset_upper _ _ _) (H p hp)) ha₁ (by
      rw [dist_comm] at ht₅
      simpa [Prod.dist_eq, hη] using ht₅) hb₁ h₃ h₄ hab₁ rfl (w := r.offMarks m) ht₃
    ((δ.cut t ht₁.1).map r.offMarks.continuous) hρ hρ'
  have ht : (0 : ℝ) < t := t₀.2.1.trans_lt ht₂.1
  let u : I := ⟨t₀ / t, div_nonneg t₀.2.1 t.2.1, (div_le_one ht).2 ht₂.1.le⟩
  have hu : t * u = t₀ := Subtype.ext (mul_div_cancel₀ _ ht.ne')
  refine (congrArg₂ f.MapsTrack (r.track_eq δ ht₁ hρ) (Path.Homotopic.Quotient.eq.2 ?_)).mpr key
  refine Q.graph.homotopic_follow (.inl (f.arc (r.tip a).1)) (t := t₀) (u := u) (fun s => ?_)
    (fun s hs => (h₂ s hs).1) (fun s hs => ?_) hρ'
  · refine Subtype.ext ((h₁ _ unitInterval.mul_le_left).trans ?_)
    change f.toDiffeomorph (r.toFun (δ.1 (t₀ * s))) = f.toDiffeomorph (r.toFun (δ.1 (t * (u * s))))
    rw [← mul_assoc, hu]
  · exact (h₂ (t * s) (hu ▸ Subtype.coe_le_coe.1 (mul_le_mul_of_nonneg_left hs t.2.1))).2
      (unitInterval.mul_le_left.trans_lt ht₁.1)

/-- The tracks of the arcs that a track of a marked point determines in isomorphic graphs correspond
to each other. -/
theorem mapsTrack_track {Q : ColouredXGraph S φ} (s : M.EndIso Q o) (f : P.toXGraph.Iso Q.toXGraph)
    (h : ∀ m, s.toFun m = f.toDiffeomorph (r.toFun m)) {p : M.Point} {a : M.marks}
    (γ : M.Track p a) : f.MapsTrack (r.track γ) (s.track γ) :=
  r.mapsTrack_map f h (congrArg Prod.fst (r.tip_eq_map s f h a)) (s.mapsTrack_iff.2 rfl)

end ColouredSurface.EndIso

end FurtherTheory.GraphHQFT
