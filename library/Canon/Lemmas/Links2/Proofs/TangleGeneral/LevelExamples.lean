import Canon.Lemmas.Links2.Proofs.TangleGeneral.LevelFraming
import Canon.Lemmas.FurtherTheorems.NormalTangles.FramePlane

/-!
# Framed level sets that are no tangles of the proofs

The plane of the times through the origin of space is the zero set of the coordinates of space. Its
normal plane, the base plane, can be tilted towards an axis of time and back again. Each of these
framings is that of a framed level set. Two of them do not come from vectors that turn the gradient
of an equation, as those of the proofs do: one tilts an axis before the last one, and the other
tilts the last axis, but ever later towards a face of the boxes.

## Main definitions

* `Published2.Links.LevelTangle.timePlane j n l K`: the plane of the times.
* `Published2.Links.LevelTangle.tilted a m θ h0 h1`: its framing through tilted planes.

## Main statements

* `Published2.Links.LevelTangle.exists_isLevelFamily_tilted_fixedAxis`: a framed level set whose
  planes do not contain the fixed axes.
* `Published2.Links.LevelTangle.exists_isLevelFamily_tilted_lastAxis`: a framed level set whose
  planes have no limit at a face of the boxes.
-/

open Set Function HigherBord HigherTangle TangleGeneral TangleGeneral.Values
open TangleGeneral.Values.Equation (point)
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace Published2.Links.LevelTangle

variable {j n l : ℕ} {K : Fin (j + 1 + n) → ℕ}

/-- The gradient of the last coordinate of space. -/
theorem gradient_last (q : (Fin (j + 1 + n) → ℝ) × ExtSimplex l) (a : Fin (j + 1 + n)) :
    gradient (fun p : (Fin (j + 1 + n) → ℝ) × (Fin (l + 1) → ℝ) =>
      p.1 (Fin.castAdd n (Fin.last j))) q a =
        (Pi.single (Fin.castAdd n (Fin.last j)) 1 : Fin (j + 1 + n) → ℝ) a := by
  have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (j + 1 + n) => ℝ)
    (Fin.castAdd n (Fin.last j))).comp (ContinuousLinearMap.fst ℝ (Fin (j + 1 + n) → ℝ)
      (Fin (l + 1) → ℝ))).hasFDerivAt (x := (q.1, q.2.1))
  rw [gradient]
  refine (congrArg (· (Pi.single a 1, 0)) h.fderiv).trans ?_
  simp [Pi.single_apply, eq_comm]

/-- The plane of the times through the origin of space, as the zero set of the last coordinate of
space in the plane of this coordinate and the times. -/
def timePlane (j n l : ℕ) (K : Fin (j + 1 + n) → ℕ) : Hypersurface j n l K where
  I := fun _ => standardIntervals _ l
  eqn := fun p => p.1 (Fin.castAdd n (Fin.last j))
  contDiff_eqn := by fun_prop
  exists_gradient_ne_zero q _ := ⟨Fin.castAdd n (Fin.last j), by simp, by
    rw [gradient_last, Pi.single_eq_same]; exact one_ne_zero⟩
  cut q hq i t h₁ h₂ := by
    refine ⟨Fin.castAdd n (Fin.last j), by simp, ?_, by
      rw [gradient_last, Pi.single_eq_same]; exact one_ne_zero⟩
    by_contra h
    have h0 : q.1 i = 0 := by
      rcases lt_or_ge (i : ℕ) j with h' | h'
      · exact hq.1 ⟨i, h'⟩
      · have h1 : i = Fin.castAdd n (Fin.last j) := le_antisymm (not_lt.1 h) h'
        exact h1 ▸ hq.2.1
    rw [h0] at h₁ h₂
    exact not_zero_mem_standardIntervals t q.2 ⟨h₁, h₂⟩
  line := fun _ => Pi.single (Fin.castAdd n (Fin.last j)) 1
  continuous_line := continuous_const
  line_fixed p a := Pi.single_eq_of_ne (Fin.ne_of_val_ne (by simp; omega)) _
  line_ne_zero q _ t h := one_ne_zero (α := ℝ) (by
    simpa using congrFun h (Fin.castAdd n (Fin.last j)))
  line_zero q _ i _ := (gradient_last q i).symm
  line_one := fun _ _ => rfl

/-- The coordinates of space. -/
def spaceCoords (j n : ℕ) : Space j n →L[ℝ] (Fin (0 + (j + 1)) → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.proj (Fin.castAdd n (Fin.cast (zero_add _) i))).comp coords

/-- They are the equations of the plane of the times. -/
theorem levelMap_timePlane (s : ExtSimplex l) :
    levelMap (timePlane j n l K).eqn s = spaceCoords j n := by
  funext v i
  unfold levelMap
  split_ifs with h
  · rfl
  · obtain rfl := eq_lastIndex h
    rfl

open scoped unitInterval

/-- An axis of space is no axis of time. -/
theorem castAdd_ne_natAdd (i : Fin (0 + (j + 1))) (b : Fin n) :
    Fin.castAdd n (Fin.cast (zero_add _) i) ≠ Fin.natAdd (j + 1) b :=
  Fin.ne_of_val_ne (by simp; omega)

/-- The axes of space, the axis `a` tilted towards the axis `m` of time with slope `θ`. -/
def tiltedAxes (a : Fin (0 + (j + 1))) (m : Fin n) (θ : ℝ) (i : Fin (0 + (j + 1))) : Space j n :=
  planeVector (Pi.single (Fin.castAdd n (Fin.cast (zero_add _) i)) 1 +
    Pi.single (Fin.natAdd (j + 1) m) (if i = a then θ else 0))

/-- In the directions of space they are the standard basis. -/
theorem spaceCoords_tiltedAxes (a : Fin (0 + (j + 1))) (m : Fin n) (θ : ℝ)
    (i : Fin (0 + (j + 1))) : spaceCoords j n (tiltedAxes a m θ i) = Pi.single i 1 := by
  funext k
  simp [spaceCoords, coords, tiltedAxes, planeVector, Pi.single_apply, castAdd_ne_natAdd]

/-- They are linearly independent. -/
theorem linearIndependent_tiltedAxes (a : Fin (0 + (j + 1))) (m : Fin n) (θ : ℝ) :
    LinearIndependent ℝ (tiltedAxes a m θ) := by
  refine LinearIndependent.of_comp (spaceCoords j n).toLinearMap ?_
  rw [show (spaceCoords j n).toLinearMap ∘ tiltedAxes a m θ = fun i => Pi.single i 1 from
    funext (spaceCoords_tiltedAxes a m θ)]
  exact Pi.linearIndependent_single_one _ _

/-- They depend continuously on the slope. -/
theorem continuous_tiltedAxes (a : Fin (0 + (j + 1))) (m : Fin n) :
    Continuous (tiltedAxes (j := j) a m) := by
  refine continuous_pi fun i => continuous_planeVector.comp (continuous_const.add ?_)
  refine (continuous_single _).comp ?_
  split_ifs
  exacts [continuous_id, continuous_const]

/-- The plane of the tilted axes. -/
def tiltedPlane (a : Fin (0 + (j + 1))) (m : Fin n) :
    C(ℝ, RealGrassmannian (0 + (j + 1)) (Space j n)) :=
  (FurtherTheorems.NormalTangles.framePlane _ _).comp
    ⟨fun θ => ⟨tiltedAxes a m θ, linearIndependent_tiltedAxes a m θ⟩,
      (continuous_tiltedAxes a m).subtype_mk _⟩

/-- It is spanned by the tilted axes. -/
theorem toSubmodule_tiltedPlane (a : Fin (0 + (j + 1))) (m : Fin n) (θ : ℝ) :
    (tiltedPlane a m θ).toSubmodule = Submodule.span ℝ (range (tiltedAxes a m θ)) :=
  Submodule.range_starProjection _

/-- Without a slope it is the base plane. -/
theorem toSubmodule_tiltedPlane_zero (a : Fin (0 + (j + 1))) (m : Fin n) :
    (tiltedPlane a m 0).toSubmodule = basePlane 0 (j + 1) n := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ((tiltedPlane a m 0).2.2.trans finrank_basePlane.symm)
  rw [toSubmodule_tiltedPlane, Submodule.span_le]
  rintro _ ⟨i, rfl⟩ b
  simp [tiltedAxes, planeVector, (castAdd_ne_natAdd _ _).symm]

/-- The slope of the vectors of the plane. -/
theorem apply_of_mem_tiltedPlane {a : Fin (0 + (j + 1))} {m : Fin n} {θ : ℝ} {v : Space j n}
    (hv : v ∈ (tiltedPlane a m θ).toSubmodule) :
    coords v (Fin.natAdd (j + 1) m) = θ * coords v (Fin.castAdd n (Fin.cast (zero_add _) a)) := by
  rw [toSubmodule_tiltedPlane] at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    show (Pi.single _ _ + Pi.single _ _ : Fin (j + 1 + n) → ℝ) _ =
      θ * (Pi.single _ _ + Pi.single _ _ : Fin (j + 1 + n) → ℝ) _
    simp [Pi.single_apply, (castAdd_ne_natAdd _ _).symm, eq_comm]
  | zero => simp
  | add v w _ _ hv hw => rw [map_add, Pi.add_apply, Pi.add_apply, hv, hw, mul_add]
  | smul c v _ hv => rw [map_smul, Pi.smul_apply, Pi.smul_apply, hv, smul_eq_mul, smul_eq_mul,
      mul_left_comm]

section Tilted

variable (a : Fin (0 + (j + 1))) (m : Fin n) (θ : C(Points (timePlane j n l K).carrier × I, ℝ))
  (h0 : ∀ q, θ (q, 0) = 0) (h1 : ∀ q, θ (q, 1) = 0)

/-- The plane of the times, framed through planes that are tilted with slope `θ`. -/
def tilted : TangSimplex 0 (j + 1) n K l where
  toPBordSimplex := (timePlane j n l K).toBord
  framing s := Framing.ofEuclidean
    (fun v hv => ((timePlane j n l K).exists_isLocalEquation_fibre s hv).imp fun _ h => h.1)
    (fun v t => tiltedPlane a m (θ (⟨(v.1, s), v.2⟩, t)))
    ((tiltedPlane a m).continuous.comp (θ.continuous.comp
      ((((continuous_subtype_val.comp continuous_fst).prodMk continuous_const).subtype_mk _).prodMk
        continuous_snd)))
    (fun v => by
      rw [h0, toSubmodule_tiltedPlane_zero]
      exact (((timePlane j n l K).toTang.framing s).map_one v).symm.trans
        (((timePlane j n l K).toTang.framing s).map_zero_eq v))
    (fun v => by rw [h1, toSubmodule_tiltedPlane_zero])
  continuous_framing := (tiltedPlane a m).continuous.comp θ.continuous

/-- Its members are framed level sets. -/
theorem isLevelFamily_tilted : IsLevelFamily (timePlane j n l K).eqn (tilted a m θ h0 h1) := by
  refine ⟨(timePlane j n l K).contDiff_eqn, fun s => ?_⟩
  have h := isLevelFraming_toTang (timePlane j n l K) s
  refine ⟨h.isOpen, h.contDiffOn, h.mem_iff, h.surjective, ⟨fun p => tiltedAxes a m
    (θ (⟨(p.1.1, s), p.1.2⟩, p.2)), ?_⟩, fun x i => ?_, fun x y => ?_, fun x t => ?_⟩
  · exact (continuous_tiltedAxes a m).comp (θ.continuous.comp
      ((((continuous_subtype_val.comp continuous_fst).prodMk continuous_const).subtype_mk _).prodMk
        continuous_snd))
  · show tiltedAxes a m (θ (_, 0)) i = _
    have h2 : fderiv ℝ (levelMap (timePlane j n l K).eqn s) x = spaceCoords j n := by
      rw [levelMap_timePlane, ContinuousLinearMap.fderiv]
    rw [h0, ← spaceCoords_tiltedAxes a m 0 i]
    simp only [← h2]
    refine (FramedLevelSet.normalFrame_fderiv _ fun u hu => ?_).symm
    rw [h2] at hu
    rw [real_inner_comm, tiltedAxes, inner_planeVector]
    have h3 : coords u (Fin.castAdd n (Fin.cast (zero_add _) i)) = 0 := congrFun hu i
    simpa [Pi.single_apply] using h3
  · show tiltedAxes a m (θ (_, 1)) = tiltedAxes a m (θ (_, 1))
    rw [h1, h1]
  · exact toSubmodule_tiltedPlane a m _

end Tilted

/-- A point of the plane of the times: all times are `-3 + y`. -/
def timePoint (j n : ℕ) (y : ℝ) : Space j n :=
  planeVector fun i => if (i : ℕ) ≤ j then 0 else -3 + y

/-- It lies in the boxes if `y` is positive and small. -/
theorem timePoint_mem {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) (s : ExtSimplex l) :
    timePoint j n y ∈ fibre (timePlane j n l fun _ => 1).carrier s := by
  refine ⟨fun a => if_pos a.2.le, if_pos (le_refl j), fun i => ?_⟩
  show 4 * ((0 : ℕ) : ℝ) - 3 < (if (i : ℕ) ≤ j then 0 else -3 + y) ∧
    (if (i : ℕ) ≤ j then 0 else -3 + y) < 4 * ((1 : ℕ) : ℝ) - 1
  split_ifs
  · norm_num
  · constructor <;> push_cast <;> linarith

/-- **A framed level set whose planes do not contain the fixed axes**, so that it is no tangle of
the proofs. -/
theorem exists_isLevelFamily_tilted_fixedAxis (j n l : ℕ) :
    ∃ τ : TangSimplex 0 (j + 1 + 1) (n + 1) (fun _ => 1) l, (∃ f, IsLevelFamily f τ) ∧
      ExtendsNearEnd τ ∧ ∀ H : Hypersurface (j + 1) (n + 1) l (fun _ => 1), H.toTang ≠ τ := by
  let θ : C(I, ℝ) := ⟨fun t => t * (1 - t), by fun_prop⟩
  refine ⟨tilted 0 0 (θ.comp ContinuousMap.snd) (fun _ => by simp [θ]) (fun _ => by simp [θ]),
    ⟨_, isLevelFamily_tilted _ _ _ _ _⟩, ?_, fun H hH => ?_⟩
  · exact ⟨⟨fun p => (tiltedPlane 0 0 (θ p.2)).1, continuous_subtype_val.comp
      ((tiltedPlane 0 0).continuous.comp (θ.continuous.comp continuous_snd))⟩,
        fun _ _ => Filter.Eventually.of_forall fun _ _ => rfl⟩
  · have h1 := ((exists_toTang_eq_iff _).1 ⟨H, hH⟩).2.1 (ExtSimplex.vertex 0)
      ⟨_, timePoint_mem one_pos le_rfl _⟩ ⟨2⁻¹, by norm_num⟩ (fixedAxis_mem_fixedPlane 0)
    have h2 := apply_of_mem_tiltedPlane (θ := (2⁻¹ : ℝ) * (1 - 2⁻¹)) h1
    have h3 : Fin.natAdd (j + 1 + 1) (0 : Fin (n + 1)) ≠ fixedAxis 0 := Fin.ne_of_val_ne (by simp)
    have h4 : Fin.castAdd (n + 1) (Fin.cast (zero_add _) (0 : Fin (0 + (j + 1 + 1)))) =
      fixedAxis 0 := rfl
    rw [h4] at h2
    norm_num [coords, planeVector, h3] at h2

/-- **A framed level set whose planes have no limit at a face of the boxes**, so that it is no
tangle of the proofs. -/
theorem exists_isLevelFamily_tilted_lastAxis (j n l : ℕ) :
    ∃ τ : TangSimplex 0 (j + 1) (n + 1) (fun _ => 1) l, (∃ f, IsLevelFamily f τ) ∧
      (∀ s x t, fixedPlane j (n + 1) ≤ ((τ.framing s).toFun x t).toSubmodule) ∧
        ∀ H : Hypersurface j (n + 1) l (fun _ => 1), H.toTang ≠ τ := by
  let y : Points (timePlane j (n + 1) l fun _ => 1).carrier → ℝ := fun q =>
    coords q.1.1 (Fin.natAdd (j + 1) 0) + 3
  have hy : ∀ q, y q ≠ 0 := fun q => by
    have h1 : 4 * ((0 : ℕ) : ℝ) - 3 < coords q.1.1 (Fin.natAdd (j + 1) 0) := (q.2.2.2 _).1
    have h2 : 0 < y q := by simp only [y]; push_cast at h1; linarith
    exact h2.ne'
  let θ : C(Points (timePlane j (n + 1) l fun _ => 1).carrier × I, ℝ) :=
    ⟨fun p => p.2 * (1 - p.2) / y p.1, by
      refine Continuous.div (by fun_prop) (.add ?_ continuous_const) fun p => hy p.1
      exact (continuous_apply _).comp (coords.continuous.comp (by fun_prop))⟩
  have hθ0 : ∀ q, θ (q, 0) = 0 := fun _ => by simp [θ]
  have hθ1 : ∀ q, θ (q, 1) = 0 := fun _ => by simp [θ]
  refine ⟨tilted (lastIndex j) 0 θ hθ0 hθ1, ⟨_, isLevelFamily_tilted _ _ _ _ _⟩, fun s x t => ?_,
    fun H hH => ?_⟩
  · rw [← Submodule.orthogonal_le_orthogonal_iff]
    intro u hu
    refine mem_orthogonal_fixedPlane.2 fun a => ?_
    have h1 : tiltedAxes (lastIndex j) (0 : Fin (n + 1)) (θ (⟨(x.1, s), x.2⟩, t)) ⟨a, by omega⟩ ∈
        (tiltedPlane (lastIndex j) (0 : Fin (n + 1)) (θ (⟨(x.1, s), x.2⟩, t))).toSubmodule := by
      rw [toSubmodule_tiltedPlane]
      exact Submodule.subset_span (mem_range_self _)
    have h2 := hu _ h1
    rw [tiltedAxes, if_neg (Fin.ne_of_val_ne a.2.ne), Pi.single_zero, add_zero,
      inner_planeVector] at h2
    have h3 : coords u ⟨a, by omega⟩ = 0 := by simpa [Pi.single_apply] using h2
    exact h3
  · obtain ⟨P, hP⟩ := ((exists_toTang_eq_iff _).1 ⟨H, hH⟩).2.2
    let s : ExtSimplex l := ExtSimplex.vertex 0
    let c : I → Space j (n + 1) × ExtSimplex l := fun d => (timePoint j (n + 1) d, s)
    have hc : Continuous c := by
      refine (continuous_planeVector.comp (continuous_pi fun i => ?_)).prodMk continuous_const
      split_ifs <;> fun_prop
    have hcM : ∀ d : I, 0 < d → (c d).1 ∈ fibre (timePlane j (n + 1) l fun _ => 1).carrier s :=
      fun d hd => timePoint_mem hd d.2.2 s
    have h0 : ∃ᶠ d : I in 𝓝 0, 0 < d := by
      have := nhdsGT_neBot_of_exists_gt ⟨(1 : I), zero_lt_one⟩
      exact (eventually_mem_nhdsWithin (s := Ioi (0 : I))).frequently.filter_mono nhdsWithin_le_nhds
    have h1 := hP (c 0) (mem_closure_of_frequently_of_tendsto (h0.mono hcM) hc.continuousAt)
    have h2 : P (c 0, 1) = (tiltedPlane (lastIndex j) 0 0).1 := by
      have h3 : Continuous fun d : I => (c d, (1 : I)) := by fun_prop
      refine (isClosed_eq (P.continuous.comp h3) continuous_const).mem_of_frequently_of_tendsto
        ((h0.and_eventually (h3.continuousAt.eventually h1)).mono fun d hd => ?_) Filter.tendsto_id
      refine (hd.2 (hcM d hd.1)).trans ?_
      show (tiltedPlane (lastIndex j) 0 (θ (_, 1))).1 = _
      rw [hθ1]
    have h3 : P (c 0, σ 0) (tiltedAxes (lastIndex j) 0 (1 - 0) (lastIndex j)) =
        tiltedAxes (lastIndex j) 0 (1 - 0) (lastIndex j) := by
      have h4 : Continuous fun d : I => (c d, σ d) := by fun_prop
      have h5 : Continuous fun d : I =>
          tiltedAxes (lastIndex j) (0 : Fin (n + 1)) (1 - d) (lastIndex j) :=
        (continuous_apply _).comp ((continuous_tiltedAxes _ _).comp (by fun_prop))
      refine (isClosed_eq ((P.continuous.comp h4).clm_apply h5) h5).mem_of_frequently_of_tendsto
        ((h0.and_eventually (h4.continuousAt.eventually (by simpa using h1))).mono fun d hd => ?_)
          Filter.tendsto_id
      have h6 : θ (⟨c d, hcM d hd.1⟩, σ d) = 1 - d := by
        have h7 : y ⟨c d, hcM d hd.1⟩ = d := by
          show (if j + 1 + 0 ≤ j then 0 else -3 + (d : ℝ)) + 3 = d
          rw [if_neg (by omega)]
          ring
        show (σ d : ℝ) * (1 - σ d) / y _ = 1 - d
        rw [h7, unitInterval.coe_symm_eq, sub_sub_cancel,
          mul_div_cancel_right₀ _ (show (0 : ℝ) < d from hd.1).ne']
      show P (c d, σ d) (tiltedAxes (lastIndex j) 0 (1 - d) (lastIndex j)) = _
      rw [hd.2 (hcM d hd.1)]
      show (tiltedPlane (lastIndex j) 0 (θ (_, σ d))).1 _ = _
      rw [h6]
      exact Submodule.starProjection_eq_self_iff.2 (Submodule.subset_span (mem_range_self _))
    rw [unitInterval.symm_zero, sub_zero, h2] at h3
    have h4 := apply_of_mem_tiltedPlane (a := lastIndex j) (m := (0 : Fin (n + 1))) (θ := 0)
      ⟨_, h3⟩
    simp [coords, tiltedAxes, planeVector, (castAdd_ne_natAdd _ _).symm] at h4

end Published2.Links.LevelTangle
