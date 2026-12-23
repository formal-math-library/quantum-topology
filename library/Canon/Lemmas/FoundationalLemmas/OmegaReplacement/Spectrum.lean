import Canon.Lemmas.FoundationalLemmas.OmegaReplacement.Profile
import Canon.Lemmas.FoundationalLemmas.OmegaReplacement.Telescope

/-!
# The Ω-spectrum replacement of a spectrum

The telescopes of the iterated loop spaces of a spectrum `X` form a spectrum `LX`: the loop of
`LX_{n+1}` given by a point of `LX_n` climbs to the height of the point less one, runs along the
loop given by its image one stage higher, and descends.  The inclusions at height `0` form a map
of spectra `X → LX`, natural in `X`.

## Main definitions

* `replacement`: the functor `X ↦ LX`.
* `replacementUnit`: the natural map `X → LX`.
-/

universe u

open CategoryTheory
open scoped unitInterval

noncomputable section

namespace FoundationalLemmas.OmegaReplacement

variable {X Y : SequentialSpectrum.{u}} {n : ℕ}

/-- The height of a point of the telescope less one, cut off at `0`. -/
def lowered (p : Telescope X n) : ℝ := max (p.height - 1) 0

/-- The lowered height is not negative. -/
theorem lowered_nonneg (p : Telescope X n) : 0 ≤ lowered p := le_max_right _ _

/-- A point with lowered height below `k + 1` has an image in the stage `k + 1`. -/
theorem height_lt_of_lowered_lt {p : Telescope X n} {k : ℕ} (h : lowered p < k + 1) :
    p.height < (k + 1 : ℕ) + 1 := by
  push_cast
  have := le_max_left (p.height - 1) 0
  unfold lowered at h
  linarith

/-- The structure map of the replacement: climb, run along the loop one stage higher, descend. -/
def step (t : I) (p : Telescope X n) : Telescope X (n + 1) :=
  Telescope.mk (climb (lowered p) t) (climb_nonneg (lowered_nonneg p) t)
    (fun k _ =>
      if h : lowered p < k + 1 then
        evalLoop (p.pt (k + 1) (height_lt_of_lowered_lt h)) (runTime (lowered p) t)
      else (iterLoop X k (n + 1)).base)
    fun k hk _ => by
      by_cases h : lowered p < k + 1
      · have h' : lowered p < (k + 1 : ℕ) + 1 := by push_cast; linarith
        rw [dif_pos h, dif_pos h', ← evalLoop_bond]
        exact congrArg (fun y => evalLoop y _) (p.compat (k + 1) _ _)
      · rw [dif_neg h, bond_base]
        split_ifs with h'
        · rcases runTime_of_climb_lt (hk.trans_le (not_lt.1 h)) with e | e <;> simp [e]
        · rfl

/-- At the start of the interval the structure map gives the base point. -/
theorem step_zero (p : Telescope X n) : step 0 p = Telescope.base X (n + 1) := by
  refine Telescope.ext_of (climb_zero (lowered_nonneg p)) fun k _ _ => ?_
  simp [step, runTime_zero (lowered_nonneg p), Telescope.base]

/-- At the end of the interval the structure map gives the base point. -/
theorem step_one (p : Telescope X n) : step 1 p = Telescope.base X (n + 1) := by
  refine Telescope.ext_of (climb_one (lowered_nonneg p)) fun k _ _ => ?_
  simp [step, runTime_one (lowered_nonneg p), Telescope.base]

/-- The structure map of the base point is the base point. -/
theorem step_base (t : I) : step t (Telescope.base X n) = Telescope.base X (n + 1) := by
  have h : lowered (Telescope.base X n) = 0 :=
    max_eq_right (show (0 : ℝ) - 1 ≤ 0 by norm_num)
  refine Telescope.ext_of ((congrArg (climb · t) h).trans (climb_zero_left t)) fun k _ _ => ?_
  change dite _ _ _ = _
  split_ifs
  · exact evalLoop_base _
  · rfl

/-- The lowered height is continuous. -/
theorem continuous_lowered : Continuous (lowered : Telescope X n → ℝ) :=
  (Telescope.continuous_height.sub continuous_const).max continuous_const

/-- The structure map is continuous. -/
theorem continuous_step : Continuous fun q : I × Telescope X n => step q.1 q.2 := by
  have hL : Continuous fun q : I × Telescope X n => lowered q.2 :=
    continuous_lowered.comp continuous_snd
  refine Telescope.continuous_iff.2 ⟨continuous_climb.comp (hL.prodMk continuous_fst), fun k => ?_⟩
  let U := {q : I × Telescope X n // climb (lowered q.2) q.1 < k + 1}
  refine continuous_iff_continuousAt.2 fun (q : U) => ?_
  have hv : Continuous fun q : U => lowered q.1.2 := hL.comp continuous_subtype_val
  by_cases h : lowered q.1.2 < k + 1
  · have hO : IsOpen {q : U | lowered q.1.2 < k + 1} := isOpen_lt hv continuous_const
    refine (hO.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨q, h⟩)).1 ?_
    refine ContinuousAt.congr (Continuous.continuousAt ?_)
      (Filter.Eventually.of_forall fun w => (dif_pos w.2).symm)
    exact (continuous_evalLoop k n).comp ((Telescope.continuous_pt_comp
      (g := fun w : {q : U | lowered q.1.2 < k + 1} => w.1.1.2)
      (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) (k + 1)
      fun w => height_lt_of_lowered_lt w.2).prodMk
        (continuous_runTime.comp ((hv.comp continuous_subtype_val).prodMk
          (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)))))
  · have hO : IsOpen {q : U | climb (lowered q.1.2) q.1.1 < lowered q.1.2} :=
      isOpen_lt (continuous_climb.comp (hv.prodMk
        (continuous_fst.comp continuous_subtype_val))) hv
    refine ContinuousAt.congr (continuousAt_const (y := (iterLoop X k (n + 1)).base))
      (Filter.eventually_of_mem (hO.mem_nhds (q.2.trans_le (not_lt.1 h))) fun w hw => ?_)
    change _ = dite _ _ _
    split_ifs
    · rcases runTime_of_climb_lt hw with e | e <;> simp [e]
    · rfl

variable (X) in
/-- The replacement spectrum `LX`: the telescopes of the iterated loop spaces. -/
def replacementObj : SequentialSpectrum.{u} where
  space n := Telescope X n
  base n := Telescope.base X n
  structMap _ := ⟨fun q => step q.1 q.2, continuous_step⟩
  structMap_zero _ := step_zero
  structMap_one _ := step_one
  structMap_base _ := step_base

/-- The maps of telescopes commute with the structure maps. -/
theorem map_step (f : X ⟶ Y) (t : I) (p : Telescope X n) :
    Telescope.map f (step t p) = step t (Telescope.map f p) := by
  refine Telescope.ext_of rfl fun k _ _ => ?_
  change iterMap f k (n + 1) (dite _ _ _) = dite _ _ _
  by_cases h : lowered p < k + 1
  · rw [dif_pos h, dif_pos (show lowered (Telescope.map f p) < k + 1 from h)]
    rfl
  · rw [dif_neg h, dif_neg (show ¬ lowered (Telescope.map f p) < k + 1 from h), iterMap_base]

/-- The map `LX → LY` of a map of spectra. -/
def replacementMap (f : X ⟶ Y) : replacementObj X ⟶ replacementObj Y where
  app _ := Telescope.map f
  app_base _ := Telescope.map_base f
  app_structMap _ t p := map_step f t p

/-- The inclusion at height `0` commutes with the structure maps. -/
theorem unit_structMap (t : I) (x : X.space n) :
    Telescope.unit X (n + 1) (X.structMap n (t, x)) = step t (Telescope.unit X n x) := by
  have h : lowered (Telescope.unit X n x) = 0 :=
    max_eq_right (show (0 : ℝ) - 1 ≤ 0 by norm_num)
  refine Telescope.ext_of ((climb_zero_left t).symm.trans (congrArg (climb · t) h.symm))
    fun k _ _ => ?_
  have hk : lowered (Telescope.unit X n x) < k + 1 := by rw [h]; positivity
  refine Eq.trans ?_ (dif_pos hk).symm
  rw [h, runTime_zero_left]
  exact bondFromZero_structMap X n t x k

variable (X) in
/-- The inclusion `X → LX` at height `0`. -/
def toReplacement : X ⟶ replacementObj X where
  app n := Telescope.unit X n
  app_base _ := Telescope.unit_base
  app_structMap _ t x := unit_structMap t x

/-- The replacement functor `X ↦ LX`. -/
def replacement : SequentialSpectrum.{u} ⥤ SequentialSpectrum.{u} where
  obj X := replacementObj X
  map f := replacementMap f
  map_id _ := SequentialSpectrum.hom_ext fun n _ =>
    Telescope.ext_of rfl fun k _ _ => iterMap_id k n _
  map_comp f g := SequentialSpectrum.hom_ext fun n _ =>
    Telescope.ext_of rfl fun k _ _ => iterMap_comp f g k n _

/-- The natural map `X → LX`. -/
def replacementUnit : 𝟭 SequentialSpectrum.{u} ⟶ replacement.{u} where
  app X := toReplacement X
  naturality _ _ f := SequentialSpectrum.hom_ext fun n x =>
    Telescope.ext_of rfl fun k _ _ => (iterMap_bondFromZero f n x k).symm

end FoundationalLemmas.OmegaReplacement

end
