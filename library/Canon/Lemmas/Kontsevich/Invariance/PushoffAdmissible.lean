/-
The frame of slabs of a frame of horizontal push-offs is admissible.
-/
import Canon.Lemmas.Kontsevich.Invariance.PushoffMeet
import Canon.Lemmas.Kontsevich.Invariance.PushoffSign
import Canon.Lemmas.Kontsevich.Invariance.RegularLevels

/-!
# The frame of slabs of a frame of push-offs is admissible

A frame of horizontal push-offs of a singular knot gives a frame of slabs over the edges of a
picture of one of its corners (`Kontsevich.Invariance.pushoffSlabFrame`). Here the conditions of
`SlabFrame.IsAdmissible` are checked for it: the smoothness of the base positions and of the
bumps, the support of the bumps, the position of the slabs with respect to the intervals of
heights of the edges, and, from the files on the meetings and on the signs of the crossings, the
conditions on the pushed edge in its slab. The heights of the slabs are regular levels of the
corners.

## Main statements

* `Kontsevich.Invariance.isAdmissible_pushoffSlabFrame`: the frame of slabs is admissible.
* `Kontsevich.Invariance.isRegularLevel_of_mem_slab`: the heights of the slabs are regular
  levels.
-/

open scoped Manifold ContDiff
open MeasureTheory ChordDiagram Set Vassiliev

noncomputable section

namespace Kontsevich

namespace Invariance

/-- The complex coordinate of a point of `ℝ³` is a smooth function of the point. -/
theorem contDiff_complexCoord :
    ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => (⟨x 0, x 1⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.prodMk
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff)

variable {k : ℕ}

variable {κ : ℝ → EuclideanSpace ℝ (Fin 3)} {a b : Fin k → ℝ} {e : EuclideanSpace ℝ (Fin 3)}
  {up : Fin k → Bool} {ζ : Fin k → ℝ → ℝ} {δ : ℝ} {L : (Fin k → Bool) → Knot3} {M : Picture}
  {s : Fin (M.c + 1) → ℝ} {A B : Fin k → Fin M.c} {ord : Fin k → Fin k}

/-- A critical value of the height of the curve of a frame of push-offs is not a height of a
closed slab. -/
theorem notMem_slab_of_deriv_eq_zero (hF : IsPushoffFrame κ a b e up ζ δ) (l : Fin k) {x : ℝ}
    (hx : deriv (fun r => κ r 2) x = 0) :
    κ x 2 ∉ Icc (min (κ (a l - δ) 2) (κ (a l + δ) 2)) (max (κ (a l - δ) 2) (κ (a l + δ) 2)) := by
  intro hmem
  rw [← hF.image_window l] at hmem
  obtain ⟨y, hy, hyx⟩ := hmem
  exact hF.window_noncritical l y hy x hx hyx.symm

/-- The ends of the interval of heights of an edge are not heights of a closed slab. -/
theorem lo_hi_notMem_slab (hF : IsPushoffFrame κ a b e up ζ δ)
    (hL : ∀ ε t, L ε 0 t = κ t + (∑ l, (if ε l = up l then (1 : ℝ) else -1) * ζ l t) • e)
    (hP : M.PresentsBy (L fun _ => true) s) (l : Fin k) (g : Fin M.c) :
    M.lo g ∉ Icc (min (κ (a l - δ) 2) (κ (a l + δ) 2)) (max (κ (a l - δ) 2) (κ (a l + δ) 2)) ∧
      M.hi g ∉ Icc (min (κ (a l - δ) 2) (κ (a l + δ) 2))
        (max (κ (a l - δ) 2) (κ (a l + δ) 2)) := by
  have hK : (L fun _ => true).height 0 = fun t => κ t 2 := congrFun (height_pushoff hF hL _) 0
  have h1 : deriv (fun r => κ r 2) (s g.castSucc) = 0 := by
    rw [← hK]
    exact hP.deriv_height_castSucc g
  have h2 : deriv (fun r => κ r 2) (s g.succ) = 0 := by
    rw [← hK]
    exact hP.deriv_height_succ g
  have n1 := notMem_slab_of_deriv_eq_zero hF l h1
  have n2 := notMem_slab_of_deriv_eq_zero hF l h2
  rw [hP.lo g, hP.hi g, hK]
  constructor
  · rcases min_choice (κ (s g.castSucc) 2) (κ (s g.succ) 2) with h | h
    · rw [h]
      exact n1
    · rw [h]
      exact n2
  · rcases max_choice (κ (s g.castSucc) 2) (κ (s g.succ) 2) with h | h
    · rw [h]
      exact n1
    · rw [h]
      exact n2

/-- The frame of slabs of a frame of push-offs is admissible. -/
theorem isAdmissible_pushoffSlabFrame (hF : IsPushoffFrame κ a b e up ζ δ)
    (hL : ∀ ε t, L ε 0 t = κ t + (∑ l, (if ε l = up l then (1 : ℝ) else -1) * ζ l t) • e)
    (hP : M.PresentsBy (L fun _ => true) s)
    (hA : ∀ l, ∃ m : ℤ, ∀ x ∈ Icc (a l - δ) (a l + δ),
      x + m * (2 * Real.pi) ∈ Ioo (s (A l).castSucc) (s (A l).succ))
    (hB : ∀ l, ∃ m : ℤ, b l + m * (2 * Real.pi) ∈ Ioo (s (B l).castSucc) (s (B l).succ))
    (hord : Function.Bijective ord) (hanti : ∀ i j, i < j →
      max (κ (a (ord j) - δ) 2) (κ (a (ord j) + δ) 2) <
        min (κ (a (ord i) - δ) 2) (κ (a (ord i) + δ) 2)) :
    (pushoffSlabFrame κ a e up ζ δ (L fun _ => true) M s A B ord).IsAdmissible := by
  have hK : (L fun _ => true).height 0 = fun t => κ t 2 := congrFun (height_pushoff hF hL _) 0
  have hKx : ∀ x, (L fun _ => true).height 0 x = κ x 2 := fun x => congrFun hK x
  have hδ : 0 < δ := hF.width_pos
  -- the first parameter of a double point in the arc of its edge
  have hAa : ∀ l, ∃ m : ℤ, a l + m * (2 * Real.pi) ∈ Ioo (s (A l).castSucc) (s (A l).succ) :=
    fun l => (hA l).imp fun m hm => hm (a l) ⟨by linarith, by linarith⟩
  -- the level of a crossing is strictly inside its slab
  have hlevel : ∀ l, κ (a l) 2 ∈ Ioo (min (κ (a l - δ) 2) (κ (a l + δ) 2))
      (max (κ (a l - δ) 2) (κ (a l + δ) 2)) := fun l => by
    rw [← hF.image_window_Ioo l]
    exact ⟨a l, ⟨by linarith, by linarith⟩, rfl⟩
  -- the level of a crossing is a height of both edges
  have haliveA : ∀ l, M.Alive (A l) (κ (a l) 2) := fun l => by
    obtain ⟨m, hm⟩ := hAa l
    have h := hP.alive_height hm
    rwa [hKx, hF.apply_add_int_mul] at h
  have haliveB : ∀ l, M.Alive (B l) (κ (a l) 2) := fun l => by
    obtain ⟨m, hm⟩ := hB l
    have h := hP.alive_height hm
    rwa [hKx, hF.apply_add_int_mul, ← hF.apply_eq l] at h
  refine
    { dir_ne := ?_
      base_smooth := ?_
      bump_smooth := ?_
      bump_nonneg := ?_
      bump_supp := ?_
      level_mem := hlevel
      ord_bijective := hord
      ord_anti := hanti
      lo_notMem := fun l g => (lo_hi_notMem_slab hF hL hP l g).1
      hi_notMem := fun l g => (lo_hi_notMem_slab hF hL hP l g).2
      fst_alive := ?_
      snd_alive := ?_
      fst_ne_snd := ?_
      base_ne := fun l g t hg ht h1 h2 h3 =>
        pushoffSlabFrame_base_ne hF hL hP hA hB l g t hg ht h1 h2 h3
      im_ne := fun l g t hg ht h1 h2 h3 h4 =>
        pushoffSlabFrame_im_ne hF hL hP hA hB l g t hg ht h1 h2 h3 h4
      base_level := ?_
      bump_level := ?_
      sign := fun l => pushoffSlabFrame_sign hF hL hP hA hB l }
  · -- the direction is not zero
    intro h0
    have h0' : (⟨e 0, e 1⟩ : ℂ) = 0 := h0
    have hre : e 0 = 0 := congrArg Complex.re h0'
    have him : e 1 = 0 := congrArg Complex.im h0'
    have he : e = 0 := by
      ext i
      fin_cases i
      · exact hre
      · exact him
      · exact hF.dir_two
    have hn := hF.norm_dir
    rw [he, norm_zero] at hn
    exact zero_ne_one hn
  · -- the base positions are smooth
    intro g
    exact ((contDiff_complexCoord.comp hF.sing.1).comp_contDiffOn
      (hP.contDiffOn_edgeParam g)).of_le (by norm_cast)
  · -- the bumps are smooth
    intro l g
    exact ((hF.bump_smooth l).comp_contDiffOn (hP.contDiffOn_edgeParam g)).of_le (by norm_cast)
  · -- the bumps are nonnegative
    intro l g t
    exact (hF.bump_mem l _).1
  · -- the support of a bump
    intro l g t h1 h2 h3
    have halive : M.Alive g t := ⟨h1, h2⟩
    have hx := hP.edgeParam_mem halive
    have hxt := hP.height_edgeParam halive
    obtain ⟨m, hm⟩ := hF.bump_supp l _ h3
    rw [abs_lt] at hm
    obtain ⟨m', hm'⟩ := hA l
    set x := edgeParam (L fun _ => true) s g t with hxdef
    have hy : x - m * (2 * Real.pi) ∈ Ioo (a l - δ) (a l + δ) :=
      ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have hy' := hm' _ (Ioo_subset_Icc_self hy)
    have hg : g = A l := by
      by_contra hne
      exact PeriodicArcs.not_exists_int_of_mem_Ioo hP.strictMono hP.last hne hx hy'
        ⟨m - m', by push_cast; ring⟩
    refine ⟨hg, ?_⟩
    show t ∈ Ioo (min (κ (a l - δ) 2) (κ (a l + δ) 2)) (max (κ (a l - δ) 2) (κ (a l + δ) 2))
    rw [← hF.image_window_Ioo l]
    refine ⟨x - m * (2 * Real.pi), hy, ?_⟩
    have hκ : κ (x - m * (2 * Real.pi)) = κ x := by
      have h := hF.apply_add_int_mul (x - m * (2 * Real.pi)) m
      rw [sub_add_cancel] at h
      exact h.symm
    show κ (x - m * (2 * Real.pi)) 2 = t
    rw [hκ, ← hKx]
    exact hxt
  · -- the pushed edge lives on the whole slab
    intro l
    obtain ⟨m, hm⟩ := hA l
    have h1 := hP.alive_height (hm (a l - δ) ⟨le_refl _, by linarith⟩)
    have h2 := hP.alive_height (hm (a l + δ) ⟨by linarith, le_refl _⟩)
    rw [hKx, hF.apply_add_int_mul] at h1 h2
    exact ⟨lt_min h1.1 h2.1, max_lt h1.2 h2.2⟩
  · -- the second edge lives on the whole slab
    intro l
    have hl := hlevel l
    have hb := haliveB l
    have n := lo_hi_notMem_slab hF hL hP l (B l)
    constructor
    · by_contra hcon
      exact n.1 ⟨not_lt.1 hcon, (hb.1.trans hl.2).le⟩
    · by_contra hcon
      exact n.2 ⟨(hl.1.trans hb.2).le, not_lt.1 hcon⟩
  · -- the two edges of a crossing are different
    intro l hAB
    obtain ⟨m, hm⟩ := hAa l
    obtain ⟨m', hm'⟩ := hB l
    have hAB' : A l = B l := hAB
    rw [← hAB'] at hm'
    have heq : (L fun _ => true).height 0 (a l + m * (2 * Real.pi)) =
        (L fun _ => true).height 0 (b l + m' * (2 * Real.pi)) := by
      rw [hKx, hKx, hF.apply_add_int_mul, hF.apply_add_int_mul, hF.apply_eq l]
    have h := hP.injOn_height (A l) hm hm' heq
    exact hF.chordParams.2.2 l l ⟨m' - m, by push_cast; linarith⟩
  · -- the two edges of a crossing meet at its level
    intro l
    obtain ⟨m, hm⟩ := hAa l
    obtain ⟨m', hm'⟩ := hB l
    have h1 : edgeParam (L fun _ => true) s (A l) (κ (a l) 2) = a l + m * (2 * Real.pi) :=
      edgeParam_height_add hF hL hP hm
    have h2 : edgeParam (L fun _ => true) s (B l) (κ (a l) 2) = b l + m' * (2 * Real.pi) := by
      rw [hF.apply_eq l]
      exact edgeParam_height_add hF hL hP hm'
    show (⟨κ (edgeParam (L fun _ => true) s (A l) (κ (a l) 2)) 0,
        κ (edgeParam (L fun _ => true) s (A l) (κ (a l) 2)) 1⟩ : ℂ) =
      ⟨κ (edgeParam (L fun _ => true) s (B l) (κ (a l) 2)) 0,
        κ (edgeParam (L fun _ => true) s (B l) (κ (a l) 2)) 1⟩
    rw [h1, h2, hF.apply_add_int_mul, hF.apply_add_int_mul, hF.apply_eq l]
  · -- the bump is positive at the level of the crossing
    intro l
    obtain ⟨m, hm⟩ := hAa l
    have h1 : edgeParam (L fun _ => true) s (A l) (κ (a l) 2) = a l + m * (2 * Real.pi) :=
      edgeParam_height_add hF hL hP hm
    show 0 < ζ l (edgeParam (L fun _ => true) s (A l) (κ (a l) 2))
    rw [h1, hF.bump_add_int_mul, hF.bump_center]
    exact one_pos

/-- The heights of the slabs are regular levels of the corners. -/
theorem isRegularLevel_of_mem_slab (hF : IsPushoffFrame κ a b e up ζ δ)
    (hL : ∀ ε t, L ε 0 t = κ t + (∑ l, (if ε l = up l then (1 : ℝ) else -1) * ζ l t) • e)
    (hP : M.PresentsBy (L fun _ => true) s) (l : Fin k) {t : ℝ}
    (ht : t ∈ Icc (min (κ (a l - δ) 2) (κ (a l + δ) 2)) (max (κ (a l - δ) 2) (κ (a l + δ) 2))) :
    integral.IsRegularLevel (L fun _ => true) t := by
  have hK : (L fun _ => true).height 0 = fun t => κ t 2 := congrFun (height_pushoff hF hL _) 0
  have hKx : ∀ x, (L fun _ => true).height 0 x = κ x 2 := fun x => congrFun hK x
  have ht' := ht
  rw [← hF.image_window l] at ht'
  obtain ⟨y, hy, hyt⟩ := ht'
  have hyt' : κ y 2 = t := hyt
  rw [hP.isRegularLevel_iff]
  constructor
  · have hreg : deriv ((L fun _ => true).height 0) y ≠ 0 := by
      rw [hK]
      exact hF.window_regular l y hy
    obtain ⟨g, m, hm⟩ := hP.exists_mem_Ioo_of_deriv_ne_zero hreg
    have h := hP.alive_height hm
    rw [hKx, hF.apply_add_int_mul, hyt'] at h
    exact ⟨g, h⟩
  · intro g hg
    have h1 : deriv (fun r => κ r 2) (s g.castSucc) = 0 := by
      rw [← hK]
      exact hP.deriv_height_castSucc g
    have h2 : κ (s g.castSucc) 2 = t := by
      rw [← hKx]
      exact hg
    refine notMem_slab_of_deriv_eq_zero hF l h1 ?_
    rw [h2]
    exact ht

end Invariance

end Kontsevich

end
