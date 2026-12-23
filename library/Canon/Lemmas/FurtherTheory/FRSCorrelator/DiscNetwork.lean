/-
The network of a two-point disc, over the definitions of networks alone.
-/
import Canon.DefectTQFT.FRS.Network
import Canon.Lemmas.DefectTQFT.FRS.Net.DiscGlue
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Chart
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Diagram
import Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Faces

/-!
# The network of a two-point disc

The two-point drawing on the disc, read by the coordinates of a two-point disc, follows the
prescription.  This is the network of `Canon.Lemmas.DefectTQFT.FRS.TwoPointDisc.Rules`, built
without the files on realisations, so that it can be read next to wrong variants of the definition
of cobordisms of the construction.

## Main definitions

* `FurtherTheory.FRSCorrelator.discNet`: the network.

## Main results

* `FurtherTheory.FRSCorrelator.isFRS_discNet`: it follows the prescription.
-/

open CategoryTheory MonoidalCategory MonObj RibbonGraphB Set DGGPR
open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory MonObj RibbonGraphB Set DGGPR DefectTQFT.TwoPointDisc

noncomputable section

universe w v u

namespace FurtherTheory.FRSCorrelator

open DefectTQFT DefectTQFT.FRS

section Slice

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- The velocity of a curve of the slice. -/
theorem curveVelocity_slice {f : ℝ → X} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hf : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) f (Icc 0 1) s) :
    curveVelocity (fun s => (f s, (0 : ℝ))) s =
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) f (Icc 0 1) s 1, 0) := by
  unfold curveVelocity
  erw [(hf.hasMFDerivWithinAt.prodMk (hasMFDerivWithinAt_const (0 : ℝ) _ s)).mfderivWithin
    ((uniqueDiffOn_Icc zero_lt_one) s hs).uniqueMDiffWithinAt]
  rfl

/-- A non-zero vector of the slice and the vertical one are independent. -/
theorem linearIndependent_slice {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    LinearIndependent ℝ ![((v, 0) : EuclideanSpace ℝ (Fin 2) × ℝ), (0, 1)] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hab
  have h2' : b = 0 := by simpa using h2
  refine ⟨?_, h2'⟩
  simp only [Prod.smul_fst, h2', zero_smul, add_zero] at h1
  exact (smul_eq_zero.1 h1).resolve_right hv

end Slice

section Drawn

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {M N : Mod C A} {U U' : C} {ψ : boundaryFields k M N U}
  {ψ' : boundaryFields k N M U'} (T : TwoPointDisc A M N U U' ψ ψ')

/-- Vectors with one image in the coordinates are equal. -/
theorem eq_of_rate_eq {x : T.sheet.carrier} {v w : TangentSpace (𝓡∂ 2) x}
    (h : T.rate v = T.rate w) : v = w := by
  refine sub_eq_zero.1 (T.eq_zero_of_rate ?_)
  exact (map_sub _ v w).trans (sub_eq_zero.2 h)

variable {c : ℝ → ℝ × ℝ} {σ : ℝ × ℝ → ℝ × ℝ}

theorem contMDiffOn_curve (hc : ContDiff ℝ ∞ c) (hm : MapsTo c (Icc 0 1) unitDisc) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun s => T.pt (c s)) (Icc 0 1) :=
  T.contMDiffOn_pt.comp hc.contMDiff.contMDiffOn hm

theorem contMDiffOn_square (hσ : ContDiff ℝ ∞ σ) (hm : MapsTo σ unitSquare unitDisc) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun q => T.pt (σ q)) unitSquare :=
  T.contMDiffOn_pt.comp hσ.contMDiff.contMDiffOn hm

/-- The velocity of a drawn curve is that of the curve of the plane. -/
theorem rate_curve (hc : ContDiff ℝ ∞ c) (hm : MapsTo c (Icc 0 1) unitDisc) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    T.rate (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => T.pt (c t)) (Icc 0 1) s 1) = deriv c s := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) s :=
    ((uniqueDiffOn_Icc zero_lt_one) s hs).uniqueMDiffWithinAt
  have h := mfderiv_comp_mfderivWithin s (T.coord_smooth.mdifferentiableAt (by simp))
    ((contMDiffOn_curve T hc hm s hs).mdifferentiableWithinAt (by simp)) hu
  rw [mfderivWithin_congr (f := c) (f₁ := T.coord ∘ fun t => T.pt (c t))
    (fun t ht => T.coord_pt (hm ht)) (T.coord_pt (hm hs)), mfderivWithin_eq_fderivWithin,
    (hc.differentiable (by simp) s).fderivWithin ((uniqueDiffOn_Icc zero_lt_one) s hs)] at h
  exact (DFunLike.congr_fun h (1 : ℝ)).symm.trans (fderiv_apply_one_eq_deriv (f := c) (x := s))

/-- The derivative of a drawn square is that of the square of the plane. -/
theorem rate_square (hσ : ContDiff ℝ ∞ σ) (hm : MapsTo σ unitSquare unitDisc) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) (v : ℝ × ℝ) :
    T.rate (show TangentSpace (𝓡∂ 2) (T.pt (σ q)) from squareDeriv (fun p => T.pt (σ p)) q v) =
      fderiv ℝ σ q v := by
  have hd : UniqueDiffWithinAt ℝ unitSquare q :=
    ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) q hq
  have h := mfderiv_comp_mfderivWithin q (T.coord_smooth.mdifferentiableAt (by simp))
    ((contMDiffOn_square T hσ hm q hq).mdifferentiableWithinAt (by simp)) hd.uniqueMDiffWithinAt
  rw [mfderivWithin_congr (f := σ) (f₁ := T.coord ∘ fun p => T.pt (σ p))
    (fun t ht => T.coord_pt (hm ht)) (T.coord_pt (hm hq)), mfderivWithin_eq_fderivWithin,
    (hσ.differentiable (by simp) q).fderivWithin hd] at h
  exact (DFunLike.congr_fun h v).symm

/-- A drawn square is positive where the square of the plane turns clockwise. -/
theorem isPositivePair_square (hσ : ContDiff ℝ ∞ σ) (hm : MapsTo σ unitSquare unitDisc)
    {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (h : (fderiv ℝ σ q (1, 0)).1 * (fderiv ℝ σ q (0, 1)).2 -
      (fderiv ℝ σ q (1, 0)).2 * (fderiv ℝ σ q (0, 1)).1 < 0) :
    IsPositivePair T.sheet.orientation (T.pt (σ q)) (squareDeriv (fun p => T.pt (σ p)) q (1, 0))
      (squareDeriv (fun p => T.pt (σ p)) q (0, 1)) := by
  refine (T.isPositivePair_iff _ _).2 ?_
  erw [rate_square T hσ hm hq, rate_square T hσ hm hq]
  exact h

/-- A drawn curve in the slice has a velocity there that is not zero. -/
theorem linearIndependent_drawn (hc : ContDiff ℝ ∞ c) (hm : MapsTo c (Icc 0 1) unitDisc) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (h : deriv c s ≠ 0) :
    LinearIndependent ℝ ![curveVelocity (fun t => (T.pt (c t), (0 : ℝ))) s,
      ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)] := by
  rw [curveVelocity_slice hs ((contMDiffOn_curve T hc hm s hs).mdifferentiableWithinAt (by simp))]
  refine linearIndependent_slice fun h0 => h ((rate_curve T hc hm hs).symm.trans ?_)
  exact (congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) T.coord (T.pt (c s))) h0).trans (map_zero _)

/-- The vertical framing of a drawn curve is continuous. -/
theorem framing_continuousOn_drawn (hc : ContDiff ℝ ∞ c) (hm : MapsTo c (Icc 0 1) unitDisc) :
    ContinuousOn (fun s => (⟨(T.pt (c s), (0 : ℝ)), ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)⟩ :
      TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (T.sheet.carrier × ℝ))) (Icc 0 1) :=
  (contMDiff_equivTangentBundleProd_symm (I := 𝓡∂ 2) (M := T.sheet.carrier)
    (I' := 𝓘(ℝ, ℝ)) (M' := ℝ) (n := ∞)).continuous.comp_continuousOn
    (((Bundle.contMDiff_zeroSection ℝ (fun x : T.sheet.carrier => TangentSpace (𝓡∂ 2) x)
      (F := EuclideanSpace ℝ (Fin 2)) (IB := 𝓡∂ 2) (n := ∞)).continuous.comp_continuousOn
        (contMDiffOn_curve T hc hm).continuousOn).prodMk
      (continuousOn_const (c := (⟨(0 : ℝ), (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ))))

end Drawn

section Net

theorem mapsTo_stroke (r : Fin 4) : MapsTo (stroke 1 r) (Icc 0 1) unitDisc := fun _ hs =>
  (stroke_mem ⟨by norm_num, le_rfl⟩ r hs).1

theorem mapsTo_squarePt (c : Fin 2) : MapsTo (squarePt c) unitSquare unitDisc := fun _ hq =>
  (lenSq_squarePt_lt c hq).le

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {M N : Mod C A} {U U' : C}
  {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
  (T : TwoPointDisc A M N U U' ψ ψ')

/-- **The network of a two-point disc.** -/
def discNet : Network T.sheet where
  graph := discGraph
  colouring := discColouring ![U, U', N.X, M.X] ψ.1 ψ'.1
  kind c := .boundaryField (T.bdryEquiv (![true, false] c))
  strand r s := (T.pt (stroke 1 r s), 0)
  framing _ _ := ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))
  plaque c q := T.pt (squarePt c q)
  dir_eq _ := rfl
  annular_eq _ := rfl
  strand_contMDiffOn r := (contMDiffOn_curve T (contDiff_stroke one_pos r) (mapsTo_stroke r)).prodMk
    contMDiffOn_const
  framing_continuousOn r := framing_continuousOn_drawn T (contDiff_stroke one_pos r)
    (mapsTo_stroke r)
  framing_independent r s hs := linearIndependent_drawn T (contDiff_stroke one_pos r)
    (mapsTo_stroke r) hs (deriv_stroke_ne_zero ⟨by norm_num, le_rfl⟩ r hs)
  plaque_contMDiffOn c := contMDiffOn_square T (contDiff_squarePt c) (mapsTo_squarePt c)
  plaque_interior c q hq := T.pt_mem_interior (lenSq_squarePt_lt c hq)
  plaque_positive c q hq := isPositivePair_square T (contDiff_squarePt c) (mapsTo_squarePt c) hq
    (by
      rw [fderiv_squarePt, fderiv_squarePt]
      norm_num)
  plaque_injective c c' q hq q' hq' h :=
    squarePt_injective hq hq' (T.injOn_pt (mapsTo_squarePt c hq) (mapsTo_squarePt c' hq') h)
  strand_injective r r' s hs s' hs' h :=
    stroke_injective ⟨by norm_num, le_rfl⟩ hs hs'
      (T.injOn_pt (mapsTo_stroke r hs) (mapsTo_stroke r' hs') (congrArg Prod.fst h))
  strand_plaque r c s hs q hq h := stroke_squarePt_legs ⟨by norm_num, le_rfl⟩ hs hq
    (T.injOn_pt (mapsTo_stroke r hs) (mapsTo_squarePt c hq) (congrArg Prod.fst h))
  legs_attached c top := by
    have key : ∀ (b : Fin 4 × Bool) (x : ℝ), x ∈ Icc (0 : ℝ) 1 → b ∈ discLegs c top →
        stroke 1 b.1 (level b.2) = squarePt c (x, level top) →
        IsAttachedAt (fun s => (T.pt (stroke 1 b.1 s), (0 : ℝ)))
          (fun _ => ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)))
          (fun q => T.pt (squarePt c q)) b.2 top x := by
      intro b x hxI hb hx
      have hq : (x, level top) ∈ unitSquare :=
        ⟨hxI, by cases top <;> simp [level], by cases top <;> simp [level]⟩
      have hs : level b.2 ∈ Icc (0 : ℝ) 1 := by cases b.2 <;> simp [level]
      obtain ⟨a, β, hβ, hv⟩ := exists_leg_velocity (L := 1) (by norm_num) hb
      refine ⟨congrArg (fun p => (T.pt p, (0 : ℝ))) hx, ⟨a, β, hβ, ?_⟩, rfl⟩
      rw [curveVelocity_slice hs ((contMDiffOn_curve T (contDiff_stroke one_pos b.1)
        (mapsTo_stroke b.1) _ hs).mdifferentiableWithinAt (by simp))]
      refine Prod.ext ?_ (smul_zero _)
      have hmove : ∀ {p p' : T.sheet.carrier}, p = p' → ∀ v : EuclideanSpace ℝ (Fin 2),
          T.rate (x := p) v = T.rate (x := p') v := fun h _ => by subst h; rfl
      have hsq : ∀ v, T.rate (x := T.pt (stroke 1 b.1 (level b.2)))
          (squareDeriv (fun q => T.pt (squarePt c q)) (x, level top) v) =
          (v.1 / 100, -(v.2 / 100)) := fun v =>
        (hmove (congrArg T.pt hx) _).trans
          ((rate_square T (contDiff_squarePt c) (mapsTo_squarePt c) hq v).trans
            (fderiv_squarePt c _ v))
      refine eq_of_rate_eq T (x := T.pt (stroke 1 b.1 (level b.2))) ?_
      refine (T.rate_smul _ _).trans ?_
      erw [rate_curve T (contDiff_stroke one_pos b.1) (mapsTo_stroke b.1) hs, hv]
      refine Eq.symm ((map_add _ _ _).trans (congrArg₂ (· + ·)
        ((T.rate_smul _ _).trans (congrArg _ ((hsq _).trans ?_)))
        ((T.rate_smul _ _).trans (congrArg _ ((hsq _).trans ?_))))) <;> norm_num
    obtain ⟨a0, a1, a2, a3⟩ := stroke_zero (L := 1) (by norm_num)
    obtain ⟨b0, b1, b2, b3⟩ := stroke_one (L := 1) (by norm_num)
    refine ⟨if top then [1 / 2] else [1 / 2, 3 / 4], ?_, ?_, ?_⟩
    · cases top <;> norm_num [List.sortedLT_iff_pairwise]
    · cases top <;> norm_num
    · have h2 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      have h3 : (3 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      rcases fin_two_eq c with rfl | rfl <;> cases top <;>
        simp only [discLegs, if_true, if_false, Bool.false_eq_true, Matrix.cons_val]
      · exact .cons (key (3, true) _ h2 (by simp [discLegs]) b3)
          (.cons (key (0, true) _ h3 (by simp [discLegs]) b0) .nil)
      · exact .cons (key (2, false) _ h2 (by simp [discLegs]) a2) .nil
      · exact .cons (key (2, true) _ h2 (by simp [discLegs]) b2)
          (.cons (key (1, true) _ h3 (by simp [discLegs]) b1) .nil)
      · exact .cons (key (3, false) _ h2 (by simp [discLegs]) a3) .nil

end Net

section Rules

section Collar

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {M N : Mod C A} {U U' : C} {ψ : boundaryFields k M N U}
  {ψ' : boundaryFields k N M U'} (T : TwoPointDisc A M N U U' ψ ψ')

/-- Every vector of the plane is the image of a tangent vector. -/
theorem rate_surjective (x : T.sheet.carrier) : Function.Surjective (T.rate (x := x)) := by
  intro w
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
  obtain ⟨u, hu, -⟩ := exists_isPositivePair T.sheet.orientation x (v := v) hv
  set a := T.rate u
  set b := T.rate (x := x) v
  have hD : a.1 * b.2 - a.2 * b.1 < 0 := T.coord_positive x u v hu
  set d := a.1 * b.2 - a.2 * b.1 with hd
  refine ⟨((w.1 * b.2 - w.2 * b.1) / d) • u +
    ((a.1 * w.2 - a.2 * w.1) / d) • (show TangentSpace (𝓡∂ 2) x from v), ?_⟩
  refine ((map_add _ _ _).trans (congrArg₂ (· + ·) (T.rate_smul _ u) (T.rate_smul _ _))).trans ?_
  refine Prod.ext ?_ ?_ <;>
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      field_simp [hD.ne]
      rw [hd]
      ring

theorem mfderiv_comp_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {x : T.sheet.carrier} (hf : ContDiffAt ℝ ∞ f (T.coord x))
    (v : TangentSpace (𝓡∂ 2) x) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (f ∘ T.coord) x v = fderiv ℝ f (T.coord x) (T.rate v) := by
  rw [mfderiv_comp x (hf.contMDiffAt.mdifferentiableAt (by simp))
    (T.coord_smooth.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  rfl

theorem isBoundaryDefining_depth : IsBoundaryDefining fun x => depth (T.coord x) where
  contMDiff := contDiff_depth.contMDiff.comp T.coord_smooth
  nonneg x := depth_nonneg (T.coord_mem x)
  eq_zero_iff x := (depth_eq_zero_iff (T.coord_mem x)).trans (T.mem_boundary_iff x).symm
  mfderiv_ne_zero x hx h := by
    have hp : lenSq (T.coord x) = 1 := (T.mem_boundary_iff x).1 hx
    obtain ⟨v, hv⟩ := rate_surjective T x (T.coord x)
    have h0 : fderiv ℝ depth (T.coord x) (T.coord x) = 0 := by
      have e := mfderiv_comp_coord T contDiff_depth.contDiffAt v
      rw [hv] at e
      rw [← e, show (depth ∘ T.coord) = fun y => depth (T.coord y) from rfl, h]
      rfl
    set p := T.coord x
    have hc : HasDerivAt (fun t : ℝ => depth (t • p)) 0 1 := by
      have hs : HasDerivAt (fun t : ℝ => t • p) p 1 := by
        simpa using (hasDerivAt_id (1 : ℝ)).smul_const p
      have hd : HasFDerivAt depth (fderiv ℝ depth p) ((fun t : ℝ => t • p) 1) := by
        rw [show (fun t : ℝ => t • p) 1 = p from one_smul ℝ p]
        exact ((contDiff_depth.differentiable (by simp)) p).hasFDerivAt
      simpa [h0, Function.comp_def] using hd.comp_hasDerivAt 1 hs
    have hev : (fun t : ℝ => depth (t • p)) =ᶠ[𝓝 1] fun t =>
        (1 - t ^ 2) / (1 - loopSq (sinSq p)) := by
      filter_upwards [lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)] with t ht
      have hl : lenSq (t • p) = t ^ 2 := by rw [lenSq_smul, hp, _root_.mul_one]
      rw [depth_of_le (by rw [hl]; nlinarith), hl, show sinSq (t • p) = sinSq p from ?_]
      simp only [sinSq, lenSq_smul, Prod.smul_snd, smul_eq_mul, mul_pow]
      exact mul_div_mul_left _ _ (by positivity)
    have hq : HasDerivAt (fun t : ℝ => (1 - t ^ 2) / (1 - loopSq (sinSq p)))
        (-2 / (1 - loopSq (sinSq p))) 1 := by
      refine (((hasDerivAt_pow 2 (1 : ℝ)).const_sub 1).div_const _).congr_deriv ?_
      norm_num
    have := hc.unique (hq.congr_of_eventuallyEq hev)
    have hpos := one_sub_loopSq_pos p
    rw [eq_comm, div_eq_zero_iff] at this
    rcases this with h | h <;> linarith

theorem lenSq_coord_pos {x : T.sheet.carrier} (hx : depth (T.coord x) ≤ 1) :
    0 < lenSq (T.coord x) :=
  lt_of_lt_of_le (by norm_num) (le_lenSq_of_depth hx)

/-- The projection is read by the coordinates. -/
theorem coord_pt_proj {x : T.sheet.carrier} (hx : 0 < lenSq (T.coord x)) :
    T.coord (T.pt (proj (T.coord x))) = proj (T.coord x) :=
  T.coord_pt (le_of_eq (lenSq_proj hx))

/-- The projection is smooth off the centre. -/
theorem contMDiffAt_ptProj {x : T.sheet.carrier} (hx : 0 < lenSq (T.coord x)) :
    ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (fun y => T.pt (proj (T.coord y))) x := by
  have hS : {y | 0 < lenSq (T.coord y)} ∈ 𝓝 x :=
    (contDiff_lenSq.continuous.comp T.coord_smooth.continuous).continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds hx)
  exact ((T.contMDiffOn_pt _ (le_of_eq (lenSq_proj hx))).comp x
    (((contDiffAt_proj hx).contMDiffAt.comp x
      T.coord_smooth.contMDiffAt).contMDiffWithinAt (s := {y | 0 < lenSq (T.coord y)}))
    fun y hy => (lenSq_proj hy).le).contMDiffAt hS

/-- **The collar of a two-point disc.** -/
theorem isCollar_disc :
    IsCollar (fun x => depth (T.coord x)) fun x => T.pt (proj (T.coord x)) := by
  refine ⟨isBoundaryDefining_depth T, fun x hx => ?_, fun x hx => ?_, fun x hx v h1 h2 => ?_,
    fun x hx => ⟨?_, depth_nonneg (T.coord_mem x), hx⟩, fun x hx y hy e => ?_, ?_⟩
  · exact contMDiffAt_ptProj T (lenSq_coord_pos T hx)
  · show T.pt (proj (T.coord x)) = x
    rw [proj_of_lenSq_eq_one ((T.mem_boundary_iff x).1 hx), T.pt_coord]
  · have hpos := lenSq_coord_pos T hx
    refine T.eq_zero_of_rate (eq_zero_of_fderiv (T.coord_mem x) hx
      ((mfderiv_comp_coord T contDiff_depth.contDiffAt v).symm.trans h1) ?_)
    have hev : (T.coord ∘ fun y => T.pt (proj (T.coord y))) =ᶠ[𝓝 x] proj ∘ T.coord := by
      filter_upwards [(contDiff_lenSq.continuous.comp
        T.coord_smooth.continuous).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hpos)] with y hy
      exact coord_pt_proj T hy
    have hπ : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (fun y => T.pt (proj (T.coord y))) x :=
      (contMDiffAt_ptProj T hpos).mdifferentiableAt (by simp)
    have e := mfderiv_comp_coord T (contDiffAt_proj hpos) v
    rw [← hev.mfderiv_eq, mfderiv_comp x (T.coord_smooth.mdifferentiableAt (by simp)) hπ] at e
    rw [← e]
    exact (congrArg (fun w => mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) T.coord _ w) h2).trans
      (ContinuousLinearMap.map_zero _)
  · refine (T.mem_boundary_iff _).2 ?_
    show lenSq (T.coord (T.pt (proj (T.coord x)))) = 1
    rw [coord_pt_proj T (lenSq_coord_pos T hx), lenSq_proj (lenSq_coord_pos T hx)]
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    refine T.coord_injective (bijOn_proj_depth.injOn ⟨T.coord_mem x, hx⟩ ⟨T.coord_mem y, hy⟩
      (Prod.ext ?_ e2))
    have := congrArg T.coord e1
    rwa [coord_pt_proj T (lenSq_coord_pos T hx), coord_pt_proj T (lenSq_coord_pos T hy)] at this
  · rintro ⟨y, t⟩ ⟨hy, ht⟩
    obtain ⟨p, hp, e⟩ := bijOn_proj_depth.surjOn
      (show (T.coord y, t) ∈ {e | lenSq e = 1} ×ˢ Icc (0 : ℝ) 1 from
        ⟨(T.mem_boundary_iff y).1 hy, ht⟩)
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    refine ⟨T.pt p, ?_, ?_⟩
    · show depth (T.coord (T.pt p)) ≤ 1
      rw [T.coord_pt hp.1]
      exact hp.2
    · refine Prod.ext ?_ ?_
      · show T.pt (proj (T.coord (T.pt p))) = y
        rw [T.coord_pt hp.1, e1, T.pt_coord]
      · show depth (T.coord (T.pt p)) = t
        rw [T.coord_pt hp.1, e2]

end Collar

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {M N : Mod C A} {U U' : C}
  {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}
  (T : TwoPointDisc A M N U U' ψ ψ')

theorem kind_discNet (c : Fin 2) :
    (discNet T).kind c = .boundaryField (T.bdryEquiv (![true, false] c)) := rfl

theorem kind_discNet_iff (c : Fin 2) (b : Bool) :
    (discNet T).kind c = .boundaryField (T.bdryEquiv b) ↔ c = if b then 0 else 1 := by
  rw [kind_discNet]
  constructor
  · intro h
    have := T.bdryEquiv.injective (CouponKind.boundaryField.inj h)
    rcases fin_two_eq c with rfl | rfl <;> cases b <;> simp at this ⊢
  · rintro rfl
    cases b <;> rfl

theorem endsAsModule_discNet (r : Fin 4) : (discNet T).EndsAsModule r ↔ 2 ≤ r := by
  constructor
  · rintro ⟨c, -, h⟩
    change (discLegs c false)[0]? = some (r, true) at h
    rcases fin_two_eq c with rfl | rfl <;> cases h <;> decide
  · intro hr
    refine ⟨(if r = 3 then 0 else 1 : Fin 2), Or.inr ⟨_, kind_discNet T _⟩, ?_⟩
    show (discLegs _ false)[0]? = some (r, true)
    rcases fin_four_eq r with rfl | rfl | rfl | rfl <;> first | rfl | simp at hr

theorem isBoundaryLeg_discNet (b : Bool) (r : Fin 4) :
    (discNet T).IsBoundaryLeg (T.bdryEquiv b) r ↔ r = if b then 0 else 1 := by
  constructor
  · rintro ⟨c, hc, h⟩
    change (discLegs c false)[1]? = some (r, true) at h
    obtain rfl := (kind_discNet_iff T c b).1 hc
    cases b <;> cases h <;> rfl
  · rintro rfl
    refine ⟨(if b then 0 else 1 : Fin 2), (kind_discNet_iff T _ b).2 rfl, ?_⟩
    show (discLegs _ false)[1]? = some (_, true)
    cases b <;> rfl

theorem not_isVertical_discNet (p : T.sheet.Bulk) (above : Bool) (r : Fin 4) :
    ¬ (discNet T).IsVertical p above r :=
  T.isEmpty_bulk.elim p

theorem isPlanar_discNet (r : Fin 4) : (discNet T).IsPlanar r :=
  fun p above => not_isVertical_discNet T p above r

/-- Every curve is an arc or a leg. -/
theorem endsAsModule_or_isBoundaryLeg (r : Fin 4) :
    (discNet T).EndsAsModule r ∨ ∃ b, (discNet T).IsBoundaryLeg b r := by
  rcases fin_four_eq r with rfl | rfl | rfl | rfl
  · exact Or.inr ⟨_, (isBoundaryLeg_discNet T true 0).2 rfl⟩
  · exact Or.inr ⟨_, (isBoundaryLeg_discNet T false 1).2 rfl⟩
  all_goals exact Or.inl ((endsAsModule_discNet T _).2 (by decide))

/-- **The network is assembled by the rules.** -/
theorem isAssembled_discNet : (discNet T).IsAssembled := by
  obtain ⟨hU, hM, hN, hψ⟩ := T.upper_field
  obtain ⟨hU', hN', hM', hψ'⟩ := T.lower_field
  refine ⟨fun c => ?_, fun b => T.isEmpty_bulk.elim b, fun b => T.isEmpty_bulk.elim b,
    fun b => ?_, fun c i r h => ?_, fun r e => ?_⟩
  · refine ⟨([![3, 2] c, ![0, 1] c] : List (Fin 4)), ([![2, 3] c] : List (Fin 4)), ⟨rfl, rfl⟩, ?_⟩
    rcases fin_two_eq c with rfl | rfl
    · refine ⟨?_, ?_, ?_⟩
      · show [M.X, U] = [(T.sheet.bdrySource (T.bdryEquiv true)).X,
          T.sheet.bdryColour (T.bdryEquiv true)]
        rw [hU, hM]
      · show [N.X] = [(T.sheet.bdryTarget (T.bdryEquiv true)).X]
        rw [hN]
      · exact hψ.symm
    · refine ⟨?_, ?_, ?_⟩
      · show [N.X, U'] = [(T.sheet.bdrySource (T.bdryEquiv false)).X,
          T.sheet.bdryColour (T.bdryEquiv false)]
        rw [hU', hN']
      · show [M.X] = [(T.sheet.bdryTarget (T.bdryEquiv false)).X]
        rw [hM']
      · exact hψ'.symm
  · obtain ⟨b, rfl⟩ := T.bdryEquiv.surjective b
    exact ⟨_, (kind_discNet_iff T _ b).2 rfl, fun c' hc' => (kind_discNet_iff T c' b).1 hc'⟩
  · change (discLegs c true)[i]? = some (r, false) at h
    rcases i with _ | i
    · have hk := kind_discNet T c
      unfold Network.HasTarget
      rw [hk]
      refine (endsAsModule_discNet T r).2 ?_
      rcases fin_two_eq c with rfl | rfl <;> cases h <;> decide
    · simp [discLegs] at h
  · refine (isFree_discGraph r e).trans ⟨fun h => ⟨h.2, Or.inr ?_⟩, ?_⟩
    · exact (endsAsModule_or_isBoundaryLeg T r).resolve_left fun h' =>
        absurd ((endsAsModule_discNet T r).1 h') (not_le.2 h.1)
    · rintro ⟨rfl, ⟨p, -⟩ | ⟨b, hb⟩⟩
      · exact T.isEmpty_bulk.elim p
      · obtain ⟨b, rfl⟩ := T.bdryEquiv.surjective b
        obtain rfl := (isBoundaryLeg_discNet T b r).1 hb
        cases b <;> exact ⟨by decide, rfl⟩

/-- **The network is placed in the region.** -/
theorem isPlacedIn_discNet (h : T.sheet.carrier → ℝ) : (discNet T).IsPlacedIn h := by
  refine ⟨fun r _ => ⟨fun _ _ => rfl, fun s hs => ?_⟩, fun _ _ _ _ _ => rfl,
    fun b r hr => ⟨?_, fun hn => ?_⟩, fun p => T.isEmpty_bulk.elim p,
    fun p => T.isEmpty_bulk.elim p, fun p => T.isEmpty_bulk.elim p,
    fun p => T.isEmpty_bulk.elim p⟩
  · exact T.pt_mem_interior ((stroke_mem ⟨by norm_num, le_rfl⟩ r (Ioc_subset_Icc_self hs)).2
      (Or.inr (Or.inl hs.1.ne')))
  · obtain ⟨b, rfl⟩ := T.bdryEquiv.surjective b
    obtain rfl := (isBoundaryLeg_discNet T b r).1 hr
    obtain ⟨a0, a1, -, -⟩ := stroke_zero (L := 1) (by norm_num)
    show (T.pt (stroke 1 _ 0), (0 : ℝ)) = _
    rw [← T.pt_coord (T.sheet.bdryPt (T.bdryEquiv b)), (T.bdry_pole b).1]
    cases b
    · rw [show (if false = true then (0 : Fin 4) else 1) = 1 from rfl, a1]
      norm_num [radiusSq, side]
    · rw [show (if true = true then (0 : Fin 4) else 1) = 0 from rfl, a0]
      norm_num [radiusSq, side]
  · obtain ⟨b, rfl⟩ := T.bdryEquiv.surjective b
    exact absurd (T.bdry_pole b).2 hn

/-- The points of the shadow. -/
theorem mem_shadow_discNet {x : T.sheet.carrier} :
    x ∈ (discNet T).shadow ↔ (∃ c, x ∈ (discNet T).plaque c '' unitSquare) ∨
      ∃ r, x ∈ (fun s => T.pt (stroke 1 r s)) '' Icc 0 1 := by
  simp only [Network.shadow, mem_union, mem_iUnion]
  exact or_congr Iff.rfl ⟨fun ⟨r, _, hr⟩ => ⟨r, hr⟩, fun ⟨r, hr⟩ => ⟨r, isPlanar_discNet T r, hr⟩⟩

theorem isOnBoundaryLine_plaque {c : Fin 2} {x : T.sheet.carrier}
    (hx : x ∈ (discNet T).plaque c '' unitSquare) : (discNet T).IsOnBoundaryLine x :=
  Or.inr ⟨c, Or.inr ⟨_, kind_discNet T c⟩, hx⟩

/-- The loop is covered by the boundary line. -/
theorem isOnBoundaryLine_of_depth {x : T.sheet.carrier} (hx : depth (T.coord x) = 1) :
    (discNet T).IsOnBoundaryLine x := by
  rcases exists_of_depth_eq_one hx with ⟨b, s, hs, e⟩ | ⟨c, q, hq, e⟩
  · refine Or.inl ⟨(if b then 2 else 3 : Fin 4), (endsAsModule_discNet T _).2
      (by cases b <;> decide), s, hs, ?_⟩
    show T.pt (stroke 1 _ s) = x
    rw [← T.pt_coord x, e]
    cases b <;> rfl
  · exact isOnBoundaryLine_plaque T ⟨q, hq, (congrArg T.pt e).trans (T.pt_coord x)⟩

/-- **The shadow is the boundary shifted inwards in the collar.** -/
theorem isShiftedBoundary_discNet :
    (discNet T).IsShiftedBoundary (fun x => depth (T.coord x))
      fun x => T.pt (proj (T.coord x)) := by
  refine ⟨fun x hx => isOnBoundaryLine_of_depth T hx, fun r hr s hs => ?_, fun c _ => ?_,
    fun b x hx => ?_, fun x hx => ?_⟩
  · show depth (T.coord (T.pt (stroke 1 r s))) = 1
    rw [T.coord_pt (mapsTo_stroke r hs)]
    have := (endsAsModule_discNet T r).1 hr
    rcases fin_four_eq r with rfl | rfl | rfl | rfl
    · simp at this
    · simp at this
    · exact stroke_arc true s
    · exact stroke_arc false s
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun q hq => ?_, fun y hy => ?_⟩
    · show (depth (T.coord (T.pt (squarePt c q))) = 1 ↔ _) ∧
        (depth (T.coord (T.pt (squarePt c q))) < 1 ↔ _)
      rw [T.coord_pt (mapsTo_squarePt c hq)]
      exact depth_squarePt c hq
    · cases (kind_discNet T c).symm.trans hy
  · obtain ⟨b, rfl⟩ := T.bdryEquiv.surjective b
    obtain ⟨hd, hπ⟩ := hx
    have hb : proj (T.coord x) = (0, if b then 1 else -1) := by
      have e := congrArg T.coord hπ
      rw [coord_pt_proj T (lenSq_coord_pos T hd), (T.bdry_pole b).1] at e
      rw [e]
      cases b <;> rfl
    rcases exists_of_proj (T.coord_mem x) hd hb with ⟨s, hs, e⟩ | ⟨q, hq, e⟩
    · refine Or.inl ⟨(if b then 0 else 1 : Fin 4), (isBoundaryLeg_discNet T b _).2 rfl, s, hs,
        ?_⟩
      show T.pt (stroke 1 _ s) = x
      rw [← T.pt_coord x, e]
      cases b <;> rfl
    · exact Or.inr ⟨_, (kind_discNet_iff T _ b).2 rfl, q, hq,
        (congrArg T.pt e).trans (T.pt_coord x)⟩
  · rcases (mem_shadow_discNet T).1 hx.1 with ⟨c, hc⟩ | ⟨r, hr⟩
    · exact Or.inl (isOnBoundaryLine_plaque T hc)
    · rcases endsAsModule_or_isBoundaryLeg T r with h | ⟨b, hb⟩
      · exact Or.inl (Or.inl ⟨r, h, hr⟩)
      · exact Or.inr ⟨b, r, hb, hr⟩

theorem depth_stroke_le (r : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    depth (stroke 1 r s) ≤ 1 := by
  rcases fin_four_eq r with rfl | rfl | rfl | rfl
  · exact (depth_legPt_lt_one ⟨by norm_num, le_rfl⟩ true hs).le
  · exact (depth_legPt_lt_one ⟨by norm_num, le_rfl⟩ false hs).le
  · exact (stroke_arc true s).le
  · exact (stroke_arc false s).le

/-- Inside the loop the shadow is the squares. -/
theorem mem_shadow_iff_of_lt {x : T.sheet.carrier} (hx : 1 < depth (T.coord x)) :
    x ∈ (discNet T).shadow ↔ T.coord x ∈ ⋃ c, squarePt c '' unitSquare := by
  rw [mem_shadow_discNet, mem_iUnion]
  constructor
  · rintro (⟨c, q, hq, rfl⟩ | ⟨r, s, hs, rfl⟩)
    · exact ⟨c, q, hq, (T.coord_pt (mapsTo_squarePt c hq)).symm⟩
    · rw [T.coord_pt (mapsTo_stroke r hs)] at hx
      exact absurd hx (depth_stroke_le r hs).not_gt
  · rintro ⟨c, q, hq, e⟩
    exact Or.inl ⟨c, q, hq, (congrArg T.pt e).trans (T.pt_coord x)⟩

/-- **The face inside is a plane.** -/
theorem hasDiscFaces_discNet :
    HasDiscFaces (fun x => depth (T.coord x)) (discNet T).shadow := by
  intro x hx hd
  set X' := {y | 1 < depth (T.coord y)} \ (discNet T).shadow
  set F := {q : ℝ × ℝ | 1 < depth q} \ ⋃ c, squarePt c '' unitSquare
  have hmem : ∀ q ∈ F, lenSq q ≤ 1 := fun q hq => by
    refine not_lt.1 fun h => not_le.2 hq.1 ((depth_le_one_iff q).2 ?_)
    linarith [loopSq_le (sinSq_mem q).2]
  have hx' : x ∈ X' := ⟨hd, hx⟩
  have heq : connectedComponentIn (discNet T).shadowᶜ x = connectedComponentIn X' x := by
    refine Subset.antisymm ?_ (connectedComponentIn_mono x fun y hy => hy.2)
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx) fun y hy => ⟨?_, connectedComponentIn_subset _ _ hy⟩
    by_contra hle
    obtain ⟨z, hz, hz1⟩ := isPreconnected_connectedComponentIn.intermediate_value hy
      (mem_connectedComponentIn hx)
      (contDiff_depth.continuous.comp T.coord_smooth.continuous).continuousOn
      (show (1 : ℝ) ∈ Icc (depth (T.coord y)) (depth (T.coord x)) from ⟨not_lt.1 hle, hd.le⟩)
    refine connectedComponentIn_subset _ _ hz ?_
    obtain ⟨r, -, hr⟩ | ⟨c, -, hc⟩ := isOnBoundaryLine_of_depth T hz1
    · exact (mem_shadow_discNet T).2 (Or.inr ⟨r, hr⟩)
    · exact (mem_shadow_discNet T).2 (Or.inl ⟨c, hc⟩)
  rw [heq]
  have hto : ∀ y ∈ X', T.coord y ∈ F := fun y hy =>
    ⟨hy.1, fun h => hy.2 ((mem_shadow_iff_of_lt T hy.1).2 h)⟩
  have hof : ∀ q ∈ F, T.pt q ∈ X' := fun q hq => by
    have e : T.coord (T.pt q) = q := T.coord_pt (hmem q hq)
    have h1 : 1 < depth (T.coord (T.pt q)) := by rw [e]; exact hq.1
    exact ⟨h1, fun h => hq.2 (e ▸ (mem_shadow_iff_of_lt T h1).1 h)⟩
  let e : X' ≃ₜ F :=
    { toFun := fun y => ⟨T.coord y, hto y y.2⟩
      invFun := fun q => ⟨T.pt q, hof q q.2⟩
      left_inv := fun y => Subtype.ext (T.pt_coord y)
      right_inv := fun q => Subtype.ext (T.coord_pt (hmem q q.2))
      continuous_toFun := (T.coord_smooth.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (T.contMDiffOn_pt.continuousOn.comp_continuous
        (f := fun q : F => (q : ℝ × ℝ)) continuous_subtype_val
        fun q => hmem q.1 q.2).subtype_mk _ }
  obtain ⟨e₁⟩ := Net.homeomorph_connectedComponentIn e hx'
  obtain ⟨e₂⟩ := planeFaces_inside (p := T.coord x) hd
    fun c h => (hto x hx').2 (mem_iUnion.2 ⟨c, h⟩)
  exact ⟨e₁.trans e₂⟩

/-- **The network of a two-point disc follows the prescription.** -/
theorem isFRS_discNet (D : Double T.sheet) : (discNet T).IsFRS D :=
  ⟨isAssembled_discNet T, isPlacedIn_discNet T D.height, _, _, isCollar_disc T,
    isShiftedBoundary_discNet T, hasDiscFaces_discNet T⟩

end Rules

end FurtherTheory.FRSCorrelator

end
