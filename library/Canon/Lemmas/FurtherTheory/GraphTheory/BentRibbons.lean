/-
The bent cylinder over a decorated surface with the ribbons over its marked points.
-/
import Canon.Bordism.Bend
import Canon.Lemmas.Bordism.ExtendedDuality
import Canon.Lemmas.CGP.Keychain.BentDiagram
import Canon.Lemmas.DGGPR.LawsHold.Support
import Canon.Lemmas.DGGPR.Operations.Cylinder

/-!
# Bent cylinders with ribbons

The cylinder over a decorated surface `S`, read as a bordism from the empty surface to `S ⊔ S̄` or
from `S̄ ⊔ S` to the empty surface, carries the vertical ribbons over the marked points.  Here `S̄`
has the opposite orientation and the opposite signs at the marked points.

## Main definitions and results

* `FurtherTheory.GraphTheory.opposite`: the surface `S̄`.
* `FurtherTheory.GraphTheory.Bent.inGraph`, `FurtherTheory.GraphTheory.Bent.outGraph`: the graphs.
* `FurtherTheory.GraphTheory.Bent.figure_inGraph`, `FurtherTheory.GraphTheory.Bent.figure_outGraph`:
  they consist of the vertical ribbons.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter DGGPR
open CGP.BentTube CGP.UnitBall
open CGP (tube tubeCentre cylinderPoint planeEuclid collarHeight_bottom)
open CGP.MarkDiscs (slope slope_pos line line_mem_tube straighten straighten_piece lineLin
  contDiffOn_straighten injOn_straighten preservesAt_straighten fderiv_straighten_comp bentArc
  hasDerivAt_bentArc contDiff_bentArc straighten_bentArc fderiv_straighten_velocity axis_mem
  endPos endCoord endHeight piece_of_end bentArc_of_end bentArc_level le_of_level
  endPos_mem_openSquare endPos_injective bentArc_injective)

noncomputable section

universe v u

namespace FurtherTheory.GraphTheory

variable {C : Type u}

/-! ### The opposite surface -/

/-- A marked point on the surface with the opposite orientation, with the opposite sign. -/
def flip {F : ClosedOrientedManifold 2} (p : MarkedPoint C F) : MarkedPoint C F.reverse where
  pt := p.pt
  positive := !p.positive
  vec := p.vec
  vec_ne_zero := p.vec_ne_zero
  colour := p.colour

/-- The decorated surface with the opposite orientation, the same Lagrangian subspace and the same
marked points with the opposite signs. -/
def opposite (S : DecoratedSurface C) : DecoratedSurface C where
  toExtendedSurface := BordismB.ExtendedTQFTB.opposite S.toExtendedSurface
  marks := flip '' S.marks
  finite_marks := S.finite_marks.image _
  injOn_pt := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
    rw [S.injOn_pt hp hq h]

namespace Bent

variable {S : DecoratedSurface C} {n : ℕ} (D : MarkTubes S n)

/-! ### The framed arcs -/

/-- The vector of the tube coordinates over the framing vector of the `i`-th vertical ribbon. -/
def dir (i : Fin n) : ℝ × ℝ × ℝ :=
  (0, (D.frame i).1 / slope n, -(D.frame i).2 / slope n)

/-- The framing of the `i`-th arc. -/
def framing (top : Bool) (i : Fin n) (s : ℝ) : ℝ × ℝ × ℝ :=
  fderiv ℝ (piece n top i) (1 - 2 * s, 0, 0) (dir D i)

/-- The framings are smooth. -/
theorem contDiff_framing (top : Bool) (i : Fin n) : ContDiff ℝ ∞ (framing D top i) := by
  have h := ((contDiff_piece n top i).fderiv_right (m := ∞) (by simp)).comp
    (show ContDiff ℝ ∞ fun s : ℝ => ((1 - 2 * s, 0, 0) : ℝ × ℝ × ℝ) by fun_prop)
  exact h.clm_apply contDiff_const

/-- The vector over a framing vector is not zero. -/
theorem dir_ne_zero (i : Fin n) : dir D i ≠ 0 := by
  intro h
  have hs := (slope_pos n).ne'
  simp [dir, hs] at h
  exact D.frame_ne_zero i (Prod.ext h.1 h.2)

/-- The framing of an arc is nowhere tangent to it. -/
theorem linearIndependent_framing (top : Bool) (i : Fin n) (s : ℝ) :
    LinearIndependent ℝ ![deriv (bentArc n top i) s, framing D top i s] := by
  rw [(hasDerivAt_bentArc top i s).deriv, LinearIndependent.pair_iff]
  intro a b hab
  rw [framing, ← map_smul, ← map_smul, ← map_add] at hab
  have hinj := injective_of_det3_pos _
    (det3_fderiv_piece_pos n top i (p := (1 - 2 * s, 0, 0)) (by norm_num))
  have h0 := hinj (hab.trans (map_zero _).symm)
  simp only [dir, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk_eq_zero, mul_zero,
    add_zero, zero_add] at h0
  obtain ⟨ha, hb1, hb2⟩ := h0
  refine ⟨by linarith, ?_⟩
  by_contra hb
  exact dir_ne_zero D i (by
    rw [dir, (mul_eq_zero.1 hb1).resolve_left hb, (mul_eq_zero.1 hb2).resolve_left hb]
    rfl)

/-- The straightened framing is the framing of the vertical ribbon. -/
theorem fderiv_straighten_framing (top : Bool) (i : Fin n) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    fderiv ℝ (straighten n top) (bentArc n top i s) (framing D top i s) =
      ((D.frame i).1, (D.frame i).2, 0) := by
  have := (slope_pos n).ne'
  rw [bentArc, framing, fderiv_straighten_comp top i (axis_mem hs)]
  simp [lineLin, dir]
  constructor <;> field_simp

/-- The framing vector in the square at an end of the `i`-th arc on the face `top`. -/
def endFrame (top e : Bool) (i : Fin n) : ℝ × ℝ :=
  (outward top * outward e * (dir D i).2.2, (dir D i).2.1 / n)

/-- The framing of an arc near one of its ends. -/
theorem framing_of_end (top e : Bool) (i : Fin n) {s : ℝ}
    (hs : 1 / 2 ≤ -outward e * (1 - 2 * s)) :
    framing D top i s = ((endFrame D top e i).1, (endFrame D top e i).2, 0) := by
  have hd : dir D i = (dir D i).2.1 • ((0, 1, 0) : ℝ × ℝ × ℝ) +
      (dir D i).2.2 • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
    simp [dir]
  rw [framing, fderiv_piece, hd, map_add (fderiv ℝ cubeTube _), map_smul, map_smul,
    fderiv_cubeTube_two, fderiv_cubeTube_three]
  cases e
  · have ht' : 1 / 2 ≤ 1 - 2 * s := by simpa [outward] using hs
    rw [bendSide_of_ge ht', bendCap_of_le_abs (ht'.trans (le_abs_self _))]
    cases top <;> simp [turnLin, shiftLin, endFrame, outward, dir, div_eq_inv_mul]
  · have ht' : 1 - 2 * s ≤ -1 / 2 := by
      simp [outward] at hs
      linarith
    rw [bendSide_of_le ht', bendCap_of_le_abs (by rw [le_abs]; right; linarith)]
    cases top <;> simp [turnLin, shiftLin, endFrame, outward, dir, div_eq_inv_mul]

/-- The framing vectors at the ends are not zero. -/
theorem endFrame_ne_zero (top e : Bool) (i : Fin n) : endFrame D top e i ≠ 0 := by
  intro h
  have h' := linearIndependent_framing D top i (level e)
  rw [framing_of_end D top e i (le_of_level e)] at h'
  refine h'.ne_zero 1 ?_
  simp [h]

/-! ### The ends of the arcs -/

/-- A point of a face over an end of an arc. -/
def endPoint (top : Bool) (x : Fin n × Bool) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool :=
  (endPos n top x.2 x.1, endFrame D top x.2 x.1, (D.mark x.1).colour,
    (strands n fun i => (D.mark i).positive).upward x top)

/-- The points of the face `face` for the arcs with their ends on the face `top`. -/
def boundary (top face : Bool) : Boundary C where
  pts := {a | face = top ∧ a ∈ range (endPoint D top)}
  finite := (finite_range _).subset fun _ h => h.2
  mem_openSquare := by
    rintro _ ⟨-, ⟨x, rfl⟩⟩
    exact endPos_mem_openSquare top x.2 x.1
  framing_ne_zero := by
    rintro _ ⟨-, ⟨x, rfl⟩⟩
    exact endFrame_ne_zero D top x.2 x.1
  position_injective := by
    rintro _ ⟨-, ⟨⟨i, e⟩, rfl⟩⟩ _ ⟨-, ⟨⟨j, e'⟩, rfl⟩⟩ h
    obtain ⟨rfl, rfl⟩ := endPos_injective h
    rfl

/-- The placed tube of a numbered point is not empty. -/
theorem nhd_nonempty (n : ℕ) (top : Bool) (i : Fin n) : (CGP.BentTube.nhd n top).Nonempty :=
  ⟨_, piece_mem_nhd n top i (axis_mem (s := 1 / 2) (by norm_num))⟩

/-! ### The drawing in the cylinder -/

/-- The straightened tubes lie in the vertical tubes. -/
theorem straighten_mem_nhd (top : Bool) {q : ℝ × ℝ × ℝ} (hq : q ∈ CGP.BentTube.nhd n top) :
    straighten n top q ∈ D.nhd := by
  obtain ⟨i, p, hp, rfl⟩ := exists_piece_of_mem_nhd hq
  rw [straighten_piece top i hp]
  refine ⟨⟨i, line_mem_tube i hp⟩, ?_⟩
  obtain ⟨h1, h2⟩ := abs_lt.1 hp.1
  show (1 - p.1) / 2 ∈ Ioo (0 : ℝ) 1
  constructor <;> linarith

/-- If there are bent tubes, then there are vertical ones. -/
theorem nhd_nonempty_of (top : Bool) (h : (CGP.BentTube.nhd n top).Nonempty) : D.nhd.Nonempty :=
  ⟨_, straighten_mem_nhd D top h.some_mem⟩

/-- The drawing of the bent tubes in the cylinder. -/
def chart (top : Bool) (h : (CGP.BentTube.nhd n top).Nonempty) :
    ℝ × ℝ × ℝ → (BordismB.cylinder S.surface).carrier :=
  D.chart (nhd_nonempty_of D top h) ∘ straighten n top

/-- Near every end the drawing is a product with a collar over the marked point: the map `j`
takes `S` into the surface `F` of the collar `c`, the marked point to `p`, and `c` is, over the
image of `j`, the collar of the corresponding end of the cylinder. -/
theorem isProductEnd {F : ClosedOrientedManifold 2}
    (c : EuclideanHalfSpace 1 × F.carrier → (BordismB.cylinder S.surface).carrier)
    (top : Bool) (x : Fin n × Bool) (j : S.surface.carrier → F.carrier)
    (hj : ContMDiff (𝓡 2) (𝓡 2) ∞ j) (p : MarkedPoint C F)
    (hcol : (D.mark x.1).colour = p.colour)
    (hpos : (strands n fun i => (D.mark i).positive).upward x top = p.positive)
    (hpt : j (D.mark x.1).pt = p.pt)
    (hvec : (mfderiv (𝓡 2) (𝓡 2) j (D.mark x.1).pt (D.mark x.1).vec : EuclideanSpace ℝ (Fin 2))
      = p.vec)
    (hc : ∀ u : ℝ, 0 ≤ u → ∀ y, c (Manifold.halfLineMk u, j y) =
      cylinderPoint S.surface (endHeight x.2 u) y) :
    IsProductEnd c (CGP.BentTube.nhd n top) (chart D top (nhd_nonempty n top x.1)) top
      (endPoint D top x) p := by
  obtain ⟨i, e⟩ := x
  have hw := CGP.BentTube.outward_mul_self
  have hn := (cast_pos_of_fin i).ne'
  set A : ℝ × ℝ → ℝ := fun q => n * q.2 - (i : ℕ) - 1 / 2 with hA
  set B : ℝ × ℝ → ℝ := fun q => outward top * outward e * (q.1 - 1 / 2) - 1 / 4 with hB
  have hAB : A (endPos n top e i) = 0 ∧ B (endPos n top e i) = 0 := by
    constructor
    · simp only [hA, endPos]
      field_simp
      ring
    · simp only [hB, endPos]
      cases top <;> cases e <;> norm_num [outward]
  have hcc : endCoord top e i (endPos n top e i) = tubeCentre n i := by
    refine Prod.ext ?_ ?_
    · show (tubeCentre n i).1 + slope n * A (endPos n top e i) = _
      rw [hAB.1, mul_zero, add_zero]
    · show (tubeCentre n i).2 - slope n * B (endPos n top e i) = _
      rw [hAB.2, mul_zero, sub_zero]
  have hP : ∀ u ∈ Ioo (0 : ℝ) (1 / 2), 0 < collarProfile u ∧ collarProfile u ≤ 1 / 4 := by
    intro u hu
    unfold collarProfile
    refine ⟨div_pos hu.1 (by linarith [hu.1]), ?_⟩
    rw [div_le_iff₀ (by linarith [hu.1])]
    linarith [hu.2]
  refine ⟨hcol, hpos, fun q => j (D.coord i (endCoord top e i q)),
    fun u => 1 / 2 + outward top * ((1 - 2 * collarProfile u) ^ 2 / 2),
    {q | A q ^ 2 + B q ^ 2 < (1 / 8) ^ 2}, 1 / 2, isOpen_lt (by fun_prop) continuous_const, ?_,
    by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show A (endPos n top e i) ^ 2 + B (endPos n top e i) ^ 2 < (1 / 8) ^ 2
    rw [hAB.1, hAB.2]
    norm_num
  · have hc : ContinuousOn collarProfile (Ioo 0 (1 / 2)) :=
      collarHeight_bottom.1.mono (Ioo_subset_Ioo le_rfl (by norm_num))
    exact continuousOn_const.add
      (continuousOn_const.mul
        (((continuousOn_const.sub (continuousOn_const.mul hc)).pow 2).div_const 2))
  · intro u hu
    obtain ⟨h1, h2⟩ := hP u hu
    cases top <;> simp [outward] <;> constructor <;> nlinarith
  · have h0 : Tendsto collarProfile (𝓝[>] 0) (𝓝 0) := by
      simpa [level] using collarHeight_bottom.2.2
    have h := ((((h0.const_mul 2).const_sub 1).pow 2).div_const 2).const_mul (outward top)
      |>.const_add (1 / 2)
    convert h using 2
    cases top <;> norm_num [outward, level]
  · show j (D.coord i (endCoord top e i (endPos n top e i))) = p.pt
    rw [hcc, D.coord_centre, hpt]
  · set L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
      ((slope n * n) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((-(slope n * (outward top * outward e))) • ContinuousLinearMap.fst ℝ ℝ ℝ) with hL
    have hcoord : HasFDerivAt (endCoord top e i) L (endPos n top e i) := by
      have h : endCoord top e i = fun q => L q +
          (((tubeCentre n i).1 - slope n * ((i : ℕ) + 1 / 2),
            (tubeCentre n i).2 + slope n * (outward top * outward e * (1 / 2) + 1 / 4)) :
          ℝ × ℝ) := by
        funext q
        refine Prod.ext ?_ ?_ <;> simp [endCoord, hL] <;> ring
      rw [h]
      exact L.hasFDerivAt.add_const _
    have hLf : L (endFrame D top e i) = D.frame i := by
      have := (slope_pos n).ne'
      refine Prod.ext ?_ ?_
      · simp [hL, endFrame, dir]
        field_simp
      · simp [hL, endFrame, dir]
        cases top <;> cases e <;> simp [outward] <;> field_simp
    have key : ∀ q₀ : ℝ × ℝ, endCoord top e i (endPos n top e i) = q₀ →
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => j (D.coord i (endCoord top e i q)))
          (endPos n top e i) (endFrame D top e i) =
        mfderiv (𝓡 2) (𝓡 2) j (D.coord i q₀)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (D.coord i) q₀ (D.frame i)) := by
      rintro q₀ rfl
      have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (D.coord i)
          (endCoord top e i (endPos n top e i)) :=
        (D.contMDiff_coord i).mdifferentiableAt (by simp)
      have h2 : MDifferentiableAt (𝓡 2) (𝓡 2) j
          (D.coord i (endCoord top e i (endPos n top e i))) :=
        hj.mdifferentiableAt (by simp)
      have h3 := mfderiv_comp (endPos n top e i) (g := j ∘ D.coord i)
        (h2.comp (endCoord top e i (endPos n top e i)) h1)
        hcoord.differentiableAt.mdifferentiableAt
      have h4 := mfderiv_comp (endCoord top e i (endPos n top e i)) h2 h1
      have h5 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (endCoord top e i) (endPos n top e i)
          (endFrame D top e i) = D.frame i := by
        rw [mfderiv_eq_fderiv, hcoord.fderiv]
        exact hLf
      refine (congrArg (fun L => L (endFrame D top e i)) h3).trans ?_
      refine (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (j ∘ D.coord i)
        (endCoord top e i (endPos n top e i))) h5).trans ?_
      exact congrArg (fun L => L (D.frame i)) h4
    have key2 : ∀ y : S.surface.carrier, y = (D.mark i).pt → ∀ v : TangentSpace (𝓡 2) y,
        (v : EuclideanSpace ℝ (Fin 2)) = (D.mark i).vec →
        (mfderiv (𝓡 2) (𝓡 2) j y v : EuclideanSpace ℝ (Fin 2)) = p.vec := by
      rintro y rfl v rfl
      exact hvec
    refine (key (tubeCentre n i) hcc).trans ?_
    exact key2 _ (D.coord_centre i) _ (D.mfderiv_coord_frame i)
  · intro q hq u hu
    obtain ⟨h1, h2⟩ := hP u hu
    set t : ℝ := -outward e * (1 - 2 * collarProfile u) with ht
    have ht' : 1 / 2 ≤ -outward e * t := by
      rw [ht, ← mul_assoc, neg_mul_neg, hw, one_mul]
      linarith
    have hdom : ((t, A q, B q) : ℝ × ℝ × ℝ) ∈ tubeDomain := by
      refine ⟨?_, hq⟩
      show |t| < 1
      rw [ht, abs_lt]
      cases e <;> simp [outward] <;> constructor <;> linarith
    have hp : piece n top i (t, A q, B q) =
        (q.1, q.2, 1 / 2 + outward top * ((1 - 2 * collarProfile u) ^ 2 / 2)) := by
      rw [piece_of_end top e i ht']
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · simp only [hB]
        cases top <;> cases e <;> simp [outward]
      · simp only [hA]
        field_simp
        ring
      · show 1 / 2 + outward top * (t ^ 2 / 2) = _
        rw [ht, mul_pow, neg_sq, pow_two (outward e), hw, one_mul]
    rw [← hp]
    refine ⟨piece_mem_nhd n top i hdom, ?_⟩
    rw [hc u hu.1.le, chart, Function.comp_apply, straighten_piece top i hdom]
    have hline : line n i (t, A q, B q) =
        ((endCoord top e i q).1, (endCoord top e i q).2, endHeight e u) := by
      refine Prod.ext rfl (Prod.ext rfl ?_)
      show (1 - t) / 2 = endHeight e u
      rw [ht]
      cases e
      · simp [endHeight, outward]
      · simp [endHeight, outward]
        ring
    have htube : endCoord top e i q ∈ tube n i := line_mem_tube i hdom
    rw [hline, D.chart_of_mem _ (p := ((endCoord top e i q).1, (endCoord top e i q).2,
      endHeight e u)) htube]

/-- The first summand of a disjoint union of surfaces is included with the identity as
differential. -/
theorem mfderiv_inl (F F' : ClosedOrientedManifold 2) (x : F.carrier) (v : TangentSpace (𝓡 2) x) :
    (mfderiv (𝓡 2) (𝓡 2) (Sum.inl : F.carrier → (F.sum F').carrier) x v :
      EuclideanSpace ℝ (Fin 2)) = v :=
  (DFunLike.congr_fun (Manifold.mfderiv_inl_comp (I := 𝓡 2) (I₂ := 𝓡 2) (M := F.carrier)
    (M' := F'.carrier) id x) v).trans (DFunLike.congr_fun (mfderiv_id (I := 𝓡 2) (x := x)) v)

/-- The second summand of a disjoint union of surfaces is included with the identity as
differential. -/
theorem mfderiv_inr (F F' : ClosedOrientedManifold 2) (x : F'.carrier) (v : TangentSpace (𝓡 2) x) :
    (mfderiv (𝓡 2) (𝓡 2) (Sum.inr : F'.carrier → (F.sum F').carrier) x v :
      EuclideanSpace ℝ (Fin 2)) = v :=
  (DFunLike.congr_fun (Manifold.mfderiv_inr_comp (I := 𝓡 2) (I₂ := 𝓡 2) (M := F.carrier)
    (M' := F'.carrier) id x) v).trans (DFunLike.congr_fun (mfderiv_id (I := 𝓡 2) (x := x)) v)

/-- The ends of the bent ribbons on the top face are products with the collars of `S ⊔ S̄`. -/
theorem isProductEnd_in (i : Fin n) :
    IsProductEnd (BordismB.cylinder S.surface).bendIn.outCollar (CGP.BentTube.nhd n true)
      (chart D true (nhd_nonempty n true i)) true (endPoint D true (i, true))
      ((D.mark i).inl (S' := S.surface.reverse)) ∧
    IsProductEnd (BordismB.cylinder S.surface).bendIn.outCollar (CGP.BentTube.nhd n true)
      (chart D true (nhd_nonempty n true i)) true (endPoint D true (i, false))
      ((flip (D.mark i)).inr (S := S.surface)) := by
  refine ⟨isProductEnd D (F := S.surface.sum S.surface.reverse) _ true (i, true) Sum.inl
      ContMDiff.inl _ rfl ?_ rfl (mfderiv_inl _ _ _ _)
      fun u hu y => CGP.cylinder_outCollar_eq S.surface hu y,
    isProductEnd D (F := S.surface.sum S.surface.reverse) _ true (i, false) Sum.inr
      ContMDiff.inr _ rfl ?_ rfl (mfderiv_inr _ _ _ _)
      fun u hu y => CGP.cylinder_inCollar_eq S.surface hu y⟩
  · show _ = (D.mark i).positive
    simp only [RibbonGraphB.upward, strands]
    cases (D.mark i).positive <;> rfl
  · show _ = !(D.mark i).positive
    simp only [RibbonGraphB.upward, strands]
    cases (D.mark i).positive <;> rfl

/-- The ends of the bent ribbons on the bottom face are products with the collars of `S̄ ⊔ S`. -/
theorem isProductEnd_out (i : Fin n) :
    IsProductEnd (BordismB.cylinder S.surface).bendOut.inCollar (CGP.BentTube.nhd n false)
      (chart D false (nhd_nonempty n false i)) false (endPoint D false (i, true))
      ((flip (D.mark i)).inl (S' := S.surface)) ∧
    IsProductEnd (BordismB.cylinder S.surface).bendOut.inCollar (CGP.BentTube.nhd n false)
      (chart D false (nhd_nonempty n false i)) false (endPoint D false (i, false))
      ((D.mark i).inr (S := S.surface.reverse)) := by
  refine ⟨isProductEnd D (F := S.surface.reverse.sum S.surface) _ false (i, true) Sum.inl
      ContMDiff.inl _ rfl ?_ rfl (mfderiv_inl _ _ _ _)
      fun u hu y => CGP.cylinder_outCollar_eq S.surface hu y,
    isProductEnd D (F := S.surface.reverse.sum S.surface) _ false (i, false) Sum.inr
      ContMDiff.inr _ rfl ?_ rfl (mfderiv_inr _ _ _ _)
      fun u hu y => CGP.cylinder_inCollar_eq S.surface hu y⟩
  · show _ = !(D.mark i).positive
    simp only [RibbonGraphB.upward, strands]
    cases (D.mark i).positive <;> rfl
  · show _ = (D.mark i).positive
    simp only [RibbonGraphB.upward, strands]
    cases (D.mark i).positive <;> rfl

/-! ### The diagram of the arcs -/

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The ribbon diagram along the axes of the bent tubes on the face `top`. -/
def diagram (top : Bool) : Diagram (boundary D top false) (boundary D top true) where
  graph := strands n fun i => (D.mark i).positive
  colouring := { ribbon := fun i : Fin n => (D.mark i).colour, coupon := fun c => c.elim0 }
  strand := bentArc n top
  framing := framing D top
  plaque := fun c => c.elim0
  boundary_covered := by
    intro face a ha
    obtain ⟨rfl, ⟨x, rfl⟩⟩ : face = top ∧ a ∈ range (endPoint D top) := by
      cases face <;> exact ha
    exact ⟨x, strands_isFree _ _ _, bentArc_level _ x.2 x.1⟩
  plaque_upward := fun c => c.elim0
  strand_contDiff := contDiff_bentArc top
  framing_contDiff := contDiff_framing D top
  plaque_contDiff := fun c => c.elim0
  framing_independent := fun i s _ => linearIndependent_framing D top i s
  plaque_immersion := fun c => c.elim0
  annular_periodic := fun _ h => by cases h
  strand_injective := by
    intro i j s s' hs hs' h
    obtain ⟨h1, h2⟩ := bentArc_injective hs hs' h
    exact ⟨h1, Or.inl h2⟩
  plaque_injective := fun c => c.elim0
  strand_plaque := fun _ c => c.elim0
  legs_attached := fun c => c.elim0
  strand_mem_openCube := by
    intro i s hs hfree
    have h0 : s ≠ 0 := by simpa [level] using hfree false (strands_isFree _ _ _)
    have h1 : s ≠ 1 := by simpa [level] using hfree true (strands_isFree _ _ _)
    exact piece_mem_openCube n top i
      (axis_mem ⟨lt_of_le_of_ne hs.1 (Ne.symm h0), lt_of_le_of_ne hs.2 h1⟩)
  plaque_mem_openCube := fun c => c.elim0
  free_end := by
    rintro ⟨(i : Fin n), e⟩ -
    refine ⟨top, endPoint D top (i, e), ?_, rfl, rfl, bentArc_level top e i,
      framing_of_end D top e i (le_of_level e), ?_⟩
    · cases top <;> exact ⟨rfl, mem_range_self _⟩
    · have hnear : ∀ᶠ s in 𝓝[Icc 0 1] (level e), 1 / 2 ≤ -outward e * (1 - 2 * s) := by
        refine nhdsWithin_le_nhds ?_
        cases e
        · filter_upwards [Iio_mem_nhds (show level false < 1 / 4 by norm_num [level])] with s hs
          simp [outward]
          linarith [show s < 1 / 4 from hs]
        · filter_upwards [Ioi_mem_nhds (show 3 / 4 < level true by norm_num [level])] with s hs
          simp [outward]
          linarith [show 3 / 4 < s from hs]
      filter_upwards [hnear] with s hs
      have h := bentArc_of_end top e i hs
      exact ⟨congrArg Prod.fst h, congrArg (fun p => p.2.1) h,
        (framing_of_end D top e i hs).trans (framing_of_end D top e i (le_of_level e)).symm⟩

/-- The part of the drawing in the open cube consists of the arcs without their ends. -/
theorem mem_support_diagram_inter_openCube {top : Bool} {p : ℝ × ℝ × ℝ} :
    p ∈ (diagram D top).support ∩ openCube ↔
      ∃ i, ∃ s ∈ Ioo (0 : ℝ) 1, p = bentArc n top i s := by
  constructor
  · rintro ⟨hp | hp, hc⟩
    · obtain ⟨_, ⟨(i : Fin n), rfl⟩, s, hs, rfl⟩ := hp
      have hne : ∀ e : Bool, s ≠ level e := by
        rintro e rfl
        change bentArc n top i (level e) ∈ openCube at hc
        rw [bentArc_level] at hc
        cases top <;> simp [openCube, level] at hc
      exact ⟨i, s, ⟨lt_of_le_of_ne hs.1 (Ne.symm (hne false)), lt_of_le_of_ne hs.2 (hne true)⟩, rfl⟩
    · obtain ⟨_, ⟨c, rfl⟩, -⟩ := hp
      exact c.elim0
  · rintro ⟨i, s, hs, rfl⟩
    exact ⟨Or.inl (mem_iUnion.2 ⟨i, s, Ioo_subset_Icc_self hs, rfl⟩),
      piece_mem_openCube n top i (axis_mem hs)⟩

/-- The drawing of the bent tubes is smooth. -/
theorem contMDiffOn_chart (top : Bool) (h : (CGP.BentTube.nhd n top).Nonempty) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (chart D top h) (CGP.BentTube.nhd n top) :=
  (D.graph.contMDiffOn_chart _).comp (contDiffOn_straighten top).contMDiffOn
    fun _ hq => straighten_mem_nhd D top hq

/-- The drawing of the bent tubes is injective. -/
theorem injOn_chart (top : Bool) (h : (CGP.BentTube.nhd n top).Nonempty) :
    InjOn (chart D top h) (CGP.BentTube.nhd n top) :=
  (D.graph.injOn_chart _).comp (injOn_straighten top) fun _ hq => straighten_mem_nhd D top hq

/-- The map `straighten` is differentiable on the bent tubes. -/
theorem differentiableAt_straighten {top : Bool} {q : ℝ × ℝ × ℝ}
    (hq : q ∈ CGP.BentTube.nhd n top) : DifferentiableAt ℝ (straighten n top) q :=
  ((contDiffOn_straighten top).contDiffAt
    ((CGP.BentTube.isOpen_nhd n top).mem_nhds hq)).differentiableAt (by simp)

/-- The drawing of the bent tubes preserves orientation. -/
theorem preservesAt_chart (top : Bool) (h : (CGP.BentTube.nhd n top).Nonempty) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ CGP.BentTube.nhd n top) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (BordismB.cylinder S.surface).orientation (chart D top h) q :=
  Manifold.Orientation.PreservesAt.comp
    (D.graph.preservesAt_chart (nhd_nonempty_of D top h) _ (straighten_mem_nhd D top hq))
    (preservesAt_straighten top hq)
    ((D.contMDiffAt_chart _ (straighten_mem_nhd D top hq)).mdifferentiableAt (by simp))
    (differentiableAt_straighten hq).mdifferentiableAt

/-- The part of the drawing in the open cube lies in the placed tubes. -/
theorem support_diagram_subset (top : Bool) :
    (diagram D top).support ∩ openCube ⊆ CGP.BentTube.nhd n top := by
  intro p hp
  obtain ⟨i, s, hs, rfl⟩ := (mem_support_diagram_inter_openCube D).1 hp
  exact piece_mem_nhd n top i (axis_mem hs)

/-! ### The graphs in the bent cylinders -/

/-- The ribbons in the cylinder from the empty surface to `S ⊔ S̄`. -/
def inGraph : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
    (S' := S.sum (opposite S)) (BordismB.cylinder S.surface).bendIn where
  bottom := boundary D true false
  top := boundary D true true
  diagram := diagram D true
  nhd := CGP.BentTube.nhd n true
  chart := chart D true
  isOpen_nhd := CGP.BentTube.isOpen_nhd _ true
  support_subset_nhd := support_diagram_subset D true
  contMDiffOn_chart := contMDiffOn_chart D true
  injOn_chart := injOn_chart D true
  preservesAt_chart h _ hp := preservesAt_chart D true h hp
  bottom_end a ha := Bool.noConfusion ha.1
  marks_bottom p hp := (Set.notMem_empty p hp).elim
  top_end := by
    rintro _ ⟨-, ⟨⟨i, e⟩, rfl⟩⟩
    cases e
    · exact ⟨_, Or.inr ⟨_, ⟨_, D.mark_mem i, rfl⟩, rfl⟩, _, (isProductEnd_in D i).2⟩
    · exact ⟨_, Or.inl ⟨_, D.mark_mem i, rfl⟩, _, (isProductEnd_in D i).1⟩
  marks_top := by
    rintro _ (⟨p, hp, rfl⟩ | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
    · obtain ⟨i, rfl⟩ := D.exists_mark p hp
      exact ⟨_, ⟨rfl, mem_range_self (i, true)⟩, _, (isProductEnd_in D i).1⟩
    · obtain ⟨i, rfl⟩ := D.exists_mark p hp
      exact ⟨_, ⟨rfl, mem_range_self (i, false)⟩, _, (isProductEnd_in D i).2⟩

/-- The ribbons in the cylinder from `S̄ ⊔ S` to the empty surface. -/
def outGraph : CobordismGraph (S := (opposite S).sum S)
    (S' := (DecoratedSurface.empty : DecoratedSurface C))
    (BordismB.cylinder S.surface).bendOut where
  bottom := boundary D false false
  top := boundary D false true
  diagram := diagram D false
  nhd := CGP.BentTube.nhd n false
  chart := chart D false
  isOpen_nhd := CGP.BentTube.isOpen_nhd _ false
  support_subset_nhd := support_diagram_subset D false
  contMDiffOn_chart := contMDiffOn_chart D false
  injOn_chart := injOn_chart D false
  preservesAt_chart h _ hp := preservesAt_chart D false h hp
  bottom_end := by
    rintro _ ⟨-, ⟨⟨i, e⟩, rfl⟩⟩
    cases e
    · exact ⟨_, Or.inr ⟨_, D.mark_mem i, rfl⟩, _, (isProductEnd_out D i).2⟩
    · exact ⟨_, Or.inl ⟨_, ⟨_, D.mark_mem i, rfl⟩, rfl⟩, _, (isProductEnd_out D i).1⟩
  marks_bottom := by
    rintro _ (⟨_, ⟨p, hp, rfl⟩, rfl⟩ | ⟨p, hp, rfl⟩)
    · obtain ⟨i, rfl⟩ := D.exists_mark p hp
      exact ⟨_, ⟨rfl, mem_range_self (i, true)⟩, _, (isProductEnd_out D i).1⟩
    · obtain ⟨i, rfl⟩ := D.exists_mark p hp
      exact ⟨_, ⟨rfl, mem_range_self (i, false)⟩, _, (isProductEnd_out D i).2⟩
  top_end a ha := Bool.noConfusion ha.1
  marks_top p hp := (Set.notMem_empty p hp).elim

/-! ### The figures -/

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The drawing takes the points of the bent ribbons where the vertical drawing takes the points
of the vertical ones. -/
theorem pushPoint_chart (top : Bool) (h : (CGP.BentTube.nhd n top).Nonempty) (i : Fin n) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (a b c : ℝ) (X : C) :
    pushPoint (chart D top h) (bentArc n top i s, a • deriv (bentArc n top i) s,
        b • framing D top i s + c • deriv (bentArc n top i) s, X) =
      pushPoint (D.chart (nhd_nonempty_of D top h)) (D.points.curve i s,
        a • D.points.velocity i s, b • D.points.normal i s + c • D.points.velocity i s, X) := by
  have hq : bentArc n top i s ∈ CGP.BentTube.nhd n top := piece_mem_nhd n top i (axis_mem hs)
  have hst : straighten n top (bentArc n top i s) = D.points.curve i s :=
    straighten_bentArc top i hs
  have hvel : D.points.velocity i s = (0, 0, 1) := by
    simp [MovingPoints.velocity, MarkTubes.points]
  have h3 := mfderiv_comp (bentArc n top i s)
    ((D.contMDiffAt_chart (nhd_nonempty_of D top h)
      (straighten_mem_nhd D top hq)).mdifferentiableAt (by simp))
    (differentiableAt_straighten hq).mdifferentiableAt
  have key : ∀ q₀ : ℝ × ℝ × ℝ, straighten n top (bentArc n top i s) = q₀ → ∀ v w : ℝ × ℝ × ℝ,
      fderiv ℝ (straighten n top) (bentArc n top i s) v = w →
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (chart D top h) (bentArc n top i s) v :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (D.chart (nhd_nonempty_of D top h)) q₀ w := by
    rintro q₀ rfl v w rfl
    refine (congrArg (fun L => L v) h3).trans ?_
    rw [mfderiv_eq_fderiv]
    rfl
  refine figurePoint_ext (congrArg (D.chart _) hst) (key _ hst _ _ ?_) (key _ hst _ _ ?_) _
  · rw [map_smul, fderiv_straighten_velocity top i hs, hvel]
  · rw [map_add, map_smul, map_smul, fderiv_straighten_velocity top i hs,
      fderiv_straighten_framing D top i hs, hvel]
    rfl

/-- The figure of the bent ribbons in the cylinder is that of the vertical ribbons. -/
theorem iSup_image_diagram (top : Bool) :
    (⨆ h, Figure.image (𝓡∂ (2 + 1)) (chart D top h)
      ({z ∈ (diagram D top).figure.1 | z.1 ∈ openCube}, (diagram D top).figure.2) :
        BordismFigure C (BordismB.cylinder S.surface).carrier) =
      verticalFigure S (cylinderPoint S.surface) := by
  rw [← D.figure_graph]
  refine Prod.ext (Set.ext fun z => ?_) ?_
  · rw [D.graph.mem_figure_fst_iff]
    simp only [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion, Figure.image, mem_image, mem_ofPred_eq,
      and_assoc]
    constructor
    · rintro ⟨h, _, ⟨(i : Fin n), s, hs, a, ha, b, hb, c, rfl⟩, hc, rfl⟩
      obtain ⟨j, s', hs', e⟩ := (mem_support_diagram_inter_openCube D).1
        (show bentArc n top i s ∈ (diagram D top).support ∩ openCube from
          ⟨Or.inl (mem_iUnion.2 ⟨i, s, hs, rfl⟩), hc⟩)
      obtain ⟨rfl, rfl⟩ := bentArc_injective hs (Ioo_subset_Icc_self hs') e
      refine ⟨nhd_nonempty_of D top h, _, D.points.figure_diagram.ge.1
        ⟨i, s, hs, a, ha, b, hb, c, rfl⟩, ⟨CGP.tubeCentre_mem_openSquare n i, hs'⟩, ?_⟩
      exact (pushPoint_chart D top h i hs' _ b c _).symm
    · rintro ⟨h, w, hw, hc, rfl⟩
      obtain ⟨i, s, hs, a, ha, b, hb, c, rfl⟩ := D.points.figure_diagram.le.1 hw
      refine ⟨nhd_nonempty n top i, _, ⟨i, s, hs, a, ha, b, hb, c, rfl⟩,
        piece_mem_openCube n top i (axis_mem hc.2), ?_⟩
      exact pushPoint_chart D top _ i hc.2 _ b c _
  · have h1 : D.graph.figure.2 = ∅ := congrArg Prod.snd D.figure_graph
    rw [h1]
    simp only [Prod.snd_iSup, iSup_eq_iUnion, Figure.image, iUnion_eq_empty]
    exact fun h => eq_empty_of_forall_notMem fun _ ⟨_, ⟨k, _⟩, _⟩ => k.elim0

/-- The ribbons from the empty surface to `S ⊔ S̄` are the vertical ones. -/
theorem figure_inGraph : (inGraph D).figure = verticalFigure S (cylinderPoint S.surface) :=
  iSup_image_diagram D true

/-- The ribbons from `S̄ ⊔ S` to the empty surface are the vertical ones. -/
theorem figure_outGraph : (outGraph D).figure = verticalFigure S (cylinderPoint S.surface) :=
  iSup_image_diagram D false

/-- The points of the ribbons from the empty surface to `S ⊔ S̄` are those of the vertical ones. -/
theorem support_inGraph : (inGraph D).support = D.graph.support := by
  have hint := (inGraph D).iUnion_chart_image_support_eq.trans ((congrArg
    (fun T : BordismFigure C (BordismB.cylinder S.surface).carrier =>
      Sigma.fst '' T.1 ∪ ⋃ w ∈ T.2, range w.1)
    ((figure_inGraph D).trans D.figure_graph.symm)).trans
    D.graph.iUnion_chart_image_support_eq.symm)
  refine Set.ext fun x => ⟨?_, ?_⟩
  · rintro ((hx | ⟨_, ⟨p, hp, rfl⟩, rfl⟩) |
      ⟨_, ⟨_, ⟨p, hp, rfl⟩ | ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩, rfl⟩)
    · exact Or.inl (Or.inl (hint.le hx))
    · exact (Set.notMem_empty p hp).elim
    · exact Or.inr ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    · exact Or.inl (Or.inr ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
  · rintro ((hx | ⟨_, ⟨p, hp, rfl⟩, rfl⟩) | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
    · exact Or.inl (Or.inl (hint.ge hx))
    · exact Or.inr ⟨_, ⟨_, Or.inr ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, ⟨_, Or.inl ⟨p, hp, rfl⟩, rfl⟩, rfl⟩

/-- The points of the ribbons from `S̄ ⊔ S` to the empty surface are those of the vertical ones. -/
theorem support_outGraph : (outGraph D).support = D.graph.support := by
  have hint := (outGraph D).iUnion_chart_image_support_eq.trans ((congrArg
    (fun T : BordismFigure C (BordismB.cylinder S.surface).carrier =>
      Sigma.fst '' T.1 ∪ ⋃ w ∈ T.2, range w.1)
    ((figure_outGraph D).trans D.figure_graph.symm)).trans
    D.graph.iUnion_chart_image_support_eq.symm)
  refine Set.ext fun x => ⟨?_, ?_⟩
  · rintro ((hx | ⟨_, ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩ | ⟨p, hp, rfl⟩, rfl⟩, rfl⟩) |
      ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
    · exact Or.inl (Or.inl (hint.le hx))
    · exact Or.inr ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    · exact Or.inl (Or.inr ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
    · exact (Set.notMem_empty p hp).elim
  · rintro ((hx | ⟨_, ⟨p, hp, rfl⟩, rfl⟩) | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
    · exact Or.inl (Or.inl (hint.ge hx))
    · exact Or.inl (Or.inr ⟨_, ⟨_, Or.inr ⟨p, hp, rfl⟩, rfl⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨_, ⟨_, Or.inl ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩, rfl⟩)

end Bent

end FurtherTheory.GraphTheory

end
