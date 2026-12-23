/-
Diagrams between cables made of sheets in the radial coordinates.
-/
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Lemmas.Lasagna.SphereSquare.Dots.SurfaceUnion
import Canon.Lemmas.Lasagna.TwoHandle.CoreSlide.Shell
import Canon.Lemmas.Lasagna.TwoHandle.Twist.SheetSurface

/-!
# Diagrams of sheets

A family of sheets in the radial coordinates of the components, disjoint in the shell, whose
edges are the strands of two cables with their directions and fields, is a diagram from the one
cable, at the half ball, to the other.

## Main definitions and results

* `Lasagna.TwistModel.Piece`, `Lasagna.TwistModel.Piece.IsValid`: one sheet.
* `Lasagna.TwistModel.IsEdge`: the edges at a radius are the strands of a cable.
* `Lasagna.TwistModel.IsPieces`: the diagram of a family of sheets.
* `Lasagna.TwistModel.exists_isPieces`: it exists.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- A sheet: the component, the direction and the coordinates of the disc, the function whose
zeros it is, and the field. -/
structure Piece (m : ℕ) where
  /-- The component. -/
  idx : Fin m
  /-- The direction against which the angle runs. -/
  dir : ℝ
  /-- The coordinates of the disc. -/
  coord : ℂ → ℂ
  /-- The function. -/
  fn : Slice → ℝ
  /-- The field. -/
  field : Slice → ℂ × ℂ

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

namespace Piece

variable (T : Knot.Tube L) (P : Piece m)

/-- The points of the sheet. -/
def points : Set (EuclideanSpace ℝ (Fin 4)) :=
  sheetMap T P.idx P.dir P.coord '' (lift '' window P.fn)

/-- Its positive bases. -/
def frames : Set (TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ×
    TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) :=
  Prod.map (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (sheetMap T P.idx P.dir P.coord))
    (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (sheetMap T P.idx P.dir P.coord)) ''
      levelFrames P.fn (window P.fn)

/-- The image of its field at a point of the slice. -/
def fieldAt (q : Slice) : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)) :=
  tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (sheetMap T P.idx P.dir P.coord) ⟨lift q, P.field q⟩

/-- Its framing. -/
def normal : Set (TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) :=
  P.fieldAt T '' window P.fn

/-- The conditions on a sheet. -/
structure IsValid : Prop where
  /-- The direction is `1` or `-1`. -/
  dir_eq : P.dir = 1 ∨ P.dir = -1
  /-- The coordinates are smooth. -/
  contDiff_coord : ContDiff ℝ ∞ P.coord
  /-- They are injective. -/
  injective_coord : Injective P.coord
  /-- They are regular. -/
  det_ne : ∀ z, (fderiv ℝ P.coord z).det ≠ 0
  /-- The function gives a sheet. -/
  isSheet : IsSheet P.fn
  /-- The field is smooth. -/
  contDiff_field : ContDiff ℝ ∞ P.field
  /-- The field is nowhere tangent. -/
  isTransverse : IsTransverse P.fn P.field

variable {T P}

theorem IsValid.norm_of_mem_window (hP : P.IsValid) {q : Slice} (hq : q ∈ window P.fn) :
    ‖sheetMap T P.idx P.dir P.coord (lift q)‖ = 2 - ‖q.1‖ :=
  norm_sheetMap hP.dir_eq
    (show ‖q.1‖ ≤ 2 by linarith [(windowFun_nonneg_iff.1 hq.2).2])

end Piece

/-- At the points with `‖w‖ = r` the zeros of the sheets are lanes `x = const`, one for each strand
of the cable, at its point, of its direction and with the field of the cable. -/
structure IsEdge {J : Type*} {k : (Fin m → ℕ) × (Fin m → ℕ)} (P : J → Piece m) (r : ℝ)
    (lane : Strand k → J × ℝ) : Prop where
  /-- There are no other zeros. -/
  mem_iff : ∀ j, ∀ q : Slice, ‖q.1‖ = r → ((P j).fn q = 0 ↔ ∃ e, lane e = (j, q.2))
  /-- The component of a strand. -/
  idx_eq : ∀ e, (P (lane e).1).idx = e.1
  /-- The point of a strand. -/
  coord_eq : ∀ e, (P (lane e).1).coord (lane e).2 = e.point
  /-- The sheet crosses the sphere straight. -/
  fderiv_eq_zero : ∀ e, ∀ w : ℂ, ‖w‖ = r → ∀ v,
    fderiv ℝ (P (lane e).1).fn (w, (lane e).2) (v, 0) = 0
  /-- The direction of a strand. -/
  fderiv_pos : ∀ e, ∀ w : ℂ, ‖w‖ = r →
    0 < e.direction * (P (lane e).1).dir * fderiv ℝ (P (lane e).1).fn (w, (lane e).2) (0, 1)
  /-- The field of a strand. -/
  field_eq : ∀ e, ∀ w : ℂ, ‖w‖ = r → ∃ v : ℂ, (P (lane e).1).field (w, (lane e).2) = (0, v) ∧
    fderiv ℝ (P (lane e).1).coord ((lane e).2 : ℂ) v = Complex.I

variable {T : Knot.Tube L} {J : Type} {k k' : (Fin m → ℕ) × (Fin m → ℕ)} {P : J → Piece m}

/-- The diagram `D` consists of the sheets `P`, over the half ball. -/
def IsPieces (T : Knot.Tube L) (P : J → Piece m)
    (D : Diagram (fun _ : Unit => cable T k) (cable T k')) : Prop :=
  IsHalfBall (D.ball ()) ∧ D.surface.carrier = ⋃ j, (P j).points T ∧
    D.surface.frames = ⋃ j, (P j).frames T ∧ D.surface.normal = ⋃ j, (P j).normal T

/-- Valid sheets without common points form a surface. -/
theorem exists_piecesSurface [Finite J] (hP : ∀ j, (P j).IsValid)
    (hdis : Pairwise fun i j => Disjoint ((P i).points T) ((P j).points T)) :
    ∃ S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4)), S.carrier = ⋃ j, (P j).points T ∧
      S.boundary = (⋃ j, sheetMap T (P j).idx (P j).dir (P j).coord ''
        (lift '' {q | (P j).fn q = 0 ∧ windowFun q = 0})) ∧
      S.frames = (⋃ j, (P j).frames T) ∧ S.normal = ⋃ j, (P j).normal T := by
  classical
  choose S hc hb hf hn using fun j => exists_sheetSurface (T := T) (i := (P j).idx) (hP j).dir_eq
    (hP j).contDiff_coord (hP j).injective_coord (hP j).det_ne (hP j).isSheet
    (hP j).contDiff_field (hP j).isTransverse
  have := Fintype.ofFinite J
  suffices h : ∀ s : Finset J, ∃ U : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4)),
      U.carrier = (⋃ j ∈ s, (S j).carrier) ∧ U.boundary = (⋃ j ∈ s, (S j).boundary) ∧
      U.frames = (⋃ j ∈ s, (S j).frames) ∧ U.normal = ⋃ j ∈ s, (S j).normal by
    obtain ⟨U, h1, h2, h3, h4⟩ := h Finset.univ
    simp only [Finset.mem_univ, iUnion_true] at h1 h2 h3 h4
    exact ⟨U, h1.trans (iUnion_congr hc), h2.trans (iUnion_congr hb), h3.trans (iUnion_congr hf),
      h4.trans (iUnion_congr hn)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Surface.empty, by simp [Surface.empty]⟩
  | @insert a s ha ih =>
    obtain ⟨U, h1, h2, h3, h4⟩ := ih
    have hd : Disjoint (S a).carrier U.carrier := by
      rw [h1, disjoint_iUnion₂_right]
      intro j hj
      rw [hc, hc]
      exact hdis fun e => ha (by rwa [e])
    obtain ⟨U', g1, g2, g3, g4⟩ := Surface.exists_union (S a) U hd
    exact ⟨U', by simp [g1, h1], by simp [g2, h2], by simp [g3, h3], by simp [g4, h4]⟩

/-- The point of the slice on a lane at a given time. -/
def lanePoint (ρ d t x : ℝ) : Slice := (shellArg ρ (-d * t), x)

theorem spin_shellArg {d : ℝ} (hd : d = 1 ∨ d = -1) (ρ s : ℝ) :
    spin d (shellArg ρ s) = shellArg ρ (-d * s) := by
  rw [spin_apply]
  rcases hd with rfl | rfl
  · apply Complex.ext <;> simp [shellArg, Complex.exp_re, Complex.exp_im]
  · simp [Complex.eta]

/-- The coordinates at a lane are those of the tube. -/
theorem sheetMap_lanePoint {P : Piece m} (hd : P.dir = 1 ∨ P.dir = -1) {ρ : ℝ} (hρ : ρ < 2)
    (t x : ℝ) : sheetMap T P.idx P.dir P.coord (lift (lanePoint ρ P.dir t x)) =
      ρ • (T P.idx (t, P.coord x) : EuclideanSpace ℝ (Fin 4)) := by
  have e : -P.dir * (-P.dir * t) = t := by rcases hd with h | h <;> simp [h]
  show radialTube T P.idx (spin P.dir (shellArg ρ (-P.dir * t)), P.coord x) = _
  rw [spin_shellArg hd, e, apply_shellArg _ hρ]

theorem norm_lanePoint {ρ : ℝ} (hρ : ρ ≤ 2) (d t x : ℝ) : ‖(lanePoint ρ d t x).1‖ = 2 - ρ :=
  norm_shellArg hρ _

theorem exists_lanePoint {d : ℝ} (hd : d = 1 ∨ d = -1) {ρ : ℝ} {q : Slice}
    (hq : ‖q.1‖ = 2 - ρ) : ∃ t, q = lanePoint ρ d t q.2 := by
  refine ⟨-d * q.1.arg, Prod.ext ?_ rfl⟩
  show q.1 = shellArg ρ (-d * (-d * q.1.arg))
  rw [show -d * (-d * q.1.arg) = q.1.arg by rcases hd with h | h <;> simp [h],
    show ρ = 2 - ‖q.1‖ by linarith, shellArg_arg]

section Edge

variable {r ρ : ℝ} {lane : Strand k → J × ℝ}

/-- The edge is the cable scaled by the radius. -/
theorem IsEdge.image_eq (h : IsEdge P r lane) (hP : ∀ j, (P j).IsValid) (hr : r = 2 - ρ)
    (hρ : ρ = 1 / 2 ∨ ρ = 1) :
    (⋃ j, sheetMap T (P j).idx (P j).dir (P j).coord ''
        (lift '' {q | (P j).fn q = 0 ∧ ‖q.1‖ = r})) =
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => ρ • (p : EuclideanSpace ℝ (Fin 4))) ''
        (cable T k).carrier := by
  have hρ2 : ρ < 2 := by rcases hρ with rfl | rfl <;> norm_num
  have hdd : ∀ e : Strand k, ∀ t : ℝ, e.direction * (e.direction * t) = t := fun e t => by
    rcases e.direction_eq with hd | hd <;> simp [hd]
  ext x
  constructor
  · rintro ⟨-, ⟨j, rfl⟩, -, ⟨q, ⟨hq0, hq⟩, rfl⟩, rfl⟩
    obtain ⟨e, he⟩ := (h.mem_iff j q hq).1 hq0
    obtain ⟨t, ht⟩ := exists_lanePoint (hP j).dir_eq (ρ := ρ) (q := q) (by rw [hq, hr])
    have h1 := h.idx_eq e
    have h2 := h.coord_eq e
    rw [he] at h1 h2
    refine ⟨strandCurve T e (e.direction * t),
      ⟨_, ⟨e, e.direction * t, 1, one_pos, rfl⟩, rfl⟩, ?_⟩
    conv_rhs => rw [ht]
    rw [sheetMap_lanePoint (hP j).dir_eq hρ2, h1, h2, strandCurve, hdd]
  · rintro ⟨-, ⟨-, ⟨e, t, c, -, rfl⟩, rfl⟩, rfl⟩
    have hq : ‖(lanePoint ρ (P (lane e).1).dir (e.direction * t) (lane e).2).1‖ = r := by
      rw [norm_lanePoint hρ2.le, hr]
    refine mem_iUnion.2 ⟨(lane e).1, _, ⟨_, ⟨(h.mem_iff _ _ hq).2 ⟨e, rfl⟩, hq⟩, rfl⟩, ?_⟩
    rw [sheetMap_lanePoint (hP _).dir_eq hρ2, h.idx_eq, h.coord_eq]
    rfl

/-- The differential of the coordinates at a lane along the time. -/
theorem fderiv_sheetMap_lanePoint {P : Piece m} (hd : P.dir = 1 ∨ P.dir = -1)
    (hc : ContDiff ℝ ∞ P.coord) (hρ : 0 < ρ) (hρ2 : ρ < 2) (t x : ℝ) (v : ℝ × ℂ) :
    fderiv ℝ (sheetMap T P.idx P.dir P.coord) (lift (lanePoint ρ P.dir t x))
        (-P.dir * v.1 • (Complex.I * (lanePoint ρ P.dir t x).1), v.2) =
      ρ • fderiv ℝ (fun q : ℝ × ℂ => (T P.idx q : EuclideanSpace ℝ (Fin 4))) (t, P.coord x)
        (v.1, fderiv ℝ P.coord x v.2) := by
  have hF := ((contDiffAt_sheetMap (T := T) (i := P.idx) hd hc
    (p := lift (lanePoint ρ P.dir t x))
    ⟨fun e => by
        have := norm_lanePoint hρ2.le P.dir t x
        rw [show (lanePoint ρ P.dir t x).1 = 0 from e, norm_zero] at this
        linarith,
      show ‖(lanePoint ρ P.dir t x).1‖ < 2 by rw [norm_lanePoint hρ2.le]; linarith⟩
    ).differentiableAt
        (by simp)).hasFDerivAt
  have hcurve : HasDerivAt (fun s : ℝ =>
      ((shellArg ρ (-P.dir * (t + s * v.1)), (x : ℂ) + s • v.2) : ℂ × ℂ))
      (-P.dir * v.1 • (Complex.I * (lanePoint ρ P.dir t x).1), v.2) 0 := by
    refine HasDerivAt.prodMk ?_
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v.2).const_add (x : ℂ))
    have h1 : HasDerivAt (fun s : ℝ => -P.dir * (t + s * v.1)) (-P.dir * v.1) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add t).const_mul (-P.dir)
    have h2 := (((h1.ofReal_comp).mul_const Complex.I).cexp).const_mul ((2 - ρ : ℝ) : ℂ)
    refine h2.congr_deriv ?_
    simp [lanePoint, shellArg, Complex.real_smul]
    ring
  have h1 := hF.comp_hasDerivAt_of_eq (0 : ℝ) hcurve (by simp [lift_apply, lanePoint])
  have hT : HasFDerivAt (fun q : ℝ × ℂ => (T P.idx q : EuclideanSpace ℝ (Fin 4)))
      (fderiv ℝ (fun q : ℝ × ℂ => (T P.idx q : EuclideanSpace ℝ (Fin 4))) (t, P.coord x))
      (t, P.coord x) := ((T.contDiff_coe P.idx).differentiable (by simp) _).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => ((t + s * v.1, P.coord ((x : ℂ) + s • v.2)) : ℝ × ℂ))
      (v.1, fderiv ℝ P.coord x v.2) 0 := by
    refine HasDerivAt.prodMk (by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add t) ?_
    exact ((hc.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ)
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v.2).const_add (x : ℂ)) (by simp)
  have h2 := (hT.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).const_smul ρ
  refine h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_))
  show radialTube T P.idx (spin P.dir (shellArg ρ (-P.dir * (t + s * v.1))),
    P.coord ((x : ℂ) + s • v.2)) = _
  rw [spin_shellArg hd, show -P.dir * (-P.dir * (t + s * v.1)) = t + s * v.1 by
    rcases hd with h | h <;> simp [h], apply_shellArg _ hρ2]
  rfl

/-- The radial direction at a lane. -/
theorem fderiv_sheetMap_radial {P : Piece m} (hd : P.dir = 1 ∨ P.dir = -1)
    (hc : ContDiff ℝ ∞ P.coord) (hρ : 0 < ρ) (hρ2 : ρ < 2) (t x : ℝ) :
    fderiv ℝ (sheetMap T P.idx P.dir P.coord) (lift (lanePoint ρ P.dir t x))
        (-Complex.exp ((-P.dir * t : ℝ) * Complex.I), 0) =
      (T P.idx (t, P.coord x) : EuclideanSpace ℝ (Fin 4)) := by
  have hF := ((contDiffAt_sheetMap (T := T) (i := P.idx) hd hc
    (p := lift (lanePoint ρ P.dir t x))
    ⟨fun e => by
        have := norm_lanePoint hρ2.le P.dir t x
        rw [show (lanePoint ρ P.dir t x).1 = 0 from e, norm_zero] at this
        linarith,
      show ‖(lanePoint ρ P.dir t x).1‖ < 2 by rw [norm_lanePoint hρ2.le]; linarith⟩
    ).differentiableAt
        (by simp)).hasFDerivAt
  have hcurve : HasDerivAt (fun s : ℝ => ((shellArg s (-P.dir * t), (x : ℂ)) : ℂ × ℂ))
      (-Complex.exp ((-P.dir * t : ℝ) * Complex.I), 0) ρ := by
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const ρ _)
    have h2 := (((hasDerivAt_id ρ).const_sub 2).ofReal_comp).mul_const
      (Complex.exp ((-P.dir * t : ℝ) * Complex.I))
    refine h2.congr_deriv ?_
    simp
  have h1 := hF.comp_hasDerivAt_of_eq ρ hcurve (by simp [lift_apply, lanePoint])
  have h2 : HasDerivAt (fun s : ℝ => s • (T P.idx (t, P.coord x) : EuclideanSpace ℝ (Fin 4)))
      (T P.idx (t, P.coord x) : EuclideanSpace ℝ (Fin 4)) ρ := by
    simpa using (hasDerivAt_id ρ).smul_const (T P.idx (t, P.coord x) : EuclideanSpace ℝ (Fin 4))
  refine h1.unique (h2.congr_of_eventuallyEq ?_)
  filter_upwards [Iio_mem_nhds hρ2] with s hs
  exact sheetMap_lanePoint hd hs t x

/-- The differential of a solid torus in `ℝ⁴`. -/
theorem fderiv_coe_tube (i : Fin m) (q v : ℝ × ℂ) :
    fderiv ℝ (fun q : ℝ × ℂ => (T i q : EuclideanSpace ℝ (Fin 4))) q v =
      (show EuclideanSpace ℝ (Fin 4) from mfderiv (𝓡 3) (𝓡 4)
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) (T i q)
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) q v)) := by
  have h : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4)
      (fun q : ℝ × ℂ => (T i q : EuclideanSpace ℝ (Fin 4))) q
      ((mfderiv (𝓡 3) (𝓡 4)
        ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) (T i q)).comp
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) q)) :=
    (((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) _).hasMFDerivAt.comp q
      (((T.contMDiff i).mdifferentiable (by simp)) q).hasMFDerivAt
  have h' : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4)
      (fun q : ℝ × ℂ => (T i q : EuclideanSpace ℝ (Fin 4))) q =
      fderiv ℝ (fun q : ℝ × ℂ => (T i q : EuclideanSpace ℝ (Fin 4))) q := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact mfderiv_eq_fderiv
  exact DFunLike.congr_fun (h'.symm.trans h.mfderiv) v

/-- The differential of a scaling of the sphere. -/
theorem tangentMap_scaled_sphere (ρ : ℝ)
    (v : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    tangentMap (𝓡 3) (𝓡 4)
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => ρ • (q : EuclideanSpace ℝ (Fin 4))) v =
      ⟨ρ • (v.proj : EuclideanSpace ℝ (Fin 4)),
        ρ • (show EuclideanSpace ℝ (Fin 4) from mfderiv (𝓡 3) (𝓡 4)
          ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
            v.proj v.2)⟩ := by
  have h := (((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) v.proj).hasMFDerivAt
    (I := 𝓡 3) (I' := 𝓡 4)
    (f := ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)))
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  exact DFunLike.congr_fun (h.const_smul ρ).mfderiv v.2

/-- (Radially outwards, along the lane) is a positive basis where the sheet contains a lane that
is straight along the radius and the time. -/
theorem Piece.mem_frames_of_lane {P : Piece m} (hd : P.dir = 1 ∨ P.dir = -1)
    (hc : ContDiff ℝ ∞ P.coord) (hρ : 0 < ρ) (hρ2 : ρ < 2) {τ x s : ℝ}
    (hq : lanePoint ρ P.dir τ x ∈ window P.fn)
    (hz : ∀ v, fderiv ℝ P.fn (lanePoint ρ P.dir τ x) (v, 0) = 0)
    (hg : 0 < s * P.dir * fderiv ℝ P.fn (lanePoint ρ P.dir τ x) (0, 1)) :
    ((⟨ρ • (T P.idx (τ, P.coord x) : EuclideanSpace ℝ (Fin 4)),
        ρ • (T P.idx (τ, P.coord x) : EuclideanSpace ℝ (Fin 4))⟩ :
          TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))),
      (⟨ρ • (T P.idx (τ, P.coord x) : EuclideanSpace ℝ (Fin 4)),
        ρ • fderiv ℝ (fun y : ℝ × ℂ => (T P.idx y : EuclideanSpace ℝ (Fin 4))) (τ, P.coord x)
          (s, 0)⟩ : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))) ∈ P.frames T := by
  set q := lanePoint ρ P.dir τ x with hqdef
  set u : Slice := (-(ρ • Complex.exp ((-P.dir * τ : ℝ) * Complex.I)), 0)
  set v : Slice := (-P.dir * s • (Complex.I * q.1), 0)
  set g := fderiv ℝ P.fn q (0, 1) with hgdef
  have hne : fderiv ℝ P.fn q ≠ 0 := fun e => by
    simp [hgdef, e] at hg
  have hdet : 0 < sliceDet (gradient P.fn q) u v := by
    rw [sliceDet_apply]
    simp only [LevelSheet.gradient, hz, ← hgdef]
    clear_value g
    simp only [q, u, v, lanePoint, shellArg]
    set θ := -P.dir * τ
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.real_smul]
    have hcs := Real.cos_sq_add_sin_sq θ
    refine lt_of_lt_of_eq (mul_pos (mul_pos hρ (sub_pos.2 hρ2)) hg) ?_
    linear_combination -(ρ * (2 - ρ) * (s * P.dir * g)) * hcs
  refine ⟨(liftVec q u, liftVec q v), ⟨q, u, v, hq, hq.1, hz _, hz _,
    (sliceDet_pos_iff (fderiv_gradient_pos hne) (hz _) (hz _)).2 hdet, rfl⟩, ?_⟩
  have hpt : sheetMap T P.idx P.dir P.coord (lift q) =
      ρ • (T P.idx (τ, P.coord x) : EuclideanSpace ℝ (Fin 4)) :=
    sheetMap_lanePoint hd hρ2 τ x
  refine Prod.ext (Bundle.TotalSpace.ext hpt (heq_of_eq ?_))
    (Bundle.TotalSpace.ext hpt (heq_of_eq ?_))
  · show mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (sheetMap T P.idx P.dir P.coord) (lift q) (lift u) = _
    rw [mfderiv_eq_fderiv, show lift u =
      ρ • ((-Complex.exp ((-P.dir * τ : ℝ) * Complex.I), 0) : ℂ × ℂ) by
        simp [u, lift_apply, smul_neg]]
    refine ((fderiv ℝ (sheetMap T P.idx P.dir P.coord) (lift q)).map_smul ρ _).trans ?_
    rw [fderiv_sheetMap_radial hd hc hρ hρ2]
  · show mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (sheetMap T P.idx P.dir P.coord) (lift q) (lift v) = _
    rw [mfderiv_eq_fderiv, show lift v = ((-P.dir * s • (Complex.I * q.1), 0) : ℂ × ℂ) by
      simp [v, lift_apply]]
    refine (fderiv_sheetMap_lanePoint hd hc hρ hρ2 τ x (s, 0)).trans ?_
    rw [map_zero]

/-- (Radially outwards, along the cable) is a positive basis at the edge. -/
theorem IsEdge.exists_frames (h : IsEdge P r lane) (hP : ∀ j, (P j).IsValid) (hr : r = 2 - ρ)
    (hρ : ρ = 1 / 2 ∨ ρ = 1) {e : Strand k} {t c : ℝ} (hc : 0 < c) :
    ((⟨ρ • (strandCurve T e t : EuclideanSpace ℝ (Fin 4)),
        ρ • (strandCurve T e t : EuclideanSpace ℝ (Fin 4))⟩ :
          TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))),
      tangentMap (𝓡 3) (𝓡 4)
        (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => ρ • (p : EuclideanSpace ℝ (Fin 4)))
        ⟨strandCurve T e t, c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (strandCurve T e) t (1 : ℝ)⟩) ∈
      ⋃ j, (P j).frames T := by
  have hρ2 : ρ < 2 := by rcases hρ with rfl | rfl <;> norm_num
  have hρ0 : 0 < ρ := by rcases hρ with rfl | rfl <;> norm_num
  set j := (lane e).1
  set q := lanePoint ρ (P j).dir (e.direction * t) (lane e).2
  have hq : ‖q.1‖ = r := by rw [norm_lanePoint hρ2.le, hr]
  have hqw : q ∈ window (P j).fn := by
    refine ⟨(h.mem_iff _ _ hq).2 ⟨e, rfl⟩, windowFun_nonneg_iff.2 ?_⟩
    rw [hq, hr]
    rcases hρ with rfl | rfl <;> norm_num
  refine mem_iUnion.2 ⟨j, ?_⟩
  have hm := Piece.mem_frames_of_lane (T := T) (s := c * e.direction) (hP j).dir_eq
    (hP j).contDiff_coord hρ0 hρ2 hqw (h.fderiv_eq_zero e q.1 hq)
    (lt_of_lt_of_eq (mul_pos hc (h.fderiv_pos e q.1 hq))
      (by rw [show ((q.1, (lane e).2) : Slice) = q from rfl]; ring))
  rw [h.idx_eq, h.coord_eq] at hm
  convert hm using 2
  · rfl
  · rw [tangentMap_scaled_sphere]
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    refine (congrArg (fun y => ρ • y) ?_).symm
    rw [show ((c * e.direction, 0) : ℝ × ℂ) = c • (e.direction, 0) by simp, map_smul,
      fderiv_coe_tube, ← T.mfderiv_parallel_apply]
    exact (map_smul _ _ _).symm

/-- The field at the edge is that of the cable. -/
theorem IsEdge.framing_subset (h : IsEdge P r lane) (hP : ∀ j, (P j).IsValid) (hr : r = 2 - ρ)
    (hρ : ρ = 1 / 2 ∨ ρ = 1) :
    tangentMap (𝓡 3) (𝓡 4)
        (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => ρ • (p : EuclideanSpace ℝ (Fin 4))) ''
      (cable T k).framing ⊆ ⋃ j, (P j).normal T := by
  rintro _ ⟨-, ⟨e, t, rfl⟩, rfl⟩
  have hρ2 : ρ < 2 := by rcases hρ with rfl | rfl <;> norm_num
  have hρ0 : 0 < ρ := by rcases hρ with rfl | rfl <;> norm_num
  set j := (lane e).1
  set q := lanePoint ρ (P j).dir t (lane e).2
  have hq : ‖q.1‖ = r := by rw [norm_lanePoint hρ2.le, hr]
  have hqw : q ∈ window (P j).fn := by
    refine ⟨(h.mem_iff _ _ hq).2 ⟨e, rfl⟩, windowFun_nonneg_iff.2 ?_⟩
    rw [hq, hr]
    rcases hρ with rfl | rfl <;> norm_num
  obtain ⟨v, hv, hvI⟩ := h.field_eq e q.1 hq
  refine mem_iUnion.2 ⟨j, q, hqw, ?_⟩
  show tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) _ ⟨lift q, (P j).field q⟩ = _
  rw [show (P j).field q = ((0 : ℂ), v) from hv, tangentMap_scaled_sphere]
  refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
  · show sheetMap T (P j).idx (P j).dir (P j).coord (lift q) = _
    rw [sheetMap_lanePoint (hP j).dir_eq hρ2, h.idx_eq, h.coord_eq]
    rfl
  · show mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (sheetMap T (P j).idx (P j).dir (P j).coord) (lift q) (0, v) = _
    rw [mfderiv_eq_fderiv, show ((0 : ℂ), v) = ((-(P j).dir * (0 : ℝ) •
      (Complex.I * q.1), v) : ℂ × ℂ) by simp]
    refine (fderiv_sheetMap_lanePoint (hP j).dir_eq (hP j).contDiff_coord hρ0 hρ2 t (lane e).2
      (0, v)).trans ?_
    rw [hvI, h.idx_eq, h.coord_eq, fderiv_coe_tube]
    rfl

end Edge

/-- **The diagram of a family of sheets.** -/
theorem exists_isPieces [Finite J] (hP : ∀ j, (P j).IsValid)
    (hdis : Pairwise fun i j => Disjoint ((P i).points T) ((P j).points T))
    {inner : Strand k → J × ℝ} (hi : IsEdge P (3 / 2) inner)
    {outer : Strand k' → J × ℝ} (ho : IsEdge P 1 outer) :
    ∃ D : Diagram (fun _ : Unit => cable T k) (cable T k'), IsPieces T P D := by
  obtain ⟨S, hc, hb, hf, hn⟩ := exists_piecesSurface hP hdis
  let b : Ball (Manifold.Orientation.euclidean 4) := Ball.affine 0 (1 / 2) (by norm_num)
  have hb2 : ∀ q, b.toFun q = (1 / 2 : ℝ) • q := fun q => by simp [b, Ball.affine]
  have hbs : b.sphereMap = fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (1 / 2 : ℝ) • (q : EuclideanSpace ℝ (Fin 4)) := funext fun q => hb2 q
  have hstd : Ball.standard.sphereMap = fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (1 : ℝ) • (q : EuclideanSpace ℝ (Fin 4)) := funext fun q => (one_smul ℝ _).symm
  have hwin : ∀ j, ∀ q ∈ window (P j).fn,
      ‖sheetMap T (P j).idx (P j).dir (P j).coord (lift q)‖ ∈ Icc (1 / 2 : ℝ) 1 := fun j q hq => by
    rw [(hP j).norm_of_mem_window hq]
    obtain ⟨h1, h2⟩ := windowFun_nonneg_iff.1 hq.2
    exact ⟨by linarith, by linarith⟩
  have hedge : ∀ (r : ℝ), (r = 3 / 2 ∨ r = 1) → ∀ z ∈ S.carrier, ‖z‖ = 2 - r →
      z ∈ ⋃ j, sheetMap T (P j).idx (P j).dir (P j).coord ''
        (lift '' {q | (P j).fn q = 0 ∧ ‖q.1‖ = r}) := by
    intro r _ z hz hn'
    rw [hc] at hz
    obtain ⟨-, ⟨j, rfl⟩, -, ⟨q, hq, rfl⟩, rfl⟩ := hz
    rw [(hP j).norm_of_mem_window hq] at hn'
    exact mem_iUnion.2 ⟨j, mem_image_of_mem _ (mem_image_of_mem _ ⟨hq.1, by linarith⟩)⟩
  have hsub : ∀ (r : ℝ), (r = 3 / 2 ∨ r = 1) → (⋃ j, sheetMap T (P j).idx (P j).dir (P j).coord ''
      (lift '' {q | (P j).fn q = 0 ∧ ‖q.1‖ = r})) ⊆ S.carrier := fun r hr => by
    rw [hc]
    refine iUnion_mono fun j => image_mono (image_mono fun q hq => ⟨hq.1, ?_⟩)
    rw [windowFun_nonneg_iff, hq.2]
    rcases hr with rfl | rfl <;> norm_num
  have h32 : (3 / 2 : ℝ) = 2 - 1 / 2 := by norm_num
  have h11 : (1 : ℝ) = 2 - 1 := by norm_num
  have hin : S.carrier ∩ b.image = b.sphereMap '' (cable T k).carrier := by
    rw [hbs, ← hi.image_eq hP h32 (Or.inl rfl)]
    refine subset_antisymm ?_ (subset_inter (hsub _ (Or.inl rfl)) ?_)
    · rintro z ⟨hz, p, hp, rfl⟩
      refine hedge _ (Or.inl rfl) _ hz (le_antisymm ?_ ?_)
      · rw [hb2, norm_smul]
        have := mem_closedBall_zero_iff.1 hp
        norm_num
        linarith
      · rw [hc] at hz
        obtain ⟨-, ⟨j, rfl⟩, -, ⟨q, hq, rfl⟩, he⟩ := hz
        rw [← he]
        linarith [(hwin j q hq).1]
    · rw [hi.image_eq hP h32 (Or.inl rfl)]
      rintro _ ⟨q, -, rfl⟩
      exact ⟨q, sphere_subset_closedBall q.2, hb2 q⟩
  refine ⟨⟨fun _ => b, S, fun _ _ h => absurd rfl h, fun _ => hin,
    fun _ => ⟨subset_antisymm ?_ ?_, ?_, ?_⟩, fun _ => ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩,
    ⟨fun p _ => hb2 p, hc, hf, hn⟩⟩
  · refine (inter_subset_inter_right _ ?_).trans hin.le
    rintro _ ⟨q, rfl⟩
    exact ⟨q, sphere_subset_closedBall q.2, rfl⟩
  · exact subset_inter (hin ▸ inter_subset_left) (image_subset_range _ _)
  · rintro v ⟨e, t, c, hc', rfl⟩
    refine ⟨(strandCurve T e t : EuclideanSpace ℝ (Fin 4)), ?_, ?_⟩
    · rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
      norm_num
    · have hbf : HasFDerivAt b.toFun
          ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)))
          (strandCurve T e t : EuclideanSpace ℝ (Fin 4)) := by
        rw [show b.toFun = fun q => (1 / 2 : ℝ) • q from funext hb2]
        exact (hasFDerivAt_id (𝕜 := ℝ) _).const_smul (1 / 2 : ℝ)
      rw [hf, hbs, hb2, mfderiv_eq_fderiv, hbf.fderiv]
      exact hi.exists_frames hP h32 (Or.inl rfl) hc'
  · rw [hn, hbs]
    exact hi.framing_subset hP h32 (Or.inl rfl)
  · rintro _ ⟨q, hq, rfl⟩
    rw [mem_ball_zero_iff, hb2, norm_smul]
    have := mem_closedBall_zero_iff.1 hq
    norm_num
    linarith
  · rw [hc]
    refine iUnion_subset fun j => ?_
    rintro _ ⟨-, ⟨q, hq, rfl⟩, rfl⟩
    exact mem_closedBall_zero_iff.2 (hwin j q hq).2
  · rw [hstd, ← ho.image_eq hP h11 (Or.inr rfl)]
    refine subset_antisymm ?_ (subset_inter (hsub _ (Or.inr rfl)) ?_)
    · rintro z ⟨hz, p, rfl⟩
      refine hedge _ (Or.inr rfl) _ hz ?_
      show ‖(1 : ℝ) • (p : EuclideanSpace ℝ (Fin 4))‖ = 2 - 1
      rw [one_smul, norm_eq_of_mem_sphere]
      norm_num
    · rw [ho.image_eq hP h11 (Or.inr rfl)]
      exact image_subset_range _ _
  · rintro v ⟨e, t, c, hc', rfl⟩
    refine ⟨(strandCurve T e t : EuclideanSpace ℝ (Fin 4)), ?_, ?_⟩
    · rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
      norm_num
    · have hfr := ho.exists_frames (T := T) (e := e) (t := t) hP h11 (Or.inr rfl) hc'
      rw [one_smul] at hfr
      rw [hf, show Ball.standard.toFun = id from rfl, mfderiv_id, hstd]
      exact hfr
  · rw [hn, hstd]
    exact ho.framing_subset hP h11 (Or.inr rfl)
  · rw [hb, iUnion_const, hbs, hstd, ← ho.image_eq hP h11 (Or.inr rfl),
      ← hi.image_eq hP h32 (Or.inl rfl), ← iUnion_union_distrib]
    refine iUnion_congr fun j => ?_
    rw [← image_union, ← image_union]
    congr 2
    ext q
    have h := norm_nonneg q.1
    simp only [mem_ofPred_eq, mem_union, windowFun, mul_eq_zero, sub_eq_zero, sq_eq_one_iff]
    constructor
    · rintro ⟨h0, (h1 | h1) | h1⟩
      · exact Or.inl ⟨h0, h1⟩
      · linarith
      · exact Or.inr ⟨h0, by nlinarith⟩
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · exact ⟨h0, Or.inl (Or.inl h1)⟩
      · exact ⟨h0, Or.inr (by rw [h1]; norm_num)⟩

end Lasagna.TwistModel

end
