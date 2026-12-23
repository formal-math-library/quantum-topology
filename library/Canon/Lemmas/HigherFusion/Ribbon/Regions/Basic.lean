import Canon.HigherFusion.Ribbon.Picture
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Solidly framed regions with walls, and their maps

A region is a part of `ℝ³`, in a family over a space of parameters, with some horizontal walls.  A
framed map from a region `R` to a region `K` is an open part `U` of `R` with a proper map `ψ` to `K`
that is a submersion in the first two coordinates, and whose height does not decrease along the
fibres of these two and rests only over walls.  Walls lie over walls and are crossed transversally.
A homotopy of frames, through matrices of positive determinant after time zero, carries the
derivative to the standard frame.

The reversed cylinder of a framed map, that is `K` together with `U × (0, ∞)`, is a neighbourhood of
`K` in a constructible bundle over the 1-simplex with the special fibre `K` and the generic fibre
`R`, and the frames give this bundle a solid framing.

## Main definitions

* `HigherFusion.ParameterSpace`: the spaces of parameters.
* `HigherFusion.Region P`: the families of regions over `P`.
* `HigherFusion.Region.Map R K`: the framed maps.
-/

open Set
open scoped ContDiff Matrix

open CategoryTheory HigherBord

noncomputable section

namespace HigherFusion

/-- A space of parameters: a retract of a normed space such that the retraction is smooth as a map
of this space to itself. -/
structure ParameterSpace where
  /-- The parameters. -/
  Point : Type
  /-- Their topology. -/
  [topologicalSpace : TopologicalSpace Point]
  /-- The normed space. -/
  Vec : Type
  /-- Its norm. -/
  [normedAddCommGroup : NormedAddCommGroup Vec]
  /-- Its real structure. -/
  [normedSpace : NormedSpace ℝ Vec]
  /-- The coordinates of a parameter. -/
  vec : Point → Vec
  /-- The retraction. -/
  retract : Vec → Point
  continuous_vec : Continuous vec
  continuous_retract : Continuous retract
  retract_vec : ∀ s, retract (vec s) = s
  contDiff_vec_retract : ContDiff ℝ ∞ fun v => vec (retract v)

namespace ParameterSpace

instance (P : ParameterSpace) : TopologicalSpace P.Point := P.topologicalSpace

instance (P : ParameterSpace) : NormedAddCommGroup P.Vec := P.normedAddCommGroup

instance (P : ParameterSpace) : NormedSpace ℝ P.Vec := P.normedSpace

/-- The extended simplex. -/
abbrev simplex (l : ℕ) : ParameterSpace where
  Point := ExtSimplex l
  Vec := Fin (l + 1) → ℝ
  vec := Subtype.val
  retract := retractToSimplex
  continuous_vec := continuous_subtype_val
  continuous_retract := (contDiff_retractToSimplex l).continuous.subtype_mk _
  retract_vec := retractToSimplex_val
  contDiff_vec_retract := contDiff_retractToSimplex l

/-- The open half-line. -/
abbrev halfLine : ParameterSpace where
  Point := Ioi (0 : ℝ)
  Vec := ℝ
  vec t := Real.log t
  retract u := ⟨Real.exp u, Real.exp_pos u⟩
  continuous_vec := by
    exact continuous_subtype_val.log fun t => ne_of_gt t.2
  continuous_retract := Real.continuous_exp.subtype_mk _
  retract_vec t := Subtype.ext (Real.exp_log t.2)
  contDiff_vec_retract := by
    simp only [Real.log_exp]
    exact contDiff_id

/-- The line. -/
abbrev line : ParameterSpace where
  Point := ℝ
  Vec := ℝ
  vec := id
  retract := id
  continuous_vec := continuous_id
  continuous_retract := continuous_id
  retract_vec _ := rfl
  contDiff_vec_retract := contDiff_id

/-- The product of two spaces of parameters. -/
abbrev prod (P Q : ParameterSpace) : ParameterSpace where
  Point := P.Point × Q.Point
  Vec := P.Vec × Q.Vec
  vec := Prod.map P.vec Q.vec
  retract := Prod.map P.retract Q.retract
  continuous_vec := P.continuous_vec.prodMap Q.continuous_vec
  continuous_retract := P.continuous_retract.prodMap Q.continuous_retract
  retract_vec s := Prod.ext (P.retract_vec s.1) (Q.retract_vec s.2)
  contDiff_vec_retract := P.contDiff_vec_retract.prodMap Q.contDiff_vec_retract

/-- The points of `ℝ³` with a parameter. -/
abbrev Space (P : ParameterSpace) : Type := (Fin 3 → ℝ) × P.Point

/-- The point under a vector. -/
def point (P : ParameterSpace) (v : (Fin 3 → ℝ) × P.Vec) : P.Space := (v.1, P.retract v.2)

/-- Every point of space lies under the vector of its coordinates. -/
theorem point_vec (P : ParameterSpace) (x : P.Space) : P.point (x.1, P.vec x.2) = x :=
  Prod.ext rfl (P.retract_vec x.2)

/-- Parameters are separated by their coordinates. -/
theorem t2Space (P : ParameterSpace) : T2Space P.Point :=
  .of_injective_continuous (Function.LeftInverse.injective P.retract_vec) P.continuous_vec

/-- A smooth map of spaces of parameters. -/
def IsSmooth {P Q : ParameterSpace} (g : P.Point → Q.Point) : Prop :=
  ContDiff ℝ ∞ fun v => Q.vec (g (P.retract v))

/-- Smooth maps are continuous. -/
theorem IsSmooth.continuous {P Q : ParameterSpace} {g : P.Point → Q.Point} (hg : IsSmooth g) :
    Continuous g := by
  have h := Q.continuous_retract.comp' ((ContDiff.continuous hg).comp' P.continuous_vec)
  simpa only [P.retract_vec, Q.retract_vec] using h

end ParameterSpace

/-- A family of regions of `ℝ³` with horizontal walls over a space of parameters.  The walls may be
fat, as are the slabs of a cell.  Properness of maps is measured in compact parts of `box`: for a
region that contains its ends this is the whole space, for one with open collars at its ends the box
that it spans. -/
@[ext]
structure Region (P : ParameterSpace) where
  /-- The region. -/
  space : Set P.Space
  /-- The walls. -/
  wall : Set P.Space
  /-- The set whose compact parts are used to measure properness. -/
  box : Set P.Space

namespace Region

variable {P Q : ParameterSpace}

/-- The conditions on the set `U`, the map `ψ` and the homotopy of frames `frame` of a framed map
from the region `R` to the region `K`.  The set is open in `R`; outside it the map and the frames
are zero.  On it `ψ` is smooth in the point and the parameter, and `frame` is a continuous family of
paths of matrices, from a derivative of `ψ` in `R` to `1`, of positive determinant after time zero.
Moreover, at time zero:

* the first two coordinates are a submersion;
* where the determinant vanishes the image lies on a wall and the height is stationary;
* walls lie over walls, where the height is constant in the horizontal directions and the first two
  coordinates are a submersion on the horizontal planes;
* the map is proper. -/
structure IsFramedMap (R K : Region P) (U : Set P.Space) (ψ : P.Space → Fin 3 → ℝ)
    (frame : P.Space → unitInterval → Matrix (Fin 3) (Fin 3) ℝ) : Prop where
  exists_isOpen : ∃ O, IsOpen O ∧ U = O ∩ R.space
  eq_zero : ∀ x ∉ U, ψ x = 0 ∧ frame x = 0
  mapsTo : ∀ x ∈ U, (ψ x, x.2) ∈ K.space
  contDiffOn : ContDiffOn ℝ ∞ (fun v => ψ (P.point v)) (P.point ⁻¹' U)
  continuousOn : ContinuousOn (fun z : P.Space × unitInterval => frame z.1 z.2) (U ×ˢ univ)
  hasFDerivWithinAt : ∀ x ∈ U, HasFDerivWithinAt (fun y => ψ (y, x.2))
    (Matrix.toLin' (frame x 0)).toContinuousLinearMap {y | (y, x.2) ∈ R.space} x.1
  det_pos : ∀ x ∈ U, ∀ t, 0 < t → 0 < (frame x t).det
  frame_one : ∀ x ∈ U, frame x 1 = 1
  submersion : ∀ x ∈ U, ∀ w : Fin 3 → ℝ,
    ∃ v, (frame x 0 *ᵥ v) 0 = w 0 ∧ (frame x 0 *ᵥ v) 1 = w 1
  singular : ∀ x ∈ U, (frame x 0).det = 0 → (ψ x, x.2) ∈ K.wall ∧ ∀ v, (frame x 0 *ᵥ v) 2 = 0
  cut : ∀ x ∈ U, x ∈ R.wall → (ψ x, x.2) ∈ K.wall ∧
    (∀ v, v 2 = 0 → (frame x 0 *ᵥ v) 2 = 0) ∧
      ∀ w : Fin 3 → ℝ, ∃ v, v 2 = 0 ∧ (frame x 0 *ᵥ v) 0 = w 0 ∧ (frame x 0 *ᵥ v) 1 = w 1
  bounded : ∀ L ⊆ R.box, IsCompact L → ∃ L' ⊆ K.box, IsCompact L' ∧
    ∀ x ∈ U, x ∈ L → (ψ x, x.2) ∈ L'
  proper : ∀ L ⊆ R.box, IsCompact L → ∀ W ⊆ K.space, IsCompact W →
    IsCompact {x ∈ U | x ∈ L ∧ (ψ x, x.2) ∈ W}

/-- A framed map from the region `R` to the region `K`: an open part `U` of `R`, a map `ψ` and a
homotopy of frames subject to `HigherFusion.Region.IsFramedMap`. -/
@[ext]
structure Map (R K : Region P) where
  /-- The open part. -/
  U : Set P.Space
  /-- The map. -/
  ψ : P.Space → Fin 3 → ℝ
  /-- The homotopy of frames. -/
  frame : P.Space → unitInterval → Matrix (Fin 3) (Fin 3) ℝ
  isFramedMap : IsFramedMap R K U ψ frame

/-- The family of regions over the parameters `P` given by a map to the parameters `Q`. -/
def pull (R : Region Q) (g : P.Point → Q.Point) : Region P where
  space := {x | (x.1, g x.2) ∈ R.space}
  wall := {x | (x.1, g x.2) ∈ R.wall}
  box := {x | (x.1, g x.2) ∈ R.box}

namespace Map

variable {R K N : Region P}

/-- A framed map is continuous. -/
theorem continuousOn_ψ (f : Map R K) : ContinuousOn f.ψ f.U := by
  refine (f.isFramedMap.contDiffOn.continuousOn.comp (f := fun x : P.Space => (x.1, P.vec x.2))
    (continuous_fst.prodMk (P.continuous_vec.comp' continuous_snd)).continuousOn
    fun x hx => ?_).congr fun x _ => congrArg f.ψ (P.point_vec x).symm
  exact (congrArg (· ∈ f.U) (P.point_vec x)).mpr hx

/-- The image of a point. -/
def toTarget (f : Map R K) (x : P.Space) : P.Space := (f.ψ x, x.2)

/-- The set of a composite. -/
def compSet (f : Map R K) (g : Map K N) : Set P.Space := {x ∈ f.U | f.toTarget x ∈ g.U}

/-- Composites of framed maps are framed maps. -/
theorem isFramedMap_comp (f : Map R K) (g : Map K N) :
    IsFramedMap R N (compSet f g) ((compSet f g).indicator fun x => g.ψ (f.toTarget x))
      ((compSet f g).indicator fun x t => g.frame (f.toTarget x) t * f.frame x t) := by
  have hf := f.isFramedMap
  have hg := g.isFramedMap
  have hψ : ∀ x ∈ compSet f g, (compSet f g).indicator (fun x => g.ψ (f.toTarget x)) x =
      g.ψ (f.toTarget x) := fun x hx => indicator_of_mem hx _
  have hF : ∀ x ∈ compSet f g, (compSet f g).indicator
      (fun x t => g.frame (f.toTarget x) t * f.frame x t) x =
        fun t => g.frame (f.toTarget x) t * f.frame x t := fun x hx => indicator_of_mem hx _
  have hT : ContinuousOn f.toTarget f.U := f.continuousOn_ψ.prodMk continuous_snd.continuousOn
  have hO : ∃ O, IsOpen O ∧ compSet f g = O ∩ R.space := by
    obtain ⟨O, hO, hU⟩ := hf.exists_isOpen
    obtain ⟨O', hO', hU'⟩ := hg.exists_isOpen
    obtain ⟨O'', hO'', h⟩ := continuousOn_iff'.1 hT O' hO'
    refine ⟨O'' ∩ O, hO''.inter hO, ?_⟩
    rw [inter_assoc, ← hU, ← h]
    refine Set.ext fun x => ⟨fun hx => ⟨(hU'.le hx.2).1, hx.1⟩, fun hx => ⟨hx.2, hU'.ge ?_⟩⟩
    exact ⟨hx.1, hf.mapsTo x hx.2⟩
  have hsolve : ∀ x ∈ compSet f g, ∀ u v : Fin 3 → ℝ, (f.frame x 0 *ᵥ v) 0 = u 0 →
      (f.frame x 0 *ᵥ v) 1 = u 1 → (f.frame x 0 *ᵥ v) 2 = u 2 →
        (g.frame (f.toTarget x) 0 * f.frame x 0) *ᵥ v = g.frame (f.toTarget x) 0 *ᵥ u := by
    intro x _ u v h0 h1 h2
    rw [← Matrix.mulVec_mulVec]
    congr 1
    funext i
    fin_cases i
    exacts [h0, h1, h2]
  constructor
  case exists_isOpen => exact hO
  case eq_zero => exact fun x hx => ⟨indicator_of_notMem hx _, indicator_of_notMem hx _⟩
  case mapsTo => exact fun x hx => (hψ x hx).symm ▸ hg.mapsTo _ hx.2
  case contDiffOn =>
    refine (hg.contDiffOn.comp (g := fun v => g.ψ (P.point v))
      (f := fun v => (f.ψ (P.point v), v.2)) ((hf.contDiffOn.mono fun v hv => hv.1).prodMk
        contDiff_snd.contDiffOn) fun v hv => ?_).congr fun v hv => hψ _ hv
    exact hv.2
  case continuousOn =>
    refine ((hg.continuousOn.comp (f := fun z : P.Space × unitInterval => (f.toTarget z.1, z.2))
      ((hT.comp continuous_fst.continuousOn fun z hz => hz.1.1).prodMk
        continuous_snd.continuousOn) fun z hz => ⟨hz.1.2, mem_univ _⟩).mul
          (hf.continuousOn.mono fun z hz => ⟨hz.1.1, mem_univ _⟩)).congr
            fun z hz => congrFun (hF z.1 hz.1) z.2
  case hasFDerivWithinAt =>
    intro x hx
    obtain ⟨O, hO, hU⟩ := hO
    have hx' : ∀ y, (y, x.2) ∈ O → (y, x.2) ∈ R.space → (y, x.2) ∈ compSet f g := fun y hy h =>
      hU.ge ⟨hy, h⟩
    have ht : {y | (y, x.2) ∈ O} ∈ nhds x.1 :=
      (hO.preimage (continuous_id.prodMk continuous_const)).mem_nhds (hU.le hx).1
    rw [← hasFDerivWithinAt_inter ht]
    have h := HasFDerivWithinAt.comp (g := fun y => g.ψ (y, x.2)) (f := fun y => f.ψ (y, x.2))
      (t := {y | (y, x.2) ∈ K.space}) x.1 (hg.hasFDerivWithinAt _ hx.2)
        ((hf.hasFDerivWithinAt x hx.1).mono inter_subset_left) fun y hy =>
          hf.mapsTo _ (hx' y hy.2 hy.1).1
    refine (h.congr_fderiv ?_).congr (fun y hy => hψ _ (hx' y hy.2 hy.1)) (hψ x hx)
    rw [hF x hx, Matrix.toLin'_mul]
    rfl
  case det_pos =>
    intro x hx t ht
    rw [hF x hx, Matrix.det_mul]
    exact mul_pos (hg.det_pos _ hx.2 t ht) (hf.det_pos x hx.1 t ht)
  case frame_one =>
    intro x hx
    rw [hF x hx]
    exact (congrArg₂ (· * ·) (hg.frame_one _ hx.2) (hf.frame_one x hx.1)).trans (one_mul 1)
  case submersion =>
    intro x hx w
    rw [hF x hx]
    by_cases hd : (f.frame x 0).det = 0
    · obtain ⟨hw, h2⟩ := hf.singular x hx.1 hd
      obtain ⟨u, hu2, hu0, hu1⟩ := (hg.cut _ hx.2 hw).2.2 w
      obtain ⟨v, hv0, hv1⟩ := hf.submersion x hx.1 u
      exact ⟨v, by simp only [hsolve x hx u v hv0 hv1 ((h2 v).trans hu2.symm), hu0, hu1, and_self]⟩
    · obtain ⟨u, hu⟩ := hg.submersion _ hx.2 w
      have h := Matrix.mulVec_mulVec u (f.frame x 0) (f.frame x 0)⁻¹
      rw [Matrix.mul_nonsing_inv _ (Ne.isUnit hd), Matrix.one_mulVec] at h
      exact ⟨(f.frame x 0)⁻¹ *ᵥ u, by simpa only [← Matrix.mulVec_mulVec, h] using hu⟩
  case singular =>
    intro x hx hd
    rw [hF x hx, Matrix.det_mul, mul_eq_zero] at hd
    rw [hψ x hx, hF x hx]
    rcases hd with hd | hd
    · obtain ⟨hw, h2⟩ := hg.singular _ hx.2 hd
      exact ⟨hw, fun v => by simpa only [← Matrix.mulVec_mulVec] using h2 _⟩
    · obtain ⟨hw, h2⟩ := hf.singular x hx.1 hd
      obtain ⟨hw', h2', -⟩ := hg.cut _ hx.2 hw
      exact ⟨hw', fun v => by simpa only [← Matrix.mulVec_mulVec] using h2' _ (h2 v)⟩
  case cut =>
    intro x hx hxR
    obtain ⟨hw, h2, h⟩ := hf.cut x hx.1 hxR
    obtain ⟨hw', h2', h'⟩ := hg.cut _ hx.2 hw
    rw [hψ x hx, hF x hx]
    refine ⟨hw', fun v hv => ?_, fun w => ?_⟩
    · simpa only [← Matrix.mulVec_mulVec] using h2' _ (h2 v hv)
    · obtain ⟨u, hu2, hu0, hu1⟩ := h' w
      obtain ⟨v, hv2, hv0, hv1⟩ := h u
      exact ⟨v, hv2, by
        simp only [hsolve x hx u v hv0 hv1 ((h2 v hv2).trans hu2.symm), hu0, hu1, and_self]⟩
  case bounded =>
    intro L hL hLc
    obtain ⟨L', hL', hLc', h'⟩ := hf.bounded L hL hLc
    obtain ⟨L'', hL'', hLc'', h''⟩ := hg.bounded L' hL' hLc'
    exact ⟨L'', hL'', hLc'', fun x hx hxL => (hψ x hx).symm ▸ h'' _ hx.2 (h' x hx.1 hxL)⟩
  case proper =>
    intro L hL hLc W hW hWc
    obtain ⟨L', hL', hLc', h'⟩ := hf.bounded L hL hLc
    refine (congrArg IsCompact (Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩)).mp
      (hf.proper L hL hLc _ (fun y hy => ?_) (hg.proper L' hL' hLc' W hW hWc))
    · have hx' : x ∈ compSet f g := ⟨hx.1, hx.2.2.1⟩
      exact ⟨hx', hx.2.1, (hψ x hx').symm ▸ hx.2.2.2.2⟩
    · exact ⟨hx.1.1, hx.2.1, hx.1.2, h' x hx.1.1 hx.2.1, hψ x hx.1 ▸ hx.2.2⟩
    · obtain ⟨O, -, hO⟩ := hg.exists_isOpen
      exact (hO.le hy.1).2

/-- The composite of two framed maps. -/
def comp (f : Map R K) (g : Map K N) : Map R N := ⟨_, _, _, isFramedMap_comp f g⟩

/-- Framed maps pull back along smooth maps of the parameters. -/
theorem isFramedMap_pull {R K : Region Q} (f : Map R K) {g : P.Point → Q.Point}
    (hg : ParameterSpace.IsSmooth g) :
    IsFramedMap (R.pull g) (K.pull g) {x | (x.1, g x.2) ∈ f.U} (fun x => f.ψ (x.1, g x.2))
      fun x => f.frame (x.1, g x.2) := by
  have hf := f.isFramedMap
  have := P.t2Space
  have := Q.t2Space
  let θ : P.Space → Q.Space := fun x => (x.1, g x.2)
  have hθ : Continuous θ := continuous_fst.prodMk (hg.continuous.comp' continuous_snd)
  have hψ : ContinuousOn (fun x => (f.ψ (θ x), x.2)) (θ ⁻¹' f.U) :=
    (f.continuousOn_ψ.comp hθ.continuousOn fun _ h => h).prodMk continuous_snd.continuousOn
  refine ⟨?_, fun x hx => hf.eq_zero _ hx, fun x hx => hf.mapsTo _ hx, ?_, ?_,
    fun x hx => hf.hasFDerivWithinAt _ hx, fun x hx => hf.det_pos _ hx,
    fun x hx => hf.frame_one _ hx, fun x hx => hf.submersion _ hx, fun x hx => hf.singular _ hx,
    fun x hx => hf.cut _ hx, fun L hL hLc => ?_, fun L hL hLc W hW hWc => ?_⟩
  · obtain ⟨O, hO, hU⟩ := hf.exists_isOpen
    exact ⟨θ ⁻¹' O, hO.preimage hθ, congrArg (θ ⁻¹' ·) hU⟩
  · have h : ContDiff ℝ ∞ fun v : (Fin 3 → ℝ) × P.Vec => (v.1, Q.vec (g (P.retract v.2))) :=
      contDiff_fst.prodMk
        (ContDiff.comp (g := fun v => Q.vec (g (P.retract v))) hg contDiff_snd)
    refine (hf.contDiffOn.comp h.contDiffOn fun v hv => ?_).congr fun v _ =>
      congrArg f.ψ (Q.point_vec (θ (P.point v))).symm
    exact (congrArg (· ∈ f.U) (Q.point_vec (θ (P.point v)))).mpr hv
  · exact hf.continuousOn.comp ((hθ.comp' continuous_fst).prodMk continuous_snd).continuousOn
      fun z hz => ⟨hz.1, hz.2⟩
  · obtain ⟨L', hL', hLc', h⟩ := hf.bounded (θ '' L) (image_subset_iff.2 hL) (hLc.image hθ)
    refine ⟨((Prod.fst '' L') ×ˢ (Prod.snd '' L)) ∩ θ ⁻¹' L', fun y hy => hL' hy.2,
      ((hLc'.image continuous_fst).prod (hLc.image continuous_snd)).inter_right
        (hLc'.isClosed.preimage hθ), fun x hx hxL => ?_⟩
    have := h (θ x) hx (mem_image_of_mem θ hxL)
    exact ⟨⟨mem_image_of_mem Prod.fst this, x, hxL, rfl⟩, this⟩
  · have hS := hf.proper (θ '' L) (image_subset_iff.2 hL) (hLc.image hθ) (θ '' W)
      (image_subset_iff.2 hW) (hWc.image hθ)
    have hT := hLc.inter_right (hS.isClosed.preimage hθ)
    have hTU : L ∩ θ ⁻¹' {x ∈ f.U | x ∈ θ '' L ∧ (f.ψ x, x.2) ∈ θ '' W} ⊆ θ ⁻¹' f.U :=
      fun x hx => hx.2.1
    have hc := hT.of_isClosed_subset ((hψ.mono hTU).preimage_isClosed_of_isClosed hT.isClosed
      hWc.isClosed) inter_subset_left
    refine Eq.mpr (congrArg IsCompact (Set.ext fun x => ⟨fun h => ?_, fun h => ?_⟩)) hc
    · exact ⟨⟨h.2.1, h.1, mem_image_of_mem θ h.2.1, mem_image_of_mem θ h.2.2⟩, h.2.2⟩
    · exact ⟨h.1.2.1, h.1.1, h.2⟩

/-- The framed map over the parameters `P` given by one over `Q`. -/
def pull {R K : Region Q} (f : Map R K) (g : P.Point → Q.Point) (hg : ParameterSpace.IsSmooth g) :
    Map (R.pull g) (K.pull g) :=
  ⟨_, _, _, isFramedMap_pull f hg⟩

end Map

end Region

end HigherFusion

end
