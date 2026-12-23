/-
The diagram of slopes `0`, `∞`, `1` on the torus is a diagram of the projective plane.
-/
import Canon.Lemmas.HandleCalculus.ProjectiveTrisection.Pieces
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold3.Handlebody
import Canon.Trisection.Manifold

/-!
# A diagram of genus one of the projective plane

The common part of two of the regions is a solid torus, a disc times a circle, bounded by the
torus of equal weights; the curve of each colour bounds one of the discs.

* `HandleCalculus.ProjectiveTrisection.exists_isDiagramOf`: the diagram of slopes `0`, `∞`, `1`
  is a diagram of the projective plane with one of its orientations.
-/

open Set Metric Function Topology
open scoped Real ContDiff Manifold ComplexConjugate
open Manifold (FlatTorus)
open Trisection.TorusCurves (coord coord_proj)
open Kirby (ProjectivePlane)
open Kirby.ProjectivePlane (mk)

noncomputable section

namespace HandleCalculus.ProjectiveTrisection

/-- The homogeneous coordinates `1`, `a`, `b` in the places `-c`, `-c + 1`, `-c + 2`. -/
def pieceVec (c : Fin 3) (x : ℂ × ℂ) : Fin 3 → ℂ :=
  fun l => if l = -c then 1 else if l = -c + 1 then x.1 else x.2

theorem pieceVec_apply (c : Fin 3) (x : ℂ × ℂ) :
    pieceVec c x (-c) = 1 ∧ pieceVec c x (-c + 1) = x.1 ∧ pieceVec c x (-c + 2) = x.2 := by
  obtain ⟨h1, h2, h3⟩ := (by decide : ∀ a : Fin 3, a + 1 ≠ a ∧ a + 2 ≠ a ∧ a + 2 ≠ a + 1) (-c)
  simp [pieceVec, h1, h2, h3]

theorem forall_index {P : Fin 3 → Prop} (c : Fin 3) :
    (∀ l, P l) ↔ P (-c) ∧ P (-c + 1) ∧ P (-c + 2) :=
  ⟨fun h => ⟨h _, h _, h _⟩, fun ⟨h0, h1, h2⟩ l => by
    obtain rfl | rfl | rfl :=
      (by decide : ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 2) (-c) l
    exacts [h0, h1, h2]⟩

theorem pieceVec_ne_zero (c : Fin 3) (x : ℂ × ℂ) : pieceVec c x ≠ 0 :=
  fun h => one_ne_zero ((pieceVec_apply c x).1.symm.trans (congrFun h _))

/-- The point with affine coordinates `x` in the chart of a region. -/
def piecePoint (c : Fin 3) (x : ℂ × ℂ) : ProjectivePlane :=
  mk ⟨pieceVec c x, pieceVec_ne_zero c x⟩

theorem continuous_piecePoint (c : Fin 3) : Continuous (piecePoint c) := by
  refine Kirby.ProjectivePlane.continuous_mk.comp
    (Continuous.subtype_mk (continuous_pi fun l => ?_) _)
  simp only [pieceVec]
  split_ifs
  · exact continuous_const
  · exact continuous_fst
  · exact continuous_snd

theorem injective_piecePoint (c : Fin 3) : Injective (piecePoint c) := fun x y h => by
  obtain ⟨t, ht⟩ := Kirby.ProjectivePlane.mk_eq_mk_iff.1 h
  obtain ⟨a, b, d⟩ := pieceVec_apply c x
  obtain ⟨a', b', d'⟩ := pieceVec_apply c y
  have h1 := congrFun ht (-c)
  simp [a, a'] at h1
  subst h1
  have h2 := congrFun ht (-c + 1)
  have h3 := congrFun ht (-c + 2)
  simp [b, b', d, d'] at h2 h3
  exact Prod.ext h2.symm h3.symm

theorem weight_piecePoint (c : Fin 3) (x : ℂ × ℂ) :
    weight (-c) (piecePoint c x) = 1 / (1 + Complex.normSq x.1 + Complex.normSq x.2) ∧
      weight (-c + 1) (piecePoint c x) =
        Complex.normSq x.1 / (1 + Complex.normSq x.1 + Complex.normSq x.2) ∧
      weight (-c + 2) (piecePoint c x) =
        Complex.normSq x.2 / (1 + Complex.normSq x.1 + Complex.normSq x.2) := by
  obtain ⟨a, b, d⟩ := pieceVec_apply c x
  have hs : ∑ m, Complex.normSq (pieceVec c x m) =
      1 + Complex.normSq x.1 + Complex.normSq x.2 := by
    have e : ∀ f : Fin 3 → ℝ, ∑ m, f m = f (-c) + f (-c + 1) + f (-c + 2) := fun f => by
      obtain h | h | h := (by decide : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2) (-c) <;>
        simp [Fin.sum_univ_three, h, show (1 : Fin 3) + 1 = 2 from rfl,
          show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
          show (2 : Fin 3) + 2 = 1 from rfl] <;> ring
    rw [e, a, b, d, map_one]
  simp [piecePoint, weight_mk, hs, a, b, d]

theorem one_add_normSq_add_normSq_pos (x : ℂ × ℂ) :
    0 < 1 + Complex.normSq x.1 + Complex.normSq x.2 := by
  linarith [Complex.normSq_nonneg x.1, Complex.normSq_nonneg x.2]

theorem piecePoint_mem_piece_iff (c : Fin 3) (x : ℂ × ℂ) :
    (piecePoint c x ∈ piece c ↔ ‖x.1‖ ≤ 1 ∧ ‖x.2‖ ≤ 1) ∧
      (piecePoint c x ∈ piece (c + 1) ↔ 1 ≤ ‖x.2‖ ∧ ‖x.1‖ ≤ ‖x.2‖) ∧
      (piecePoint c x ∈ piece (c + 2) ↔ 1 ≤ ‖x.1‖ ∧ ‖x.2‖ ≤ ‖x.1‖) := by
  obtain ⟨h0, h1, h2⟩ := weight_piecePoint c x
  obtain ⟨e1, e2⟩ :=
    (by decide : ∀ c : Fin 3, -(c + 1) = -c + 2 ∧ -(c + 2) = -c + 1) c
  have hpos := one_add_normSq_add_normSq_pos x
  have hn : ∀ z : ℂ, 0 ≤ ‖z‖ := fun z => norm_nonneg z
  simp only [piece, mem_ofPred_eq, forall_index c, e1, e2, h0, h1, h2, le_refl, true_and,
    and_true]
  simp only [div_le_div_iff_of_pos_right hpos]
  simp only [← Complex.sq_norm, sq_le_one_iff₀ (hn _), one_le_sq_iff₀ (hn _),
    sq_le_sq₀ (hn _) (hn _), and_self]

theorem piece_eq_image (c : Fin 3) : piece c = piecePoint c '' closedBall 0 1 := by
  refine Subset.antisymm (fun p hp => ?_) ?_
  · obtain ⟨v, rfl⟩ := Kirby.ProjectivePlane.surjective_mk p
    have hs := sum_normSq_pos v
    have hle : ∀ l, Complex.normSq (v.1 l) ≤ Complex.normSq (v.1 (-c)) := fun l => by
      simpa [weight_mk, div_le_div_iff_of_pos_right hs] using hp l
    have hi : v.1 (-c) ≠ 0 := fun h0 => v.2 (funext fun l => Complex.normSq_eq_zero.1
      (le_antisymm (by simpa [h0] using hle l) (Complex.normSq_nonneg _)))
    have hq : ∀ l, ‖v.1 l / v.1 (-c)‖ ≤ 1 := fun l => by
      rw [norm_div, Complex.norm_def, Complex.norm_def,
        div_le_one (Real.sqrt_pos.2 (Complex.normSq_pos.2 hi))]
      exact Real.sqrt_le_sqrt (hle l)
    refine ⟨(v.1 (-c + 1) / v.1 (-c), v.1 (-c + 2) / v.1 (-c)),
      mem_closedBall_zero_iff.2 (max_le (hq _) (hq _)),
      Kirby.ProjectivePlane.mk_eq_mk_iff.2 ⟨(v.1 (-c))⁻¹, funext fun l => ?_⟩⟩
    obtain rfl | rfl | rfl :=
      (by decide : ∀ a b : Fin 3, b = a ∨ b = a + 1 ∨ b = a + 2) (-c) l <;>
      simp [pieceVec_apply, inv_mul_cancel₀ hi, inv_mul_eq_div]
  · rintro _ ⟨x, hx, rfl⟩
    exact (piecePoint_mem_piece_iff c x).1.2
      (max_le_iff.1 (mem_closedBall_zero_iff.1 hx))

/-- A point of the common part of two regions. -/
def facePoint (c : Fin 3) (q : closedBall (0 : ℂ) 1 × Circle) : ProjectivePlane :=
  piecePoint c ((q.2 : ℂ), (q.1 : ℂ))

theorem continuous_facePoint (c : Fin 3) : Continuous (facePoint c) :=
  (continuous_piecePoint c).comp ((continuous_subtype_val.comp continuous_snd).prodMk
    (continuous_subtype_val.comp continuous_fst))

theorem injective_facePoint (c : Fin 3) : Injective (facePoint c) := fun _ _ h =>
  have h' := injective_piecePoint c h
  Prod.ext (Subtype.ext (congrArg Prod.snd h')) (Circle.ext (congrArg Prod.fst h'))

theorem range_facePoint (c : Fin 3) : range (facePoint c) = piece (c + 2) ∩ piece c := by
  refine Subset.antisymm (range_subset_iff.2 fun q => ?_) fun p hp => ?_
  · have h := mem_closedBall_zero_iff.1 q.1.2
    obtain ⟨h0, -, h2⟩ := piecePoint_mem_piece_iff c ((q.2 : ℂ), (q.1 : ℂ))
    exact ⟨h2.2 ⟨q.2.norm_coe.ge, h.trans q.2.norm_coe.ge⟩, h0.2 ⟨q.2.norm_coe.le, h⟩⟩
  · obtain ⟨x, hx, rfl⟩ := (piece_eq_image c).le hp.2
    obtain ⟨h0, -, h2⟩ := piecePoint_mem_piece_iff c x
    exact ⟨(⟨x.2, mem_closedBall_zero_iff.2 (h0.1 hp.2).2⟩,
      ⟨x.1, mem_sphere_zero_iff_norm.2 (le_antisymm (h0.1 hp.2).1 (h2.1 hp.1).1)⟩), rfl⟩

theorem facePoint_mem_piece_succ_iff (c : Fin 3) (q : closedBall (0 : ℂ) 1 × Circle) :
    facePoint c q ∈ piece (c + 1) ↔ ‖(q.1 : ℂ)‖ = 1 := by
  rw [facePoint, (piecePoint_mem_piece_iff c _).2.1, Circle.norm_coe]
  exact ⟨fun h => le_antisymm (mem_closedBall_zero_iff.1 q.1.2) h.1, fun h => ⟨h.ge, h.ge⟩⟩

/-- The common part of two regions is a solid torus bounded by the common part of all three. -/
theorem exists_homeomorph_face (c : Fin 3) :
    ∃ h : ↥(piece (c + 2) ∩ piece c) ≃ₜ Manifold3.handlebody 1,
      ∀ x : ↥(piece (c + 2) ∩ piece c), (x : ProjectivePlane) ∈ piece (c + 1) ↔
        (h x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody 1) := by
  obtain ⟨e, he⟩ := Manifold3.exists_homeomorph_handlebody_one
  let φ : closedBall (0 : ℂ) 1 × Circle ≃ₜ ↥(piece (c + 2) ∩ piece c) :=
    ((continuous_facePoint c).isClosedEmbedding
      (injective_facePoint c)).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (range_facePoint c))
  refine ⟨φ.symm.trans e.symm, fun x => ?_⟩
  rw [Homeomorph.trans_apply, he, Homeomorph.apply_symm_apply]
  have hx : facePoint c (φ.symm x) = (x : ProjectivePlane) :=
    congrArg Subtype.val (φ.apply_symm_apply x)
  rw [← hx]
  exact facePoint_mem_piece_succ_iff c _

/-- The curve of each colour is a meridian of the solid torus of its colour. -/
theorem exists_meridian (c : Fin 3) (i : Fin 1) :
    ∃ (turn : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1) (b : Circle),
      Continuous turn ∧ Involutive turn ∧ (∀ z, ‖(turn z : ℂ)‖ = ‖(z : ℂ)‖) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
        facePoint c (turn z, b) = tube (Trisection.TorusDiagram.curves c i u, 0) := by
  have key : ∀ (turn : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1) (b : Circle),
      Continuous turn → Involutive turn → (∀ z, ‖(turn z : ℂ)‖ = ‖(z : ℂ)‖) →
      (∀ (z : closedBall (0 : ℂ) 1) (t : ℝ), (z : ℂ) = Circle.exp t →
        facePoint c (turn z, b) = tube (Trisection.TorusDiagram.curves c i (Circle.exp t), 0)) →
      ∃ (turn : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1) (b : Circle),
        Continuous turn ∧ Involutive turn ∧ (∀ z, ‖(turn z : ℂ)‖ = ‖(z : ℂ)‖) ∧
        ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
          facePoint c (turn z, b) = tube (Trisection.TorusDiagram.curves c i u, 0) := by
    intro turn b hc hi hn hb
    refine ⟨turn, b, hc, hi, hn, fun z u h => ?_⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    exact hb z t h
  have hw : normalWeight 0 = ![1 / 3, 1 / 3, 1 / 3] := by
    funext l
    fin_cases l <;> simp [normalWeight, softShrink, moment]
  have hpi : ∀ x, 2 * π * (π⁻¹ * 2⁻¹ * x) = x := fun x => by field_simp
  have hcurve : ∀ t, coord (Trisection.TorusDiagram.curves c i (Circle.exp t)) =
      (Circle.exp (Trisection.TorusCurves.angles π c t).1,
        Circle.exp (Trisection.TorusCurves.angles π c t).2) := fun t => by
    rw [Trisection.TorusDiagram.curves, Trisection.TorusCurves.curves_exp, coord_proj]
    fin_cases c <;>
      simp [Trisection.TorusCurves.path, Trisection.TorusCurves.angles,
        Trisection.TorusCurves.Shear.id, hpi]
  have h3 : (√(1 / 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  obtain rfl | rfl | rfl := (by decide : ∀ c : Fin 3, c = 0 ∨ c = 1 ∨ c = 2) c
  · refine key id 1 continuous_id (fun _ => rfl) (fun _ => rfl) fun z t h =>
      Kirby.ProjectivePlane.mk_eq_mk_iff.2 ⟨((√(1 / 3 : ℝ) : ℂ))⁻¹, funext fun l => ?_⟩
    fin_cases l <;>
      simp [tubeVec, pieceVec, hw, hcurve, Trisection.TorusCurves.angles, h]
  · refine key id 1 continuous_id (fun _ => rfl) (fun _ => rfl) fun z t h =>
      Kirby.ProjectivePlane.mk_eq_mk_iff.2 ⟨((√(1 / 3 : ℝ) : ℂ))⁻¹, funext fun l => ?_⟩
    fin_cases l <;>
      simp [tubeVec, pieceVec, hw, hcurve, Trisection.TorusCurves.angles, h,
        show (-1 : Fin 3) = 2 from rfl]
  · have hmem : ∀ z : closedBall (0 : ℂ) 1, -conj (z : ℂ) ∈ closedBall (0 : ℂ) 1 := fun z => by
      simpa [mem_closedBall_zero_iff] using mem_closedBall_zero_iff.1 z.2
    refine key (fun z => ⟨-conj (z : ℂ), hmem z⟩) (Circle.exp π)
      ((Complex.continuous_conj.comp continuous_subtype_val).neg.subtype_mk hmem)
      (fun z => Subtype.ext (by simp)) (fun z => by simp) fun z t h =>
      Kirby.ProjectivePlane.mk_eq_mk_iff.2
        ⟨-((√(1 / 3 : ℝ) : ℂ) * (Circle.exp t : ℂ))⁻¹, funext fun l => ?_⟩
    have ht : (Circle.exp t : ℂ) ≠ 0 := Circle.coe_ne_zero _
    fin_cases l <;>
      simp [tubeVec, pieceVec, hw, hcurve, Trisection.TorusCurves.angles, h,
        Circle.exp_add, ← Complex.exp_conj, Complex.exp_neg,
        show (-2 : Fin 3) = 1 from rfl] <;> field_simp

/-- The curve of each colour bounds a disc of the solid torus of its colour. -/
theorem exists_disc (c : Fin 3) (i : Fin 1) :
    ∃ F : closedBall (0 : ℂ) 1 → ProjectivePlane, IsEmbedding F ∧
      range F ⊆ piece (c + 2) ∩ piece c ∧
      (∀ z : closedBall (0 : ℂ) 1, F z ∈ piece (c + 1) ↔ ‖(z : ℂ)‖ = 1) ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
        F z = tube (Trisection.TorusDiagram.curves c i u, 0) := by
  obtain ⟨turn, b, hc, hi, hn, hb⟩ := exists_meridian c i
  exact ⟨fun z => facePoint c (turn z, b), (((continuous_facePoint c).comp
    (hc.prodMk continuous_const)).isClosedEmbedding fun z z' h =>
      hi.injective (congrArg Prod.fst (injective_facePoint c h))).isEmbedding,
    range_subset_iff.2 fun z => (range_facePoint c).le (mem_range_self _),
    fun z => by rw [facePoint_mem_piece_succ_iff, hn], hb⟩

/-- The projective plane with the orientation `o`, as an oriented manifold. -/
def orientedPlane (o : Manifold.Orientation (𝓡 4) ProjectivePlane) :
    Manifold.OrientedManifold.{0} (𝓡 4) :=
  have : SecondCountableTopology ProjectivePlane :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 4)) _
  { carrier := ProjectivePlane, orientation := o }

/-- The projective plane, oriented so that the tube preserves orientation, has the diagram. -/
theorem of_preserves {o : Manifold.Orientation (𝓡 4) ProjectivePlane}
    (ho : ((FlatTorus.orientation 2).prod (Manifold.Orientation.euclidean 2)).Preserves o tube) :
    Trisection.IsDiagramOf Trisection.TorusDiagram.diagram
      (orientedPlane o) := by
  refine ⟨tube, piece, isOpenEmbedding_tube, isLocalDiffeomorph_tube, ho, iUnion_piece,
    preimage_piece_tube, ?_,
    fun c => ⟨exists_piece_clause c, exists_homeomorph_face c, exists_disc c⟩⟩
  refine Eq.trans ?_ iInter_piece
  ext p
  refine ⟨fun h => mem_iInter.2 fun c => by
    fin_cases c
    exacts [h.1.1, h.1.2, h.2], fun h => ?_⟩
  exact ⟨⟨mem_iInter.1 h 0, mem_iInter.1 h 1⟩, mem_iInter.1 h 2⟩

/-- The tube preserves orientation for one of the orientations of the projective plane. -/
theorem exists_preserves :
    ∃ o : Manifold.Orientation (𝓡 4) ProjectivePlane,
      ((FlatTorus.orientation 2).prod (Manifold.Orientation.euclidean 2)).Preserves o tube := by
  have h : PreconnectedSpace (FlatTorus 2) := ⟨by
    rw [← FlatTorus.proj_surjective.range_eq]
    exact isPreconnected_range FlatTorus.continuous_proj⟩
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg (n := ∞)
    ((FlatTorus.orientation 2).prod (Manifold.Orientation.euclidean 2))
    Kirby.ProjectivePlane.orientation (f := tube) (by simp) isPreconnected_univ
    (fun q _ => isLocalDiffeomorph_tube q) with h | h
  · exact ⟨_, fun q => h q (mem_univ q)⟩
  · exact ⟨_, fun q => h q (mem_univ q)⟩

/-- **The diagram of slopes `0`, `∞`, `1` is a diagram of the projective plane** with one of its
orientations. -/
theorem exists_isDiagramOf :
    ∃ o : Manifold.Orientation (𝓡 4) ProjectivePlane,
      Trisection.IsDiagramOf Trisection.TorusDiagram.diagram
        (orientedPlane o) :=
  exists_preserves.imp fun _ => of_preserves

end HandleCalculus.ProjectiveTrisection

end
