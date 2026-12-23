/-
The right action of the special orthogonal group on the oriented orthonormal frames.
-/
import Canon.Manifold.Orientation.SpinStructure
import Canon.Lemmas.Manifold.SpinTorsor
import Canon.Lemmas.Matrix.DetPosMul
import Canon.Lemmas.Topology.VectorBundleSum
import Canon.Lemmas.FurtherNotions.SpinReduction.PrincipalCover
import Canon.Lemmas.FurtherNotions.SpinReduction.SpinGroup
import Mathlib.Analysis.InnerProductSpace.Orientation

/-!
# Turning oriented orthonormal frames

The special orthogonal group acts from the right on the bundle `P_SO(M)` of positively oriented
orthonormal frames of an oriented Riemannian manifold `M`, and the spin group acts through its
double covering of the special orthogonal group.  Two frames at the same point differ by one special
orthogonal matrix, whose entries are the inner products of their vectors.  So `P_SO(M)` is a
principal bundle for the quotient of the spin group by `{1, -1}`.

## Main definitions

* `FurtherNotions.SpinReduction.turn p A`: the frame `p` turned by the special orthogonal matrix `A`.
* `FurtherNotions.SpinReduction.frameMatrix p q`: the matrix of the inner products of the vectors of two
  frames.
* `FurtherNotions.SpinReduction.spinAction o`: the right action of the spin group on `P_SO(M)`.

## Main result

* `FurtherNotions.SpinReduction.isCentralQuotient_proj`: the spin group acts on the fibres of `P_SO(M)`
  transitively with the stabilisers `{1, -1}`.
-/

open scoped Manifold ContDiff
open Module MulOpposite InnerProductSpace Bundle Manifold

noncomputable section

namespace FurtherNotions.SpinReduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M}

/-- Combining vectors with the columns of two matrices in turn is combining them with the columns of
the product. -/
theorem sum_mul_smul {n V : Type*} [Fintype n] [AddCommGroup V] [Module ℝ V] (A B : Matrix n n ℝ)
    (v : n → V) (i : n) : ∑ k, (A * B) k i • v k = ∑ j, B j i • ∑ k, A k j • v k := by
  simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]

/-- Turning a frame by the product of two matrices is turning it by the first and then by the
second. -/
theorem frameOfMatrix_mul (p : OrientedFrameBundle o)
    (A B : ↥(Matrix.DetPos (Fin (finrank ℝ E)))) :
    OrientedFrameBundle.frameOfMatrix p (A * B) =
      OrientedFrameBundle.frameOfMatrix (OrientedFrameBundle.frameOfMatrix p A) B :=
  OrientedFrameBundle.eq_of_forall_vec_eq _ _ rfl fun i =>
    sum_mul_smul A.1 B.1 (fun k => (p.vec k : E)) i

/-- The frame `frameOfMatrix p A` depends continuously on the frame `p` and the matrix `A`. -/
theorem continuous_frameOfMatrix :
    Continuous fun z : OrientedFrameBundle o × ↥(Matrix.DetPos (Fin (finrank ℝ E))) =>
      OrientedFrameBundle.frameOfMatrix z.1 z.2 := by
  have hb : Continuous fun z : OrientedFrameBundle o × ↥(Matrix.DetPos (Fin (finrank ℝ E))) =>
      z.1.1.1 := continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
  refine Continuous.subtype_mk (hb.prodMk (continuous_pi fun i => ?_)) _
  refine continuous_totalSpace_sum_smul (F := E) (E := fun x : M => TangentSpace I x)
    Finset.univ hb (c := fun j z => z.2.1 j i) (v := fun j z => z.1.vec j) (fun j _ => ?_)
    fun j _ => ?_
  · exact Continuous.matrix_elem (continuous_subtype_val.comp continuous_snd) j i
  · exact ((continuous_apply j).comp (continuous_snd.comp
      (continuous_subtype_val.comp continuous_fst))).congr
        fun z => (OrientedFrameBundle.totalSpaceMk_vec z.1 j).symm

/-- A vector of a frame, read at a point equal to the base point of the frame. -/
theorem mk_vec_eq {x : M} (q : OrientedFrameBundle o) (h : x = OrientedFrameBundle.proj q)
    (j : Fin (finrank ℝ E)) : (⟨x, id (α := E) (q.vec j)⟩ : TangentBundle I M) = q.1.2 j := by
  subst h
  exact OrientedFrameBundle.totalSpaceMk_vec q j

section Riemannian

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Combining the vectors of an orthonormal frame with the columns of an orthogonal matrix gives
orthonormal vectors. -/
theorem orthonormal_vec_frameOfMatrix (p : OrientedOrthonormalFrameBundle o)
    (A : Matrix.specialOrthogonalGroup (Fin (finrank ℝ E)) ℝ) :
    Orthonormal ℝ (OrientedFrameBundle.frameOfMatrix p.1 (toDetPos _ A)).vec := by
  have hA := (Matrix.mem_orthogonalGroup_iff' _ ℝ).1 (Matrix.mem_specialOrthogonalGroup_iff.1 A.2).1
  rw [orthonormal_iff_ite]
  intro i j
  have h1 := congrFun (congrFun hA i) j
  rw [Matrix.one_apply] at h1
  rw [← h1]
  change inner ℝ (∑ k, A.1 k i • p.1.vec k) (∑ k, A.1 k j • p.1.vec k) = _
  rw [p.2.inner_sum]
  simp [Matrix.mul_apply]

/-- The frame `p` turned by the special orthogonal matrix `A`: its `j`-th vector is the sum of the
vectors of `p` with the entries of the `j`-th column of `A` as coefficients. -/
def turn (p : OrientedOrthonormalFrameBundle o)
    (A : Matrix.specialOrthogonalGroup (Fin (finrank ℝ E)) ℝ) : OrientedOrthonormalFrameBundle o :=
  ⟨OrientedFrameBundle.frameOfMatrix p.1 (toDetPos _ A), orthonormal_vec_frameOfMatrix p A⟩

/-- Turning by the identity matrix does not move a frame. -/
theorem turn_one (p : OrientedOrthonormalFrameBundle o) : turn p 1 = p :=
  Subtype.ext (OrientedFrameBundle.frameOfMatrix_one p.1)

/-- Turning by a product of matrices. -/
theorem turn_mul (p : OrientedOrthonormalFrameBundle o)
    (A B : Matrix.specialOrthogonalGroup (Fin (finrank ℝ E)) ℝ) :
    turn p (A * B) = turn (turn p A) B :=
  Subtype.ext (frameOfMatrix_mul p.1 (toDetPos _ A) (toDetPos _ B))

/-- A turned frame depends continuously on the frame and the matrix. -/
theorem continuous_turn :
    Continuous fun z : OrientedOrthonormalFrameBundle o ×
      Matrix.specialOrthogonalGroup (Fin (finrank ℝ E)) ℝ => turn z.1 z.2 :=
  Continuous.subtype_mk (continuous_frameOfMatrix.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      ((map_continuous (toDetPos _)).comp continuous_snd))) _

/-- The matrix of the inner products of the vectors of the frame `p` with those of the frame `q`,
two frames at the same point. -/
def frameMatrix (p q : OrientedOrthonormalFrameBundle o) :
    Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ :=
  Matrix.of fun i j => inner ℝ (p.1.vec i) (id (α := E) (q.1.vec j) : TangentSpace I p.1.1.1)

/-- The matrix of the inner products of a frame with the turned frame is the matrix by which it was
turned. -/
theorem frameMatrix_turn (p : OrientedOrthonormalFrameBundle o)
    (A : Matrix.specialOrthogonalGroup (Fin (finrank ℝ E)) ℝ) : frameMatrix p (turn p A) = A := by
  ext i j
  exact p.2.inner_right_fintype (fun k => A.1 k j) i

/-- Two frames at the same point differ by a special orthogonal matrix. -/
theorem exists_turn_eq (p q : OrientedOrthonormalFrameBundle o)
    (h : OrientedFrameBundle.proj p.1 = OrientedFrameBundle.proj q.1) : ∃ A, turn p A = q := by
  obtain ⟨b, c, hbc, hb, hc⟩ := OrientedFrameBundle.exists_bases_of_proj_eq p.1 q.1 h
  have hb' : Orthonormal ℝ b := by
    rw [show ⇑b = p.1.vec from funext hb]
    exact p.2
  have hc' : Orthonormal ℝ c := by
    obtain ⟨q', hq'⟩ := q
    obtain ⟨⟨⟨y, w⟩, hw⟩, rfl⟩ : ∃ q'' : OrientedFrameBundle o, q'' = q' := ⟨q', rfl⟩
    obtain rfl : p.1.1.1 = y := h
    have h1 : ⇑c = OrientedFrameBundle.vec ⟨(p.1.1.1, w), hw⟩ := funext hc
    rw [h1]
    exact hq'
  let b' := b.toOrthonormalBasis hb'
  let c' := c.toOrthonormalBasis hc'
  have hor : b'.toBasis.orientation = c'.toBasis.orientation := by
    simpa [b', c'] using hbc
  have hdet := b'.det_to_matrix_orthonormalBasis_of_same_orientation c' hor
  rw [Basis.det_apply] at hdet
  refine ⟨⟨b'.toBasis.toMatrix c', Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨b'.toMatrix_orthonormalBasis_mem_orthogonal c', hdet⟩⟩, ?_⟩
  refine Subtype.ext (OrientedFrameBundle.eq_of_forall_vec_eq _ _ h fun i => ?_)
  rw [← hc]
  have h1 := b'.toBasis.sum_toMatrix_smul_self c' i
  have h2 : ∀ j, b'.toBasis j = p.1.vec j := fun j => by
    rw [← hb]
    simp [b']
  have h3 : c' i = c i := by simp [c']
  simp only [h2, h3] at h1
  exact h1

/-- The matrix of the inner products of two frames at the same point is special orthogonal. -/
theorem frameMatrix_mem (p q : OrientedOrthonormalFrameBundle o)
    (h : OrientedFrameBundle.proj p.1 = OrientedFrameBundle.proj q.1) :
    frameMatrix p q ∈ Matrix.specialOrthogonalGroup (Fin (finrank ℝ E)) ℝ := by
  obtain ⟨A, rfl⟩ := exists_turn_eq p q h
  rw [frameMatrix_turn]
  exact A.2

/-- A frame turned by the matrix of its inner products with another frame at the same point is the
other frame. -/
theorem turn_frameMatrix (p q : OrientedOrthonormalFrameBundle o)
    (h : OrientedFrameBundle.proj p.1 = OrientedFrameBundle.proj q.1) :
    turn p ⟨frameMatrix p q, frameMatrix_mem p q h⟩ = q := by
  obtain ⟨A, rfl⟩ := exists_turn_eq p q h
  exact congrArg (turn p) (Subtype.ext (frameMatrix_turn p A))

variable (o) in
/-- The right action of the spin group on `P_SO(M)` through its double covering of the special
orthogonal group. -/
@[reducible]
def spinAction : MulAction (spin (EuclideanSpace ℝ (Fin (finrank ℝ E))))ᵐᵒᵖ
    (OrientedOrthonormalFrameBundle o) where
  smul g p := turn p (rotation _ g.unop)
  one_smul p := (congrArg (turn p) (map_one (rotation _))).trans (turn_one p)
  mul_smul g h p := (congrArg (turn p) (map_mul (rotation _) h.unop g.unop)).trans
    (turn_mul p _ _)

attribute [local instance] isTopologicalGroup_spin

/-- The right action of the spin group on `P_SO(M)` is continuous. -/
theorem continuousSMul_spinAction :
    letI := spinAction o
    ContinuousSMul (spin (EuclideanSpace ℝ (Fin (finrank ℝ E))))ᵐᵒᵖ
      (OrientedOrthonormalFrameBundle o) :=
  letI := spinAction o
  ⟨continuous_turn.comp (continuous_snd.prodMk
    ((continuous_rotation _).comp (continuous_unop.comp continuous_fst)))⟩

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The matrix of the inner products of two frames at the same point depends continuously on the
frames. -/
theorem continuous_frameMatrix {Z : Type*} [TopologicalSpace Z]
    {p q : Z → OrientedOrthonormalFrameBundle o} (hp : Continuous p) (hq : Continuous q)
    (h : ∀ z, OrientedFrameBundle.proj (p z).1 = OrientedFrameBundle.proj (q z).1) :
    Continuous fun z => frameMatrix (p z) (q z) := by
  have hv : ∀ (r : Z → OrientedOrthonormalFrameBundle o), Continuous r → ∀ j,
      Continuous fun z => (r z).1.1.2 j := fun r hr j =>
    (continuous_apply j).comp (continuous_snd.comp (continuous_subtype_val.comp
      (continuous_subtype_val.comp hr)))
  refine continuous_matrix fun i j => Continuous.inner_bundle (F := E)
    (E := fun x : M => TangentSpace I x) (b := fun z => (p z).1.1.1) ?_ ?_
  · exact (hv p hp i).congr fun z => (OrientedFrameBundle.totalSpaceMk_vec (p z).1 i).symm
  · exact (hv q hq j).congr fun z => (mk_vec_eq (q z).1 (h z) j).symm

/-- The frames obtained from a local section of `P_SO(M)` by turning form an open map. -/
theorem isOpenMap_turn {U : Set M} (hU : IsOpen U) {s : U → OrientedOrthonormalFrameBundle o}
    (hs : Continuous s) (hsU : ∀ y, OrientedFrameBundle.proj (s y).1 = y) :
    IsOpenMap fun z : U × Matrix.specialOrthogonalGroup (Fin (finrank ℝ E)) ℝ =>
      turn (s z.1) z.2 := by
  let V : Set (OrientedOrthonormalFrameBundle o) := {q | OrientedFrameBundle.proj q.1 ∈ U}
  have hpc : Continuous fun q : OrientedOrthonormalFrameBundle o => OrientedFrameBundle.proj q.1 :=
    (map_continuous _).comp continuous_subtype_val
  have hV : IsOpen V := hU.preimage hpc
  let y : V → U := fun q => ⟨_, q.2⟩
  have hy : Continuous y := (hpc.comp continuous_subtype_val).subtype_mk _
  -- the inverse of the map, over the open set `V`
  let c : V → U × Matrix.specialOrthogonalGroup (Fin (finrank ℝ E)) ℝ := fun q =>
    (y q, ⟨frameMatrix (s (y q)) q.1, frameMatrix_mem _ _ (hsU _)⟩)
  have hc : Continuous c := hy.prodMk (Continuous.subtype_mk
    (continuous_frameMatrix (hs.comp hy) continuous_subtype_val fun q => hsU _) _)
  have hc1 : ∀ q, turn (s (c q).1) (c q).2 = q := fun q =>
    turn_frameMatrix _ _ (hsU _)
  have hc2 : ∀ z : U × Matrix.specialOrthogonalGroup (Fin (finrank ℝ E)) ℝ,
      ∃ h : turn (s z.1) z.2 ∈ V, c ⟨_, h⟩ = z := fun z => by
    have h1 : OrientedFrameBundle.proj (turn (s z.1) z.2).1 = z.1 := hsU z.1
    have h2 : turn (s z.1) z.2 ∈ V := by
      change OrientedFrameBundle.proj (turn (s z.1) z.2).1 ∈ U
      rw [h1]
      exact z.1.2
    have h3 : y ⟨_, h2⟩ = z.1 := Subtype.ext h1
    refine ⟨h2, Prod.ext h3 (Subtype.ext ?_)⟩
    change frameMatrix (s (y ⟨_, h2⟩)) (turn (s z.1) z.2) = z.2
    rw [h3, frameMatrix_turn]
  intro W hW
  have h1 : (fun z : U × Matrix.specialOrthogonalGroup (Fin (finrank ℝ E)) ℝ =>
      turn (s z.1) z.2) '' W = Subtype.val '' (c ⁻¹' W) := by
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨h, hcz⟩ := hc2 z
      exact ⟨⟨_, h⟩, by rwa [Set.mem_preimage, hcz], rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨c q, hq, hc1 q⟩
  rw [h1]
  exact hV.isOpenMap_subtype_val _ (hW.preimage hc)

/-- The spin group acts on the fibres of `P_SO(M)` transitively with the stabilisers `{1, -1}`, and
the topology of `P_SO(M)` is that of a principal bundle for the quotient group. -/
theorem isCentralQuotient_proj :
    letI := spinAction o
    IsCentralQuotient (spinSign (finrank ℝ E))
      fun p : OrientedOrthonormalFrameBundle o => OrientedFrameBundle.proj p.1 :=
  letI := spinAction o
  { injective := spinSign_injective _
    comm := fun ε g => commute_spinSign ε g
    smul_eq_iff := fun g p => by
      rw [← rotation_eq_one_iff_exists_spinSign]
      change turn p (rotation _ g) = p ↔ _
      refine ⟨fun h => Subtype.ext ?_, fun h => by rw [h, turn_one]⟩
      rw [← frameMatrix_turn p (rotation _ g), h, ← frameMatrix_turn p 1, turn_one]
    proj_eq_iff := fun p q => by
      refine ⟨fun h => ?_, ?_⟩
      · obtain ⟨A, hA⟩ := exists_turn_eq p q h
        obtain ⟨g, rfl⟩ := rotation_surjective _ A
        exact ⟨g, hA⟩
      · rintro ⟨g, rfl⟩
        rfl
    isOpenMap := fun U s hU hs hsU =>
      (isOpenMap_turn hU hs hsU).comp (IsOpenMap.id.prodMap (isOpenMap_rotation _)) }

end Riemannian

end FurtherNotions.SpinReduction
