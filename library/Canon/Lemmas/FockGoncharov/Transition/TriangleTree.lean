/-
The triangles of an ideal triangulation reached from an edge by reduced routes, and the flags at
their corners.
-/
import Canon.Lemmas.FockGoncharov.Atlas.CornerFlag
import Canon.Lemmas.FockGoncharov.Atlas.EdgeClass
import Canon.Lemmas.FockGoncharov.PositiveMonodromy
import Canon.Lemmas.FockGoncharov.Transition.EdgeFraction
import Canon.Lemmas.FockGoncharov.Transition.UniversalTurn
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# The tree of triangles

The triangles reached from the midpoint of a side by routes of bounded length without turning
steps form a finite polygon: each branch has a side through which it is entered, the class of the
route to it and, for the flags, the product of the transition matrices as a matrix of polynomials
in the coordinates.  The flags of a framed local system at the vertices of the polygon are the
images of one fixed flag under these polynomial matrices, the same for every system.

## Main definitions and statements

* `FockGoncharov.Branch`, `Branch.next`, `halfVertex`, `HalfNode`: the polygon.
* `FockGoncharov.branchFlags`: the flags at the corners of a branch.
-/

open Surface Matrix MvPolynomial
open scoped MatrixGroups

noncomputable section

namespace FockGoncharov

universe u v

variable {K : Type v} [Field K] {m : ℕ}

/-- A relation of two frames of triples of flags by a matrix gives one of their projective
classes. -/
theorem exists_projFrameOf_eq {g g' : Fin 3 → GL (Fin m) K} (hm : 0 < m)
    (hg : IsGenericFrames fun i => (g i : Matrix (Fin m) (Fin m) K))
    (hg' : IsGenericFrames fun i => (g' i : Matrix (Fin m) (Fin m) K)) {κ : K}
    {N : Matrix (Fin m) (Fin m) K}
    (h : frameMatrix (fun i => (g' i : Matrix (Fin m) (Fin m) K)) =
      κ • (N * frameMatrix fun i => (g i : Matrix (Fin m) (Fin m) K))) :
    ∃ hN : N.det ≠ 0, projFrameOf g' =
      ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero N hN) * projFrameOf g := by
  have h0 := det_frameMatrix_ne_zero hg
  have h1 := det_frameMatrix_ne_zero hg'
  have hN : N.det ≠ 0 := fun hd => by
    apply h1
    rw [h, Matrix.det_smul, Matrix.det_mul, hd, zero_mul, mul_zero]
  refine ⟨hN, ?_⟩
  rw [projFrameOf, dif_pos h1, projFrameOf, dif_pos h0, ← map_mul]
  exact frameMatrix_eq_smul (κ := κ) (by rw [Units.val_mul]; exact h) hm

/-- The vertex ratio of frames is the vertex function of their flags. -/
theorem frameVertexRatio_eq_vertexCoordinate (g : Fin 3 → GL (Fin m) K) {a b c : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (h : a + b + c = m) :
    frameVertexRatio (fun i => (g i : Matrix (Fin m) (Fin m) K)) a b c =
      vertexCoordinate (fun i => (g i : Flag K m)) ![a, b, c] := by
  rw [vertexCoordinate_eq_frameVertexRatio g ![a, b, c] (by simpa using h)
    fun i => by fin_cases i <;> simp <;> omega]
  rfl

variable {M : Type u} [TopologicalSpace M] {P : Finset M} {F E : Type}
  (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E) (σ : E → F × Fin 3) (m) (q₀ : F × Fin 3)

/-- The vertex coordinate read from a side of a triangle. -/
def vertexVar {R : Type*} [One R] (X : ChartIndex F E m → R) (q : F × Fin 3) (a b c : ℕ) : R :=
  if h : (fun j => ![a, b, c] (j - q.2)) ∈
      (Finset.Nat.antidiagonalTuple 3 m).filter fun a => ∀ i, a i ≠ 0 then
    X (.inl (q.1, ⟨_, h⟩)) else 1

open Classical in
/-- The edge coordinate read from a side. -/
def edgeVar {R : Type*} [One R] (X : ChartIndex F E m → R) (q : F × Fin 3) (n : ℕ) : R :=
  if h : n ∈ Finset.Ioo 0 m then
    if q = σ (T.side q.1 q.2) then X (.inr (T.side q.1 q.2, ⟨n, h⟩))
    else X (.inr (T.side q.1 q.2, ⟨m - n, by simp at h ⊢; omega⟩))
  else 1

/-- A branch of the tree of triangles: the side through which it is entered, the class of the
route to it, and the product of the transition matrices. -/
structure Branch where
  /-- The side through which the triangle is entered. -/
  side : F × Fin 3
  /-- The class of the route. -/
  cls : Path.Homotopic.Quotient (T.sideMid q₀) (T.sideMid side)
  /-- The transition to the frame of the side. -/
  mat : Matrix (Fin m) (Fin m) (MvPolynomial (ChartIndex F E m) ℤ)

variable {T σ m q₀}

/-- The transition to the frame of the side `side + i` of the triangle of a branch. -/
def Branch.exitMat (p : Branch m T q₀) : Fin 3 → Matrix (Fin m) (Fin m)
    (MvPolynomial (ChartIndex F E m) ℤ) :=
  ![p.mat, turnMatrix (vertexVar m X p.side) * p.mat,
    turnMatrix (vertexVar m X (p.side.1, p.side.2 + 1)) *
      (turnMatrix (vertexVar m X p.side) * p.mat)]

variable (σ) {mate : F × Fin 3 → F × Fin 3} (hmate : ∀ q, T.IsMate q (mate q))

/-- The first branch at the base side. -/
def rootBranch (m : ℕ) (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E) (q₀ : F × Fin 3) :
    Branch m T q₀ :=
  ⟨q₀, Path.Homotopic.Quotient.refl _, 1⟩

/-- The branch behind the side `side + b` of a branch. -/
def Branch.next (p : Branch m T q₀) (b : Fin 3) : Branch m T q₀ where
  side := mate (p.side.1, p.side.2 + b)
  cls := (p.cls.trans (T.segClass p.side.1 p.side.2 (p.side.2 + b))).cast rfl
    (T.sideMid_eq (hmate (p.side.1, p.side.2 + b)).1 (hmate (p.side.1, p.side.2 + b)).2).symm
  mat := crossMatrix (edgeVar m T σ X (p.side.1, p.side.2 + b)) * p.exitMat b

/-- The vertices of the polygon behind a branch with triangles to the depth `n`, from the end of
its side to the beginning. -/
def halfVertex {α : Type*} (φ : Branch m T q₀ → Fin 3 → α) : ℕ → Branch m T q₀ → ℕ → α
  | 0, p, k => if k = 0 then φ p 1 else φ p 0
  | n + 1, p, k =>
    if k ≤ 2 ^ n then halfVertex φ n (p.next σ hmate 1) k
    else halfVertex φ n (p.next σ hmate 2) (k - 2 ^ n)

/-- The branch `p'` is a triangle of the polygon behind `p`, with corners at the vertices `w`. -/
def HalfNode : ℕ → Branch m T q₀ → Branch m T q₀ → (Fin 3 → ℕ) → Prop
  | 0, _, _, _ => False
  | n + 1, p, p', w =>
    (p' = p ∧ w = ![2 ^ (n + 1), 0, 2 ^ n]) ∨ HalfNode n (p.next σ hmate 1) p' w ∨
      ∃ w', HalfNode n (p.next σ hmate 2) p' w' ∧ w = fun i => w' i + 2 ^ n

/-- The flags at the corners of the triangle of a branch, in the fibre at the base point. -/
def branchFlags (L : FramedLocalSystem K m P) (G : F → Fin 3 → Flag K m) (p : Branch m T q₀) :
    Fin 3 → Flag K m := fun i =>
  (classTransport L.localSystem p.cls)⁻¹ •
    classTransport L.localSystem (T.faceClass p.side.1 triangleCentre (triangleMid p.side.2)) •
      G p.side.1 (p.side.2 + i)

variable {σ} {L : FramedLocalSystem K m P} {G : F → Fin 3 → Flag K m}
  {x : ChartIndex F E m → K}

theorem isGenericTriple_branchFlags (hgen : ∀ f, IsGenericTriple (G f)) (p : Branch m T q₀) :
    IsGenericTriple (branchFlags L G p) := by
  unfold branchFlags
  simp only [smul_smul]
  exact isGenericTriple_smul (IsGenericTriple.rotate (hgen _) _) _

variable [T2Space M] (hσ : ∀ e, T.side (σ e).1 (σ e).2 = e)
  (hG : ∀ f i, IsCornerFlag T L f i triangleCentre (G f i))

omit [T2Space M] in
include hG in
/-- The flag at a corner seen from the midpoint of a side. -/
theorem isCornerFlag_side (q : F × Fin 3) (i : Fin 3) :
    IsCornerFlag T L q.1 (q.2 + i) (triangleMid q.2)
      (classTransport L.localSystem (T.faceClass q.1 triangleCentre (triangleMid q.2)) •
        G q.1 (q.2 + i)) :=
  (hG q.1 (q.2 + i)).move _

include hG in
/-- The two corners that a branch shares with the triangle before it. -/
theorem branchFlags_next (p : Branch m T q₀) (b : Fin 3) :
    branchFlags L G (p.next σ hmate b) 0 = branchFlags L G p (b + 1) ∧
      branchFlags L G (p.next σ hmate b) 1 = branchFlags L G p b := by
  obtain ⟨⟨f, k⟩, ψ, W⟩ := p
  have hm : T.IsMate (f, k + b) (mate (f, k + b)) := hmate _
  have key : ∀ (i j : Fin 3) (A B : Flag K m),
      A = classTransport L.localSystem (T.faceClass f triangleCentre (triangleMid (k + b))) •
        G f i →
      B = classTransport L.localSystem (T.faceClass (mate (f, k + b)).1 triangleCentre
        (triangleMid (mate (f, k + b)).2)) • G (mate (f, k + b)).1 j → A = B →
      (classTransport L.localSystem ((ψ.trans (T.segClass f k (k + b))).cast rfl
        (T.sideMid_eq hm.1 hm.2).symm))⁻¹ • B =
      (classTransport L.localSystem ψ)⁻¹ •
        classTransport L.localSystem (T.faceClass f triangleCentre (triangleMid k)) • G f i := by
    rintro i j A B hA hB rfl
    rw [classTransport_cast, classTransport_trans, _root_.mul_inv_rev, mul_smul]
    congr 1
    rw [hA, inv_smul_eq_iff, smul_smul]
    congr 1
    exact (congrArg _ (T.faceClass_trans f _ _ _).symm).trans (classTransport_trans _ _ _)
  refine ⟨?_, ?_⟩
  · simp only [branchFlags, Branch.next, add_zero]
    refine key _ _ _ _ rfl rfl ?_
    have hA := isCornerFlag_side hG (f, k + b) 1
    have hB := isCornerFlag_side hG (mate (f, k + b)) 0
    simp only [add_zero] at hB
    rw [show k + (b + 1) = k + b + 1 by abel]
    exact (hB.eq_of_isMate hm.symm hA).symm
  · simp only [branchFlags, Branch.next]
    refine key _ _ _ _ rfl rfl ?_
    have hA := isCornerFlag_side hG (f, k + b) 0
    have hB := isCornerFlag_side hG (mate (f, k + b)) 1
    simp only [add_zero] at hA
    exact hA.eq_of_isMate hm hB

variable (hgen : ∀ f, IsGenericTriple (G f))
  (hX : ∀ f a, x (.inl (f, a)) = vertexCoordinate (G f) a) (hL : HasCoordinates T σ L x)

omit [T2Space M] in
include hgen hX in
/-- The vertex ratios of the flags of a branch are the vertex coordinates. -/
theorem vertexCoordinate_side (q : F × Fin 3) (A : PGL(m, K)) {a b c : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (h : a + b + c = m) (g : Fin 3 → GL (Fin m) K)
    (hg : ∀ i, (g i : Flag K m) = A • G q.1 (q.2 + i)) :
    frameVertexRatio (fun i => (g i : Matrix (Fin m) (Fin m) K)) a b c =
      vertexVar m x q a b c := by
  obtain ⟨f, k⟩ := q
  obtain ⟨A, rfl⟩ := ProjGenLinGroup.mk_surjective A
  choose e he using fun i => QuotientGroup.mk_surjective (G f i)
  have hmem : (fun j => ![a, b, c] (j - k)) ∈
      (Finset.Nat.antidiagonalTuple 3 m).filter fun a => ∀ i, a i ≠ 0 := by
    rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_three]
    fin_cases k
    all_goals exact ⟨by simp; omega, fun i => by fin_cases i <;> simp <;> omega⟩
  rw [vertexVar, dif_pos hmem, hX f ⟨_, hmem⟩, frameVertexRatio_eq_vertexCoordinate g ha hb hc h,
    funext hg]
  have hA : (fun i => ProjGenLinGroup.mk A • G f (k + i)) =
      fun i => ((A * e (k + i) : GL (Fin m) K) : Flag K m) := funext fun i => by
    rw [← he (k + i)]
    rfl
  have hG' : G f = fun i => (e i : Flag K m) := funext fun i => (he i).symm
  rw [hA, hG']
  simp only [vertexCoordinate_mk, HigherTeichmuller.vertexXRatio]
  have hw : ∀ w : Fin 3 → ℕ, w 0 + w 1 + w 2 = m →
      HigherTeichmuller.wedgeMinor (HigherTeichmuller.colFrames fun i => A * e (k + i)) w =
        (A : Matrix (Fin m) (Fin m) K).det *
          HigherTeichmuller.wedgeMinor (HigherTeichmuller.colFrames fun i => e (k + i)) w :=
    fun w _ => HigherTeichmuller.wedgeMinor_mul_left A _ w
  have hdet : (A : Matrix (Fin m) (Fin m) K).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).1 A.isUnit).ne_zero
  have hgen' : IsGenericFrames fun i => (e i : Matrix (Fin m) (Fin m) K) := by
    rw [isGenericFrames_iff, ← hG']
    exact hgen f
  have e1 : frameVertexRatio (fun i => ((A * e (k + i) : GL (Fin m) K) :
      Matrix (Fin m) (Fin m) K)) a b c =
      frameVertexRatio (fun i => (e (k + i) : Matrix (Fin m) (Fin m) K)) a b c := by
    simp only [frameVertexRatio]
    have : ∀ x y z, x + y + z = m → frameMinor (fun i => ((A * e (k + i) : GL (Fin m) K) :
        Matrix (Fin m) (Fin m) K)) x y z = (A : Matrix (Fin m) (Fin m) K).det *
          frameMinor (fun i => (e (k + i) : Matrix (Fin m) (Fin m) K)) x y z := fun x y z hs => by
      have h1 := hw ![x, y, z] (by simpa using hs)
      rwa [wedgeMinor_three _ _ (by simpa using hs), wedgeMinor_three _ _ (by simpa using hs)]
        at h1
    rw [this _ _ _ (by omega), this _ _ _ (by omega), this _ _ _ (by omega),
      this _ _ _ (by omega), this _ _ _ (by omega), this _ _ _ (by omega)]
    field_simp
  have e2 := frameVertexRatio_eq_vertexCoordinate (fun i => A * e (k + i)) ha hb hc h
  rw [vertexCoordinate_mk] at e2
  refine e2.symm.trans (e1.trans ?_)
  have rot : ∀ (g : Fin 3 → GL (Fin m) K) {x y z : ℕ}, 1 ≤ x → 1 ≤ y → 1 ≤ z → x + y + z = m →
      frameVertexRatio (fun i => (g (1 + i) : Matrix (Fin m) (Fin m) K)) y z x =
        frameVertexRatio (fun i => (g i : Matrix (Fin m) (Fin m) K)) x y z := by
    intro g x y z hx hy hz hs
    rw [← frameVertexRatio_rotateFrames (fun i => (g i : Matrix (Fin m) (Fin m) K)) hx hy hz hs]
    congr 1
    funext i
    rw [rotateFrames, add_comm]
  have last := fun {x y z : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 1 ≤ z) (hs : x + y + z = m) =>
    (frameVertexRatio_eq_vertexCoordinate e hx hy hz hs).trans (vertexCoordinate_mk e _)
  fin_cases k
  · refine Eq.trans ?_ ((last ha hb hc h).trans (congrArg _ ?_))
    · simp
    · funext i; fin_cases i <;> rfl
  · refine (rot e hc ha hb (by omega)).trans ((last hc ha hb (by omega)).trans (congrArg _ ?_))
    funext i; fin_cases i <;> rfl
  · have r1 := rot (fun i => e (1 + i)) hc ha hb (by omega)
    simp only [← add_assoc] at r1
    refine r1.trans ((rot e hb hc ha (by omega)).trans
      ((last hb hc ha (by omega)).trans (congrArg _ ?_)))
    funext i; fin_cases i <;> rfl

include hmate hσ hG hL in
/-- The edge fraction at a side is the edge coordinate. -/
theorem frameEdgeFraction_side (q : F × Fin 3) (A : PGL(m, K)) {a b : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) (h : a + b = m) (g : Fin 4 → GL (Fin m) K)
    (h0 : (g 0 : Flag K m) = A •
      classTransport L.localSystem (T.faceClass q.1 triangleCentre (triangleMid q.2)) • G q.1 q.2)
    (h1 : (g 1 : Flag K m) = A • classTransport L.localSystem
      (T.faceClass (mate q).1 triangleCentre (triangleMid (mate q).2)) •
        G (mate q).1 ((mate q).2 + 2))
    (h2 : (g 2 : Flag K m) = A • classTransport L.localSystem
      (T.faceClass q.1 triangleCentre (triangleMid q.2)) • G q.1 (q.2 + 1))
    (h3 : (g 3 : Flag K m) = A • classTransport L.localSystem
      (T.faceClass q.1 triangleCentre (triangleMid q.2)) • G q.1 (q.2 + 2)) :
    frameEdgeFraction (g 0 : Matrix (Fin m) (Fin m) K) (g 1) (g 2) (g 3) a b =
      edgeVar m T σ x q a := by
  obtain ⟨A, rfl⟩ := ProjGenLinGroup.mk_surjective A
  set e := T.side q.1 q.2 with he
  obtain ⟨-, g₀, l₀, hside, hne, Q, q0, q1, q2, q3, hval⟩ := hL.2 e
  have hsm : T.IsMate (σ e) (g₀, l₀) := ⟨Ne.symm hne, (hσ e).trans hside.symm⟩
  have cf := isCornerFlag_side (G := G) hG
  have hzero : ∀ s : F × Fin 3, IsCornerFlag T L s.1 s.2 (triangleMid s.2)
      (classTransport L.localSystem (T.faceClass s.1 triangleCentre (triangleMid s.2)) •
        G s.1 s.2) := fun s => by
    have := cf s 0
    simp only [add_zero] at this
    exact this
  have hq0 := q0.unique (hzero (σ e))
  have hq1 := q1.unique (cf (g₀, l₀) 2)
  have hq2 := q2.unique (cf (σ e) 1)
  have hq3 := q3.unique (cf (σ e) 2)
  have hn : a ∈ Finset.Ioo 0 m := Finset.mem_Ioo.2 ⟨ha, by omega⟩
  have hscal : ∀ (Q' : Fin 4 → Flag K m) (r : Fin 4 → GL (Fin m) K) (n : ℕ),
      (∀ i, (r i : Flag K m) = ProjGenLinGroup.mk A • Q' i) →
        edgeCoordinate (fun i => (r i : Flag K m)) n = edgeCoordinate Q' n := by
    intro Q' r n hr
    choose s hs using fun i => QuotientGroup.mk_surjective (Q' i)
    obtain rfl : Q' = fun i => (s i : Flag K m) := funext fun i => (hs i).symm
    have hr' : (fun i => (r i : Flag K m)) = fun i => ((A * s i : GL (Fin m) K) : Flag K m) :=
      funext fun i => (hr i).trans rfl
    rw [hr', edgeCoordinate_mk, edgeCoordinate_mk, HigherTeichmuller.edgeXRatio,
      HigherTeichmuller.edgeXRatio]
    simp only [HigherTeichmuller.wedgeMinor_mul_left]
    have hdet : (A : Matrix (Fin m) (Fin m) K).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det _).1 A.isUnit).ne_zero
    field_simp
  rcases T.side_le_two (σ e) q (g₀, l₀) (hσ e) (he.symm.trans hside.symm) with hq | hq | hq
  · rw [edgeVar, dif_pos hn, if_pos hq.symm]
    have hm' : mate q = (g₀, l₀) := (hmate q).unique (hq ▸ hsm)
    have hQ : ∀ i, (g i : Flag K m) = ProjGenLinGroup.mk A • Q i := fun i =>
      match i with
      | 0 => h0.trans (by rw [hq0, hq])
      | 1 => h1.trans (by rw [hq1, hm'])
      | 2 => h2.trans (by rw [hq2, hq])
      | 3 => h3.trans (by rw [hq3, hq])
    rw [frameEdgeFraction_eq_edgeCoordinate g ha hb h, hscal Q g a hQ]
    exact (hval ⟨a, hn⟩).symm
  · subst hq
    rw [edgeVar, dif_pos hn, if_neg fun h' => hne h']
    have hm' : mate (g₀, l₀) = σ e := (hmate _).unique hsm.symm
    rw [← frameEdgeFraction_comm _ _ _ _ ha hb h]
    refine (frameEdgeFraction_eq_edgeCoordinate ![g 2, g 3, g 0, g 1] hb ha (by omega)).trans ?_
    have hQ : ∀ i, ((![g 2, g 3, g 0, g 1] i : GL (Fin m) K) : Flag K m) =
        ProjGenLinGroup.mk A • Q i := by
      have e0 : classTransport L.localSystem (T.faceClass g₀ triangleCentre (triangleMid l₀)) •
          G g₀ (l₀ + 1) = Q 0 := by
        rw [hq0]
        exact ((hzero (σ e)).eq_of_isMate hsm (cf (g₀, l₀) 1)).symm
      have e2 : classTransport L.localSystem (T.faceClass g₀ triangleCentre (triangleMid l₀)) •
          G g₀ l₀ = Q 2 := by
        rw [hq2]
        exact (hzero (g₀, l₀)).eq_of_isMate hsm.symm (cf (σ e) 1)
      exact fun i =>
        match i with
        | 0 => h2.trans (by rw [e0])
        | 1 => h3.trans (by rw [hq1])
        | 2 => h0.trans (by rw [e2])
        | 3 => h1.trans (by rw [hq3, hm'])
    rw [hscal Q _ b hQ]
    refine (hval ⟨b, Finset.mem_Ioo.2 ⟨hb, by omega⟩⟩).symm.trans ?_
    congr 3
    exact Subtype.ext (by simp; omega)
  · exact absurd hq.symm hne

/-- The homomorphism of the polynomials that takes the variables to the coordinates. -/
def coordHom (x : ChartIndex F E m → K) : MvPolynomial (ChartIndex F E m) ℤ →+* K :=
  MvPolynomial.eval₂Hom (Int.castRingHom K) x

omit [TopologicalSpace M] [T2Space M] in
theorem coordHom_vertexVar (q : F × Fin 3) (a b c : ℕ) :
    coordHom x (vertexVar m (X : _ → MvPolynomial (ChartIndex F E m) ℤ) q a b c) =
      vertexVar m x q a b c := by
  simp only [vertexVar]
  split_ifs <;> simp [coordHom]

omit [T2Space M] in
theorem coordHom_edgeVar (q : F × Fin 3) (n : ℕ) :
    coordHom x (edgeVar m T σ (X : _ → MvPolynomial (ChartIndex F E m) ℤ) q n) =
      edgeVar m T σ x q n := by
  simp only [edgeVar]
  split_ifs <;> simp [coordHom]

/-- The frame at the side `side + i` of a branch is the image of the frame `R₀` at the base by
the matrix of the branch. -/
def Branch.IsFramed (L : FramedLocalSystem K m P) (G : F → Fin 3 → Flag K m)
    (x : ChartIndex F E m → K) (R₀ : PGL(m, K)) (p : Branch m T q₀) (i : Fin 3) : Prop :=
  ∃ h : ((p.exitMat i).map (coordHom x)).det ≠ 0,
    projFrame (fun j => branchFlags L G p (i + j)) =
      ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero _ h) * R₀

theorem mk_mkOfDetNeZero_mul {N A : Matrix (Fin m) (Fin m) K} (hN : N.det ≠ 0) (hA : A.det ≠ 0) :
    ∃ h : (N * A).det ≠ 0, ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero N hN) *
      ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero A hA) =
        ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero (N * A) h) := by
  refine ⟨by rw [Matrix.det_mul]; exact mul_ne_zero hN hA, ?_⟩
  rw [← map_mul]
  exact congrArg _ (Units.ext rfl)

omit [T2Space M] in
include hgen hX in
/-- The turn inside the triangle of a branch. -/
theorem Branch.IsFramed.turn (hm : 0 < m) {R₀ : PGL(m, K)} {p : Branch m T q₀} {i : Fin 3}
    (hi : i = 0 ∨ i = 1) (h : p.IsFramed L G x R₀ i) : p.IsFramed L G x R₀ (i + 1) := by
  obtain ⟨h0, h⟩ := h
  choose g hg using fun j => QuotientGroup.mk_surjective (branchFlags L G p (i + j))
  have hgen0 : IsGenericFrames fun j => (g j : Matrix (Fin m) (Fin m) K) := by
    rw [isGenericFrames_iff, funext hg]
    exact (isGenericTriple_branchFlags hgen p).rotate i
  obtain ⟨κ, -, hκ⟩ := frameMatrix_rotateFrames hgen0 hm
    (X := vertexVar m x (p.side.1, p.side.2 + i)) fun a b c ha hb hc hs =>
      vertexCoordinate_side hgen hX (p.side.1, p.side.2 + i)
        ((classTransport L.localSystem p.cls)⁻¹ *
          classTransport L.localSystem (T.faceClass p.side.1 triangleCentre
            (triangleMid p.side.2))) ha hb hc hs g fun j => by
        rw [hg, branchFlags, mul_smul, add_assoc]
  have e : rotateFrames (fun j => (g j : Matrix (Fin m) (Fin m) K)) =
      fun j => ((g (j + 1) : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) := rfl
  rw [e] at hκ
  obtain ⟨hN, hN'⟩ := exists_projFrameOf_eq hm hgen0 (e ▸ hgen0.rotate) hκ
  obtain ⟨h1, h2⟩ := mk_mkOfDetNeZero_mul hN h0
  have e2 : (p.exitMat (i + 1)).map (coordHom x) =
      turnMatrix (vertexVar m x (p.side.1, p.side.2 + i)) *
        (p.exitMat i).map (coordHom x) := by
    rw [← funext₃ (coordHom_vertexVar (x := x) (p.side.1, p.side.2 + i)), ← map_turnMatrix,
      ← Matrix.map_mul]
    congr 1
    rcases hi with rfl | rfl <;> simp [Branch.exitMat]
  have e3 : (fun j => branchFlags L G p (i + 1 + j)) = fun j => (g (j + 1) : Flag K m) :=
    funext fun j => by rw [hg, add_assoc, add_comm 1 j]
  unfold Branch.IsFramed
  rw [e3, projFrame_mk _ hm (e ▸ hgen0.rotate), hN', ← projFrame_mk g hm hgen0, funext hg, h,
    ← mul_assoc, h2]
  exact ⟨e2 ▸ h1, by simp only [e2]⟩

include hmate hσ hG hgen hL in
/-- The crossing to the triangle behind a side of a branch. -/
theorem Branch.IsFramed.next (hm : 0 < m) {R₀ : PGL(m, K)} {p : Branch m T q₀} {b : Fin 3}
    (h : p.IsFramed L G x R₀ b) : (p.next σ hmate b).IsFramed L G x R₀ 0 := by
  obtain ⟨h0, h⟩ := h
  choose g hg using fun j => QuotientGroup.mk_surjective (branchFlags L G p (b + j))
  obtain ⟨t, ht⟩ := QuotientGroup.mk_surjective (branchFlags L G (p.next σ hmate b) 2)
  obtain ⟨e0, e1⟩ := branchFlags_next (σ := σ) (G := G) hmate hG p b
  have hgen0 : IsGenericFrames fun j => (g j : Matrix (Fin m) (Fin m) K) := by
    rw [isGenericFrames_iff, funext hg]
    exact (isGenericTriple_branchFlags hgen p).rotate b
  have ht' : (fun j => ((![g 1, g 0, t] j : GL (Fin m) K) : Flag K m)) =
      branchFlags L G (p.next σ hmate b) := by
    funext j
    fin_cases j
    · exact (hg 1).trans e0.symm
    · exact (hg 0).trans ((by rw [add_zero]; exact e1.symm))
    · exact ht
  have e3 : (fun j => (![g 1, g 0, t] j : Matrix (Fin m) (Fin m) K)) =
      ![(g 1 : Matrix (Fin m) (Fin m) K), (g 0 : Matrix (Fin m) (Fin m) K),
        (t : Matrix (Fin m) (Fin m) K)] := by
    funext j
    fin_cases j <;> rfl
  have hgen1 : IsGenericFrames fun j => (![g 1, g 0, t] j : Matrix (Fin m) (Fin m) K) := by
    rw [isGenericFrames_iff, ht']
    exact isGenericTriple_branchFlags hgen _
  set A := (classTransport L.localSystem (p.next σ hmate b).cls)⁻¹
  have hA : ∀ j, branchFlags L G p j = A • classTransport L.localSystem
      (T.faceClass p.side.1 triangleCentre (triangleMid (p.side.2 + b))) •
        G p.side.1 (p.side.2 + j) := fun j => by
    simp only [branchFlags, A, Branch.next]
    rw [classTransport_cast, classTransport_trans, _root_.mul_inv_rev, mul_smul]
    congr 1
    rw [eq_inv_smul_iff, smul_smul]
    congr 1
    exact ((congrArg _ (T.faceClass_trans p.side.1 _ _ _).symm).trans
      (classTransport_trans _ _ _)).symm
  obtain ⟨κ, -, hκ⟩ := frameMatrix_crossing_of_edgeFraction (t := (t : Matrix (Fin m) (Fin m) K))
    (x := edgeVar m T σ x (p.side.1, p.side.2 + b)) hgen0 (e3 ▸ hgen1) hm fun a c ha hc hs =>
      frameEdgeFraction_side (mate := mate) hmate hσ hG hL (p.side.1, p.side.2 + b) A ha hc hs
        ![g 0, t, g 1, g 2] ((hg 0).trans (by rw [hA, add_zero]))
        (ht.trans rfl)
        ((hg 1).trans (by rw [hA, add_assoc])) ((hg 2).trans (by rw [hA, add_assoc]))
  rw [← e3] at hκ
  obtain ⟨hN, hN'⟩ := exists_projFrameOf_eq hm hgen0 hgen1 hκ
  obtain ⟨h1, h2⟩ := mk_mkOfDetNeZero_mul hN h0
  have e4 : ((p.next σ hmate b).exitMat 0).map (coordHom x) =
      crossMatrix (edgeVar m T σ x (p.side.1, p.side.2 + b)) *
        (p.exitMat b).map (coordHom x) := by
    rw [← funext (coordHom_edgeVar (σ := σ) (x := x) (p.side.1, p.side.2 + b)),
      ← map_crossMatrix, ← Matrix.map_mul]
    rfl
  unfold Branch.IsFramed
  simp only [zero_add]
  rw [← ht', projFrame_mk _ hm hgen1, hN', ← projFrame_mk g hm hgen0, funext hg, h,
    ← mul_assoc, h2]
  exact ⟨e4 ▸ h1, by simp only [e4]⟩

omit [T2Space M] in
include hgen hX in
/-- All frames of the polygon behind a framed branch are framed. -/
theorem Branch.IsFramed.all (hm : 0 < m) {R₀ : PGL(m, K)} {p : Branch m T q₀}
    (h : p.IsFramed L G x R₀ 0) (i : Fin 3) : p.IsFramed L G x R₀ i := by
  have h1 : p.IsFramed L G x R₀ (0 + 1) := h.turn hgen hX hm (Or.inl rfl)
  rw [zero_add] at h1
  have h2 : p.IsFramed L G x R₀ (1 + 1) := h1.turn hgen hX hm (Or.inr rfl)
  have key : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 1 + 1 := by decide
  rcases key i with rfl | rfl | rfl
  exacts [h, h1, h2]

omit [T2Space M] in
include hgen in
/-- A framed corner has the flag given by the matrix of its side. -/
theorem Branch.IsFramed.flag_eq (hm : 0 < m) {R₀ : PGL(m, K)} {p : Branch m T q₀} {i : Fin 3}
    (h : p.IsFramed L G x R₀ i) :
    ∃ hA : ((p.exitMat i).adjugate.map (coordHom x)).det ≠ 0, branchFlags L G p i =
      R₀⁻¹ • ((GeneralLinearGroup.mkOfDetNeZero _ hA : GL (Fin m) K) : Flag K m) := by
  obtain ⟨h0, h⟩ := h
  set N := (p.exitMat i).map (coordHom x) with hN
  have e : (p.exitMat i).adjugate.map (coordHom x) = N.adjugate :=
    RingHom.map_adjugate (coordHom x) _
  have hA : N.adjugate.det ≠ 0 := by
    rw [Matrix.det_adjugate]
    exact pow_ne_zero _ h0
  have h1 := (projFrame_smul_first
    ((isGenericTriple_branchFlags hgen p).rotate i : IsGenericTriple
      fun j => branchFlags L G p (i + j)) hm).1
  simp only [add_zero] at h1
  rw [h, mul_smul] at h1
  refine ⟨e ▸ hA, ?_⟩
  simp only [e]
  rw [eq_inv_smul_iff, eq_inv_smul_iff.2 h1, inv_smul_eq_iff]
  show _ = ((GeneralLinearGroup.mkOfDetNeZero N h0 * GeneralLinearGroup.mkOfDetNeZero _ hA :
    GL (Fin m) K) : Flag K m)
  rw [show GeneralLinearGroup.mkOfDetNeZero N h0 * GeneralLinearGroup.mkOfDetNeZero _ hA =
    GeneralLinearGroup.scalar (Fin m) (Units.mk0 N.det h0) from Units.ext (by
      show N * N.adjugate = _
      rw [Matrix.mul_adjugate, GeneralLinearGroup.coe_scalar]
      ext a c
      simp [Matrix.diagonal, Matrix.one_apply])]
  refine QuotientGroup.eq.2 ?_
  rw [inv_one, one_mul]
  show ((GeneralLinearGroup.scalar (Fin m) (Units.mk0 N.det h0) : GL (Fin m) K) :
    Matrix (Fin m) (Fin m) K).BlockTriangular id
  rw [GeneralLinearGroup.coe_scalar]
  exact Matrix.blockTriangular_diagonal _

end FockGoncharov
