/-
The chains of the spine of the universal covering and the flags of lifted tetrahedra.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Lifted.EdgeLabels
import Canon.Lemmas.Triangulation.UniversalChains.Lifted

/-!
# The spine over the group ring

The spine has a vertex in every tetrahedron, an edge through every face and a disc across every
edge; with the labels of the wedges this gives a complex of based free modules over the group ring
of the fundamental group.  A lifted flag of a tetrahedron has a cell in each of the dimensions one,
two, three and so three nodes among the lifted vertices of the spine, three chains between them
and a multiple of a disc that they bound.

* `TuraevViro.GluedTetrahedra.spineMatrix`: the differentials over the group ring.
* `TuraevViro.GluedTetrahedra.flagPoint`, `flagEdge`, `flagDisc`: the chains of a flag.
* `TuraevViro.GluedTetrahedra.spineMatrix_mulVec_flagEdge`,
  `spineMatrix_mulVec_flagDisc`: their boundaries.
-/

noncomputable section

open Function Equiv
open scoped Classical

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The cells of the spine in each dimension. -/
abbrev SpineCell : ℕ → Type
  | 0 => T.Tet
  | 1 => T.Face
  | 2 => T.Edge
  | _ + 3 => Empty

instance : ∀ n, Fintype (T.SpineCell n)
  | 0 => T.fintypeTet
  | 1 => T.fintypeFace
  | 2 => inferInstanceAs (Fintype T.Edge)
  | _ + 3 => inferInstanceAs (Fintype Empty)

variable (x₀ : M)

/-- The group ring of the fundamental group. -/
abbrev LoopRing : Type _ := MonoidAlgebra ℤ (FundamentalGroup M x₀)

/-- A lifted flag: a tetrahedron, an ordering of its vertices and the lift. -/
abbrev LiftedFlag : Type _ := T.Tet × Perm (Fin 4) × FundamentalGroup M x₀

variable {T x₀}

/-- A chain translated by an element of the fundamental group. -/
def translate {ι : Type*} (y : ι → LoopRing x₀) (g : FundamentalGroup M x₀) : ι → LoopRing x₀ :=
  fun p => y p * MonoidAlgebra.single g 1

theorem translate_single {ι : Type*} [DecidableEq ι] (x : ι) (a g : FundamentalGroup M x₀)
    (m : ℤ) : translate (Pi.single x (MonoidAlgebra.single a m) : ι → LoopRing x₀) g =
      Pi.single x (MonoidAlgebra.single (a * g) m) := by
  funext p
  by_cases hp : p = x
  · subst hp
    simp [translate, MonoidAlgebra.single_mul_single]
  · simp [translate, hp]

theorem translate_translate {ι : Type*} (y : ι → LoopRing x₀) (a g : FundamentalGroup M x₀) :
    translate (translate y a) g = translate y (a * g) := by
  funext p
  simp [translate, mul_assoc, MonoidAlgebra.single_mul_single]

theorem translate_sum {ι κ : Type*} (S : Finset κ) (y : κ → ι → LoopRing x₀)
    (g : FundamentalGroup M x₀) :
    translate (∑ i ∈ S, y i) g = ∑ i ∈ S, translate (y i) g := by
  funext p
  simp [translate, Finset.sum_mul]

theorem mulVec_translate {ι κ : Type*} [Fintype κ] (A : Matrix ι κ (LoopRing x₀))
    (y : κ → LoopRing x₀) (g : FundamentalGroup M x₀) :
    A.mulVec (translate y g) = translate (A.mulVec y) g := by
  funext p
  simp [translate, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

theorem translate_zero {ι : Type*} (g : FundamentalGroup M x₀) :
    translate (0 : ι → LoopRing x₀) g = 0 := by
  funext p
  simp [translate]

theorem translate_add {ι : Type*} (y z : ι → LoopRing x₀) (g : FundamentalGroup M x₀) :
    translate (y + z) g = translate y g + translate z g := by
  funext p
  simp [translate, add_mul]

theorem translate_sub {ι : Type*} (y z : ι → LoopRing x₀) (g : FundamentalGroup M x₀) :
    translate (y - z) g = translate y g - translate z g := by
  funext p
  simp [translate, sub_mul]

theorem translate_one {ι : Type*} (y : ι → LoopRing x₀) : translate y 1 = y := by
  funext p
  simp only [translate, show (MonoidAlgebra.single (1 : FundamentalGroup M x₀) (1 : ℤ)) = 1 from
    MonoidAlgebra.one_def.symm, mul_one]

variable (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)) (h : T.IsOrientedIdeal)

/-- A lifted vertex of the spine as a chain. -/
def spinePoint (t : T.Tet) (g : FundamentalGroup M x₀) : T.SpineCell 0 → LoopRing x₀ :=
  Pi.single t (MonoidAlgebra.single g 1)

/-- The lifted edge of the spine through a face, out of the lift `g` of its first tetrahedron. -/
def spineEdge (f : T.Face) (g : FundamentalGroup M x₀) (a : ℤ) : T.SpineCell 1 → LoopRing x₀ :=
  Pi.single f (MonoidAlgebra.single g a)

/-- The path in the spine from a wedge at the middle of an edge to the next. -/
def stepChain (s : T.Wedge) : T.SpineCell 1 → LoopRing x₀ :=
  if (T.side.symm (s.1, s.2.1 2)).2
  then spineEdge (T.side.symm (s.1, s.2.1 2)).1 (wedgeLabel γ h (nextWedge h s)) (-1)
  else spineEdge (T.side.symm (s.1, s.2.1 2)).1 (wedgeLabel γ h s) 1

/-- The path along the first `n` steps of the cycle of an edge. -/
def arcChain (e : T.Edge) (n : ℕ) : T.SpineCell 1 → LoopRing x₀ :=
  ∑ i ∈ Finset.range n, stepChain γ h ((nextWedge h)^[i] (repWedge e))

/-- The differentials of the spine over the group ring; rows are targets. -/
def spineMatrix : ∀ n, Matrix (T.SpineCell n) (T.SpineCell (n + 1)) (LoopRing x₀)
  | 0 => Matrix.of fun t f =>
      (spinePoint (T.side (f, true)).1 (T.crossingLoop γ f) -
        spinePoint (T.side (f, false)).1 1 : T.SpineCell 0 → LoopRing x₀) t
  | 1 => Matrix.of fun f e => arcChain γ h e (edgeLength h e) f
  | _ + 2 => 0

theorem translate_spinePoint (t : T.Tet) (a g : FundamentalGroup M x₀) :
    translate (spinePoint t a) g = spinePoint t (a * g) :=
  translate_single t a g 1

theorem translate_spineEdge (f : T.Face) (b g : FundamentalGroup M x₀) (a : ℤ) :
    translate (spineEdge f b a) g = spineEdge f (b * g) a :=
  translate_single f b g a

/-- The boundary of a lifted edge. -/
theorem spineMatrix_mulVec_spineEdge (f : T.Face) (g : FundamentalGroup M x₀) (a : ℤ) :
    (spineMatrix γ h 0).mulVec (spineEdge f g a) =
      a • (spinePoint (T.side (f, true)).1 (T.crossingLoop γ f * g) -
        spinePoint (T.side (f, false)).1 g) := by
  have h1 : spineEdge f g a = a • translate (spineEdge f 1 1) g := by
    funext p
    rw [translate_spineEdge, one_mul]
    simp only [spineEdge, Pi.smul_apply, Pi.single_apply]
    split_ifs <;> simp [MonoidAlgebra.smul_single]
  have h2 : (spineMatrix γ h 0).mulVec (spineEdge f 1 1) =
      spinePoint (T.side (f, true)).1 (T.crossingLoop γ f) -
        spinePoint (T.side (f, false)).1 1 := by
    refine (congrArg _ ?_).trans ((Matrix.mulVec_single_one (spineMatrix γ h 0) f).trans rfl)
    rw [spineEdge, MonoidAlgebra.one_def]
  rw [h1, Matrix.mulVec_smul, mulVec_translate, h2, translate_sub, translate_spinePoint,
    translate_spinePoint, one_mul]

/-- The boundary of a step. -/
theorem spineMatrix_mulVec_stepChain (s : T.Wedge) :
    (spineMatrix γ h 0).mulVec (stepChain γ h s) =
      spinePoint (nextWedge h s).1 (wedgeLabel γ h (nextWedge h s)) -
        spinePoint s.1 (wedgeLabel γ h s) := by
  obtain ⟨f, i, hf⟩ := T.exists_side_eq (s.1, s.2.1 2)
  have hsymm : T.side.symm (s.1, s.2.1 2) = (f, i) := by rw [← hf, Equiv.symm_apply_apply]
  have h1 : (T.side (f, i)).1 = s.1 := by rw [hf]
  have h2 : (T.side (f, i)).2 = s.2.1 2 := by rw [hf]
  have hn : (nextWedge h s).1 = (T.neighbourSide s.1 (s.2.1 2)).1 := rfl
  have hl := wedgeLabel_nextWedge γ h s
  cases i <;> simp only [stepChain, hsymm, Bool.false_eq_true, if_false, if_true] <;>
    rw [hn, ← h1, ← h2, spineMatrix_mulVec_spineEdge] <;> rw [← h1, ← h2] at hl
  · rw [T.neighbourSide_side_false, one_smul, hl, T.sideLoop_side_false]
  · rw [T.neighbourSide_side_true, hl, T.sideLoop_side_true, mul_inv_cancel_left, neg_one_smul,
      neg_sub]

/-- The boundary of an arc. -/
theorem spineMatrix_mulVec_arcChain (e : T.Edge) (n : ℕ) :
    (spineMatrix γ h 0).mulVec (arcChain γ h e n) =
      spinePoint ((nextWedge h)^[n] (repWedge e)).1
          (wedgeLabel γ h ((nextWedge h)^[n] (repWedge e))) -
        spinePoint (repWedge e).1 1 := by
  induction n with
  | zero =>
    rw [arcChain, Finset.sum_range_zero, Matrix.mulVec_zero, iterate_zero, id,
      wedgeLabel_repWedge, sub_self]
  | succ n ih =>
    rw [arcChain, Finset.sum_range_succ, Matrix.mulVec_add, ← arcChain, ih,
      spineMatrix_mulVec_stepChain, iterate_succ_apply']
    abel

/-- The boundary of a lifted disc. -/
theorem spineMatrix_mulVec_single_disc (e : T.Edge) (g : FundamentalGroup M x₀) (a : ℤ) :
    (spineMatrix γ h 1).mulVec (Pi.single (M := fun _ : T.SpineCell 2 => LoopRing x₀) e
        (MonoidAlgebra.single g a)) =
      a • translate (arcChain γ h e (edgeLength h e)) g := by
  funext f
  rw [Matrix.mulVec_single]
  simp only [Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, Matrix.col_apply,
    spineMatrix, Matrix.of_apply, translate, ← mul_smul_comm, MonoidAlgebra.smul_single,
    smul_eq_mul, mul_one]

/-- The differentials compose to zero. -/
theorem spineMatrix_mul (n : ℕ) : spineMatrix γ h n * spineMatrix γ h (n + 1) = 0 := by
  match n with
  | 0 =>
    refine Matrix.ext fun t e => ?_
    have h0 := congrFun (spineMatrix_mulVec_arcChain γ h e (edgeLength h e)) t
    rw [iterate_edgeLength, wedgeLabel_repWedge, sub_self] at h0
    exact h0
  | _ + 1 => exact Matrix.mul_zero _

/-- The wedge of a flag. -/
def flagWedge (t : T.Tet) (π : Perm (Fin 4)) : T.Wedge :=
  if hπ : Perm.sign π = 1 then (t, ⟨π, hπ⟩)
  else (t, ⟨π * swap 2 3, by
    rw [Perm.sign_mul, (Int.units_eq_one_or _).resolve_left hπ, Perm.sign_swap (by decide)]
    rfl⟩)

theorem flagWedge_spec (t : T.Tet) (π : Perm (Fin 4)) :
    (flagWedge t π).1 = t ∧ (flagWedge t π).2.1 0 = π 0 ∧ (flagWedge t π).2.1 1 = π 1 := by
  unfold flagWedge
  split_ifs <;> simp [Perm.mul_apply, swap_apply_def]

/-- Wedges at one edge of a tetrahedron are equal or reverse. -/
theorem Wedge.eq_or_reverse {s u : T.Wedge} (ht : u.1 = s.1)
    (hs : u.2.1 0 = s.2.1 0 ∧ u.2.1 1 = s.2.1 1 ∨ u.2.1 0 = s.2.1 1 ∧ u.2.1 1 = s.2.1 0) :
    u = s ∨ u = Wedge.reverse T s := by
  rcases hs with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · refine Or.inl ((Wedge.corner_bijective T).1 (Subtype.ext ?_))
    simp [Wedge.corner, ht, h0, h1]
  · refine Or.inr ((Wedge.corner_bijective T).1 (Subtype.ext ?_))
    simp [Wedge.corner, Wedge.reverse, Perm.mul_apply, ht, h0, h1, swap_apply_def]

/-- The face of a flag and whether the flag is on its second side. -/
def flagFace (z : T.LiftedFlag x₀) : T.Face × Bool :=
  T.side.symm (z.1, z.2.1 3)

/-- The flag on the first side of the face of a flag. -/
def falseFlag (z : T.LiftedFlag x₀) : T.LiftedFlag x₀ :=
  if (flagFace z).2 then
    ((T.side ((flagFace z).1, false)).1, (T.perm (flagFace z).1).symm * z.2.1,
      (T.crossingLoop γ (flagFace z).1)⁻¹ * z.2.2)
  else z

/-- The lift of the chosen tetrahedron at the edge of a flag. -/
def edgeLift (z : T.LiftedFlag x₀) : FundamentalGroup M x₀ :=
  (wedgeLabel γ h (flagWedge z.1 z.2.1))⁻¹ * z.2.2

/-- The lifted vertex of the spine at the cell of dimension `j + 1` of a flag. -/
def flagPoint (z : T.LiftedFlag x₀) : Fin 3 → T.SpineCell 0 → LoopRing x₀ :=
  ![spinePoint (repWedge (Wedge.edgeClass T (flagWedge z.1 z.2.1))).1 (edgeLift γ h z),
    spinePoint (falseFlag γ z).1 (falseFlag γ z).2.2,
    spinePoint z.1 z.2.2]

/-- The path from the edge of a flag to its tetrahedron. -/
def edgeToTet (z : T.LiftedFlag x₀) : T.SpineCell 1 → LoopRing x₀ :=
  translate (arcChain γ h (Wedge.edgeClass T (flagWedge z.1 z.2.1))
    (place h (flagWedge z.1 z.2.1))) (edgeLift γ h z)

/-- The path from the face of a flag to its tetrahedron. -/
def faceToTet (z : T.LiftedFlag x₀) : T.SpineCell 1 → LoopRing x₀ :=
  if (flagFace z).2 then
    spineEdge (flagFace z).1 ((T.crossingLoop γ (flagFace z).1)⁻¹ * z.2.2) 1
  else 0

/-- The path between the cells of two dimensions of a flag. -/
def flagEdge (z : T.LiftedFlag x₀) : Fin 3 → Fin 3 → T.SpineCell 1 → LoopRing x₀ :=
  ![![0, edgeToTet γ h (falseFlag γ z), edgeToTet γ h z],
    ![-edgeToTet γ h (falseFlag γ z), 0, faceToTet γ z],
    ![-edgeToTet γ h z, -faceToTet γ z, 0]]

/-- The multiple of the disc of the edge that a flag bounds. -/
def flagCoeff (z : T.LiftedFlag x₀) : ℤ :=
  let s := flagWedge z.1 z.2.1
  if (flagFace z).2 then
    if (forwardWedge h s).2.1 2 = z.2.1 3 then
      (if place h s + 1 = edgeLength h (Wedge.edgeClass T s) then -1 else 0)
    else (if place h s = 0 then 1 else 0)
  else 0

/-- The disc of a flag. -/
def flagDisc (z : T.LiftedFlag x₀) : T.SpineCell 2 → LoopRing x₀ :=
  Pi.single (M := fun _ : T.SpineCell 2 => LoopRing x₀)
    (Wedge.edgeClass T (flagWedge z.1 z.2.1))
      (MonoidAlgebra.single (edgeLift γ h z) (flagCoeff h z))

/-- The path from the edge of a flag to its tetrahedron has these ends. -/
theorem spineMatrix_mulVec_edgeToTet (z : T.LiftedFlag x₀) :
    (spineMatrix γ h 0).mulVec (edgeToTet γ h z) = spinePoint z.1 z.2.2 - flagPoint γ h z 0 := by
  set s := flagWedge z.1 z.2.1 with hs
  have hts : (forwardWedge h s).1 = z.1 ∧ wedgeLabel γ h (forwardWedge h s) = wedgeLabel γ h s := by
    rcases forwardWedge_eq_or h s with e | e <;> rw [e]
    · exact ⟨(flagWedge_spec _ _).1, rfl⟩
    · exact ⟨(flagWedge_spec _ _).1, wedgeLabel_reverse γ h s⟩
  rw [edgeToTet, mulVec_translate, spineMatrix_mulVec_arcChain, translate_sub, spinePoint,
    spinePoint, translate_single, translate_single, one_mul, ← hs,
    show (nextWedge h)^[place h s] (repWedge (Wedge.edgeClass T s)) = forwardWedge h s from rfl,
    hts.1, hts.2, edgeLift, ← hs, mul_inv_cancel_left]
  rfl

/-- The path from the face of a flag to its tetrahedron has these ends. -/
theorem spineMatrix_mulVec_faceToTet (z : T.LiftedFlag x₀) :
    (spineMatrix γ h 0).mulVec (faceToTet γ z) = spinePoint z.1 z.2.2 - flagPoint γ h z 1 := by
  obtain ⟨f, b, hside⟩ := T.exists_side_eq (z.1, z.2.1 3)
  have hsymm : T.side.symm (z.1, z.2.1 3) = (f, b) := by rw [← hside, Equiv.symm_apply_apply]
  simp only [faceToTet, flagPoint, falseFlag, flagFace, Matrix.cons_val_one, Matrix.cons_val_zero,
    hsymm]
  cases b
  · simp
  · rw [if_pos rfl, spineMatrix_mulVec_spineEdge, one_smul, mul_inv_cancel_left,
      show (T.side (f, true)).1 = z.1 by rw [hside]]
    rfl

/-- The forward wedge of a flag: its ends, label and the side of the flag. -/
theorem forwardWedge_flagWedge (t : T.Tet) (π : Perm (Fin 4)) :
    let w := forwardWedge h (flagWedge t π)
    w.1 = t ∧ (w.2.1 0 = π 0 ∧ w.2.1 1 = π 1 ∨ w.2.1 0 = π 1 ∧ w.2.1 1 = π 0) ∧
      wedgeLabel γ h w = wedgeLabel γ h (flagWedge t π) ∧ (w.2.1 2 = π 3 ∨ w.2.1 3 = π 3) := by
  obtain ⟨h1, h2, h3⟩ := flagWedge_spec t π
  intro w
  have hends : w.1 = t ∧ (w.2.1 0 = π 0 ∧ w.2.1 1 = π 1 ∨ w.2.1 0 = π 1 ∧ w.2.1 1 = π 0) ∧
      wedgeLabel γ h w = wedgeLabel γ h (flagWedge t π) := by
    rcases forwardWedge_eq_or h (flagWedge t π) with e | e <;> simp only [w, e]
    · exact ⟨h1, Or.inl ⟨h2, h3⟩, trivial⟩
    · refine ⟨h1, Or.inr ?_, wedgeLabel_reverse γ h _⟩
      simp [Wedge.reverse, Perm.mul_apply, swap_apply_def, h2, h3]
  refine ⟨hends.1, hends.2.1, hends.2.2, ?_⟩
  obtain ⟨a, ha⟩ := w.2.1.surjective (π 3)
  have h0 : π 3 ≠ π 0 := π.injective.ne (by decide)
  have h1' : π 3 ≠ π 1 := π.injective.ne (by decide)
  rcases hends.2.1 with ⟨e0, e1⟩ | ⟨e0, e1⟩ <;> fin_cases a <;>
    first
      | exact Or.inl ha
      | exact Or.inr ha
      | exact absurd (ha.symm.trans e0) h0
      | exact absurd (ha.symm.trans e0) h1'
      | exact absurd (ha.symm.trans e1) h1'
      | exact absurd (ha.symm.trans e1) h0

/-- The next arc of the cycle of an edge. -/
theorem arcChain_succ (e : T.Edge) (n : ℕ) :
    arcChain γ h e (n + 1) =
      arcChain γ h e n + stepChain γ h ((nextWedge h)^[n] (repWedge e)) :=
  Finset.sum_range_succ _ _

/-- A multiple of a disc, by the boundary. -/
theorem spineMatrix_mulVec_flagDisc_eq (z : T.LiftedFlag x₀) :
    (spineMatrix γ h 1).mulVec (flagDisc γ h z) = flagCoeff h z •
      translate (arcChain γ h (Wedge.edgeClass T (flagWedge z.1 z.2.1))
        (edgeLength h (Wedge.edgeClass T (flagWedge z.1 z.2.1)))) (edgeLift γ h z) :=
  spineMatrix_mulVec_single_disc γ h _ _ _

/-- On the first side of its face a flag bounds no disc. -/
theorem spineMatrix_mulVec_flagDisc_false (z : T.LiftedFlag x₀) (hb : (flagFace z).2 = false) :
    (spineMatrix γ h 1).mulVec (flagDisc γ h z) =
      faceToTet γ z - edgeToTet γ h z + edgeToTet γ h (falseFlag γ z) := by
  rw [spineMatrix_mulVec_flagDisc_eq]
  simp [flagCoeff, faceToTet, falseFlag, hb]

/-- **The disc of a flag fills its three paths.** -/
theorem spineMatrix_mulVec_flagDisc (z : T.LiftedFlag x₀) :
    (spineMatrix γ h 1).mulVec (flagDisc γ h z) =
      faceToTet γ z - edgeToTet γ h z + edgeToTet γ h (falseFlag γ z) := by
  obtain ⟨f, b, hside⟩ := T.exists_side_eq (z.1, z.2.1 3)
  have hsymm : flagFace z = (f, b) := by
    rw [flagFace, ← hside, Equiv.symm_apply_apply]
  cases b
  · exact spineMatrix_mulVec_flagDisc_false γ h z (by rw [hsymm])
  obtain ⟨t, π, g⟩ := z
  have hft : (T.side (f, true)).1 = t := by rw [hside]
  have hfb : (T.side (f, true)).2 = π 3 := by rw [hside]
  have hnb : T.neighbourSide t (π 3) = T.side (f, false) := by
    rw [← hft, ← hfb, T.neighbourSide_side_true]
  have hgl : T.gluingPerm t (π 3) = (T.perm f).symm := by
    rw [← hft, ← hfb, T.gluingPerm_side_true]
  have hz' : falseFlag γ (t, π, g) =
      ((T.side (f, false)).1, (T.perm f).symm * π, (T.crossingLoop γ f)⁻¹ * g) := by
    simp [falseFlag, hsymm]
  obtain ⟨hwt, hw01, hwl, hw23⟩ := forwardWedge_flagWedge γ h t π
  set s := flagWedge t π with hs
  set e := Wedge.edgeClass T s with he
  set w := forwardWedge h s with hw
  set p := place h s with hp
  set L := edgeLength h e with hL
  set s' := flagWedge (T.side (f, false)).1 ((T.perm f).symm * π) with hs'
  obtain ⟨hs't, hs'0, hs'1⟩ := flagWedge_spec (T.side (f, false)).1 ((T.perm f).symm * π)
  have hlift : edgeLift γ h (t, π, g) = (wedgeLabel γ h w)⁻¹ * g := by rw [edgeLift, hwl]
  -- a wedge on the first side in the cycle gives the place of the partner flag
  have hpartner : ∀ u : T.Wedge, ∀ i < L, (nextWedge h)^[i] (repWedge e) = u →
      u.1 = (T.side (f, false)).1 → u.2.1 0 = (T.perm f).symm (w.2.1 0) →
      u.2.1 1 = (T.perm f).symm (w.2.1 1) →
      edgeToTet γ h (falseFlag γ (t, π, g)) = translate (arcChain γ h e i)
        ((wedgeLabel γ h u)⁻¹ * ((T.crossingLoop γ f)⁻¹ * g)) := by
    intro u i hi hu hut hu0 hu1
    have hor : u = s' ∨ u = Wedge.reverse T s' := by
      refine Wedge.eq_or_reverse (hut.trans hs't.symm) ?_
      rw [hs'0, hs'1, hu0, hu1]
      rcases hw01 with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨congrArg (T.perm f).symm a, congrArg (T.perm f).symm b⟩
      · exact Or.inr ⟨congrArg (T.perm f).symm a, congrArg (T.perm f).symm b⟩
    obtain ⟨he', hp', -⟩ := place_eq h (s := s') hi (hu.symm ▸ hor)
    have hl : wedgeLabel γ h s' = wedgeLabel γ h u := by
      rcases hor with e | e <;> rw [e]
      rw [wedgeLabel_reverse]
    rw [hz', edgeToTet, edgeLift, ← hs', he', hp', hl]
  have hwp : (nextWedge h)^[p] (repWedge e) = w := rfl
  have hface : faceToTet γ (t, π, g) = spineEdge f ((T.crossingLoop γ f)⁻¹ * g) 1 := by
    simp [faceToTet, hsymm]
  have htet : edgeToTet γ h (t, π, g) =
      translate (arcChain γ h e p) ((wedgeLabel γ h w)⁻¹ * g) := by
    rw [edgeToTet, hlift]
  rw [spineMatrix_mulVec_flagDisc_eq, hlift, hface, htet]
  show flagCoeff h (t, π, g) • translate (arcChain γ h e L) _ = _
  by_cases hleave : w.2.1 2 = π 3
  · -- the cycle leaves through the second side
    have hstep : translate (stepChain γ h w) ((wedgeLabel γ h w)⁻¹ * g) =
        -spineEdge f ((T.crossingLoop γ f)⁻¹ * g) 1 := by
      have hsd : T.side.symm (w.1, w.2.1 2) = (f, true) := by
        rw [hwt, hleave, ← hside, Equiv.symm_apply_apply]
      rw [stepChain, hsd, if_pos rfl, translate_spineEdge, wedgeLabel_nextWedge, hwt, hleave,
        ← hft, ← hfb, T.sideLoop_side_true, mul_assoc, mul_inv_cancel_left]
      funext q
      simp only [spineEdge, Pi.neg_apply, Pi.single_apply]
      split_ifs <;> simp [MonoidAlgebra.single_neg]
    have hnext : (nextWedge h w).1 = (T.side (f, false)).1 ∧
        (nextWedge h w).2.1 0 = (T.perm f).symm (w.2.1 0) ∧
        (nextWedge h w).2.1 1 = (T.perm f).symm (w.2.1 1) := by
      refine ⟨?_, ?_, ?_⟩
      · show (T.neighbourSide w.1 (w.2.1 2)).1 = _
        rw [hwt, hleave, hnb]
      all_goals simp [nextWedge, Perm.mul_apply, swap_apply_def, hwt, hleave, hgl]
    have hnl : (wedgeLabel γ h (nextWedge h w))⁻¹ * ((T.crossingLoop γ f)⁻¹ * g) =
        (wedgeLabel γ h w)⁻¹ * g := by
      rw [wedgeLabel_nextWedge, hwt, hleave, ← hft, ← hfb, T.sideLoop_side_true, mul_inv_rev,
        inv_inv, mul_assoc, mul_inv_cancel_left]
    have hcoeff : flagCoeff h (t, π, g) = if p + 1 = L then -1 else 0 := by
      simp only [flagCoeff, hsymm, if_true]
      rw [if_pos (show (forwardWedge h (flagWedge t π)).2.1 2 = π 3 from hleave)]
    rw [hcoeff]
    by_cases hwrap : p + 1 = L
    · have hnw : nextWedge h w = repWedge e := by
        rw [← hwp, ← Function.iterate_succ_apply' (nextWedge h) p, Nat.succ_eq_add_one, hwrap, hL,
          iterate_edgeLength]
      rw [if_pos hwrap, hpartner (repWedge e) 0 (by omega) rfl (hnw ▸ hnext.1) (hnw ▸ hnext.2.1)
          (hnw ▸ hnext.2.2),
        show arcChain γ h e 0 = 0 from Finset.sum_range_zero _, translate_zero, neg_one_smul,
        ← hwrap, arcChain_succ, hwp, translate_add, hstep]
      abel
    · rw [if_neg hwrap, zero_smul, hpartner (nextWedge h w) (p + 1)
          (lt_of_le_of_ne (place_lt h s) hwrap)
          (by rw [Function.iterate_succ_apply', hwp]) hnext.1 hnext.2.1 hnext.2.2, hnl,
        arcChain_succ, hwp, translate_add, hstep]
      abel
  · -- the cycle enters through the second side
    have henter : w.2.1 3 = π 3 := hw23.resolve_left hleave
    have hprev : ∀ u : T.Wedge, nextWedge h u = w →
        u.1 = (T.side (f, false)).1 ∧ u.2.1 0 = (T.perm f).symm (w.2.1 0) ∧
          u.2.1 1 = (T.perm f).symm (w.2.1 1) ∧
          translate (stepChain γ h u) ((wedgeLabel γ h w)⁻¹ * g) =
            spineEdge f ((T.crossingLoop γ f)⁻¹ * g) 1 ∧
          (wedgeLabel γ h u)⁻¹ * ((T.crossingLoop γ f)⁻¹ * g) = (wedgeLabel γ h w)⁻¹ * g := by
      intro u hu
      have h3 := nextWedge_three h u
      rw [hu, hwt, henter, ← hside] at h3
      have hback := congrArg (fun x : T.Tet × Fin 4 => T.neighbourSide x.1 x.2) h3
      simp only [T.neighbourSide_side_true, T.neighbourSide_neighbourSide] at hback
      have hu1 : u.1 = (T.side (f, false)).1 := (congrArg Prod.fst hback).symm
      have hu2 : u.2.1 2 = (T.side (f, false)).2 := (congrArg Prod.snd hback).symm
      have hgu : T.gluingPerm u.1 (u.2.1 2) = T.perm f := by
        rw [hu1, hu2, T.gluingPerm_side_false]
      have hlab := wedgeLabel_nextWedge γ h u
      rw [hu, hu1, hu2, T.sideLoop_side_false] at hlab
      refine ⟨hu1, ?_, ?_, ?_, ?_⟩
      · rw [← hu]
        simp [nextWedge, Perm.mul_apply, swap_apply_def, hgu]
      · rw [← hu]
        simp [nextWedge, Perm.mul_apply, swap_apply_def, hgu]
      · have hsd : T.side.symm (u.1, u.2.1 2) = (f, false) := by
          rw [hu1, hu2]
          exact T.side.symm_apply_apply (f, false)
        rw [stepChain, hsd, if_neg Bool.false_ne_true, translate_spineEdge, hlab]
        congr 1
        rw [mul_inv_rev, mul_assoc, mul_inv_cancel_left]
      · rw [hlab, mul_inv_rev, mul_assoc]
    have hcoeff : flagCoeff h (t, π, g) = if p = 0 then 1 else 0 := by
      simp only [flagCoeff, hsymm, if_true]
      rw [if_neg (show ¬(forwardWedge h (flagWedge t π)).2.1 2 = π 3 from hleave)]
    have hLpos : 0 < L := edgeLength_pos h e
    rw [hcoeff]
    by_cases hzero : p = 0
    · obtain ⟨m, hm⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
      have hwrep : w = repWedge e := by rw [← hwp, hzero]; rfl
      have hu : nextWedge h ((nextWedge h)^[m] (repWedge e)) = w := by
        rw [← Function.iterate_succ_apply' (nextWedge h) m, Nat.succ_eq_add_one, ← hm, hL,
          iterate_edgeLength, hwrep]
      obtain ⟨u1, u2, u3, u4, u5⟩ := hprev _ hu
      rw [if_pos hzero, hpartner _ m (by omega) rfl u1 u2 u3, u5, hzero,
        show arcChain γ h e 0 = 0 from Finset.sum_range_zero _, translate_zero, one_smul, hm,
        arcChain_succ, translate_add, u4]
      abel
    · obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
      have hu : nextWedge h ((nextWedge h)^[m] (repWedge e)) = w := by
        rw [← Function.iterate_succ_apply' (nextWedge h) m, Nat.succ_eq_add_one, ← hm, hwp]
      obtain ⟨u1, u2, u3, u4, u5⟩ := hprev _ hu
      rw [if_neg hzero, zero_smul, hpartner _ m
          (by have hpL : p < L := place_lt h s; omega) rfl u1 u2 u3, u5,
        hm, arcChain_succ, translate_add, u4]
      abel

end TuraevViro.GluedTetrahedra

end
