/-
The twisted chain complex of the dual spine of an ideal triangulation.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Decoration
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.CuspPairing

/-!
# The chain complex of the spine

The spine dual to an ideal triangulation has a vertex in every tetrahedron, an edge through every
face and a disc across every edge.  With coefficients in a local system given by transitions
across the sides, its chains are families of vectors on the tetrahedra, on the faces in the frame
of their first side, and parallel families on the wedges at the edges, odd under reversal.
For a decoration the nilpotent and semisimple vectors of its spinors identify this complex with
the cellular complex of the cusps glued to the gluing equations.

## Main results

* `TuraevViro.GluedTetrahedra.parallelSection_ext`: a parallel family is given by its values at
  one wedge of every edge.
* `TuraevViro.GluedTetrahedra.Decoration.spineBoundaryOne_faceVec`,
  `TuraevViro.GluedTetrahedra.Decoration.spineBoundaryTwo_edgeSection`: the two differentials.
-/

noncomputable section

open Finset Matrix Equiv Hyperbolic Hyperbolic.Spinor
open scoped MatrixGroups

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The edge of a wedge. -/
def Wedge.edgeClass (s : T.Wedge) : T.Edge :=
  T.joinEdge s.1 (s.2.1 0) (s.2.1 1)

/-- A family of vectors on the wedges that is carried by the transitions `A` from a wedge to the
next and is odd under reversal: a chain on the disc of the spine across the edge. -/
structure IsParallelSection (h : T.IsOrientedIdeal)
    (A : T.Tet → Fin 4 → Matrix (Fin 3) (Fin 3) ℂ) (Y : T.Wedge → Fin 3 → ℂ) : Prop where
  next : ∀ s, Y (nextWedge h s) = A s.1 (s.2.1 2) *ᵥ Y s
  reverse : ∀ s, Y (Wedge.reverse T s) = -Y s

/-- The boundary of a chain on the discs of the spine: in the frame of the first side of a face,
the sum over the three wedges that leave through it. -/
def spineBoundaryTwo : (T.Wedge → Fin 3 → ℂ) →ₗ[ℂ] T.Face → Fin 3 → ℂ where
  toFun Y f := ∑ π : {π : Perm (Fin 4) // Perm.sign π = 1} with π.1 2 = (T.side (f, false)).2,
    Y ((T.side (f, false)).1, π)
  map_add' Y Z := funext fun f => by simp [sum_add_distrib]
  map_smul' c Y := funext fun f => by simp [smul_sum]

/-- The boundary of a chain on the edges of the spine, for the transitions `A`: a vector on a
face leaves the tetrahedron of its first side and arrives, transported, at the other. -/
def spineBoundaryOne (A : T.Tet → Fin 4 → Matrix (Fin 3) (Fin 3) ℂ) :
    (T.Face → Fin 3 → ℂ) →ₗ[ℂ] T.Tet → Fin 3 → ℂ where
  toFun X t := -∑ b, if (T.side.symm (t, b)).2
    then -(A (T.side ((T.side.symm (t, b)).1, false)).1
      (T.side ((T.side.symm (t, b)).1, false)).2 *ᵥ X (T.side.symm (t, b)).1)
    else X (T.side.symm (t, b)).1
  map_add' X Z := funext fun t => by
    rw [Pi.add_apply, ← neg_add, ← sum_add_distrib]
    refine congrArg Neg.neg (sum_congr rfl fun b _ => ?_)
    split_ifs
    · rw [Pi.add_apply, mulVec_add, neg_add]
    · rfl
  map_smul' c X := funext fun t => by
    rw [Pi.smul_apply, RingHom.id_apply, smul_neg, smul_sum]
    refine congrArg Neg.neg (sum_congr rfl fun b _ => ?_)
    split_ifs
    · rw [Pi.smul_apply, mulVec_smul, smul_neg]
    · rfl

variable {T}

/-- Glued wedges have one edge. -/
theorem Wedge.edgeClass_eq (s : T.Wedge) :
    Wedge.edgeClass T s = CuspVertex.edge T (T.vertexAt (Wedge.corner T s)) := by
  rw [CuspVertex.edge_vertexAt, edgeClass, joinEdge]
  refine congrArg (T.edge s.1) (Subtype.ext ?_)
  simp [TetEdge.join, TetEdge.mk', Wedge.corner]

/-- The next wedge stands at the same vertex of the cusps. -/
theorem vertexAt_nextWedge (h : T.IsOrientedIdeal) (s : T.Wedge) :
    T.vertexAt (Wedge.corner T (nextWedge h s)) = T.vertexAt (Wedge.corner T s) := by
  refine ((vertexAt_gluingPerm s.1 (s.2.1 2) (s.2.1 0) (s.2.1 1) (s.2.1.injective.ne (by decide))
    (s.2.1.injective.ne (by decide)) (s.2.1.injective.ne (by decide))).trans
      (congrArg T.vertexAt (Subtype.ext ?_))).symm
  simp [Wedge.corner, nextWedge, Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide,
    show swap (2 : Fin 4) 3 1 = 1 by decide]

/-- Parallel sections with equal values at one wedge of every edge are equal. -/
theorem parallelSection_ext (h : T.IsOrientedIdeal)
    {A : T.Tet → Fin 4 → Matrix (Fin 3) (Fin 3) ℂ} {Y Z : T.Wedge → Fin 3 → ℂ}
    (hY : T.IsParallelSection h A Y) (hZ : T.IsParallelSection h A Z) (ρ : T.Edge → T.Wedge)
    (hρ : ∀ e, Wedge.edgeClass T (ρ e) = e) (he : ∀ e, Y (ρ e) = Z (ρ e)) : Y = Z := by
  have hiter : ∀ (n : ℕ) s, Y s = Z s →
      Y ((nextWedgePerm h ^ n) s) = Z ((nextWedgePerm h ^ n) s) := by
    intro n
    induction n with
    | zero => intro s hs; simpa using hs
    | succ n ih =>
      intro s hs
      rw [pow_succ', Perm.mul_apply]
      change Y (nextWedge h _) = Z (nextWedge h _)
      rw [hY.next, hZ.next, ih s hs]
  have hcyc : ∀ s s', (nextWedgePerm h).SameCycle s s' → Y s = Z s → Y s' = Z s' := by
    intro s s' hs hsv
    obtain ⟨i, -, -, rfl⟩ := hs.exists_pow_eq''
    exact hiter i s hsv
  funext s
  set e := Wedge.edgeClass T s with hes
  have hedge : CuspVertex.edge T (T.vertexAt (Wedge.corner T (ρ e))) =
      CuspVertex.edge T (T.vertexAt (Wedge.corner T s)) := by
    rw [← Wedge.edgeClass_eq, ← Wedge.edgeClass_eq, hρ]
  rcases CuspVertex.eq_or_opposite hedge with hv | hv
  · exact hcyc _ _ (sameCycle_of_vertexAt_eq h hv.symm) (he e)
  · have hrev : T.vertexAt (Wedge.corner T (Wedge.reverse T (ρ e))) =
        T.vertexAt (Wedge.corner T s) := by
      rw [hv]
      refine congrArg T.vertexAt (Subtype.ext ?_)
      simp [Wedge.corner, Wedge.reverse, Perm.mul_apply,
        show swap (2 : Fin 4) 3 0 = 0 by decide, show swap (2 : Fin 4) 3 1 = 1 by decide,
        show swap (0 : Fin 4) 1 0 = 1 by decide, show swap (0 : Fin 4) 1 1 = 0 by decide]
    refine hcyc _ _ (sameCycle_of_vertexAt_eq h hrev) ?_
    rw [hY.reverse, hZ.reverse, he]

/-- Every edge has a wedge. -/
theorem exists_wedge (e : T.Edge) : ∃ s : T.Wedge, Wedge.edgeClass T s = e := by
  obtain ⟨v, rfl⟩ := CuspVertex.edge_surjective e
  obtain ⟨x, rfl⟩ := Quot.mk_surjective v
  obtain ⟨s, rfl⟩ := (Wedge.corner_bijective T).2 x
  exact ⟨s, Wedge.edgeClass_eq s⟩

/-- A chosen wedge at an edge. -/
def repWedge (e : T.Edge) : T.Wedge :=
  (exists_wedge e).choose

theorem edgeClass_repWedge (e : T.Edge) : Wedge.edgeClass T (repWedge e) = e :=
  (exists_wedge e).choose_spec

/-- The boundary flux of vertex weights on the cusps. -/
def boundaryFlux (u : T.CuspVertex → ℂ) (t : T.Tet) (a b : Fin 4) : ℂ :=
  ∑ π : Perm (Fin 4) with Perm.sign π = 1 ∧ π 0 = a ∧ π 1 = b,
    (T.cornerWeight u t a (π 2) - T.cornerWeight u t a (π 3))

/-- The boundary flux at the beginning of an even ordering. -/
theorem boundaryFlux_of_even (u : T.CuspVertex → ℂ) (t : T.Tet) {π : Perm (Fin 4)}
    (hπ : Perm.sign π = 1) : T.boundaryFlux u t (π 0) (π 1) =
      T.cornerWeight u t (π 0) (π 2) - T.cornerWeight u t (π 0) (π 3) := by
  rw [boundaryFlux, Decoration.filter_even π hπ, sum_singleton]

/-- There is no flux at the corners. -/
theorem boundaryFlux_self (u : T.CuspVertex → ℂ) (t : T.Tet) (a : Fin 4) :
    T.boundaryFlux u t a a = 0 := by
  rw [boundaryFlux, Decoration.filter_self, sum_empty]

/-- The boundary flux of vertex weights is a cycle. -/
theorem isCuspCycle_boundaryFlux (h : T.IsOrientedIdeal) (u : T.CuspVertex → ℂ) :
    T.IsCuspCycle (T.boundaryFlux u) := by
  refine ⟨boundaryFlux_self u,
    fun t a b hab => ?_, fun t a => ?_⟩
  · obtain ⟨π, hπ, rfl, rfl⟩ := exists_even_ordering a b hab
    have hσ : Perm.sign (T.gluingPerm t (π 1) * π * swap 2 3) = 1 := by
      rw [Perm.sign_mul, Perm.sign_mul, hπ, h.sign_gluingPerm, Perm.sign_swap (by decide)]
      rfl
    have h1 := boundaryFlux_of_even u (T.neighbourSide t (π 1)).1 hσ
    simp only [Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide,
      show swap (2 : Fin 4) 3 1 = 1 by decide, swap_apply_left, swap_apply_right,
      gluingPerm_apply_self] at h1
    rw [h1, boundaryFlux_of_even u t hπ,
      cornerWeight_glue u t (π.injective.ne (by decide)) (π.injective.ne (by decide)),
      cornerWeight_glue u t (π.injective.ne (by decide)) (π.injective.ne (by decide))]
    ring
  · obtain ⟨π, hπ, rfl, -⟩ := exists_even_ordering a (a + 1) (by revert a; decide)
    rw [Decoration.sum_eq_cyclic π _ (boundaryFlux_self u t _),
      boundaryFlux_of_even u t hπ]
    have h1 := boundaryFlux_of_even u t (Decoration.even_cycle π hπ).1
    have h2 := boundaryFlux_of_even u t (Decoration.even_cycle π hπ).2
    simp only [Perm.mul_apply, show (swap 1 2 * swap 2 3 : Perm (Fin 4)) 0 = 0 by decide,
      show (swap 1 2 * swap 2 3 : Perm (Fin 4)) 1 = 2 by decide,
      show (swap 1 2 * swap 2 3 : Perm (Fin 4)) 2 = 3 by decide,
      show (swap 1 2 * swap 2 3 : Perm (Fin 4)) 3 = 1 by decide,
      show (swap 2 3 * swap 1 2 : Perm (Fin 4)) 0 = 0 by decide,
      show (swap 2 3 * swap 1 2 : Perm (Fin 4)) 1 = 3 by decide,
      show (swap 2 3 * swap 1 2 : Perm (Fin 4)) 2 = 1 by decide,
      show (swap 2 3 * swap 1 2 : Perm (Fin 4)) 3 = 2 by decide] at h1 h2
    rw [h1, h2]
    ring

namespace Decoration

variable (D : T.Decoration)

/-- The transitions of a decoration in the adjoint representation. -/
def adTrans (t : T.Tet) (b : Fin 4) : Matrix (Fin 3) (Fin 3) ℂ :=
  adjointMatrixHom (D.trans t b)

/-- The chain on the discs of the spine with the weights `u` on the nilpotent vectors at their
ends and `k` on the semisimple vectors. -/
def edgeSection (u : T.CuspVertex → ℂ) (k : T.Edge → ℂ) (s : T.Wedge) : Fin 3 → ℂ :=
  T.cornerWeight u s.1 (s.2.1 0) (s.2.1 1) • sqVec (D.v s.1 (s.2.1 0)) -
    T.cornerWeight u s.1 (s.2.1 1) (s.2.1 0) • sqVec (D.v s.1 (s.2.1 1)) +
    k (Wedge.edgeClass T s) • hVec (D.v s.1 (s.2.1 0)) (D.v s.1 (s.2.1 1))

/-- The chain on the edges of the spine of a flux on the cusps. -/
def faceVec (φ : T.Tet → Fin 4 → Fin 4 → ℂ) (f : T.Face) : Fin 3 → ℂ :=
  ∑ a, φ (T.side (f, false)).1 a (T.side (f, false)).2 •
    sqVec (D.v (T.side (f, false)).1 a)

/-- The chain on the vertices of the spine of weights on the triangles of the cusps. -/
def tetVec : (T.Tet × Fin 4 → ℂ) →ₗ[ℂ] T.Tet → Fin 3 → ℂ where
  toFun y t := ∑ a, y (t, a) • sqVec (D.v t a)
  map_add' y z := funext fun t => by simp [add_smul, sum_add_distrib]
  map_smul' c y := funext fun t => by simp [smul_sum, mul_smul]

/-- Edge sections are parallel. -/
theorem isParallelSection_edgeSection (h : T.IsOrientedIdeal) (u : T.CuspVertex → ℂ)
    (k : T.Edge → ℂ) : T.IsParallelSection h D.adTrans (D.edgeSection u k) := by
  refine ⟨fun s => ?_, fun s => ?_⟩
  · have h02 : s.2.1 0 ≠ s.2.1 2 := s.2.1.injective.ne (by decide)
    have h12 : s.2.1 1 ≠ s.2.1 2 := s.2.1.injective.ne (by decide)
    have e0 : (nextWedge h s).2.1 0 = T.gluingPerm s.1 (s.2.1 2) (s.2.1 0) := by
      simp [nextWedge, Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide]
    have e1 : (nextWedge h s).2.1 1 = T.gluingPerm s.1 (s.2.1 2) (s.2.1 1) := by
      simp [nextWedge, Perm.mul_apply, show swap (2 : Fin 4) 3 1 = 1 by decide]
    have e2 : Wedge.edgeClass T (nextWedge h s) = Wedge.edgeClass T s := by
      rw [Wedge.edgeClass_eq, Wedge.edgeClass_eq, vertexAt_nextWedge]
    simp only [edgeSection, e2, e0, e1, adTrans, mulVec_add, mulVec_sub, mulVec_smul]
    rw [D.parallel _ _ _ h02, D.parallel _ _ _ h12, D.parallel_hVec _ h02 h12]
    change T.cornerWeight u (T.neighbourSide s.1 (s.2.1 2)).1 _ _ • _ -
      T.cornerWeight u (T.neighbourSide s.1 (s.2.1 2)).1 _ _ • _ + _ = _
    rw [cornerWeight_glue u s.1 h02 h12, cornerWeight_glue u s.1 h12 h02]
    rfl
  · have r0 : (Wedge.reverse T s).2.1 0 = s.2.1 1 := by
      simp [Wedge.reverse, Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide,
        show swap (0 : Fin 4) 1 0 = 1 by decide]
    have r1 : (Wedge.reverse T s).2.1 1 = s.2.1 0 := by
      simp [Wedge.reverse, Perm.mul_apply, show swap (2 : Fin 4) 3 1 = 1 by decide,
        show swap (0 : Fin 4) 1 1 = 0 by decide]
    have re : Wedge.edgeClass T (Wedge.reverse T s) = Wedge.edgeClass T s := by
      simp only [Wedge.edgeClass, r0, r1]
      exact joinEdge_symm _ _ _
    simp only [edgeSection, re, r0, r1]
    change T.cornerWeight u s.1 _ _ • sqVec (D.v s.1 _) -
      T.cornerWeight u s.1 _ _ • sqVec (D.v s.1 _) + _ • hVec (D.v s.1 _) (D.v s.1 _) = _
    rw [hVec_swap, smul_neg]
    abel

/-- The first differential on the chain of a flux. -/
theorem spineBoundaryOne_faceVec {φ : T.Tet → Fin 4 → Fin 4 → ℂ}
    (hself : ∀ t a, φ t a a = 0)
    (hglue : ∀ t a b, a ≠ b →
      φ (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.neighbourSide t b).2 = -φ t a b) :
    T.spineBoundaryOne D.adTrans (D.faceVec φ) =
      -D.tetVec fun x => ∑ b, φ x.1 x.2 b := by
  have key : ∀ t b, (if (T.side.symm (t, b)).2
      then -(D.adTrans (T.side ((T.side.symm (t, b)).1, false)).1
        (T.side ((T.side.symm (t, b)).1, false)).2 *ᵥ D.faceVec φ (T.side.symm (t, b)).1)
      else D.faceVec φ (T.side.symm (t, b)).1) = ∑ a, φ t a b • sqVec (D.v t a) := by
    intro t b
    obtain ⟨f, i, hf⟩ := T.exists_side_eq (t, b)
    rw [← hf, Equiv.symm_apply_apply]
    obtain ⟨rfl, rfl⟩ : (T.side (f, i)).1 = t ∧ (T.side (f, i)).2 = b := by simp [hf]
    cases i
    · rfl
    · simp only [if_true, faceVec, adTrans, mulVec_sum, mulVec_smul, ← sum_neg_distrib]
      conv_rhs => rw [← Equiv.sum_comp (T.perm f)]
      refine sum_congr rfl fun a _ => ?_
      by_cases ha : a = (T.side (f, false)).2
      · subst ha
        rw [T.perm_apex, hself, hself, zero_smul, zero_smul, neg_zero]
      · have hg := hglue (T.side (f, false)).1 a (T.side (f, false)).2 ha
        rw [D.parallel _ _ _ ha, neighbourSide_side_false, gluingPerm_side_false]
        rw [neighbourSide_side_false, gluingPerm_side_false] at hg
        rw [hg, neg_smul]
  funext t
  show -∑ b, _ = -(∑ a, (∑ b, φ t a b) • sqVec (D.v t a))
  rw [sum_congr rfl fun b _ => key t b, sum_comm]
  simp [sum_smul]

/-- The three wedges of a tetrahedron that leave through a side. -/
theorem sum_leaving (t : T.Tet) (b : Fin 4) (π : Perm (Fin 4)) (hπ : Perm.sign π = 1)
    (hb : π 2 = b) (F : T.Wedge → Fin 3 → ℂ) :
    (∑ σ : {σ : Perm (Fin 4) // Perm.sign σ = 1} with σ.1 2 = b, F (t, σ)) =
      F (t, ⟨π, hπ⟩) +
      F (t, ⟨π * (swap 0 1 * swap 1 3), by
        rw [Perm.sign_mul, hπ, Perm.sign_mul, Perm.sign_swap (by decide),
          Perm.sign_swap (by decide)]; rfl⟩) +
      F (t, ⟨π * (swap 1 3 * swap 0 1), by
        rw [Perm.sign_mul, hπ, Perm.sign_mul, Perm.sign_swap (by decide),
          Perm.sign_swap (by decide)]; rfl⟩) := by
  subst hb
  have hset : ∀ π : Perm (Fin 4), Perm.sign π = 1 →
      ({σ | Perm.sign σ = 1 ∧ σ 2 = π 2} : Finset (Perm (Fin 4))) =
        {π, π * (swap 0 1 * swap 1 3), π * (swap 1 3 * swap 0 1)} := by
    decide +kernel
  let G : Perm (Fin 4) → Fin 3 → ℂ := fun σ =>
    if h : Perm.sign σ = 1 then F (t, ⟨σ, h⟩) else 0
  have h1 : Perm.sign (π * (swap 0 1 * swap 1 3)) = 1 := by
    rw [Perm.sign_mul, hπ, Perm.sign_mul, Perm.sign_swap (by decide),
      Perm.sign_swap (by decide)]
    rfl
  have h2 : Perm.sign (π * (swap 1 3 * swap 0 1)) = 1 := by
    rw [Perm.sign_mul, hπ, Perm.sign_mul, Perm.sign_swap (by decide),
      Perm.sign_swap (by decide)]
    rfl
  have hne : ∀ π : Perm (Fin 4), π ≠ π * (swap 0 1 * swap 1 3) ∧
      π ≠ π * (swap 1 3 * swap 0 1) ∧
      π * (swap 0 1 * swap 1 3) ≠ π * (swap 1 3 * swap 0 1) := by decide +kernel
  obtain ⟨n1, n2, n3⟩ := hne π
  have e : ∑ σ : Perm (Fin 4) with Perm.sign σ = 1 ∧ σ 2 = π 2, G σ =
      G π + G (π * (swap 0 1 * swap 1 3)) + G (π * (swap 1 3 * swap 0 1)) := by
    rw [hset π hπ, sum_insert (by simp [n1, n2]), sum_insert (by simpa using n3), sum_singleton,
      add_assoc]
  simp only [G, dif_pos hπ, dif_pos h1, dif_pos h2] at e
  rw [← e]
  refine sum_bij (fun σ _ => σ.1) (fun σ hσ => ?_) (fun σ _ σ' _ hh => Subtype.ext hh)
    (fun σ hσ => ?_) fun σ _ => by rw [dif_pos σ.2]
  · simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    exact ⟨σ.2, hσ⟩
  · simp only [mem_filter, mem_univ, true_and] at hσ
    exact ⟨⟨σ, hσ.1⟩, by simpa using hσ.2, rfl⟩

/-- **The second differential on edge sections.** -/
theorem spineBoundaryTwo_edgeSection (u : T.CuspVertex → ℂ) (k : T.Edge → ℂ) :
    T.spineBoundaryTwo (D.edgeSection u k) =
      D.faceVec (D.edgeFlux k - T.boundaryFlux u) := by
  funext f
  set t := (T.side (f, false)).1
  set b := (T.side (f, false)).2
  obtain ⟨π, hπ, hb⟩ := (by decide +kernel : ∀ b : Fin 4, ∃ π : Perm (Fin 4),
    Perm.sign π = 1 ∧ π 2 = b) b
  show ∑ σ : {σ : Perm (Fin 4) // Perm.sign σ = 1} with σ.1 2 = b,
      D.edgeSection u k (t, σ) = _
  rw [sum_leaving t b π hπ hb, faceVec, ← Equiv.sum_comp π, Fin.sum_univ_four]
  simp only [Pi.sub_apply]
  -- the fluxes at the three ends of the side
  have q0 : Perm.sign (π * (swap 1 2 * swap 2 3)) = 1 := (even_cycle π hπ).1
  have q1 : Perm.sign (π * (swap 0 1 * swap 1 2)) = 1 := by
    rw [Perm.sign_mul, hπ]; decide
  have q3 : Perm.sign (π * (swap 0 3 * swap 1 2)) = 1 := by
    rw [Perm.sign_mul, hπ]; decide
  have f0 := D.edgeFlux_of_even k t q0
  have f1 := D.edgeFlux_of_even k t q1
  have f3 := D.edgeFlux_of_even k t q3
  have g0 := boundaryFlux_of_even u t q0
  have g1 := boundaryFlux_of_even u t q1
  have g3 := boundaryFlux_of_even u t q3
  have hne : ∀ {i j : Fin 4}, i ≠ j → π i ≠ π j := fun h => π.injective.ne h
  have h01 := D.omega_ne t _ _ (hne (i := 0) (j := 1) (by decide))
  have h03 := D.omega_ne t _ _ (hne (i := 0) (j := 3) (by decide))
  have h13 := D.omega_ne t _ _ (hne (i := 1) (j := 3) (by decide))
  have h10 := D.omega_ne t _ _ (hne (i := 1) (j := 0) (by decide))
  have h30 := D.omega_ne t _ _ (hne (i := 3) (j := 0) (by decide))
  have h31 := D.omega_ne t _ _ (hne (i := 3) (j := 1) (by decide))
  simp [edgeSection, Wedge.edgeClass, Perm.mul_apply, swap_apply_def] at f0 f1 f3 g0 g1 g3 ⊢
  rw [show (T.side (f, false)).1 = t from rfl, show (T.side (f, false)).2 = π 2 from hb.symm,
    f0, f1, f3, g0, g1, g3, D.edgeFlux_self, boundaryFlux_self]
  rw [hVec_eq h01 h13 h30, hVec_eq h13 h30 h01, hVec_eq h30 h01 h13]
  simp only [sideLen, w, omega_swap (D.v t (π 0)) (D.v t (π 1)),
    omega_swap (D.v t (π 0)) (D.v t (π 3)), omega_swap (D.v t (π 1)) (D.v t (π 3)),
    joinEdge_symm t (π 1) (π 0), joinEdge_symm t (π 3) (π 0), joinEdge_symm t (π 3) (π 1)]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

end Decoration

end TuraevViro.GluedTetrahedra

end
