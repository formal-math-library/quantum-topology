import Canon.Lemmas.Links2.TwistedSpine.Complex
import Canon.Lemmas.Links2.TwistedSpine.Discs
import Canon.Lemmas.SpineCalculus.OneLoop.Spine

/-!
# The dual spine with coefficients given by a lift of the vertices

The proofs about the one-loop invariant have, for a lift of the ideal vertices of an oriented ideal
triangulation to `ℂ²`, a complex of matrices with three coordinates for each tetrahedron, face and
edge.  It is the chain complex of the dual spine whose local coefficients are the adjoint
representation, transported through a face by the matrix of the lift.  A chain on the discs of the
spine has as its coordinates the vectors at one chosen wedge of every edge.

## Main definitions

* `Published2.Links.TwistedSpine.coefficients`: the local coefficients given by a lift.
* `Published2.Links.TwistedSpine.chainsEquiv`: the coordinates of the chains of the dual spine.

## Main results

* `Published2.Links.TwistedSpine.faceBoundary_mulVec`: the boundary of the edges of the spine.
* `Published2.Links.TwistedSpine.edgeBoundary_mulVec`: the boundary of its discs.
* `Published2.Links.TwistedSpine.spineMatrix_mulVec`, `Published2.Links.TwistedSpine.complexIso`:
  the complexes.
-/

open CategoryTheory Equiv Matrix TuraevViro TuraevViro.GluedTetrahedra SpineCalculus.OneLoop
open Published2.TwistedSpine (Sheet reverseSheet nextSheet Coefficients edgeChains)

noncomputable section

namespace Published2.Links.TwistedSpine

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The directed sheet of the dual spine at a wedge: it leads from the side opposite to the last
vertex to the side opposite to the one before. -/
def wedgeSheet (s : T.Wedge) : Sheet T :=
  ⟨(s.1, s.2.1 3, s.2.1 2), s.2.1.injective.ne (by decide)⟩

theorem wedgeSheet_bijective : Function.Bijective (wedgeSheet (T := T)) := by
  constructor
  · rintro ⟨t, π, hπ⟩ ⟨t', π', hπ'⟩ h
    obtain ⟨rfl, h3, h2⟩ : t = t' ∧ π 3 = π' 3 ∧ π 2 = π' 2 := by simpa [wedgeSheet] using h
    have key : ∀ π π' : Perm (Fin 4), Perm.sign π = 1 → Perm.sign π' = 1 → π 3 = π' 3 →
        π 2 = π' 2 → ∀ i, π i = π' i := by decide +kernel
    obtain rfl := Equiv.ext (key π π' hπ hπ' h3 h2)
    rfl
  · rintro ⟨⟨t, b, d⟩, hbd⟩
    have key : ∀ b d : Fin 4, b ≠ d → ∃ π : Perm (Fin 4), Perm.sign π = 1 ∧ π 3 = b ∧ π 2 = d := by
      decide +kernel
    obtain ⟨π, hπ, rfl, rfl⟩ := key b d hbd
    exact ⟨(t, ⟨π, hπ⟩), rfl⟩

private theorem eq_of_wedgeSheet_eq {s s' : T.Wedge}
    (hs : (wedgeSheet s').1 = (s.1, s.2.1 3, s.2.1 2)) : s' = s :=
  wedgeSheet_bijective.1 (Subtype.ext hs)

private theorem eq_reverse_of_wedgeSheet_eq {s s' : T.Wedge}
    (hs : (wedgeSheet s').1 = (s.1, s.2.1 2, s.2.1 3)) : s' = Wedge.reverse T s := by
  refine wedgeSheet_bijective.1 (Subtype.ext (hs.trans ?_))
  simp only [wedgeSheet, Wedge.reverse, Perm.mul_apply]
  rfl

theorem wedgeSheet_nextWedge (h : T.IsOrientedIdeal) (s : T.Wedge) :
    wedgeSheet (nextWedge h s) = nextSheet T (wedgeSheet s) := by
  refine Subtype.ext ?_
  simp [wedgeSheet, nextWedge, nextSheet, Sheet.next, Perm.mul_apply, T.gluingPerm_apply_self]

/-- The edge of the triangulation at a wedge. -/
theorem edge_wedgeSheet (s : T.Wedge) :
    (wedgeSheet s).edge = CuspVertex.edge T (T.vertexAt (Wedge.corner T s)) := by
  refine congrArg (T.edge s.1) (Subtype.ext ?_)
  ext x
  obtain ⟨i, rfl⟩ := s.2.1.surjective x
  fin_cases i <;> simp [wedgeSheet, Sheet.tetEdge, Wedge.corner]

variable (V : VertexLift T)

/-- The transport through a face: the adjoint action of its matrix. -/
def transport (f : T.Face) : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) :=
  .ofLinearMap (Hyperbolic.adjointMatrixHom (V.mat f)).mulVecLin
    (Hyperbolic.adjointMatrixHom (V.mat f)⁻¹).mulVecLin
    (by rw [← mulVecLin_mul, ← map_mul, mul_inv_cancel, map_one, mulVecLin_one])
    (by rw [← mulVecLin_mul, ← map_mul, inv_mul_cancel, map_one, mulVecLin_one])

open scoped Classical in
/-- The chain on the disc across the edge that begins at the vertex `v` of the cusps, with the
coordinates `c` in the frames of the wedges at `v`. -/
private def discChain (v : T.CuspVertex) (c : Fin 3 → ℂ) (t : T.Tet) (b d : Fin 4) : Fin 3 → ℂ :=
  ∑ s : T.Wedge with T.vertexAt (Wedge.corner T s) = v,
    ((if (wedgeSheet s).1 = (t, b, d) then V.wedgeFrame s *ᵥ c else 0) -
      if (wedgeSheet s).1 = (t, d, b) then V.wedgeFrame s *ᵥ c else 0)

private theorem wedgeFrame_nextWedge_mulVec (h : T.IsOrientedIdeal) (s : T.Wedge)
    (c : Fin 3 → ℂ) : V.wedgeFrame (nextWedge h s) *ᵥ c =
      Hyperbolic.adjointMatrixHom (V.sideMat s.1 (s.2.1 2)) *ᵥ V.wedgeFrame s *ᵥ c := by
  rw [← V.wedgeFrame_nextWedge h, mulVec_mulVec]

private theorem discChain_mem (h : T.IsOrientedIdeal) (v : T.CuspVertex) (c : Fin 3 → ℂ) :
    discChain V v c ∈ edgeChains (T := T) (V := fun _ => Fin 3 → ℂ) (transport V) := by
  classical
  refine ⟨fun t b => by simp [discChain], fun t b d => by simp [discChain], fun f b hb => ?_⟩
  have hb' : (T.side (f, true)).2 ≠ T.perm f b := by
    rw [← T.perm_apex]
    exact fun h => hb ((T.perm f).injective h).symm
  let u : Sheet T := ⟨((T.side (f, false)).1, b, (T.side (f, false)).2), hb⟩
  let u' : Sheet T := ⟨((T.side (f, true)).1, (T.side (f, true)).2, T.perm f b), hb'⟩
  have hu : nextSheet T u = u' := Subtype.ext (Sheet.next_of_side rfl)
  let F (s : T.Wedge) (u : Sheet T) : Fin 3 → ℂ :=
    if (wedgeSheet s).1 = u.1 then V.wedgeFrame s *ᵥ c else 0
  have hF {s : T.Wedge} {u : Sheet T} (hs : wedgeSheet s = u) : F s u = V.wedgeFrame s *ᵥ c :=
    if_pos (congrArg Subtype.val hs)
  have hF' {s : T.Wedge} {u : Sheet T} (hs : wedgeSheet s ≠ u) : F s u = 0 :=
    if_neg fun h => hs (Subtype.ext h)
  have h1 (s : T.Wedge) : F (nextWedge h s) u' = transport V f (F s u) := by
    have hs : wedgeSheet (nextWedge h s) = u' ↔ wedgeSheet s = u := by
      rw [wedgeSheet_nextWedge, ← hu, (nextSheet T).injective.eq_iff]
    by_cases hs' : wedgeSheet s = u
    · have he : V.sideMat s.1 (s.2.1 2) = V.mat f :=
        (congrArg (fun u : Sheet T => V.sideMat u.1.1 u.1.2.2) hs').trans (V.sideMat_side_false f)
      rw [hF hs', hF (hs.2 hs'), wedgeFrame_nextWedge_mulVec, he]
      rfl
    · rw [hF' hs', hF' fun h => hs' (hs.1 h), map_zero]
  have h2 (s : T.Wedge) : F s (reverseSheet T u') =
      transport V f (F (nextWedge h s) (reverseSheet T u)) := by
    have hs : wedgeSheet (nextWedge h s) = reverseSheet T u ↔ wedgeSheet s = reverseSheet T u' := by
      rw [wedgeSheet_nextWedge, ← Sheet.next_reverse_next, ← hu]
      exact (nextSheet T).injective.eq_iff
    by_cases hs' : wedgeSheet s = reverseSheet T u'
    · have he : V.sideMat s.1 (s.2.1 2) = (V.mat f)⁻¹ :=
        (congrArg (fun u : Sheet T => V.sideMat u.1.1 u.1.2.2) hs').trans (V.sideMat_side_true f)
      rw [hF hs', hF (hs.2 hs'), wedgeFrame_nextWedge_mulVec, he]
      exact ((transport V f).apply_symm_apply _).symm
    · rw [hF' hs', hF' fun h => hs' (hs.1 h), map_zero]
  show ∑ s : T.Wedge with T.vertexAt (Wedge.corner T s) = v,
    (F s u' - F s (reverseSheet T u')) = transport V f
      (∑ s : T.Wedge with T.vertexAt (Wedge.corner T s) = v, (F s u - F s (reverseSheet T u)))
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← sum_nextWedge h v (F · u'),
    ← sum_nextWedge h v (F · (reverseSheet T u)), map_sub, map_sum, map_sum]
  exact congrArg₂ _ (Finset.sum_congr rfl fun s _ => h1 s) (Finset.sum_congr rfl fun s _ => h2 s)

private theorem discChain_wedge (h : T.IsOrientedIdeal) (s : T.Wedge) (x : Fin 3 → ℂ) :
    discChain V (T.vertexAt (Wedge.corner T s)) ((V.wedgeFrame s)⁻¹ *ᵥ x) s.1 (s.2.1 3) (s.2.1 2) =
      x := by
  classical
  have hb := V.brk_ne_zero s.1 _ _ (s.2.1.injective.ne (by decide : (0 : Fin 4) ≠ 1))
  have hdet : IsUnit (V.wedgeFrame s).det := by
    rw [VertexLift.wedgeFrame, det_frameMatrix hb]
    exact isUnit_iff_ne_zero.2 (neg_ne_zero.2 (pow_ne_zero 2 hb))
  rw [discChain, Finset.sum_eq_single_of_mem s (by simp)]
  · refine (congrArg₂ _ (if_pos rfl)
      (if_neg fun hs => Wedge.reverse_ne T s (eq_reverse_of_wedgeSheet_eq hs).symm)).trans ?_
    rw [sub_zero, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  · intro s' hs' hne
    rw [if_neg fun e => hne (eq_of_wedgeSheet_eq e), if_neg, sub_zero]
    intro e
    rw [eq_reverse_of_wedgeSheet_eq e, Finset.mem_filter, vertexAt_corner_reverse] at hs'
    exact CuspVertex.opposite_ne h _ hs'.2

private theorem discChain_wedge_of_ne {s : T.Wedge} {v : T.CuspVertex}
    (hs : CuspVertex.edge T (T.vertexAt (Wedge.corner T s)) ≠ CuspVertex.edge T v)
    (c : Fin 3 → ℂ) : discChain V v c s.1 (s.2.1 3) (s.2.1 2) = 0 := by
  classical
  refine Finset.sum_eq_zero fun s' hs' => ?_
  rw [Finset.mem_filter] at hs'
  rw [if_neg fun e => hs ?_, if_neg fun e => hs ?_, sub_zero]
  · rw [← hs'.2, eq_reverse_of_wedgeSheet_eq e, vertexAt_corner_reverse, CuspVertex.edge_opposite]
  · rw [← hs'.2, eq_of_wedgeSheet_eq e]

variable (h : T.IsOrientedIdeal)

/-- The **system of local coefficients on the dual spine given by a lift of the vertices**: the
adjoint representation, transported through the faces by the matrices of the lift. -/
def coefficients : Coefficients T ℂ fun _ => Fin 3 → ℂ where
  transport := transport V
  exists_edgeChain t b d hbd x := by
    obtain ⟨s, hs⟩ := wedgeSheet_bijective.2 (⟨(t, b, d), hbd⟩ : Sheet T)
    obtain ⟨rfl, rfl, rfl⟩ : s.1 = t ∧ s.2.1 3 = b ∧ s.2.1 2 = d := by
      simpa [wedgeSheet] using hs
    exact ⟨_, discChain_mem V h (T.vertexAt (Wedge.corner T s)) _, discChain_wedge V h s x⟩

/-- **The boundary map from the edges to the vertices of the dual spine**, for the coefficients of a
lift of the vertices of an oriented ideal triangulation, is the matrix of the proofs. -/
theorem faceBoundary_mulVec (x : T.Face × Fin 3 → ℂ) :
    V.faceBoundary *ᵥ x = fun p =>
      TwistedSpine.faceBoundary (coefficients V h) (fun f i => x (f, i)) p.1 p.2 := by
  classical
  have hp (t t' : T.Tet) (y : Fin 3 → ℂ) (i : Fin 3) :
      placeVec t y (t', i) = (Pi.single t y : T.Tet → Fin 3 → ℂ) t' i := by
    rw [placeVec, Pi.single_apply]
    split_ifs <;> rfl
  rw [V.faceBoundary_mulVec, TwistedSpine.faceBoundary_eq_sum]
  funext ⟨t, i⟩
  simp only [Finset.sum_apply, Pi.sub_apply, hp]
  rfl

private theorem edgeBoundary_discChain (v : T.CuspVertex) (c : Fin 3 → ℂ) (f : T.Face)
    (i : Fin 3) : TwistedSpine.edgeBoundary (coefficients V h) ⟨_, discChain_mem V h v c⟩ f i =
      (open scoped Classical in ∑ s : T.Wedge with T.vertexAt (Wedge.corner T s) = v,
        V.crossVec s.1 (s.2.1 2) (V.wedgeFrame s *ᵥ c)) (f, i) := by
  classical
  let F (s : T.Wedge) : Fin 3 → ℂ := V.wedgeFrame s *ᵥ c
  let G (s : T.Wedge) : Fin 3 → ℂ := if (s.1, s.2.1 3) = T.side (f, false) then F s else 0
  have h1 (s : T.Wedge) (x : T.Tet × Fin 4) :
      ∑ b, ((if (wedgeSheet s).1 = (x.1, b, x.2) then F s else 0) -
        if (wedgeSheet s).1 = (x.1, x.2, b) then F s else 0) =
      (if (s.1, s.2.1 2) = x then F s else 0) - if (s.1, s.2.1 3) = x then F s else 0 := by
    obtain ⟨t, a⟩ := x
    simp only [wedgeSheet, Prod.mk.injEq, Finset.sum_sub_distrib]
    by_cases ht : s.1 = t
    · congr 1
      · by_cases h2 : s.2.1 2 = a <;> simp [ht, h2]
      · by_cases h3 : s.2.1 3 = a <;> simp [ht, h3]
    · simp [ht]
  have h2 (s : T.Wedge) : V.crossVec s.1 (s.2.1 2) (F s) (f, i) =
      ((if (s.1, s.2.1 2) = T.side (f, false) then F s else 0) - G (nextWedge h s)) i := by
    have hn : T.neighbourSide s.1 (s.2.1 2) = T.side (f, false) ↔
        T.side (f, true) = (s.1, s.2.1 2) := by
      refine ⟨fun e => ?_, fun e => ?_⟩
      · rw [← T.neighbourSide_neighbourSide, e, T.neighbourSide_side_false]
      · rw [← T.neighbourSide_side_true, e]
    simp only [G, F, nextWedge_three, hn, wedgeFrame_nextWedge_mulVec, VertexLift.crossVec,
      eq_comm (a := (s.1, s.2.1 2))]
    by_cases h0 : T.side (f, false) = (s.1, s.2.1 2)
    · have h1 : T.side (f, true) ≠ (s.1, s.2.1 2) := fun h1 =>
        absurd (T.side.injective (h0.trans h1.symm)) (by simp)
      simp [h0, h1]
    · by_cases h1 : T.side (f, true) = (s.1, s.2.1 2) <;> simp [h0, h1]
  refine (congrFun (Finset.sum_comm.trans (Finset.sum_congr rfl fun s _ => h1 s _)) i).trans ?_
  rw [Finset.sum_sub_distrib, ← sum_nextWedge h v G, ← Finset.sum_sub_distrib, Finset.sum_apply,
    Finset.sum_apply]
  exact Finset.sum_congr rfl fun s _ => (h2 s).symm

/-- The coordinates of a chain on the discs of the dual spine: its vectors at the chosen wedges of
the edges. -/
def discCoords : edgeChains (T := T) (V := fun _ => Fin 3 → ℂ) (coefficients V h).transport ≃ₗ[ℂ]
    (T.Edge → Fin 3 → ℂ) :=
  TwistedSpine.edgeChainsEquiv (coefficients V h) (fun e => wedgeSheet (baseWedge e)) fun e =>
    (edge_wedgeSheet _).trans (edge_edgeVertex e)

/-- **The boundary map from the discs to the edges of the dual spine**, for the coefficients of a
lift of the vertices of an oriented ideal triangulation, is the matrix of the proofs. -/
theorem edgeBoundary_mulVec (x : T.Edge × Fin 3 → ℂ) :
    V.edgeBoundary *ᵥ x = fun p => TwistedSpine.edgeBoundary (coefficients V h)
      ((discCoords V h).symm fun e i => x (e, i)) p.1 p.2 := by
  have hx : ((discCoords V h).symm fun e i => x (e, i)) = ∑ e, ⟨_, discChain_mem V h (edgeVertex e)
      ((V.wedgeFrame (baseWedge e))⁻¹ *ᵥ fun i => x (e, i))⟩ := by
    rw [LinearEquiv.symm_apply_eq, map_sum]
    funext e
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem e (Finset.mem_univ e)]
    · exact (discChain_wedge V h (baseWedge e) _).symm
    · refine fun e' _ he => discChain_wedge_of_ne V (fun h => he ?_) _
      exact (edge_edgeVertex e').symm.trans (h.symm.trans (edge_edgeVertex e))
  rw [V.edgeBoundary_mulVec, hx, map_sum]
  funext ⟨f, i⟩
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun e _ => (edgeBoundary_discChain V h _ _ f i).symm

/-- The chains of the dual spine in coordinates. -/
def chainsEquiv : ∀ n, (SpineIndex T n → ℂ) ≃ₗ[ℂ] (TwistedSpine.chainComplex (coefficients V h)).X n
  | 0 => LinearEquiv.curry ℂ ℂ T.Tet (Fin 3)
  | 1 => LinearEquiv.curry ℂ ℂ T.Face (Fin 3)
  | 2 => LinearEquiv.curry ℂ ℂ T.Edge (Fin 3) ≪≫ₗ (discCoords V h).symm
  | _ + 3 =>
    { toFun _ := PUnit.unit
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun _ := nofun
      left_inv _ := funext nofun
      right_inv _ := rfl }

/-- **The matrices of the proofs are the differentials of the twisted chain complex of the dual
spine** in coordinates, for every lift of the vertices of an oriented ideal triangulation. -/
theorem spineMatrix_mulVec (n : ℕ) (x : SpineIndex T (n + 1) → ℂ) :
    chainsEquiv V h n (V.spineMatrix n *ᵥ x) =
      ((TwistedSpine.chainComplex (coefficients V h)).d (n + 1) n).hom
        (chainsEquiv V h (n + 1) x) := by
  let A := coefficients V h
  refine Eq.trans ?_ (congrArg (fun g : TwistedSpine.chains A (n + 1) ⟶ TwistedSpine.chains A n =>
    g.hom (chainsEquiv V h (n + 1) x)) (ChainComplex.of_d _ _ n)).symm
  match n with
  | 0 => exact congrArg Function.curry (faceBoundary_mulVec V h x)
  | 1 => exact congrArg Function.curry (edgeBoundary_mulVec V h x)
  | n + 2 => exact (congrArg (chainsEquiv V h (n + 2)) (zero_mulVec x)).trans (map_zero _)

/-- The complex of a lift of the vertices is the twisted chain complex of the dual spine. -/
def complexIso : V.spineComplex h ≅ TwistedSpine.chainComplex (coefficients V h) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (chainsEquiv V h n).toModuleIso) <| by
    rintro _ n rfl
    refine ModuleCat.hom_ext (LinearMap.ext fun x => (spineMatrix_mulVec V h n x).symm.trans ?_)
    exact congrArg (chainsEquiv V h n) (Torsion.matrixComplex_d_apply _ _ n x).symm

end Published2.Links.TwistedSpine
