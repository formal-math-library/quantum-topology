/-
The shapes of the lifts of an ideal triangulation of a hyperbolic manifold.
-/
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.Surface
import Canon.Lemmas.Hyperbolic.CommutingPair
import Canon.Lemmas.Hyperbolic.Reflection.TileSphere
import Canon.Lemmas.KnotResurgence.FigureEightCusp
import Canon.Lemmas.FurtherProofs.StokesIntegrality.LiftedHolonomy
import Canon.Lemmas.FurtherProofs.StokesIntegrality.ParabolicLoops
import Canon.Lemmas.FurtherProofs.StokesIntegrality.Proofs.TetrahedronVolume
import Canon.ThreeDIndex.Invariance.Proofs.Efficient.Subordinate
import Canon.ThreeDIndex.Invariance.Proofs.Holonomy.CuspShift
import Canon.ThreeDIndex.Invariance.Proofs.Peripheral.ImageClass

/-!
# Shapes of lifted tetrahedra

The lifts of the tetrahedra of an ideal triangulation to hyperbolic space have ideal vertices at
the cusps of the structure.  If all these ideal tetrahedra are positive or flat and some are
positive, their shapes are the shapes of the complete structure.

## Main definitions

* `FurtherProofs.StokesIntegrality.IsVertexMap`: the ideal vertices of all lifts.
* `FurtherProofs.StokesIntegrality.liftShape`: the shapes, oriented as the numbering.

## Main results

* `FurtherProofs.StokesIntegrality.IsVertexMap.isGeometricShape`
* `FurtherProofs.StokesIntegrality.IsVertexMap.arg_edgeParameters`: their angles.
-/

noncomputable section

open Set TuraevViro TuraevViro.GluedTetrahedra TuraevViro.IdealDeveloping Hyperbolic
open Hyperbolic.CompleteStructure SpineCalculus SpineCalculus.Peripheral
open UpperHalfSpace (edgeParameters)
open scoped ComplexConjugate Manifold MatrixGroups OnePoint

namespace FurtherProofs.StokesIntegrality

/-! ### Four points at infinity -/

/-- Four different points at infinity are a Möbius image of the vertices of their shape, which is
neither `0` nor `1`. -/
theorem exists_moebius_idealVertices {p : Fin 4 → OnePoint ℂ} (hp : Function.Injective p) :
    shapeParameter p ≠ 0 ∧ shapeParameter p ≠ 1 ∧ ∃ g : SL(2, ℂ), ∀ a,
      moebiusAtInfinity g (GluedTetrahedra.idealVertices (shapeParameter p) a) = p a := by
  obtain ⟨h, hh⟩ := exists_moebius_eq_infty_zero_one p (hp.ne (by decide)) (hp.ne (by decide))
    (hp.ne (by decide)) (hp.ne (by decide))
  have hh' : ∀ a, moebiusAtInfinity h (p a) =
      GluedTetrahedra.idealVertices (shapeParameter p) a := congrFun hh
  have hinj : Function.Injective (GluedTetrahedra.idealVertices (shapeParameter p)) := fun a b e =>
    hp (IdealDeveloping.moebiusAtInfinity_injective h ((hh' a).trans (e.trans (hh' b).symm)))
  refine ⟨fun e => ?_, fun e => ?_, h⁻¹, fun a => by rw [← hh', moebiusAtInfinity_inv_apply]⟩
  · exact hinj.ne (show (3 : Fin 4) ≠ 1 by decide) (congrArg ((↑) : ℂ → OnePoint ℂ) e)
  · exact hinj.ne (show (3 : Fin 4) ≠ 2 by decide) (congrArg ((↑) : ℂ → OnePoint ℂ) e)

/-- The labels of a tetrahedron are the inverses of the edge parameters of its shape. -/
theorem edgeShape_comp_typePerm {p : Fin 4 → OnePoint ℂ} (hp : Function.Injective p) (j : Fin 3) :
    edgeShape (p ∘ typePerm j) = (edgeParameters (shapeParameter p) j)⁻¹ := by
  obtain ⟨h0, h1, g, hg⟩ := exists_moebius_idealVertices hp
  have h : ∀ j, Equiv.Perm.sign (typePerm j * Equiv.swap 2 3) = -1 ∧
      (leadingEdge (typePerm j * Equiv.swap 2 3)).parameterIndex = j := by decide +kernel
  have key := shapeParameter_idealVertices h0 h1 (typePerm j * Equiv.swap 2 3)
  rw [(h j).1, (h j).2] at key
  rw [edgeShape, ← zpow_neg_one]
  refine Eq.trans ?_ key
  rw [← shapeParameter_smul g (GluedTetrahedra.idealVertices (shapeParameter p) ∘ _)]
  refine congrArg _ (funext fun i => ?_)
  show _ = moebiusAtInfinity g (GluedTetrahedra.idealVertices _
    ((typePerm j * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) i))
  rw [hg]
  fin_cases i <;> rfl

/-- Complex conjugation of a Möbius transformation at infinity. -/
theorem moebiusAtInfinity_conj (A : SL(2, ℂ)) (w : OnePoint ℂ) :
    moebiusAtInfinity (Matrix.SpecialLinearGroup.map (starRingEnd ℂ) A) (w.map conj) =
      (moebiusAtInfinity A w).map conj := by
  refine eq_of_tendsto_idealNhds ((tendsto_smul_idealNhds
    (Matrix.SpecialLinearGroup.map (starRingEnd ℂ) A) _).comp (tendsto_reflection_idealNhds w))
    (((tendsto_reflection_idealNhds _).comp (tendsto_smul_idealNhds A w)).congr fun x => ?_)
  have h := DFunLike.congr_fun (reflection_mul_moebius_mul_reflection A) (reflection x)
  rwa [IsometryEquiv.mul_apply, ← IsometryEquiv.mul_apply reflection reflection x,
    reflection_mul_reflection] at h

/-- The ideal vertices of the conjugate shape. -/
theorem idealVertices_conj (w : ℂ) (a : Fin 4) : GluedTetrahedra.idealVertices (conj w) a =
    (GluedTetrahedra.idealVertices w a).map conj := by
  fin_cases a <;> simp [GluedTetrahedra.idealVertices]

/-- The edge parameters of the conjugate shape. -/
theorem edgeParameters_conj (w : ℂ) (j : Fin 3) :
    edgeParameters (conj w) j = conj (edgeParameters w j) := by
  fin_cases j <;> simp [edgeParameters]

/-! ### Lifts and cusps -/

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The labels of a lift system multiply to one around every edge. -/
theorem prod_shape_edge {hI : T.IsOrientedIdeal} (D : LiftSystem T hI) (e : T.Edge) :
    ∏ t, ∏ j, D.shape t j ^ T.edgeCount e t j = 1 := by
  classical
  obtain ⟨v, rfl⟩ := CuspVertex.edge_surjective e
  obtain ⟨x, rfl⟩ := Quot.mk_surjective v
  obtain ⟨w, rfl⟩ := (Wedge.corner_bijective T).2 x
  refine Eq.trans ?_ (D.prod_shape w)
  rw [prod_edgeCount, ← Finset.prod_subtype (s := Finset.univ.filter fun p : T.Tet × TetEdge =>
    T.edge p.1 p.2 = edgeAtWedge w) (h := fun p => by simp; rfl)
    (fun p => D.shape p.1 p.2.parameterIndex), ← image_incidence_wedgeCycle hI w,
    Finset.prod_image (incidence_injOn_wedgeCycle hI w), wedgeCycle_eq_image, Finset.prod_image]
  · rfl
  · intro i hi j hj hij
    exact injOn_pow_wedgePeriod hI w (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hij

variable [ChartedSpace (EuclideanHalfSpace 3) M] {S : CompleteStructure ↥((𝓡∂ 3).interior M)}

/-- An element that fixes a cusp has trace `± 2`. -/
theorem trace_sq_eq_four_of_fix (hS : S.IsOriented) {k : ℕ} {m l : Fin k → S.Γ}
    {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ} (h : S.IsCuspCoordinates m l g a b) {A : SL(2, ℂ)}
    (hA : moebius A ∈ S.Γ) {p : OnePoint ℂ} (hp : IsParabolicFixedPoint S.Γ p)
    (hfix : moebiusAtInfinity A p = p) : (A 0 0 + A 1 1) ^ 2 = 4 := by
  let := cuspAction hS
  set γ : S.Γ := ⟨moebius A, hA⟩
  set P : S.Cusp := ⟨p, hp⟩
  have hγ : γ • P = P := Subtype.ext <|
    (SiteCells.moebiusAtInfinity_eq_of_moebius_eq (moebius_lift hS γ) p).trans hfix
  obtain ⟨-, hx⟩ := smul_coord_smul hS h γ P
  rw [hγ] at hx
  set Q := h.coord hS P
  set w := shiftVector hS h γ P
  have e : moebius (Q⁻¹ * A * Q) = moebius (translationMatrix w) := by
    rw [moebius_translationMatrix]
    refine IsometryEquiv.ext fun x => ?_
    show (Q⁻¹ * A * Q) • x = UpperHalfSpace.shift w x
    rw [mul_smul, mul_smul, inv_smul_eq_iff]
    exact hx x
  rw [← trace_conj Q A]
  rcases (moebius_eq_one_iff ((translationMatrix w)⁻¹ * (Q⁻¹ * A * Q))).1 (by
    rw [map_mul, map_inv, e, inv_mul_cancel]) with e | e
  · rw [← inv_mul_eq_one.1 e]
    simp [translationMatrix]
    norm_num
  · rw [inv_mul_eq_iff_eq_mul, mul_neg_one] at e
    rw [e, show ∀ i, (-translationMatrix w) i i = -(translationMatrix w i i) from fun _ => rfl,
      show ∀ i, (-translationMatrix w) i i = -(translationMatrix w i i) from fun _ => rfl]
    simp [translationMatrix]
    norm_num

/-- The points `v` are the ideal vertices of the lifts of an oriented triangulation, different in
each lift, and every lift is flat or positive. -/
structure IsVertexMap (v : T.Lift S → Fin 4 → OnePoint ℂ) : Prop where
  isOrientedIdeal : T.IsOrientedIdeal
  isOriented : S.IsOriented
  hasIdealVertices : ∀ L : T.Lift S, L.HasIdealVertices (v L)
  injective : ∀ L, Function.Injective (v L)
  im_nonneg : ∀ L (π : Equiv.Perm (Fin 4)), Equiv.Perm.sign π = 1 → 0 ≤ (edgeShape (v L ∘ π)).im

/-- A filling by lifts has a solid lift. -/
theorem exists_isPositiveTetrahedron {v : T.Lift S → Fin 4 → OnePoint ℂ}
    {C : Set (Set (OnePoint ℂ))} (h : IsFilled v C) (L : T.Lift S) :
    ∃ K, IsPositiveTetrahedron (v K) := by
  rcases h.2.2 L with ⟨P, -, hL⟩ | ⟨P, -, P', -, -, h3, l, hl, -⟩
  · exact ⟨L, hL.2⟩
  · have hX : IsPolygonTriangulation v (P ∩ P') (sidesAlong v P P') := by
      cases hl <;> assumption
    by_contra hno
    have hU := hX.2.2.2.1
    rw [show sidesAlong v P P' = ∅ from eq_empty_iff_forall_notMem.2
      fun s hs => hno ⟨_, hs.1.2⟩, biUnion_empty, eq_comm, convexHull_eq_empty,
      image_eq_empty] at hU
    rw [hU, ncard_empty] at h3
    omega

variable [T2Space M] [CompactSpace M]

/-- The shape of a tetrahedron from the ideal vertices `v` of its chosen lift.  The conjugate makes
the imaginary part positive for positive lifts. -/
def liftShape (v : T.Lift S → Fin 4 → OnePoint ℂ) (t : T.Tet) : ℂ :=
  conj (shapeParameter (v (Lift.base t)))

/-- The chosen lift of a tetrahedron, on the open tetrahedron. -/
def openLift (S : CompleteStructure ↥((𝓡∂ 3).interior M)) (t : T.Tet) (x : OpenTruncated) :
    Hyperbolic.UpperHalfSpace :=
  (Lift.base (S := S) t).map ⟨x.1, x.2⟩

/-- The chosen lifts lie over the tetrahedra. -/
theorem proj_openLift (t : T.Tet) (x : OpenTruncated) :
    (S.proj (openLift S t x) : M) = spacePoint t x := by
  have h : ∀ L : T.Lift S, L.tet = t → (S.proj (L.map ⟨x.1, x.2⟩) : M) = spacePoint t x := by
    rintro L rfl
    exact L.proj_map _
  exact h _ (Lift.base_tet t)

namespace IsVertexMap

variable {v : T.Lift S → Fin 4 → OnePoint ℂ} (hv : IsVertexMap v)

/-- The lift system of the lifts. -/
def system : LiftSystem T hv.isOrientedIdeal :=
  liftSystem T S hv.isOrientedIdeal hv.isOriented v hv.hasIdealVertices hv.injective hv.im_nonneg

/-- The labels of the lifts are the inverses of the conjugate edge parameters. -/
theorem shape_system (t : T.Tet) (j : Fin 3) :
    hv.system.shape t j = (conj (edgeParameters (liftShape v t) j))⁻¹ := by
  rw [liftShape, edgeParameters_conj, Complex.conj_conj, ← edgeShape_comp_typePerm (hv.injective _)]
  exact hv.system.edgeShape_eq _ _
    ((hv.system.exists_lift t).choose_spec.trans (Lift.base_tet t).symm) _

include hv

/-- **The angles of the shapes** are those of the labels of the lifts. -/
theorem arg_edgeParameters (t : T.Tet) (j : Fin 3) :
    (edgeParameters (liftShape v t) j).arg = (hv.system.shape t j).arg := by
  have h0 := (hv.system.shape_im_nonneg t j).2
  rw [hv.shape_system] at h0 ⊢
  set w := edgeParameters (liftShape v t) j
  have hw : w ≠ 0 := fun e => h0 (by simp [e])
  have e : (conj w)⁻¹ = ((Complex.normSq w)⁻¹ : ℝ) * w := by
    rw [Complex.inv_def, Complex.conj_conj, Complex.normSq_conj, mul_comm]
  rw [e, Complex.arg_real_mul _ (inv_pos.2 (Complex.normSq_pos.2 hw))]

/-- The imaginary part of a shape is not negative, and positive for positive lifts. -/
theorem im_liftShape (t : T.Tet) : 0 ≤ (liftShape v t).im ∧
    ∀ L : T.Lift S, L.tet = t → IsPositiveTetrahedron (v L) → 0 < (liftShape v t).im := by
  have h0 := (exists_moebius_idealVertices (hv.injective (Lift.base t))).1
  have e : edgeShape (v (Lift.base t)) = (shapeParameter (v (Lift.base t)))⁻¹ :=
    edgeShape_comp_typePerm (hv.injective (Lift.base t)) 0
  have hn := Complex.normSq_pos.2 h0
  have him : (edgeShape (v (Lift.base t))).im =
      (liftShape v t).im / Complex.normSq (shapeParameter (v (Lift.base t))) := by
    rw [e, Complex.inv_im, liftShape, Complex.conj_im]
  refine ⟨?_, fun L hL hpos => ?_⟩
  · have := hv.im_nonneg (Lift.base t) 1 (by simp)
    rw [Equiv.Perm.coe_one, Function.comp_id, him] at this
    simpa only [div_mul_cancel₀ _ hn.ne'] using mul_nonneg this hn.le
  · have := (isPositiveTetrahedron_iff_im_pos.1 hpos).2
    have e' : edgeShape (v L) = edgeShape (v (Lift.base t)) :=
      hv.system.edgeShape_eq L (Lift.base t) (hL.trans (Lift.base_tet t).symm) 1
    rw [e', him] at this
    exact (div_pos_iff_of_pos_right hn).1 this

/-- **The shapes of the lifts are complete** when their vertices are cusps. -/
theorem isCompleteShape {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)}
    {a b : Fin k → ℂ} (h : S.IsCuspCoordinates m l g a b)
    (hp : ∀ L a, IsParabolicFixedPoint S.Γ (v L a)) : T.IsCompleteShape (liftShape v) := by
  choose h0 h1 G hG using fun t => exists_moebius_idealVertices (hv.injective (Lift.base t))
  refine FigureEightCusp.isCompleteShape_conj _ (fun t => shapeParameter (v (Lift.base t)))
    ⟨hv.isOrientedIdeal, fun t => ⟨h0 t, h1 t⟩, fun e => ?_, fun L => ?_⟩
  · have := prod_shape_edge hv.system e
    simpa only [shape_system, liftShape, edgeParameters_conj, Complex.conj_conj, inv_pow,
      Finset.prod_inv_distrib, inv_eq_one] using this
  · refine holonomy_eq_one_of_parabolic (g := G) (Γ := S.Γ.comap moebius) hv.isOrientedIdeal h0 h1
      (fun t b => ?_) (fun A hA t a hfix => ?_) L
    · obtain ⟨γ, hγ⟩ := Lift.exists_deck (S := S) t b
      refine ⟨deckMatrix hv.isOriented γ, moebius_lift_mem hv.isOriented γ, fun a ha => ?_⟩
      have e := vert_eq_of_isGlued hv.hasIdealVertices hγ ha
      rw [Lift.vertex_smul hv.isOriented hv.hasIdealVertices, Lift.base_tet] at e
      rw [moebiusAtInfinity_mul]
      exact (congrArg _ (hG _ _)).trans (e.trans (hG t a).symm)
    · rw [moebiusAtInfinity_mul] at hfix
      refine trace_sq_eq_four_of_fix hv.isOriented h hA (hp (Lift.base t) a) ?_
      rw [← hG]
      exact hfix

/-- The lifts at a face are carried to each other by an element of the group. -/
theorem exists_faceMatrix (f : T.Face) : ∃ A : SL(2, ℂ), moebius A ∈ S.Γ ∧
    (∀ x : OpenTruncated, x.1 (T.side (f, false)).2 = 0 →
      moebius A (openLift S (T.side (f, false)).1 x) =
        openLift S (T.side (f, true)).1 (permTruncated (T.perm f) x)) ∧
    ∀ b ≠ (T.side (f, false)).2, moebiusAtInfinity A (v (Lift.base (T.side (f, false)).1) b) =
      v (Lift.base (T.side (f, true)).1) (T.perm f b) := by
  obtain ⟨γ, hγ⟩ := Lift.exists_deck (S := S) (T.side (f, false)).1 (T.side (f, false)).2
  have hA : moebius (deckMatrix hv.isOriented γ) = γ.1 := moebius_deckMatrix hv.isOriented γ
  refine ⟨(deckMatrix hv.isOriented γ)⁻¹, by rw [map_inv, hA]; exact S.Γ.inv_mem γ.2,
    fun x hx => ?_, fun b hb => ?_⟩
  · have h := hγ.2 ⟨x.1, x.2⟩ ⟨(permTruncated (T.perm f) x).1, (permTruncated (T.perm f) x).2⟩ hx
      (by rw [Lift.base_tet, T.gluingPerm_side_false]; rfl)
    rw [map_inv, hA, openLift, ← h, Lift.smul_map, IsometryEquiv.inv_apply_self,
      T.neighbourSide_side_false]
    rfl
  · have e := vert_eq_of_isGlued hv.hasIdealVertices hγ hb
    rw [Lift.vertex_smul hv.isOriented hv.hasIdealVertices, Lift.base_tet,
      T.gluingPerm_side_false, T.neighbourSide_side_false] at e
    rw [← e, moebiusAtInfinity_inv_apply]

/-- **The shapes of the lifts are those of the complete structure** when the vertices are cusps and
some lift is positive. -/
theorem isGeometricShape {k : ℕ} {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}
    (h : S.IsCuspCoordinates m l g a b) (hp : ∀ L a, IsParabolicFixedPoint S.Γ (v L a))
    (hvol : S.volume < ⊤) (hpos : ∃ L, IsPositiveTetrahedron (v L)) :
    T.IsGeometricShape (liftShape v) := by
  have hcomplete := hv.isCompleteShape h hp
  refine ⟨hcomplete, ?_, ?_⟩
  · obtain ⟨L, hL⟩ := hpos
    exact Finset.sum_pos' (fun t _ => blochWigner_nonneg (hv.im_liftShape t).1)
      ⟨L.tet, Finset.mem_univ _, blochWigner_pos ((hv.im_liftShape L.tet).2 L rfl hL)⟩
  have hX : (⋃ h, T.cuspTorus h)ᶜ = (𝓡∂ 3).interior M := by
    rw [iUnion_cuspTorus hv.isOrientedIdeal.1, truncationSurface_eq_boundary,
      ModelWithCorners.compl_boundary]
  obtain ⟨S', hΓ, hvol', hproj⟩ :=
    exists_conjugate_structure (S.transport (Homeomorph.setCongr hX)) reflection
  choose _ _ G hG using fun t => exists_moebius_idealVertices (hv.injective (Lift.base t))
  suffices key : ∃ (x₀ : InteriorSpace T)
      (ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ),
      S'.IsHolonomy (ρ.comp (FundamentalGroup.map (inclusion T) x₀)) ∧
        T.HasDevelopingHolonomy (liftShape v) ρ from
    let ⟨x₀, ρ, h⟩ := key
    ⟨S', x₀, ρ, hvol'.trans_lt hvol, h⟩
  refine exists_hasDevelopingHolonomy_of_lifts (hI := hv.isOrientedIdeal.1)
    (str := fun t x => reflection (openLift S t x))
    (g := fun t => Matrix.SpecialLinearGroup.map (starRingEnd ℂ) (G t)) ?_ ?_ ?_ hcomplete.2.1 ?_
  · rw [hΓ]
    rintro _ ⟨γ, hγ, rfl⟩
    obtain ⟨A, rfl⟩ := hv.isOriented hγ
    refine ⟨Matrix.SpecialLinearGroup.map (starRingEnd ℂ) A, ?_⟩
    show _ = reflection * moebius A * reflection⁻¹
    rw [inv_eq_of_mul_eq_one_left reflection_mul_reflection, reflection_mul_moebius_mul_reflection]
  · exact fun t => reflection.continuous.comp ((Lift.base t).map.continuous.comp
      (continuous_subtype_val.subtype_mk _))
  · exact fun t x => (hproj _).trans (Subtype.ext (proj_openLift t x))
  · intro f
    obtain ⟨A, hA, hmap, hvert⟩ := hv.exists_faceMatrix f
    refine ⟨Matrix.SpecialLinearGroup.map (starRingEnd ℂ) A, ?_, fun x hx => ?_, fun b hb => ?_⟩
    · rw [hΓ, ← reflection_mul_moebius_mul_reflection]
      refine ⟨moebius A, hA, ?_⟩
      show reflection * moebius A * reflection⁻¹ = _
      rw [inv_eq_of_mul_eq_one_left reflection_mul_reflection]
    · rw [← hmap x hx, ← reflection_mul_moebius_mul_reflection]
      simp only [IsometryEquiv.mul_apply]
      rw [← IsometryEquiv.mul_apply reflection reflection, reflection_mul_reflection]
      rfl
    · simp only [liftShape]
      rw [idealVertices_conj, idealVertices_conj, ← map_mul, moebiusAtInfinity_conj,
        moebiusAtInfinity_conj, moebiusAtInfinity_mul]
      exact congrArg _ ((congrArg _ (hG _ b)).trans ((hvert b hb).trans (hG _ _).symm))

end IsVertexMap

end FurtherProofs.StokesIntegrality

end
