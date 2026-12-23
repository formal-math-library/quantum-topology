/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Closed.Sum
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.EdgeLabels
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.SixJ
import Canon.Lemmas.Triangulation.OrdTriangle

/-!
# State sums of plexuses in which the graph has no effect

If the strips and the coupons of a plexus only contribute dimensions, then its state sum is the
state sum of Turaev and Virelizier of the triangulation.

## Main definitions

* `FurtherTheory.GraphHQFT.StateSumPresentation.FaceColouring.sixJ`,
  `FurtherTheory.GraphHQFT.StateSumPresentation.FaceColouring.graphWeight`: the contributions of the
  tetrahedra and of the graph to the state sum.

## Main results

* `FurtherTheory.GraphHQFT.StateSumPresentation.finsum_sixJ`: the contraction of the `6j`-symbols.
* `FurtherTheory.GraphHQFT.StateSumPresentation.stateSum_eq_of_graphWeight`: the state sum of the
  plexus.
-/

open Set CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex

universe w w' v' v'' v u' u

noncomputable section

namespace FurtherTheory.GraphHQFT.StateSumPresentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : GGraph X x} {Q : StateSumPresentation P}
  {G : Type w'} [Group G] {φ : FundamentalGroup.Concat X x ≃* G}

/-- Sides of one tetrahedron at one edge have one colour. -/
theorem FaceColouring.obj_side {C : Type u} {n : G → ℕ} {R : ∀ a, Fin (n a) → C}
    (z : Q.FaceColouring φ n) (t : Q.T.Simplex 3) {i i' : Fin 4} {j j' : Fin 3}
    (h : ∀ m, i.succAbove (j.succAbove m) = i'.succAbove (j'.succAbove m)) :
    z.obj R (Q.side t i) j = z.obj R (Q.side t i') j' := by
  refine congrArg (fun r => R _ (z.colour r).2)
    (Quot.sound ⟨?_, .inr ⟨t, ⟨i, rfl⟩, ⟨i', rfl⟩⟩⟩ : (Quot.mk _ (Q.side t i, j) : Q.Face) = _)
  refine Subtype.ext ?_
  change ((t.face i).face j).1 = ((t.face i').face j').1
  rw [TriangulationB.Simplex.coe_face_triangle, TriangulationB.Simplex.coe_face_triangle]
  simp only [CraneYetter.vertex_face, h]

/-- A sum over the states of a plexus in which only states of the triangles contribute. -/
theorem finsum_states {A : Type*} [AddCommMonoid A]
    (f : {s : Q.Side → ℕ // ∀ t ∉ range Q.near ∪ range Q.far, s (t, false) = s (t, true)} →
      (Fin P.graph.arcs → ℕ) → (P.graph.Leg → ℕ) → A)
    (h : ∀ s m o, f s m o ≠ 0 → (∀ t, s.1 (t, false) = s.1 (t, true)) ∧ m = 0 ∧ o = 0) :
    ∑ᶠ (s) (m) (o), f s m o =
      ∑ᶠ s : Q.T.Simplex 2 → ℕ, f ⟨fun a => s a.1, fun _ _ => rfl⟩ 0 0 := by
  let i (s : Q.T.Simplex 2 → ℕ) : {s : Q.Side → ℕ // ∀ t ∉ range Q.near ∪ range Q.far,
    s (t, false) = s (t, true)} := ⟨fun a => s a.1, fun _ _ => rfl⟩
  refine (finsum_congr fun s => (finsum_eq_single _ 0 fun m hm => finsum_eq_zero_of_forall_eq_zero
    fun o => ?_).trans (finsum_eq_single _ 0 fun o ho => ?_)).trans
      (HQFT.StateSum.finsum_eq_finsum_of_injective (i := i) _ (fun s s' hs => ?_) fun s hs => ?_)
  · by_contra h'
    exact hm (h _ _ _ h').2.1
  · by_contra h'
    exact ho (h _ _ _ h').2.2
  · exact funext fun t => congrFun (congrArg Subtype.val hs) (t, true)
  · refine ⟨fun t => s.1 (t, true), Subtype.ext (funext fun ⟨t, b⟩ => ?_)⟩
    cases b
    exacts [((h _ _ _ hs).1 t).symm, rfl]

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {n : G → ℕ} (R : ∀ a, Fin (n a) → C)
  (z : Q.FaceColouring φ n)

/-- The weight of a tetrahedron in the state `s`. -/
def FaceColouring.sixJ (s : Q.Side → ℕ) (t : Q.T.Simplex 3) : k :=
  GraphHQFT.sixJ k (Q.sign t = -1) (z.obj R (Q.side t 3) 2) (z.obj R (Q.side t 3) 1)
    (z.obj R (Q.side t 3) 0) (z.obj R (Q.side t 0) 0) (z.obj R (Q.side t 0) 1)
    (z.obj R (Q.side t 1) 1) fun i => s (Q.side t i)

variable {k R z} in
/-- If no tetrahedron has weight zero, then the states are below the ranks. -/
theorem FaceColouring.lt_finrank {s : Q.Side → ℕ} (hs : ∀ t, z.sixJ k R s t ≠ 0) (a : Q.Side) :
    s a < Module.finrank k (z.obj R a 1 ⟶ z.obj R a 0 ⊗ z.obj R a 2) := by
  obtain ⟨⟨t, i⟩, rfl, -⟩ := existsUnique_side_eq a
  by_contra hn
  refine hs t (sixJ_eq_zero _ ?_)
  rw [not_lt] at hn
  fin_cases i
  · refine .inl (le_of_eq_of_le ?_ hn)
    rw [z.obj_side t (i := 3) (j := 0) (i' := 0) (j' := 2) (by decide)]
    rfl
  · refine .inr (.inl (le_of_eq_of_le ?_ hn))
    rw [z.obj_side t (i := 0) (j := 0) (i' := 1) (j' := 0) (by decide),
      z.obj_side t (i := 3) (j := 1) (i' := 1) (j' := 2) (by decide)]
    rfl
  · refine .inr (.inr (.inl (le_of_eq_of_le ?_ hn)))
    rw [z.obj_side t (i := 0) (j := 1) (i' := 2) (j' := 0) (by decide),
      z.obj_side t (i := 1) (j := 1) (i' := 2) (j' := 1) (by decide),
      z.obj_side t (i := 3) (j := 2) (i' := 2) (j' := 2) (by decide)]
    rfl
  · exact .inr (.inr (.inr hn))

section Inner

variable {k R z} (oT : Q.T.Orientation 3) (ho : oT.sign = Q.sign)
  {Z : Q.T.complex.toPreAbstractSimplicialComplex.OrdEdge → {Y : C // IsSimpleObject k Y}}
  (hZ : ∀ (a : Q.Side) (i : Fin 3), z.obj R a i = (Z (Q.T.ordEdgeEquiv.symm (a.1.face i))).1)

include hZ ho in
open Classical in
/-- The `6j`-symbol of a tetrahedron in terms of the ordered complex. -/
theorem sixJ_eq (t : Q.T.Simplex 3) (s : Q.Side → ℕ) :
    let σ := Q.T.ordTetrahedronEquiv.symm t
    z.sixJ k R s t = sixJ k (σ.toFun ∈ oT.negSigns.positiveOrderings) (Z σ.face3.edge2).1
      (Z σ.face3.edge1).1 (Z σ.face3.edge0).1 (Z σ.face0.edge0).1 (Z σ.face0.edge1).1
        (Z σ.face1.edge1).1 fun i => s (Q.side t i) := by
  intro σ
  have h : ∀ (i : Fin 4) (j : Fin 3) (d : Q.T.complex.toPreAbstractSimplicialComplex.OrdEdge),
      d.1 = (t.vertex (i.succAbove (j.succAbove 0)), t.vertex (i.succAbove (j.succAbove 1))) →
        z.obj R (Q.side t i) j = (Z d).1 := fun i j d hd => by
    rw [hZ]
    exact congrArg (fun e => (Z e).1)
      (Subtype.ext ((Q.T.ordEdgeEquiv_symm_face_face ..).trans hd.symm))
  rw [FaceColouring.sixJ, h 3 2 σ.face3.edge2 rfl, h 3 1 σ.face3.edge1 rfl,
    h 3 0 σ.face3.edge0 rfl, h 0 0 σ.face0.edge0 rfl, h 0 1 σ.face0.edge1 rfl,
    h 1 1 σ.face1.edge1 rfl]
  have hσ : σ.toFun ∈ oT.negSigns.positiveOrderings ↔ Q.sign t = -1 := by
    have := oT.negSigns.vertex_comp_mem_positiveOrderings_iff t 1
    rw [Equiv.Perm.coe_one, Function.comp_id, map_one] at this
    rw [← Q.T.coe_vertex_ordTetrahedronEquiv, Q.T.ordTetrahedronEquiv.apply_symm_apply, this, ← ho]
    exact eq_comm.trans neg_eq_iff_eq_neg
  simp only [sixJ, hσ]

include hZ ho in
/-- The contraction of the `6j`-symbols of all tetrahedra. -/
theorem finsum_sixJ (hK : Q.T.complex.toPreAbstractSimplicialComplex.IsSingularManifold) :
    ∑ᶠ s : Q.T.Simplex 2 → ℕ, ∏ t, z.sixJ k R (fun a => s a.1) t =
      StateSum.simplicialInvariant (StateSum.categoryModel k C)
        Q.T.complex.toPreAbstractSimplicialComplex oT.negSigns.positiveOrderings Z := by
  classical
  have hP := oT.negSigns.isOrientation_positiveOrderings hK
  rw [StateSum.simplicialInvariant_eq_ite, if_pos ⟨hK, hP⟩]
  unfold StateSum.Model.contraction
  let i : (∀ t : Q.T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
      Fin (Module.finrank k ((StateSum.categoryModel k C).H (Z t.edge0) (Z t.edge1) (Z t.edge2)))) →
      Q.T.Simplex 2 → ℕ := fun s t => s (Q.T.ordTriangleEquiv.symm t)
  refine (HQFT.StateSum.finsum_eq_finsum_of_injective (i := i) _ (fun s s' h => ?_)
    fun s hs => ?_).trans (finsum_congr fun s => ?_)
  · refine funext fun t => ?_
    obtain ⟨u, rfl⟩ := Q.T.ordTriangleEquiv.symm.surjective t
    exact Fin.ext (congrFun h u)
  · refine ⟨fun t => ⟨s (Q.T.ordTriangleEquiv t), ?_⟩, funext fun t => ?_⟩
    · obtain ⟨u, rfl⟩ := Q.T.ordTriangleEquiv.symm.surjective t
      have h := FaceColouring.lt_finrank (fun u => Finset.prod_ne_zero_iff.1 hs u
        (Finset.mem_univ _)) (u, true)
      have hd : ∀ (i : Fin 3) (d : Q.T.complex.toPreAbstractSimplicialComplex.OrdEdge),
          d.1 = (u.vertex (i.succAbove 0), u.vertex (i.succAbove 1)) →
            Q.T.ordEdgeEquiv.symm (u.face i) = d := fun i d hd =>
        Subtype.ext ((Prod.ext (CraneYetter.vertex_face ..) (CraneYetter.vertex_face ..)).trans
          hd.symm)
      rw [hZ, hZ, hZ, hd 0 (Q.T.ordTriangleEquiv.symm u).edge0 rfl,
        hd 1 (Q.T.ordTriangleEquiv.symm u).edge1 rfl,
        hd 2 (Q.T.ordTriangleEquiv.symm u).edge2 rfl] at h
      rwa [Equiv.apply_symm_apply]
    · change s (Q.T.ordTriangleEquiv (Q.T.ordTriangleEquiv.symm t)) = s t
      rw [Equiv.apply_symm_apply]
  · refine Eq.trans ?_ (finprod_congr fun σ => (tetrahedronWeight_eq_sixJ _ Z s σ).symm)
    rw [← finprod_comp_equiv Q.T.ordTetrahedronEquiv.symm, finprod_eq_prod_of_fintype]
    refine Finset.prod_congr rfl fun t _ => (sixJ_eq oT ho hZ t _).trans (congrArg _ ?_)
    have h : ∀ (l : Fin 4) (τ : Q.T.complex.toPreAbstractSimplicialComplex.OrdTriangle),
        τ.1 = (t.vertex (l.succAbove 0), t.vertex (l.succAbove 1), t.vertex (l.succAbove 2)) →
          i s (t.face l) = s τ := fun l τ hτ =>
      congrArg (fun τ => (s τ : ℕ))
        (Subtype.ext ((Q.T.ordTriangleEquiv_symm_face ..).trans hτ.symm))
    funext l
    fin_cases l
    exacts [h 0 _ rfl, h 1 _ rfl, h 2 _ rfl, h 3 _ rfl]

end Inner

variable {D : Type u'} [Category.{v''} D] [MonoidalCategory D] [RightRigidCategory D]
  [PivotalCategoryB D] (F : D ⥤ C) [F.Monoidal] (U : P.graph.Leg → D) (V : Fin P.graph.arcs → D)
  (κ : ∀ (l : P.graph.Leg) (A : C), A ⊗ F.obj (signed (l.tip.2 != false) (V l.tip.1)) ⟶
    F.obj (signed (l.tip.2 != false) (U l)) ⊗ A)
  (f : ∀ c : Fin P.graph.coupons,
    tensorObj (fun i => signed (((P.graph.legs c false).get i).2 != false) (U ⟨c, false, i⟩)) ⟶
      tensorObj fun i => signed (((P.graph.legs c true).get i).2 != true) (U ⟨c, true, i⟩))

/-- The weight of the switches and of the coupons, for the states `s` of the triangles, `m` of the
arcs in their middles and `o` of the arcs at the coupons. -/
def FaceColouring.graphWeight (s : Q.Side → ℕ) (m : Fin P.graph.arcs → ℕ) (o : P.graph.Leg → ℕ) :
    k :=
  (∏ l, strip R z F U V κ s m o l) * ∏ c,
    couponWeight k F (f c) (z.around R c false) (z.around R c true)
      (fun i => vec k _ _ (o ⟨c, false, i⟩)) fun i => asOutput F _ _ (vec k _ _ (o ⟨c, true, i⟩))

variable {k R F U V κ f}

variable (φ R F U V κ f) in
theorem stateSum_eq_finsum_graphWeight : Q.stateSum φ R F U V κ f =
    (PivotalCategoryB.categoryDim k (R 1))⁻¹ ^ Q.T.numVertices * ∑ᶠ z : Q.FaceColouring φ n,
      (∏ᶠ r, StateSum.sphericalTrace k (R _ (z.colour r).2) (𝟙 _)) *
        ∑ᶠ (s : {s : Q.Side → ℕ // ∀ t ∉ range Q.near ∪ range Q.far, s (t, false) = s (t, true)})
          (m : Fin P.graph.arcs → ℕ) (o : P.graph.Leg → ℕ),
          (∏ t, z.sixJ k R s.1 t) * z.graphWeight k R F U V κ f s.1 m o :=
  congrArg _ (finsum_congr fun _ => congrArg _ (finsum_congr fun _ => finsum_congr fun _ =>
    finsum_congr fun _ => mul_assoc _ _ _))

variable (hR : ∀ a i, IsSimpleObject k (R a i))
  {g : C(P.space.W, X)} (hg : ∀ m, Q.map.1.1 m = g m.1)
  {α : Q.T.complex.toPreAbstractSimplicialComplex.OrdEdge → G} (hα : HQFT.HasEdgeHolonomy Q.T g φ α)
  (oT : Q.T.Orientation 3) (ho : oT.sign = Q.sign)
  (hK : Q.T.complex.toPreAbstractSimplicialComplex.IsSingularManifold)

include hg hα ho hK in
/-- If the strips and the coupons only contribute dimensions, then the state sum of the plexus is
that of the triangulation. -/
theorem stateSum_eq_of_graphWeight
    (h₁ : ∀ (z : Q.FaceColouring φ n) (s : Q.Side → ℕ) m o,
      (∀ t ∉ range Q.near ∪ range Q.far, s (t, false) = s (t, true)) →
      z.graphWeight k R F U V κ f s m o ≠ 0 → (∀ r r', Q.edge r = Q.edge r' →
        z.colour r = z.colour r') ∧ (∀ t, s (t, false) = s (t, true)) ∧ m = 0 ∧ o = 0)
    (h₂ : ∀ (c : Q.T.Simplex 1 → Σ a, Fin (n a)) (hc : ∀ r, Q.IsLabel φ r (c (Q.edge r)).1)
      (s : Q.T.Simplex 2 → ℕ), (∀ t, s t < Module.finrank k (R _ (c (t.face 1)).2 ⟶
        R _ (c (t.face 0)).2 ⊗ R _ (c (t.face 2)).2)) →
      (∏ᶠ r, StateSum.sphericalTrace k (R _ (c (Q.edge r)).2) (𝟙 _)) *
        FaceColouring.graphWeight k R ⟨fun r => c (Q.edge r), hc⟩ F U V κ f (fun a => s a.1) 0 0 =
          ∏ᶠ e, StateSum.sphericalTrace k (R _ (c e).2) (𝟙 _)) :
    Q.stateSum φ R F U V κ f = HQFT.gradedStateSum k n R hR Q.T oT α := by
  let c (ℓ : ∀ d, Fin (n (α d)⁻¹)) (e : Q.T.Simplex 1) : Σ a, Fin (n a) :=
    ⟨(α (Q.T.ordEdgeEquiv.symm e))⁻¹, ℓ _⟩
  have hc : ∀ ℓ r, Q.IsLabel φ r (c ℓ (Q.edge r)).1 := fun ℓ r => (isLabel_iff φ hg hα r _).2 rfl
  have hedge : ∀ e, ∃ r, Q.edge r = e := fun e => exists_edge_eq (hK.2.2.1 e.1 e.2.1 e.2.2)
  rw [stateSum_eq_finsum_graphWeight]
  refine congrArg _ ((finsum_congr fun z => congrArg _ (finsum_states _ fun s m o h =>
    (h₁ z s.1 m o s.2 (right_ne_zero_of_mul h)).2)).trans ?_)
  refine (HQFT.StateSum.finsum_eq_finsum_of_injective
    (i := fun ℓ => (⟨fun r => c ℓ (Q.edge r), hc ℓ⟩ : Q.FaceColouring φ n)) _
      (fun ℓ ℓ' h => funext fun d => ?_) fun z hz => ?_).trans (finsum_congr fun ℓ => ?_)
  · obtain ⟨e, rfl⟩ := Q.T.ordEdgeEquiv.symm.surjective d
    obtain ⟨r, rfl⟩ := hedge e
    exact eq_of_heq (Sigma.mk.inj_iff.1 (congrFun (congrArg FaceColouring.colour h) r)).2
  · obtain ⟨s, hs⟩ := not_forall.1 fun h =>
      right_ne_zero_of_mul hz (finsum_eq_zero_of_forall_eq_zero h)
    have hz := (h₁ z (fun a => s a.1) 0 0 (fun _ _ => rfl) (right_ne_zero_of_mul hs)).1
    have h : ∀ d, ∃ i, ∀ r, Q.edge r = Q.T.ordEdgeEquiv d → z.colour r = ⟨(α d)⁻¹, i⟩ := fun d => by
      obtain ⟨r, hr⟩ := hedge (Q.T.ordEdgeEquiv d)
      have h := (isLabel_iff φ hg hα _ _).1 (z.isLabel r)
      rw [hr, Equiv.symm_apply_apply] at h
      generalize hy : z.colour r = y at h
      obtain ⟨a, i⟩ := y
      obtain rfl : a = _ := h
      exact ⟨i, fun r' hr' => (hz r' r (hr'.trans hr.symm)).trans hy⟩
    choose ℓ hℓ using h
    refine ⟨ℓ, ?_⟩
    obtain ⟨z, hz'⟩ := z
    congr
    exact funext fun r => (hℓ _ r (Equiv.apply_symm_apply _ _).symm).symm
  · have hE : ∏ᶠ d, StateSum.sphericalTrace k (R _ (ℓ d)) (𝟙 _) =
        ∏ᶠ e, StateSum.sphericalTrace k (R _ (c ℓ e).2) (𝟙 _) :=
      (finprod_comp_equiv (f := fun d => StateSum.sphericalTrace k (R _ (ℓ d)) (𝟙 _))
        Q.T.ordEdgeEquiv.symm).symm
    rw [hE, ← finsum_sixJ oT ho (z := ⟨fun r => c ℓ (Q.edge r), hc ℓ⟩) (R := R)
      (Z := fun d => ⟨R _ (ℓ d), hR _ (ℓ d)⟩) (fun a i => rfl) hK, mul_comm (∑ᶠ _, _), mul_finsum,
      mul_finsum]
    refine finsum_congr fun s => ?_
    by_cases hs : ∏ t, FaceColouring.sixJ k R ⟨fun r => c ℓ (Q.edge r), hc ℓ⟩ (fun a => s a.1) t = 0
    · rw [hs, zero_mul, mul_zero, mul_zero]
    · rw [← h₂ (c ℓ) (hc ℓ) s fun t => FaceColouring.lt_finrank (fun u =>
        Finset.prod_ne_zero_iff.1 hs u (Finset.mem_univ _)) (t, true)]
      ring

end FurtherTheory.GraphHQFT.StateSumPresentation
