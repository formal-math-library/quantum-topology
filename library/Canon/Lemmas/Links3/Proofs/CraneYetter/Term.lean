/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.CraneYetter.Moves.Independence
import Canon.Bridge.Proofs.CraneYetter.StateSum
import Canon.Lemmas.Links3.Proofs.CraneYetter.Frame

/-!
# The factor of a 4-simplex and the generalised 15j symbol

The proof that the Crane–Yetter invariant does not depend on the triangulation gives every
4-simplex the factor `CraneYetter.Bridge.term`, the value of a closed network on vectors and dual
vectors of frames of the morphism spaces of its tetrahedra.  The official weight of a coloured
4-simplex is the generalised 15j symbol `CraneYetter.fifteenJ`.  Here the two are compared: on
frames that contain the maps which a colouring gives to the tetrahedra, the symbol is the factor
times a non-zero scalar, made of the dimensions of the labels of those tetrahedra that enter by
their dual vectors and of the twists that come from the double braidings at the legs.

## Main definitions

* `Published3.Links.FifteenJ.Selects`: frames, labels and indices that give the tetrahedra the
  maps of a colouring.

## Main results

* `Published3.Links.FifteenJ.exists_selects`: there are such frames, labels and indices for every
  colouring.
* `Published3.Links.FifteenJ.fifteenJ_eq_of_pos`, `Published3.Links.FifteenJ.fifteenJ_eq_of_neg`:
  the symbol of a positive or negative 4-simplex as a non-zero multiple of its factor.
-/

universe w v u i w' t

namespace Published3.Links.FifteenJ

open CategoryTheory MonoidalCategory TensorCat CraneYetter CraneYetter.Bridge
open PreAbstractSimplicialComplex

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.IsFiniteSemisimpleSpherical k C]
  {ι : Type i} {J : ι → C} {V : Type t} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- The vertices of an ordered tetrahedron as a function on `Fin 4`. -/
def tuple (τ : K.OrdTetrahedron) : Fin 4 → V :=
  ![τ.1.1, τ.1.2.1, τ.1.2.2.1, τ.1.2.2.2]

section Factor

variable (B : Canon.StateSum.VertexBases k J)
  (c : Colouring K ι fun a b c => Fin (Module.finrank k (J a ⊗ J b ⟶ J c)))

/-- The map of a coloured tetrahedron `abcd` from the objects of `acd` and `abc` to those of `bcd`
and `abd`: its basis vector `minus` followed by the splitting of its basis vector `plus`. -/
noncomputable def up (τ : K.OrdTetrahedron) :
    J (c.face τ.face1) ⊗ J (c.face τ.face3) ⟶ J (c.face τ.face0) ⊗ J (c.face τ.face2) :=
  B _ _ _ (c.minus τ) ≫ fifteenJ.splitting k (B _ _ _) (c.plus τ)

/-- The map of a coloured tetrahedron `abcd` from the objects of `bcd` and `abd` to those of `acd`
and `abc`: its basis vector `plus` followed by the splitting of its basis vector `minus`. -/
noncomputable def down (τ : K.OrdTetrahedron) :
    J (c.face τ.face0) ⊗ J (c.face τ.face2) ⟶ J (c.face τ.face1) ⊗ J (c.face τ.face3) :=
  B _ _ _ (c.plus τ) ≫ fifteenJ.splitting k (B _ _ _) (c.minus τ)

/-- The frames `E`, the labels `f` of the triangles and the indices `j` of the tetrahedra select
the maps of the colouring `c` in the bases `B`: the triangles have the labels of `c`, and a
tetrahedron has the map `up`, divided by the dimension of the label of the tetrahedron, as its
vector and the map `down` as its dual vector. -/
structure Selects {m : ℕ} (E : (Fin 4 → V) → FrameFamily k J m) (f : (Fin 3 → V) → ι)
    (j : (Fin 4 → V) → Fin m) : Prop where
  /-- The triangles have the labels of the colouring. -/
  label : ∀ σ : K.OrdTriangle, f ![σ.1.1, σ.1.2.1, σ.1.2.2] = c.face σ
  /-- The vector of a tetrahedron. -/
  vec : ∀ τ : K.OrdTetrahedron, (E (tuple τ) (c.face τ.face1) (c.face τ.face3) (c.face τ.face0)
    (c.face τ.face2)).vec (j (tuple τ)) = (Canon.qdim k (J (c.tet τ)))⁻¹ • up B c τ
  /-- The dual vector of a tetrahedron. -/
  dual : ∀ τ : K.OrdTetrahedron, (E (tuple τ) (c.face τ.face1) (c.face τ.face3) (c.face τ.face0)
    (c.face τ.face2)).dual (j (tuple τ)) = down B c τ

variable {B c} {m : ℕ} {E : (Fin 4 → V) → FrameFamily k J m} {f : (Fin 3 → V) → ι}
  {j : (Fin 4 → V) → Fin m} (h : Selects B c E f j) (ξ : K.OrdFourSimplex)
include h

/-- The factor of a 4-simplex, with the labels and tetrahedra of the colouring. -/
theorem Selects.term_eq (pos : Bool) :
    term pos E f j ξ.toFun = (bif pos then posTerm else negTerm)
      ![E (tuple ξ.face0), E (tuple ξ.face1), E (tuple ξ.face2), E (tuple ξ.face3),
        E (tuple ξ.face4)]
      (c.face ξ.face4.face3) (c.face ξ.face4.face2) (c.face ξ.face3.face2) (c.face ξ.face4.face1)
      (c.face ξ.face3.face1) (c.face ξ.face2.face1) (c.face ξ.face4.face0) (c.face ξ.face3.face0)
      (c.face ξ.face2.face0) (c.face ξ.face1.face0)
      ![j (tuple ξ.face0), j (tuple ξ.face1), j (tuple ξ.face2), j (tuple ξ.face3),
        j (tuple ξ.face4)] := by
  have hface : ∀ i : Fin 5, ξ.toFun ∘ i.succAbove = ![tuple ξ.face0, tuple ξ.face1, tuple ξ.face2,
      tuple ξ.face3, tuple ξ.face4] i := by
    intro i; fin_cases i <;> funext a <;> fin_cases a <;> rfl
  have hE : (fun i : Fin 5 => E (ξ.toFun ∘ i.succAbove)) = ![E (tuple ξ.face0), E (tuple ξ.face1),
      E (tuple ξ.face2), E (tuple ξ.face3), E (tuple ξ.face4)] := by
    funext i; rw [hface]; fin_cases i <;> rfl
  have hj : (fun i : Fin 5 => j (ξ.toFun ∘ i.succAbove)) = ![j (tuple ξ.face0), j (tuple ξ.face1),
      j (tuple ξ.face2), j (tuple ξ.face3), j (tuple ξ.face4)] := by
    funext i; rw [hface]; fin_cases i <;> rfl
  unfold term
  rw [hE, hj, show f ![ξ.toFun 0, ξ.toFun 1, ξ.toFun 2] = _ from h.label ξ.face4.face3,
    show f ![ξ.toFun 0, ξ.toFun 1, ξ.toFun 3] = _ from h.label ξ.face4.face2,
    show f ![ξ.toFun 0, ξ.toFun 1, ξ.toFun 4] = _ from h.label ξ.face3.face2,
    show f ![ξ.toFun 0, ξ.toFun 2, ξ.toFun 3] = _ from h.label ξ.face4.face1,
    show f ![ξ.toFun 0, ξ.toFun 2, ξ.toFun 4] = _ from h.label ξ.face3.face1,
    show f ![ξ.toFun 0, ξ.toFun 3, ξ.toFun 4] = _ from h.label ξ.face2.face1,
    show f ![ξ.toFun 1, ξ.toFun 2, ξ.toFun 3] = _ from h.label ξ.face4.face0,
    show f ![ξ.toFun 1, ξ.toFun 2, ξ.toFun 4] = _ from h.label ξ.face3.face0,
    show f ![ξ.toFun 1, ξ.toFun 3, ξ.toFun 4] = _ from h.label ξ.face2.face0,
    show f ![ξ.toFun 2, ξ.toFun 3, ξ.toFun 4] = _ from h.label ξ.face1.face0]

/-- The factor of a positive 4-simplex is the network of the maps of the colouring, divided by
dimensions. -/
theorem Selects.term_true :
    term true E f j ξ.toFun = (Canon.qdim k (J (c.tet ξ.face4)))⁻¹ *
      (Canon.qdim k (J (c.tet ξ.face2)))⁻¹ * (Canon.qdim k (J (c.tet ξ.face0)))⁻¹ *
      Canon.StateSum.fifteenJPos k (up B c ξ.face4) (up B c ξ.face2) (up B c ξ.face0)
        (down B c ξ.face3) (down B c ξ.face1) := by
  rw [h.term_eq]
  change Canon.StateSum.fifteenJPos k ((E (tuple ξ.face4) _ _ _ _).vec (j (tuple ξ.face4)))
    ((E (tuple ξ.face2) _ _ _ _).vec (j (tuple ξ.face2)))
    ((E (tuple ξ.face0) _ _ _ _).vec (j (tuple ξ.face0)))
    ((E (tuple ξ.face3) _ _ _ _).dual (j (tuple ξ.face3)))
    ((E (tuple ξ.face1) _ _ _ _).dual (j (tuple ξ.face1))) = _
  refine (congr (congr (congr (congr (congrArg _ (h.vec ξ.face4)) (h.vec ξ.face2))
    (h.vec ξ.face0)) (h.dual ξ.face3)) (h.dual ξ.face1)).trans ?_
  refine ((Canon.StateSum.fifteenJPos_linear 0 _ _ _ _).1.map_smul _ _).trans ?_
  refine (congrArg _ ((Canon.StateSum.fifteenJPos_linear _ 0 _ _ _).2.1.map_smul _ _)).trans ?_
  refine (congrArg _ (congrArg _
    ((Canon.StateSum.fifteenJPos_linear _ _ 0 _ _).2.2.1.map_smul _ _))).trans ?_
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_assoc, mul_assoc]
  rfl

/-- The factor of a negative 4-simplex is the mirror network of the maps of the colouring, divided
by dimensions. -/
theorem Selects.term_false :
    term false E f j ξ.toFun = (Canon.qdim k (J (c.tet ξ.face1)))⁻¹ *
      (Canon.qdim k (J (c.tet ξ.face3)))⁻¹ * Canon.StateSum.fifteenJNeg k (up B c ξ.face1)
        (up B c ξ.face3) (down B c ξ.face0) (down B c ξ.face2) (down B c ξ.face4) := by
  rw [h.term_eq]
  change Canon.StateSum.fifteenJNeg k ((E (tuple ξ.face1) _ _ _ _).vec (j (tuple ξ.face1)))
    ((E (tuple ξ.face3) _ _ _ _).vec (j (tuple ξ.face3)))
    ((E (tuple ξ.face0) _ _ _ _).dual (j (tuple ξ.face0)))
    ((E (tuple ξ.face2) _ _ _ _).dual (j (tuple ξ.face2)))
    ((E (tuple ξ.face4) _ _ _ _).dual (j (tuple ξ.face4))) = _
  refine (congr (congr (congr (congr (congrArg _ (h.vec ξ.face1)) (h.vec ξ.face3))
    (h.dual ξ.face0)) (h.dual ξ.face2)) (h.dual ξ.face4)).trans ?_
  refine ((Canon.StateSum.fifteenJNeg_linear 0 _ _ _ _).1.map_smul _ _).trans ?_
  refine (congrArg _ ((Canon.StateSum.fifteenJNeg_linear _ 0 _ _ _).2.1.map_smul _ _)).trans ?_
  rw [smul_eq_mul, smul_eq_mul, mul_assoc]
  rfl

end Factor

/-- For every colouring there are frames, labels and indices that select its maps. -/
theorem exists_selects [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hJ : Canon.IsCompleteSimpleFamily k J) (B : Canon.StateSum.VertexBases k J)
    (c : Colouring K ι fun a b c => Fin (Module.finrank k (J a ⊗ J b ⟶ J c))) :
    ∃ (m : ℕ) (_ : NeZero m) (E : (Fin 4 → V) → FrameFamily k J m) (f : (Fin 3 → V) → ι)
      (j : (Fin 4 → V) → Fin m), Selects B c E f j := by
  classical
  have hJ' : @Canon.IsCompleteSimpleFamily k _ C _ _ _ ι
    (fun a b => Classical.propDecidable (a = b)) J := by convert hJ
  -- the maps through the simple objects form a basis
  let b : ∀ x y z w : ι, Module.Basis (Canon.StateSum.ThroughIndex k J x y z w) k
      (J x ⊗ J y ⟶ J z ⊗ J w) := fun x y z w =>
    (Canon.StateSum.throughBasis hJ B x y z w).map (Linear.homCongr k (Iso.refl _) (β_ _ _))
  obtain ⟨m, hm, ⟨e⟩⟩ : ∃ m : ℕ, m ≠ 0 ∧
      Nonempty (∀ x y z w : ι, Canon.StateSum.ThroughIndex k J x y z w ↪ Fin m) := by
    obtain ⟨m, hm⟩ := (Set.finite_range fun p : ι × ι × ι × ι =>
      Fintype.card (Canon.StateSum.ThroughIndex k J p.1 p.2.1 p.2.2.1 p.2.2.2)).bddAbove
    refine ⟨m + 1, m.succ_ne_zero, ⟨fun x y z w => ?_⟩⟩
    have hle : Fintype.card (Canon.StateSum.ThroughIndex k J x y z w) ≤ m + 1 :=
      (hm ⟨(x, y, z, w), rfl⟩).trans m.le_succ
    exact (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hle)
  have : NeZero m := ⟨hm⟩
  have ht : Function.Injective (tuple (K := K)) := fun τ τ' h => Subtype.ext <|
    Prod.ext (congrFun h 0) <| Prod.ext (congrFun h 1) <| Prod.ext (congrFun h 2) (congrFun h 3)
  have hs : Function.Injective fun σ : K.OrdTriangle => ![σ.1.1, σ.1.2.1, σ.1.2.2] :=
    fun σ σ' h => Subtype.ext <|
      Prod.ext (congrFun h 0) <| Prod.ext (congrFun h 1) (congrFun h 2)
  let j : (Fin 4 → V) → Fin m := Function.extend tuple (fun τ : K.OrdTetrahedron =>
    e (c.face τ.face1) (c.face τ.face3) (c.face τ.face0) (c.face τ.face2)
      ⟨c.tet τ, c.minus τ, c.plus τ⟩) fun _ => 0
  have hj : ∀ τ : K.OrdTetrahedron, j (tuple τ) = e (c.face τ.face1) (c.face τ.face3)
      (c.face τ.face0) (c.face τ.face2) ⟨c.tet τ, c.minus τ, c.plus τ⟩ := fun τ =>
    ht.extend_apply ..
  refine ⟨m, this, fun _ x y z w => padFrame (Frame.ofBasis (b x y z w)) (e x y z w),
    Function.extend (fun σ : K.OrdTriangle => ![σ.1.1, σ.1.2.1, σ.1.2.2]) c.face
      fun _ => Classical.arbitrary ι, j, fun σ => hs.extend_apply .., fun τ => ?_, fun τ => ?_⟩
  · rw [hj, padFrame_vec_apply, up, ← splitting_eq_splitting hJ' B, Canon.StateSum.splitting,
      Linear.comp_smul, smul_smul, inv_mul_cancel₀ (Canon.StateSum.qdim_family_ne_zero hJ _),
      one_smul]
    change b _ _ _ _ _ = _
    rw [Module.Basis.map_apply, Canon.StateSum.throughBasis_apply']
    simp [Linear.homCongr_apply]
  · rw [hj, padFrame_dual_apply, down, ← splitting_eq_splitting hJ' B]
    refine (Canon.eq_pairingDualBasis _ _ _ _ _ fun p => ?_).symm
    rw [← Canon.pairing_pairingDualBasis (Canon.StateSum.homTracePairing k _ _)
      (Canon.StateSum.homTracePairing_flip_bijective k _ _)
      (Canon.StateSum.throughBasis hJ B _ _ _ _) p _,
      Canon.StateSum.pairingDualBasis_throughBasis']
    simp only [b, Module.Basis.map_apply, Linear.homCongr_apply, Iso.refl_inv, Category.id_comp]
    change Canon.endScalar k (Canon.catTrace _) = Canon.endScalar k (Canon.catTrace _)
    rw [Category.assoc]

section Symbol

variable {X : Type w'} [TopologicalSpace X] {T : TriangulationB X} (o : T.Orientation 4)
  {θ : 𝟭 C ≅ 𝟭 C} {B : Canon.StateSum.VertexBases k J}
  {c : Colouring T.complex.toPreAbstractSimplicialComplex ι
    fun a b c => Fin (Module.finrank k (J a ⊗ J b ⟶ J c))}

/-- The scalar of the double braidings at the legs of a coloured tetrahedron, for a twist that is
the scalar `t a` on the object of the label `a`. -/
def legTwist (t : ι → kˣ) (c : Colouring K ι fun a b c => Fin (Module.finrank k (J a ⊗ J b ⟶ J c)))
    (τ : K.OrdTetrahedron) : kˣ :=
  t (c.tet τ) * (t (c.face τ.face0))⁻¹ * (t (c.face τ.face2))⁻¹

/-- The scalar of the double braidings at the legs of the five tetrahedra of a coloured
4-simplex. -/
def simplexTwist (t : ι → kˣ)
    (c : Colouring K ι fun a b c => Fin (Module.finrank k (J a ⊗ J b ⟶ J c)))
    (ξ : K.OrdFourSimplex) : kˣ :=
  legTwist t c ξ.face4 * legTwist t c ξ.face2 * legTwist t c ξ.face0 *
    (legTwist t c ξ.face3)⁻¹ * (legTwist t c ξ.face1)⁻¹

omit [RightRigidCategory C] [Canon.RibbonCategory C]
  [Canon.IsFiniteSemisimpleSpherical k C] in
/-- The double braiding of the lower legs of a coloured tetrahedron is a scalar on the map `up`. -/
theorem up_comp_doubleBraiding (hr : IsTwist θ) {t : ι → kˣ}
    (ht : ∀ a, θ.hom.app (J a) = (t a : k) • 𝟙 (J a))
    (c : Colouring K ι fun a b c => Fin (Module.finrank k (J a ⊗ J b ⟶ J c)))
    (τ : K.OrdTetrahedron) :
    up B c τ ≫ (β_ (J (c.face τ.face0)) (J (c.face τ.face2))).hom ≫
      (β_ (J (c.face τ.face2)) (J (c.face τ.face0))).hom = (legTwist t c τ : k) • up B c τ := by
  rw [up, Category.assoc, comp_doubleBraiding_of_twist hr (ht _) (ht _) (ht _), Linear.comp_smul]
  rfl

omit [RightRigidCategory C] [Canon.RibbonCategory C]
  [Canon.IsFiniteSemisimpleSpherical k C] in
/-- The inverse double braiding of the legs at which a coloured tetrahedron is entered is a scalar
on the map `down`. -/
theorem doubleBraiding_comp_down (hr : IsTwist θ) {t : ι → kˣ}
    (ht : ∀ a, θ.hom.app (J a) = (t a : k) • 𝟙 (J a))
    (c : Colouring K ι fun a b c => Fin (Module.finrank k (J a ⊗ J b ⟶ J c)))
    (τ : K.OrdTetrahedron) :
    (β_ (J (c.face τ.face2)) (J (c.face τ.face0))).inv ≫
      (β_ (J (c.face τ.face0)) (J (c.face τ.face2))).inv ≫ down B c τ =
        (((legTwist t c τ)⁻¹ : kˣ) : k) • down B c τ := by
  have h := congrArg (fun g => (((legTwist t c τ)⁻¹ : kˣ) : k) • ((β_ _ _).inv ≫ (β_ _ _).inv ≫ g))
    (doubleBraiding_comp_of_twist hr (ht (c.face τ.face0)) (ht (c.face τ.face2)) (ht (c.tet τ))
      (B _ _ _ (c.plus τ)))
  simp only [Linear.comp_smul, smul_smul, Iso.inv_hom_id_assoc] at h
  rw [show (((legTwist t c τ)⁻¹ : kˣ) : k) * (t (c.tet τ) * (t (c.face τ.face0))⁻¹ *
    (t (c.face τ.face2))⁻¹ : kˣ) = 1 from (legTwist t c τ).inv_mul, one_smul] at h
  rw [down, ← Linear.smul_comp, h]
  simp only [Category.assoc]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [Canon.RibbonCategory C]
  [Canon.IsFiniteSemisimpleSpherical k C] in
/-- The inward dumbbell is the map `up` between two braidings, and the left mate of the outward
dumbbell is the map `down` between two inverse braidings. -/
theorem dumbbell_eq (c : Colouring K ι fun a b c => Fin (Module.finrank k (J a ⊗ J b ⟶ J c)))
    (τ : K.OrdTetrahedron) :
    fifteenJ.inward k J B c τ = (β_ _ _).hom ≫ up B c τ ≫ (β_ _ _).hom ∧
      (ᘁ(fifteenJ.outward k J B c τ) :
        J (c.face τ.face2) ⊗ J (c.face τ.face0) ⟶ J (c.face τ.face3) ⊗ J (c.face τ.face1)) =
        ((β_ (J (c.face τ.face0)) (J (c.face τ.face2))).inv ≫ down B c τ) ≫
          (β_ (J (c.face τ.face3)) (J (c.face τ.face1))).inv :=
  ⟨by rw [up, Category.assoc]; rfl, leftAdjointMate_outward ..⟩

variable [Fintype ι] [DecidableEq ι] (hJ : Canon.IsCompleteSimpleFamily k J) {m : ℕ}
  {E : (Fin 4 → Fin T.numVertices) → FrameFamily k J m} {f : (Fin 3 → Fin T.numVertices) → ι}
  {j : (Fin 4 → Fin T.numVertices) → Fin m} (h : Selects B c E f j) [IsSemisimple C]
  (hr : IsRibbon θ) (hθ : ∀ X : C, (Canon.RibbonCategory.twist X).hom = θ.hom.app X) {t : ι → kˣ}
  (ht : ∀ a, θ.hom.app (J a) = (t a : k) • 𝟙 (J a))
  (ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex)

include hJ h hr hθ ht

/-- The generalised 15j symbol of a positive 4-simplex is its factor, multiplied by the
dimensions of the labels of the tetrahedra that enter by their vectors and by the twists of the
legs. -/
theorem fifteenJ_eq_of_pos
    (hξ : ∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ o.sign s = 1) :
    fifteenJ k θ J B o c ξ = (simplexTwist t c ξ : k) *
      (Canon.qdim k (J (c.tet ξ.face4)) * Canon.qdim k (J (c.tet ξ.face2)) *
        Canon.qdim k (J (c.tet ξ.face0))) * term true E f j ξ.toFun := by
  have hd := fun a => Canon.StateSum.qdim_family_ne_zero hJ a
  rw [fifteenJ_eq_symbol J B hr, fifteenJ.symbol, if_pos hξ,
    endScalar_network hθ (dumbbell_eq c ξ.face4).1 (dumbbell_eq c ξ.face2).1
      (dumbbell_eq c ξ.face0).1 (dumbbell_eq c ξ.face3).2 (dumbbell_eq c ξ.face1).2
      (up_comp_doubleBraiding hr.1 ht c ξ.face4) (up_comp_doubleBraiding hr.1 ht c ξ.face2)
      (up_comp_doubleBraiding hr.1 ht c ξ.face0) (doubleBraiding_comp_down hr.1 ht c ξ.face3)
      (doubleBraiding_comp_down hr.1 ht c ξ.face1), h.term_true ξ]
  rw [simplexTwist]
  push_cast
  field_simp [hd]

/-- The generalised 15j symbol of a negative 4-simplex is its factor, multiplied by the
dimensions of the labels of the tetrahedra that enter by their vectors and divided by the twists
of the legs. -/
theorem fifteenJ_eq_of_neg
    (hξ : ¬ ∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ o.sign s = 1) :
    fifteenJ k θ J B o c ξ = (((simplexTwist t c ξ)⁻¹ : kˣ) : k) *
      (Canon.qdim k (J (c.tet ξ.face1)) * Canon.qdim k (J (c.tet ξ.face3))) *
        term false E f j ξ.toFun := by
  have hd := fun a => Canon.StateSum.qdim_family_ne_zero hJ a
  rw [fifteenJ_eq_symbol J B hr, fifteenJ.symbol, if_neg hξ,
    endScalar_networkMirror hθ hr (dumbbell_eq c ξ.face1).1 (dumbbell_eq c ξ.face3).1
      (dumbbell_eq c ξ.face0).2 (dumbbell_eq c ξ.face2).2 (dumbbell_eq c ξ.face4).2
      (up_comp_doubleBraiding hr.1 ht c ξ.face1) (up_comp_doubleBraiding hr.1 ht c ξ.face3)
      (doubleBraiding_comp_down hr.1 ht c ξ.face0) (doubleBraiding_comp_down hr.1 ht c ξ.face2)
      (doubleBraiding_comp_down hr.1 ht c ξ.face4), h.term_false ξ]
  rw [simplexTwist]
  simp only [mul_inv_rev, inv_inv]
  push_cast
  field_simp [hd]

end Symbol

end Published3.Links.FifteenJ
