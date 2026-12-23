/-
The pair of the 3-sphere.
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.FillingGlued
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.UnitLines
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.PairFields
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.UnitDatum
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.FreeEnds

/-!
# The pair of the 3-sphere

In a triangulated 3-sphere the triangles may have strands of the unit colour.  A line with such a
strand has the line without it as a summand, so the first map of the pair is the value of the
orbifold datum.  The second one is the number of the 3-sphere with ribbons of the unit colour.  Both
are the number of the 3-sphere in a theory of `C_A`.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.strandPoint_id_unit`: points with strands of the unit colour.
* `FurtherTheorems.GeneralisedOrbifolds.exists_threeSphere_mem`: the pair of the 3-sphere.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum DGGPR
open DefectTQFT.SpecialOrbifoldDatum.CrossingObject FieldTheoryResults.Orbifold
open AlgebraicTopology (singularCohomologyB)
open scoped Manifold

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive
  CrossingObject.monoidalLinear

/-- Missing colours at an identity are filled by an identity. -/
theorem eq_id_of_isUnitFilling {V : Type*} [Category* V] [MonoidalCategory V] {ε : ℤˣ}
    {c : 𝟙_ V ⊗ 𝟙_ V ⟶ 𝟙_ V ⊗ 𝟙_ V}
    (h : IsUnitFilling ε (fun _ => none) (Arrow.mk (𝟙 (𝟙_ V))) (Arrow.mk c)) : c = 𝟙 _ := by
  obtain ⟨f, h1, h2⟩ : ∃ f : 𝟙_ V ⊗ 𝟙_ V ⟶ 𝟙_ V ⊗ 𝟙_ V, Arrow.mk c = Arrow.mk f ∧
      Arrow.mk (𝟙 (𝟙_ V)) = Arrow.mk ((λ_ (𝟙_ V)).inv ≫ f ≫ (λ_ (𝟙_ V)).hom) := by
    by_cases hε : ε = 1
    exacts [(if_pos hε).mp h, (if_neg hε).mp h]
  obtain rfl := (Arrow.mk_inj _ _).1 h1
  refine (cancel_mono (λ_ (𝟙_ V)).hom).1 ((cancel_epi (λ_ (𝟙_ V)).inv).1 ?_)
  exact ((Arrow.mk_inj _ _).1 h2).symm.trans (by simp)

section Strands

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)

/-- The weights `u` on the regions beside a line without a strand. -/
def lineRegions (u : Fin 3 → ℕ) : Aut (lineWith (none : Option D.CrossingObject)) :=
  lineRegion none 0 ^ u 0 * lineRegion none 1 ^ u 1 * lineRegion none 2 ^ u 2

/-- They are the weights of the line `T`, where the lower sheet comes first. -/
theorem hom_lineRegions (u : Fin 3 → ℕ) :
    (lineRegions D u).hom = (FieldTheoryResults.Orbifold.lineWeight D ![u 0, u 2, u 1] : D.T ⟶ D.T) := by
  refine Eq.trans (b := (regionWeight D 0 ^ u 0 * regionWeight D 2 ^ u 1 * regionWeight D 1 ^ u 2 :
    End D.T)) ?_ ?_
  · refine (map_mul (Aut.toEnd D.T) _ _).trans (congrArg₂ (· * ·)
      ((map_mul (Aut.toEnd D.T) _ _).trans (congrArg₂ (· * ·) ?_ ?_)) ?_)
    exacts [map_pow (Aut.toEnd D.T) _ _, map_pow (Aut.toEnd D.T) _ _, map_pow (Aut.toEnd D.T) _ _]
  · exact (mul_assoc _ _ _).trans ((congrArg _ ((regionWeight_commute D 2 1).pow_pow _ _)).trans
      (mul_assoc _ _ _).symm)

variable {D} [IsIdempotentComplete C]

/-- With a strand of the unit colour they are the weights of the line with this strand. -/
theorem lineRegions_mem_lineAut (u : Fin 3 → ℕ) :
    (lineRegions D u, strandWeight (𝟙_ D.CrossingObject) fun a => (u a : ℤ)) ∈ lineAut none := by
  simp only [strandWeight, zpow_natCast]
  exact mul_mem (mul_mem (pow_mem (lineRegion_mem_lineAut none 0) _)
    (pow_mem (lineRegion_mem_lineAut none 1) _)) (pow_mem (lineRegion_mem_lineAut none 2) _)

/-- **The label of a point with strands of the unit colour** is the one without strands, where the
strands are left out and added again. -/
theorem strandPoint_id_unit (hL : D.IsCanonicalStructure (orbifoldTwist D) laxForget) (p : Bool)
    (m : Fin 4 → Fin 4 → ℕ) :
    strandPoint (𝟙 (𝟙_ D.CrossingObject ⊗ 𝟙_ D.CrossingObject)) p (fun x y => m x y) =
      (dropStrand none ⊗ₘ dropStrand none) ≫ datumCoupon D p m ≫
        (addStrand laxForget none ⊗ₘ addStrand laxForget none) := by
  let N : Fin 4 → Fin 3 → ℕ := ![![m 1 3, m 1 2, m 2 3], 0, ![m 0 3, m 0 1, 0], ![m 0 2, 0, 0]]
  have hN : ∀ x y, x < y → (m x y : ℤ) = legTotal (fun i a => (N i a : ℤ)) x y := by
    obtain ⟨a01, a02, a03, a12, a13, a23⟩ := legTotal_apply fun i a => (N i a : ℤ)
    intro x y h
    fin_cases x <;> fin_cases y <;> simp at h ⊢ <;> simp [N] at * <;> omega
  have hrow : ∀ (u : Row) (i j : Fin 4), u 0 = ![N i 0, N i 2, N i 1] →
      u 1 = ![N j 0, N j 2, N j 1] →
        rowWeight D u = (lineRegions D (N i)).hom ⊗ₘ (lineRegions D (N j)).hom :=
    fun u i j h h' => by rw [hom_lineRegions, hom_lineRegions, rowWeight, h, h']; rfl
  have hlow := hrow (lowRow (reversedExponent m)) 1 3
    (funext fun i => by fin_cases i <;> simp [N, lowRow, Row.single])
    (funext fun i => by fin_cases i <;> simp [N, lowRow, Row.single, reversedExponent])
  have hhigh := hrow (highRow (reversedExponent m)) 2 0
    (funext fun i => by fin_cases i <;> simp [N, highRow, Row.single, reversedExponent])
    (funext fun i => by fin_cases i <;> simp [N, highRow, Row.single, reversedExponent])
  obtain ⟨c, a₀, hc, ha, h⟩ := exists_strandPoint_eq
    ((isPointLabel_none hL (if p then -1 else 1) _).2 rfl)
    (φ := fun i => lineRegions D (N i.rev)) (n := fun i a => N i a)
    fun i => lineRegions_mem_lineAut _
  obtain rfl := eq_id_of_isUnitFilling hc
  refine (strandPoint_congr _ p hN).trans ?_
  obtain rfl := (Arrow.mk_inj _ _).1 ha
  cases p <;> refine h.trans (congrArg (fun x : D.T ⊗ D.T ⟶ D.T ⊗ D.T =>
    (dropStrand none ⊗ₘ dropStrand none) ≫ x ≫
      (addStrand laxForget none ⊗ₘ addStrand laxForget none)) ?_)
  exacts [(congrArg₂ (fun a b => a ≫ D.alpha ≫ b) hlow hhigh).symm,
    (congrArg₂ (fun a b => a ≫ D.alphaBar ≫ b) hhigh hlow).symm]

end Strands

section Scalars

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}

/-- A closed system with the number `c` multiplies by `c`, for any form of the empty surface. -/
theorem isGraphMap_smul_id (Z : RTTheory k θ r)
    {V : BordismB (BordismB.ClosedOrientedManifold.empty 2)
      (BordismB.ClosedOrientedManifold.empty 2)}
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} {d : T.DualData C} {n : ℤ}
    {f : Z.obj DecoratedSurface.empty ⟶ Z.obj DecoratedSurface.empty}
    (hf : d.IsGraphMap (S := DecoratedSurface.empty) (S' := DecoratedSurface.empty) (V := V)
      Z.map n f) {c : k} (hc : Z.unit.hom ≫ f ≫ Z.unit.inv = c • 𝟙 _)
    {L : Submodule ℝ (singularCohomologyB ℝ (BordismB.ClosedOrientedManifold.empty 2).carrier ℝ 1)}
    {hL : (BordismB.ClosedOrientedManifold.empty 2).IsLagrangianB L}
    {m : Set (MarkedPoint C (BordismB.ClosedOrientedManifold.empty 2))} {hm : m.Finite}
    {hi : Set.InjOn MarkedPoint.pt m} :
    d.IsGraphMap (S := ⟨⟨BordismB.ClosedOrientedManifold.empty 2, L, hL⟩, m, hm, hi⟩)
      (S' := ⟨⟨BordismB.ClosedOrientedManifold.empty 2, L, hL⟩, m, hm, hi⟩) (V := V) Z.map n
        (c • 𝟙 _) := by
  have := singularCohomologyB.subsingleton_of_isEmpty
    (X := (BordismB.ClosedOrientedManifold.empty 2).carrier) ℝ ℝ 1
  obtain rfl : L = ⊥ := Subsingleton.elim _ _
  obtain rfl : m = ∅ := Set.eq_empty_of_forall_notMem fun p => isEmptyElim p.pt
  obtain rfl : f = c • 𝟙 _ := by
    rw [← cancel_epi Z.unit.hom, ← cancel_mono Z.unit.inv, Category.assoc, hc]
    simp
  exact hf

end Scalars

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C} {r r' : k}
  {D : SpecialOrbifoldDatum k θ}

/-- The pair of a closed system whose triangles have strands of the unit colour. -/
theorem smul_id_mem_strandPairs (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ)
    (hL : D.IsCanonicalStructure (orbifoldTwist D) laxForget) (Z : RTTheory k θ r)
    (Z' : RTTheory k (orbifoldTwist D) r')
    {V : BordismB (BordismB.ClosedOrientedManifold.empty 2)
      (BordismB.ClosedOrientedManifold.empty 2)}
    {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} (hor : T.IsOriented V.orientation)
    (hglue : T.IsGlued) (hT : ∀ a, T.mate a ≠ none) {c : k}
    (h : ∀ f, IsGluedValue (S := DecoratedSurface.empty) (S' := DecoratedSurface.empty) (V := V)
      D Z 0 T f → Z.unit.hom ≫ f ≫ Z.unit.inv = c • 𝟙 _)
    (h' : ∀ f, (constData (T := T) (𝟙_ D.CrossingObject) fun _ => 𝟙 _).IsGraphMap
      (S := DecoratedSurface.empty) (S' := DecoratedSurface.empty) (V := V) Z'.map 0 f →
        Z'.unit.hom ≫ f ≫ Z'.unit.inv = c • 𝟙 _)
    (o : ColouredSurface D.CrossingObject (𝟙_ (BordismB.ClosedOrientedManifold 2))) :
    (c • 𝟙 _, c • 𝟙 _) ∈ strandPairs (S := o.marked) (S' := o.marked) (V := V) Z Z' 0 T := by
  obtain ⟨w, hw⟩ := exists_isCentreWeighting T
  let d : T.DualData D.CrossingObject := constData (𝟙_ _) fun _ => 𝟙 _
  have hd : HasSmoothEnds (S := DecoratedSurface.empty) (S' := DecoratedSurface.empty)
      (V := V) (datumData D T w) :=
    ⟨fun a ha => (hT a ha).elim, RetractPair.marksMatch_of_closed hT _⟩
  have hd' : HasSmoothEnds (S := (DecoratedSurface.empty : DecoratedSurface D.CrossingObject))
      (S' := DecoratedSurface.empty) (V := V) d :=
    ⟨fun a ha => (hT a ha).elim, RetractPair.marksMatch_of_closed hT _⟩
  -- the lines without strands
  obtain ⟨f, hf⟩ := HasSmoothEnds.exists_isGraphMap (S := DecoratedSurface.empty)
    (S' := DecoratedSurface.empty) (V := V) (obj := Z.obj) Z.map hor hd 0
  let ρ : Retract D.T ((𝟙_ D.CrossingObject : D.CrossingObject).X ⊗ D.T) :=
    ⟨addStrand laxForget none, dropStrand none, addStrand_dropStrand none⟩
  have hs := RetractPair.isGraphMap_of_retract hθ hr Z hT (d := datumData D T w)
    (d' := strandData d w) (fun _ => ρ) (fun _ _ _ => rfl)
    (fun t => strandPoint_id_unit hL (T.positive t) (w t)) hf
  -- the strands alone
  obtain ⟨f', hf'⟩ := HasSmoothEnds.exists_isGraphMap
    (S := (DecoratedSurface.empty : DecoratedSurface D.CrossingObject))
    (S' := DecoratedSurface.empty) (V := V) (obj := Z'.obj) Z'.map hor hd' 0
  have h0 : systemFactor D T ≠ 0 := Units.ne_zero _
  have hn : Z.unit.hom ≫ f ≫ Z.unit.inv = ((systemFactor D T)⁻¹ * c) • 𝟙 _ := by
    rw [← smul_smul, ← h _ ⟨hor, hglue, w, hw, hd, f, hf, rfl⟩, Linear.smul_comp, Linear.comp_smul,
      smul_smul, inv_mul_cancel₀ h0, one_smul]
  refine ⟨d, w, hw, ⟨fun a ha => (hT a ha).elim, fun a ha => (hT a ha).elim, fun p => ?_,
    fun p => ?_⟩, isGraphMap_smul_id Z' hf' (h' _ hf'), _, isGraphMap_smul_id Z hs hn, ?_⟩
  · exact isEmptyElim (α := (BordismB.ClosedOrientedManifold.empty 2).carrier) p.pt
  · exact isEmptyElim (α := (BordismB.ClosedOrientedManifold.empty 2).carrier) p.pt
  · exact (congrArg (· • _) (mul_inv_cancel_left₀ h0 c).symm).trans (smul_smul _ _ _).symm

/-- **The pair of the 3-sphere**: both maps multiply by one number that is not zero. -/
theorem exists_threeSphere_mem (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (hD : D.IsSimple) (hr' : r' = D.sqrtDim r)
    (Z : RTTheory k θ r) (Z' : RTTheory k (orbifoldTwist D) r')
    (o : ColouredSurface D.CrossingObject (𝟙_ (BordismB.ClosedOrientedManifold 2))) :
    ∃ c : k, c ≠ 0 ∧ ((c • 𝟙 _, c • 𝟙 _) :
        (Z.obj (strandSurface D o.marked) ⟶ Z.obj (strandSurface D o.marked)) ×
          (Z'.obj o.marked ⟶ Z'.obj o.marked)) ∈
      Submodule.span k (bordismPairs Z Z' (BordismB.ballClass ≫ BordismB.capClass) o o) := by
  subst hr'
  have := hθ.1.1
  obtain ⟨hL, hA, hne, hdim, -, -⟩ := exists_structure (D := D) hθ hr hD
  let _ : RigidCategory D.CrossingObject := BraidedCategory.rigidCategoryOfRightRigidCategory
  obtain ⟨t, ht⟩ := exists_bordismTriangulation (BordismB.sphere 2) o.triangulation o.triangulation
  refine ⟨(D.sqrtDim r)⁻¹, inv_ne_zero hne, Submodule.subset_span
    ⟨BordismB.sphere 2, t, 0, BordismB.ballClass_comp_capClass.symm, ht, ?_⟩⟩
  have hor := isOriented_orbifoldSystem t
  have hglue : (orbifoldSystem t).IsGlued := FieldTheoryResults.RimSystem.isGlued_ofTriangulation _ _
  have hfree : ∀ a, (orbifoldSystem t).mate a ≠ none := fun a ha => by
    obtain ⟨s, -⟩ | ⟨s, -⟩ := (freeFaces_orbifoldSystem t).le ⟨a, ha, rfl⟩ <;>
    exact isEmptyElim (α := (BordismB.ClosedOrientedManifold.empty 2).carrier)
      (s.toSingular (stdSimplex.vertex 0))
  exact smul_id_mem_strandPairs hθ hr hL Z Z' hor hglue hfree
    (fun f => FurtherProofs.Orbifold.number_isGluedValue_sphere hθ hr hD Z hfree)
    (fun f => number_unitSystem hA hdim Z' hor hglue hfree) o

end FurtherTheorems.GeneralisedOrbifolds

end
