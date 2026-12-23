import Canon.Lemmas.DefectTQFT.TuraevViro.SphereColourings
import Canon.Lemmas.HomotopyGroup.Basic
import Canon.Lemmas.Links3.HQFT.LoopedThreeSphere
import Canon.Lemmas.StateSum.VecGLines
import Canon.Lemmas.TensorCat.VecG.Grading
import Canon.Topology.EilenbergMacLane.Pointed

/-!
# State sums of graded categories with degrees that have no simple objects

Vector spaces, all in the neutral degree of a grading by the integers, have one simple object in
this degree and none in the others.  On the 3-sphere their state sum is `1` for the constant map and
`0` for homotopic maps that take some edges round the circle.

* `HQFT.not_forall_exists_stateSumHQFT`: no theory has these values.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT Published3
open groupCohomology (mulCocycles₃)

noncomputable section

namespace HQFT

namespace NeutralVectorSpaces

/-- The number of simple objects of each degree. -/
abbrev number (a : Multiplicative ℤ) : ℕ := if a = 1 then 1 else 0

/-- The simple object, a line. -/
abbrev line (a : Multiplicative ℤ) (_ : Fin (number a)) : VecG ℂ (1 : mulCocycles₃ Unit ℂˣ) :=
  VecG.single ℂ _ ()

theorem isSimpleObject_line (a : Multiplicative ℤ) (i : Fin (number a)) :
    IsSimpleObject ℂ (line a i) :=
  VecG.isSimpleObject_single _

/-- The grading of vector spaces with all of them in the neutral degree. -/
abbrev grading : Grading (Multiplicative ℤ) (VecG ℂ (1 : mulCocycles₃ Unit ℂˣ)) :=
  VecG.gradingOfHom 1

/-- Every degree is semisimple, with the given simple objects. -/
theorem component_grading (a : Multiplicative ℤ) : (∀ i, grading.component a (line a i)) ∧
    (∀ i j, Nonempty (line a i ≅ line a j) → i = j) ∧
    ∀ Y, grading.component a Y → ∃ (m : ℕ) (s : Fin m → Fin (number a))
      (b : Bicone fun i => line a (s i)), Nonempty b.IsBilimit ∧ Nonempty (Y ≅ b.pt) := by
  refine ⟨fun i => ?_, fun i j _ => ?_, fun Y hY => ?_⟩
  · obtain rfl : a = 1 := by
      by_contra ha
      exact absurd i.2 (by simp [number, ha])
    exact fun _ => rfl
  · have h1 : number a ≤ 1 := by
      unfold number
      split_ifs <;> simp
    exact Fin.ext (by omega)
  · obtain ⟨m, g, b, hg, hb, e⟩ := VecG.exists_decomposition_single Y
    refine ⟨m, fun i => ⟨0, ?_⟩, b, hb, e⟩
    obtain ⟨j, -⟩ := hg i
    have : 1 = a := hY j
    simp [number, ← this]

theorem sphericalTrace_line :
    StateSum.sphericalTrace ℂ (VecG.single ℂ (1 : mulCocycles₃ Unit ℂˣ) ()) (𝟙 _) = 1 := by
  rw [StateSum.sphericalTrace_id, VecG.scalarDim_eq]
  simp

variable {M : Type*} [TopologicalSpace M] (T : TriangulationB M) (oT : T.Orientation 3)
  {α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → Multiplicative ℤ}

/-- The state sum is `0` if some edge has a holonomy other than `1`. -/
theorem gradedStateSum_eq_zero {e} (h : α e ≠ 1) :
    gradedStateSum ℂ number line isSimpleObject_line T oT α = 0 := by
  have : IsEmpty (∀ e, Fin (number (α e)⁻¹)) :=
    ⟨fun ℓ => absurd (ℓ e).2 (by simp [number, h])⟩
  rw [gradedStateSum, finsum_of_isEmpty, mul_zero]

/-- The state sum is `1` if all edges have the holonomy `1`. -/
theorem gradedStateSum_eq_one (hT : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold)
    (h : ∀ e, α e = 1) : gradedStateSum ℂ number line isSimpleObject_line T oT α = 1 := by
  have hu (a : Multiplicative ℤ) (ha : a = 1) : number a = 1 := if_pos ha
  have : Unique (Fin (number 1)) := (Equiv.cast (congrArg Fin (hu 1 rfl))).unique
  have : ∀ e, Unique (Fin (number (α e)⁻¹)) := fun e =>
    (Equiv.cast (congrArg Fin (hu _ (by rw [h, inv_one])))).unique
  rw [gradedStateSum, finsum_unique, PivotalCategoryB.categoryDim, finsum_unique,
    ← StateSum.sphericalTrace_id, sphericalTrace_line]
  simp only [sphericalTrace_line, finprod_one, mul_one, one_pow, inv_one, one_mul]
  refine (VecG.simplicialInvariant_lines hT oT.negSigns (fun a => VecG.single ℂ _ a)
    (fun _ => VecG.isSimpleObject_single _) (fun _ => Iso.refl _) fun _ => ()).trans ?_
  refine finprod_eq_one_of_forall_eq_one fun t => ?_
  rw [if_pos ⟨rfl, rfl, rfl, rfl⟩]
  simp

end NeutralVectorSpaces

open NeutralVectorSpaces

/-- **Degrees without simple objects.**  It is not true that every additive spherical graded
category whose degrees are semisimple with finitely many simple objects, possibly none, and for
which `dim(C₁)` is not zero has a theory with the following values: on a closed manifold with a map
to a pointed `K(G, 1)`, the state sum of every triangulation and every homotopic map that takes the
vertices to the base point.  With simple objects in every degree it is true:
`HQFT.exists_stateSumHQFT`.

For vector spaces in the neutral degree and the constant map of the 3-sphere the sum is `1`, and `0`
after the vertices have moved round different loops. -/
theorem not_forall_exists_stateSumHQFT :
    ¬ ∀ (k : Type) [Field k] [IsAlgClosed k] (G : Type) [Group G] (X : Type) [TopologicalSpace X]
      (x : X) (K : PointedEilenbergMacLaneOne G X x) (C : Type 1) [Category.{0} C] [Preadditive C]
      [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
      [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
      [HasFiniteBiproducts C] (γ : Grading G C) (n : G → ℕ) (S : ∀ a, Fin (n a) → C)
      (hS : ∀ a i, IsSimpleObject k (S a i)),
      (∀ a, (∀ i, γ.component a (S a i)) ∧ (∀ i j, Nonempty (S a i ≅ S a j) → i = j) ∧
        ∀ Y, γ.component a Y → ∃ (m : ℕ) (s : Fin m → Fin (n a)) (b : Bicone fun i => S a (s i)),
          Nonempty b.IsBilimit ∧ Nonempty (Y ≅ b.pt)) →
      ∑ i, StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2 ≠ 0 →
      ∃ H : HQFT.{0} X x 2 k, ∀ (W : XCobordism.{0} X x 2) (h₀ : IsEmpty W.xBase₀.M)
        (h₁ : IsEmpty W.xBase₁.M) (T : TriangulationB W.W) (oT : T.Orientation 3) (g : C(W.W, X))
        (α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G),
        T.complex.toPreAbstractSimplicialComplex.IsSingularManifold →
        Manifold.IsFundamentalCycle W.orientation.toOrientation oT.singularChain →
        W.charMap.Homotopic g → HasEdgeHolonomy T g K.fundamentalGroupEquiv α →
          H.unitIso _ h₁ (H.τ W ((H.unitIso _ h₀).symm 1)) = gradedStateSum k n S hS T oT α := by
  intro h
  have hX : IsEilenbergMacLaneOneB (Multiplicative ℤ) Circle := by
    refine ⟨inferInstance, fun z => ⟨⟨Circle.fundamentalGroupEquiv z⟩, fun n hn => ?_⟩⟩
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact Circle.isCoveringMap_exp.subsingleton_homotopyGroup_base t
      (HomotopyGroup.subsingleton_of_module t)
  obtain ⟨H, hH⟩ := h ℂ (Multiplicative ℤ) Circle (Circle.exp 0) ⟨hX, Winding.circleEquiv _⟩
    (VecG ℂ (1 : mulCocycles₃ Unit ℂˣ)) grading number line isSimpleObject_line component_grading
    (by simp [sphericalTrace_line])
  have h₀ : IsEmpty (SphereCobordism.xCobordism (Circle.exp 0)).xBase₀.M :=
    inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M)
  let oT : SphereCobordism.triangulation.Orientation 3 :=
    ⟨SphereCobordism.sign, (Manifold.sphereTriangulationOrientation 3).boundary_eq_zero⟩
  let α (c : Fin 5 → Path (Circle.exp 0) (Circle.exp 0)) := edgeHolonomy (Winding.circleEquiv _)
    SphereCobordism.triangulation (ContinuousMap.const _ (Circle.exp 0)) c
  have hc (c) : H.unitIso _ h₀ (H.τ (SphereCobordism.xCobordism _) ((H.unitIso _ h₀).symm 1)) =
      gradedStateSum ℂ number line isSimpleObject_line SphereCobordism.triangulation oT (α c) := by
    obtain ⟨f, hf, -, hα⟩ := (VertexPaths.exists_hasEdgeHolonomy_iff SphereCobordism.triangulation
      (Winding.circleEquiv _) (ContinuousMap.const _ _) (Set.empty_subset _) (α c)).2
        ⟨c, fun v hv => hv.elim, rfl⟩
    exact hH (SphereCobordism.xCobordism _) h₀ h₀ _ oT f _ TuraevViro.isSingularManifold_sphere
      (SphereCobordism.isFundamentalCycle _) hf.homotopic hα
  have h1 := (hc fun _ => .refl _).trans (gradedStateSum_eq_one _ oT
    TuraevViro.isSingularManifold_sphere fun e =>
      (LoopedSphere.edgeHolonomy_const _ _ _ e).trans (inv_mul_cancel _))
  let e : SphereCobordism.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge :=
    ⟨((0 : Fin 5), (1 : Fin 5)), Fin.zero_lt_one, Finset.insert_nonempty _ _,
      (by decide : ({0, 1} : Finset (Fin 5)) ≠ Finset.univ)⟩
  have h2 := (hc LoopedSphere.threeLoops).trans (gradedStateSum_eq_zero _ oT (e := e) fun he =>
    absurd ((LoopedSphere.circleEquiv_constSystem e).symm.trans he) (by decide))
  exact zero_ne_one (h2.symm.trans h1)

end HQFT
