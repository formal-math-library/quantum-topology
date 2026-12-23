/-
Assignments of points and the empty scheme that tell bordisms apart by their components.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Algebra
import Canon.Bordism.Monoidal
import Canon.Bordism.TwoDim
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.Genus
import Canon.Lemmas.Hamiltonian.Point

/-!
# Assignments that are no functors

Let `P` be a condition on whether a component of a bordism meets the incoming end and whether it
meets the outgoing one.  Bordisms with a component of this kind go to the empty scheme and the
others to a point.  For every group this respects disjoint unions and relabellings.  It need not
respect gluing: with closed components the two discs go to points, but not the sphere.

## Main definitions

* `HamiltonianWitness.HasComponent P f`: some component satisfies `P`.
* `HamiltonianWitness.componentTest P G f`: the assignment.
* `HamiltonianWitness.closedTest G f`: the assignment for closed components.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct
open CategoryTheory BordismB

namespace HamiltonianWitness

variable {M N M' N' : ClosedOrientedManifold 1} {P : Prop → Prop → Prop}

/-- Some component of the bordism satisfies `P`, which is told whether the component meets the
incoming end and whether it meets the outgoing end. -/
def HasComponentOf (P : Prop → Prop → Prop) (V : BordismB M N) : Prop :=
  ∃ c, P (c ∈ Set.range V.compIn) (c ∈ Set.range V.compOut)

/-- Some component of the class of bordisms satisfies `P`. -/
def HasComponent (P : Prop → Prop → Prop) (f : Hom M N) : Prop :=
  ∃ V, Hom.mk V = f ∧ HasComponentOf P V

/-- The range of a map carried along by two bijections. -/
theorem mem_range_iff_of_comm {A A' C C' : Type*} (a : A ≃ A') (c : C ≃ C') {p : A → C}
    {q : A' → C'} (h : ∀ x, c (p x) = q (a x)) (y : C) : c y ∈ Set.range q ↔ y ∈ Set.range p := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨a.symm x, c.injective (by rw [h, a.apply_symm_apply, hx])⟩
  · rintro ⟨x, rfl⟩
    exact ⟨a x, (h x).symm⟩

/-- Equivalent bordisms both have such a component or neither. -/
theorem hasComponentOf_of_equiv {V V' : BordismB M N} (hV : HasComponentOf P V) (h : V.Equiv V') :
    HasComponentOf P V' := by
  obtain ⟨ψ, hin, hout⟩ := h.exists_homeomorph
  obtain ⟨c, hc⟩ := hV
  refine ⟨ψ.connectedComponentsEquiv c, ?_⟩
  rwa [mem_range_iff_of_comm (Equiv.refl _) ψ.connectedComponentsEquiv (p := V.compIn) fun a ↦ by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
      exact congrArg ConnectedComponents.mk (hin x),
    mem_range_iff_of_comm (Equiv.refl _) ψ.connectedComponentsEquiv (p := V.compOut) fun a ↦ by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
      exact congrArg ConnectedComponents.mk (hout x)]

/-- The property read on a representative. -/
theorem hasComponent_mk {V : BordismB M N} : HasComponent P (Hom.mk V) ↔ HasComponentOf P V :=
  ⟨fun ⟨_, h, hV⟩ ↦ hasComponentOf_of_equiv hV (Quotient.exact h), fun h ↦ ⟨V, rfl, h⟩⟩

/-- A disjoint union has such a component when one of the summands has. -/
theorem hasComponent_tensor (f : Hom M N) (g : Hom M' N') :
    HasComponent P (f.tensor g) ↔ HasComponent P f ∨ HasComponent P g := by
  obtain ⟨V, rfl⟩ := f.exists_rep
  obtain ⟨V', rfl⟩ := g.exists_rep
  rw [show (Hom.mk V).tensor (Hom.mk V') = Hom.mk (V.sum V') from rfl, hasComponent_mk,
    hasComponent_mk, hasComponent_mk]
  have h : HasComponentOf P (V.sum V') ↔ ∃ c, P (c ∈ Set.range (Sum.map V.compIn V'.compIn))
      (c ∈ Set.range (Sum.map V.compOut V'.compOut)) :=
    (ConnectedComponents.equivSum V.carrier V'.carrier).exists_congr fun c ↦ iff_of_eq
      (congrArg₂ P (propext (mem_range_iff_of_comm _ _ (compIn_sum V V') c).symm)
        (propext (mem_range_iff_of_comm _ _ (compOut_sum V V') c).symm))
  rw [h, Sum.exists]
  simp [HasComponentOf]

/-- Relabelling the incoming end keeps these components. -/
theorem hasComponent_ofDiffeo_comp (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M'.carrier)
    (hf : M.orientation.Preserves M'.orientation f) (g : M' ⟶ N) :
    HasComponent P ((Hom.ofDiffeo f hf).comp g) ↔ HasComponent P g := by
  obtain ⟨V, rfl⟩ := Hom.exists_rep g
  rw [Hom.ofDiffeo_comp_mk, hasComponent_mk, hasComponent_mk]
  refine exists_congr fun c ↦ iff_of_eq (congrArg₂ P (propext
    (mem_range_iff_of_comm f.toHomeomorph.connectedComponentsEquiv (Equiv.refl _) (fun a ↦ ?_)
      c).symm) rfl)
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
  rfl

/-- A connected bordism has only one component. -/
theorem hasComponent_mk_of_connected {V : BordismB M N} [ConnectedSpace V.carrier] :
    HasComponent P (Hom.mk V) ↔ P (Nonempty M.carrier) (Nonempty N.carrier) := by
  have h : ∀ {A : ClosedOrientedManifold 1} (p : ConnectedComponents A.carrier →
      ConnectedComponents V.carrier) (c), (c ∈ Set.range p) = Nonempty A.carrier :=
    fun p c ↦ propext ⟨fun ⟨a, _⟩ ↦ ⟨(ConnectedComponents.surjective_coe a).choose⟩,
      fun ⟨x⟩ ↦ ⟨ConnectedComponents.mk x, Subsingleton.elim _ _⟩⟩
  rw [hasComponent_mk, HasComponentOf]
  simp only [h, exists_const]

/-- Every component of an identity meets both ends. -/
theorem hasComponent_id (M : ClosedOrientedManifold 1) :
    HasComponent P (𝟙 M : M ⟶ M) ↔ Nonempty M.carrier ∧ P True True := by
  have hM : M.orientation.Preserves M.orientation (Diffeomorph.refl (𝓡 1) M.carrier ∞) :=
    Manifold.Orientation.Preserves.id _
  have hi : Function.Surjective (cylinder M).compIn := (bijective_compIn_ofDiffeo _ hM).surjective
  have ho : Function.Surjective (cylinder M).compOut := fun c ↦ by
    obtain ⟨a, rfl⟩ := hi c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    exact ⟨_, compOut_ofDiffeo _ hM x⟩
  have h : ∀ c, P (c ∈ Set.range (cylinder M).compIn) (c ∈ Set.range (cylinder M).compOut) ↔
      P True True := fun c ↦ iff_of_eq (congrArg₂ P (eq_true (hi c)) (eq_true (ho c)))
  refine hasComponent_mk.trans ((exists_congr h).trans ⟨fun ⟨c, hc⟩ ↦ ⟨?_, hc⟩, fun ⟨⟨x⟩, hx⟩ ↦
    ⟨(cylinder M).compIn (ConnectedComponents.mk x), hx⟩⟩)
  exact ⟨(ConnectedComponents.surjective_coe (hi c).choose).choose⟩

/-- The component of the pair of pants followed by the disc meets the incoming end alone. -/
theorem hasComponent_pants_comp_cap :
    HasComponent P (Hom.comp (Hom.mk pants) (Hom.mk cap)) ↔ P True False := by
  have := connectedSpace_pants
  have := connectedSpace_cap
  obtain ⟨X, j₁, j₂, h⟩ := exists_isGluing pants cap
  let x : ConnectedComponents (circle.sum circle).carrier :=
    ConnectedComponents.mk (.inl (1 : Circle))
  have hi : ∀ c : ConnectedComponents X.carrier, c ∈ Set.range X.compIn := fun c ↦ by
    obtain ⟨a, rfl⟩ := h.compMap_surjective c
    let y : ConnectedComponents circle.carrier := ConnectedComponents.mk (1 : Circle)
    refine ⟨x, (h.compMap_compIn x).symm.trans ?_⟩
    rcases a with a | a
    · exact congrArg (h.compMap ∘ Sum.inl) (Subsingleton.elim _ _)
    · refine (congrArg (h.compMap ∘ Sum.inl) (Subsingleton.elim _ (pants.compOut y))).trans
        ((h.compMap_edge y).trans ?_)
      exact congrArg (h.compMap ∘ Sum.inr) (Subsingleton.elim _ _)
  have ho : ∀ c : ConnectedComponents X.carrier, c ∉ Set.range X.compOut := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    exact isEmptyElim (α := Empty) x
  rw [Hom.mk_comp_mk_eq_of_isGluing h, hasComponent_mk]
  refine (exists_congr fun c ↦ iff_of_eq (congrArg₂ P (eq_true (hi c)) (eq_false (ho c)))).trans
    ⟨fun ⟨_, hc⟩ ↦ hc, fun hc ↦ ⟨X.compIn x, hc⟩⟩

/-- Some component of the class of bordisms has no boundary. -/
abbrev HasClosedComponent (f : Hom M N) : Prop :=
  HasComponent (fun i o ↦ ¬ (i ∨ o)) f

/-- A connected bordism with an end has no closed component. -/
theorem not_hasClosedComponent_mk {V : BordismB M N} [ConnectedSpace V.carrier]
    (h : Nonempty M.carrier ∨ Nonempty N.carrier) : ¬ HasClosedComponent (Hom.mk V) :=
  fun hV ↦ hasComponent_mk_of_connected.1 hV h

/-- An identity has no closed component. -/
theorem not_hasClosedComponent_id (M : ClosedOrientedManifold 1) :
    ¬ HasClosedComponent (𝟙 M : M ⟶ M) :=
  fun hV ↦ ((hasComponent_id M).1 hV).2 (.inl True.intro)

/-- The disc followed by the cap closes up. -/
theorem hasClosedComponent_disc_comp_cap :
    HasClosedComponent ((Hom.mk disc).comp (Hom.mk cap)) := by
  obtain ⟨X, j₁, j₂, h⟩ := exists_isGluing disc cap
  rw [show (Hom.mk disc).comp (Hom.mk cap) = Hom.mk X from Hom.mk_comp_mk_eq_of_isGluing h]
  have := connectedSpace_disc
  obtain ⟨x⟩ : Nonempty disc.carrier := inferInstance
  refine hasComponent_mk.2 ⟨ConnectedComponents.mk (j₁ x), ?_⟩
  rintro (⟨a, -⟩ | ⟨a, -⟩) <;> obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe a <;>
    exact isEmptyElim (α := Empty) y

/-- The cap beside a sphere, a bordism from the circle to the empty manifold, has a closed
component. -/
theorem exists_cap_sphere :
    ∃ V : BordismB circle (ClosedOrientedManifold.empty 1), HasClosedComponent (Hom.mk V) := by
  obtain ⟨X, j₁, j₂, h⟩ := exists_isGluing cap (BordismB.sphere 1)
  obtain ⟨x⟩ := BordismB.nonempty_sphere_carrier 1
  refine ⟨X, hasComponent_mk.2 ⟨h.compMap (.inr (ConnectedComponents.mk x)), ?_⟩⟩
  rintro (⟨a, ha⟩ | ⟨a, -⟩)
  · have h' := h.eqvGen_of_compMap_eq _ _ ((h.compMap_compIn a).trans ha)
    have key : ∀ u v, Relation.EqvGen (fun u v ↦ ∃ e : ConnectedComponents
        (ClosedOrientedManifold.empty 1).carrier, u = Sum.inl (cap.compOut e) ∧
          v = Sum.inr ((BordismB.sphere 1).compIn e)) u v → u = v := fun u v huv ↦ by
      induction huv with
      | rel _ _ he =>
        obtain ⟨e, -⟩ := he
        obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe e
        exact isEmptyElim (α := Empty) y
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact Sum.inl_ne_inr (key _ _ h')
  · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe a
    exact isEmptyElim (α := Empty) y

open scoped Classical in
/-- The assignment: the empty scheme on bordisms with a component that satisfies `P`, else a
point. -/
def componentTest (P : Prop → Prop → Prop) (G : ComplexAlgebraicGroup) (f : Hom M N) :
    HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G :=
  if HasComponent P f then trivial _ (PoissonPlane.zeroBracket ℂ PUnit) else point' G _

/-- On a bordism with such a component the assignment has no point. -/
theorem subsingleton_componentTest (G : ComplexAlgebraicGroup) {f : Hom M N}
    (h : HasComponent P f) : Subsingleton (componentTest P G f).carrier := by
  classical
  rw [componentTest, if_pos h]
  exact inferInstanceAs (Subsingleton PUnit)

/-- Without such a component the assignment is a point. -/
theorem componentTest_of_not (G : ComplexAlgebraicGroup) {f : Hom M N}
    (h : ¬ HasComponent P f) : componentTest P G f = point' G _ := by
  classical
  exact if_neg h

/-- An algebra without a point is isomorphic to another one. -/
theorem isomorphic_of_subsingleton {ι : Type} {H : ι → ComplexAlgebraicGroup}
    (X Y : HamiltonianAlgebra H) [Subsingleton X.carrier] [Subsingleton Y.carrier] :
    X.Isomorphic Y :=
  HamiltonianAlgebra.isomorphic_iff.2 ⟨AlgEquiv.ofAlgHom
      { toFun := fun _ ↦ 0
        map_one' := Subsingleton.elim _ _
        map_mul' := fun _ _ ↦ Subsingleton.elim _ _
        map_zero' := rfl
        map_add' := fun _ _ ↦ Subsingleton.elim _ _
        commutes' := fun _ ↦ Subsingleton.elim _ _ }
      { toFun := fun _ ↦ 0
        map_one' := Subsingleton.elim _ _
        map_mul' := fun _ _ ↦ Subsingleton.elim _ _
        map_zero' := rfl
        map_add' := fun _ _ ↦ Subsingleton.elim _ _
        commutes' := fun _ ↦ Subsingleton.elim _ _ }
      (AlgHom.ext fun _ ↦ Subsingleton.elim _ _) (AlgHom.ext fun _ ↦ Subsingleton.elim _ _),
    fun _ _ ↦ Subsingleton.elim _ _, fun _ _ _ ↦ Subsingleton.elim _ _,
    fun _ _ ↦ Subsingleton.elim _ _⟩

/-- A product with an algebra without a point has none. -/
theorem isProduct_of_subsingleton {ι κ μ : Type} {K : μ → ComplexAlgebraicGroup} {p : ι → μ}
    {q : κ → μ} (hpq : Function.Bijective (Sum.elim p q))
    (X : HamiltonianAlgebra fun i ↦ K (p i)) (Y : HamiltonianAlgebra fun j ↦ K (q j))
    (P : HamiltonianAlgebra K) (h : Subsingleton X.carrier ∨ Subsingleton Y.carrier)
    [Subsingleton P.carrier] : X.IsProduct Y P := by
  have : Subsingleton (X.carrier ⊗[ℂ] Y.carrier) := by
    refine subsingleton_of_zero_eq_one ?_
    rcases h with h | h
    · rw [Algebra.TensorProduct.one_def, Subsingleton.elim (1 : X.carrier) 0,
        TensorProduct.zero_tmul]
    · rw [Algebra.TensorProduct.one_def, Subsingleton.elim (1 : Y.carrier) 0,
        TensorProduct.tmul_zero]
  exact HamiltonianAlgebra.isProduct_iff_tmul.2 ⟨hpq, AlgEquiv.ofAlgHom
      { toFun := fun _ ↦ 0
        map_one' := Subsingleton.elim _ _
        map_mul' := fun _ _ ↦ Subsingleton.elim _ _
        map_zero' := rfl
        map_add' := fun _ _ ↦ Subsingleton.elim _ _
        commutes' := fun _ ↦ Subsingleton.elim _ _ }
      { toFun := fun _ ↦ 0
        map_one' := Subsingleton.elim _ _
        map_mul' := fun _ _ ↦ Subsingleton.elim _ _
        map_zero' := rfl
        map_add' := fun _ _ ↦ Subsingleton.elim _ _
        commutes' := fun _ ↦ Subsingleton.elim _ _ }
      (AlgHom.ext fun _ ↦ Subsingleton.elim _ _) (AlgHom.ext fun _ ↦ Subsingleton.elim _ _),
    fun _ _ ↦ Subsingleton.elim _ _, fun _ _ _ _ ↦ Subsingleton.elim _ _,
    fun _ _ _ _ ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _,
    fun _ _ ↦ Subsingleton.elim _ _⟩

/-- The assignment respects disjoint unions. -/
theorem isProduct_componentTest (P : Prop → Prop → Prop) (G : ComplexAlgebraicGroup) (f : Hom M N)
    (g : Hom M' N') : HamiltonianAlgebra.IsProduct (K := fun _ ↦ G)
      (p := Sum.map (continuous_inl : Continuous (Sum.inl : M.carrier → M.carrier ⊕ M'.carrier)
          ).connectedComponentsMap
        (continuous_inl : Continuous (Sum.inl : N.carrier → N.carrier ⊕ N'.carrier)
          ).connectedComponentsMap)
      (q := Sum.map (continuous_inr : Continuous (Sum.inr : M'.carrier → M.carrier ⊕ M'.carrier)
          ).connectedComponentsMap
        (continuous_inr : Continuous (Sum.inr : N'.carrier → N.carrier ⊕ N'.carrier)
          ).connectedComponentsMap)
      (componentTest P G f) (componentTest P G g) (componentTest P G (f.tensor g)) := by
  have hb := bijective_ends M.carrier N.carrier M'.carrier N'.carrier
  by_cases h : HasComponent P (f.tensor g)
  · have := subsingleton_componentTest G h
    exact isProduct_of_subsingleton hb _ _ _ (((hasComponent_tensor f g).1 h).imp
      (subsingleton_componentTest G) (subsingleton_componentTest G))
  · have hfg := (not_congr (hasComponent_tensor f g)).1 h
    rw [componentTest_of_not G h, componentTest_of_not G fun hf ↦ hfg (.inl hf),
      componentTest_of_not G fun hg ↦ hfg (.inr hg)]
    exact isProduct_point G hb

/-- The assignment respects relabelling of the incoming end. -/
theorem isomorphic_componentTest (P : Prop → Prop → Prop) (G : ComplexAlgebraicGroup)
    (f : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M'.carrier)
    (hf : M.orientation.Preserves M'.orientation f) (g : M' ⟶ N)
    (e : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ≃
      ConnectedComponents M'.carrier ⊕ ConnectedComponents N.carrier) :
    (componentTest P G ((Hom.ofDiffeo f hf).comp g)).Isomorphic
      ((componentTest P G g).reindex e) := by
  have hiff := hasComponent_ofDiffeo_comp (P := P) f hf g
  by_cases h : HasComponent P g
  · have := subsingleton_componentTest G (hiff.2 h)
    have : Subsingleton ((componentTest P G g).reindex e).carrier := subsingleton_componentTest G h
    exact isomorphic_of_subsingleton _ _
  · rw [componentTest_of_not G h, componentTest_of_not G (mt hiff.1 h)]
    exact isomorphic_point G e

/-- The assignment for closed components. -/
abbrev closedTest (G : ComplexAlgebraicGroup) (f : Hom M N) :
    HamiltonianAlgebra fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ G :=
  componentTest (fun i o ↦ ¬ (i ∨ o)) G f

/-- The two discs go to points and their gluing to the empty scheme. -/
theorem closedTest_discs (G : ComplexAlgebraicGroup) :
    Function.Bijective (algebraMap ℂ (closedTest G (Hom.mk disc)).carrier) ∧
      Function.Bijective (algebraMap ℂ (closedTest G (Hom.mk cap)).carrier) ∧
        ¬ Function.Bijective
          (algebraMap ℂ (closedTest G ((Hom.mk disc).comp (Hom.mk cap))).carrier) := by
  have := connectedSpace_disc
  have := connectedSpace_cap
  refine ⟨?_, ?_, fun h ↦ ?_⟩
  · rw [closedTest, componentTest_of_not G (not_hasClosedComponent_mk (.inr ⟨(1 : Circle)⟩))]
    exact Function.bijective_id
  · rw [closedTest, componentTest_of_not G (not_hasClosedComponent_mk (.inl ⟨(1 : Circle)⟩))]
    exact Function.bijective_id
  · have := subsingleton_componentTest G hasClosedComponent_disc_comp_cap
    exact one_ne_zero (h.injective (Subsingleton.elim _ _) : (1 : ℂ) = 0)

end HamiltonianWitness

end
