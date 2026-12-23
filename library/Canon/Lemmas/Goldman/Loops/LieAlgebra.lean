/-
The Goldman Lie algebra of the free homotopy classes of loops of an oriented surface.
-/
import Canon.Lemmas.Goldman.Loops.ClassPairing
import Canon.Lemmas.Goldman.Loops.InteriorComponent

/-!
# The Goldman Lie algebra

On every oriented surface, with boundary or corners, connected or not, Goldman's bracket of a
generic pair depends only on the two free homotopy classes, and gives a Lie bracket on the free
abelian group on the classes.  A push into the interior reduces this to curves in the interior,
where each component is a connected surface without boundary; curves in different components do
not meet.

* `Goldman.FreeLoopClass.component`: the component of the surface in which a class lives.
* `Goldman.hasWellDefinedBracket`: independence of the generic pair.
* `Goldman.classPairing_jacobi`: the Jacobi identity.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Goldman

/-- The path component in which a class of loops lives. -/
def FreeLoopClass.component {S : Type*} [TopologicalSpace S] :
    FreeLoopClass S → ZerothHomotopy S :=
  Quotient.lift (fun l => ZerothHomotopy.mk (l 1)) fun a b h => by
    obtain ⟨F⟩ := h
    exact ZerothHomotopy.sound (F.evalAt 1)

section Components

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- A closed curve lies in the component of its class. -/
theorem component_curveClass (α : C^∞⟮𝓡 1, Circle; J, S⟯) (s : Circle) :
    (curveClass α).component = ZerothHomotopy.mk (α s) := by
  obtain ⟨u, rfl⟩ := Circle.exists_exp_two_pi_mul s
  refine ZerothHomotopy.sound
    { toFun := fun t => α (Circle.exp (2 * Real.pi * ((t : ℝ) * u)))
      continuous_toFun := α.contMDiff.continuous.comp (by fun_prop)
      source' := by simp [Circle.exp_zero]
      target' := by simp }

/-- The class of the image of a curve is the image of its class. -/
theorem map_curveClass {H' : Type*} [TopologicalSpace H']
    {J' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H'} {T : Type*} [TopologicalSpace T]
    [ChartedSpace H' T] (f : C^∞⟮J, S; J', T⟯) (α : C^∞⟮𝓡 1, Circle; J, S⟯) :
    FreeLoopClass.map ⟨f, f.contMDiff.continuous⟩ (curveClass α) = curveClass (f.comp α) :=
  rfl

/-- The product at a crossing lies in the component of the curves. -/
theorem component_productLoop (α β : C^∞⟮𝓡 1, Circle; J, S⟯) {s t : Circle} (h : α s = β t) :
    (FreeLoopClass.mk (productLoop α β s t h)).component = (curveClass α).component := by
  rw [component_curveClass α s]
  refine congrArg ZerothHomotopy.mk ?_
  have e : (1 : Circle) = Circle.exp (2 * Real.pi * ((0 : unitInterval) : ℝ)) := by simp
  conv_lhs => rw [e]
  rw [productLoop, circleMapOfLoop_exp, Path.source]

variable [IsManifold J ∞ S]

/-- Curves in different components have zero bracket. -/
theorem loopBracket_eq_zero_of_component_ne (o : Manifold.Orientation J S)
    {α β : C^∞⟮𝓡 1, Circle; J, S⟯}
    (h : (curveClass α).component ≠ (curveClass β).component) : loopBracket o α β = 0 := by
  have : IsEmpty {st : Circle × Circle // α st.1 = β st.2} := ⟨fun st => h (by
    rw [component_curveClass α st.1.1, component_curveClass β st.1.2, st.2])⟩
  exact finsum_of_isEmpty _

/-- The classes in the bracket of two curves lie in the component of the curves. -/
theorem component_of_mem_support_loopBracket (o : Manifold.Orientation J S)
    {α β : C^∞⟮𝓡 1, Circle; J, S⟯} {x : FreeLoopClass S}
    (hx : x ∈ (loopBracket o α β).support) : x.component = (curveClass α).component := by
  classical
  revert x
  refine finsum_induction (p := fun u : FreeLoopClass S →₀ ℤ =>
    ∀ {x}, x ∈ u.support → x.component = (curveClass α).component) (fun {x} hx => by simp at hx)
    (fun u v hu hv {x} hx => ?_) fun st {x} hx => ?_
  · rcases Finset.mem_union.1 (Finsupp.support_add hx) with h | h
    exacts [hu h, hv h]
  · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hx)]
    exact component_productLoop α β st.2

variable [T2Space S]

/-- Every pair of curves is carried by an orientation preserving injection homotopic to the
identity to a pair through interior points, with the same classes and bracket. -/
theorem exists_interior_pair (o : Manifold.Orientation J S) {α β : C^∞⟮𝓡 1, Circle; J, S⟯}
    (h : IsGenericPair α β) :
    ∃ α₁ β₁ : C^∞⟮𝓡 1, Circle; J, S⟯, IsGenericPair α₁ β₁ ∧
      (∀ z, J.IsInteriorPoint (α₁ z)) ∧ (∀ z, J.IsInteriorPoint (β₁ z)) ∧
      curveClass α₁ = curveClass α ∧ curveClass β₁ = curveClass β ∧
      loopBracket o α₁ β₁ = loopBracket o α β := by
  obtain ⟨f, hinj, hor, hK, G, -⟩ := Manifold.exists_orientedPush o
    ((isCompact_range α.contMDiff.continuous).union (isCompact_range β.contMDiff.continuous))
  have hid : FreeLoopClass.map (⟨f, f.contMDiff.continuous⟩ : C(S, S)) = id :=
    FreeLoopClass.map_eq_id ⟨G.symm⟩
  have hcls : ∀ γ : C^∞⟮𝓡 1, Circle; J, S⟯, curveClass (f.comp γ) = curveClass γ := fun γ =>
    congrFun hid (curveClass γ)
  refine ⟨f.comp α, f.comp β, (isGenericPair_comp_iff hinj fun x => ?_).2 h,
    fun z => hK _ (Or.inl (mem_range_self z)), fun z => hK _ (Or.inr (mem_range_self z)),
    hcls α, hcls β, ?_⟩
  · obtain ⟨A, hA, -⟩ := hor x
    intro v w hvw
    exact A.injective ((hA v).trans (hvw.trans (hA w).symm))
  · rw [loopBracket_comp o o f hinj hor, hid, Finsupp.mapDomain_id]

omit [T2Space S] in
/-- The inclusion of an interior component has injective differentials. -/
theorem injective_mfderiv_componentMap (o : Manifold.Orientation J S) (x₀ : S)
    (x : ComponentSurface J x₀) :
    Function.Injective (mfderiv (𝓡 2) J (componentMap J x₀) x) := by
  obtain ⟨A, hA, -⟩ := componentMap_preservesAt o x₀ x
  intro v w hvw
  exact A.injective ((hA v).trans (hvw.trans (hA w).symm))

omit [T2Space S] in
/-- A curve through interior points comes from the component surface of one of its points. -/
theorem exists_componentMap_comp_of_component {x₀ : S} (α : C^∞⟮𝓡 1, Circle; J, S⟯)
    (hα : ∀ z, J.IsInteriorPoint (α z)) (hc : (curveClass α).component = ZerothHomotopy.mk x₀) :
    ∃ β : C^∞⟮𝓡 1, Circle; 𝓡 2, ComponentSurface J x₀⟯, (componentMap J x₀).comp β = α :=
  exists_componentMap_comp α fun z => (mem_interiorComponent J).2
    ⟨(Quotient.exact ((component_curveClass α z).symm.trans hc) : Joined (α z) x₀).symm, hα z⟩

/-- **Independence of the generic pair.** -/
theorem hasWellDefinedBracket (o : Manifold.Orientation J S) : HasWellDefinedBracket o := by
  intro α β α' β' h h' hα hβ
  obtain ⟨α₁, β₁, h₁, hα₁, hβ₁, cα, cβ, e₁⟩ := exists_interior_pair o h
  obtain ⟨α₂, β₂, h₂, hα₂, hβ₂, cα', cβ', e₂⟩ := exists_interior_pair o h'
  rw [← e₁, ← e₂]
  have ha : curveClass α₁ = curveClass α₂ := cα.trans (hα.trans cα'.symm)
  have hb : curveClass β₁ = curveClass β₂ := cβ.trans (hβ.trans cβ'.symm)
  by_cases hcomp : (curveClass α₁).component = (curveClass β₁).component
  · obtain ⟨x₀, hx₀, c1⟩ :
        ∃ x₀, J.IsInteriorPoint x₀ ∧ (curveClass α₁).component = ZerothHomotopy.mk x₀ :=
      ⟨α₁ 1, hα₁ 1, component_curveClass α₁ 1⟩
    have := pathConnectedSpace_componentSurface hx₀
    obtain ⟨a, rfl⟩ := exists_componentMap_comp_of_component α₁ hα₁ c1
    obtain ⟨b, rfl⟩ := exists_componentMap_comp_of_component (x₀ := x₀) β₁ hβ₁ (hcomp.symm.trans c1)
    obtain ⟨a', rfl⟩ := exists_componentMap_comp_of_component (x₀ := x₀) α₂ hα₂
      ((congrArg FreeLoopClass.component ha.symm).trans c1)
    obtain ⟨b', rfl⟩ := exists_componentMap_comp_of_component (x₀ := x₀) β₂ hβ₂
      ((congrArg FreeLoopClass.component hb.symm).trans (hcomp.symm.trans c1))
    rw [isGenericPair_comp_iff (componentMap_injective J x₀)
      (injective_mfderiv_componentMap o x₀)] at h₁ h₂
    rw [loopBracket_comp (componentOrientation o x₀) o _ (componentMap_injective J x₀)
        (componentMap_preservesAt o x₀),
      loopBracket_comp (componentOrientation o x₀) o _ (componentMap_injective J x₀)
        (componentMap_preservesAt o x₀),
      hasWellDefinedBracket_of_connected (componentOrientation o x₀) _ _ _ _ h₁ h₂
        (componentMap_injective_classes o x₀ ha) (componentMap_injective_classes o x₀ hb)]
  · rw [loopBracket_eq_zero_of_component_ne o hcomp,
      loopBracket_eq_zero_of_component_ne o (ha ▸ hb ▸ hcomp)]

/-- Outside one component the bracket of two classes vanishes, and its classes lie in that
component. -/
theorem component_of_classPairing_ne_zero (o : Manifold.Orientation J S) {b c : FreeLoopClass S}
    {x : FreeLoopClass S} (hx : x ∈ (classPairing o (.single b 1) (.single c 1)).support) :
    b.component = c.component ∧ x.component = b.component := by
  obtain ⟨β, γ, h, rfl, rfl⟩ := exists_isGenericPair o b c
  rw [(hasWellDefinedBracket o).classPairing_eq h] at hx
  refine ⟨?_, component_of_mem_support_loopBracket o hx⟩
  by_contra hne
  rw [loopBracket_eq_zero_of_component_ne o hne] at hx
  simp at hx

/-- The bracket of a class with a bracket vanishes unless all three classes share a component. -/
theorem classPairing_classPairing_eq_zero (o : Manifold.Orientation J S) {a b c : FreeLoopClass S}
    (h : ¬ (a.component = b.component ∧ b.component = c.component)) :
    classPairing o (.single a 1) (classPairing o (.single b 1) (.single c 1)) = 0 := by
  set z := classPairing o (.single b 1) (.single c 1) with hz
  conv_lhs => rw [← Finsupp.sum_single z]
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun x hx => ?_
  obtain ⟨hbc, hxb⟩ := component_of_classPairing_ne_zero o (hz ▸ hx)
  rw [← Finsupp.smul_single_one x (z x), map_smul]
  refine smul_eq_zero_of_right _ ?_
  by_contra hne
  obtain ⟨y, hy⟩ := Finsupp.support_nonempty_iff.2 hne
  exact h ⟨((component_of_classPairing_ne_zero o hy).1).trans hxb, hbc⟩

/-- The inclusion of an interior component carries the bilinear bracket to the bilinear
bracket. -/
theorem classPairing_mapDomain_component (o : Manifold.Orientation J S) {x₀ : S}
    [PathConnectedSpace (ComponentSurface J x₀)]
    (p q : FreeLoopClass (ComponentSurface J x₀) →₀ ℤ) :
    classPairing o
        (p.mapDomain (FreeLoopClass.map
          ⟨componentMap J x₀, (componentMap J x₀).contMDiff.continuous⟩))
        (q.mapDomain (FreeLoopClass.map
          ⟨componentMap J x₀, (componentMap J x₀).contMDiff.continuous⟩)) =
      (classPairing (componentOrientation o x₀) p q).mapDomain (FreeLoopClass.map
        ⟨componentMap J x₀, (componentMap J x₀).contMDiff.continuous⟩) := by
  set ι : FreeLoopClass (ComponentSurface J x₀) → FreeLoopClass S := FreeLoopClass.map
    ⟨componentMap J x₀, (componentMap J x₀).contMDiff.continuous⟩ with hι
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
    simp only [Finsupp.mapDomain_add, map_add, LinearMap.add_apply, hu, hv]
  | single a₁ i =>
  induction q using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
    simp only [Finsupp.mapDomain_add, map_add, hu, hv]
  | single b₁ j =>
    obtain ⟨α, β, hαβ, rfl, rfl⟩ := exists_isGenericPair (componentOrientation o x₀) a₁ b₁
    rw [← Finsupp.smul_single_one (curveClass α) i, ← Finsupp.smul_single_one (curveClass β) j]
    simp only [Finsupp.mapDomain_smul, map_smul, LinearMap.smul_apply, Finsupp.mapDomain_single]
    refine congrArg (j • ·) (congrArg (i • ·) ?_)
    rw [(hasWellDefinedBracket_of_connected (componentOrientation o x₀)).classPairing_eq hαβ, hι,
      ← loopBracket_comp (componentOrientation o x₀) o _ (componentMap_injective J x₀)
        (componentMap_preservesAt o x₀)]
    rw [map_curveClass, map_curveClass]
    exact (hasWellDefinedBracket o).classPairing_eq
      ((isGenericPair_comp_iff (componentMap_injective J x₀)
        (injective_mfderiv_componentMap o x₀)).2 hαβ)

/-- **The Jacobi identity.** -/
theorem classPairing_jacobi (o : Manifold.Orientation J S) (u v w : FreeLoopClass S →₀ ℤ) :
    classPairing o u (classPairing o v w) + classPairing o v (classPairing o w u) +
      classPairing o w (classPairing o u v) = 0 := by
  refine classPairing_jacobi_of_single o (fun a b c => ?_) u v w
  by_cases h : a.component = b.component ∧ b.component = c.component
  · obtain ⟨g, hg, hgc⟩ := exists_isDiagram_curveClass o ![a, b, c]
    have hint : ∀ i z, J.IsInteriorPoint (g i z) := fun i z => by
      obtain ⟨t, rfl⟩ := Circle.exists_exp_two_pi_mul z
      exact hg.isInteriorPoint i t
    set x₀ := g 0 1 with hx₀
    have := pathConnectedSpace_componentSurface (hint 0 1)
    have hlift : ∀ i, ∃ a' : FreeLoopClass (ComponentSurface J x₀), FreeLoopClass.map
        ⟨componentMap J x₀, (componentMap J x₀).contMDiff.continuous⟩ a' = ![a, b, c] i := by
      intro i
      obtain ⟨γ, hγ⟩ := exists_componentMap_comp_of_component (x₀ := x₀) (g i) (hint i) (by
        rw [hgc i, ← component_curveClass (g 0) 1, hgc 0]
        fin_cases i
        · rfl
        · exact h.1.symm
        · exact (h.1.trans h.2).symm)
      refine ⟨curveClass γ, ?_⟩
      rw [← hgc i, ← hγ]
      rfl
    choose a' ha' using hlift
    set ι : FreeLoopClass (ComponentSurface J x₀) → FreeLoopClass S := FreeLoopClass.map
      ⟨componentMap J x₀, (componentMap J x₀).contMDiff.continuous⟩ with hι
    have e : ∀ i, (Finsupp.single (![a, b, c] i) 1 : FreeLoopClass S →₀ ℤ) =
        Finsupp.mapDomain ι (Finsupp.single (a' i) 1) := fun i => by
      rw [Finsupp.mapDomain_single, ha']
    rw [show (Finsupp.single a 1 : FreeLoopClass S →₀ ℤ) = _ from e 0,
      show (Finsupp.single b 1 : FreeLoopClass S →₀ ℤ) = _ from e 1,
      show (Finsupp.single c 1 : FreeLoopClass S →₀ ℤ) = _ from e 2]
    rw [hι, classPairing_mapDomain_component, classPairing_mapDomain_component,
      classPairing_mapDomain_component, classPairing_mapDomain_component,
      classPairing_mapDomain_component, classPairing_mapDomain_component,
      ← Finsupp.mapDomain_add, ← Finsupp.mapDomain_add, classPairing_jacobi_of_connected,
      Finsupp.mapDomain_zero]
  · rw [classPairing_classPairing_eq_zero o h,
      classPairing_classPairing_eq_zero o fun h' => h ⟨(h'.1.trans h'.2).symm, h'.1⟩,
      classPairing_classPairing_eq_zero o fun h' => h ⟨h'.2, (h'.1.trans h'.2).symm⟩,
      add_zero, add_zero]

end Components

end Goldman

end
