import Canon.DerivedGeometry.LocallyAlmostFiniteType
import Canon.Lemmas.DerivedGeometry.AnimatedDG.Conservative
import Canon.Lemmas.DerivedGeometry.EtaleLift.EtaleInvariance
import Canon.Lemmas.DerivedGeometry.Laft.UnderPrestack
import Canon.Lemmas.InfinityCat.Monadicity.Transfer
import Canon.Lemmas.InfinityCat.CatTransfer.WeakEquivalence

/-!
# Edges of animated algebras and classes of maps from spheres

An edge of animated algebras gives, for each `i`, a map of the algebras of classes of maps from
the `i`-sphere.  Whether this map is an isomorphism does not change along natural equivalences of
diagrams, it is read on the homotopy groups, and for all `i` at once it is invertibility.

## Main definitions

* `LanglandsSpectral.ClassesIso i e`: the map of classes along `e` is an isomorphism.

## Main results

* `LanglandsSpectral.classesIso_iff_bijective`: the reading on homotopy groups.
* `LanglandsSpectral.classesIso_app_iff_of_areNaturallyEquivalent`: invariance.
* `LanglandsSpectral.subsingleton_homotopyGroup_iff_of_isInvertibleEdge`: truncation is invariant.
* `LanglandsSpectral.isInvertibleEdge_of_classesIso`: conservativity.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry
open DerivedGeometry.animatedAlgebras

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k]

/-- The map of classes of maps from the `i`-sphere along an edge is an isomorphism. -/
def ClassesIso (i : ℕ) (e : (animatedAlgebras k) _⦋1⦌) : Prop :=
  IsIso ((sphereClasses i e).map (homOfLE (Fin.zero_le (1 : Fin 2))))

/-- Isomorphic classes are mapped bijectively. -/
theorem ClassesIso.bijective {i : ℕ} {e : (animatedAlgebras k) _⦋1⦌} (h : ClassesIso i e) :
    Function.Bijective ((sphereClasses i e).map (homOfLE (Fin.zero_le (1 : Fin 2)))).hom :=
  (ConcreteCategory.isIso_iff_bijective _).1 h

/-- Classes of maps from a sphere, as a map to the nerve of algebras. -/
abbrev classesNerve (i : ℕ) : animatedAlgebras k ⟶ nerve (CommAlgCat.{u} k) :=
  invariantAlgebra (isProductInvariant_homotopyClassesFunctor (animatedAlgebras.sphere.{u} i))

/-- The classes along an edge are isomorphic exactly when the edge of the nerve is invertible. -/
theorem classesIso_iff_isInvertibleEdge (i : ℕ) {v w : (animatedAlgebras k) _⦋0⦌}
    (ε : SSet.Edge v w) :
    ClassesIso i ε.edge ↔ InfinityCat.IsInvertibleEdge (ε.map (classesNerve i)) := by
  refine Iff.symm ((InfinityCat.isInvertibleEdge_iff_isIso_homEquiv _).trans ?_)
  exact (isIso_comp_left_iff _ _).trans (isIso_comp_right_iff _ _)

/-- An image of an image is invertible exactly when the image along the composite is. -/
theorem isInvertibleEdge_map_map_iff {K L M : SSet.{u + 1}} (F : K ⟶ L) (g : L ⟶ M)
    {a b : K _⦋0⦌} (ε : SSet.Edge a b) :
    InfinityCat.IsInvertibleEdge ((ε.map F).map g) ↔
      InfinityCat.IsInvertibleEdge (ε.map (F ≫ g)) :=
  Iff.rfl

/-- Classes along the edges of two naturally equivalent diagrams are isomorphic together. -/
theorem classesIso_app_iff_of_areNaturallyEquivalent (i : ℕ) {K : SSet.{u + 1}}
    [SSet.Quasicategory K] {F G : K ⟶ animatedAlgebras k} (h : AreNaturallyEquivalent F G)
    (x : K _⦋1⦌) : ClassesIso i (F.app _ x) ↔ ClassesIso i (G.app _ x) := by
  have := animatedAlgebras.quasicategory k
  have key {F : K ⟶ animatedAlgebras k} := (classesIso_iff_isInvertibleEdge i
    ((SSet.Edge.mk' x).map F)).trans (isInvertibleEdge_map_map_iff F (classesNerve i) _)
  exact key.trans ((isInvertibleEdge_map_iff_of_areNaturallyEquivalent
    (h.comp_right (classesNerve i)) (SSet.Edge.mk' x)).trans key.symm)

/-- Classes along an invertible edge are isomorphic. -/
theorem classesIso_of_isInvertibleEdge (i : ℕ) {v w : (animatedAlgebras k) _⦋0⦌}
    (ε : SSet.Edge v w) (hε : InfinityCat.IsInvertibleEdge ε) : ClassesIso i ε.edge :=
  (classesIso_iff_isInvertibleEdge i ε).2 (hε.map _)

/-- The classes of constant maps are split by evaluation. -/
theorem sphereEvaluation_sphereConstants (i : ℕ) {m : SimplexCategoryᵒᵖ}
    (σ : (animatedAlgebras k).obj m) (l : Fin (m.unop.len + 1)) (a : (piZeroChain σ).obj l) :
    ((sphereEvaluation i σ).app l).hom (((sphereConstants i σ).app l).hom a) = a :=
  DiscreteValues.evaluateClass_constantClass (animatedAlgebras.basePoint.{u} i) a

/-- A homotopy group vanishes exactly when all classes are classes of constant maps. -/
theorem subsingleton_homotopyGroup_iff (i : ℕ) {m : SimplexCategoryᵒᵖ}
    (σ : (animatedAlgebras k).obj m) (l : Fin (m.unop.len + 1)) :
    Subsingleton (homotopyGroup i σ l) ↔
      Function.Surjective ((sphereConstants i σ).app l).hom := by
  refine ⟨fun h x => ⟨((sphereEvaluation i σ).app l).hom x, ?_⟩, fun h => ⟨fun x y => ?_⟩⟩
  · let z : homotopyGroup i σ l :=
      ⟨x - ((sphereConstants i σ).app l).hom (((sphereEvaluation i σ).app l).hom x),
        RingHom.mem_ker.2 (by rw [map_sub, sphereEvaluation_sphereConstants, sub_self])⟩
    exact (sub_eq_zero.1 (congrArg Subtype.val (Subsingleton.elim z 0))).symm
  · obtain ⟨a, ha⟩ := h x.1
    obtain ⟨b, hb⟩ := h y.1
    have ha' := (sphereEvaluation_sphereConstants i σ l a).symm.trans
      ((congrArg _ ha).trans (RingHom.mem_ker.1 x.2))
    have hb' := (sphereEvaluation_sphereConstants i σ l b).symm.trans
      ((congrArg _ hb).trans (RingHom.mem_ker.1 y.2))
    exact Subtype.ext (by rw [← ha, ← hb, ha', hb'])

/-- The homotopy group at a vertex of a simplex is that of the vertex. -/
theorem subsingleton_homotopyGroup_map_iff (i : ℕ) {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m')
    (σ : (animatedAlgebras k).obj m) (l : Fin (m'.unop.len + 1)) {l' : Fin (m.unop.len + 1)}
    (hl : θ.unop.toOrderHom l = l') :
    Subsingleton (homotopyGroup i ((animatedAlgebras k).map θ σ) l) ↔
      Subsingleton (homotopyGroup i σ l') := by
  subst hl
  obtain ⟨a, b, hc, -⟩ := exists_iso_map θ σ i
  have hc' : ∀ z, (b.hom.app l).hom
      (((sphereConstants i ((animatedAlgebras k).map θ σ)).app l).hom z) =
        ((sphereConstants i σ).app (θ.unop.toOrderHom l)).hom ((a.hom.app l).hom z) :=
    fun z => congrArg (fun t => (t.app l).hom z) hc
  have ha := ConcreteCategory.bijective_of_isIso (a.hom.app l)
  have hb := ConcreteCategory.bijective_of_isIso (b.hom.app l)
  rw [subsingleton_homotopyGroup_iff, subsingleton_homotopyGroup_iff]
  refine ⟨fun h x => ?_, fun h x => ?_⟩
  · obtain ⟨y, rfl⟩ := hb.2 x
    obtain ⟨z, rfl⟩ := h y
    exact ⟨_, (hc' z).symm⟩
  · obtain ⟨c, hc₀⟩ := h ((b.hom.app l).hom x)
    obtain ⟨z, rfl⟩ := ha.2 c
    exact ⟨z, hb.1 ((hc' z).trans hc₀)⟩

/-- The two ends of an edge. -/
theorem subsingleton_homotopyGroup_edge_iff (i : ℕ) {v w : (animatedAlgebras k) _⦋0⦌}
    (ε : SSet.Edge v w) :
    (Subsingleton (homotopyGroup i v (0 : Fin 1)) ↔
      Subsingleton (homotopyGroup i ε.edge (0 : Fin 2))) ∧
    (Subsingleton (homotopyGroup i w (0 : Fin 1)) ↔
      Subsingleton (homotopyGroup i ε.edge (1 : Fin 2))) := by
  constructor
  · conv_lhs => rw [← ε.src_eq]
    exact subsingleton_homotopyGroup_map_iff i (SimplexCategory.δ (1 : Fin 2)).op ε.edge
      (0 : Fin 1) rfl
  · conv_lhs => rw [← ε.tgt_eq]
    exact subsingleton_homotopyGroup_map_iff i (SimplexCategory.δ (0 : Fin 2)).op ε.edge
      (0 : Fin 1) rfl

/-- Isomorphic classes give bijective maps of homotopy groups, and conversely if the components
are mapped bijectively. -/
theorem classesIso_iff_bijective (i : ℕ) (e : (animatedAlgebras k) _⦋1⦌)
    (h0 : Function.Bijective ((piZeroChain e).map (homOfLE (Fin.zero_le (1 : Fin 2)))).hom) :
    ClassesIso i e ↔ Function.Bijective (homotopyGroupMap i e (Fin.zero_le (1 : Fin 2))) := by
  let h : (0 : Fin 2) ≤ 1 := Fin.zero_le _
  refine ⟨fun hi => bijective_homotopyGroupMap_of_bijective_sphereClasses i e h
    hi.bijective, fun hb => ?_⟩
  have hc := fun a => congrArg (fun g => g.hom a) ((sphereConstants i e).naturality (homOfLE h))
  have he := fun a => congrArg (fun g => g.hom a) ((sphereEvaluation i e).naturality (homOfLE h))
  simp only [CommAlgCat.hom_comp, AlgHom.comp_apply] at hc he
  refine (ConcreteCategory.isIso_iff_bijective _).2
    ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · have hx₀ : ((sphereEvaluation i e).app 0).hom x = 0 :=
      h0.1 (((he x).symm.trans (by rw [hx, map_zero])).trans (map_zero _).symm)
    exact congrArg Subtype.val
      (hb.1 (a₁ := (⟨x, RingHom.mem_ker.2 hx₀⟩ : homotopyGroup i e 0)) (a₂ := 0)
        (Subtype.ext (hx.trans (congrArg Subtype.val (map_zero (homotopyGroupMap i e h))).symm)))
  · obtain ⟨a, ha⟩ := h0.2 (((sphereEvaluation i e).app 1).hom y)
    obtain ⟨z, hz⟩ := hb.2 (⟨y - ((sphereConstants i e).app 1).hom
        (((sphereEvaluation i e).app 1).hom y), RingHom.mem_ker.2 (by
          rw [map_sub, sphereEvaluation_sphereConstants, sub_self])⟩ : homotopyGroup i e 1)
    refine ⟨z.1 + ((sphereConstants i e).app 0).hom a, ?_⟩
    refine (map_add _ _ _).trans ((congrArg₂ (· + ·) (congrArg Subtype.val hz)
      ((hc a).symm.trans (congrArg _ ha))).trans (sub_add_cancel _ _))

/-- Isomorphic classes in degree zero give bijective components. -/
theorem bijective_piZero_of_classesIso {e : (animatedAlgebras k) _⦋1⦌} (h : ClassesIso 0 e) :
    Function.Bijective ((piZeroChain e).map (homOfLE (Fin.zero_le (1 : Fin 2)))).hom :=
  bijective_piZeroChain_map e _ (bijective_homotopyGroupMap_of_bijective_sphereClasses 0 e _
    h.bijective)

/-- Vanishing of a homotopy group is invariant along invertible edges. -/
theorem subsingleton_homotopyGroup_iff_of_isInvertibleEdge (i : ℕ)
    {v w : (animatedAlgebras k) _⦋0⦌} (ε : SSet.Edge v w) (hε : InfinityCat.IsInvertibleEdge ε) :
    Subsingleton (homotopyGroup i v (0 : Fin 1)) ↔
      Subsingleton (homotopyGroup i w (0 : Fin 1)) := by
  have hb := bijective_homotopyGroupMap_of_bijective_sphereClasses i ε.edge
    (Fin.zero_le (1 : Fin 2))
    (classesIso_of_isInvertibleEdge i ε hε).bijective
  rw [(subsingleton_homotopyGroup_edge_iff i ε).1, (subsingleton_homotopyGroup_edge_iff i ε).2]
  exact (Equiv.ofBijective _ hb).subsingleton_congr

/-- Vanishing of homotopy groups is invariant under natural equivalences of diagrams. -/
theorem subsingleton_homotopyGroup_iff_of_areNaturallyEquivalent (i : ℕ) {K : SSet.{u + 1}}
    {F G : K ⟶ animatedAlgebras k} (h : AreNaturallyEquivalent F G) (a : K _⦋0⦌) :
    Subsingleton (homotopyGroup i (F.app _ a) (0 : Fin 1)) ↔
      Subsingleton (homotopyGroup i (G.app _ a) (0 : Fin 1)) := by
  obtain ⟨H, rfl, rfl, hH⟩ := h
  rw [← δ_one_component, ← δ_zero_component]
  exact subsingleton_homotopyGroup_iff_of_isInvertibleEdge i _ (hH a)

/-- If the homotopy group vanishes at both ends and the components are mapped bijectively, the
classes are isomorphic. -/
theorem classesIso_of_subsingleton (i : ℕ) {v w : (animatedAlgebras k) _⦋0⦌} (ε : SSet.Edge v w)
    (h0 : ClassesIso 0 ε.edge) (hv : Subsingleton (homotopyGroup i v (0 : Fin 1)))
    (hw : Subsingleton (homotopyGroup i w (0 : Fin 1))) : ClassesIso i ε.edge := by
  rw [(subsingleton_homotopyGroup_edge_iff i ε).1] at hv
  rw [(subsingleton_homotopyGroup_edge_iff i ε).2] at hw
  exact (classesIso_iff_bijective i ε.edge (bijective_piZero_of_classesIso h0)).2
    ⟨fun x y _ => Subsingleton.elim x y, fun y => ⟨0, Subsingleton.elim _ y⟩⟩

variable [Algebra ℚ k]

/-- **Conservativity.** An edge of animated algebras along which all classes are isomorphic is
invertible. -/
theorem isInvertibleEdge_of_classesIso (hT : InfinityCat.IsEquivalence (toAnimated k))
    {v w : (animatedAlgebras k) _⦋0⦌} (ε : SSet.Edge v w) (h : ∀ i, ClassesIso i ε.edge) :
    InfinityCat.IsInvertibleEdge ε := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨hA, -, G, -, h₂⟩ := id hT
  have hG : ∀ i, ClassesIso i ((toAnimated k).app (op ⦋1⦌) (G.app _ ε.edge)) := fun i =>
    (classesIso_app_iff_of_areNaturallyEquivalent i h₂ ε.edge).2 (h i)
  have hinv := (isInvertibleEdge_of_bijective_homotopyGroupMap (ε.map G) rfl fun N =>
    bijective_homotopyGroupMap_of_bijective_sphereClasses N _ _
      (hG N).bijective).map (toAnimated k)
  exact (isInvertibleEdge_map_iff_of_areNaturallyEquivalent h₂ ε).1 hinv

end LanglandsSpectral

end
