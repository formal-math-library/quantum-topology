import Canon.Lemmas.InfinityCat.AdjunctionOp
import Canon.Lemmas.InfinityCat.CoCartesianFunctorEdge
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction

/-!
# Prisms from homotopies with coCartesian or Cartesian components

Let `q : X ⟶ S` be an inner fibration over a quasicategory.  A homotopy with coCartesian
components and a homotopy with the same start are two sides of a prism over any prism of the
base with their images as these sides, as a coCartesian edge and an edge with the same source
are two sides of a triangle.  Dually for homotopies with Cartesian components and the same end,
Cartesian edges being the edges whose opposites are coCartesian.

## Main results

* `InfinityCat.exists_cartesian_transport`: transport from the end along a homotopy.
* `InfinityCat.exists_prism_of_coCartesian`, `InfinityCat.exists_prism_of_cartesian`: the prisms.
* `InfinityCat.isInvertibleTransformation_of_cartesian_prism`: a prism over a constant one with two sides
  equal to one homotopy with Cartesian components has invertible components on the third side.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S K : SSet.{u}} {q : X ⟶ S}

/-- An edge of maps of cylinders, evaluated at a vertex, is the component of the cylinder. -/
theorem ev_app_yonedaEquiv_curry (b : K ⊗ Δ[1] ⟶ X) (k : K _⦋0⦌) :
    ((ihom.ev K).app X).app _ (K.σ 0 k, SSet.yonedaEquiv (MonoidalClosed.curry b)) =
      SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ b) := by
  have h : K ◁ MonoidalClosed.curry b ≫ (ihom.ev K).app X = b := by
    rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app h _)
    ((K.σ 0 k, SSet.yonedaEquiv (𝟙 Δ[1])) : (K ⊗ Δ[1] : SSet.{u}) _⦋1⦌)).trans ?_
  refine congrArg (b.app _) (Prod.ext ?_ rfl)
  exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => K.map r.op k) (Subsingleton.elim _ _)

/-- A homotopy with coCartesian components and a homotopy with the same start are two sides of
a prism over any prism of the base with their images as these sides. -/
theorem exists_prism_of_coCartesian [Quasicategory S] (hq : InnerFibration q)
    (b c : K ⊗ Δ[1] ⟶ X) (hbc : ι₀ ≫ b = ι₀ ≫ c)
    (hb : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ b)))
    (π : K ⊗ Δ[2] ⟶ S) (h₂ : K ◁ stdSimplex.δ 2 ≫ π = b ≫ q)
    (h₁ : K ◁ stdSimplex.δ 1 ≫ π = c ≫ q) :
    ∃ σ : K ⊗ Δ[2] ⟶ X, K ◁ stdSimplex.δ 2 ≫ σ = b ∧ K ◁ stdSimplex.δ 1 ≫ σ = c ∧
      σ ≫ q = π := by
  obtain ⟨s, hs₂, hs₁, hsq⟩ := (isCoCartesianEdge_ihom_map hq
      (SSet.yonedaEquiv (MonoidalClosed.curry b))
      fun k => by rw [ev_app_yonedaEquiv_curry]; exact hb k).exists_two_simplex
    (SSet.yonedaEquiv (MonoidalClosed.curry c))
    (by
      rw [δ_yonedaEquiv_curry, δ_yonedaEquiv_curry, whiskerLeft_δ_eq_fst_ι 1 0 (by decide),
        Category.assoc, Category.assoc]
      exact congrArg (fun φ => SSet.yonedaEquiv (MonoidalClosed.curry (fst K Δ[0] ≫ φ))) hbc.symm)
    (SSet.yonedaEquiv (MonoidalClosed.curry π))
    (by rw [δ_yonedaEquiv_curry, h₂, ihom_map_yonedaEquiv_curry])
    (by rw [δ_yonedaEquiv_curry, h₁, ihom_map_yonedaEquiv_curry])
  obtain ⟨σ, rfl⟩ : ∃ σ, SSet.yonedaEquiv (MonoidalClosed.curry σ) = s :=
    ⟨MonoidalClosed.uncurry (SSet.yonedaEquiv.symm s), by
      rw [MonoidalClosed.curry_uncurry, Equiv.apply_symm_apply]⟩
  rw [δ_yonedaEquiv_curry] at hs₂ hs₁
  rw [ihom_map_yonedaEquiv_curry] at hsq
  exact ⟨σ, MonoidalClosed.curry_injective (SSet.yonedaEquiv.injective hs₂),
    MonoidalClosed.curry_injective (SSet.yonedaEquiv.injective hs₁),
    MonoidalClosed.curry_injective (SSet.yonedaEquiv.injective hsq)⟩

/-- The edge of the opposite of a cylinder is the opposite of its edge. -/
theorem component_opStdFamily (b : K ⊗ Δ[1] ⟶ X) (k : K _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const (opObjEquiv.symm k)) (𝟙 Δ[1]) ≫
        opStdFamily K ⦋1⦌ ≫ opFunctor.map b) =
      opObjEquiv.symm (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ b)) := by
  change opObjEquiv.symm (b.app _ _) = opObjEquiv.symm (b.app _ _)
  refine congrArg (fun z => opObjEquiv.symm (b.app _ z)) (Prod.ext ?_ ?_)
  · change K.map _ k = K.map _ k
    exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => K.map φ.op k) (Subsingleton.elim _ _)
  · exact SSet.stdSimplex.ext _ _ fun i => Fin.rev_rev _

/-- A homotopy with Cartesian components and a homotopy with the same end are two sides of a
prism over any prism of the base with their images as these sides. -/
theorem exists_prism_of_cartesian [Quasicategory S] (hq : InnerFibration (opFunctor.map q))
    (b c : K ⊗ Δ[1] ⟶ X) (hbc : ι₁ ≫ b = ι₁ ≫ c)
    (hb : ∀ k : K _⦋0⦌, IsCoCartesianEdge (opFunctor.map q)
      (opObjEquiv.symm (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ b))))
    (π : K ⊗ Δ[2] ⟶ S) (h₀ : K ◁ stdSimplex.δ 0 ≫ π = b ≫ q)
    (h₁ : K ◁ stdSimplex.δ 1 ≫ π = c ≫ q) :
    ∃ σ : K ⊗ Δ[2] ⟶ X, K ◁ stdSimplex.δ 0 ≫ σ = b ∧ K ◁ stdSimplex.δ 1 ≫ σ = c ∧
      σ ≫ q = π := by
  have : Quasicategory S.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨σ', hσ₂, hσ₁, hσq⟩ := exists_prism_of_coCartesian hq
    (opStdFamily K ⦋1⦌ ≫ opFunctor.map b) (opStdFamily K ⦋1⦌ ≫ opFunctor.map c)
    (by
      simp only [opStdFamily_one, reassoc_of% ι₀_opCylinder, ← Functor.map_comp, hbc])
    (fun k => by
      obtain ⟨k, rfl⟩ := opObjEquiv.symm.surjective k
      exact cast (congrArg (IsCoCartesianEdge _) (component_opStdFamily b k).symm) (hb k))
    (opStdFamily K ⦋2⦌ ≫ opFunctor.map π)
    (by
      rw [reassoc_of% whiskerLeft_δ_opStdFamily, ← Functor.map_comp, Category.assoc, ← Functor.map_comp,
        show (2 : Fin 3).rev = 0 from rfl, h₀])
    (by
      rw [reassoc_of% whiskerLeft_δ_opStdFamily, ← Functor.map_comp, Category.assoc, ← Functor.map_comp,
        show (1 : Fin 3).rev = 1 from rfl, h₁])
  obtain ⟨σ, rfl⟩ := exists_opStdFamily_comp_eq (A := K) (B := X) σ'
  refine ⟨σ, opStdFamily_comp_injective ?_, opStdFamily_comp_injective ?_, opStdFamily_comp_injective ?_⟩
  · rw [Functor.map_comp, ← show (2 : Fin 3).rev = 0 from rfl,
      ← reassoc_of% whiskerLeft_δ_opStdFamily, hσ₂]
  · rw [Functor.map_comp, ← show (1 : Fin 3).rev = 1 from rfl,
      ← reassoc_of% whiskerLeft_δ_opStdFamily, hσ₁]
  · rw [Functor.map_comp, ← Category.assoc, hσq]

/-- Transport along a homotopy from its end, for a Cartesian fibration. -/
theorem exists_cartesian_transport (hq : IsCoCartesianFibration (opFunctor.map q)) (a : K ⟶ X)
    (H : K ⊗ Δ[1] ⟶ S) (hH : ι₁ ≫ H = a ≫ q) :
    ∃ b : K ⊗ Δ[1] ⟶ X, b ≫ q = H ∧ ι₁ ≫ b = a ∧ ∀ k : K _⦋0⦌,
      IsCoCartesianEdge (opFunctor.map q)
        (opObjEquiv.symm (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ b))) := by
  have : opFunctor.{u}.Faithful := opEquivalence.faithful_functor
  obtain ⟨b', hb'q, hb'₀, hb'e⟩ := hq.exists_coCartesian_homotopy (opFunctor.map a)
    (opStdFamily K ⦋1⦌ ≫ opFunctor.map H)
    (by rw [opStdFamily_one, reassoc_of% ι₀_opCylinder, ← Functor.map_comp, hH, Functor.map_comp])
  obtain ⟨b, rfl⟩ := exists_opStdFamily_comp_eq (A := K) (B := X) b'
  refine ⟨b, opStdFamily_comp_injective ?_, opFunctor.map_injective ?_, fun k => ?_⟩
  · rw [Functor.map_comp, ← Category.assoc, hb'q]
  · rw [Functor.map_comp, ← ι₀_opCylinder, Category.assoc, ← opStdFamily_one, hb'₀]
  · rw [← component_opStdFamily]
    exact hb'e _

/-- A prism over a constant homotopy with two sides equal to one homotopy with Cartesian
components has invertible components on the third side. -/
theorem isInvertibleTransformation_of_cartesian_prism [Quasicategory S]
    (hq : InnerFibration (opFunctor.map q)) (σ : K ⊗ Δ[2] ⟶ X) (f b : K ⊗ Δ[1] ⟶ X)
    (hf : K ◁ stdSimplex.δ 2 ≫ σ = f) (hb₀ : K ◁ stdSimplex.δ 0 ≫ σ = b)
    (hb₁ : K ◁ stdSimplex.δ 1 ≫ σ = b)
    (hb : ∀ k : K _⦋0⦌, IsCoCartesianEdge (opFunctor.map q)
      (opObjEquiv.symm (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ b))))
    {G : K ⟶ S} (hfq : f ≫ q = fst _ _ ≫ G) : IsInvertibleTransformation f := by
  intro k
  have : Quasicategory S.op := SSet.JoyalHorn.quasicategory_op
  let t : X _⦋2⦌ := SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ σ)
  let e : X _⦋1⦌ := SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ f)
  have face : ∀ i : Fin 3, X.op.δ i (opObjEquiv.symm t) = opObjEquiv.symm
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ K ◁ stdSimplex.δ i.rev ≫ σ)) :=
    fun i => by
    rw [op_δ, Equiv.apply_symm_apply, reassoc_of% (lift_const_comp_whiskerLeft_δ k i.rev),
      stdSimplex.yonedaEquiv_δ_comp]
  have key := IsCoCartesianEdge.second_of_triangle hq (opObjEquiv.symm t)
    (by rw [face, show (2 : Fin 3).rev = 0 from rfl, hb₀]; exact hb k)
    (by rw [face, show (1 : Fin 3).rev = 1 from rfl, hb₁]; exact hb k)
  rw [face, show (0 : Fin 3).rev = 2 from rfl, hf] at key
  obtain ⟨I⟩ := key.invStruct_of_degenerate (s := opObjEquiv.symm (G.app _ k)) (by
    change opObjEquiv.symm (q.app _ e) = _
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hfq, component_fst_comp, op_σ]
    rfl)
  exact (isInvertibleEdge_opEdge_iff (Edge.mk' e)).1
    (isInvertibleEdge_of_edge_eq (f := Edge.mk' (opObjEquiv.symm e)) rfl
      ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩)

end InfinityCat
