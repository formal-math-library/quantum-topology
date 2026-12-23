/-
The exterior of a flat disc in the 4-ball has the homology of a circle.
-/
import Canon.Lemmas.Knot.Solvable.FlatExterior
import Canon.Lemmas.SingularHomology.CoverSquareIso
import Canon.Lemmas.SingularHomology.TubeExteriorHomotopy
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-!
# The meridian of a flat disc

The exterior of a flat disc in the 4-ball is a homology circle: a meridian of the disc, a fibre of
its unit circle bundle, induces isomorphisms on homology in all degrees and with all coefficients.

The disc bundle and the ball are contractible, so by the Mayer–Vietoris sequence the inclusion of
the punctured disc bundle into the complement of the disc is an isomorphism on homology.

## Main results

* `Knot.FlatDisc.bijective_map_meridian`, `Knot.FlatDisc.subsingleton_homology_exterior`,
  `Knot.FlatDisc.pathConnectedSpace_exterior`.
-/

open AlgebraicTopology CategoryTheory Metric Set SingularHomology Topology

noncomputable section

namespace Knot.FlatDisc

variable {ν : closedBall (0 : ℂ) 1 × ℂ → closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The exterior is a deformation retract of the complement of the flat disc. -/
theorem exists_homotopyEquiv_exterior (hν : IsOpenEmbedding ν) :
    ∃ e : ContinuousMap.HomotopyEquiv (exterior ν) ↥(ν '' {p | p.2 = 0})ᶜ,
      ∀ x, (e x : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) = x := by
  have h := TubeRemoval.exists_homotopyEquiv (fun _ : Unit => ν) univ (fun _ => hν)
    (fun i j h => absurd (Subsingleton.elim i j) h) finite_univ
  have h1 : TubeRemoval.exterior (fun _ : Unit => ν) univ = exterior ν := by
    rw [TubeRemoval.exterior, biUnion_univ, iUnion_const, exterior]
  have h2 : TubeRemoval.coresCompl (fun _ : Unit => ν) univ = (ν '' {p | p.2 = 0})ᶜ := by
    rw [TubeRemoval.coresCompl, biUnion_univ, iUnion_const]
  rwa [h1, h2] at h

variable {R : Type} [CommRing R] (M : ModuleCat.{0} R)

/-- The fibre circles of the punctured disc bundle carry its homology. -/
theorem bijective_map_punctured (hν : IsOpenEmbedding ν) (k : ℕ) (z : closedBall (0 : ℂ) 1)
    (m : C(Circle, ↥(range ν \ ν '' {p | p.2 = 0})))
    (hm : ∀ u, (m u : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) = ν (z, u)) :
    Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).map
      (TopCat.ofHom m)) := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  let p : Circle × ℝ ≃ₜ ({0}ᶜ : Set ℂ) :=
    ((Homeomorph.refl Circle).prodCongr Real.expOrderIso.toHomeomorph).trans
      (homeomorphUnitSphereProd ℂ).symm
  have hp : ∀ u, (p (u, 0) : ℂ) = u := fun u => by
    refine (homeomorphUnitSphereProd_symm_apply_coe ℂ _).trans ?_
    show Real.exp 0 • (u : ℂ) = u
    rw [Real.exp_zero, one_smul]
  let c : closedBall (0 : ℂ) 1 × Circle × ℝ → closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun q => ν (q.1, p q.2)
  have hc : IsEmbedding c :=
    hν.isEmbedding.comp (IsEmbedding.id.prodMap (IsEmbedding.subtypeVal.comp p.isEmbedding))
  have hr : range c = range ν \ ν '' {p | p.2 = 0} := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      refine ⟨⟨_, rfl⟩, fun ⟨q', hq', h⟩ => (p q.2).2 ?_⟩
      rw [mem_singleton_iff, ← show q'.2 = p q.2 from congrArg Prod.snd (hν.injective h)]
      exact hq'
    · rintro ⟨⟨q, rfl⟩, h⟩
      have hq : q.2 ∈ ({0}ᶜ : Set ℂ) := fun hq => h ⟨q, hq, rfl⟩
      exact ⟨(q.1, p.symm ⟨q.2, hq⟩), by simp [c]⟩
  let g : Circle × closedBall (0 : ℂ) 1 × ℝ ≃ₜ ↥(range ν \ ν '' {p | p.2 = 0}) :=
    (((Homeomorph.prodAssoc _ _ _).symm.trans ((Homeomorph.prodComm _ _).prodCongr (.refl _))).trans
      (Homeomorph.prodAssoc _ _ _)).trans (hc.toHomeomorph.trans (.setCongr hr))
  let h : ContinuousMap.HomotopyEquiv (Circle × closedBall (0 : ℂ) 1 × ℝ) Circle :=
    ((ContinuousMap.HomotopyEquiv.refl Circle).prodCongr
      (ContractibleSpace.hequiv_unit (closedBall (0 : ℂ) 1 × ℝ)).some).trans
      (Homeomorph.prodPUnit Circle).toHomotopyEquiv
  let r : ContinuousMap.HomotopyEquiv ↥(range ν \ ν '' {p | p.2 = 0}) Circle :=
    g.symm.toHomotopyEquiv.trans h
  have hrm : r.toFun.comp m = ContinuousMap.id Circle := by
    refine ContinuousMap.ext fun u => ?_
    have h1 : m u = g (u, z, 0) := Subtype.ext ((hm u).trans (by
      show ν (z, u) = ν (z, p (u, 0))
      rw [hp]))
    show h (g.symm (m u)) = u
    rw [h1, g.symm_apply_apply]
    rfl
  have hb : Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).map
      (TopCat.ofHom r.toFun)) := (singularHomologyLinearEquivOfHomotopyEquiv M k r).bijective
  refine (Function.Bijective.of_comp_iff' hb _).1 ?_
  have h2 := congrArg (fun f => ⇑(((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).map
    (TopCat.ofHom f)).hom) hrm
  rw [TopCat.ofHom_comp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.coe_comp] at h2
  refine h2 ▸ ?_
  rw [TopCat.ofHom_id, CategoryTheory.Functor.map_id]
  exact Function.bijective_id

/-- The meridian of a flat disc at a point of the disc: the unit circle of the fibre. -/
def meridian (hν : IsOpenEmbedding ν) (z : closedBall (0 : ℂ) 1) : C(Circle, exterior ν) :=
  ⟨fun u => ⟨ν (z, u), (apply_mem_exterior_iff hν).2 (Circle.norm_coe u).ge⟩,
    (hν.continuous.comp (by fun_prop)).subtype_mk _⟩

/-- **The meridian of a flat disc carries the homology of its exterior**, in all degrees and with
all coefficients. -/
theorem bijective_map_meridian (hν : IsOpenEmbedding ν) (k : ℕ) (z : closedBall (0 : ℂ) 1) :
    Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).map
      (TopCat.ofHom (meridian hν z))) := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  have : ContractibleSpace ↥(range ν) := hν.isEmbedding.toHomeomorph.symm.contractibleSpace
  have : ContractibleSpace ↥(univ : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    (Homeomorph.Set.univ _).contractibleSpace
  have hD : IsClosed (ν '' {p | p.2 = 0}) := by
    have h : {p : closedBall (0 : ℂ) 1 × ℂ | p.2 = 0} = univ ×ˢ {0} := by
      ext p
      simp
    rw [h]
    exact ((isCompact_univ.prod isCompact_singleton).image hν.continuous).isClosed
  have sq : IsCoverSquare (range ν \ ν '' {p | p.2 = 0}) (ν '' {p | p.2 = 0})ᶜ (range ν) univ := by
    refine ⟨hD.isOpen_compl, hν.isOpen_range, ?_, ?_⟩
    · rw [inter_comm, sdiff_eq]
    · refine eq_univ_of_forall fun x => ?_
      by_cases hx : x ∈ ν '' {p | p.2 = 0}
      · exact Or.inr (image_subset_range _ _ hx)
      · exact Or.inl hx
  have h1 := sq.bijective_incl_subset_left M (fun k => bijective_incl_of_isAcyclic M sq.right_subset
    (isAcyclic_of_contractibleSpace M _) (isAcyclic_of_contractibleSpace M _) k) k
  obtain ⟨e, he⟩ := exists_homotopyEquiv_exterior hν
  have hmem : ∀ u : Circle, ν (z, (u : ℂ)) ∈ range ν \ ν '' {p | p.2 = 0} := fun u => by
    refine ⟨⟨_, rfl⟩, fun ⟨q, hq, h⟩ => u.coe_ne_zero ?_⟩
    rw [← show q.2 = u from congrArg Prod.snd (hν.injective h)]
    exact hq
  let m' : C(Circle, ↥(range ν \ ν '' {p | p.2 = 0})) :=
    ⟨fun u => ⟨ν (z, u), hmem u⟩, (hν.continuous.comp (by fun_prop)).subtype_mk _⟩
  have h2 := bijective_map_punctured M hν k z m' fun _ => rfl
  have hb : Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).map
      (TopCat.ofHom e.toFun)) := (singularHomologyLinearEquivOfHomotopyEquiv M k e).bijective
  refine (Function.Bijective.of_comp_iff' hb _).1 ?_
  have h3 : TopCat.ofHom (meridian hν z) ≫ TopCat.ofHom e.toFun =
      TopCat.ofHom m' ≫ subspaceInclusion sq.subset_left :=
    TopCat.hom_ext (ContinuousMap.ext fun u => Subtype.ext (he _))
  have h4 := congrArg
    (fun f => ⇑(((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).map f).hom) h3
  simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.coe_comp] at h4
  exact h4 ▸ h1.comp h2

/-- The homology of the exterior of a flat disc vanishes in degrees at least two. -/
theorem subsingleton_homology_exterior (hν : IsOpenEmbedding ν) {k : ℕ} (hk : 2 ≤ k) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} R) k).obj M).obj
      (TopCat.of (exterior ν))) := by
  have := subsingleton_singularHomology_sphere (M := M) (k := k) (d := 1) (by omega) (by omega)
  have := (singularHomologyLinearEquivOfHomeomorph M k
    Circle.homeomorphEuclideanSphere).toEquiv.subsingleton
  exact (bijective_map_meridian M hν k ⟨0, by simp⟩).surjective.subsingleton

/-- The exterior of a flat disc is path connected. -/
theorem pathConnectedSpace_exterior (hν : IsOpenEmbedding ν) :
    PathConnectedSpace (exterior ν) := by
  have : Nonempty (TopCat.of (exterior ν)) := ⟨meridian hν ⟨0, by simp⟩ 1⟩
  have := (ConcreteCategory.isIso_iff_bijective _).2
    (bijective_map_meridian (ModuleCat.of ℤ ℤ) hν 0 ⟨0, by simp⟩)
  have h := singularHomologyFunctor_map_singularHomology₀ε
    (TopCat.ofHom (meridian hν ⟨0, by simp⟩)) (ModuleCat.of ℤ ℤ)
  have : PathConnectedSpace (TopCat.of Circle) := inferInstanceAs (PathConnectedSpace Circle)
  have : Mono ((TopCat.of (exterior ν)).singularHomology₀ε (ModuleCat.of ℤ ℤ)) := by
    rw [← IsIso.eq_inv_comp] at h
    rw [h]
    infer_instance
  refine pathConnectedSpace_of_mono_singularHomology₀ε (TopCat.of (exterior ν))
    (R := ModuleCat.of ℤ ℤ) ?_
  rw [ModuleCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial]
  infer_instance

end Knot.FlatDisc
