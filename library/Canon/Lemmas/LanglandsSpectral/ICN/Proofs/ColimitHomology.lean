import Canon.Bridge.Proofs.DerivedGeometry.Laft.TruncatedColimit
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedHomology

/-!
# Homology along the legs of colimits of families of algebras

The homotopy groups of animated algebras commute with filtered colimits, and those of the images
of dg algebras are their homology.  So when a family of dg algebras becomes a filtered colimit of
animated algebras, its homology at the end comes from a stage and its equalities hold at a later
stage.

## Main results

* `LanglandsSpectral.exists_stage_homology`
* `LanglandsSpectral.exists_homology_eq_later`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  SimplicialCategory DerivedGeometry InfinityCat DerivedGeometry.animatedAlgebras
open CommDGAlgCat (homogeneousCycles toHomologyModule homologyModuleMap)
open SSet (ι₀ ι₁)

noncomputable section

namespace LanglandsSpectral

/-- The vertex of a vertex is the vertex. -/
theorem map_const_self {X : SSet.{u}} (x : X.obj (op ⦋0⦌)) :
    X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1)).op x = x := by
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1) = 𝟙 _ from Subsingleton.elim _ _, op_id,
    CategoryTheory.Functor.map_id]
  rfl

variable {k : Type u} [CommRing k] [Algebra ℚ k] {m : SimplexCategoryᵒᵖ}

omit [Algebra ℚ k] in
/-- Classes at a vertex of a simplex of dg algebras and at the algebra there agree. -/
theorem sphereClass_vertex (σ : (DGAlgebra k).obj m) (j : Fin (m.unop.len + 1)) (n : ℕ)
    (x : cycleMaps (animatedAlgebras.sphere.{u} n) (simplexAlgebra σ j).1) :
    (sphereClass ((DGAlgebra k).map (SimplexCategory.const ⦋0⦌ m.unop j).op σ) (0 : Fin 1) n x) ≍
      (sphereClass σ j n x) := by
  let σ' := (DGAlgebra k).map (SimplexCategory.const ⦋0⦌ m.unop j).op σ
  have h := (classMap_pointsEval_sphereClass σ' (0 : Fin 1) n x).trans
    (classMap_pointsEval_sphereClass σ j n x).symm
  let P := SSet.π₀ (sHom (animatedAlgebras.sphere.{u} n)
    (pointsSpace (simplexAlgebra σ j).1 ⟨1⟩))
  let a : P := sphereClass σ' (0 : Fin 1) n x
  let b : P := sphereClass σ j n x
  have e : a = b := (bijective_classMap_pointsEval _ _).1 h
  have ha : sphereClass σ' (0 : Fin 1) n x ≍ a := HEq.rfl
  have hb : sphereClass σ j n x ≍ b := HEq.rfl
  exact ha.trans ((heq_of_eq e).trans hb.symm)

omit [Algebra ℚ k] in
/-- Classes of cycles at a vertex of a simplex and at the algebra there agree. -/
theorem homotopyClass_vertex (σ : (DGAlgebra k).obj m) (j : Fin (m.unop.len + 1)) (i : ℕ)
    (c : homogeneousCycles (simplexAlgebra σ j).1 (i : ℤ)) :
    (homotopyClass ((DGAlgebra k).map (SimplexCategory.const ⦋0⦌ m.unop j).op σ)
      (0 : Fin 1) i c).1 ≍ (homotopyClass σ j i c).1 :=
  sphereClass_vertex σ j i (sphereCycle 0 c)

omit [Algebra ℚ k] in
/-- The animated algebra at a vertex. -/
theorem toAnimated_vertex (σ : (DGAlgebra k).obj m) (j : Fin (m.unop.len + 1)) :
    (animatedAlgebras k).map (SimplexCategory.const ⦋0⦌ m.unop j).op
      ((toAnimated k).app m σ) = (toAnimated k).app (op ⦋0⦌)
        ((DGAlgebra k).map (SimplexCategory.const ⦋0⦌ m.unop j).op σ) := by
  have h := NatTrans.naturality_apply (toAnimated k) (SimplexCategory.const ⦋0⦌ m.unop j).op σ
  exact h.symm

/-- Elements of homology correspond at a vertex of a simplex and at the algebra there. -/
theorem homotopyGroupEquiv_vertex_heq (σ : (DGAlgebra k).obj m) (j : Fin (m.unop.len + 1)) (i : ℕ)
    (x : (simplexAlgebra σ j).1.homologyModule (i : ℤ)) :
    homotopyGroupEquiv ((DGAlgebra k).map (SimplexCategory.const ⦋0⦌ m.unop j).op σ)
      (0 : Fin 1) i x ≍ homotopyGroupEquiv σ j i x := by
  obtain ⟨c, rfl⟩ := CommDGAlgCat.toHomologyModule_surjective _ x
  refine (homotopyGroup_vertex_heq_iff i ((toAnimated k).app m σ) j (toAnimated_vertex σ j)).2 ?_
  have h₁ := congrArg Subtype.val (homotopyGroupEquiv_toHomologyModule
    ((DGAlgebra k).map (SimplexCategory.const ⦋0⦌ m.unop j).op σ) (0 : Fin 1) i c)
  have h₂ := congrArg Subtype.val (homotopyGroupEquiv_toHomologyModule σ j i c)
  exact (heq_of_eq h₁).trans ((homotopyClass_vertex σ j i c).trans (heq_of_eq h₂).symm)

/-- Elements of homology at two vertices at one algebra with one element of the homotopy group
are equal. -/
theorem heq_of_homotopyGroupEquiv_heq {m' : SimplexCategoryᵒᵖ} (σ : (DGAlgebra k).obj m)
    (j : Fin (m.unop.len + 1)) (τ : (DGAlgebra k).obj m') (l : Fin (m'.unop.len + 1))
    (h : (DGAlgebra k).map (SimplexCategory.const ⦋0⦌ m.unop j).op σ =
      (DGAlgebra k).map (SimplexCategory.const ⦋0⦌ m'.unop l).op τ) (i : ℕ)
    {a : (simplexAlgebra σ j).1.homologyModule (i : ℤ)}
    {b : (simplexAlgebra τ l).1.homologyModule (i : ℤ)}
    (hab : homotopyGroupEquiv σ j i a ≍ homotopyGroupEquiv τ l i b) : a ≍ b := by
  have aux : ∀ (P P' : (DGAlgebra k).obj (op ⦋0⦌)), P = P' →
      ∀ (a : (simplexAlgebra P (0 : Fin 1)).1.homologyModule (i : ℤ))
        (b : (simplexAlgebra P' (0 : Fin 1)).1.homologyModule (i : ℤ)),
      homotopyGroupEquiv P (0 : Fin 1) i a ≍ homotopyGroupEquiv P' (0 : Fin 1) i b → a ≍ b := by
    rintro P _ rfl a b h
    exact heq_of_eq ((homotopyGroupEquiv P (0 : Fin 1) i).injective (eq_of_heq h))
  exact aux _ _ h a b ((homotopyGroupEquiv_vertex_heq σ j i a).trans
    (hab.trans (homotopyGroupEquiv_vertex_heq τ l i b).symm))

variable {J : Type u} [SmallCategory J] [IsFiltered J]
  {g : nerve (AsSmall.{u + 1} J) ⊗ Δ[1] ⟶ DGAlgebra k} {R : (DGAlgebra k).obj (op ⦋0⦌)}

omit [Algebra ℚ k] [IsFiltered J] in
/-- The legs of a cocone after a map. -/
theorem cylinderLeg_comp_edge {X : SSet.{u + 1}} (T : DGAlgebra k ⟶ X)
    (hg : ι₁ ≫ g = SSet.const R) (hT : ι₁ ≫ g ≫ T = SSet.const (T.app _ R))
    (v : (nerve (AsSmall.{u + 1} J)) _⦋0⦌) :
    (cylinderLeg (g ≫ T) hT v).edge = T.app _ (cylinderLeg g hg v).edge :=
  rfl

omit [Algebra ℚ k] [IsFiltered J] in
/-- The edges of the family after a map. -/
theorem map_comp_edge {X : SSet.{u + 1}} (T : DGAlgebra k ⟶ X) {a b : AsSmall.{u + 1} J}
    (f : a ⟶ b) :
    ((nerve.edgeMk f).map (ι₀ ≫ g ≫ T)).edge = T.app _ ((nerve.edgeMk f).map (ι₀ ≫ g)).edge :=
  rfl

omit [Algebra ℚ k] [IsFiltered J] in
/-- The legs of the cocone of animated algebras. -/
theorem cylinderLeg_comp_toAnimated (hg : ι₁ ≫ g = SSet.const R)
    (hT : ι₁ ≫ g ≫ toAnimated k = SSet.const ((toAnimated k).app _ R))
    (v : (nerve (AsSmall.{u + 1} J)) _⦋0⦌) :
    (cylinderLeg (g ≫ toAnimated k) hT v).edge =
      (toAnimated k).app _ (cylinderLeg g hg v).edge := by
  generalize toAnimated k = T at hT ⊢
  exact cylinderLeg_comp_edge T hg hT v

omit [Algebra ℚ k] [IsFiltered J] in
/-- The edges of the family of animated algebras. -/
theorem map_comp_toAnimated {a b : AsSmall.{u + 1} J} (f : a ⟶ b) :
    ((nerve.edgeMk f).map (ι₀ ≫ g ≫ toAnimated k)).edge =
      (toAnimated k).app _ ((nerve.edgeMk f).map (ι₀ ≫ g)).edge := by
  generalize toAnimated k = T
  exact map_comp_edge T f

/-- A class of homology at the source of an edge is an element of the homotopy group. -/
theorem exists_homotopyGroupEquiv_image (σ : (DGAlgebra k).obj (op ⦋1⦌)) (i : ℕ)
    (e : (animatedAlgebras k).obj (op ⦋1⦌)) (he : e = (toAnimated k).app _ σ)
    (x : (simplexAlgebra σ (0 : Fin 2)).1.homologyModule (i : ℤ)) :
    ∃ y : homotopyGroup i e (0 : Fin 2), y ≍ homotopyGroupEquiv σ (0 : Fin 2) i x ∧
      homotopyGroupMap i e (Fin.zero_le (1 : Fin 2)) y ≍
        homotopyGroupEquiv σ (1 : Fin 2) i
          (homologyModuleMap (simplexMap σ (Fin.zero_le (1 : Fin 2))) (i : ℤ) x) := by
  subst he
  exact ⟨homotopyGroupEquiv σ (0 : Fin 2) i x, HEq.rfl,
    heq_of_eq (homotopyGroupEquiv_map σ i (Fin.zero_le (1 : Fin 2)) x).symm⟩

/-- An element of a homotopy group at the source of an edge is a class of homology. -/
theorem exists_homotopyGroupEquiv_source (σ : (DGAlgebra k).obj (op ⦋1⦌)) (i : ℕ)
    (e : (animatedAlgebras k).obj (op ⦋1⦌)) (he : e = (toAnimated k).app _ σ)
    (y : homotopyGroup i e (0 : Fin 2)) :
    ∃ x, y ≍ homotopyGroupEquiv σ (0 : Fin 2) i x ∧
      homotopyGroupMap i e (Fin.zero_le (1 : Fin 2)) y ≍
        homotopyGroupEquiv σ (1 : Fin 2) i
          (homologyModuleMap (simplexMap σ (Fin.zero_le (1 : Fin 2))) (i : ℤ) x) := by
  subst he
  obtain ⟨x, rfl⟩ := (homotopyGroupEquiv σ (0 : Fin 2) i).surjective y
  exact ⟨x, HEq.rfl, heq_of_eq (homotopyGroupEquiv_map σ i (Fin.zero_le (1 : Fin 2)) x).symm⟩

/-- **An element of homology of a filtered colimit of animated algebras comes from a stage.** -/
theorem exists_stage_homology (hg : ι₁ ≫ g = SSet.const R)
    (hh : InfinityCat.IsColimitCocone (g ≫ toAnimated k) ((toAnimated k).app _ R)) (i : ℕ)
    (y : (simplexAlgebra R (0 : Fin 1)).1.homologyModule (i : ℤ)) :
    ∃ (v : (nerve (AsSmall.{u + 1} J)) _⦋0⦌)
      (x : (simplexAlgebra (cylinderLeg g hg v).edge (0 : Fin 2)).1.homologyModule (i : ℤ)),
      homologyModuleMap (simplexMap (cylinderLeg g hg v).edge (Fin.zero_le (1 : Fin 2)))
        (i : ℤ) x ≍ y := by
  obtain ⟨v, y', hy'⟩ := exists_stage_homotopyGroup i hh (homotopyGroupEquiv R (0 : Fin 1) i y)
  let σ := (cylinderLeg g hg v).edge
  have hl := cylinderLeg_comp_toAnimated hg hh.1 v
  have hh' := exists_homotopyGroupEquiv_source σ i
    (cylinderLeg (g ≫ toAnimated k) hh.1 v).edge hl y'
  refine hh'.elim fun x hx => ⟨v, x,
    heq_of_homotopyGroupEquiv_heq σ (1 : Fin 2) R (0 : Fin 1) ?_ i (hx.2.symm.trans hy')⟩
  exact (congrArg (fun θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ => (DGAlgebra k).map θ.op σ)
    (SimplexCategory.δ_zero_eq_const).symm).trans ((cylinderLeg g hg v).tgt_eq.trans
      (map_const_self R).symm)

/-- **Elements of homology at a stage with one image in a filtered colimit of animated algebras
have one image at a later stage.** -/
theorem exists_homology_eq_later (hg : ι₁ ≫ g = SSet.const R)
    (hh : InfinityCat.IsColimitCocone (g ≫ toAnimated k) ((toAnimated k).app _ R)) (i : ℕ)
    {a : AsSmall.{u + 1} J}
    (x x' : (simplexAlgebra (cylinderLeg g hg (nerveEquiv.symm a)).edge
      (0 : Fin 2)).1.homologyModule (i : ℤ))
    (hx : homologyModuleMap (simplexMap (cylinderLeg g hg (nerveEquiv.symm a)).edge
        (Fin.zero_le (1 : Fin 2))) (i : ℤ) x =
      homologyModuleMap (simplexMap (cylinderLeg g hg (nerveEquiv.symm a)).edge
        (Fin.zero_le (1 : Fin 2))) (i : ℤ) x') :
    ∃ (b : AsSmall.{u + 1} J) (f : a ⟶ b)
      (z z' : (simplexAlgebra ((nerve.edgeMk f).map (ι₀ ≫ g)).edge
        (0 : Fin 2)).1.homologyModule (i : ℤ)),
      z ≍ x ∧ z' ≍ x' ∧
        homologyModuleMap (simplexMap ((nerve.edgeMk f).map (ι₀ ≫ g)).edge
          (Fin.zero_le (1 : Fin 2))) (i : ℤ) z =
        homologyModuleMap (simplexMap ((nerve.edgeMk f).map (ι₀ ≫ g)).edge
          (Fin.zero_le (1 : Fin 2))) (i : ℤ) z' := by
  let σ := (cylinderLeg g hg (nerveEquiv.symm a)).edge
  have hl := cylinderLeg_comp_toAnimated hg hh.1 (nerveEquiv.symm a)
  refine (exists_homotopyGroupEquiv_image σ i
    (cylinderLeg (g ≫ toAnimated k) hh.1 (nerveEquiv.symm a)).edge hl x).elim fun y hy => ?_
  refine (exists_homotopyGroupEquiv_image σ i
    (cylinderLeg (g ≫ toAnimated k) hh.1 (nerveEquiv.symm a)).edge hl x').elim fun y' hy' => ?_
  refine (exists_homotopyGroupMap_eq_later i hh y y' (eq_of_heq
    (hy.2.trans ((heq_of_eq (congrArg _ hx)).trans hy'.2.symm)))).elim fun b hb => ?_
  refine hb.elim fun f hf => hf.elim fun w hw => hw.elim fun w' hw' => ?_
  let τ := ((nerve.edgeMk f).map (ι₀ ≫ g)).edge
  have hτ := map_comp_toAnimated (g := g) f
  refine (exists_homotopyGroupEquiv_source τ i
    ((nerve.edgeMk f).map (ι₀ ≫ g ≫ toAnimated k)).edge hτ w).elim fun z hz => ?_
  refine (exists_homotopyGroupEquiv_source τ i
    ((nerve.edgeMk f).map (ι₀ ≫ g ≫ toAnimated k)).edge hτ w').elim fun z' hz' => ?_
  have hv : (DGAlgebra k).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op τ =
      (DGAlgebra k).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)).op σ := by
    rw [← SimplexCategory.δ_one_eq_const]
    exact ((nerve.edgeMk f).map (ι₀ ≫ g)).src_eq.trans
      (cylinderLeg g hg (nerveEquiv.symm a)).src_eq.symm
  refine ⟨b, f, z, z',
    heq_of_homotopyGroupEquiv_heq τ (0 : Fin 2) σ (0 : Fin 2) hv i
      (hz.1.symm.trans (hw'.1.trans hy.1)),
    heq_of_homotopyGroupEquiv_heq τ (0 : Fin 2) σ (0 : Fin 2) hv i
      (hz'.1.symm.trans (hw'.2.1.trans hy'.1)), ?_⟩
  exact (homotopyGroupEquiv τ (1 : Fin 2) i).injective
    (eq_of_heq (hz.2.symm.trans ((heq_of_eq hw'.2.2).trans hz'.2)))

end LanglandsSpectral

end
