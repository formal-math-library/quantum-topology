import Canon.LanglandsSatake.ExternalProduct
import Canon.LanglandsSatake.GraphLift
import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentShiftPropertiesOperations
import Canon.Lemmas.LanglandsSatake.Convolution.DerivedSupportedSections
import Canon.Lemmas.LanglandsSatake.Exact.ProductModule
import Canon.Lemmas.LanglandsSatake.Graph.LocusMaps
import Canon.Lemmas.LanglandsSatake.Graph.LoopRelations
import Canon.Lemmas.LanglandsSatake.SmoothProduct
import Canon.Lemmas.LanglandsStatement.Satake.AmbientInclusion

/-!
# Images of lifted modules lie over the lattices of loops

The lift of a module to the graphs lives on the loop graphs. So the direct images of its product
with another module vanish over the lattices outside the part of level `N` of the affine
Grassmannian. For the trivial group acting on a line there are such lattices in the window of level
one.

## Main results

* `LanglandsSatake.isZeroOn_homology_directImage_of_isZeroOn`
* `LanglandsSatake.isZeroOn_homology_directImage_graphLift`
* `LanglandsSatake.exists_disjoint_loopClosedPoint`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry DerivedCategory
  ClassicalLanglands LanglandsStatement
open AlgebraicGeometry (LoopGroup)

namespace LanglandsSatake

section Vanishing

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}

/-- A module is zero on an open exactly if its restriction to the open is zero. -/
theorem isZeroOn_iff_isZero_restrictModules
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {W : X.left.Opens} :
    IsZeroOn M W ↔ IsZero ((restrictModules W (differentialOperatorSheaf X)).obj M) := by
  refine ⟨fun h => (IsZero.iff_id_eq_zero _).2 (SheafOfModules.hom_ext <|
    PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext <| LinearMap.ext fun s => ?_),
      fun h V hV => ?_⟩
  · refine @Subsingleton.elim _ (h ((openImage W).obj V.unop) ?_) _ _
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  · have hV' : (openImage W).obj ((Opens.map (Opens.inclusion' W)).obj V) = V :=
      Opens.ext (Set.image_preimage_eq_of_subset fun p hp => ⟨⟨p, hV hp⟩, rfl⟩)
    rw [← hV']
    exact subsingleton_of_forall_eq 0 fun s =>
      congrArg (fun g : (restrictModules W (differentialOperatorSheaf X)).obj M ⟶ _ =>
        (g.val.app (Opposite.op ((Opens.map (Opens.inclusion' W)).obj V))).hom s)
          (h.eq_of_src (𝟙 _) 0)

/-- The cohomology of a complex that vanishes on an open vanishes there. -/
theorem isZeroOn_homology_of_isZero_restrict {W : X.left.Opens}
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u} (restrictSheafRing W (differentialOperatorSheaf X)))]
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))}
    (h : IsZero ((restrictModules W (differentialOperatorSheaf X)).mapDerivedCategory.obj K))
    (n : ℤ) : IsZeroOn ((homologyFunctor _ n).obj K) W :=
  isZeroOn_iff_isZero_restrictModules.2 (((homologyFunctor _ n).map_isZero h).of_iso
    (((restrictModules W (differentialOperatorSheaf X)).mapDerivedHomologyIso n).app K).symm)

/-- **The direct image of a module vanishes on an open over which the module does.** -/
theorem isZeroOn_homology_directImage_of_isZeroOn [CharZero k] [Smooth X.hom] [Smooth Y.hom]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y))] (f : X ⟶ Y)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {W : Y.left.Opens}
    (h : IsZeroOn M (f.left ⁻¹ᵁ W)) (n : ℤ) :
    IsZeroOn ((homologyFunctor _ n).obj ((directImage f).obj ((singleFunctor _ 0).obj M))) W := by
  let V := (Opens.map f.left.base).obj W
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (restrictSheafRing W (differentialOperatorSheaf Y)))
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (restrictSheafRing V (differentialOperatorSheaf X)))
  exact isZeroOn_homology_of_isZero_restrict (isZero_restrict_directImage f W
    (((singleFunctor _ 0).map_isZero (isZeroOn_iff_isZero_restrictModules.1 h)).of_iso
      (((restrictModules V (differentialOperatorSheaf X)).mapDerivedCategorySingleFunctor 0).app
        M))) n

end Vanishing

section Lift

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient smooth_prod

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {a N : ℕ} {W : (ρ.latticeAmbient (a + N) k).left.Opens}
  (hW : Disjoint (W : Set (ρ.latticeAmbient (a + N) k).left)
    (closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g})))
  (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k)))
  (B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k)))

include hW in
/-- The product of a lift with a module vanishes over the lattices outside the part of level
`N`. -/
theorem isZeroOn_externalProduct_graphLift :
    IsZeroOn (((externalProduct (graphAmbient ρ a (a + N)) (ρ.latticeAmbient a k)).obj
        ((graphLift ρ a (a + N)).obj A)).obj B)
      ((prod.fst ≫ graphLattice ρ a (a + N) :
        graphAmbient ρ a (a + N) ⨯ ρ.latticeAmbient a k ⟶ _).left ⁻¹ᵁ W) := by
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k)))
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ a (a + N))))
  let := HasDerivedCategory.standard (SheafOfModules.{u} (restrictSheafRing
    (graphLocus ρ a (a + N)).compl (differentialOperatorSheaf (graphAmbient ρ a (a + N)))))
  rw [externalProduct_obj_obj]
  refine isZeroOn_pairModule _ _ (graphLocus ρ a (a + N)).isClosed isClosed_univ (fun V hV O hO =>
    isZeroOn_homology_of_isZero_restrict (supportOutside_derivedSupportedSections
      (graphLocus ρ a (a + N)) _ _) _ O fun p hp => Set.disjoint_left.1 hV (hO hp))
    (fun V hV O hO => ?_) _ (Set.disjoint_left.2 fun p hp hpE => Set.disjoint_left.1 hW hp
      (graphLattice_mem_closure ρ a N ((coe_graphLocus ρ a N).subset hpE.1)))
  obtain rfl : O = ⊥ := le_bot_iff.1 fun p hp => (Set.disjoint_left.1 hV (hO hp) trivial).elim
  exact ⟨fun _ _ => dSections_ext_nhds fun _ hp => hp.elim⟩

include hW in
/-- **Direct images of the product of a lift with a module** vanish over the lattices outside the
part of level `N`. -/
theorem isZeroOn_homology_directImage_graphLift {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf
      (graphAmbient ρ a (a + N) ⨯ ρ.latticeAmbient a k)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    (f : graphAmbient ρ a (a + N) ⨯ ρ.latticeAmbient a k ⟶ Y) (p : Y ⟶ ρ.latticeAmbient (a + N) k)
    (hf : f ≫ p = prod.fst ≫ graphLattice ρ a (a + N)) (n : ℤ) :
    IsZeroOn ((homologyFunctor _ n).obj ((directImage f).obj ((singleFunctor _ 0).obj
      (((externalProduct (graphAmbient ρ a (a + N)) (ρ.latticeAmbient a k)).obj
        ((graphLift ρ a (a + N)).obj A)).obj B)))) (p.left ⁻¹ᵁ W) := by
  refine isZeroOn_homology_directImage_of_isZeroOn f ?_ n
  have h := isZeroOn_externalProduct_graphLift ρ hW A B
  rw [← hf] at h
  exact h

end Lift

section Line

variable (k : Type u) [Field k]

/-- The trivial group acting on a line. -/
def trivialLine : MatrixRealisation k k :=
  ⟨1, fun _ => 1, fun _ _ _ => 1, fun _ => ⟨fun i j => by simp, fun i j => by
    simp [Subsingleton.elim i j]⟩, Subsingleton.elim _ _⟩

/-- The point of the zero subspace in the window of level one. -/
def trivialLineZero : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))) ⟶
    (trivialLine k).latticeAmbient 1 k :=
  Pi.lift fun _ => MatrixRealisation.subspacePoint (K := k) ⊥ (by simp)

/-- The zero subspace is not the standard lattice. -/
theorem trivialLineZero_ne : (trivialLineZero k).left (IsLocalRing.closedPoint k) ≠
    (trivialLine k).loopClosedPoint 1 1 := by
  intro h
  let σ := trivialLine k
  let j : Fin σ.count := (0 : Fin 1)
  let x := IsLocalRing.closedPoint k
  have hz : (trivialLineZero k).left ≫ σ.ambientFactor 1 k j =
      (MatrixRealisation.subspacePoint (k := k) (K := k) ⊥ (by simp)).left :=
    over_pi_lift_left _ j
  have he : (MatrixRealisation.subspacePoint (k := k) (K := k) (ι := σ.Slots j 1) ⊥
      (by simp)).left x = (MatrixRealisation.subspacePoint (k := k) (σ.window 1 1 j)
        (σ.finrank_window_lt 1 1 j)).left x := by
    rw [← hz, ← σ.loopPoint_left_factor (N := 1) 1 j]
    exact congrArg (σ.ambientFactor 1 k j) h
  have hd : Module.finrank k (⊥ : Submodule k (σ.Slots j 1 → k)) =
      Module.finrank k (σ.window 1 1 j) := congrArg Fin.val (latticeFactorι_eq k _ he)
  have hb : σ.window 1 1 j = ⊥ := Submodule.finrank_eq_zero.1 (hd.symm.trans (finrank_bot k _))
  have h0 : (fun p : σ.Slots j 1 => (σ.matrix (1 : LoopGroup k k k) j p.down.1
      (0 : Fin 1)).coeff ((p.down.2.1 : ℤ) - (1 : ℕ) - (0 : ℕ))) ∈ σ.window 1 1 j :=
    Submodule.subset_span ⟨((0 : Fin 1), 0), rfl⟩
  rw [hb, Submodule.mem_bot] at h0
  have h1 := congrFun h0 ⟨((0 : Fin 1), (1 : Fin 2))⟩
  change ((1 : LoopGroup k k k).val.ofConv 1).coeff ((1 : ℕ) - (1 : ℕ) - (0 : ℕ)) = 0 at h1
  simp at h1

/-- **For the trivial group acting on a line** the window of level one has lattices outside the part
of level one. -/
theorem exists_disjoint_loopClosedPoint :
    ∃ (σ : MatrixRealisation k k) (W : (σ.latticeAmbient (1 + 1) k).left.Opens),
      Disjoint (W : Set (σ.latticeAmbient (1 + 1) k).left)
        (closure (σ.loopClosedPoint (1 + 1) '' {g | σ.IsBounded 1 g})) ∧
      Nonempty ((σ.ambientInclusion 1 k).left ⁻¹ᵁ W) := by
  let σ := trivialLine k
  let y := σ.loopPoint (K := k) (1 + 1) 1
  have hy : IsClosedImmersion y.left := by
    have : IsClosedImmersion (y.left ≫ (σ.latticeAmbient (1 + 1) k).hom) := by
      rw [Over.w]
      change IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap k k)))
      rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
      infer_instance
    exact IsClosedImmersion.of_comp _ (σ.latticeAmbient (1 + 1) k).hom
  have hc := y.left.isClosedEmbedding.isClosed_range
  refine ⟨σ, ⟨(Set.range y.left)ᶜ, hc.isOpen_compl⟩, disjoint_compl_left.mono_right
    (closure_minimal ?_ hc), ⟨(trivialLineZero k).left (IsLocalRing.closedPoint k), ?_⟩⟩
  · rintro _ ⟨g, -, rfl⟩
    have : g = 1 := Units.ext (WithConv.ofConv_injective (Subsingleton.elim _ _))
    exact ⟨IsLocalRing.closedPoint k, congrArg (σ.loopClosedPoint (1 + 1)) this.symm⟩
  · rintro ⟨x, hx⟩
    obtain rfl : x = IsLocalRing.closedPoint k :=
      Subsingleton.elim (α := Spec (CommRingCat.of k)) _ _
    have := σ.isClosedImmersion_ambientInclusion 1 k
    exact trivialLineZero_ne k ((σ.ambientInclusion 1 k).left.isClosedEmbedding.injective
      (hx.symm.trans (σ.ambientInclusion_loopClosedPoint 1 (isBounded_one σ 1)).symm))

end Line

end LanglandsSatake

end
