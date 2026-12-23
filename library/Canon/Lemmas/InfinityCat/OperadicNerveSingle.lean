/-
One-member families in an operadic nerve, and the part of a simplicial subset over an object.
-/
import Canon.Lemmas.InfinityCat.LeftKanExtensionNerve
import Canon.Lemmas.InfinityCat.OperadicNerveColimit

/-!
# One-member families in an operadic nerve

Let `C` be a topological category with underlying sets and maps `U`, as in the definition of
`InfinityCat.OperadicNerve U hC`, in which the underlying maps of the morphisms are injective.

## Main definitions and results

* `InfinityCat.OperadicNerve.Fam.single hinj`: the functor from `C` to the finite families of
  objects of `C` that sends an object to the family with this one member.
* `InfinityCat.OperadicNerve.ofNerveUnderlying hinj`: the map from the nerve of `C` to the
  underlying ∞-category of the operadic nerve.
* `InfinityCat.OperadicNerve.exists_eq_ofNerveUnderlying_app_mk₁`: every edge of the
  underlying ∞-category is the edge of a morphism of `C`.
* `InfinityCat.OperadicNerve.exists_forall_nonempty_edge_subcomplexOver`: let `D` be a
  simplicial subset of the operadic nerve that contains the edges between its vertices, and
  `E` an object of `D` with exactly one morphism to every object of `C`.  Then the morphism
  from `E` is a vertex of the part of `D` over an object `M`, and it has an edge to every
  vertex of this part: a morphism `N ⟶ M` receives the morphism `E ⟶ N`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite

namespace InfinityCat

namespace OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  (hinj : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), Function.Injective (U.map f))

/-- The functor from `C` to the finite families of objects of `C` that sends an object to the
family with this one member and a morphism to the morphism of families with this one
component; the underlying maps of the morphisms of `C` are injective. -/
def Fam.single : C ⥤ Fam U hC where
  obj M := Fam.singleObj U hC M
  map g := Fam.Hom.ofCopies (m := 1) (n := 1) id (fun _ => g) (fun _ => hinj g)
    (fun i i' h _ => absurd (Subsingleton.elim i i') h)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The chains of morphisms of `C`, as simplices of the operadic nerve, lie over the pointed
set `⟨1⟩`. -/
theorem nerveMap_single_comp_ofNerve_comp_proj :
    (nerveMap (Fam.single (U := U) (hC := hC) hinj) ≫ CoherentNerve.ofNerve (Fam U hC)) ≫
      proj U hC = const (NFin.pt 1) := by
  ext d x
  refine (proj_ofNerve U hC d _).trans ?_
  refine CategoryTheory.Functor.hext (fun _ => rfl) (fun i j h => heq_of_eq ?_)
  rfl

/-- The map from the nerve of `C` to the underlying ∞-category of the operadic nerve: it sends
an object to the vertex of its one-member family, a morphism to its edge, and a chain of
composable morphisms to the simplex whose homotopies are constant. -/
noncomputable def ofNerveUnderlying :
    nerve C ⟶ (underlying (proj U hC) : SSet.{u + 1}) :=
  Subcomplex.lift (nerveMap (Fam.single hinj) ≫ CoherentNerve.ofNerve (Fam U hC))
    (range_le_fibre _ _ _ (nerveMap_single_comp_ofNerve_comp_proj hinj))

/-- The map from the nerve of `C` sends an object to the vertex of its one-member family. -/
theorem ofNerveUnderlying_app_obj (M : C) :
    ((ofNerveUnderlying (U := U) (hC := hC) hinj).app (op ⦋0⦌) (nerveEquiv.symm M)).1 = pt U hC M :=
  rfl

/-- The map from the nerve of `C` sends a morphism to the edge of the morphism of one-member
families with this component. -/
theorem ofNerveUnderlying_app_mk₁ {N M : C} (g : N ⟶ M) :
    ((ofNerveUnderlying (U := U) (hC := hC) hinj).app (op ⦋1⦌) (ComposableArrows.mk₁ g)).1 =
      edge ((Fam.single (U := U) (hC := hC) hinj).map g) :=
  congrArg ((CoherentNerve.ofNerve (Fam U hC)).app _) (nerveMap_app_mk₁ _ g)

/-- The end of the edge of a morphism `g : N ⟶ M` is the vertex of `M`. -/
theorem δ_zero_ofNerveUnderlying_app_mk₁ {N M : C} (g : N ⟶ M) :
    (underlying (proj U hC) : SSet.{u + 1}).δ 0
        ((ofNerveUnderlying (U := U) (hC := hC) hinj).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) =
      (ofNerveUnderlying hinj).app (op ⦋0⦌) (nerveEquiv.symm M) :=
  (SSet.δ_naturality_apply (ofNerveUnderlying (U := U) (hC := hC) hinj) 0 _).symm.trans
    (congrArg _ (ComposableArrows.ext₀ rfl))

/-- The origin of the edge of a morphism `g : N ⟶ M` is the vertex of `N`. -/
theorem δ_one_ofNerveUnderlying_app_mk₁ {N M : C} (g : N ⟶ M) :
    (underlying (proj U hC) : SSet.{u + 1}).δ 1
        ((ofNerveUnderlying (U := U) (hC := hC) hinj).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) =
      (ofNerveUnderlying hinj).app (op ⦋0⦌) (nerveEquiv.symm N) :=
  (SSet.δ_naturality_apply (ofNerveUnderlying (U := U) (hC := hC) hinj) 1 _).symm.trans
    (congrArg _ (ComposableArrows.ext₀ rfl))

/-- Every edge of the underlying ∞-category of the operadic nerve that ends at the vertex of
an object `M` is the edge of a morphism of `C` to `M`. -/
theorem exists_eq_ofNerveUnderlying_app_mk₁
    (ε : (underlying (proj U hC) : SSet.{u + 1}) _⦋1⦌) (M : C)
    (hε : ((underlying (proj U hC) : SSet.{u + 1}).δ 0 ε).1 = pt U hC M) :
    ∃ (N : C) (g : N ⟶ M), ε = (ofNerveUnderlying hinj).app (op ⦋1⦌) (ComposableArrows.mk₁ g) := by
  obtain ⟨e, he⟩ := ε
  obtain ⟨X, Y, G, rfl⟩ := exists_edge_eq e
  have hY : Y = Fam.singleObj U hC M := vertex_injective ((δ_zero_edge G).symm.trans hε)
  subst hY
  have hX : (proj U hC).app _ (vertex X) = NFin.pt 1 := by
    have h1 : (OperadicNerve U hC).δ 1 (edge G) ∈ (underlying (proj U hC)).obj (op ⦋0⦌) :=
      ((underlying (proj U hC) : SSet.{u + 1}).δ 1 ⟨edge G, he⟩).2
    rw [δ_one_edge] at h1
    exact (vertex_mem_fibre_iff _ _ _).1 h1
  obtain ⟨k, Xf⟩ := X
  obtain rfl : k = 1 :=
    NFin.pt_injective ((proj_app_vertex (U := U) (hC := hC) ⟨k, Xf⟩).symm.trans hX)
  obtain ⟨N, rfl⟩ : ∃ N, Xf = fun _ => N :=
    ⟨Xf 0, funext fun i => congrArg Xf (Subsingleton.elim i 0)⟩
  obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff (NFin.pt 1) _).1 he
  have h1 : (NFin.{u + 1}).map φ.op (NFin.pt 1) =
      ComposableArrows.mk₁ (𝟙 (FinPtd.of.{u + 1} 1)) :=
    ComposableArrows.ext₁ rfl rfl (by simp; rfl)
  have hi : Fam.Hom.index G = 𝟙 (FinPtd.of.{u + 1} 1) :=
    mk₁_injective ((proj_app_edge G).symm.trans (hφ.symm.trans h1))
  obtain ⟨g, hg⟩ := Fam.Hom.exists_of_index_eq_some G (a := 0) (b := 0) (congrFun hi 0)
  refine ⟨N, g, Subtype.ext ((congrArg edge ?_).trans (ofNerveUnderlying_app_mk₁ hinj g).symm)⟩
  refine Subtype.ext (funext fun i => ?_)
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact hg

include hinj in
/-- The disks over an object have a first object.  Let `D` be a simplicial subset of the
operadic nerve that contains the edges between its vertices, and `E` an object of `D` with
exactly one morphism to every object of `C`.  The morphism `E ⟶ M` is a vertex of the part of
`D` over an object `M`, and it has an edge to every vertex of this part: the vertex of a
morphism `g : N ⟶ M` receives the edge of the triangle of `E ⟶ N`, `g` and `E ⟶ M`. -/
theorem exists_forall_nonempty_edge_subcomplexOver (D : (OperadicNerve U hC).Subcomplex)
    (hfull : ∀ x : (OperadicNerve U hC) _⦋1⦌, (OperadicNerve U hC).δ 1 x ∈ D.obj (op ⦋0⦌) →
      (OperadicNerve U hC).δ 0 x ∈ D.obj (op ⦋0⦌) → x ∈ D.obj (op ⦋1⦌))
    (E : C) (hED : pt U hC E ∈ D.obj (op ⦋0⦌)) (hE : ∀ Z : C, Nonempty (Unique (E ⟶ Z)))
    (M : C) (m : (underlying (proj U hC) : SSet.{u + 1}) _⦋0⦌) (hm : m.1 = pt U hC M) :
    ∃ k₀ : (subcomplexOver (proj U hC) D m : SSet.{u + 1}) _⦋0⦌,
      ∀ k : (subcomplexOver (proj U hC) D m : SSet.{u + 1}) _⦋0⦌, Nonempty (Edge k₀ k) := by
  let W : SSet.{u + 1} := (underlying (proj U hC) : SSet.{u + 1})
  let T : nerve C ⟶ W := ofNerveUnderlying (U := U) (hC := hC) hinj
  have key : ∀ {v w : (OperadicNerve U hC) _⦋0⦌}, v = w → w ∈ D.obj (op ⦋0⦌) →
      v ∈ D.obj (op ⦋0⦌) := fun h hw => h ▸ hw
  obtain ⟨uM⟩ := hE M
  have hm' : T.app (op ⦋0⦌) (nerveEquiv.symm M) = m := Subtype.ext hm.symm
  have hδ₀ : ∀ {N : C} (g : N ⟶ M), W.δ 0 (T.app (op ⦋1⦌) (ComposableArrows.mk₁ g)) = m := fun g =>
    (δ_zero_ofNerveUnderlying_app_mk₁ hinj g).trans hm'
  have hδ₁ : ∀ {N N' : C} (g : N ⟶ N'),
      (W.δ 1 (T.app (op ⦋1⦌) (ComposableArrows.mk₁ g))).1 = pt U hC N := fun g =>
    congrArg Subtype.val (δ_one_ofNerveUnderlying_app_mk₁ hinj g)
  have hmem₀ : altSliceOver.coneVertex m (T.app (op ⦋1⦌) (ComposableArrows.mk₁ uM.default)) (hδ₀ _) ∈
      (subcomplexOver (proj U hC) D m).obj (op ⦋0⦌) := by
    change (underlying (proj U hC)).ι.app _ ((altSliceOver.forget (yonedaEquiv.symm m)).app _
      (altSliceOver.coneVertex m (T.app (op ⦋1⦌) (ComposableArrows.mk₁ uM.default)) (hδ₀ _))) ∈
        D.obj (op ⦋0⦌)
    rw [altSliceOver.forget_app_coneVertex]
    exact key (hδ₁ uM.default) hED
  refine ⟨⟨_, hmem₀⟩, fun k => ?_⟩
  obtain ⟨s, hs⟩ := k
  obtain ⟨hε, hs'⟩ := altSliceOver.exists_eq_coneVertex m s
  generalize (altSliceOver.cocone m).app _
    (((altSliceOver (yonedaEquiv.symm m)).σ 0 s, yonedaEquiv (𝟙 Δ[1])) :
      (altSliceOver (yonedaEquiv.symm m) ⊗ Δ[1]) _⦋1⦌) = ε at hε hs'
  subst hs'
  obtain ⟨N, g, rfl⟩ := exists_eq_ofNerveUnderlying_app_mk₁ hinj ε M
    ((congrArg Subtype.val hε).trans hm)
  obtain ⟨uN⟩ := hE N
  let θ : W _⦋2⦌ := T.app (op ⦋2⦌) (ComposableArrows.mk₂ uN.default g)
  have h₀ : W.δ 0 θ = T.app (op ⦋1⦌) (ComposableArrows.mk₁ g) :=
    (SSet.δ_naturality_apply T 0 _).symm.trans (congrArg (T.app (op ⦋1⦌)) (nerve.δ₀_mk₂_eq _ g))
  have h₁ : W.δ 1 θ = T.app (op ⦋1⦌) (ComposableArrows.mk₁ uM.default) :=
    ((SSet.δ_naturality_apply T 1 _).symm.trans
      (congrArg (T.app (op ⦋1⦌)) (nerve.δ₁_mk₂_eq _ g))).trans
      (congrArg (fun f => T.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) (uM.uniq _))
  have h₂ : W.δ 2 θ = T.app (op ⦋1⦌) (ComposableArrows.mk₁ uN.default) :=
    (SSet.δ_naturality_apply T 2 _).symm.trans (congrArg (T.app (op ⦋1⦌)) (nerve.δ₂_mk₂_eq _ g))
  have hθ : W.δ 0 (W.δ 0 θ) = m := by
    rw [h₀]
    exact hδ₀ g
  have hθ' : W.δ 0 (W.δ 1 θ) = m := by
    rw [h₁]
    exact hδ₀ _
  have hsrc : pt U hC N ∈ D.obj (op ⦋0⦌) := by
    have h3 : (underlying (proj U hC)).ι.app _ ((altSliceOver.forget (yonedaEquiv.symm m)).app _
        (altSliceOver.coneVertex m (T.app (op ⦋1⦌) (ComposableArrows.mk₁ g)) hε)) ∈ D.obj (op ⦋0⦌) := hs
    rw [altSliceOver.forget_app_coneVertex] at h3
    exact key (hδ₁ g).symm h3
  have hmem : altSliceOver.coneEdge m θ hθ ∈ (subcomplexOver (proj U hC) D m).obj (op ⦋1⦌) := by
    change (underlying (proj U hC)).ι.app _ ((altSliceOver.forget (yonedaEquiv.symm m)).app _
      (altSliceOver.coneEdge m θ hθ)) ∈ D.obj (op ⦋1⦌)
    rw [altSliceOver.forget_app_coneEdge, h₂]
    refine hfull _ ?_ ?_
    · exact key (hδ₁ uN.default) hED
    · exact key (congrArg Subtype.val (δ_zero_ofNerveUnderlying_app_mk₁ hinj uN.default)) hsrc
  refine ⟨Edge.mk ⟨altSliceOver.coneEdge m θ hθ, hmem⟩ (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · exact (altSliceOver.δ_one_coneEdge _ _ hθ hθ').trans
      (altSliceOver.coneVertex_congr h₁ _ (hδ₀ _))
  · exact (altSliceOver.δ_zero_coneEdge _ _ hθ).trans
      (altSliceOver.coneVertex_congr h₀ _ hε)

end OperadicNerve

end InfinityCat
