/-
Maps of ordinary pairs, and those of modules over one algebra.
-/
import Canon.Lemmas.DerivedGeometry.Cotangent.Components.ShapeMaps
import Canon.Lemmas.DerivedGeometry.Cotangent.DiscreteDerivation
import Canon.Lemmas.DerivedGeometry.EtaleLift.SplitPair
import Canon.Lemmas.FurtherNotions.DerivationExamples.PairFibration
import Canon.Lemmas.FurtherNotions.DerivationExamples.PointsTriangle

/-!
# Modules over one algebra

A map of ordinary algebras with a semilinear map of modules is a map of animated algebras with a
module.  It is a map of modules over one algebra exactly when the map of algebras is the identity,
and not when it is another endomorphism.  Every ordinary module over an ordinary algebra is a
module over its animated algebra, up to equivalence.

## Main definitions and results

* `DerivedGeometry.semilinearEdge f g hg`: the map of pairs of a semilinear map.
* `DerivedGeometry.exists_modulesOver_eq_iff`: when it is a map of modules over the algebra.
* `DerivedGeometry.exists_modulesOver_ofAlgebra`: ordinary modules.
-/

universe v u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite InfinityCat.FunctorNerve

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- Restriction of discrete functors. -/
theorem discretePresheaves_pre {C D : Type} [Category.{u} C] [Category.{u} D] (G : C ⥤ D) :
    discretePresheaves D ≫ (pre (opIndexMap G)).app SSet.infinityCategoryOfSpaces.{u} =
      nerveMap ((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type u)).obj G.op) ≫ discretePresheaves C := by
  have h : ofFunctorNerve Dᵒᵖ (Type u) ≫ (pre (opIndexMap G)).app (nerve (Type u) : SSet.{u + 1}) =
      nerveMap ((Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ (Type u)).obj G.op) ≫
        ofFunctorNerve Cᵒᵖ (Type u) := by
    rw [ofFunctorNerve, curry_pre_app, ofFunctorNerve, ← curry_natural_left]
    refine congrArg curry (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => ?_))
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl
  rw [discretePresheaves, discretePresheaves, Category.assoc, (pre (opIndexMap G)).naturality,
    reassoc_of% h]

variable {A B M N : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [AddCommGroup M]
  [Module A M] [AddCommGroup N] [Module B N]

open PolynomialModuleCat

/-- The edge of functors to spaces of a map of ordinary algebras and a semilinear map. -/
def semilinearPointsEdge (f : A →ₐ[k] B) (g : M →+ N) (hg : ∀ a m, g (a • m) = f a • g m) :
    SSet.Edge (animatedModules.ofModule (k := k) A M).1
      (animatedModules.ofModule (k := k) B N).1 :=
  let e := (nerve.edgeMk (mapPoints f g hg)).map (discretePresheaves (PolynomialModuleCat k))
  SSet.Edge.mk e.edge (e.src_eq.trans (discretePresheaves_vertex (PolynomialModuleCat k) _))
    (e.tgt_eq.trans (discretePresheaves_vertex (PolynomialModuleCat k) _))

/-- A map of ordinary algebras and a semilinear map of modules, as a map of animated algebras with
a module. -/
def semilinearEdge (f : A →ₐ[k] B) (g : M →+ N) (hg : ∀ a m, g (a • m) = f a • g m) :
    SSet.Edge (animatedModules.ofModule (k := k) A M) (animatedModules.ofModule (k := k) B N) :=
  SSet.Edge.mk ⟨(semilinearPointsEdge f g hg).edge, InfinityCat.mem_fullSubcomplex_of_edge _
      ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (animatedModules.ofModule A M).2)
      ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (animatedModules.ofModule B N).2)⟩
    (Subtype.ext (semilinearPointsEdge f g hg).src_eq)
    (Subtype.ext (semilinearPointsEdge f g hg).tgt_eq)

/-- The map of algebras of a map of ordinary pairs, as a map of presheaves of points. -/
theorem toAlgebra_semilinearEdge (f : A →ₐ[k] B) (g : M →+ N) (hg : ∀ a m, g (a • m) = f a • g m) :
    (animatedAlgebras.ι k).app _
        ((animatedModules.toAlgebra k).app _ (semilinearEdge f g hg).edge) =
      (discretePresheaves (PolynomialAlgebraCat k)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (Functor.whiskerLeft (zeroModule k).op (mapPoints f g hg))) := by
  have h₁ := ConcreteCategory.congr_hom
    (NatTrans.congr_app (Cotangent.toAlgebra_ι (k := k)) (op ⦋1⦌)) (semilinearEdge f g hg).edge
  have h₂ := ConcreteCategory.congr_hom
    (NatTrans.congr_app (discretePresheaves_pre (zeroModule k)) (op ⦋1⦌))
    (ComposableArrows.mk₁ (mapPoints f g hg))
  have h₃ := nerveMap_app_mk₁ ((Functor.whiskeringLeft _ _ (Type u)).obj (zeroModule k).op)
    (mapPoints f g hg)
  exact (NatTrans.comp_app_apply _ _ _ _).symm.trans (h₁.trans (h₂.trans
    (congrArg ((discretePresheaves (PolynomialAlgebraCat k)).app (op ⦋1⦌)) h₃)))

/-- An edge of a fibre is one that goes to the degenerate edge. -/
theorem edge_mem_fibre_iff {X S : SSet.{u}} (p : X ⟶ S) (s : S _⦋0⦌) (e : X _⦋1⦌) :
    e ∈ (InfinityCat.fibre p s).obj (op ⦋1⦌) ↔ p.app _ e = S.σ 0 s := by
  change p.app _ e ∈ (SSet.Subcomplex.ofSimplex s).obj (op ⦋1⦌) ↔ _
  rw [SSet.Subcomplex.mem_ofSimplex_obj_iff]
  refine ⟨fun ⟨φ, h⟩ => h.symm.trans ?_, fun h => ⟨SimplexCategory.σ 0, h.symm⟩⟩
  exact congrArg (fun ψ => S.map ψ s)
    (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- A map out of the nerve of a category that composes to the nerve of a faithful functor takes
only identities to degenerate edges. -/
theorem eq_id_of_app_eq_σ {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]
    {Y : SSet.{max u v}} {d : (nerve C : SSet.{max u v}) ⟶ Y} {q : Y ⟶ nerve D} {W : C ⥤ D}
    [W.Faithful] (hdq : d ≫ q = nerveMap W) {F : C} (β : F ⟶ F)
    (h : d.app (op ⦋1⦌) (ComposableArrows.mk₁ β) =
      Y.σ 0 (d.app (op ⦋0⦌) (ComposableArrows.mk₀ F))) : β = 𝟙 F := by
  have hq : ∀ n x, q.app n (d.app n x) = (nerveMap W).app n x := fun n x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hdq n) x
  refine W.map_injective (mk₁_injective ?_)
  refine (nerveMap_app_mk₁ W β).symm.trans ((hq _ _).symm.trans ((congrArg (q.app _) h).trans ?_))
  refine (SSet.σ_naturality_apply q 0 _).trans ((congrArg ((nerve D).σ 0) (hq _ _)).trans ?_)
  rw [W.map_id, ← nerve.σ₀_mk₀_eq]
  exact congrArg ((nerve D).σ 0) (ComposableArrows.ext₀ rfl)

/-- A natural endomorphism of a presheaf of sets is the identity when it is a degenerate edge of
functors to spaces. -/
theorem eq_id_of_discretePresheaves_eq {C : Type} [Category.{u} C] {F : Cᵒᵖ ⥤ Type u} (β : F ⟶ F)
    (h : (discretePresheaves C).app (op ⦋1⦌) (ComposableArrows.mk₁ β) =
      ((ihom (opIndex C)).obj SSet.infinityCategoryOfSpaces.{u}).σ 0
        ((discretePresheaves C).app (op ⦋0⦌) (ComposableArrows.mk₀ F))) : β = 𝟙 F := by
  have : (discreteKanComplex.{u} ⋙ InfinityCat.componentsFunctor).Faithful :=
    Functor.Faithful.of_iso InfinityCat.componentsConstantIso.symm
  exact eq_id_of_app_eq_σ (discretePresheaves_components C) β h

variable (k A M) in
/-- The animated algebra of an ordinary pair is the discrete functor of the points of its pairs
with zero module. -/
theorem toAlgebra_ofModule :
    (animatedAlgebras.ι k).app (op ⦋0⦌) ((animatedModules.toAlgebra k).app (op ⦋0⦌)
        (animatedModules.ofModule (k := k) A M)) =
      (discretePresheaves (PolynomialAlgebraCat k)).app (op ⦋0⦌)
        (ComposableArrows.mk₀ ((zeroModule k).op ⋙ points A M)) := by
  have h₁ := ConcreteCategory.congr_hom
    (NatTrans.congr_app (Cotangent.toAlgebra_ι (k := k)) (op ⦋0⦌))
    (animatedModules.ofModule (k := k) A M)
  have h₂ := ConcreteCategory.congr_hom
    (NatTrans.congr_app (discretePresheaves_pre (zeroModule k)) (op ⦋0⦌))
    (ComposableArrows.mk₀ (points A M))
  refine h₁.trans ((congrArg ((pre (opIndexMap (zeroModule k))).app _ |>.app (op ⦋0⦌))
    (discretePresheaves_vertex (PolynomialModuleCat k) (points A M)).symm).trans (h₂.trans ?_))
  exact congrArg ((discretePresheaves (PolynomialAlgebraCat k)).app (op ⦋0⦌))
    (ComposableArrows.ext₀ rfl)

/-- An ordinary endomorphism `(f, g)` of a pair `(A, M)` is a map of modules over `A` exactly when
`f` is the identity of `A`. -/
theorem exists_modulesOver_eq_iff (f : A →ₐ[k] A) (g : M →+ M)
    (hg : ∀ a m, g (a • m) = f a • g m) :
    (∃ e : (modulesOver ((animatedModules.toAlgebra k).app _
        (animatedModules.ofModule A M))) _⦋1⦌, e.1 = (semilinearEdge f g hg).edge) ↔
      f = AlgHom.id k A := by
  let B := (animatedModules.toAlgebra k).app (op ⦋0⦌) (animatedModules.ofModule (k := k) A M)
  let F : (PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u := (zeroModule k).op ⋙ points A M
  let β : F ⟶ F := Functor.whiskerLeft (zeroModule k).op (mapPoints (k := k) f g hg)
  have hβ : β = 𝟙 F ↔ f = AlgHom.id k A := by
    refine ⟨fun h => AlgHom.ext fun a => ?_, fun h => NatTrans.ext (funext fun R => ?_)⟩
    · let x : ((⟨1⟩ : PolynomialAlgebraCat k).Ring →ₐ[k] A) × (Fin 0 → M) :=
        (MvPolynomial.aeval fun _ => a, fun j => j.elim0)
      have hx := ConcreteCategory.congr_hom
        (NatTrans.congr_app h (op (⟨1⟩ : PolynomialAlgebraCat k))) x
      have h' : f (MvPolynomial.aeval (fun _ : Fin 1 => a) (MvPolynomial.X (0 : Fin 1) :
          MvPolynomial (Fin 1) k)) = MvPolynomial.aeval (fun _ : Fin 1 => a) (MvPolynomial.X
            (0 : Fin 1) : MvPolynomial (Fin 1) k) :=
        DFunLike.congr_fun (congrArg Prod.fst hx) (MvPolynomial.X (0 : Fin 1))
      simpa using h'
    · apply ConcreteCategory.hom_ext
      intro (x : (R.unop.Ring →ₐ[k] A) × (Fin 0 → M))
      subst h
      exact Prod.ext (AlgHom.id_comp x.1) (funext fun j => j.elim0)
  have h₁ : (∃ e : (modulesOver B) _⦋1⦌, e.1 = (semilinearEdge f g hg).edge) ↔
      (animatedModules.toAlgebra k).app _ (semilinearEdge f g hg).edge =
        (animatedAlgebras k).σ 0 B := by
    rw [← edge_mem_fibre_iff]
    exact ⟨fun ⟨e, he⟩ => he ▸ e.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩
  have h₂ : (animatedAlgebras.ι k).app _ ((animatedAlgebras k).σ 0 B) =
      ((ihom (opIndex (PolynomialAlgebraCat k))).obj SSet.infinityCategoryOfSpaces.{u}).σ 0
        ((discretePresheaves (PolynomialAlgebraCat k)).app (op ⦋0⦌) (ComposableArrows.mk₀ F)) :=
    (SSet.σ_naturality_apply _ _ _).trans (congrArg _ (toAlgebra_ofModule k A M))
  rw [h₁, ← hβ]
  refine ⟨fun h => eq_id_of_discretePresheaves_eq β ?_, fun h => Subtype.ext ?_⟩
  · exact (toAlgebra_semilinearEdge f g hg).symm.trans ((congrArg _ h).trans h₂)
  · refine (toAlgebra_semilinearEdge f g hg).trans (Eq.trans ?_ h₂.symm)
    change (discretePresheaves (PolynomialAlgebraCat k)).app (op ⦋1⦌) (ComposableArrows.mk₁ β) = _
    rw [h, ← nerve.σ₀_mk₀_eq]
    exact SSet.σ_naturality_apply _ _ _

variable (k) in
/-- The modules over an algebra are not the full part on the pairs over it: the pair of `k × k` and
the zero module has a map to itself over the exchange of the two factors. -/
theorem exists_edge_forall_modulesOver_ne [Nontrivial k] :
    ∃ (B : (animatedAlgebras k) _⦋0⦌) (M : (modulesOver B) _⦋0⦌) (e : SSet.Edge M.1 M.1),
      ∀ e' : (modulesOver B) _⦋1⦌, e'.1 ≠ e.edge := by
  let f : k × k →ₐ[k] k × k := (AlgHom.snd k k k).prod (AlgHom.fst k k k)
  let e := semilinearEdge f (0 : PUnit.{u + 1} →+ PUnit.{u + 1}) fun _ _ => rfl
  refine ⟨_, ⟨_, (InfinityCat.vertex_mem_fibre_iff _ _ _).2 rfl⟩, e, fun e' he' => ?_⟩
  have h := (exists_modulesOver_eq_iff f _ _).1 ⟨e', he'⟩
  exact one_ne_zero (congrArg Prod.snd (DFunLike.congr_fun h ((1, 0) : k × k)))

/-- An invertible edge between vertices of a full part is one of the full part. -/
theorem exists_invStruct_fullSubcomplex {X : SSet.{u}} [SSet.Quasicategory X] {P : Set (X _⦋0⦌)}
    {x y : (InfinityCat.fullSubcomplex X P : SSet.{u}) _⦋0⦌} {a b : X _⦋0⦌} (e : SSet.Edge a b)
    (ha : a = x.1) (hb : b = y.1) (I : e.InvStruct) :
    ∃ e' : SSet.Edge x y, Nonempty e'.InvStruct := by
  subst ha hb
  have hmem := InfinityCat.mem_fullSubcomplex_of_edge e
    ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 x.2)
    ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 y.2)
  refine ⟨SSet.Edge.mk ⟨e.edge, hmem⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq),
    InfinityCat.IsInvertibleEdge.nonempty_invStruct ?_⟩
  exact InfinityCat.isInvertibleEdge_of_edge_eq (f := SSet.Edge.mk'
      (X := (InfinityCat.fullSubcomplex X P : SSet.{u})) ⟨e.edge, hmem⟩) rfl
    (InfinityCat.isInvertibleEdge_fullSubcomplex ⟨e.edge, hmem⟩
      (InfinityCat.isInvertibleEdge_of_edge_eq (f := e) rfl
        (InfinityCat.isInvertibleEdge_of_invStruct I)))

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

variable (k A M) in
/-- The animated algebra of an ordinary pair is equivalent to that of its algebra. -/
theorem exists_edge_toAlgebra_ofModule :
    ∃ e : SSet.Edge ((animatedModules.toAlgebra k).app (op ⦋0⦌)
      (animatedModules.ofModule (k := k) A M)) (animatedAlgebras.ofAlgebra (k := k) A),
      Nonempty e.InvStruct := by
  obtain ⟨I⟩ := nerve.nonempty_invStruct_edgeMk
    (zeroModulePointsIso (k := k) (A := A) (M := M)).hom
  exact exists_invStruct_fullSubcomplex _ (toAlgebra_ofModule k A M).symm
    (discretePresheaves_vertex (PolynomialAlgebraCat k) _)
    (I.map (discretePresheaves (PolynomialAlgebraCat k)))

variable (k A M) in
/-- Every ordinary module over an ordinary algebra is, up to equivalence, a module over its
animated algebra. -/
theorem exists_modulesOver_ofAlgebra :
    ∃ (N : (modulesOver (animatedAlgebras.ofAlgebra (k := k) A)) _⦋0⦌)
      (e : SSet.Edge (animatedModules.ofModule (k := k) A M) N.1), Nonempty e.InvStruct := by
  obtain ⟨e, he⟩ := exists_edge_toAlgebra_ofModule k A M
  obtain ⟨N, e', he', h⟩ := (isIsofibration_toAlgebra k).2.2.2 _ _ e he
  refine ⟨⟨N, (InfinityCat.vertex_mem_fibre_iff _ _ _).2 ?_⟩, e', he'⟩
  exact (congrArg ((animatedModules.toAlgebra k).app _) e'.tgt_eq).symm.trans
    ((SSet.δ_naturality_apply _ _ _).trans ((congrArg ((animatedAlgebras k).δ 0) h).trans e.tgt_eq))

end DerivedGeometry

end
