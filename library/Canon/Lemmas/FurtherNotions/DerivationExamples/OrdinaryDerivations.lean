/-
Derivations of maps of ordinary algebras into ordinary modules.
-/
import Canon.Lemmas.DerivedGeometry.Cotangent.Components.ShapeMaps
import Canon.Lemmas.DerivedGeometry.Cotangent.DerivationSections
import Canon.Lemmas.DerivedGeometry.Cotangent.SquareZeroPoints
import Canon.Lemmas.FurtherNotions.DerivationExamples.DiscreteSimplices
import Canon.Lemmas.FurtherNotions.DerivationExamples.ShapeOutline

/-!
# Derivations of ordinary algebras are derivations of animated algebras

For a map `A ⟶ B` of ordinary commutative algebras and a `B`-module `M` the derivations of the
map of animated algebras with pair `(B, M)` are exactly the `A`-derivations of `B` in `M`.

## Main results

* `DerivedGeometry.bijective_derivationVertex`: the bijection.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  InfinityCat InfinityCat.FunctorNerve

noncomputable section

namespace DerivedGeometry

open DerivationShape derivations

instance mono_discretePresheaves (C : Type) [Category.{u} C] : Mono (discretePresheaves.{u} C) := by
  have : IsIso (ofFunctorNerve.{u} Cᵒᵖ (Type u)) :=
    ⟨toFunctorNerve Cᵒᵖ (Type u), ofFunctorNerve_toFunctorNerve, toFunctorNerve_ofFunctorNerve⟩
  have : (ihom (opIndex C)).PreservesMonomorphisms :=
    Functor.preservesMonomorphisms_of_adjunction (ihom.adjunction _)
  exact mono_comp _ _

section shape

/-- An arrow between two vertices of a triangle of the shape is an edge of the triangle. -/
theorem arrow_mem_range {v : Fin 3 → DerivationShape} (hv : Monotone v) {x y : DerivationShape}
    (h : x ≤ y) (hxy : ∃ i j : Fin 3, i ≤ j ∧ v i = x ∧ v j = y) :
    ComposableArrows.mk₁ (arrow.{u} h) ∈
      (SSet.Subcomplex.range (triangle.{u + 1} v hv)).obj (op ⦋1⦌) := by
  obtain ⟨i, j, hij, rfl, rfl⟩ := hxy
  exact ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.mkHom ⟨![i, j],
      Fin.monotone_iff_le_succ.2 fun l => by fin_cases l; exact hij⟩),
    ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)⟩

/-- The arrows of the shape but the two to the extension that involve the derivation are edges of
the outline. -/
theorem arrow_mem_outline {x y : DerivationShape} (h : x ≤ y)
    (hy : y = extension → x = overBase false ∨ x = extension) :
    ComposableArrows.mk₁ (arrow.{u} h) ∈ outline.{u + 1}.obj (op ⦋1⦌) := by
  rcases x with _ | ⟨_ | _⟩ | _ | _ <;> rcases y with _ | ⟨_ | _⟩ | _ | _ <;>
    first
      | exact absurd h (by decide)
      | exact absurd (hy rfl) (by decide)
      | exact Or.inl (Or.inl (arrow_mem_range _ h (by decide)))
      | exact Or.inl (Or.inr (arrow_mem_range _ h (by decide)))
      | exact Or.inr (arrow_mem_range _ h (by decide))

variable {k : Type u} [CommRing k]

/-- On the outline the diagram of a derivation depends on the map and the module alone. -/
theorem outline_comp_diagram {d d' : (derivations k : SSet.{u + 1}) _⦋0⦌}
    (h : (derivations.toMap k).app _ d = (derivations.toMap k).app _ d')
    (h' : (derivations.toPair k).app _ d = (derivations.toPair k).app _ d') :
    outline.ι ≫ SSet.homOfVertex ((derivationData.diagram k).app _ d.1) =
      outline.ι ≫ SSet.homOfVertex ((derivationData.diagram k).app _ d'.1) := by
  have hm : (derivationData.map k).app _ d.1 = (derivationData.map k).app _ d'.1 :=
    congrArg (((ihom (Δ[1] : SSet.{u + 1})).map (animatedAlgebras.ι k)).app (op ⦋0⦌)) h
  have key {t : (Δ[2] : SSet.{u + 1}) ⟶ nerve (ULift.{u + 1} DerivationShape)}
      {s : (Δ[2] : SSet.{u + 1}) ⟶ (outline : SSet.{u + 1})} (hs : s ≫ outline.ι = t)
      (e : ((pre t).app (algebraPresheaves k)).app (op ⦋0⦌) ((derivationData.diagram k).app _ d.1) =
        ((pre t).app (algebraPresheaves k)).app (op ⦋0⦌) ((derivationData.diagram k).app _ d'.1)) :
      s ≫ outline.ι ≫ SSet.homOfVertex ((derivationData.diagram k).app _ d.1) =
        s ≫ outline.ι ≫ SSet.homOfVertex ((derivationData.diagram k).app _ d'.1) := by
    rw [← Category.assoc, ← Category.assoc, hs, ← SSet.homOfVertex_pre_app_vertex,
      ← SSet.homOfVertex_pre_app_vertex, e]
  have hσ := congrArg
    (((pre (SSet.stdSimplex.σ (1 : Fin 2))).app (algebraPresheaves k)).app (op ⦋0⦌)) hm
  refine outline_hom_ext (key (t := sourceTriangle) rfl ?_) (key (t := algebraTriangle) rfl ?_)
    (key (t := extensionTriangle) rfl ?_)
  · exact d.2.2.1.trans (hσ.trans d'.2.2.1.symm)
  · exact d.2.2.2.1.trans (hσ.trans d'.2.2.2.1.symm)
  · exact d.2.2.2.2.trans ((congrArg ((squareZeroTriangle k).app _) h').trans d'.2.2.2.2.symm)

variable {A B M : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B]
  [IsScalarTower k A B] [AddCommGroup M] [Module B M] [Module A M]

variable (k) in
/-- The map of algebras of a derivation of ordinary algebras does not depend on it. -/
theorem discreteDerivationMap_eq_zero (D : Derivation A B M) :
    discreteDerivationMap k D = discreteDerivationMap k (0 : Derivation A B M) := by
  refine congrArg SSet.diagramVertex ?_
  rw [← cancel_mono (SSet.Subcomplex.ι _), SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι,
    shapeDiagram, shapeDiagram, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) (SSet.yonedaEquiv.injective ?_)
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

open PolynomialModuleCat in
/-- A section of the projection of the square-zero extension that agrees with the zero section on
`A` is given by an `A`-derivation. -/
theorem exists_derivationMap_eq [IsScalarTower A B M]
    (δ : ((zeroModule k).op ⋙ points B M : (PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) ⟶
      (differentials k).op ⋙ points B M)
    (h : δ ≫ projection k B M = 𝟙 _)
    (h' : structureMap k A B M ≫ δ = structureMap k A B M ≫ zeroSection k B M) :
    ∃ D : Derivation A B M, derivationMap D = δ := by
  let : Module k M := Module.compHom M (algebraMap k B)
  let : Module Bᵐᵒᵖ M := Module.compHom M ((RingHom.id B).fromOpposite fun x y => mul_comm _ _)
  have : IsCentralScalar B M := ⟨fun _ _ => rfl⟩
  have : IsScalarTower k B M := .of_algebraMap_smul fun _ _ => rfl
  obtain ⟨s, hs⟩ := PolynomialAlgebraCat.exists_map_points
    (zeroModulePointsIso.inv ≫ δ ≫ differentialsPointsIso.hom)
  let e (R : PolynomialAlgebraCat k) (φ : R.Ring →ₐ[k] B) : (R.Ring →ₐ[k] B) × (Fin 0 → M) :=
    (φ, fun i => i.elim0)
  let y (R : PolynomialAlgebraCat k) (φ : R.Ring →ₐ[k] B) :
      (R.Ring →ₐ[k] B) × (Fin R.arity → M) := δ.app (op R) (e R φ)
  have hy (R : PolynomialAlgebraCat k) (φ : R.Ring →ₐ[k] B) : (y R φ).1 = φ := by
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app h (op R)) (e R φ)
    have h₂ : (y R φ).1.comp (AlgHom.id k R.Ring) = φ := congrArg Prod.fst h₁
    rwa [AlgHom.comp_id] at h₂
  have hs' (R : PolynomialAlgebraCat k) (φ : R.Ring →ₐ[k] B) :
      squareZeroPoint (y R φ).1 (y R φ).2 = s.comp φ := hs R φ
  have hi (R : PolynomialAlgebraCat k) (φ : R.Ring →ₐ[k] B) (i : Fin R.arity) :
      s (φ (MvPolynomial.X i : MvPolynomial (Fin R.arity) k)) =
        TrivSqZeroExt.inl (φ (MvPolynomial.X i : MvPolynomial (Fin R.arity) k)) +
          TrivSqZeroExt.inr ((y R φ).2 i) := by
    refine (DFunLike.congr_fun (hs' R φ)
      (MvPolynomial.X i : MvPolynomial (Fin R.arity) k)).symm.trans ?_
    rw [squareZeroPoint, MvPolynomial.aeval_X, hy]
  have hsnd (R : PolynomialAlgebraCat k) (φ : R.Ring →ₐ[k] B) (i : Fin R.arity) :
      (s (φ (MvPolynomial.X i : MvPolynomial (Fin R.arity) k))).snd = (y R φ).2 i := by
    rw [hi]
    simp
  let one (b : B) : (⟨1⟩ : PolynomialAlgebraCat k).Ring →ₐ[k] B := MvPolynomial.aeval fun _ => b
  have hone (b : B) : s b = TrivSqZeroExt.inl b +
      TrivSqZeroExt.inr ((y ⟨1⟩ (one b)).2 (0 : Fin 1)) := by
    have h₁ := hi ⟨1⟩ (one b) (0 : Fin 1)
    rwa [show one b (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k) = b from
      MvPolynomial.aeval_X _ _] at h₁
  have hfst (b : B) : (s b).fst = b := by simp [hone]
  have hA (a : A) : (s (algebraMap A B a)).snd = 0 := by
    let φ : (⟨1⟩ : PolynomialAlgebraCat k).Ring →ₐ[k] A := MvPolynomial.aeval fun _ => a
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app h' (op ⟨1⟩)) φ
    have h₂ : (y ⟨1⟩ ((IsScalarTower.toAlgHom k A B).comp φ)).2 (0 : Fin 1) = 0 :=
      congrFun (congrArg Prod.snd h₁) (0 : Fin 1)
    have h₃ : (IsScalarTower.toAlgHom k A B).comp φ = one (algebraMap A B a) :=
      MvPolynomial.algHom_ext fun i => by simp [φ, one]
    rw [h₃] at h₂
    simp [hone, h₂]
  let D : Derivation A B M :=
    { toFun := fun b => (s b).snd
      map_add' := fun x y => by simp
      map_smul' := fun a x => by
        rw [Algebra.smul_def, map_mul, TrivSqZeroExt.snd_mul, hA, hfst]
        simp
      map_one_eq_zero' := by simp
      leibniz' := fun x y => by simp [TrivSqZeroExt.snd_mul, hfst] }
  refine ⟨D, NatTrans.ext (funext fun R => ?_)⟩
  apply ConcreteCategory.hom_ext
  intro (x : (R.unop.Ring →ₐ[k] B) × (Fin 0 → M))
  obtain ⟨φ, m⟩ := x
  obtain rfl : m = fun i => i.elim0 := funext fun i => i.elim0
  refine Prod.ext (hy R.unop φ).symm (funext fun i => ?_)
  exact hsnd R.unop φ i

/-- The arrows of the diagram of a derivation of ordinary algebras. -/
theorem shapeNerve_arrow (D : Derivation A B M) {x y : DerivationShape} (h : x ≤ y) :
    (shapeNerve (k := k) D).app (op ⦋1⦌) (ComposableArrows.mk₁ (arrow h)) =
      ComposableArrows.mk₁ (shapeMap D x y h) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

variable (k) in
/-- A derivation of ordinary algebras, as a derivation of their map of animated algebras. -/
def derivationVertex (D : Derivation A B M) :
    (derivationsOf (discreteDerivationMap k (0 : Derivation A B M))) _⦋0⦌ :=
  ⟨discreteDerivation k D, (InfinityCat.vertex_mem_fibre_iff _ _ _).2
    (discreteDerivationMap_eq_zero k D)⟩

/-- Its pair is that of the ordinary algebra and module. -/
theorem pair_derivationVertex (D : Derivation A B M) :
    derivationsOf.pair (derivationVertex k D) = animatedModules.ofModule B M :=
  rfl

/-- Every derivation of a map of ordinary algebras into an ordinary module is ordinary. -/
theorem exists_derivationVertex_eq [IsScalarTower A B M]
    (d : (derivationsOf (discreteDerivationMap k (0 : Derivation A B M))) _⦋0⦌)
    (hd : derivationsOf.pair d = animatedModules.ofModule B M) :
    ∃ D : Derivation A B M, derivationVertex k D = d := by
  let G := SSet.homOfVertex ((derivationData.diagram k).app _ d.1.1)
  have hmap : (derivations.toMap k).app _ d.1 = discreteDerivationMap k (0 : Derivation A B M) :=
    (InfinityCat.vertex_mem_fibre_iff _ _ _).1 d.2
  have hG : outline.ι ≫ G = outline.ι ≫ shapeDiagram (k := k) (0 : Derivation A B M) :=
    (outline_comp_diagram (d' := discreteDerivation k (0 : Derivation A B M)) hmap hd).trans
      (congrArg (outline.ι ≫ ·) (SSet.homOfVertex_diagramVertex_eq _))
  have hv (x : (nerve (ULift.{u + 1} DerivationShape) : SSet.{u + 1}) _⦋0⦌) :
      x ∈ outline.{u + 1}.obj (op ⦋0⦌) := by
    have h₁ : (nerve (ULift.{u + 1} DerivationShape) : SSet.{u + 1}).map
        (SimplexCategory.δ (0 : Fin 2)).op (ComposableArrows.mk₁ (arrow (le_refl (x.obj 0).down))) ∈
          outline.{u + 1}.obj (op ⦋0⦌) :=
      outline.{u + 1}.map _ (arrow_mem_outline (le_refl (x.obj 0).down) fun h => Or.inr h)
    rwa [show (nerve (ULift.{u + 1} DerivationShape) : SSet.{u + 1}).map
      (SimplexCategory.δ (0 : Fin 2)).op (ComposableArrows.mk₁ (arrow (le_refl (x.obj 0).down))) = x
      from ComposableArrows.ext₀ rfl] at h₁
  have hG₀ (x : (nerve (ULift.{u + 1} DerivationShape) : SSet.{u + 1}) _⦋0⦌) :
      G.app (op ⦋0⦌) x = (discretePresheaves (PolynomialAlgebraCat k)).app (op ⦋0⦌)
        ((shapeNerve (k := k) (0 : Derivation A B M)).app (op ⦋0⦌) x) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hG (op ⦋0⦌)) ⟨x, hv x⟩
  obtain ⟨H, hH⟩ := exists_comp_discretePresheaves G fun x =>
    ⟨((shapeNerve (k := k) (0 : Derivation A B M)).app (op ⦋0⦌) x).obj 0, (hG₀ x).trans
      (congrArg ((discretePresheaves (PolynomialAlgebraCat k)).app (op ⦋0⦌))
        (ComposableArrows.ext₀ rfl))⟩
  have hH' : outline.ι ≫ H = outline.ι ≫ shapeNerve (k := k) (0 : Derivation A B M) := by
    rw [← cancel_mono (discretePresheaves (PolynomialAlgebraCat k)), Category.assoc, hH, hG]
    rfl
  have hout {x y : DerivationShape} (h : x ≤ y)
      (hy : y = extension → x = overBase false ∨ x = extension) :
      H.app (op ⦋1⦌) (ComposableArrows.mk₁ (arrow h)) =
        ComposableArrows.mk₁ (shapeMap (0 : Derivation A B M) x y h) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hH' (op ⦋1⦌)) ⟨_, arrow_mem_outline h hy⟩).trans
      (shapeNerve_arrow _ h)
  have hbe : overBase true ≤ extension := Or.inr Nat.one_lt_two
  let c : ComposableArrows ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) 1 :=
    H.app (op ⦋1⦌) (ComposableArrows.mk₁ (arrow hbe))
  have hend (i : Fin 2) (x : (nerve (ULift.{u + 1} DerivationShape) : SSet.{u + 1}) _⦋0⦌)
      (hx : (nerve (ULift.{u + 1} DerivationShape) : SSet.{u + 1}).map (SimplexCategory.δ i).op
        (ComposableArrows.mk₁ (arrow hbe)) = x) :
      (nerve ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u)).map (SimplexCategory.δ i).op c =
        (shapeNerve (k := k) (0 : Derivation A B M)).app (op ⦋0⦌) x := by
    rw [← hx]
    exact (NatTrans.naturality_apply H (SimplexCategory.δ i).op _).symm.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hH' (op ⦋0⦌)) ⟨_, hv _⟩)
  have hleft : shapeObj (k := k) A B M (overBase true) = c.left :=
    (congrArg (fun F : ComposableArrows ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) 0 => F.obj 0)
      (hend 1 (ComposableArrows.mk₀ (ULift.up (overBase true))) (ComposableArrows.ext₀ rfl))).symm
  have hright : c.right = shapeObj (k := k) A B M extension :=
    congrArg (fun F : ComposableArrows ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) 0 => F.obj 0)
      (hend 0 (ComposableArrows.mk₀ (ULift.up extension)) (ComposableArrows.ext₀ rfl))
  let δ : shapeObj (k := k) A B M (overBase true) ⟶ shapeObj A B M extension :=
    eqToHom hleft ≫ c.hom ≫ eqToHom hright
  have hδ : H.app (op ⦋1⦌) (ComposableArrows.mk₁ (arrow hbe)) = ComposableArrows.mk₁ δ :=
    (mk₁_conj c hleft hright).symm
  have hbet : extension ≤ target := Or.inr (by decide)
  have hab (i : Bool) : base ≤ overBase i := Or.inr (by cases i <;> decide)
  have hproj : δ ≫ projection k B M = 𝟙 _ :=
    mk₁_injective ((app_mk₁_comp H hδ (hout hbet (by decide))).symm.trans
      (hout (hbe.trans hbet) (by decide)))
  have hs (i : Bool) : H.app (op ⦋1⦌) (ComposableArrows.mk₁ (arrow (hab i))) =
      ComposableArrows.mk₁ (structureMap k A B M) :=
    hout (hab i) (by simp)
  have hz : H.app (op ⦋1⦌) (ComposableArrows.mk₁ (arrow (x := overBase false) (y := extension)
      (Or.inr Nat.one_lt_two))) = ComposableArrows.mk₁ (zeroSection k B M) :=
    hout _ (by simp)
  have hae : H.app (op ⦋1⦌) (ComposableArrows.mk₁ (arrow ((hab true).trans hbe))) =
      ComposableArrows.mk₁ (structureMap k A B M ≫ δ) :=
    app_mk₁_comp H (hs true) hδ
  have hae' : H.app (op ⦋1⦌) (ComposableArrows.mk₁ (arrow ((hab true).trans hbe))) =
      ComposableArrows.mk₁ (structureMap k A B M ≫ zeroSection k B M) :=
    app_mk₁_comp H (hs false) hz
  have hstr : structureMap k A B M ≫ δ = structureMap k A B M ≫ zeroSection k B M :=
    mk₁_injective (hae.symm.trans hae')
  obtain ⟨D, hD⟩ := exists_derivationMap_eq δ hproj hstr
  have hHD : H = shapeNerve (k := k) D := by
    refine InfinityCat.hom_ext_of_app_one fun e => ?_
    obtain ⟨x, y, h, rfl⟩ : ∃ (x y : DerivationShape) (h : x ≤ y),
        ComposableArrows.mk₁ (arrow h) = e :=
      ⟨(ComposableArrows.left e).down, (ComposableArrows.right e).down,
        leOfHom (X := ULift.{u + 1} DerivationShape) (ComposableArrows.hom e),
        ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)⟩
    rw [shapeNerve_arrow]
    rcases x with _ | ⟨_ | _⟩ | _ | _ <;> rcases y with _ | ⟨_ | _⟩ | _ | _ <;>
      first
        | exact absurd h (by decide)
        | exact hout h (by decide)
        | exact hδ.trans (congrArg ComposableArrows.mk₁ hD.symm)
        | exact hae.trans
            (congrArg (fun q => ComposableArrows.mk₁ (structureMap k A B M ≫ q)) hD.symm)
  refine ⟨D, Subtype.ext (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_)))⟩
  · exact (discreteDerivationMap_eq_zero k D).trans hmap.symm
  · exact hd.symm
  · refine Eq.trans (congrArg SSet.diagramVertex ?_) (SSet.diagramVertex_homOfVertex_eq _)
    exact (congrArg (· ≫ _) hHD).symm.trans hH

/-- A derivation of ordinary algebras is determined by the one of animated algebras. -/
theorem derivationVertex_injective :
    Function.Injective (derivationVertex k : Derivation A B M → _) := by
  intro D D' h
  have h₁ : SSet.diagramVertex (shapeDiagram (k := k) D) = SSet.diagramVertex (shapeDiagram D') :=
    congrArg (fun d : (derivationsOf (discreteDerivationMap k (0 : Derivation A B M))) _⦋0⦌ =>
      (derivationData.diagram k).app (op ⦋0⦌) d.1.1) h
  have h₂ : shapeDiagram (k := k) D = shapeDiagram D' :=
    (SSet.homOfVertex_diagramVertex_eq _).symm.trans
      ((congrArg SSet.homOfVertex h₁).trans (SSet.homOfVertex_diagramVertex_eq _))
  have h₃ : shapeNerve (k := k) D = shapeNerve D' :=
    (cancel_mono (discretePresheaves (PolynomialAlgebraCat k))).1 h₂
  have hbe : overBase true ≤ extension := Or.inr Nat.one_lt_two
  have h₄ : derivationMap (k := k) D = derivationMap D' :=
    mk₁_injective ((shapeNerve_arrow D hbe).symm.trans
      ((congrArg (fun H : (nerve (ULift.{u + 1} DerivationShape) : SSet.{u + 1}) ⟶
        nerve ((PolynomialAlgebraCat k)ᵒᵖ ⥤ Type u) => H.app (op ⦋1⦌)
          (ComposableArrows.mk₁ (arrow hbe))) h₃).trans (shapeNerve_arrow D' hbe)))
  refine Derivation.ext fun b => ?_
  let φ : (⟨1⟩ : PolynomialAlgebraCat k).Ring →ₐ[k] B := MvPolynomial.aeval fun _ => b
  let x : ((⟨1⟩ : PolynomialAlgebraCat k).Ring →ₐ[k] B) × (Fin 0 → M) := (φ, fun i => i.elim0)
  have h₅ := ConcreteCategory.congr_hom (NatTrans.congr_app h₄ (op ⟨1⟩)) x
  have h₆ : D (φ (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k)) =
      D' (φ (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k)) :=
    congrFun (congrArg Prod.snd h₅) (0 : Fin 1)
  rwa [show φ (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) k) = b from
    MvPolynomial.aeval_X _ _] at h₆

variable (k A B M) in
/-- The derivations of the map of animated algebras of `A ⟶ B` into the ordinary module `M` are the
`A`-derivations of `B` in `M`. -/
theorem bijective_derivationVertex [IsScalarTower A B M] :
    Function.Bijective fun D : Derivation A B M =>
      (⟨derivationVertex k D, pair_derivationVertex D⟩ :
        {d : (derivationsOf (discreteDerivationMap k (0 : Derivation A B M))) _⦋0⦌ //
          derivationsOf.pair d = animatedModules.ofModule B M}) :=
  ⟨fun _ _ h => derivationVertex_injective (congrArg Subtype.val h), fun ⟨d, hd⟩ =>
    (exists_derivationVertex_eq d hd).imp fun _ h => Subtype.ext h⟩

end shape

end DerivedGeometry

end
