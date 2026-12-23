import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.ChartTwists

/-!
# Deformations in charts under restriction to a smaller curve

Let `jU : U' ⟶ U` be a map of curves over which `φ : S →ₐ[k] S'` is a map of charts, and `L` a
functor isomorphic over algebras to the inverse images along `jU`, taking `A` to `A'`.  The
deformations of `A` go to those of `A'` with their rows carried by the map of the torsors, times
the ratio of the vector fields, and their automorphisms with their rows carried by that map.

## Main definitions

* `LanglandsSpectral.Internal.pushedDeformation`: a deformation along `L`.
* `LanglandsSpectral.Internal.appAlgHom`: the algebras along the isomorphism to `L`.

## Main results

* `LanglandsSpectral.Internal.IsRowDeformation.restrict`
* `LanglandsSpectral.Internal.IsRowTwist.restrict`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor (AffineRestriction)
open ClassicalLanglands
open ClassicalLanglands.LocalSystemPoint (restrict restrictObj restrictMap restrictBunHom_hom
  toAlgebra)
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open scoped TensorProduct

attribute [local instance] HopfAlgebra.AffineTorsor.rowsModule DerivedGeometry.rightModule
  DerivedGeometry.isCentralScalar_rightModule DerivedGeometry.squareZeroAlgebra

set_option linter.unusedSectionVars false -- slow on modules of rows

namespace LanglandsSpectral.Internal

/-- Two renamings of algebras compose to one. -/
theorem eqToHom_hom_apply_eqToHom {k : Type u} [CommRing k] {R R' R'' : CommAlgCat.{u} k}
    (h : R = R') (h' : R' = R'') (a : R) :
    (eqToHom h').hom ((eqToHom h).hom a) = (eqToHom (h.trans h')).hom a := by
  subst h h'
  rfl

/-- Maps of tensor products of algebras compose. -/
theorem tensorMap_apply_eq {k R R' R'' T T' T'' : Type u} [CommRing k] [CommRing R]
    [Algebra k R] [CommRing R'] [Algebra k R'] [CommRing R''] [Algebra k R''] [CommRing T]
    [Algebra k T] [CommRing T'] [Algebra k T'] [CommRing T''] [Algebra k T''] {f : R →ₐ[k] R'}
    {g : R' →ₐ[k] R''} {e : R →ₐ[k] R''} {φ : T →ₐ[k] T'} {ψ : T' →ₐ[k] T''} {χ : T →ₐ[k] T''}
    (h : ∀ a, g (f a) = e a) (h' : ∀ t, ψ (φ t) = χ t) (x : R ⊗[k] T) :
    Algebra.TensorProduct.map e χ x =
      Algebra.TensorProduct.map g ψ (Algebra.TensorProduct.map f φ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r t => simp [h, h']

/-- The affine map of a composite carries the points as the composite of their maps. -/
theorem algHomEquivSpec_comp_points {k B B' B'' : Type u} [Field k] [CommRing B] [Algebra k B]
    [CommRing B'] [Algebra k B'] [CommRing B''] [Algebra k B'']
    {Y Y' Y'' : Over (Spec (CommRingCat.of k))} {G : B →ₐ[k] B'} {F : B' →ₐ[k] B''}
    {p : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Y} {p' : (Spec (.of B')).asOver (Spec (.of k)) ⟶ Y'}
    {p'' : (Spec (.of B'')).asOver (Spec (.of k)) ⟶ Y''} {a : Y' ⟶ Y} {b : Y'' ⟶ Y'}
    (hG : algHomEquivSpec G ≫ p = p' ≫ a) (hF : algHomEquivSpec F ≫ p' = p'' ≫ b) :
    algHomEquivSpec (F.comp G) ≫ p = p'' ≫ b ≫ a := by
  rw [algHomEquivSpec_comp_assoc, hG, reassoc_of% hF]

/-- Rows of tensors are natural in extensions and charts at once. -/
theorem mapRows_splitRows_square {k H R R' R'' S S' V : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] [CommRing R'']
    [Algebra k R''] [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S'] [AddCommGroup V]
    [Module R V] {ι : R →ₐ[k] R'} {p : R' →ₐ[k] R} {z : V →+ R'} (hz : IsSplitExtension ι p z)
    {ι' : R →ₐ[k] R''} {p' : R'' →ₐ[k] R} {z' : V →+ R''} (hz' : IsSplitExtension ι' p' z')
    {g : R' →ₐ[k] R''} (hg : ∀ v, g (z v) = z' v) {φ : S →ₐ[k] S'}
    {T : AffineTorsor k H (R ⊗[k] S)} {E : AffineTorsor k H (R' ⊗[k] S)}
    {T' : AffineTorsor k H (R ⊗[k] S')} {E' : AffineTorsor k H (R'' ⊗[k] S')}
    {F : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k R) φ) T T'}
    (G : AffineTorsor.Hom (Algebra.TensorProduct.map g φ) E E')
    (c : AffineTorsor.Hom (Algebra.TensorProduct.map ι (AlgHom.id k S)) T E)
    (c' : AffineTorsor.Hom (Algebra.TensorProduct.map ι' (AlgHom.id k S')) T' E')
    (hc : ∀ a, G.toAlgHom (c.toAlgHom a) = c'.toAlgHom (F.toAlgHom a)) {n : ℕ}
    {d : Fin n → Fin n → H} (ρ : T.rows d →ₗ[R] T'.rows d) (hρ : ∀ v, ρ v = F.mapRows v)
    (t : T.rows d ⊗[R] V) :
    G.mapRows (splitRows hz c t) = splitRows hz' c' (ρ.rTensor V t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x v =>
    rw [splitRows_tmul, G.mapRows_smul, LinearMap.rTensor_tmul, splitRows_tmul,
      Algebra.TensorProduct.map_tmul, hg, map_one, hρ]
    exact congrArg (_ • ·) (Subtype.ext (funext fun i ↦ hc _))

/-- Automorphisms of rows that correspond are carried to each other. -/
theorem map_twistRow_of_eq {k H B B' B₁ B₁' : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] [CommRing B₁] [Algebra k B₁]
    [CommRing B₁'] [Algebra k B₁'] [Algebra.FiniteType k H] {n : ℕ} {d : Fin n → Fin n → H}
    {b : Module.Basis (Fin n) k (PointDerivation k H)}
    (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) {π : B' →ₐ[k] B}
    {E : AffineTorsor k H B'} {T : AffineTorsor k H B} {q : AffineTorsor.Hom π E T}
    {π₁ : B₁' →ₐ[k] B₁} {E₁ : AffineTorsor k H B₁'} {T₁ : AffineTorsor k H B₁}
    {q₁ : AffineTorsor.Hom π₁ E₁ T₁} {hI : q.ker ^ 2 = ⊥} {hI₁ : q₁.ker ^ 2 = ⊥}
    {ψ : B' →ₐ[k] B₁'} (φ : AffineTorsor.Hom ψ E E₁)
    {v : E.rows (fun i l ↦ antipode k (d l i))} {hv : q.mapRows v = 0}
    {v₁ : E₁.rows (fun i l ↦ antipode k (d l i))} {hv₁ : q₁.mapRows v₁ = 0}
    (h : φ.mapRows v = v₁) (a : E.A) :
    φ.toAlgHom ((twistRow hb q hI v hv).toAlgHom a) =
      (twistRow hb q₁ hI₁ v₁ hv₁).toAlgHom (φ.toAlgHom a) := by
  subst h
  exact q.map_twistRow hb q₁ hI hI₁ φ hv hv₁ a

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {U U' : Over (Spec (CommRingCat.of k))} [IsSeparated U.hom]
  [SmoothOfRelativeDimension 1 U.hom] [IsSeparated U'.hom] [SmoothOfRelativeDimension 1 U'.hom]
  {jU : U' ⟶ U} {S S' : Type u} [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S']
  {j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ U} {j' : (Spec (.of S')).asOver (Spec (.of k)) ⟶ U'}
  {φ : S →ₐ[k] S'}

/-- A restriction to a chart of a smaller curve gives a map of the torsors. -/
theorem exists_restrictChartHom (w : algHomEquivSpec φ ≫ j = j' ≫ jU)
    {B : LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))}
    (E : AffineRestriction B.toBunPoint.torsor (prodChart j B.toBunPoint.algebra))
    (E' : AffineRestriction (restrictObj jU B).toBunPoint.torsor
      (prodChart j' B.toBunPoint.algebra)) :
    ∃ G : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k B.toBunPoint.algebra) φ)
        E.torsor E'.torsor,
      algHomEquivSpec G.toAlgHom ≫ E.point = E'.point ≫ (restrictMap jU B).hom := by
  refine E.exists_hom E' (restrictMap jU B) ?_
  refine (algHomEquivSpec_map_prodChart (AlgHom.id k _) (g := φ) w).trans ?_
  exact show _ = prodChart j' _ ≫
    jU ▷ (Spec (.of B.toBunPoint.algebra)).asOver (Spec (.of k)) by
      apply CartesianMonoidalCategory.hom_ext <;> simp

omit [IsSeparated U'.hom] in
/-- An endomorphism over the identity is one of the torsor in a chart. -/
theorem exists_endomorphismHom {B : LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))}
    {y : SystemDeformation B} {u : y ⟶ y} (hu : u.linear = 𝟙 _)
    (E : AffineRestriction y.obj.toBunPoint.torsor (prodChart j y.obj.toBunPoint.algebra)) :
    ∃ f : AffineTorsor.Hom (AlgHom.id k _) E.torsor E.torsor,
      algHomEquivSpec f.toAlgHom ≫ E.point = E.point ≫ u.map.toBunHom.torsor.hom := by
  obtain ⟨F, hF⟩ := exists_chartHom E E u.map
  have hid : u.map.toBunHom.map = 𝟙 _ := by
    refine (toBunHom_map_eq u).trans ?_
    rw [hu, CategoryTheory.Functor.map_id]
    simp
    rfl
  exact ⟨⟨F.toAlgHom, F.isEquivariant, fun a ↦ (F.map_algebraMap a).trans (by simp [hid])⟩, hF⟩

variable {A : LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))}
  {P' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (U' ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra))}
  {C' : P'.ConnectionAlongFst}
  (L : LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k))) ⥤
    LocalSystemPoint U' ((Spec (.of H)).asOver (Spec (.of k))))
  (hL : L ⋙ toAlgebra U' _ = toAlgebra U _) (hLA : L.obj A = ⟨⟨A.toBunPoint.algebra, P'⟩, C'⟩)
  (θ : restrict U' U jU ((Spec (.of H)).asOver (Spec (.of k))) ≅ L)

/-- A deformation of `A` along the functor, as a deformation of `A'`. -/
abbrev pushedDeformation (x : SystemDeformation A) :
    SystemDeformation (A := (⟨⟨A.toBunPoint.algebra, P'⟩, C'⟩ :
      LocalSystemPoint U' ((Spec (.of H)).asOver (Spec (.of k))))) :=
  (ObjectDeformation.mapFunctor A.toBunPoint.algebra L hL hLA).obj x

/-- The algebras along the isomorphism, on the algebra of the bundle. -/
abbrev appAlgHom (B : LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))) :
    B.toBunPoint.algebra →ₐ[k] (L.obj B).toBunPoint.algebra :=
  (θ.hom.app B).toBunHom.map.hom

/-- The torsors along the isomorphism are natural. -/
theorem torsor_hom_app_naturality {B C : LocalSystemPoint U ((Spec (.of H)).asOver (Spec (.of k)))}
    (m : B ⟶ C) :
    (L.map m).toBunHom.torsor.hom ≫ (θ.hom.app B).toBunHom.torsor.hom ≫ (restrictMap jU B).hom =
      (θ.hom.app C).toBunHom.torsor.hom ≫ (restrictMap jU C).hom ≫ m.toBunHom.torsor.hom := by
  have h := congrArg (fun f : (restrict U' U jU _).obj B ⟶ L.obj C ↦
    f.toBunHom.torsor.hom ≫ (restrictMap jU B).hom) (θ.hom.naturality m)
  refine ((Category.assoc _ _ _).symm.trans h.symm).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (restrictBunHom_hom jU m))

variable {θ} (hθ : ∀ B, ∃ h, (toAlgebra U' _).map (θ.hom.app B) = eqToHom h)
include hθ

/-- The isomorphism at the point is the identity of algebras. -/
theorem map_app_eqToHom :
    (θ.hom.app A ≫ eqToHom hLA).toBunHom.map = 𝟙 A.toBunPoint.algebra := by
  show (toAlgebra U' _).map (θ.hom.app A ≫ eqToHom hLA) = 𝟙 A.toBunPoint.algebra
  obtain ⟨h, hh⟩ := hθ A
  rw [Functor.map_comp, hh, eqToHom_map, eqToHom_trans]
  rfl

variable (x : SystemDeformation A)

/-- The isomorphism keeps the constants of a deformation. -/
theorem app_deformationIncl (a : A.toBunPoint.algebra) :
    (appAlgHom L θ x.obj) (deformationIncl x a) =
      deformationIncl (pushedDeformation L hL hLA x) a := by
  obtain ⟨h, hh⟩ := hθ x.obj
  refine (congrArg (fun f ↦ f.hom (deformationIncl x a)) hh).trans ?_
  exact eqToHom_hom_apply_eqToHom _ h _

/-- The isomorphism keeps the module of a deformation. -/
theorem app_deformationInr (v : x.module) :
    (appAlgHom L θ x.obj) (deformationInr x v) =
      deformationInr (pushedDeformation L hL hLA x) v := by
  obtain ⟨h, hh⟩ := hθ x.obj
  refine (congrArg (fun f ↦ f.hom (deformationInr x v)) hh).trans ?_
  exact eqToHom_hom_apply_eqToHom _ h _

/-- The isomorphism commutes with the retractions of a deformation. -/
theorem deformationRetr_app (a : x.obj.toBunPoint.algebra) :
    deformationRetr (pushedDeformation L hL hLA x)
      ((appAlgHom L θ x.obj) a) = deformationRetr x a := by
  have e : θ.hom.app x.obj ≫ L.map x.hom ≫ eqToHom hLA =
      (restrict U' U jU _).map x.hom ≫ θ.hom.app A ≫ eqToHom hLA := by
    rw [← Category.assoc, ← θ.hom.naturality x.hom, Category.assoc]
  refine (congrArg (fun f : (restrict U' U jU _).obj x.obj ⟶ _ ↦ f.toBunHom.map.hom a) e).trans ?_
  exact congrArg (fun f : A.toBunPoint.algebra ⟶ A.toBunPoint.algebra ↦
    f.hom (deformationRetr x a)) (map_app_eqToHom L hLA hθ)

omit hθ

variable {r : AffineRestriction A.toBunPoint.torsor (prodChart j A.toBunPoint.algebra)}
  {r' : AffineRestriction P' (prodChart j' A.toBunPoint.algebra)}
  {F : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k A.toBunPoint.algebra) φ)
    r.torsor r'.torsor}
  {E : AffineRestriction x.obj.toBunPoint.torsor (prodChart j x.obj.toBunPoint.algebra)}
  {EZ : AffineRestriction (restrictObj jU x.obj).toBunPoint.torsor
    (prodChart j' x.obj.toBunPoint.algebra)}
  {E' : AffineRestriction (L.obj x.obj).toBunPoint.torsor
    (prodChart j' (L.obj x.obj).toBunPoint.algebra)}
  {G : AffineTorsor.Hom (Algebra.TensorProduct.map (AlgHom.id k x.obj.toBunPoint.algebra) φ)
    E.torsor EZ.torsor}
  {f : AffineTorsor.Hom (Algebra.TensorProduct.map (appAlgHom L θ x.obj) (AlgHom.id k S'))
    EZ.torsor E'.torsor}

/-- The maps of the torsors commute with an endomorphism and its image. -/
private theorem restrict_endomorphism_apply
    (hG : algHomEquivSpec G.toAlgHom ≫ E.point = EZ.point ≫ (restrictMap jU x.obj).hom)
    (hf : algHomEquivSpec f.toAlgHom ≫ EZ.point =
      E'.point ≫ (θ.hom.app x.obj).toBunHom.torsor.hom) {m : x.obj ⟶ x.obj}
    {tw : AffineTorsor.Hom (AlgHom.id k _) E.torsor E.torsor}
    (htw : algHomEquivSpec tw.toAlgHom ≫ E.point = E.point ≫ m.toBunHom.torsor.hom)
    {tw' : AffineTorsor.Hom (AlgHom.id k _) E'.torsor E'.torsor}
    (htw' : algHomEquivSpec tw'.toAlgHom ≫ E'.point = E'.point ≫ (L.map m).toBunHom.torsor.hom)
    (a : E.torsor.A) :
    tw'.toAlgHom (f.toAlgHom (G.toAlgHom a)) = f.toAlgHom (G.toAlgHom (tw.toAlgHom a)) := by
  let χ := Algebra.TensorProduct.map (appAlgHom L θ x.obj) φ
  let fG := f.comp G (χ := χ) (tensorMap_apply_eq (fun _ ↦ rfl) fun _ ↦ rfl)
  have hfG := algHomEquivSpec_comp_points hG hf
  have h : tw'.comp fG (χ := χ) (fun _ ↦ rfl) = fG.comp tw (χ := χ) fun _ ↦ rfl :=
    E.hom_ext E' ((algHomEquivSpec_comp_points hfG htw').trans
      ((congrArg (E'.point ≫ ·) ((torsor_hom_app_naturality L θ m).trans
        (Category.assoc _ _ _).symm)).trans (algHomEquivSpec_comp_points htw hfG).symm))
  exact DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom h) a

include hθ

variable
  (hF : algHomEquivSpec F.toAlgHom ≫ r.point = r'.point ≫
    (θ.hom.app A ≫ eqToHom hLA).toBunHom.torsor.hom ≫ (restrictMap jU A).hom)
include hF hθ

/-- The maps of the torsors of a deformation and of its restriction commute. -/
private theorem restrict_comp_apply
    {q : AffineTorsor.Hom (Algebra.TensorProduct.map (deformationRetr x) (AlgHom.id k S))
      E.torsor r.torsor}
    (hq : algHomEquivSpec q.toAlgHom ≫ E.point = r.point ≫ x.hom.toBunHom.torsor.hom)
    (hG : algHomEquivSpec G.toAlgHom ≫ E.point = EZ.point ≫ (restrictMap jU x.obj).hom)
    (hf : algHomEquivSpec f.toAlgHom ≫ EZ.point =
      E'.point ≫ (θ.hom.app x.obj).toBunHom.torsor.hom)
    {q' : AffineTorsor.Hom (Algebra.TensorProduct.map (deformationRetr
      (pushedDeformation L hL hLA x)) (AlgHom.id k S'))
      E'.torsor r'.torsor}
    (hq' : algHomEquivSpec q'.toAlgHom ≫ E'.point =
      r'.point ≫ (L.map x.hom ≫ eqToHom hLA).toBunHom.torsor.hom) (a : E.torsor.A) :
    q'.toAlgHom (f.toAlgHom (G.toAlgHom a)) = F.toAlgHom (q.toAlgHom a) := by
  let χ := (Algebra.TensorProduct.map (AlgHom.id k A.toBunPoint.algebra) φ).comp
    (Algebra.TensorProduct.map (deformationRetr x) (AlgHom.id k S))
  let fG := f.comp G (χ := Algebra.TensorProduct.map (appAlgHom L θ x.obj) φ)
    (tensorMap_apply_eq (fun _ ↦ rfl) fun _ ↦ rfl)
  have h : q'.comp fG (χ := χ) (fun b ↦
      (tensorMap_apply_eq (f := deformationRetr x) (g := AlgHom.id k _) (e := deformationRetr x)
        (φ := AlgHom.id k S) (ψ := φ) (χ := φ) (fun _ ↦ rfl) (fun _ ↦ rfl) b).symm.trans
        (tensorMap_apply_eq (deformationRetr_app L hL hLA hθ x) (fun _ ↦ rfl) b)) =
      F.comp q (χ := χ) fun _ ↦ rfl := by
    refine E.hom_ext r' ?_
    refine (algHomEquivSpec_comp_points (algHomEquivSpec_comp_points hG hf) hq').trans
      (Eq.trans ?_ (algHomEquivSpec_comp_points hq hF).symm)
    refine congrArg (r'.point ≫ ·) ?_
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (torsor_hom_app_naturality L θ x.hom)).trans
      ((Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm))
  exact DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom h) a

/-- A section of the retraction of a deformation restricts. -/
private theorem exists_restrictSection
    {q : AffineTorsor.Hom (Algebra.TensorProduct.map (deformationRetr x) (AlgHom.id k S))
      E.torsor r.torsor}
    (hq : algHomEquivSpec q.toAlgHom ≫ E.point = r.point ≫ x.hom.toBunHom.torsor.hom)
    (hG : algHomEquivSpec G.toAlgHom ≫ E.point = EZ.point ≫ (restrictMap jU x.obj).hom)
    (hf : algHomEquivSpec f.toAlgHom ≫ EZ.point =
      E'.point ≫ (θ.hom.app x.obj).toBunHom.torsor.hom)
    {q' : AffineTorsor.Hom (Algebra.TensorProduct.map (deformationRetr
      (pushedDeformation L hL hLA x)) (AlgHom.id k S')) E'.torsor r'.torsor}
    (hq' : algHomEquivSpec q'.toAlgHom ≫ E'.point =
      r'.point ≫ (L.map x.hom ≫ eqToHom hLA).toBunHom.torsor.hom)
    (c : AffineTorsor.Hom (Algebra.TensorProduct.map (deformationIncl x) (AlgHom.id k S))
      r.torsor E.torsor) (hqc : ∀ a, q.toAlgHom (c.toAlgHom a) = a) :
    ∃ c' : AffineTorsor.Hom (Algebra.TensorProduct.map (deformationIncl
        (pushedDeformation L hL hLA x)) (AlgHom.id k S')) r'.torsor E'.torsor,
      (∀ a, f.toAlgHom (G.toAlgHom (c.toAlgHom a)) = c'.toAlgHom (F.toAlgHom a)) ∧
        ∀ a, q'.toAlgHom (c'.toAlgHom a) = a := by
  let fG := f.comp G (χ := Algebra.TensorProduct.map (appAlgHom L θ x.obj) φ)
    (tensorMap_apply_eq (fun _ ↦ rfl) fun _ ↦ rfl)
  let g := fG.comp c (χ := Algebra.TensorProduct.map
      (deformationIncl (pushedDeformation L hL hLA x)) φ)
    (tensorMap_apply_eq (app_deformationIncl L hL hLA hθ x) fun _ ↦ rfl)
  let c' : AffineTorsor.Hom (Algebra.TensorProduct.map (deformationIncl
      (pushedDeformation L hL hLA x)) (AlgHom.id k S')) r'.torsor E'.torsor :=
    F.extend (tensorMap_apply_eq (fun _ ↦ rfl) fun _ ↦ rfl) g
  have hc : ∀ a, c'.toAlgHom (F.toAlgHom a) = f.toAlgHom (G.toAlgHom (c.toAlgHom a)) :=
    F.extend_apply _ g
  refine ⟨c', fun a ↦ (hc a).symm, fun a ↦ ?_⟩
  have h : q'.comp c' (χ := AlgHom.id k _) (fun a ↦
      (AlgHom.congr_fun Algebra.TensorProduct.map_id a).symm.trans (tensorMap_apply_eq
        (isSplitExtension_deformation (pushedDeformation L hL hLA x)).retract (fun _ ↦ rfl) a)) =
      AffineTorsor.Hom.id r'.torsor :=
    F.ext_of_apply fun a ↦ (congrArg q'.toAlgHom (hc a)).trans
      ((restrict_comp_apply L hL hLA hθ x hF hq hG hf hq' _).trans
        (congrArg F.toAlgHom (hqc a)))
  exact DFunLike.congr_fun (congrArg AffineTorsor.Hom.toAlgHom h) a

variable (w : algHomEquivSpec φ ≫ j = j' ≫ jU) {n : ℕ} [Algebra.FiniteType k H]
  {d : Fin n → Fin n → H} {b : Module.Basis (Fin n) k (PointDerivation k H)}
  (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j) {x}
include w

/-- **The row of a deformation restricts**, with the ratio of the fields as factor. -/
theorem IsRowDeformation.restrict {D : Derivation k S S} {D' : Derivation k S' S'} {e : S'}
    (he : ∀ a, D' (φ a) = e * φ (D a)) {δ : Derivation k r.torsor.A r.torsor.A}
    {δ' : Derivation k r'.torsor.A r'.torsor.A}
    (hδ' : r'.torsor.IsConnectionOver (baseDerivation A.toBunPoint.algebra D') δ')
    (hFr : F.IsRestriction ((1 : A.toBunPoint.algebra) ⊗ₜ e) δ δ')
    (ρ : r.torsor.rows (fun i l ↦ antipode k (d l i)) →ₗ[A.toBunPoint.algebra]
      r'.torsor.rows (fun i l ↦ antipode k (d l i)))
    (hρ : ∀ v, ρ v = ((1 : A.toBunPoint.algebra) ⊗ₜ[k] e) • F.mapRows v)
    {t : r.torsor.rows (fun i l ↦ antipode k (d l i)) ⊗[A.toBunPoint.algebra] x.module}
    (h : IsRowDeformation D r δ hb x t) :
    IsRowDeformation D' r' δ' hb
      (pushedDeformation L hL hLA x)
      (ρ.rTensor x.module t) := by
  obtain ⟨E, δE, q, hE, hxE, hq, ht⟩ := h
  let x' := pushedDeformation L hL hLA x
  refine Exists.elim (LocalSystemPoint.exists_chartConnection j' D' (restrictObj jU x.obj))
    fun EZ hEZ ↦ Exists.elim hEZ fun δZ ⟨hZ, hxZ⟩ ↦ ?_
  refine Exists.elim (LocalSystemPoint.exists_chartConnection j' D' (L.obj x.obj))
    fun E' hE'' ↦ Exists.elim hE'' fun δE' ⟨hE', hxE'⟩ ↦ ?_
  refine Exists.elim
    (LocalSystemPoint.exists_hom_isRestriction_restrict x.obj jU w he hE hxE hZ hxZ)
    fun G ⟨hG, hGr⟩ ↦ ?_
  let m : restrictObj jU x.obj ⟶ L.obj x.obj := θ.hom.app x.obj
  refine Exists.elim (LocalSystemPoint.exists_hom_isRestriction (P := restrictObj jU x.obj)
    (Q := L.obj x.obj) m hZ hxZ hE' hxE') fun f hf' ↦ ?_
  have hf := hf'.1
  have hfr := hf'.2
  refine Exists.elim (exists_chartHom E' r' x'.hom) fun q' hq' ↦ ?_
  let qZ : AffineTorsor.Hom (Algebra.TensorProduct.map (deformationRetr x) (AlgHom.id k S'))
      EZ.torsor r'.torsor := q'.comp f
        (tensorMap_apply_eq (deformationRetr_app L hL hLA hθ x) fun _ ↦ rfl)
  have hqG : ∀ a, qZ.toAlgHom (G.toAlgHom a) = F.toAlgHom (q.toAlgHom a) :=
    restrict_comp_apply L hL hLA hθ x hF hq hG hf hq'
  have htZ := ht.restrict (isSplitExtension_deformation x) q hb hδ' hZ F G hqG hFr hGr ρ hρ
  refine ⟨E', δE', q', hE', hxE', hq', ?_⟩
  have ht' := htZ.map (isSplitExtension_deformation x) qZ hb
    (hz' := isSplitExtension_deformation x') (app_deformationIncl L hL hLA hθ x) LinearMap.id
    (app_deformationInr L hL hLA hθ x) f (fun _ ↦ rfl) hfr
  exact (congrArg (IsRowOfLift (isSplitExtension_deformation x') q' hb δ' δE')
    (LinearMap.lTensor_id_apply _ _ _)).mp ht'

/-- **The automorphism of a tensor restricts** to that of the restricted tensor. -/
theorem IsRowTwist.restrict
    (ρ : r.torsor.rows (fun i l ↦ antipode k (d l i)) →ₗ[A.toBunPoint.algebra]
      r'.torsor.rows (fun i l ↦ antipode k (d l i)))
    (hρ : ∀ v, ρ v = F.mapRows v)
    {ε : r.torsor.rows (fun i l ↦ antipode k (d l i)) ⊗[A.toBunPoint.algebra] x.module}
    {u : x ⟶ x} (h : IsRowTwist r hb x ε u) :
    IsRowTwist r' hb (pushedDeformation L hL hLA x)
      (ρ.rTensor x.module ε)
      ((ObjectDeformation.mapFunctor A.toBunPoint.algebra L hL hLA).map u) := by
  obtain ⟨hl, E, q, c, hq, hqc, hu⟩ := h
  let x' := pushedDeformation L hL hLA x
  let u' : x' ⟶ x' := (ObjectDeformation.mapFunctor A.toBunPoint.algebra L hL hLA).map u
  refine Nonempty.elim (SchemeTorsor.exists_affineRestriction
    (restrictObj jU x.obj).toBunPoint.torsor (prodChart j' x.obj.toBunPoint.algebra)) fun EZ ↦ ?_
  refine Nonempty.elim (SchemeTorsor.exists_affineRestriction
    (L.obj x.obj).toBunPoint.torsor (prodChart j' (L.obj x.obj).toBunPoint.algebra)) fun E' ↦ ?_
  refine Exists.elim (exists_restrictChartHom w E EZ) fun G hG ↦ ?_
  refine Exists.elim (exists_chartHom (P := restrictObj jU x.obj) (Q := L.obj x.obj)
    EZ E' (θ.hom.app x.obj)) fun f hf ↦ ?_
  refine Exists.elim (exists_chartHom E' r' x'.hom) fun q' hq' ↦ ?_
  refine Exists.elim (exists_endomorphismHom (u := u') hl E') fun Fu hFu ↦ ?_
  refine Exists.elim (exists_restrictSection (f := f) (q' := q') L hL hLA hθ x hF hq hG hf hq'
    c hqc) fun c' hc' ↦ ?_
  let fG := f.comp G (χ := Algebra.TensorProduct.map (appAlgHom L θ x.obj) φ)
    (tensorMap_apply_eq (fun _ ↦ rfl) fun _ ↦ rfl)
  let tw' := twistRow hb q' ((isSplitExtension_deformation x').ker_sq q')
    (splitRows (isSplitExtension_deformation x') c' (ρ.rTensor x.module ε))
    (mapRows_splitRows_eq_zero _ c' q' _)
  have hrow := mapRows_splitRows_square (isSplitExtension_deformation x)
    (isSplitExtension_deformation x') (app_deformationInr L hL hLA hθ x) fG c c' hc'.1 ρ hρ ε
  have h : Fu = tw' := fG.ext_of_apply fun a ↦
    (restrict_endomorphism_apply L x hG hf hu (tw' := Fu) hFu a).trans
      (map_twistRow_of_eq hb fG hrow a)
  refine ⟨hl, E', q', c', hq', hc'.2, ?_⟩
  exact (congrArg (fun g : AffineTorsor.Hom (AlgHom.id k _) E'.torsor E'.torsor ↦
    algHomEquivSpec g.toAlgHom ≫ E'.point) h).symm.trans hFu

end LanglandsSpectral.Internal

end
