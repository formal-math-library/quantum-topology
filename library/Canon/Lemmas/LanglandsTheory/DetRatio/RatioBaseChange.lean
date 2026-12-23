import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.Perfect
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunBundle
import Canon.LanglandsStatement.DetLine
import Canon.Lemmas.LanglandsTheory.DetRatio.SideMaps
import Canon.Lemmas.LanglandsTheory.DetRatio.RatioCompose
import Canon.Lemmas.LanglandsSpectral.HK.RelativeDet.Pushed
import Mathlib.RingTheory.OrzechProperty

/-!
# Ratios on a disc square along maps of sides

Over a map of disc squares along a map of algebras, with maps of three sides respecting the
lattices, the ratios at bases of classes on affine opens go to those at the images of the bases, so
on the smaller open the images of two maps of exterior powers that are both ratios of
corresponding maps of values agree.

## Main results

* `LanglandsTheory.projective_pointBundle_box`
* `LanglandsTheory.IsReadingMap.apply_open`
* `LanglandsTheory.IsReadingMap.exists_basis_classMap`, `LanglandsTheory.exists_images`
* `LanglandsTheory.IsSquareRatio.semilinearMap_open`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral
open Module DetCohomology.Inclusion

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]

omit [IsSeparated X.hom] in
/-- The sections of the adjoint bundle of a point on a box of affine opens are projective over the
functions on the base. -/
theorem projective_pointBundle_box (a : BunPoint X (hopfGroup k H)) (U : X.left.affineOpens)
    (W : (testScheme a.algebra).left.affineOpens) :
    Module.Projective Γ((testScheme a.algebra).left, W.1)
      Γ(pointBundle a, box X.hom (testScheme a.algebra) U.1 W.1) :=
  projective_box_sections (f := X.hom)
    (Bun.isVectorBundle_associatedBundle (bunFamily a)
      (adjointComodule k H)) U.2 W.2

variable {R R' : CommAlgCat.{u} k} {ν : R ⟶ R'}
  {c : DiscSquare H (X ⊗ testScheme R)} {c' : DiscSquare H (X ⊗ testScheme R')}
  {h : DiscSquare.Hom (testHom ν) c c'} {E F G : c.Side} {E' F' G' : c'.Side}
  {gE : DiscSquare.Side.Hom h E E'} {gF : DiscSquare.Side.Hom h F F'}
  {gG : DiscSquare.Side.Hom h G G'} {M M₁ M₂ M' M₁' M₂' : ℕ}
  {hF : E.IsLattice F (adjointComodule k H) M M₁} {hG : E.IsLattice G (adjointComodule k H) M M₂}
  {hF' : E'.IsLattice F' (adjointComodule k H) M' M₁'}
  {hG' : E'.IsLattice G' (adjointComodule k H) M' M₂'}
  {U₀ U₁ : X.left.affineOpens} (hcov : U₀.1 ⊔ U₁.1 = ⊤)
  {T T' T₁ T₁' : Type u} [AddCommGroup T] [Module R T] [AddCommGroup T'] [Module R' T']
  [AddCommGroup T₁] [Module R T₁] [AddCommGroup T₁'] [Module R' T₁']
  {q : ∀ W : (testScheme R).left.affineOpens,
    T →ₛₗ[openParam R W] ClassModule c E F (adjointComodule k H) M W}
  {q₁ : ∀ W : (testScheme R).left.affineOpens,
    T₁ →ₛₗ[openParam R W] ClassModule c E G (adjointComodule k H) M W}
  {q' : ∀ W : (testScheme R').left.affineOpens,
    T' →ₛₗ[openParam R' W] ClassModule c' E' F' (adjointComodule k H) M' W}
  {q₁' : ∀ W : (testScheme R').left.affineOpens,
    T₁' →ₛₗ[openParam R' W] ClassModule c' E' G' (adjointComodule k H) M' W}
  {π : T →ₛₗ[ν.hom.toRingHom] T'} {π₁ : T₁ →ₛₗ[ν.hom.toRingHom] T₁'}

include hcov in
/-- A map of readings is the map of classes on every pair of opens. -/
theorem IsReadingMap.apply_open (hq : IsClassReading q) (hq' : IsClassReading q')
    (hπ : IsReadingMap gF q q' π) (hgF : IsLatticeHom gE gF (adjointComodule k H) hF hF')
    {W : (testScheme R).left.affineOpens} {W' : (testScheme R').left.affineOpens}
    (hW : W'.1 ≤ (testHom ν).left ⁻¹ᵁ W.1) (t : T) :
    q' W' (π t) = classMap gE gF (adjointComodule k H) hW hgF hcov (q W t) := by
  obtain ⟨x, hx⟩ := classMk_surjective (q ⟨⊤, isAffineOpen_top _⟩ t)
  rw [← hq'.classRes_apply (W := ⟨⊤, isAffineOpen_top _⟩) le_top (π t), hπ t x hx.symm,
    ← hq.classRes_apply (W := ⟨⊤, isAffineOpen_top _⟩) le_top t, ← hx, classRes_classMk,
    classRes_classMk, classMap_classMk]
  refine congrArg _ ?_
  rw [comparisonHom_res]
  exact res_comparisonHom_le gF.q _ _ _ x

/-- A semilinear map followed by one semilinear over another is semilinear over the composite. -/
theorem semilinearMap_square {R₀ R₁ S₀ S₁ : Type u} [CommRing R₀] [CommRing R₁] [CommRing S₀]
    [CommRing S₁] {σ : R₀ →+* R₁} {τ : S₀ →+* S₁} {ρ₀ : R₀ →+* S₀} {ρ₁ : R₁ →+* S₁}
    (hσ : ∀ r, ρ₁ (σ r) = τ (ρ₀ r)) {M₀ M₁ N₀ N₁ : Type u} [AddCommGroup M₀] [Module R₀ M₀]
    [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup N₀] [Module S₀ N₀] [AddCommGroup N₁]
    [Module S₁ N₁] {f : M₀ →ₛₗ[σ] M₁} {g : N₀ →ₛₗ[τ] N₁} {p₀ : M₀ →ₛₗ[ρ₀] N₀}
    {p₁ : M₁ →ₛₗ[ρ₁] N₁} (h : ∀ v, p₁ (f v) = g (p₀ v)) {n : ℕ} (x : ⋀[R₀]^n M₀) :
    semilinearMap ρ₁ n p₁ (semilinearMap σ n f x) =
      semilinearMap τ n g (semilinearMap ρ₀ n p₀ x) := by
  induction (exteriorPower.ιMulti_span R₀ n M₀).ge (Submodule.mem_top (x := x)) using
    Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    simp only [semilinearMap_ιMulti]
    exact congrArg _ (funext fun i => h (v i))
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul r x _ hx => simp [map_smulₛₗ, hx, hσ]

omit [Algebra.FiniteType k H] in
/-- Functions on opens of spectra are natural in the rings. -/
theorem openParam_naturality {R₀ R₁ : CommRingCat.{u}} (φ : R₀ ⟶ R₁) {W : (Spec R₀).Opens}
    {W' : (Spec R₁).Opens} (hW : W' ≤ Spec.map φ ⁻¹ᵁ W) :
    ((Scheme.ΓSpecIso R₀).inv ≫ (Spec R₀).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op) ≫
        (Spec.map φ).appLE W W' hW =
      φ ≫ (Scheme.ΓSpecIso R₁).inv ≫ (Spec R₁).presheaf.map (homOfLE (le_top : W' ≤ ⊤)).op := by
  rw [← Category.assoc φ, Scheme.ΓSpecIso_inv_naturality, Category.assoc, Category.assoc,
    Scheme.Hom.map_appLE, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  exact congrArg (_ ≫ ·) (Scheme.Hom.appLE_map _ _ _).symm

omit [Algebra.FiniteType k H] in
/-- The parameters restrict compatibly along a map of algebras. -/
theorem openParam_appLE {W : (testScheme R).left.affineOpens}
    {W' : (testScheme R').left.affineOpens} (hW : W'.1 ≤ (testHom ν).left ⁻¹ᵁ W.1) (r : R) :
    openParam R' W' (ν.hom r) = (testHom ν).left.appLE W.1 W'.1 hW (openParam R W r) := by
  refine (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (openParam_naturality (CommRingCat.ofHom ν.hom.toRingHom) hW)) r).symm

/-- As many spanning vectors as the rank of a free module form a basis. -/
theorem exists_basis_of_span {S U : Type u} [CommRing S] [AddCommGroup U] [Module S U] {n : ℕ}
    (γ : Basis (Fin n) S U) {v : Fin n → U} (hv : Submodule.span S (Set.range v) = ⊤) :
    ∃ b : Basis (Fin n) S U, ∀ i, b i = v i := by
  have : Module.Finite S U := Module.Finite.of_basis γ
  let f : U →ₗ[S] U := γ.constr S v
  have hf : Function.Surjective f := LinearMap.range_eq_top.1 (by
    rw [Basis.constr_range, hv])
  refine ⟨γ.map (LinearEquiv.ofBijective f
    (OrzechProperty.bijective_of_surjective_endomorphism f hf)), fun i => ?_⟩
  simp [f]

include hcov in
/-- A basis of classes goes to a basis where the images of a reading map span. -/
theorem IsReadingMap.exists_basis_classMap {n : ℕ} (hq : IsClassReading q) (hq' : IsClassReading q')
    (hπ : IsReadingMap gF q q' π) (hgF : IsLatticeHom gE gF (adjointComodule k H) hF hF')
    {W : (testScheme R).left.affineOpens} {W' : (testScheme R').left.affineOpens}
    (hW : W'.1 ≤ (testHom ν).left ⁻¹ᵁ W.1)
    (hspan : Submodule.span Γ((testScheme R').left, W'.1) (Set.range fun t => q' W' (π t)) = ⊤)
    (β : Basis (Fin n) Γ((testScheme R).left, W.1) (ClassModule c E F (adjointComodule k H) M W))
    (γ : Basis (Fin n) Γ((testScheme R').left, W'.1)
      (ClassModule c' E' F' (adjointComodule k H) M' W')) :
    ∃ γ' : Basis (Fin n) Γ((testScheme R').left, W'.1)
        (ClassModule c' E' F' (adjointComodule k H) M' W'),
      ∀ i, γ' i = classMap gE gF (adjointComodule k H) hW hgF hcov (β i) := by
  refine exists_basis_of_span γ (top_unique (hspan.ge.trans (Submodule.span_le.2 ?_)))
  rintro _ ⟨t, rfl⟩
  show q' W' (π t) ∈ _
  rw [hπ.apply_open hcov hq hq' hgF hW, ← β.sum_repr (q W t), map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_smulₛₗ]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

variable {L : StackLine (bunStack X (hopfGroup k H))} (ev : DetEval L U₀ U₁)
  {a : L.module (sideObj F) →ₗ[R] L.module (sideObj G)}
  {a' : L.module (sideObj F') →ₗ[R'] L.module (sideObj G')} {n : ℕ}
  {φ : ⋀[R]^n T →ₗ[R] ⋀[R]^n T₁} {φ' : ⋀[R']^n T' →ₗ[R'] ⋀[R']^n T₁'}

set_option maxHeartbeats 1000000 in -- terms of both two-chart complexes
include hcov in
/-- **The images of resolutions**: values at the images of resolutions of two sides are the images
of the values, and the ratio there is the image of the ratio. -/
theorem exists_images (hgF : IsLatticeHom gE gF (adjointComodule k H) hF hF')
    (hgG : IsLatticeHom gE gG (adjointComodule k H) hG hG')
    {W : (testScheme R).left.affineOpens} {W' : (testScheme R').left.affineOpens}
    (hW : W'.1 ≤ (testHom ν).left ⁻¹ᵁ W.1) {n : ℕ}
    {β : Basis (Fin n) Γ((testScheme R).left, W.1) (ClassModule c E F (adjointComodule k H) M W)}
    {β₁ : Basis (Fin n) Γ((testScheme R).left, W.1)
      (ClassModule c E G (adjointComodule k H) M W)}
    (γ : Basis (Fin n) Γ((testScheme R').left, W'.1)
      (ClassModule c' E' F' (adjointComodule k H) M' W'))
    (γ₁ : Basis (Fin n) Γ((testScheme R').left, W'.1)
      (ClassModule c' E' G' (adjointComodule k H) M' W'))
    (hγ : ∀ i, γ i = classMap gE gF (adjointComodule k H) hW hgF hcov (β i))
    (hγ₁ : ∀ i, γ₁ i = classMap gE gG (adjointComodule k H) hW hgG hcov (β₁ i))
    (r : _root_.DetCohomology.Res (latticeDiff c E (adjointComodule k H) M W U₀ U₁))
    (b : _root_.DetCohomology.Res (pairDiff (bundle F (adjointComodule k H)) W.1 U₀.1 U₁.1))
    (b₁ : _root_.DetCohomology.Res (pairDiff (bundle G (adjointComodule k H)) W.1 U₀.1 U₁.1)) :
    ∃ (r' : _root_.DetCohomology.Res (latticeDiff c' E' (adjointComodule k H) M' W' U₀ U₁))
      (b' : _root_.DetCohomology.Res (pairDiff (bundle F' (adjointComodule k H)) W'.1 U₀.1 U₁.1))
      (b₁' : _root_.DetCohomology.Res (pairDiff (bundle G' (adjointComodule k H)) W'.1 U₀.1 U₁.1)),
      (∀ x, (ev.eval (sidePoint F') W' (L.map (sideMap gF) x)).1 b' =
        (testHom ν).left.appLE W.1 W'.1 hW ((ev.eval (sidePoint F) W x).1 b)) ∧
      (∀ y, (ev.eval (sidePoint G') W' (L.map (sideMap gG) y)).1 b₁' =
        (testHom ν).left.appLE W.1 W'.1 hW ((ev.eval (sidePoint G) W y).1 b₁)) ∧
      ∀ u, semilinearMap ((testHom ν).left.appLE W.1 W'.1 hW).hom n
          (classMap gE gG (adjointComodule k H) hW hgG hcov)
          (ratioMap (latticeClasses hcov hF) (latticeClasses hcov hG) r b b₁ β β₁ u) =
        ratioMap (latticeClasses hcov hF') (latticeClasses hcov hG') r' b' b₁' γ γ₁
          (semilinearMap ((testHom ν).left.appLE W.1 W'.1 hW).hom n
            (classMap gE gF (adjointComodule k H) hW hgF hcov) u) := by
  have : Module.Projective Γ((testScheme R).left, W.1)
      Γ(bundle F (adjointComodule k H), box X.hom (testScheme R) (U₀.1 ⊓ U₁.1) W.1) :=
    projective_pointBundle_box (sidePoint F) (infOpen U₀ U₁) W
  have : Module.Projective Γ((testScheme R).left, W.1)
      Γ(bundle G (adjointComodule k H), box X.hom (testScheme R) (U₀.1 ⊓ U₁.1) W.1) :=
    projective_pointBundle_box (sidePoint G) (infOpen U₀ U₁) W
  have hk₀ := fun {F : c.Side} {F' : c'.Side} (g : DiscSquare.Side.Hom h F F') =>
    (isBaseChangeMap_boxHom g (adjointComodule k H) hW U₀).prodMap
      (isBaseChangeMap_boxHom g (adjointComodule k H) hW U₁)
  have hk₁ := fun {F : c.Side} {F' : c'.Side} (g : DiscSquare.Side.Hom h F F') =>
    isBaseChangeMap_boxHom g (adjointComodule k H) hW (infOpen U₀ U₁)
  have hk := fun {F : c.Side} {F' : c'.Side} (g : DiscSquare.Side.Hom h F F') =>
    pairDiff_boxHom g (adjointComodule k H) hW U₀ U₁
  have hj₁ := latticeHom_smul gE (adjointComodule k H) hW hgF.le (infOpen U₀ U₁)
  have hj := latticeDiff_latticePairHom gE (adjointComodule k H) hW U₀ U₁ hgF.le
  have hr := isQuis_imageApprox hj₁ hj (latticeClasses hcov hF) (latticeClasses hcov hF')
    (hk₀ gF) (hk₁ gF) (hk gF) (latticeInclusion₀_boxHom gE gF _ hW hgF hcov)
    (latticeInclusion₁_boxHom gE gF _ hW hgF hcov) (pairClass_boxHom gE gF _ hW hgF hcov)
    β γ hγ r
  have key := semilinearMap_ratioMap (latticeClasses hcov hF) (latticeClasses hcov hG) r b b₁ β β₁
    (latticeClasses hcov hF') (latticeClasses hcov hG') hj₁ hj (hk₀ gF) (hk₁ gF) (hk gF)
    (latticeInclusion₀_boxHom gE gF _ hW hgF hcov) (latticeInclusion₁_boxHom gE gF _ hW hgF hcov)
    (hk₀ gG) (hk₁ gG) (hk gG) (latticeInclusion₀_boxHom gE gG _ hW hgG hcov)
    (latticeInclusion₁_boxHom gE gG _ hW hgG hcov) (pairClass_boxHom gE gF _ hW hgF hcov)
    (pairClass_boxHom gE gG _ hW hgG hcov) γ hγ γ₁ hγ₁ hr
  exact ⟨⟨_, hr⟩, ⟨_, DetCohomology.Approx.isQuis_mapAlong (hk₀ gF) (hk₁ gF) (hk gF) b.2⟩,
    ⟨_, DetCohomology.Approx.isQuis_mapAlong (hk₀ gG) (hk₁ gG) (hk gG) b₁.2⟩,
    fun x => ev.eval_map (sideMap gF) W W' hW (hk₀ gF) (hk₁ gF) (hk gF) b x,
    fun y => ev.eval_map (sideMap gG) W W' hW (hk₀ gG) (hk₁ gG) (hk gG) b₁ y, key⟩

set_option maxHeartbeats 600000 in -- semilinear maps of exterior powers on both opens
/-- **On an open where bases of classes go to bases and resolutions are given, the images of two
ratios of corresponding maps of values agree.** -/
theorem IsSquareRatio.semilinearMap_open (hgF : IsLatticeHom gE gF (adjointComodule k H) hF hF')
    (hgG : IsLatticeHom gE gG (adjointComodule k H) hG hG')
    (hq : IsClassReading q) (hq₁ : IsClassReading q₁) (hq' : IsClassReading q')
    (hq₁' : IsClassReading q₁') (hπ : IsReadingMap gF q q' π) (hπ₁ : IsReadingMap gG q₁ q₁' π₁)
    (ha : L.Carries (sideMap gF) (sideMap gG) a a')
    (hφ : IsSquareRatio hcov ev hF hG q q₁ n a φ)
    (hφ' : IsSquareRatio hcov ev hF' hG' q' q₁' n a' φ')
    {W : (testScheme R).left.affineOpens} {W' : (testScheme R').left.affineOpens}
    (hW : W'.1 ≤ (testHom ν).left ⁻¹ᵁ W.1)
    (β : Basis (Fin n) Γ((testScheme R).left, W.1) (ClassModule c E F (adjointComodule k H) M W))
    (β₁ : Basis (Fin n) Γ((testScheme R).left, W.1) (ClassModule c E G (adjointComodule k H) M W))
    (γ : Basis (Fin n) Γ((testScheme R').left, W'.1)
      (ClassModule c' E' F' (adjointComodule k H) M' W'))
    (γ₁ : Basis (Fin n) Γ((testScheme R').left, W'.1)
      (ClassModule c' E' G' (adjointComodule k H) M' W'))
    (hγ : ∀ i, γ i = classMap gE gF (adjointComodule k H) hW hgF hcov (β i))
    (hγ₁ : ∀ i, γ₁ i = classMap gE gG (adjointComodule k H) hW hgG hcov (β₁ i))
    (r : _root_.DetCohomology.Res (latticeDiff c E (adjointComodule k H) M W U₀ U₁))
    (b : _root_.DetCohomology.Res (pairDiff (bundle F (adjointComodule k H)) W.1 U₀.1 U₁.1))
    (b₁ : _root_.DetCohomology.Res (pairDiff (bundle G (adjointComodule k H)) W.1 U₀.1 U₁.1))
    (hspan : Ideal.span (Set.range fun x => (ev.eval (sidePoint F) W x).1 b) = ⊤)
    (z : ⋀[R]^n T) :
    semilinearMap (openParam R' W') n (q₁' W') (φ' (semilinearMap ν.hom.toRingHom n π z)) =
      semilinearMap (openParam R' W') n (q₁' W') (semilinearMap ν.hom.toRingHom n π₁ (φ z)) := by
  have hsF : ∀ z, semilinearMap (openParam R' W') n (q' W') (semilinearMap _ n π z) =
      semilinearMap ((testHom ν).left.appLE W.1 W'.1 hW).hom n
        (classMap gE gF (adjointComodule k H) hW hgF hcov) (semilinearMap _ n (q W) z) :=
    semilinearMap_square (openParam_appLE hW) (hπ.apply_open hcov hq hq' hgF hW)
  have hsG : ∀ z, semilinearMap (openParam R' W') n (q₁' W') (semilinearMap _ n π₁ z) =
      semilinearMap ((testHom ν).left.appLE W.1 W'.1 hW).hom n
        (classMap gE gG (adjointComodule k H) hW hgG hcov) (semilinearMap _ n (q₁ W) z) :=
    semilinearMap_square (openParam_appLE hW) (hπ₁.apply_open hcov hq₁ hq₁' hgG hW)
  obtain ⟨r', b', b₁', hu, hv, hr⟩ :=
    exists_images hcov ev hgF hgG hW γ γ₁ hγ hγ₁ r b b₁
  refine eq_of_forall_smul_eq (S := Γ((testScheme R').left, W'.1))
    (u := fun x => (testHom ν).left.appLE W.1 W'.1 hW ((ev.eval (sidePoint F) W x).1 b))
    ?_ fun x => ?_
  · have e : Set.range (fun x => (testHom ν).left.appLE W.1 W'.1 hW
          ((ev.eval (sidePoint F) W x).1 b)) = ((testHom ν).left.appLE W.1 W'.1 hW).hom ''
        Set.range fun x => (ev.eval (sidePoint F) W x).1 b := by
      rw [← Set.range_comp]; rfl
    rw [e, ← Ideal.map_span, hspan, Ideal.map_top]
  · have h' := hφ' W' γ γ₁ r' b' b₁' (L.map (sideMap gF) x) (semilinearMap _ n π z)
    have hv' : (ev.eval (sidePoint G') W' (a' (L.map (sideMap gF) x))).1 b₁' =
        (testHom ν).left.appLE W.1 W'.1 hW ((ev.eval (sidePoint G) W (a x)).1 b₁) :=
      (congrArg (fun y => (ev.eval (sidePoint G') W' y).1 b₁') (ha x)).trans (hv (a x))
    rw [hsF, ← hr, hu, hv'] at h'
    dsimp only
    refine h'.trans ?_
    let sG := semilinearMap ((testHom ν).left.appLE W.1 W'.1 hW).hom n
      (classMap gE gG (adjointComodule k H) hW hgG hcov)
    exact (sG.map_smulₛₗ _ _).symm.trans ((congrArg sG (hφ W β β₁ r b b₁ x z)).symm.trans
      ((sG.map_smulₛₗ _ _).trans (congrArg (_ • ·) (hsG (φ z)).symm)))

end LanglandsTheory

end
