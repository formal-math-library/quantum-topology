import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleFrame
import Canon.Lemmas.LanglandsTheory.DetRatio.GoodOpens
import Canon.Lemmas.LanglandsTheory.DetRatio.NestedClasses
import Canon.Lemmas.LanglandsTheory.DetRatio.RatioCarries
import Canon.Lemmas.LanglandsSpectral.HK.DetTorsion.Cone

/-!
# The equation of a square ratio is local

At one open of the base the equation of a square ratio holds at all bases and resolutions once it
holds at one choice.  It goes to the smaller opens, and holds on an open once it holds on
neighbourhoods of its points.

## Main results

* `LanglandsTheory.exists_coordinates`
* `LanglandsTheory.smul_eq_smul_ratioMap_change`
* `LanglandsTheory.exists_restricted`
* `LanglandsTheory.isSquareRatio_of_locally`
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral
open Module DetCohomology.Inclusion exteriorPower

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

section Algebra

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S} {M N : Type u} [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module S N] {n : ℕ}

/-- The forms and vectors of a frame of the top exterior power give coordinates on a free base
change. -/
theorem exists_coordinates (u : M →ₛₗ[σ] N) (hu : σ.IsBaseChangeMap u.toAddMonoidHom)
    (β : Basis (Fin n) S N) {ι : Type} [Fintype ι] (v : ι → Fin n → M)
    (f : ι → Fin n → Dual R M)
    (hvf : ∑ t, pairingDual R M n (ιMulti R n (f t)) (ιMulti R n (v t)) = 1) :
    ∃ g : ι → ⋀[S]^n N →ₗ[S] S,
      (∀ t y, g t (semilinearMap σ n u y) = σ (pairingDual R M n (ιMulti R n (f t)) y)) ∧
        ∀ w, ∑ t, g t w • semilinearMap σ n u (ιMulti R n (v t)) = w := by
  choose g hg using fun t j => (hu.existsUnique S (σ.toAddMonoidHom.comp (f t j).toAddMonoidHom)
    fun r z => by
      show σ (f t j (r • z)) = σ r * σ (f t j z)
      rw [map_smul, smul_eq_mul, map_mul]).exists
  have e := fun t y => pairingDual_semilinearMap u (f t) (g t) (hg t) y
  refine ⟨fun t => pairingDual S N n (ιMulti S n (g t)), e, fun w => ?_⟩
  have := Module.Finite.of_basis β
  have := Module.Free.of_basis β
  simp only [semilinearMap_ιMulti]
  refine sum_pairingDual_smul (rankAtStalk_of_basis β) (fun t => u ∘ v t) g ?_ w
  refine (Finset.sum_congr rfl fun t _ => ?_).trans
    ((map_sum σ _ _).symm.trans ((congrArg σ hvf).trans σ.map_one))
  rw [← semilinearMap_ιMulti]
  exact e t _

/-- Images of bases are bases of base changes. -/
theorem exists_basis_image (u : M →+ N) (hu : σ.IsBaseChangeMap u) (β : Basis (Fin n) R M) :
    ∃ γ : Basis (Fin n) S N, ∀ i, γ i = u (β i) := by
  have hb : Function.Bijective (Fintype.linearCombination S fun i => u (β i)) := by
    have h := hu.bijective_sum_smul (e := β) (by
      convert β.equivFun.symm.bijective using 1
      exact funext fun a => (β.equivFun_symm_apply a).symm)
    rwa [show ⇑(Fintype.linearCombination S fun i => u (β i)) = fun a => ∑ i, a i • u (β i) from
      funext fun a => Fintype.linearCombination_apply S _ a]
  refine ⟨.ofEquivFun (LinearEquiv.ofBijective _ hb).symm, fun i => ?_⟩
  simp

/-- Two equal multiples go to two equal multiples. -/
theorem smul_map_eq_of_smul_eq {N' : Type u} [AddCommGroup N'] [Module R N'] (P : N' →ₛₗ[σ] N)
    {a b : R} {x y : N'} (h : a • x = b • y) {a' b' : S} (ha : a' = σ a) (hb : b' = σ b) :
    a' • P x = b' • P y := by
  rw [ha, hb, ← P.map_smulₛₗ, ← P.map_smulₛₗ, h]

/-- A semilinear map takes a difference of multiples to that of the multiples. -/
theorem map_smul_sub_smul {N' : Type u} [AddCommGroup N'] [Module R N'] (P : N' →ₛₗ[σ] N)
    {a b : R} {x y : N'} {a' b' : S} (ha : a' = σ a) (hb : b' = σ b) :
    P (a • x - b • y) = a' • P x - b' • P y := by
  rw [ha, hb, map_sub, map_smulₛₗ, map_smulₛₗ]

/-- A form on the image is the image of the form, once it is so on the vectors of a combination. -/
theorem map_coordinate {N' : Type u} [AddCommGroup N'] [Module R N'] (P : N' →ₛₗ[σ] N) {ι : Type}
    [Fintype ι] {c : ι → R} {x : ι → N'} {w : N'} (hw : ∑ i, c i • x i = w) (g : N' →ₗ[R] R)
    (g' : N →ₗ[S] S) (h : ∀ i, g' (P (x i)) = σ (g (x i))) : g' (P w) = σ (g w) := by
  subst hw
  simp only [map_sum, map_smulₛₗ, smul_eq_mul, map_mul, h, RingHom.id_apply]

section Change

variable {M₀ M₁ N₀ N₁ L₀ L₁ : Type u} [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup N₀]
  [AddCommGroup N₁] [AddCommGroup L₀] [AddCommGroup L₁] [Module R M₀] [Module R M₁] [Module R N₀]
  [Module R N₁] [Module R L₀] [Module R L₁] {d : M₀ →ₗ[R] M₁} {d' : N₀ →ₗ[R] N₁}
  {e' : L₀ →ₗ[R] L₁} {I : _root_.DetCohomology.Inclusion d d'}
  {I' : _root_.DetCohomology.Inclusion d e'} {T T' : Type u} [AddCommGroup T] [Module R T]
  [AddCommGroup T'] [Module R T'] {P : I.Classes T} {P' : I'.Classes T'}

/-- **The equation holds at all bases and resolutions once at one choice.** -/
theorem smul_eq_smul_ratioMap_change {ω : _root_.DetCohomology.detLine d'}
    {ω' : _root_.DetCohomology.detLine e'} {a₂ : _root_.DetCohomology.Res d}
    {c : _root_.DetCohomology.Res d'} {c' : _root_.DetCohomology.Res e'}
    {β₂ : Basis (Fin n) R T} {β₂' : Basis (Fin n) R T'} {p : ⋀[R]^n T'} {w : ⋀[R]^n T}
    (h : ω.1 c • p = ω'.1 c' • ratioMap P P' a₂ c c' β₂ β₂' w) (a : _root_.DetCohomology.Res d)
    (b : _root_.DetCohomology.Res d') (b' : _root_.DetCohomology.Res e')
    (β : Basis (Fin n) R T) (β' : Basis (Fin n) R T') :
    ω.1 b • p = ω'.1 b' • ratioMap P P' a b b' β β' w := by
  rw [_root_.DetCohomology.detLine_apply ω c b, mul_smul, h,
    ratioMap_change P P' a a₂ b c b' c' β β₂ β' β₂', LinearMap.smul_apply, smul_smul, smul_smul,
    _root_.DetCohomology.detLine_apply ω' b' c']
  congr 1
  ring

end Change

end Algebra

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k}

omit [Algebra.FiniteType k H] in
/-- A function vanishing near every point vanishes. -/
theorem eq_zero_of_forall_res {W : (testScheme R).left.affineOpens}
    {a : Γ((testScheme R).left, W.1)}
    (h : ∀ x ∈ W.1, ∃ (V : (testScheme R).left.affineOpens) (hV : V.1 ≤ W.1), x ∈ V.1 ∧
      (testScheme R).left.presheaf.map (homOfLE hV).op a = 0) : a = 0 := by
  choose V hle hx hV using fun x : W.1 => h x.1 x.2
  refine TopCat.Sheaf.eq_of_locally_eq' (testScheme R).left.sheaf (fun x => (V x).1) W.1
    (fun x => homOfLE (hle x)) (fun x hx' => Opens.mem_iSup.2 ⟨⟨x, hx'⟩, hx _⟩) a 0 fun x => ?_
  exact (hV x).trans (map_zero _).symm

omit [Algebra.FiniteType k H] in
/-- Scalars restrict. -/
theorem res_openParam {W W' : (testScheme R).left.affineOpens} (h : W'.1 ≤ W.1) (r : R) :
    (testScheme R).left.presheaf.map (homOfLE h).op (openParam R W r) = openParam R W' r := by
  rw [RingHom.comp_apply, RingHom.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

variable [IsSeparated X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {U₀ U₁ : X.left.affineOpens} (ev : DetEval L U₀ U₁) {c : DiscSquare H (X ⊗ testScheme R)}
  {E F G : c.Side} {W : (testScheme R).left.affineOpens}

omit [IsSeparated X.hom] in
/-- The values at a resolution are semilinear. -/
theorem eval_smul_apply
    (b : _root_.DetCohomology.Res (pairDiff (bundle F (adjointComodule k H)) W.1 U₀.1 U₁.1))
    (r : R) (x : L.module (sideObj F)) :
    (ev.eval (sidePoint F) W (r • x)).1 b = openParam R W r * (ev.eval (sidePoint F) W x).1 b := by
  rw [ev.eval_smul]
  rfl

set_option maxHeartbeats 400000 in -- terms of the two-chart complex
omit [IsSeparated X.hom] in
/-- The values at a resolution have no common zero. -/
theorem span_range_eval_apply
    (b : _root_.DetCohomology.Res (pairDiff (bundle F (adjointComodule k H)) W.1 U₀.1 U₁.1)) :
    Ideal.span (Set.range fun x => (ev.eval (sidePoint F) W x).1 b) = ⊤ := by
  have h := congrArg (Submodule.map (_root_.DetCohomology.detLineEquiv b).toLinearMap)
    (ev.span_range_eval (sidePoint F) W)
  rw [Submodule.map_span, Submodule.map_top, LinearEquiv.range, ← Set.range_comp] at h
  exact h

/-- The values at a resolution, additively. -/
abbrev evalAt
    (b : _root_.DetCohomology.Res (pairDiff (bundle F (adjointComodule k H)) W.1 U₀.1 U₁.1)) :
    L.module (sideObj F) →+ Γ((testScheme R).left, W.1) :=
  (_root_.DetCohomology.detLineEquiv b).toAddMonoidHom.comp (ev.eval (sidePoint F) W)

variable (hcov : U₀.1 ⊔ U₁.1 = ⊤) {M M₁ M₂ : ℕ}
  {hF : E.IsLattice F (adjointComodule k H) M M₁} {hG : E.IsLattice G (adjointComodule k H) M M₂}
  {n : ℕ}

variable {T T' : Type u} [AddCommGroup T] [Module R T] [AddCommGroup T'] [Module R T']
  {q : ∀ W : (testScheme R).left.affineOpens,
    T →ₛₗ[openParam R W] ClassModule c E F (adjointComodule k H) M W}
  {q' : ∀ W : (testScheme R).left.affineOpens,
    T' →ₛₗ[openParam R W] ClassModule c E G (adjointComodule k H) M W}
  (hq : IsClassReading q) (hq' : IsClassReading q')

include hcov in
omit [IsSeparated X.hom] in
/-- The map of classes of the identity is the restriction. -/
theorem classMap_sideId [IsSeparated X.hom] {W' : (testScheme R).left.affineOpens}
    (h : W'.1 ≤ W.1) (hW : W'.1 ≤ (testHom (𝟙 R)).left ⁻¹ᵁ W.1)
    (hgG : IsLatticeHom (sideId E) (sideId G) (adjointComodule k H) hG hG)
    (t : ClassModule c E G (adjointComodule k H) M W) :
    classMap (sideId E) (sideId G) (adjointComodule k H) hW hgG hcov t = classRes E G M h t := by
  obtain ⟨x, rfl⟩ := classMk_surjective t
  rw [classMap_classMk, classRes_classMk]
  exact congrArg _ (comparisonHom_eq_res (adjointComodule k H) rfl _ rfl
    (discBase_le (squareId c) hW) (discBase_mono (c := c) h) x)

set_option maxHeartbeats 1600000 in -- terms of the two-chart complexes on two opens
include hq hq' hcov in
/-- **The equation goes to smaller opens**: at the images of bases and resolutions the values and
the ratios are the restrictions. -/
theorem exists_restricted {W' : (testScheme R).left.affineOpens} (h : W'.1 ≤ W.1)
    (β : Basis (Fin n) Γ((testScheme R).left, W.1) (ClassModule c E F (adjointComodule k H) M W))
    (β' : Basis (Fin n) Γ((testScheme R).left, W.1) (ClassModule c E G (adjointComodule k H) M W))
    (r : _root_.DetCohomology.Res (latticeDiff c E (adjointComodule k H) M W U₀ U₁))
    (b : _root_.DetCohomology.Res (pairDiff (bundle F (adjointComodule k H)) W.1 U₀.1 U₁.1))
    (b' : _root_.DetCohomology.Res (pairDiff (bundle G (adjointComodule k H)) W.1 U₀.1 U₁.1)) :
    ∃ (γ : Basis (Fin n) Γ((testScheme R).left, W'.1)
        (ClassModule c E F (adjointComodule k H) M W'))
      (γ' : Basis (Fin n) Γ((testScheme R).left, W'.1)
        (ClassModule c E G (adjointComodule k H) M W'))
      (r₁ : _root_.DetCohomology.Res (latticeDiff c E (adjointComodule k H) M W' U₀ U₁))
      (b₁ : _root_.DetCohomology.Res (pairDiff (bundle F (adjointComodule k H)) W'.1 U₀.1 U₁.1))
      (b₁' : _root_.DetCohomology.Res (pairDiff (bundle G (adjointComodule k H)) W'.1 U₀.1 U₁.1))
      (P : ⋀[Γ((testScheme R).left, W.1)]^n (ClassModule c E G (adjointComodule k H) M W) →ₛₗ[
          ((testScheme R).left.presheaf.map (homOfLE h).op).hom]
        ⋀[Γ((testScheme R).left, W'.1)]^n (ClassModule c E G (adjointComodule k H) M W')),
      (∀ x, (ev.eval (sidePoint F) W' x).1 b₁ =
        (testScheme R).left.presheaf.map (homOfLE h).op ((ev.eval (sidePoint F) W x).1 b)) ∧
      (∀ y, (ev.eval (sidePoint G) W' y).1 b₁' =
        (testScheme R).left.presheaf.map (homOfLE h).op ((ev.eval (sidePoint G) W y).1 b')) ∧
      (∀ y, P (semilinearMap (openParam R W) n (q' W) y) =
        semilinearMap (openParam R W') n (q' W') y) ∧
      ∀ z, P (ratioMap (latticeClasses hcov hF) (latticeClasses hcov hG) r b b' β β'
          (semilinearMap (openParam R W) n (q W) z)) =
        ratioMap (latticeClasses hcov hF) (latticeClasses hcov hG) r₁ b₁ b₁' γ γ'
          (semilinearMap (openParam R W') n (q W') z) := by
  have hW : W'.1 ≤ (testHom (𝟙 R)).left ⁻¹ᵁ W.1 := by
    rw [PuncturedDiscData.testHom_id]
    exact h
  have hgF := isLatticeHom_sideId hF
  have hgG := isLatticeHom_sideId hG
  obtain ⟨γ, hγ⟩ := exists_basis_image _ (isBaseChangeMap_classRes hF h) β
  obtain ⟨γ', hγ'⟩ := exists_basis_image _ (isBaseChangeMap_classRes hG h) β'
  obtain ⟨r₁, b₁, b₁', hu, hv, hr⟩ := exists_images hcov ev hgF hgG hW γ γ'
    (fun i => (hγ i).trans (classMap_sideId hcov h hW hgF _).symm)
    (fun i => (hγ' i).trans (classMap_sideId hcov h hW hgG _).symm) r b b'
  let σ := ((testHom (𝟙 R)).left.appLE W.1 W'.1 hW).hom
  let P := semilinearMap σ n (classMap (sideId E) (sideId G) (adjointComodule k H) hW hgG hcov)
  have hσ : ∀ a, σ a = (testScheme R).left.presheaf.map (homOfLE h).op a := fun a =>
    ConcreteCategory.congr_hom (appLE_testHom_id hW h) a
  refine ⟨γ, γ', r₁, b₁, b₁', ⟨P.toAddHom, fun a w => ?_⟩, fun x => ?_, fun y => ?_, fun y => ?_,
    fun z => ?_⟩
  · exact (P.map_smulₛₗ a w).trans (congrArg (· • _) (hσ a))
  · refine Eq.trans ?_ ((hu x).trans (hσ _))
    rw [sideMap_sideId, L.map_id]
  · refine Eq.trans ?_ ((hv y).trans (hσ _))
    rw [sideMap_sideId, L.map_id]
  · exact (semilinearMap_square (σ := (𝟙 R : R ⟶ R).hom.toRingHom) (openParam_appLE hW)
      (f := (LinearMap.id : T' →ₗ[R] T'))
      ((isReadingMap_id (q := q')).apply_open hcov hq' hq' hgG hW) y).symm.trans
        (congrArg _ (semilinearMap_of_id (fun _ => rfl) (fun _ => rfl) y))
  · refine (hr _).trans (congrArg _ ?_)
    exact (semilinearMap_square (σ := (𝟙 R : R ⟶ R).hom.toRingHom) (openParam_appLE hW)
      (f := (LinearMap.id : T →ₗ[R] T))
      ((isReadingMap_id (q := q)).apply_open hcov hq hq hgF hW) z).symm.trans
        (congrArg _ (semilinearMap_of_id (fun _ => rfl) (fun _ => rfl) z))

variable [Module.Finite R T'] [Module.Projective R T']

set_option maxHeartbeats 800000 in -- terms of the two-chart complexes on two opens
include hq hq' hcov in
/-- **Locality**: a map is a square ratio as soon as around every point it satisfies the equation
at some bases and resolutions. -/
theorem isSquareRatio_of_locally (hT' : ∀ p, rankAtStalk (R := R) T' p = n)
    {a : L.module (sideObj F) →ₗ[R] L.module (sideObj G)} {φ : ⋀[R]^n T →ₗ[R] ⋀[R]^n T'}
    (h : ∀ x, ∃ W : (testScheme R).left.affineOpens, x ∈ W.1 ∧
      ∃ (β : Basis (Fin n) Γ((testScheme R).left, W.1)
          (ClassModule c E F (adjointComodule k H) M W))
        (β' : Basis (Fin n) Γ((testScheme R).left, W.1)
          (ClassModule c E G (adjointComodule k H) M W))
        (r : _root_.DetCohomology.Res (latticeDiff c E (adjointComodule k H) M W U₀ U₁))
        (b : _root_.DetCohomology.Res (pairDiff (bundle F (adjointComodule k H)) W.1 U₀.1 U₁.1))
        (b' : _root_.DetCohomology.Res (pairDiff (bundle G (adjointComodule k H)) W.1 U₀.1 U₁.1)),
        ∀ m z, (ev.eval (sidePoint F) W m).1 b • semilinearMap (openParam R W) n (q' W) (φ z) =
          (ev.eval (sidePoint G) W (a m)).1 b' •
            ratioMap (latticeClasses hcov hF) (latticeClasses hcov hG) r b b' β β'
              (semilinearMap (openParam R W) n (q W) z)) :
    IsSquareRatio hcov ev hF hG q q' n a φ := by
  intro W β β' r b b' m z
  obtain ⟨l, v, f, hvf⟩ := exists_topFrame hT'
  obtain ⟨g, hg, hsum⟩ := exists_coordinates (q' W) (hq'.isBaseChangeMap hG W) β' v f hvf
  rw [← sub_eq_zero]
  set d := (ev.eval (sidePoint F) W m).1 b • semilinearMap (openParam R W) n (q' W) (φ z) -
    (ev.eval (sidePoint G) W (a m)).1 b' •
      ratioMap (latticeClasses hcov hF) (latticeClasses hcov hG) r b b' β β'
        (semilinearMap (openParam R W) n (q W) z) with hd
  rw [← hsum d]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [eq_zero_of_forall_res (a := g t d) fun x hx => ?_, zero_smul]
  obtain ⟨W₁, hx₁, β₁, β₁', r₁, b₁, b₁', e₁⟩ := h x
  obtain ⟨V, hxV, hV⟩ := exists_affine_le (W := W.1 ⊓ W₁.1) (x := x) ⟨hx, hx₁⟩
  have hV₀ : V.1 ≤ W.1 := hV.trans inf_le_left
  have hV₁ : V.1 ≤ W₁.1 := hV.trans inf_le_right
  refine ⟨V, hV₀, hxV, ?_⟩
  obtain ⟨γ, γ', s, e, e', P, hu, hv, hP, hρ⟩ :=
    exists_restricted ev hcov (hF := hF) (hG := hG) hq hq' hV₀ β β' r b b'
  obtain ⟨γ₁, γ₁', s₁, d₁, d₁', P₁, hu₁, hv₁, hP₁, hρ₁⟩ :=
    exists_restricted ev hcov (hF := hF) (hG := hG) hq hq' hV₁ β₁ β₁' r₁ b₁ b₁'
  have hd' : P d = 0 := by
    refine (map_smul_sub_smul P (hu m) (hv (a m))).trans (sub_eq_zero.2 ?_)
    refine (congrArg (_ • ·) (hP (φ z))).trans (Eq.trans ?_ (congrArg (_ • ·) (hρ z)).symm)
    refine smul_eq_smul_ratioMap_change (a₂ := s₁) (c := d₁) (c' := d₁') (β₂ := γ₁) (β₂' := γ₁') ?_
      s e e' γ γ'
    exact ((congrArg (_ • ·) (hP₁ (φ z))).symm.trans
      (smul_map_eq_of_smul_eq P₁ (e₁ m z) (hu₁ m) (hv₁ (a m)))).trans
        (congrArg (_ • ·) (hρ₁ z))
  obtain ⟨g', hg', -⟩ := exists_coordinates (q' V) (hq'.isBaseChangeMap hG V) γ' v f hvf
  have hPg : g' t (P d) = (testScheme R).left.presheaf.map (homOfLE hV₀).op (g t d) := by
    refine map_coordinate P (hsum d) (g t) (g' t) fun i => ?_
    rw [hP, hg', hg]
    exact (res_openParam hV₀ _).symm
  rw [← hPg, hd', map_zero]

end LanglandsTheory

end
