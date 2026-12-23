import Canon.Lemmas.LanglandsTheory.DetRatio.GoodOpens
import Canon.Lemmas.LanglandsTheory.DetRatio.RatioCarries
import Canon.Lemmas.LanglandsSpectral.HK.DetTorsion.Cone

/-!
# Ratios on disc squares are carried along maps of algebras

Over a map of disc squares along a map of algebras, with maps of three sides respecting the
lattices and readings whose images span, the ratios of corresponding maps of values are carried
into each other: both sides are compared on small affine opens, which detect elements of top
exterior powers.

## Main results

* `LanglandsTheory.eq_zero_of_openParam_eq_zero`
* `LanglandsTheory.IsSquareRatio.semilinearMap_eq`
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral
open Module DetCohomology.Inclusion

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k]

/-- A scalar vanishing on opens around every point vanishes. -/
theorem eq_zero_of_openParam_eq_zero {R : CommAlgCat.{u} k} {ι : Type*}
    (Wi : ι → (testScheme R).left.affineOpens) (hW : ∀ x, ∃ i, x ∈ (Wi i).1) {r : R}
    (hr : ∀ i, openParam R (Wi i) r = 0) : r = 0 := by
  let A := CommRingCat.of R
  have h : (Scheme.ΓSpecIso A).inv r = 0 := by
    refine TopCat.Sheaf.eq_of_locally_eq' (Spec A).sheaf (fun i => (Wi i).1) ⊤
      (fun i => homOfLE le_top) (fun x _ => ?_) _ _ fun i => (hr i).trans (map_zero _).symm
    obtain ⟨i, hi⟩ := hW x
    exact Opens.mem_iSup.2 ⟨i, hi⟩
  have h' := congrArg (Scheme.ΓSpecIso A).hom h
  rwa [Iso.inv_hom_id_apply, map_zero] at h'

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {R R' : CommAlgCat.{u} k} {ν : R ⟶ R'}
  {c : DiscSquare H (X ⊗ testScheme R)} {c' : DiscSquare H (X ⊗ testScheme R')}
  {h : DiscSquare.Hom (testHom ν) c c'} {E F G : c.Side} {E' F' G' : c'.Side}
  {gE : DiscSquare.Side.Hom h E E'} {gF : DiscSquare.Side.Hom h F F'}
  {gG : DiscSquare.Side.Hom h G G'} {M M₁ M₂ M' M₁' M₂' : ℕ}
  {hF : E.IsLattice F (adjointComodule k H) M M₁} {hG : E.IsLattice G (adjointComodule k H) M M₂}
  {hF' : E'.IsLattice F' (adjointComodule k H) M' M₁'}
  {hG' : E'.IsLattice G' (adjointComodule k H) M' M₂'}
  {U₀ U₁ : X.left.affineOpens}
  {T T₁ T' T₁' : Type u} [AddCommGroup T] [Module R T] [AddCommGroup T₁] [Module R T₁]
  [AddCommGroup T'] [Module R' T'] [AddCommGroup T₁'] [Module R' T₁']
  {q : ∀ W : (testScheme R).left.affineOpens,
    T →ₛₗ[openParam R W] ClassModule c E F (adjointComodule k H) M W}
  {q₁ : ∀ W : (testScheme R).left.affineOpens,
    T₁ →ₛₗ[openParam R W] ClassModule c E G (adjointComodule k H) M W}
  {q' : ∀ W : (testScheme R').left.affineOpens,
    T' →ₛₗ[openParam R' W] ClassModule c' E' F' (adjointComodule k H) M' W}
  {q₁' : ∀ W : (testScheme R').left.affineOpens,
    T₁' →ₛₗ[openParam R' W] ClassModule c' E' G' (adjointComodule k H) M' W}
  {π : T →ₛₗ[ν.hom.toRingHom] T'} {π₁ : T₁ →ₛₗ[ν.hom.toRingHom] T₁'}

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The images of a spanning map of readings span the classes on every open. -/
theorem span_range_reading (hL : E'.IsLattice F' (adjointComodule k H) M' M₁')
    (hq' : IsClassReading q') (hs : Submodule.span R' (Set.range π) = ⊤)
    (W : (testScheme R').left.affineOpens) :
    Submodule.span Γ((testScheme R').left, W.1) (Set.range fun t => q' W (π t)) = ⊤ := by
  refine top_unique ((hq'.isBaseChangeMap hL W).span_range.ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨t', rfl⟩
  induction hs.ge (Submodule.mem_top (x := t')) using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨t, rfl⟩ := ht
    exact Submodule.subset_span ⟨t, rfl⟩
  | zero => simp
  | add a b _ _ ha hb => simpa using add_mem ha hb
  | smul r a _ ha =>
    show q' W (r • a) ∈ _
    rw [map_smulₛₗ]
    exact Submodule.smul_mem _ _ ha

variable [Module.Finite R T] [Module.Projective R T] [Module.Finite R T₁] [Module.Projective R T₁]
  [Module.Finite R' T'] [Module.Projective R' T'] [Module.Finite R' T₁'] [Module.Projective R' T₁']
  {L : StackLine (bunStack X (hopfGroup k H))} (hcov : U₀.1 ⊔ U₁.1 = ⊤) (ev : DetEval L U₀ U₁)
  {a : L.module (sideObj F) →ₗ[R] L.module (sideObj G)}
  {a' : L.module (sideObj F') →ₗ[R'] L.module (sideObj G')} {n : ℕ}
  {φ : ⋀[R]^n T →ₗ[R] ⋀[R]^n T₁} {φ' : ⋀[R']^n T' →ₗ[R'] ⋀[R']^n T₁'}

set_option maxHeartbeats 800000 in -- classes and complexes on both bases
/-- **Base change of ratios.** -/
theorem IsSquareRatio.semilinearMap_eq (hgF : IsLatticeHom gE gF (adjointComodule k H) hF hF')
    (hgG : IsLatticeHom gE gG (adjointComodule k H) hG hG')
    (hT : ∀ p, rankAtStalk (R := R) T p = n) (hT₁ : ∀ p, rankAtStalk (R := R) T₁ p = n)
    (hT' : ∀ p, rankAtStalk (R := R') T' p = n) (hT₁' : ∀ p, rankAtStalk (R := R') T₁' p = n)
    (hq : IsClassReading q) (hq₁ : IsClassReading q₁) (hq' : IsClassReading q')
    (hq₁' : IsClassReading q₁') (hπ : IsReadingMap gF q q' π) (hπ₁ : IsReadingMap gG q₁ q₁' π₁)
    (hs : Submodule.span R' (Set.range π) = ⊤) (hs₁ : Submodule.span R' (Set.range π₁) = ⊤)
    (ha : L.Carries (sideMap gF) (sideMap gG) a a')
    (hφ : IsSquareRatio hcov ev hF hG q q₁ n a φ)
    (hφ' : IsSquareRatio hcov ev hF' hG' q' q₁' n a' φ') (z : ⋀[R]^n T) :
    φ' (semilinearMap ν.hom.toRingHom n π z) = semilinearMap ν.hom.toRingHom n π₁ (φ z) := by
  have key : ∀ x' : (testScheme R').left, ∃ W' : (testScheme R').left.affineOpens, x' ∈ W'.1 ∧
      semilinearMap (openParam R' W') n (q₁' W') (φ' (semilinearMap ν.hom.toRingHom n π z)) =
        semilinearMap (openParam R' W') n (q₁' W')
          (semilinearMap ν.hom.toRingHom n π₁ (φ z)) := fun x' => by
    let x := (testHom ν).left x'
    obtain ⟨V, hxV, hV⟩ := exists_open_classBasis hF hq hT x
    obtain ⟨V₁, hxV₁, hV₁⟩ := exists_open_classBasis hG hq₁ hT₁ x
    obtain ⟨P, hxP, hP⟩ := exists_open_pairRes hcov F x
    obtain ⟨P₁, hxP₁, hP₁⟩ := exists_open_pairRes hcov G x
    obtain ⟨V', hxV', hV'⟩ := exists_open_classBasis hF' hq' hT' x'
    obtain ⟨V₁', hxV₁', hV₁'⟩ := exists_open_classBasis hG' hq₁' hT₁' x'
    obtain ⟨W, hxW, hW⟩ := exists_affine_le (show x ∈ V ⊓ V₁ ⊓ P ⊓ P₁ from
      ⟨⟨⟨hxV, hxV₁⟩, hxP⟩, hxP₁⟩)
    obtain ⟨W', hxW', hW'⟩ := exists_affine_le (show x' ∈ (testHom ν).left ⁻¹ᵁ W.1 ⊓ V' ⊓ V₁' from
      ⟨⟨hxW, hxV'⟩, hxV₁'⟩)
    obtain ⟨β⟩ := hV W (hW.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))
    obtain ⟨β₁⟩ := hV₁ W (hW.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
    obtain ⟨b⟩ := hP W (hW.trans (inf_le_left.trans inf_le_right))
    obtain ⟨b₁⟩ := hP₁ W (hW.trans inf_le_right)
    obtain ⟨γ₀⟩ := hV' W' (hW'.trans (inf_le_left.trans inf_le_right))
    obtain ⟨γ₁₀⟩ := hV₁' W' (hW'.trans inf_le_right)
    have hWW : W'.1 ≤ (testHom ν).left ⁻¹ᵁ W.1 := hW'.trans (inf_le_left.trans inf_le_left)
    obtain ⟨r⟩ := exists_res_of_classes (latticeClasses hcov hF) b β
    obtain ⟨γ, hγ⟩ := hπ.exists_basis_classMap hcov hq hq' hgF hWW
      (span_range_reading hF' hq' hs W') β γ₀
    obtain ⟨γ₁, hγ₁⟩ := hπ₁.exists_basis_classMap hcov hq₁ hq₁' hgG hWW
      (span_range_reading hG' hq₁' hs₁ W') β₁ γ₁₀
    refine ⟨W', hxW', hφ.semilinearMap_open hcov ev hgF hgG hq hq₁ hq' hq₁' hπ hπ₁ ha hφ' hWW
      β β₁ γ γ₁ hγ hγ₁ r b b₁ ?_ z⟩
    have e := congrArg (Submodule.map (_root_.DetCohomology.detLineEquiv b).toLinearMap)
      (ev.span_range_eval (sidePoint F) W)
    rw [Submodule.map_span, Submodule.map_top, LinearEquiv.range, ← Set.range_comp] at e
    exact e
  choose Wi hxi hi using key
  exact eq_of_forall_semilinearMap_eq hT₁' (fun x' => q₁' (Wi x'))
    (fun x' => hq₁'.isBaseChangeMap hG' (Wi x'))
    (fun _ hr => eq_zero_of_openParam_eq_zero Wi (fun x' => ⟨x', hxi x'⟩) hr) hi

end LanglandsTheory

end
