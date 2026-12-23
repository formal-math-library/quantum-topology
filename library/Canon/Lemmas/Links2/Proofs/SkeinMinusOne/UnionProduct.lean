import Canon.Bridge.Proofs.Skein.Union
import Canon.Lemmas.Links2.Proofs.SkeinMinusOne.Module
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Skein.Stack
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.AvoidingBox
import Canon.Skein.UnionProduct

/-!
# The product under disjoint union

The proofs call a bilinear product on a module in which framed links have classes a union product
if the product of the classes of two disjoint links is the class of their union.  The official
`Skein.SkeinModule.IsUnionProduct` asks for this law and for a commutative algebra whose unit is the
class of the empty link.  In an oriented three-manifold without boundary the two notions agree for
every bilinear product on the skein module, over every ring and at every parameter: since two links
can be moved apart, the law of disjoint unions determines the product and makes it a commutative
algebra.

## Main results

* `Published2.Links.SkeinMinusOne.isUnionProduct_iff`: the two notions agree on every module that is
  isomorphic to the official skein module.
* `Published2.Links.SkeinMinusOne.isUnionProduct_mk_iff`: the case of the skein module of the
  proofs.
* `Published2.Links.SkeinMinusOne.isUnionProduct_minusOne_iff`: the case of their skein module at
  `A = -1`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.SkeinMinusOne

open _root_.Skein _root_.Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M] [BoundarylessManifold I M]
  (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)
  {R : Type*} [CommRing R] {A : Rˣ}

/-- The bilinear product on a module, carried to an isomorphic module. -/
def transport {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (e : V ≃ₗ[R] W) (μ : V →ₗ[R] V →ₗ[R] V) : W →ₗ[R] W →ₗ[R] W :=
  (μ.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap).compr₂ e.toLinearMap

@[simp]
theorem transport_apply {V W : Type*} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (e : V ≃ₗ[R] W) (μ : V →ₗ[R] V →ₗ[R] V) (x y : W) :
    transport e μ x y = e (μ (e.symm x) (e.symm y)) :=
  rfl

omit [SecondCountableTopology M] [BoundarylessManifold I M] [FiniteDimensional ℝ E] [T2Space M] in
/-- The cores of annuli lie in the annuli. -/
theorem image_bandLink_subset {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandGerm I b) :
    (bandLink hb).image ⊆ bandSet b := by
  intro x hx
  obtain ⟨i, t, rfl⟩ := Canon.FramedLink.mem_image.1 hx
  exact mem_bandSet b i (t := 0) (by simp)

omit [SecondCountableTopology M] [BoundarylessManifold I M] in
/-- Disjoint unions of annuli come from disjoint unions of framed curves. -/
theorem exists_union {K K' K'' : FramedLink I M} (hd : Disjoint (K : Set M) (K' : Set M))
    (hu : (K'' : Set M) = (K : Set M) ∪ (K' : Set M)) :
    ∃ (L L' : Canon.FramedLink I M) (h : Disjoint L.image L'.image),
      linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) K ∧
      linkClass L' = Quotient.mk (FramedLink.isotopySetoid I M) K' ∧
      linkClass (L.union L' h) = Quotient.mk (FramedLink.isotopySetoid I M) K'' := by
  obtain ⟨n, b, hb, hK⟩ := K.exists_bands
  obtain ⟨n', b', hb', hK'⟩ := K'.exists_bands
  have hdb : Disjoint (bandSet b) (bandSet b') := hK ▸ hK' ▸ hd
  have hof := isGermOf_bandLink hb.isBandGerm
  have hof' := isGermOf_bandLink hb'.isBandGerm
  have h := hdb.mono (image_bandLink_subset hb.isBandGerm) (image_bandLink_subset hb'.isBandGerm)
  refine ⟨bandLink hb.isBandGerm, bandLink hb'.isBandGerm, h,
    (linkClass_eq_germClass hof).trans (germClass_eq_of_isBandFamily hb K hK),
    (linkClass_eq_germClass hof').trans (germClass_eq_of_isBandFamily hb' K' hK'),
    (linkClass_eq_germClass (hof.union hof' h)).trans
      (germClass_eq_of_isBandFamily (hb.append hb' hdb) K'' ?_)⟩
  rw [bandSet_append, ← hK, ← hK']
  exact hu

variable {V : Type*} [AddCommGroup V] [Module R V] {cls : Canon.FramedLink I M → V}
  (e : V ≃ₗ[R] SkeinModule o R A)
  (he : ∀ (L : Canon.FramedLink I M) (U : FramedLink I M),
    linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) U →
      e (cls L) = SkeinModule.mk o R A U)
  (μ : V →ₗ[R] V →ₗ[R] V)

omit [SecondCountableTopology M] in
include hE he in
/-- **The product under disjoint union.**  Let a module in which framed links have classes be
isomorphic to the skein module of an oriented three-manifold without boundary, the class of a link
going to the official class of the annuli around it.  A bilinear product on the module is a union
product exactly if the isomorphism makes it the official product under disjoint union. -/
theorem isUnionProduct_iff :
    Canon.IsUnionProduct cls μ ↔ SkeinModule.IsUnionProduct (transport e μ) := by
  constructor
  · intro hμ
    have hiso {L L' : Canon.FramedLink I M} (h : L.IsIsotopic L') : cls L = cls L' := by
      obtain ⟨U, hU⟩ := Quotient.exists_rep (linkClass L)
      exact e.injective ((he _ U hU.symm).trans
        (he _ U ((linkClass_eq_of_isIsotopic h).symm.trans hU.symm)).symm)
    have hun : ∀ (L L' : Canon.FramedLink I M) (h : Disjoint L.image L'.image),
        μ (cls L) (cls L') = cls (L.union L' h) := fun L L' h =>
      hμ L L' _ (L.isDisjointUnion_union L' h)
    have hrep : ∀ U : FramedLink I M, ∃ L, e.symm (SkeinModule.mk o R A U) = cls L := fun U => by
      obtain ⟨L, hL⟩ := exists_linkClass_eq (Quotient.mk (FramedLink.isotopySetoid I M) U)
      exact ⟨L, e.symm_apply_eq.2 (he L U hL).symm⟩
    have hofficial : ∀ U U' U'' : FramedLink I M, Disjoint (U : Set M) (U' : Set M) →
        (U'' : Set M) = (U : Set M) ∪ (U' : Set M) →
          transport e μ (SkeinModule.mk o R A U) (SkeinModule.mk o R A U') =
            SkeinModule.mk o R A U'' := fun U U' U'' hd hu => by
      obtain ⟨L, L', h, h1, h2, h3⟩ := exists_union hd hu
      rw [← he L U h1, ← he L' U' h2, ← he _ U'' h3, transport_apply, e.symm_apply_apply,
        e.symm_apply_apply, hun]
    have hcomm : ∀ x y, transport e μ x y = transport e μ y x := by
      have key : transport e μ = (transport e μ).flip := SkeinModule.hom_ext o R A fun U =>
        SkeinModule.hom_ext o R A fun U' => by
          obtain ⟨a, ha⟩ := hrep U
          obtain ⟨b, hb⟩ := hrep U'
          obtain ⟨b', hbb, -, hd⟩ := Canon.Skein.exists_isIsotopic_avoiding hE b
            (fun _ : Unit => a) isOpen_univ (subset_univ _)
          rw [LinearMap.flip_apply, transport_apply, transport_apply, ha, hb, hiso hbb,
            hun a b' (hd ()).symm, hun b' a (hd ())]
          exact congrArg e (hiso (.rel _ _ (Canon.FramedLink.union_comm_isotopyStep _ _ _)))
      exact fun x y => LinearMap.congr_fun (LinearMap.congr_fun key x) y
    have hone : ∀ x, transport e μ (SkeinModule.mk o R A ∅) x = x := by
      have key : transport e μ (SkeinModule.mk o R A ∅) = LinearMap.id :=
        SkeinModule.hom_ext o R A fun U => hofficial ∅ U U (by simp) (by simp)
      exact fun x => LinearMap.congr_fun key x
    have hassoc : ∀ x y z, transport e μ (transport e μ x y) z =
        transport e μ x (transport e μ y z) := fun x y z => by
      induction x using SkeinModule.induction_on with
      | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
      | hsmul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]
      | hmk U =>
      induction y using SkeinModule.induction_on with
      | hadd y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
      | hsmul r y hy => simp only [map_smul, LinearMap.smul_apply, hy]
      | hmk U' =>
      induction z using SkeinModule.induction_on with
      | hadd z z' hz hz' => simp only [map_add, hz, hz']
      | hsmul r z hz => simp only [map_smul, hz]
      | hmk U'' =>
      obtain ⟨a, ha⟩ := hrep U
      obtain ⟨b, hb⟩ := hrep U'
      obtain ⟨c, hc⟩ := hrep U''
      obtain ⟨b', hbb, -, hdb⟩ := Canon.Skein.exists_isIsotopic_avoiding hE b
        (fun _ : Unit => a) isOpen_univ (subset_univ _)
      obtain ⟨c', hcc, -, hdc⟩ := Canon.Skein.exists_isIsotopic_avoiding hE c
        (fun t : Bool => bif t then a else b') isOpen_univ (subset_univ _)
      have h : Disjoint (a.union b' (hdb ()).symm).image c'.image := by
        rw [Canon.FramedLink.image_union]
        exact (hdc true).symm.union_left (hdc false).symm
      have h' : Disjoint a.image (b'.union c' (hdc false).symm).image := by
        rw [Canon.FramedLink.image_union]
        exact (hdb ()).symm.union_right (hdc true).symm
      simp only [transport_apply, e.symm_apply_apply, ha, hb, hc, hiso hbb, hiso hcc]
      rw [hun a b' (hdb ()).symm, hun b' c' (hdc false).symm, hun _ c' h, hun a _ h']
      exact congrArg e (hiso (Canon.FramedLink.union_assoc _ _ _ _ _ _ _))
    let ring : CommRing (SkeinModule o R A) :=
      { (inferInstance : AddCommGroup (SkeinModule o R A)) with
        mul := fun x y => transport e μ x y
        one := SkeinModule.mk o R A ∅
        left_distrib := fun x y z => map_add (transport e μ x) y z
        right_distrib := fun x y z => LinearMap.map_add₂ (transport e μ) x y z
        zero_mul := fun x => LinearMap.map_zero₂ (transport e μ) x
        mul_zero := fun x => map_zero (transport e μ x)
        mul_assoc := hassoc
        one_mul := hone
        mul_one := fun x => (hcomm x _).trans (hone x)
        mul_comm := hcomm }
    let alg : Algebra R (SkeinModule o R A) :=
      Algebra.ofModule (fun r x y => LinearMap.map_smul₂ (transport e μ) r x y)
        fun r x y => map_smul (transport e μ x) r y
    exact ⟨SkeinModule o R A, ring, alg, LinearEquiv.refl R (SkeinModule o R A),
      ⟨rfl, fun U U' U'' hd hu => (hofficial U U' U'' hd hu).symm⟩, fun _ _ => rfl⟩
  · rintro ⟨W, _, _, f, hf, hmul⟩ L₁ L₂ L h
    obtain ⟨U₁, U₂, h1, h2, -, -, hd, hu⟩ := linkClass_union h.1
      (fun _ _ => BoundarylessManifold.isInteriorPoint)
      (fun _ _ => BoundarylessManifold.isInteriorPoint) isOpen_univ isOpen_univ (subset_univ _)
      (subset_univ _)
    have hL : linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) (U₁.union U₂) :=
      (linkClass_eq_of_isIsotopic
        ((Canon.FramedLink.isDisjointUnion_union L₁ L₂ h.1).isIsotopic h)).symm.trans hu
    refine e.injective (f.injective ?_)
    have key := hmul (e (cls L₁)) (e (cls L₂))
    rw [transport_apply, e.symm_apply_apply, e.symm_apply_apply] at key
    rw [key, he L₁ U₁ h1, he L₂ U₂ h2, he L _ hL]
    exact (hf.2 U₁ U₂ _ hd (FramedLink.coe_union hd)).symm

/-- The case of the skein module of the proofs over a ring `R` at a unit `A`. -/
theorem isUnionProduct_mk_iff (μ : Canon.SkeinModule o.toOther R A →ₗ[R]
      Canon.SkeinModule o.toOther R A →ₗ[R] Canon.SkeinModule o.toOther R A) :
    Canon.IsUnionProduct (Canon.SkeinModule.mk o.toOther R A) μ ↔
      SkeinModule.IsUnionProduct (transport (skeinModuleEquiv o hE R A) μ) :=
  isUnionProduct_iff o hE _ (skeinModuleEquiv_mk o hE R A) μ

/-- The case of the skein module of the proofs at `A = -1`. -/
theorem isUnionProduct_minusOne_iff (μ : Canon.SkeinModuleAtMinusOne o.toOther →ₗ[ℂ]
      Canon.SkeinModuleAtMinusOne o.toOther →ₗ[ℂ] Canon.SkeinModuleAtMinusOne o.toOther) :
    Canon.IsUnionProduct (Canon.SkeinModuleAtMinusOne.mk o.toOther) μ ↔
      SkeinModule.IsUnionProduct (A := -1) (o := o) (transport (moduleEquiv o hE) μ) :=
  isUnionProduct_iff o hE (A := -1) _ (moduleEquiv_mk o hE) μ

end Published2.Links.SkeinMinusOne
