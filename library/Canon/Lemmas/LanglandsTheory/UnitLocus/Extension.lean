import Canon.DerivedGeometry.SchemePoints
import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# Extending sections of affine schemes of finite type

Let `p : T ⟶ Spec S` be affine and locally of finite type and `g` a point of `T` over an
`S`-algebra `K`.  Along a change `S → S'`, `K → K'` with `S' → K'` injective, `g` comes from a
point over `S'` exactly when the images in `K'` of finitely many elements of `K` lie in `S'`.

## Main results

* `LanglandsTheory.UnitLocus.exists_extension_coordinates`: the finitely many elements.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry LanglandsStatement

noncomputable section

namespace LanglandsTheory.UnitLocus

variable {k : Type u} [CommRing k]

/-- An affine scheme over a ring is the spectrum of an algebra. -/
theorem exists_iso_testScheme (T : Over (Spec (CommRingCat.of k))) [IsAffine T.left] :
    ∃ A : CommAlgCat.{u} k, Nonempty (T ≅ testScheme A) := by
  let f := (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ T.hom.appTop
  let _ : Algebra k Γ(T.left, ⊤) := f.hom.toAlgebra
  refine ⟨CommAlgCat.of k Γ(T.left, ⊤), ⟨Over.isoMk T.left.isoSpec ?_⟩⟩
  show T.left.isoSpec.hom ≫ Spec.map f = T.hom
  rw [Scheme.isoSpec_hom, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
    ← Scheme.isoSpec_hom (Spec (CommRingCat.of k)), ← Scheme.isoSpec_Spec_inv, Iso.hom_inv_id,
    Category.comp_id]

/-- A map into a ring that has finitely many generators in an injectively included subalgebra
factors through it. -/
theorem exists_factor_iff {S A K S' K' : CommAlgCat.{u} k} (a : S ⟶ A) (G : Finset A)
    (hG : letI := a.hom.toRingHom.toAlgebra
      Algebra.adjoin S (G : Set A) = ⊤)
    (j : S ⟶ K) (g : A ⟶ K) (hg : a ≫ g = j) {φ : S ⟶ S'} {ψ : K ⟶ K'} {j' : S' ⟶ K'}
    (hj : j ≫ ψ = φ ≫ j') (hinj : Function.Injective j'.hom) :
    (∃ s : A ⟶ S', a ≫ s = φ ∧ s ≫ j' = g ≫ ψ) ↔
      ∀ h ∈ G, ψ.hom (g.hom h) ∈ Set.range j'.hom := by
  let _ := a.hom.toRingHom.toAlgebra
  refine ⟨fun ⟨s, _, hs⟩ h _ => ⟨s.hom h, DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom hs) h⟩,
    fun hG' => ?_⟩
  let F : A →+* K' := (g ≫ ψ).hom.toRingHom
  have ha : ∀ x, F (a.hom x) = j'.hom (φ.hom x) := fun x => by
    have : a ≫ g ≫ ψ = φ ≫ j' := by rw [← Category.assoc, hg, hj]
    exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom this) x
  have hmem : ∀ x : A, F x ∈ j'.hom.range := fun x => by
    have hx : x ∈ Algebra.adjoin S (G : Set A) := hG ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨z, hz⟩ := hG' y hy
      exact ⟨z, hz⟩
    | algebraMap r => exact ⟨φ.hom r, (ha r).symm⟩
    | add y z _ _ hy hz =>
      rw [map_add]
      exact add_mem hy hz
    | mul y z _ _ hy hz =>
      rw [map_mul]
      exact mul_mem hy hz
  let e := AlgEquiv.ofInjective j'.hom hinj
  let s : A ⟶ S' := CommAlgCat.ofHom
    (e.symm.toAlgHom.comp ((g ≫ ψ).hom.codRestrict j'.hom.range hmem))
  have hs : ∀ x, j'.hom (s.hom x) = F x := fun x =>
    congrArg Subtype.val (e.apply_symm_apply ⟨F x, hmem x⟩)
  refine ⟨s, CommAlgCat.hom_ext (AlgHom.ext fun x => hinj ((hs _).trans (ha x))),
    CommAlgCat.hom_ext (AlgHom.ext hs)⟩

/-- **Extension of points of affine schemes of finite type.**  A point `g` over `K` of a scheme
affine and of finite type over `Spec S` has finitely many coordinates in `K`, and along any change
of algebras it extends exactly when they do. -/
theorem exists_extension_coordinates {S K : CommAlgCat.{u} k} {T : Over (Spec (CommRingCat.of k))}
    (p : T ⟶ testScheme S) [IsAffineHom p.left] [LocallyOfFiniteType p.left] (j : S ⟶ K)
    (g : testScheme K ⟶ T) (hg : g ≫ p = testHom j) :
    ∃ t : Finset K, ∀ (S' K' : CommAlgCat.{u} k) (φ : S ⟶ S') (ψ : K ⟶ K') (j' : S' ⟶ K'),
      j ≫ ψ = φ ≫ j' → Function.Injective j'.hom →
        ((∃ s : testScheme S' ⟶ T, s ≫ p = testHom φ ∧ testHom j' ≫ s = testHom ψ ≫ g) ↔
          ∀ x ∈ t, ψ.hom x ∈ Set.range j'.hom) := by
  classical
  have : IsAffine T.left := isAffine_of_isAffineHom p.left
  obtain ⟨A, ⟨e⟩⟩ := exists_iso_testScheme T
  let F := algSpec.fullyFaithful (R := CommRingCat.of k)
  let a : S ⟶ A := (F.preimage (e.inv ≫ p)).unop
  let g₀ : A ⟶ K := (F.preimage (g ≫ e.hom)).unop
  have ha : testHom a = e.inv ≫ p := F.map_preimage _
  have hg₀ : testHom g₀ = g ≫ e.hom := F.map_preimage _
  have hinjective : ∀ {R R' : CommAlgCat.{u} k} {f f' : R ⟶ R'}, testHom f = testHom f' → f = f' :=
    fun h => congrArg Quiver.Hom.unop (F.map_injective h :)
  have hag : a ≫ g₀ = j := hinjective (by
    rw [PuncturedDiscData.testHom_comp, ha, hg₀, Category.assoc, e.hom_inv_id_assoc, hg])
  have hfin : a.hom.toRingHom.FiniteType := by
    have : LocallyOfFiniteType (testHom a).left := by
      rw [ha, Over.comp_left]
      have : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget _).map e.inv))
      exact MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 this
  let _ := a.hom.toRingHom.toAlgebra
  obtain ⟨G, hG⟩ := hfin.out
  refine ⟨G.image g₀.hom, fun S' K' φ ψ j' hj hinj => ?_⟩
  rw [Finset.forall_mem_image, ← exists_factor_iff a G hG j g₀ hag hj hinj]
  constructor
  · rintro ⟨s, hsp, hsg⟩
    obtain ⟨s₀, hs₀⟩ : ∃ s₀ : A ⟶ S', testHom s₀ = s ≫ e.hom :=
      ⟨(F.preimage (s ≫ e.hom)).unop, F.map_preimage _⟩
    refine ⟨s₀, hinjective ?_, hinjective ?_⟩
    · rw [PuncturedDiscData.testHom_comp, ha, hs₀, Category.assoc, e.hom_inv_id_assoc, hsp]
    · rw [PuncturedDiscData.testHom_comp, PuncturedDiscData.testHom_comp, hs₀, hg₀,
        ← Category.assoc, hsg, Category.assoc]
  · rintro ⟨s₀, h₁, h₂⟩
    refine ⟨testHom s₀ ≫ e.inv, ?_, ?_⟩
    · rw [Category.assoc, ← ha, ← PuncturedDiscData.testHom_comp, h₁]
    · rw [← Category.assoc, ← PuncturedDiscData.testHom_comp, h₂, PuncturedDiscData.testHom_comp,
        hg₀, Category.assoc, Category.assoc, e.hom_inv_id, Category.comp_id]

end LanglandsTheory.UnitLocus
