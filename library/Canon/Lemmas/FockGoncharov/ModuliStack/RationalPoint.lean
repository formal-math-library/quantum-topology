/-
Points over fields of the moduli stack of framed representations.
-/
import Canon.Lemmas.ComplementaryLemmas.Torsor.Cocycle
import Canon.Lemmas.FockGoncharov.ModuliStack.BorelCocycle
import Canon.Lemmas.FockGoncharov.ModuliStack.Generators
import Mathlib.RingTheory.LocalProperties.Basic

/-!
# Points over fields of the moduli stack

A point of the moduli stack `[X̃/PGL_m]` over a field is a torsor with an equivariant map to the
scheme of framed representations.  The flag at a puncture reduces the group of the torsor to the
Borel subgroup, so that the torsor has a rational point by Hilbert's Theorem 90: the point of the
stack is given by a framed representation over the field itself.

## Main results

* `FockGoncharov.gluesPoints_projectiveLinear`: descent for the points of `PGL_m`.
* `FockGoncharov.exists_proj_eq_id`: the rational point of the torsor.
-/

open CategoryTheory Matrix ComplementaryLemmas ComplementaryLemmas.Torsor AlgebraicGeometry.Prestack
open scoped TensorProduct
open Algebra.TensorProduct (includeLeft)

noncomputable section

namespace FramedRepresentation

variable {𝒢 : CommAlgCat.{0} ℚ ⥤ GrpCat.{0}} {ℬ : ∀ R, Subgroup (𝒢.obj R)}
  {hℬ : ∀ {R R'} (f : R ⟶ R'), ℬ R ≤ (ℬ R').comap (𝒢.map f).hom} {g n : ℕ} {J : Type}
  {hole : J → Option (Fin n)} {j : J} {R S : CommAlgCat.{0} ℚ}

/-- The flag `j` of a framed representation is the standard one. -/
def HasStandardFlag (j : J) (s : (pointsFunctor 𝒢 ℬ hℬ g n hole).obj R) : Prop :=
  ∀ p : PrimeSpectrum R, (s.germ p).flag j = QuotientGroup.mk 1

theorem HasStandardFlag.map {s : (pointsFunctor 𝒢 ℬ hℬ g n hole).obj R}
    (hs : HasStandardFlag j s) (f : R ⟶ S) :
    HasStandardFlag j ((pointsFunctor 𝒢 ℬ hℬ g n hole).map f s) := fun p =>
  (congrArg (flagMap (atPrimeMap f p) (hℬ _)) (hs _)).trans
    (congrArg QuotientGroup.mk (map_one (𝒢.map (atPrimeMap f p)).hom))

/-- An element that moves a framed representation with standard flag to another one lies in the
stabiliser of the flag, near every prime. -/
theorem HasStandardFlag.mem {s : (pointsFunctor 𝒢 ℬ hℬ g n hole).obj R} {x : 𝒢.obj R}
    (hs : HasStandardFlag j s) (hs' : HasStandardFlag j (x • s)) (p : PrimeSpectrum R) :
    (𝒢.map (toAtPrime p)).hom x ∈ ℬ _ := by
  have h : (𝒢.map (toAtPrime p)).hom x • (s.germ p).flag j = QuotientGroup.mk 1 := hs' p
  rw [hs p, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq, mul_one] at h
  exact inv_mem_iff.1 h

/-- Over a field every framed representation can be moved to one whose flag `j` is standard. -/
theorem exists_hasStandardFlag_smul (j : J) {L : Type} [Field L] [Algebra ℚ L]
    (s : (pointsFunctor 𝒢 ℬ hℬ g n hole).obj (.of ℚ L)) :
    ∃ x : 𝒢.obj (.of ℚ L), HasStandardFlag j (x • s) := by
  have hu (p : PrimeSpectrum (CommAlgCat.of ℚ L)) (f : CommAlgCat.of ℚ L) (hf : f ∉ p.asIdeal) :
      IsUnit ((𝟙 (CommAlgCat.of ℚ L) : CommAlgCat.of ℚ L ⟶ _).hom f) :=
    isUnit_iff_ne_zero.2 fun h : f = 0 => hf (h ▸ zero_mem _)
  let p₀ : PrimeSpectrum (CommAlgCat.of ℚ L) := (⊥ : PrimeSpectrum L)
  obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective ((s.germ p₀).flag j)
  refine ⟨((𝒢.map (atPrimeLift (𝟙 _) (hu p₀))).hom y)⁻¹, fun p => ?_⟩
  obtain rfl : p₀ = p := Subsingleton.elim (α := PrimeSpectrum L) _ _
  have h : atPrimeLift (𝟙 _) (hu p₀) ≫ toAtPrime p₀ = 𝟙 _ := (cancel_epi (toAtPrime p₀)).1
    (by rw [toAtPrime_atPrimeLift_assoc, Category.id_comp, Category.comp_id])
  have h1 : (𝒢.map (toAtPrime p₀)).hom ((𝒢.map (atPrimeLift (𝟙 _) (hu p₀))).hom y) = y := by
    rw [← ConcreteCategory.comp_apply, ← 𝒢.map_comp, h, 𝒢.map_id]
    rfl
  change (𝒢.map (toAtPrime p₀)).hom _ • (s.germ p₀).flag j = _
  rw [← hy, MulAction.Quotient.smul_mk, map_inv, h1, smul_eq_mul, inv_mul_cancel]

end FramedRepresentation

namespace FockGoncharov

variable {m : ℕ}

/-- An automorphism of the algebra of matrices over `S` that maps the matrices over a subring `R` to
such matrices gives an endomorphism of the algebra of matrices over `R`. -/
theorem MatrixAut.exists_algHom_map {R S : Type*} [CommRing R] [CommRing S] {φ : R →+* S}
    (hφ : Function.Injective φ) (e : MatrixAut m S)
    (h : ∀ x : Matrix (Fin m) (Fin m) R, ∃ y : Matrix (Fin m) (Fin m) R, y.map φ = e (x.map φ)) :
    ∃ f : Matrix (Fin m) (Fin m) R →ₐ[R] Matrix (Fin m) (Fin m) R,
      ∀ x, (f x).map φ = e (x.map φ) := by
  choose f hf using h
  have hi : Function.Injective fun x : Matrix (Fin m) (Fin m) R => x.map φ :=
    Matrix.map_injective hφ
  let F : Matrix (Fin m) (Fin m) R →+* Matrix (Fin m) (Fin m) R :=
    { toFun := f
      map_one' := hi <| by simp [hf]
      map_mul' x y := hi <| by simp [hf, Matrix.map_mul]
      map_zero' := hi <| by simp [hf]
      map_add' x y := hi <| by simp [hf, Matrix.map_add] }
  refine ⟨{ F with commutes' := fun r => hi ?_ }, hf⟩
  have h1 : (algebraMap R (Matrix (Fin m) (Fin m) R) r).map φ = algebraMap S _ (φ r) := by
    rw [algebraMap_eq_diagonal, algebraMap_eq_diagonal, diagonal_map (map_zero φ)]
    rfl
  exact (hf _).trans ((congrArg e h1).trans ((e.commutes _).trans h1.symm))

/-- The points of `PGL_m` glue along faithfully flat maps. -/
theorem gluesPoints_projectiveLinear (m : ℕ) :
    GluesPoints (projectiveLinear m ⋙ forget GrpCat) := by
  intro R S φ hφ (e : MatrixAut m S) he
  have hinj : Function.Injective φ.hom := RingHom.FaithfullyFlat.injective hφ
  have hex (e : MatrixAut m S) (he : ∀ ⦃T : CommAlgCat.{0} ℚ⦄ (a b : S ⟶ T), φ ≫ a = φ ≫ b →
      MatrixAut.map a.hom.toRingHom e = MatrixAut.map b.hom.toRingHom e) :=
    MatrixAut.exists_algHom_map (m := m) (φ := φ.hom.toRingHom) hinj e fun x => by
      have h (i j : Fin m) : e (x.map φ.hom) i j ∈ φ.hom.range :=
        mem_range_of_forall_eq hφ fun T a b hab => by
          have h1 (a : S ⟶ T) : a.hom (e (x.map φ.hom) i j) =
              MatrixAut.map a.hom.toRingHom e (x.map (φ ≫ a).hom) i j :=
            congrFun (congrFun (MatrixAut.map_apply_map a.hom.toRingHom e (x.map φ.hom)).symm i) j
          rw [h1, h1, he a b hab, hab]
      choose y hy using h
      exact ⟨.of y, Matrix.ext hy⟩
  have hi : Function.Injective fun x : Matrix (Fin m) (Fin m) R => x.map φ.hom :=
    Matrix.map_injective hinj
  obtain ⟨f, hf⟩ := hex e he
  obtain ⟨g, hg⟩ := hex e⁻¹ fun T a b hab => by
    rw [map_inv, map_inv]
    exact congrArg _ (he a b hab)
  let e₀ : MatrixAut m R := .ofAlgHom f g
    (AlgHom.ext fun x => hi <| (hf (g x)).trans <| by rw [hg]; exact e.apply_symm_apply _)
    (AlgHom.ext fun x => hi <| (hg (f x)).trans <| by rw [hf]; exact e.symm_apply_apply _)
  refine ⟨e₀, MatrixAut.ext_map φ.hom.toRingHom fun x =>
    (MatrixAut.map_apply_map _ e₀ x).trans (hf x), fun e₁ he₁ => AlgEquiv.ext fun x => hi ?_⟩
  exact ((MatrixAut.map_apply_map φ.hom.toRingHom e₁ x).symm.trans
    (congrArg (fun e : MatrixAut m S => e (x.map φ.hom)) he₁)).trans (hf x).symm

/-- The elements of the Borel subgroup are recognised in the localisations at the primes. -/
theorem MatrixAut.mem_borel_of_forall_atPrime {T : Type*} [CommRing T] {e : MatrixAut m T}
    (h : ∀ p : PrimeSpectrum T, map (algebraMap T (Localization.AtPrime p.asIdeal)) e ∈
      borel m (Localization.AtPrime p.asIdeal)) : e ∈ borel m T := by
  have hx (x : Matrix (Fin m) (Fin m) T) : x.BlockTriangular id ↔ ∀ p : PrimeSpectrum T,
      (x.map (algebraMap T (Localization.AtPrime p.asIdeal))).BlockTriangular id :=
    ⟨fun hx p i j hij => by rw [map_apply, hx hij, map_zero], fun hx i j hij =>
      eq_zero_of_localization _ fun J hJ => hx ⟨J, hJ.isPrime⟩ hij⟩
  intro a
  rw [hx, hx a]
  refine forall_congr' fun p => ?_
  rw [← map_apply_map]
  exact h p _

/-- **A point of the moduli stack over a field is given by a framed representation**: its torsor has
a rational point. -/
theorem exists_proj_eq_id {g n : ℕ} (j : Fin n) {K : Type} [Field K] [Algebra ℚ K]
    (a : QuotientStack (projectiveLinear m) (framedPoints m g n) (.of ℚ K)) :
    ∃ e : a.tot.obj (.of ℚ K), a.proj.app _ e = 𝟙 (CommAlgCat.of ℚ K) := by
  have := a.isTorsor
  obtain ⟨R₁, φ, hφ, e₁, he₁, -⟩ := a.isTorsor.locallyTrivial (.of ℚ K) (𝟙 _)
  algebraize [φ.hom.toRingHom]
  have : Nontrivial R₁ := (RingHom.FaithfullyFlat.injective hφ).nontrivial
  obtain ⟨I, hI⟩ := Ideal.exists_maximal R₁
  let _ : Field (R₁ ⧸ I) := Ideal.Quotient.field I
  have : IsScalarTower ℚ K R₁ := .of_algebraMap_eq fun c => (φ.hom.commutes c).symm
  let q : R₁ ⟶ .of ℚ (R₁ ⧸ I) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ ℚ I)
  have he : a.proj.app _ (a.tot.map q e₁) = toAlg ℚ K (R₁ ⧸ I) :=
    (NatTrans.naturality_apply a.proj q e₁).trans (congrArg (· ≫ q) he₁)
  obtain ⟨y, hy⟩ := FramedRepresentation.exists_hasStandardFlag_smul j
    (a.map.app _ (a.tot.map q e₁))
  refine exists_app_eq_of_cocycle (π := a.proj) (gluesPoints_projectiveLinear m) (R := K)
    (S := R₁ ⧸ I) (𝟙 _) (y • a.tot.map q e₁) ((a.isTorsor.app_smul y _).trans he)
    fun c hc h => ?_
  rw [← a.map_smul] at hy
  have hmap {T : CommAlgCat.{0} ℚ} (f : .of ℚ (R₁ ⧸ I) ⟶ T) := hy.map f
  have hn {T : CommAlgCat.{0} ℚ} (f : .of ℚ (R₁ ⧸ I) ⟶ T) (e : a.tot.obj (.of ℚ (R₁ ⧸ I))) :
      a.map.app T (a.tot.map f e) = (framedPoints m g n).map f (a.map.app _ e) :=
    NatTrans.naturality_apply a.map f e
  simp only [← hn] at hmap
  have hc' := congrArg (a.map.app _) hc
  rw [a.map_smul] at hc'
  have hmem (p) := (hmap (ofAlg ℚ (includeLeft : (R₁ ⧸ I) →ₐ[K] (R₁ ⧸ I) ⊗[K] (R₁ ⧸ I)))).mem
    (hc' ▸ hmap _) p
  exact MatrixAut.exists_map_includeRight_eq_mul (MatrixAut.mem_borel_of_forall_atPrime hmem) h

end FockGoncharov
