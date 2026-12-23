import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TotallySplit

/-!
# Points of split algebras

Let `S` be an étale `R`-algebra that is isomorphic to `T^n` after base change to an `R`-algebra `T`.
The `n` homomorphisms from `S` to `T` give all homomorphisms from `S` to a domain over `T`. So two
morphisms from a scheme to `Spec T` over `R` give the same morphisms to `Spec S`, locally and up to
a permutation.

## Main definitions

* `splitHom`: the homomorphisms from `S` to `T`.

## Main results

* `exists_tensorProduct_algEquiv_fun`: finite étale algebras split over an étale covering.
* `exists_opens_comp_splitHom_eq`: the morphisms from `T` are unique, locally and up to a
  permutation.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- A finite étale algebra over a ring with connected spectrum splits over a faithfully flat étale
algebra. -/
theorem exists_tensorProduct_algEquiv_fun (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.Etale R S] [Module.Finite R S] [PreconnectedSpace (PrimeSpectrum R)] :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra R T) (n : ℕ), Algebra.Etale R T ∧
      Module.FaithfullyFlat R T ∧ Nonempty (T ⊗[R] S ≃ₐ[T] Fin n → T) := by
  have : Module.FinitePresentation R S := .of_finite_of_finitePresentation _ _
  obtain ⟨n, hn⟩ := (Module.isLocallyConstant_rankAtStalk (R := R) (M := S)).exists_eq_const
  obtain ⟨T, _, _, _, _, _, h⟩ := Algebra.IsFiniteSplit.exists_tensorProduct_of_etale hn
  exact ⟨T, _, _, _, ‹_›, ‹_›, h.nonempty_algEquiv_fun.choose_spec⟩

section

variable {R S T K : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
  [CommRing K] [IsDomain K] [Algebra R K] {n : ℕ} (e : T ⊗[R] S ≃ₐ[T] Fin n → T)

/-- The homomorphisms given by a splitting of an algebra. -/
noncomputable def splitHom (i : Fin n) : S →ₐ[R] T :=
  (((Pi.evalAlgHom T (fun _ : Fin n ↦ T) i).comp e.toAlgHom).restrictScalars R).comp
    Algebra.TensorProduct.includeRight

variable (b : T →ₐ[R] K)

/-- Every homomorphism from `S` to a domain over `T` is given by one of the homomorphisms from `S`
to `T`. -/
theorem exists_eq_comp_splitHom (ψ : S →ₐ[R] K) : ∃ i, ψ = b.comp (splitHom e i) := by
  let Φ := Algebra.TensorProduct.lift b ψ fun _ _ ↦ Commute.all _ _
  have hΦ (t : T) (v : Fin n → T) : Φ (e.symm (t • v)) = b t * Φ (e.symm v) := by
    rw [map_smul, Algebra.smul_def, map_mul]
    simp [Φ, Algebra.TensorProduct.algebraMap_apply]
  obtain ⟨i, hi⟩ : ∃ i, Φ (e.symm (Pi.single i 1)) ≠ 0 := by
    by_contra! h
    have : Φ (e.symm (∑ i, Pi.single i 1)) = 0 := by simp [h]
    rw [Finset.univ_sum_single (fun _ ↦ (1 : T))] at this
    exact one_ne_zero ((map_one (Φ.comp (e.symm.toAlgHom.restrictScalars R))).symm.trans this)
  refine ⟨i, AlgHom.ext fun x ↦ mul_right_cancel₀ hi ?_⟩
  have h₁ : ψ x = Φ (e.symm (e (1 ⊗ₜ x))) := by simp [Φ]
  rw [h₁, ← map_mul, ← map_mul]
  have h₂ : e (1 ⊗ₜ x) * Pi.single i 1 = e (1 ⊗ₜ x) i • Pi.single i 1 := by
    ext j
    obtain rfl | h := eq_or_ne j i <;> simp [*]
  rw [h₂, hΦ]
  rfl

/-- The homomorphisms from `S` to `T` stay different after composition with a homomorphism to a
domain. -/
theorem injective_comp_splitHom : Function.Injective fun i ↦ b.comp (splitHom e i) := by
  intro i j h
  by_contra hij
  have h₁ (z : T ⊗[R] S) : b (e z i) = b (e z j) := by
    induction z with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul t x =>
      have h₂ (k : Fin n) : e (t ⊗ₜ x) k = t * splitHom e k x := by
        rw [← mul_one t, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul]
        simp [splitHom]
      rw [h₂, h₂, map_mul, map_mul]
      exact congrArg (b t * ·) (DFunLike.congr_fun h x)
  simpa [hij, Ne.symm hij] using h₁ (e.symm (Pi.single i 1))

/-- Two homomorphisms from `T` to a domain give the same homomorphisms from `S`, up to a
permutation. -/
theorem exists_perm_comp_splitHom (a : T →ₐ[R] K) :
    ∃ π : Equiv.Perm (Fin n), ∀ i, a.comp (splitHom e i) = b.comp (splitHom e (π i)) := by
  choose π hπ using fun i ↦ exists_eq_comp_splitHom e b (a.comp (splitHom e i))
  have : Function.Injective π := fun i j h ↦
    injective_comp_splitHom e a ((hπ i).trans (h ▸ (hπ j).symm))
  exact ⟨.ofBijective π (Finite.injective_iff_bijective.1 this), hπ⟩

end

set_option backward.isDefEq.respectTransparency false in
/-- Morphisms to an unramified scheme that agree at a point agree near the point. -/
theorem exists_opens_comp_eq {X Y Z : Scheme.{u}} {f : Y ⟶ X} [FormallyUnramified f]
    [LocallyOfFiniteType f] {g h : Z ⟶ Y} (w : g ≫ f = h ≫ f) {x : Z}
    (hx : Z.fromSpecResidueField x ≫ g = Z.fromSpecResidueField x ≫ h) :
    ∃ O : Z.Opens, x ∈ O ∧ O.ι ≫ g = O.ι ≫ h := by
  let t := pullback.lift g h w
  have ht : Z.fromSpecResidueField x ≫ t =
      (Z.fromSpecResidueField x ≫ g) ≫ pullback.diagonal f := by
    refine pullback.hom_ext ?_ ?_
    · simp [t]
    · simp [t, hx]
  refine ⟨t ⁻¹ᵁ (pullback.diagonal f).opensRange, ?_, ?_⟩
  · have := congrArg (fun φ : Spec (Z.residueField x) ⟶ _ ↦ φ (IsLocalRing.closedPoint _)) ht
    simp only [Scheme.Hom.comp_apply _ t, Scheme.fromSpecResidueField_apply] at this
    exact ⟨_, this.symm⟩
  · let O := t ⁻¹ᵁ (pullback.diagonal f).opensRange
    have hO : Set.range (O.ι ≫ t) ⊆ Set.range (pullback.diagonal f) := by
      rintro _ ⟨y, rfl⟩
      exact y.2
    have h₁ := IsOpenImmersion.lift_fac (pullback.diagonal f) (O.ι ≫ t) hO
    have h₂ := congrArg (· ≫ pullback.fst f f) h₁
    have h₃ := congrArg (· ≫ pullback.snd f f) h₁
    simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd, t, pullback.lift_fst,
      pullback.lift_snd, Category.comp_id] at h₂ h₃
    exact h₂.symm.trans h₃

/-- Two morphisms to a scheme over which an étale algebra splits give the same points of this
algebra, near every point and up to a permutation. -/
theorem exists_opens_comp_splitHom_eq {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra.Etale R S] {n : ℕ} (e : T ⊗[R] S ≃ₐ[T] Fin n → T)
    {Z : Scheme.{u}} {a b : Z ⟶ Spec (.of T)}
    (hab : a ≫ Spec.map (CommRingCat.ofHom (algebraMap R T)) =
      b ≫ Spec.map (CommRingCat.ofHom (algebraMap R T))) (x : Z) :
    ∃ (O : Z.Opens) (π : Equiv.Perm (Fin n)), x ∈ O ∧ ∀ i,
      O.ι ≫ a ≫ Spec.map (CommRingCat.ofHom (splitHom e i).toRingHom) =
        O.ι ≫ b ≫ Spec.map (CommRingCat.ofHom (splitHom e (π i)).toRingHom) := by
  obtain ⟨α, hα⟩ := Spec.map_surjective (Z.fromSpecResidueField x ≫ a)
  obtain ⟨β, hβ⟩ := Spec.map_surjective (Z.fromSpecResidueField x ≫ b)
  have h : α.hom.comp (algebraMap R T) = β.hom.comp (algebraMap R T) := by
    have h₁ := congrArg (Z.fromSpecResidueField x ≫ ·) hab
    simp only [← reassoc_of% hα, ← reassoc_of% hβ, ← Spec.map_comp] at h₁
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h₁)
  let _ := (α.hom.comp (algebraMap R T)).toAlgebra
  obtain ⟨π, hπ⟩ := exists_perm_comp_splitHom e (K := Z.residueField x)
    ⟨β.hom, fun r ↦ (RingHom.congr_fun h r).symm⟩ ⟨α.hom, fun r ↦ rfl⟩
  let f := Spec.map (CommRingCat.ofHom (algebraMap R S))
  have : Etale f := HasRingHomProperty.Spec_iff.2 (RingHom.etale_algebraMap.2 inferInstance)
  have hf i : Spec.map (CommRingCat.ofHom (splitHom e i).toRingHom) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap R T)) := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (splitHom e i).comp_algebraMap)
  have h i : ∃ O : Z.Opens, x ∈ O ∧
      O.ι ≫ a ≫ Spec.map (CommRingCat.ofHom (splitHom e i).toRingHom) =
        O.ι ≫ b ≫ Spec.map (CommRingCat.ofHom (splitHom e (π i)).toRingHom) := by
    refine exists_opens_comp_eq (f := f) ?_ ?_
    · simp only [Category.assoc, hf, hab]
    · rw [← reassoc_of% hα, ← reassoc_of% hβ, ← Spec.map_comp, ← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (congrArg AlgHom.toRingHom (hπ i)))
  choose O hO h using h
  refine ⟨Finset.univ.inf O, π, ?_, fun i ↦ ?_⟩
  · rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_finset_inf]
    simpa using hO
  · rw [← Scheme.homOfLE_ι _ (Finset.inf_le (Finset.mem_univ i)), Category.assoc, Category.assoc, h]

end ComparisonTheorems.GeometricCanonicalBasis
