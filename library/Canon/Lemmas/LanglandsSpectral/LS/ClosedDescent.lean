import Canon.Lemmas.DerivedGeometry.ArtinStack.QuasiSmooth
import Canon.Lemmas.DerivedGeometry.SingularSupport.ClassPullback
import Canon.Lemmas.DerivedGeometry.SingularSupport.ImageLocusPullback
import Canon.Lemmas.DerivedGeometry.SingularSupport.SmoothLocality
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.PointRing
import Canon.Lemmas.DerivedGeometry.SmoothPoints.FiniteType
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SingularityFibre
import Canon.DerivedGeometry.QuasiSmoothStack
import Canon.DerivedGeometry.SupportCompatibility
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.TensorProduct.Nontrivial

/-!
# Closed support conditions are recognised on an atlas

Along a smooth map of quasi-smooth algebras of finite type the map of singularities is the base
change of the map of spectra of `H₀`, so it is open and meets every fibre over the image.  Hence a
subset of the singularities is closed when its pullbacks along smooth maps which together see
every prime are, and a support condition on a quasi-smooth stack is closed when it is on a jointly
surjective family of smooth points.

## Main results

* `LanglandsSpectral.exists_pullbackHom_isOpenMap`: the map of singularities along a smooth map.
* `LanglandsSpectral.isClosed_of_liesOver`: descent of closedness.
* `LanglandsSpectral.isClosed_supportCondition_of_atlas`: support conditions on a stack.
-/

universe u

open CategoryTheory SSet Simplicial Opposite TensorProduct DerivedGeometry DerivedGeometry.DG
  DerivedGeometry.Prestack CommDGAlgCat

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k]

section Rings

variable {A B S T : Type u} [CommRing A] [CommRing B] [CommRing S] [CommRing T] [Algebra A B]
  [Algebra A S] [Algebra B T] [Algebra A T] [IsScalarTower A B T] [Algebra S T]
  [IsScalarTower A S T]

/-- A ring with a map back to the tensor product of a flat finitely presented algebra, on whose
two images it is determined, has open map of spectra. -/
theorem isOpenMap_comap_of_generated [Module.Flat A B] [Algebra.FinitePresentation A B]
    (hgen : ∀ φ ψ : T →+* T, φ.comp (algebraMap B T) = ψ.comp (algebraMap B T) →
      φ.comp (algebraMap S T) = ψ.comp (algebraMap S T) → φ = ψ)
    (e : T →+* S ⊗[A] B) (heS : ∀ s, e (algebraMap S T s) = s ⊗ₜ 1)
    (heB : ∀ b, e (algebraMap B T b) = 1 ⊗ₜ b) :
    IsOpenMap (PrimeSpectrum.comap (algebraMap S T)) := by
  let g : S ⊗[A] B →ₐ[S] T :=
    Algebra.TensorProduct.lift (Algebra.ofId S T) (IsScalarTower.toAlgHom A B T)
      (fun _ _ => Commute.all _ _)
  have hg : ∀ s b, g (s ⊗ₜ b) = algebraMap S T s * algebraMap B T b :=
    fun s b => Algebra.TensorProduct.lift_tmul _ _ _ s b
  have h₁ : ∀ x, e (g x) = x := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s b => simp [hg, heS, heB]
    | add x y hx hy => simp [hx, hy]
  have h₂ : g.toRingHom.comp e = RingHom.id T :=
    hgen _ _ (RingHom.ext fun b => by simp [heB, hg]) (RingHom.ext fun s => by simp [heS, hg])
  let E : S ⊗[A] B ≃ₐ[S] T := AlgEquiv.ofBijective g
    ⟨Function.LeftInverse.injective h₁, fun t => ⟨e t, RingHom.congr_fun h₂ t⟩⟩
  have : Algebra.FinitePresentation S T := Algebra.FinitePresentation.equiv E
  have : Module.Flat S T := Module.Flat.of_linearEquiv E.symm.toLinearEquiv
  exact PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation

end Rings

section SmoothMap

variable {A B : CommDGAlgCat.{u} k} [Fact (IsSemifree A)] [Fact (IsSemifree B)]
  (hA : IsSemifree A) (hB : IsSemifree B)
  [Algebra.FiniteType k A.zeroHomology] [Algebra.FiniteType k B.zeroHomology]
  (hqA : IsQuasiSmoothAlgebra ⟨A, hA⟩) (hqB : IsQuasiSmoothAlgebra ⟨B, hB⟩)
  {f : A ⟶ B} (hflat : IsFlatMap f) (hs : (zeroHomologyMap f).toRingHom.Smooth)
include hA hB hqA hqB hflat hs

/-- Homomorphisms out of the singularity ring of the target agree when they agree on `H₀` and
after the map of singularity rings. -/
theorem ringHom_ext_of_relatedClasses {Φ : SingularityRing A →+* SingularityRing B}
    (hΦ : ∀ ξ η, IsRelatedClass f ξ η →
      Φ (SymmetricAlgebra.ι _ _ ξ) = SymmetricAlgebra.ι _ _ η) {T : Type u} [CommRing T]
    {φ ψ : SingularityRing B →+* T}
    (h₀ : φ.comp (algebraMap B.zeroHomology _) = ψ.comp (algebraMap B.zeroHomology _))
    (h₁ : φ.comp Φ = ψ.comp Φ) : φ = ψ := by
  refine RingHom.ext fun x => ?_
  induction x using SymmetricAlgebra.induction with
  | algebraMap b => exact RingHom.congr_fun h₀ b
  | ι η =>
    have hη : η ∈ Submodule.span B.zeroHomology {η | ∃ ξ, IsRelatedClass f ξ η} := by
      rw [(exists_isRelatedClass_and_span_eq_top hA hB hqA hqB hflat hs).2]
      trivial
    induction hη using Submodule.span_induction with
    | mem η h =>
      obtain ⟨ξ, h⟩ := h
      rw [← hΦ ξ η h]
      exact RingHom.congr_fun h₁ _
    | zero => simp
    | add η η' _ _ h h' => simp [h, h']
    | smul b η _ h =>
      rw [map_smul, Algebra.smul_def, map_mul, map_mul, h]
      exact congrArg (· * _) (RingHom.congr_fun h₀ b)
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- **The map of singularities along a smooth map is open** and meets the fibre over every
point of the image of the spectra of `H₀`. -/
theorem exists_pullbackHom_isOpenMap :
    ∃ Φ : SingularityRing A →+* SingularityRing B,
      (∀ q, LiesOver f q (PrimeSpectrum.comap Φ q)) ∧ IsOpenMap (PrimeSpectrum.comap Φ) ∧
      ∀ p, PrimeSpectrum.comap (algebraMap A.zeroHomology (SingularityRing A)) p ∈
          Set.range (PrimeSpectrum.comap (zeroHomologyMap f).toRingHom) →
        p ∈ Set.range (PrimeSpectrum.comap Φ) := by
  obtain ⟨Φ, hΦa, hΦι, hLies, hext⟩ := exists_pullbackHom hA hB hqA hqB hflat hs
  refine ⟨Φ, fun q => (hLies q _).2 rfl, ?_, fun p hp => ?_⟩
  · let : Algebra A.zeroHomology B.zeroHomology := (zeroHomologyMap f).toRingHom.toAlgebra
    let : Algebra A.zeroHomology (SingularityRing B) :=
      ((algebraMap B.zeroHomology (SingularityRing B)).comp
        (zeroHomologyMap f).toRingHom).toAlgebra
    let : Algebra (SingularityRing A) (SingularityRing B) := Φ.toAlgebra
    have : IsScalarTower A.zeroHomology B.zeroHomology (SingularityRing B) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsScalarTower A.zeroHomology (SingularityRing A) (SingularityRing B) :=
      IsScalarTower.of_algebraMap_eq fun a => (hΦa a).symm
    have : Module.Flat A.zeroHomology B.zeroHomology := hflat.flat_zeroHomologyMap
    have : Algebra.Smooth A.zeroHomology B.zeroHomology := hs
    let r : B.zeroHomology →ₐ[A.zeroHomology] SingularityRing A ⊗[A.zeroHomology] B.zeroHomology :=
      Algebra.TensorProduct.includeRight
    obtain ⟨ev', hevΦ, hevw⟩ := hext Algebra.TensorProduct.includeLeftRingHom r.toRingHom
      (RingHom.ext r.commutes)
    exact isOpenMap_comap_of_generated
      (fun _ _ h₀ h₁ => ringHom_ext_of_relatedClasses hA hB hqA hqB hflat hs hΦι h₀ h₁)
      ev' (RingHom.congr_fun hevΦ) (RingHom.congr_fun hevw)
  obtain ⟨q, hq⟩ := hp
  let P := PrimeSpectrum.comap (algebraMap A.zeroHomology (SingularityRing A)) p
  let a : A.zeroHomology →+* p.asIdeal.ResidueField :=
    (algebraMap (SingularityRing A) p.asIdeal.ResidueField).comp (algebraMap _ _)
  let b : A.zeroHomology →+* q.asIdeal.ResidueField :=
    (algebraMap B.zeroHomology q.asIdeal.ResidueField).comp (zeroHomologyMap f).toRingHom
  have ha : RingHom.ker a = P.asIdeal :=
    Ideal.ext fun x => Ideal.algebraMap_residueField_eq_zero
  have hb : RingHom.ker b = P.asIdeal :=
    (Ideal.ext fun x => Ideal.algebraMap_residueField_eq_zero).trans
      (congrArg PrimeSpectrum.asIdeal hq)
  let : Algebra (A.zeroHomology ⧸ P.asIdeal) p.asIdeal.ResidueField :=
    (Ideal.Quotient.lift P.asIdeal a fun _ h => RingHom.mem_ker.1 (ha ▸ h)).toAlgebra
  let : Algebra (A.zeroHomology ⧸ P.asIdeal) q.asIdeal.ResidueField :=
    (Ideal.Quotient.lift P.asIdeal b fun _ h => RingHom.mem_ker.1 (hb ▸ h)).toAlgebra
  let T := p.asIdeal.ResidueField ⊗[A.zeroHomology ⧸ P.asIdeal] q.asIdeal.ResidueField
  have : Nontrivial T := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain
    _ _ _ (Ideal.injective_lift_iff _ |>.2 ha) (Ideal.injective_lift_iff _ |>.2 hb)
  obtain ⟨M, hM⟩ := Ideal.exists_maximal T
  let i : p.asIdeal.ResidueField →+* T ⧸ M :=
    (Ideal.Quotient.mk M).comp Algebra.TensorProduct.includeLeftRingHom
  let j : q.asIdeal.ResidueField →+* T ⧸ M :=
    (Ideal.Quotient.mk M).comp (Algebra.TensorProduct.includeRight :
      q.asIdeal.ResidueField →ₐ[A.zeroHomology ⧸ P.asIdeal] T).toRingHom
  obtain ⟨ev', hevΦ, -⟩ := hext (i.comp (algebraMap _ _)) (j.comp (algebraMap _ _))
    (RingHom.ext fun x => congrArg (Ideal.Quotient.mk M)
      (Algebra.TensorProduct.includeRight.commutes (Ideal.Quotient.mk P.asIdeal x)))
  refine ⟨⟨RingHom.ker ev', RingHom.ker_isPrime ev'⟩, PrimeSpectrum.ext (Ideal.ext fun x => ?_)⟩
  show ev' (Φ x) = 0 ↔ x ∈ p.asIdeal
  rw [← RingHom.comp_apply, hevΦ, RingHom.comp_apply, map_eq_zero_iff i i.injective]
  exact Ideal.algebraMap_residueField_eq_zero

end SmoothMap

/-- **Closedness descends along smooth maps.**  A subset of the singularities is closed when its
pullbacks along smooth maps which together see every prime of `H₀` are. -/
theorem isClosed_of_liesOver {A : CommDGAlgCat.{u} k} [Fact (IsSemifree A)] (hA : IsSemifree A)
    [Algebra.FiniteType k A.zeroHomology] (hqA : IsQuasiSmoothAlgebra ⟨A, hA⟩) {ι : Type*}
    {S : ι → CommDGAlgCat.{u} k} [∀ i, Fact (IsSemifree (S i))]
    [∀ i, Algebra.FiniteType k (S i).zeroHomology]
    (hS : ∀ i, IsSemifree (S i)) (hqS : ∀ i, IsQuasiSmoothAlgebra ⟨S i, hS i⟩) (ψ : ∀ i, A ⟶ S i)
    (hflat : ∀ i, IsFlatMap (ψ i)) (hs : ∀ i, (zeroHomologyMap (ψ i)).toRingHom.Smooth)
    (hsurj : ∀ P : PrimeSpectrum A.zeroHomology,
      ∃ i, P ∈ Set.range (PrimeSpectrum.comap (zeroHomologyMap (ψ i)).toRingHom))
    {N : Set (PrimeSpectrum (SingularityRing A))}
    {N' : ∀ i, Set (PrimeSpectrum (SingularityRing (S i)))}
    (hN : ∀ i q p, LiesOver (ψ i) q p → (q ∈ N' i ↔ p ∈ N)) (hN' : ∀ i, IsClosed (N' i)) :
    IsClosed N := by
  choose Φ hΦ hopen hrange using fun i =>
    exists_pullbackHom_isOpenMap hA (hS i) hqA (hqS i) (hflat i) (hs i)
  have hc : Nᶜ = ⋃ i, PrimeSpectrum.comap (Φ i) '' (N' i)ᶜ := Set.ext fun p => by
    constructor
    · intro hp
      obtain ⟨i, hi⟩ := hsurj (PrimeSpectrum.comap (algebraMap _ _) p)
      obtain ⟨q, rfl⟩ := hrange i p hi
      exact Set.mem_iUnion.2 ⟨i, q, fun h => hp ((hN i q _ (hΦ i q)).1 h), rfl⟩
    · intro hp
      obtain ⟨i, q, hq, rfl⟩ := Set.mem_iUnion.1 hp
      exact fun h => hq ((hN i q _ (hΦ i q)).2 h)
  rw [← isOpen_compl_iff, hc]
  exact isOpen_iUnion fun i => hopen i _ (hN' i).isOpen_compl

/-- **A support condition is closed when it is on an atlas.** -/
theorem isClosed_supportCondition_of_atlas (hT : InfinityCat.IsEquivalence (toAnimated k))
    {Y : Prestack k} (hY : IsQuasiSmoothStack Y) {N : SupportCondition Y}
    {ι : Type (u + 1)} (u : ι → (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
    (hsurj : IsJointlySurjective (animatedAlgebras.piZero k) Y.proj
      fun i => (dgPoints.point Y).app _ (u i).1)
    (hu : ∀ i, IsClosed (N (u i))) (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) :
    IsClosed (N y) := by
  obtain ⟨z, e, e', hseen⟩ := exists_smooth_pair hT u y hsurj
  have hft := finiteType_zeroHomology_smoothPoints hY.2.1
  have := hft y
  have := fun i => hft (z i)
  choose ψ hψ using fun i => exists_algebraMap_of_edge ((e i).map (smoothPoints Y).ι)
  choose ψ' hψ' using fun i => exists_algebraMap_of_edge ((e' i).map (smoothPoints Y).ι)
  have hfs := fun i =>
    isFlatMap_and_smooth_of_edge _ (hψ i) (isSmooth_point_of_smoothPoints (e i))
  have hfs' := fun i =>
    isFlatMap_and_smooth_of_edge _ (hψ' i) (isSmooth_point_of_smoothPoints (e' i))
  obtain ⟨m, hm⟩ := exists_primeMap (R := algebraOf ((smoothPoints.algebra Y).app _ y))
    (s := Y.proj.app _ ((dgPoints.point Y).app _ y.1))
    (y.1.2.trans (congrArg ((toAnimated k).app _) (algebraVertex_algebraOf _).symm))
  refine isClosed_of_liesOver (algebraOf _).2 (hY.isQuasiSmoothAlgebra y)
    (S := fun i => (algebraOf ((smoothPoints.algebra Y).app _ (z i))).1)
    (fun i => (algebraOf _).2) (fun i => hY.isQuasiSmoothAlgebra (z i)) ψ (fun i => (hfs i).1)
    (fun i => (hfs i).2) (fun P => ?_)
    (fun i _ _ => N.mem_iff_of_liesOver (e i) (hψ i)) fun i => ?_
  · obtain ⟨i, hi⟩ := hseen (m P)
    refine ⟨i, hm _ (ψ i) _ _ ?_ P hi⟩
    exact ((e i).edge.1.2).trans (congrArg ((toAnimated k).app _) (hψ i).symm)
  · have := hft (u i)
    obtain ⟨Φ, hΦ, -, -⟩ := exists_pullbackHom_isOpenMap (algebraOf _).2 (algebraOf _).2
      (hY.isQuasiSmoothAlgebra (u i)) (hY.isQuasiSmoothAlgebra (z i)) (hfs' i).1 (hfs' i).2
    rw [show N (z i) = PrimeSpectrum.comap Φ ⁻¹' N (u i) from
      Set.ext fun q => N.mem_iff_of_liesOver (e' i) (hψ' i) (hΦ q)]
    exact (hu i).preimage (PrimeSpectrum.continuous_comap Φ)

end LanglandsSpectral
