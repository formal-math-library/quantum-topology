/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.TorusTranslation
import Canon.Lemmas.KTheory.Sections.DisjointSum
import Canon.Lemmas.KTheory.Sections.Invariance

/-!
# The restriction to the torus of the classes of the open stratum

The torus meets the classes of the open alcove in the disjoint translates of the open alcove by
the Weyl groups, and translations move the restrictions of classes of the group to one another.
So a class of the open stratum, extended by zero and restricted to the torus, is the sum of the
translates of the extension of its restriction to the open alcove.  When the translations act on
the classes of the weights with the signs of the Weyl groups, this is the extension of the
antisymmetrisation.

## Main definitions

* `LieStrata.IsFactorFrame.openStratum`: the elements with classes in the open alcove.
* `LieStrata.IsFactorFrame.restrictAlcove`: restriction to the open alcove in the torus.
* `LieStrata.IsCompactFrame.restrictTop`: restriction to the torus.

## Main results

* `LieStrata.IsFactorFrame.restrictTop_pushTop_eq_antisymmetrization`: the antisymmetrisation.
-/

open Topology Module LieAlgebra QuantumGroup Verlinde.AlcoveComplex KTheory
  KTheory.CompactOperatorBundle
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LieStrata

-- the search for the actions on invariant parts passes through the instances of matrices
set_option synthInstance.maxHeartbeats 80000

namespace IsCompactFrame

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G]
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H} {θ : L →ₛₗ[starRingEnd ℂ] L}
  (hF : IsCompactFrame (matrixSubmonoid G) φ b θ)
  {K P : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G (Conjugation G) K P)

include hF

omit [DecidableEq ι] [CompactSpace G] in
/-- The part of the torus over a part of the group is proper over it. -/
private theorem isProperMap_restrict_val {S : SubMulAction G (Conjugation G)}
    {U : SubMulAction hF.torusGroup hF.torusPart}
    (hU : (U : Set hF.torusPart) = Subtype.val ⁻¹' (S : Set (Conjugation G)))
    (h : Set.MapsTo Subtype.val (U : Set hF.torusPart) (S : Set (Conjugation G))) :
    IsProperMap (h.restrict Subtype.val _ _) :=
  (Set.restrictPreimage_isClosedEmbedding (S : Set (Conjugation G))
    hF.isClosed_torusPart.isClosedEmbedding_subtypeVal).isProperMap.comp
    (Homeomorph.setCongr hU).isProperMap

omit [DecidableEq ι] in
/-- **Restriction of the classes of the group to the torus.** -/
def restrictTop (d : ℕ) : τ.PartK ⊤ d →+ (hF.torusTwisting τ).PartK ⊤ d :=
  (hF.isBundleMapAlong_torus τ).pullK continuous_subtype_val
    (show Set.MapsTo Subtype.val ((⊤ : SubMulAction hF.torusGroup hF.torusPart) : Set hF.torusPart)
      ((⊤ : SubMulAction G (Conjugation G)) : Set (Conjugation G)) from fun _ _ => trivial)
    (hF.isProperMap_restrict_val rfl _) d

end IsCompactFrame

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)} {L : Type*} [LieRing L]
  [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {B : LieAlgebra.Basis (Σ j, I j) H}
  {θ : L →ₛₗ[starRingEnd ℂ] L}
  {K P : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P] [MulAction G P]

namespace IsFactorFrame

variable (h : IsFactorFrame (matrixSubmonoid G) φ C B θ)
  (τ : CompactOperatorBundle G (Conjugation G) K P)

include h

/-- **The elements with classes in the open alcove.** -/
abbrev openStratum : SubMulAction G (Conjugation G) :=
  invariantPart h.toIsCompactFrame.classPoint h.toIsCompactFrame.classPoint_smul (h.cellSet ∅)

/-- The open stratum is open. -/
theorem isOpen_openStratum : IsOpen (h.openStratum : Set (Conjugation G)) :=
  h.isOpen_cellSet_empty.preimage h.toIsCompactFrame.continuous_classPoint

/-- A translate of the open alcove lies in the open stratum. -/
private theorem mapsTo_translate {A : ((Σ j, I j) → ℝ) ≃ₗ[ℝ] ((Σ j, I j) → ℝ)}
    (hA : A ∈ h.toIsCompactFrame.torusNormalizer) :
    Set.MapsTo Subtype.val
      (h.toIsCompactFrame.torusImage (A ⁻¹' h.cellSet ∅) : Set h.toIsCompactFrame.torusPart)
      (h.openStratum : Set (Conjugation G)) := by
  rintro _ ⟨y, hy, rfl⟩
  show h.toIsCompactFrame.classPoint _ ∈ h.cellSet ∅
  rw [h.classPoint_mem_of_translate hA hy]
  exact hy

/-- The open alcove lies in the open stratum. -/
private theorem mapsTo_openAlcove :
    Set.MapsTo Subtype.val
      (h.toIsCompactFrame.torusImage (h.cellSet ∅) : Set h.toIsCompactFrame.torusPart)
      (h.openStratum : Set (Conjugation G)) := by
  have := h.mapsTo_translate (one_mem _)
  rwa [LinearEquiv.coe_one, Set.preimage_id] at this

/-- The torus meets the open stratum in the translates by the transposes of the tuples. -/
private theorem mem_openStratum_iff
    {A : (∀ j, (C j).weylGroup) → ((Σ j, I j) → ℝ) ≃ₗ[ℝ] ((Σ j, I j) → ℝ)}
    (hA : ∀ w, A w ∈ h.toIsCompactFrame.torusNormalizer) (hwA : ∀ w, IsWeylTranspose w (A w))
    (t : h.toIsCompactFrame.torusPart) :
    t.1 ∈ h.openStratum ↔ ∃ w, t ∈ h.toIsCompactFrame.torusImage (A w ⁻¹' h.cellSet ∅) := by
  refine ⟨fun ht => ?_, fun ⟨w, hw⟩ => h.mapsTo_translate (hA w) hw⟩
  obtain ⟨A', hA', hmem⟩ := h.exists_mem_translate ht
  obtain ⟨w, hw⟩ := h.exists_weylTuple_of_mem hA'
  exact ⟨w, (hwA w).eq hw ▸ hmem⟩

/-- The translates by the transposes of different tuples are apart. -/
private theorem pairwise_disjoint_translates
    {A : (∀ j, (C j).weylGroup) → ((Σ j, I j) → ℝ) ≃ₗ[ℝ] ((Σ j, I j) → ℝ)}
    (hA : ∀ w, A w ∈ h.toIsCompactFrame.torusNormalizer) (hwA : ∀ w, IsWeylTranspose w (A w)) :
    Pairwise fun v w => Disjoint
      (h.toIsCompactFrame.torusImage (A v ⁻¹' h.cellSet ∅) : Set h.toIsCompactFrame.torusPart)
      (h.toIsCompactFrame.torusImage (A w ⁻¹' h.cellSet ∅)) := fun v w hvw =>
  h.disjoint_translates (hA v) (hA w) fun e => hvw ((hwA v).unique (e ▸ hwA w))

/-- A translate of the open alcove is closed over the open stratum. -/
private theorem isProperMap_translate {A : ((Σ j, I j) → ℝ) ≃ₗ[ℝ] ((Σ j, I j) → ℝ)}
    (hA : A ∈ h.toIsCompactFrame.torusNormalizer) :
    IsProperMap ((h.mapsTo_translate hA).restrict Subtype.val _ _) := by
  classical
  have : ∀ j, Finite (C j).weylGroup := fun j => (h.isFiniteType j).finite_weylGroup
  have := Fintype.ofFinite (∀ j, (C j).weylGroup)
  choose T hT hwT using h.exists_isWeylTranspose
  obtain ⟨w, hw⟩ := h.exists_weylTuple_of_mem hA
  obtain rfl : T w = A := (hwT w).eq hw
  let U : SubMulAction h.toIsCompactFrame.torusGroup h.toIsCompactFrame.torusPart :=
    { carrier := Subtype.val ⁻¹' (h.openStratum : Set (Conjugation G))
      smul_mem' := fun k x hx => by rwa [h.toIsCompactFrame.torusPart_smul] }
  exact (h.toIsCompactFrame.isProperMap_restrict_val (U := U) rfl fun _ hx => hx).comp
    (isProperMap_inclusion_of_disjoint (s := Finset.univ)
      (fun v => h.toIsCompactFrame.isOpen_torusImage (h.isOpen_preimage_cellSet_empty (T v)))
      (h.pairwise_disjoint_translates hT hwT)
      (U := U) (fun x => (h.mem_openStratum_iff hT hwT x).trans (by simp)) (Finset.mem_univ w))

/-- The open alcove is closed over the open stratum. -/
private theorem isProperMap_openAlcove :
    IsProperMap (h.mapsTo_openAlcove.restrict Subtype.val _ _) := by
  have e : h.toIsCompactFrame.torusImage ((1 : ((Σ j, I j) → ℝ) ≃ₗ[ℝ] _) ⁻¹' h.cellSet ∅) =
      h.toIsCompactFrame.torusImage (h.cellSet ∅) := by rw [LinearEquiv.coe_one, Set.preimage_id]
  exact (h.isProperMap_translate (one_mem _)).comp
    (Homeomorph.setCongr (congrArg SetLike.coe e.symm)).isProperMap

variable [CompactSpace G]

/-- **Restriction of the classes of the open stratum to the open alcove in the torus.** -/
def restrictAlcove (d : ℕ) : τ.PartK h.openStratum d →+
    (h.toIsCompactFrame.torusTwisting τ).PartK (h.toIsCompactFrame.torusImage (h.cellSet ∅)) d :=
  (h.toIsCompactFrame.isBundleMapAlong_torus τ).pullK continuous_subtype_val h.mapsTo_openAlcove
    h.isProperMap_openAlcove d

/-- A translation moves the restriction to the open alcove to that to the translate. -/
private theorem translatePull_restrictAlcove {g : G}
    {A : ((Σ j, I j) → ℝ) ≃ₗ[ℝ] ((Σ j, I j) → ℝ)}
    (hg : ∀ y, h.toIsCompactFrame.torusElement (A y) =
      g * h.toIsCompactFrame.torusElement y * g⁻¹)
    (hA : A ∈ h.toIsCompactFrame.torusNormalizer) (d : ℕ) (x : τ.PartK h.openStratum d) :
    h.toIsCompactFrame.translatePull τ hg rfl d (h.restrictAlcove τ d x) =
      (h.toIsCompactFrame.isBundleMapAlong_torus τ).pullK continuous_subtype_val
        (h.mapsTo_translate hA) (h.isProperMap_translate hA) d x := by
  have hS : Set.MapsTo (g • ·) (h.openStratum : Set (Conjugation G)) h.openStratum :=
    fun z hz => h.openStratum.smul_mem g hz
  have hφ : Continuous (MulAut.conj g).toMonoidHom :=
    (continuous_const.mul continuous_id).mul continuous_const
  exact (h.toIsCompactFrame.isBundleMapAlong_torus τ).pullK_pullK_eq continuous_subtype_val
    (h.toIsCompactFrame.isBundleMapAlong_translateHomeomorph τ hg)
    (h.toIsCompactFrame.continuous_conjHom _) (φ := (MulAut.conj g).toMonoidHom)
    (fun _ => rfl) hφ (isBundleMapAlong_smul τ fun _ => rfl) (fun _ => rfl)
    rfl rfl rfl _ _ (h.mapsTo_translate hA) (h.isProperMap_translate hA) _ _ hS
    (isProperMap_restrict_homeomorph (Homeomorph.smul g) hS fun z hz => by
      have := h.openStratum.smul_mem g⁻¹ hz
      rwa [Homeomorph.smul_apply, inv_smul_smul] at this) d x

/-- **A class of the open stratum on the torus is the sum of its translates.** -/
private theorem restrictTop_pushTop [Fintype (∀ j, (C j).weylGroup)] {d : ℕ}
    {g : (∀ j, (C j).weylGroup) → G}
    {A : (∀ j, (C j).weylGroup) → ((Σ j, I j) → ℝ) ≃ₗ[ℝ] ((Σ j, I j) → ℝ)}
    (hg : ∀ w y, h.toIsCompactFrame.torusElement (A w y) =
      g w * h.toIsCompactFrame.torusElement y * (g w)⁻¹)
    (hA : ∀ w, A w ∈ h.toIsCompactFrame.torusNormalizer) (hwA : ∀ w, IsWeylTranspose w (A w))
    (x : τ.PartK h.openStratum d) :
    h.toIsCompactFrame.restrictTop τ d (τ.pushTop h.isOpen_openStratum d x) =
      ∑ w, h.toIsCompactFrame.translateTop τ (hg w) d
        ((h.toIsCompactFrame.torusTwisting τ).pushTop
          (h.toIsCompactFrame.isOpen_torusImage h.isOpen_cellSet_empty) d
          (h.restrictAlcove τ d x)) := by
  refine ((h.toIsCompactFrame.isBundleMapAlong_torus τ).pullK_pushTop_eq_sum
    continuous_subtype_val
    h.toIsCompactFrame.isClosed_torusPart.isClosedEmbedding_subtypeVal
    _ _ h.isOpen_openStratum
    (fun w => h.toIsCompactFrame.isOpen_torusImage (h.isOpen_preimage_cellSet_empty (A w)))
    (h.pairwise_disjoint_translates hA hwA) (h.mem_openStratum_iff hA hwA)
    (fun w => h.mapsTo_translate (hA w)) (fun w => h.isProperMap_translate (hA w)) d x).trans
    (Finset.sum_congr rfl fun w _ => Eq.trans
      (congrArg _ (h.translatePull_restrictAlcove τ (hg w) (hA w) d x).symm)
      ((h.toIsCompactFrame.isBundleMapAlong_translateHomeomorph τ (hg w)).translateK_pushTop
        (h.toIsCompactFrame.continuous_conjHom _)
        (h.toIsCompactFrame.isOpen_torusImage h.isOpen_cellSet_empty)
        (h.toIsCompactFrame.isOpen_torusImage (h.isOpen_preimage_cellSet_empty _)) _
        (h.toIsCompactFrame.mem_of_translateHomeomorph_mem (hg w) rfl) d _).symm)

/-- **The restriction to the torus is the antisymmetrisation**, when translations act on the
extended classes of the weights with the signs of the Weyl groups. -/
theorem restrictTop_pushTop_eq_antisymmetrization {d : ℕ}
    (c : ((∀ j, I j → ℤ) →₀ ℤ) →+ (h.toIsCompactFrame.torusTwisting τ).PartK
      (h.toIsCompactFrame.torusImage (h.cellSet ∅)) d)
    (hsign : h.ActsWithSigns τ c)
    (x : τ.PartK h.openStratum d) (f : (∀ j, I j → ℤ) →₀ ℤ) (hx : h.restrictAlcove τ d x = c f) :
    h.toIsCompactFrame.restrictTop τ d (τ.pushTop h.isOpen_openStratum d x) =
      (h.toIsCompactFrame.torusTwisting τ).pushTop
        (h.toIsCompactFrame.isOpen_torusImage h.isOpen_cellSet_empty) d
        (c (antisymmetrization C f)) := by
  classical
  have : ∀ j, Finite (C j).weylGroup := fun j => (h.isFiniteType j).finite_weylGroup
  have := Fintype.ofFinite (∀ j, (C j).weylGroup)
  -- the choices are made by projections, as `choose` unfolds the groups of the parts
  let g w := (hsign w).choose
  let A w := (hsign w).choose_spec.choose
  have hg := fun w => (hsign w).choose_spec.choose_spec.choose
  have hs := fun w => (hsign w).choose_spec.choose_spec.choose_spec
  refine (h.restrictTop_pushTop τ (g := g) (A := A) hg (fun w => (hs w).1) (fun w => (hs w).2.1)
    x).trans ((Finset.sum_congr rfl fun w _ => congrArg _ (congrArg _ hx)).trans ?_)
  exact sum_eq_antisymmetrization (fun w => h.toIsCompactFrame.translateTop τ (hg w) d)
    (((h.toIsCompactFrame.torusTwisting τ).pushTop
      (h.toIsCompactFrame.isOpen_torusImage h.isOpen_cellSet_empty) d).comp c)
    (fun w => (hs w).2.2) f

end IsFactorFrame

end LieStrata
