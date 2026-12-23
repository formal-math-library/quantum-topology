/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.TorusTranslation
import Canon.Lemmas.KTheory.Sections.CellLaw
import Canon.Lemmas.Verlinde.AlcoveComplex.Signs

/-!
# The simple reflections on the classes of the cells at the origin

A simple reflection fixes the cells on its wall, and a translation that realises it commutes with
the boundaries between them.  So, when the classes of the cells are identified with the functions
on the weights with signs as boundaries, the law by which it moves the classes at the origin
holds on each cell of its wall at the origin, and the Weyl groups act with their signs on the
extended classes of the open alcove.

## Main results

* `LieStrata.IsFactorFrame.actsWithSigns_of_origin`: the action with signs, from the origin.
-/

open Topology Module LieAlgebra QuantumGroup Verlinde.AlcoveComplex KTheory
  KTheory.CompactOperatorBundle
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LieStrata

-- the search for the actions on invariant parts passes through the instances of matrices
set_option synthInstance.maxHeartbeats 80000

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

/-- A cell on a wall is fixed by the reflection in it. -/
theorem preimage_cell {j : J} {i : I j} {Q : Finset (Σ j, Option (I j))}
    (hQ : (⟨j, some i⟩ : Σ j, Option (I j)) ∈ Q) :
    h.simpleReflection j i ⁻¹' h.cellSet Q = h.cellSet Q := by
  refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · have h0 : wallForm C ⟨j, some i⟩ (h.simpleReflection j i x) = 0 :=
      mem_wallSet.1 (hx.2.symm ▸ hQ)
    rw [h.wallForm_simpleReflection, neg_eq_zero] at h0
    rwa [Set.mem_preimage, h.simpleReflection_apply_of_eq h0] at hx
  · rwa [Set.mem_preimage, h.simpleReflection_apply_of_eq (mem_wallSet.1 (hx.2.symm ▸ hQ))]

/-- A translation that realises the reflection maps a cell on its wall to itself. -/
private theorem mapsTo_cell {j : J} {i : I j} {g : G}
    (hg : ∀ y, h.toIsCompactFrame.torusElement (h.simpleReflection j i y) =
      g * h.toIsCompactFrame.torusElement y * g⁻¹)
    (Q : Finset (Σ j, Option (I j))) (hQ : (⟨j, some i⟩ : Σ j, Option (I j)) ∈ Q) :
    Set.MapsTo (h.toIsCompactFrame.translateHomeomorph hg)
      (h.toIsCompactFrame.torusImage (h.cellSet Q) : Set h.toIsCompactFrame.torusPart) (h.toIsCompactFrame.torusImage (h.cellSet Q)) :=
  h.toIsCompactFrame.mapsTo_translateHomeomorph hg (h.preimage_cell hQ)

/-- Only a cell is mapped to it. -/
private theorem mem_cell_of_translate_mem {j : J} {i : I j} {g : G}
    (hg : ∀ y, h.toIsCompactFrame.torusElement (h.simpleReflection j i y) =
      g * h.toIsCompactFrame.torusElement y * g⁻¹)
    (Q : Finset (Σ j, Option (I j))) (hQ : (⟨j, some i⟩ : Σ j, Option (I j)) ∈ Q)
    (x : h.toIsCompactFrame.torusPart)
    (hx : h.toIsCompactFrame.translateHomeomorph hg x ∈ h.toIsCompactFrame.torusImage (h.cellSet Q)) : x ∈ h.toIsCompactFrame.torusImage (h.cellSet Q) :=
  h.toIsCompactFrame.mem_of_translateHomeomorph_mem hg (h.preimage_cell hQ) x hx

omit h [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] in
/-- The sets of walls through the origin are cells. -/
private theorem isCell_of_subset_originWalls {Q : Finset (Σ j, Option (I j))}
    (hQ : Q ⊆ Finset.univ.map originWalls) : IsCell Q :=
  isCell_iff.2 fun j => ⟨none, fun hn => by
    obtain ⟨p, -, hp⟩ := Finset.mem_map.1 (hQ hn)
    obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 hp
    subst h₁
    exact Option.some_ne_none _ (eq_of_heq h₂)⟩

variable {s : Finset (Σ j, Option (I j)) → (Σ j, Option (I j)) → ℤ} (hs : IsSign s)
  {E : ∀ Q a, ((∀ j, I j → ℤ) →₀ ℤ) →+
    (h.toIsCompactFrame.torusTwisting τ).PartK (h.toIsCompactFrame.torusImage (h.cellSet Q)) a}
  (hbd : ∀ Q i a, i ∉ Q → IsCell (insert i Q) →
    ∑ j, Fintype.card (I j) ≤ a + (∑ j, Fintype.card (I j) - Q.card) →
    Even (a + (∑ j, Fintype.card (I j) - Q.card)) → ∀ m,
    (h.toIsCompactFrame.torusTwisting τ).cellBoundary
      (fun Q => h.toIsCompactFrame.torusImage (h.cellSet Q)) a (insert i Q) Q
      (E (insert i Q) (a + 1) m) = s Q i • E Q a m)

include hbd

/-- The boundaries of the classes of the cells at the origin. -/
private theorem boundary_cellClass {d : ℕ} (hd : Even (d + ∑ j, Fintype.card (I j)))
    (Q : Finset (Σ j, Option (I j))) (i : Σ j, Option (I j)) (hi : i ∉ Q)
    (hsub : insert i Q ⊆ Finset.univ.map originWalls) (m : (∀ j, I j → ℤ) →₀ ℤ) :
    (h.toIsCompactFrame.torusTwisting τ).cellBoundary
      (fun Q => h.toIsCompactFrame.torusImage (h.cellSet Q)) (d + Q.card) (insert i Q) Q
        (E (insert i Q) (d + Q.card + 1) m) = s Q i • E Q (d + Q.card) m := by
  have hN : (Finset.univ.map (originWalls (I := I))).card = ∑ j, Fintype.card (I j) := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_sigma]
  have := Finset.card_le_card ((Finset.subset_insert i Q).trans hsub)
  refine hbd Q i (d + Q.card) hi (isCell_of_subset_originWalls hsub) (by omega) ?_ m
  rwa [show d + Q.card + (∑ j, Fintype.card (I j) - Q.card) = d + ∑ j, Fintype.card (I j) by omega]

include hs

/-- **The law of a translation at the origin holds on the cells of its wall at the origin.** -/
private theorem translatePull_cellClass {d : ℕ} (hd : Even (d + ∑ j, Fintype.card (I j))) {j : J} {i : I j}
    {g : G} (hg : ∀ y, h.toIsCompactFrame.torusElement (h.simpleReflection j i y) =
      g * h.toIsCompactFrame.torusElement y * g⁻¹)
    (hw : (⟨j, some i⟩ : Σ j, Option (I j)) ∈ Finset.univ.map originWalls)
    {μ : ((∀ j, I j → ℤ) →₀ ℤ) → ((∀ j, I j → ℤ) →₀ ℤ)}
    (horigin : ∀ f, h.toIsCompactFrame.translatePull τ hg (h.preimage_cell hw)
        (d + (Finset.univ.map (originWalls (I := I))).card)
        (E (Finset.univ.map originWalls) _ f) = E (Finset.univ.map originWalls) _ (μ f))
    (Q : Finset (Σ j, Option (I j))) (hQ : Q ⊆ Finset.univ.map originWalls)
    (hwQ : (⟨j, some i⟩ : Σ j, Option (I j)) ∈ Q) (a : ℕ) (ha : a = d + Q.card)
    (f : (∀ j, I j → ℤ) →₀ ℤ) :
    h.toIsCompactFrame.translatePull τ hg (h.preimage_cell hwQ) a (E Q a f) = E Q a (μ f) := by
  -- the translations of the parts are pull-backs; this is checked for the maps, not their values
  have e : ∀ (R : Finset (Σ j, Option (I j))) (hR : (⟨j, some i⟩ : Σ j, Option (I j)) ∈ R) (k : ℕ),
      h.toIsCompactFrame.translatePull τ hg (h.preimage_cell hR) k =
        (h.toIsCompactFrame.isBundleMapAlong_translateHomeomorph τ hg).pullK
          (h.toIsCompactFrame.continuous_conjHom _) (h.mapsTo_cell hg R hR)
          (isProperMap_restrict_homeomorph _ _ (h.mem_cell_of_translate_mem hg R hR)) k :=
    fun _ _ _ => rfl
  refine (DFunLike.congr_fun (e Q hwQ a) _).trans
    (IsBundleMapAlong.pullK_cellClass (C := fun Q => h.toIsCompactFrame.torusImage (h.cellSet Q))
      (E := E) (s := s) (μ := μ) (v := Finset.univ.map originWalls) (d := d)
      (w := (⟨j, some i⟩ : Σ j, Option (I j)))
      (h.toIsCompactFrame.isBundleMapAlong_translateHomeomorph τ hg)
      (h.toIsCompactFrame.continuous_conjHom _) (h.mapsTo_cell hg) (h.mem_cell_of_translate_mem hg)
      hs.mul_self (fun Q i hi hsub m => h.boundary_cellClass τ hbd hd Q i hi hsub m) hw
      (fun m => (DFunLike.congr_fun (e _ hw _) _).symm.trans (horigin m)) Q hQ hwQ a ha f)

omit hs in
/-- The class of the open alcove is the boundary of the class of a facet, up to a sign. -/
private theorem cellClass_eq_smul_wallBoundary (hs : IsSign s) {d : ℕ}
    (hd : Even (d + ∑ j, Fintype.card (I j))) (j : J) (i : I j)
    (hw : (⟨j, some i⟩ : Σ j, Option (I j)) ∈ Finset.univ.map originWalls)
    (m : (∀ j, I j → ℤ) →₀ ℤ) :
    E ∅ d m = s ∅ ⟨j, some i⟩ • h.wallBoundary τ j i d (E {⟨j, some i⟩} (d + 1) m) := by
  have := h.locallyCompactSpace_facet j i
  have e : h.wallBoundary τ j i d = (isCut_side (h.toIsCompactFrame.isOpen_torusImage
      h.isOpen_cellSet_empty) (h.disjoint_facet j i).1).boundary d := rfl
  rw [DFunLike.congr_fun e (E {⟨j, some i⟩} (d + 1) m)]
  refine (cellClass_eq_smul_boundary (C := fun Q => h.toIsCompactFrame.torusImage (h.cellSet Q))
    (E := E) (w := (⟨j, some i⟩ : Σ j, Option (I j))) (ε := s ∅ ⟨j, some i⟩) (hs.mul_self _ _)
    (fun m => hbd ∅ ⟨j, some i⟩ d (Finset.notMem_empty _)
      (isCell_of_subset_originWalls (Finset.insert_subset hw (Finset.empty_subset _)))
      (by simp) (by simpa using hd) m)
    (isCut_side (h.toIsCompactFrame.isOpen_torusImage h.isOpen_cellSet_empty)
      (h.disjoint_facet j i).1) m).trans ?_
  with_reducible congr 2

/-- **The Weyl groups act with their signs on the classes of the open alcove**, when the classes
of the cells have signs as boundaries and the simple reflections move the classes at the origin as
they move the weights. -/
theorem actsWithSigns_of_origin {d : ℕ} (hd : Even (d + ∑ j, Fintype.card (I j)))
    (horigin : ∀ (j : J) (i : I j), ∃ (g : G)
      (hg : ∀ y, h.toIsCompactFrame.torusElement (h.simpleReflection j i y) =
        g * h.toIsCompactFrame.torusElement y * g⁻¹)
      (hw : (⟨j, some i⟩ : Σ j, Option (I j)) ∈ Finset.univ.map originWalls),
      ∀ f, h.toIsCompactFrame.translatePull τ hg (h.preimage_cell hw)
          (d + (Finset.univ.map (originWalls (I := I))).card)
          (E (Finset.univ.map originWalls) _ f) =
        E (Finset.univ.map originWalls) _
          (f.mapDomain fun y => Function.update y j ((C j).simpleReflection i (y j)))) :
    h.ActsWithSigns τ (E ∅ d) :=
  h.exists_translateTop_pushTop τ fun j i =>
    (horigin j i).elim fun g hr => hr.elim fun hg hr => hr.elim fun hw hlaw =>
      ⟨g, hg, E {⟨j, some i⟩} (d + 1), s ∅ ⟨j, some i⟩,
        h.cellClass_eq_smul_wallBoundary τ hbd hs hd j i hw,
        h.translatePull_cellClass τ hs hbd hd hg hw hlaw _ (Finset.singleton_subset_iff.2 hw)
          (Finset.mem_singleton_self _) (d + 1) (by rw [Finset.card_singleton])⟩

end IsFactorFrame

end LieStrata
