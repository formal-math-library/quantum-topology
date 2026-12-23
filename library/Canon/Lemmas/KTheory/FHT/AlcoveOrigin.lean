/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.AlcoveComplex
import Canon.Lemmas.KTheory.FHT.AlcoveFacet
import Canon.Lemmas.KTheory.FHT.CellShifts

/-!
# The open alcove and the origin of the wall coordinates

The values of the simple roots map the faces through the origin onto relatively open sets of the
coordinate subspaces, and the boundary from a facet to such a face becomes the shift of degree.
So, extended by zero to the whole coordinate space, the class of the open alcove in the normal
form of the cells is, up to one sign, the shift of the class of the vertex at the origin.

## Main definitions

* `LieStrata.simpleWall`: the wall of a simple root.
* `LieStrata.wallSlab`: the open set that cuts a face through the origin out of its subspace.
* `LieStrata.IsFactorFrame.wallCoord`: the values of the simple roots as coordinates.

## Main results

* `KTheory.CompactOperatorBundle.pushK_boundary_eq_shiftDown`: a boundary as a shift of degree.
* `LieStrata.IsFactorFrame.isOpenEmbedding_alcoveCell`: the faces are open in the subspaces.
* `LieStrata.IsFactorFrame.pushK_cellBoundary`: boundaries of facets are shifts of degree.
* `LieStrata.IsFactorFrame.exists_pushK_eq_shiftsDown`: the class of the open alcove.
-/

open Function Set Topology LieAlgebra QuantumGroup Verlinde.AlcoveComplex KTheory
  KTheory.CompactOperatorBundle
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X κ H P Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]
  [Finite κ] [DecidableEq κ] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
  {σ' : CompactOperatorBundle G X H P}
  {σ : CompactOperatorBundle G (WithTrivialAction G (κ → ℝ)) H Q}
  {Φ : X → WithTrivialAction G (κ → ℝ)} {Fm : P → Q}

/-- A boundary that is carried to the boundary from a coordinate subspace becomes the shift of
degree. -/
theorem pushK_boundary_eq_shiftDown (hb : IsBundleMap σ' σ Φ Fm) {Z : Finset κ} {i : κ}
    (hi : i ∉ Z) {O U C : SubMulAction G X} [LocallyCompactSpace U] (hcut : IsCut O U C)
    (hm : MapsTo Φ O (coordBox (G := G) (axisBox Z univ)))
    (ho : IsOpenEmbedding (hm.restrict Φ (O : Set X)
      (coordBox (G := G) (axisBox Z univ) : Set (WithTrivialAction G (κ → ℝ)))))
    (hm₁ : MapsTo Φ C (coordBox (G := G) (axisBox (insert i Z) univ)))
    (ho₁ : IsOpenEmbedding (hm₁.restrict Φ (C : Set X)
      (coordBox (G := G) (axisBox (insert i Z) univ) : Set (WithTrivialAction G (κ → ℝ)))))
    (mO : MapsTo Φ O (coordBox (G := G) (update (axisBox Z univ) i (Ioi 0))))
    (oO : IsOpenEmbedding (mO.restrict Φ (O : Set X)
      (coordBox (G := G) (update (axisBox Z univ) i (Ioi 0)) :
        Set (WithTrivialAction G (κ → ℝ)))))
    (mC : MapsTo Φ C (coordBox (G := G) (update (axisBox Z univ) i {0})))
    (oC : IsOpenEmbedding (mC.restrict Φ (C : Set X)
      (coordBox (G := G) (update (axisBox Z univ) i {0}) : Set (WithTrivialAction G (κ → ℝ)))))
    (mU : MapsTo Φ U (coordBox (G := G) (update (axisBox Z univ) i (Ici 0))))
    (oU : IsOpenEmbedding (mU.restrict Φ (U : Set X)
      (coordBox (G := G) (update (axisBox Z univ) i (Ici 0)) :
        Set (WithTrivialAction G (κ → ℝ)))))
    (j : ℕ) (x : σ'.PartK C (j + 1)) :
    hb.pushK hm ho j (hcut.boundary j x) = shiftDown hi j (hb.pushK hm₁ ho₁ (j + 1) x) := by
  have hs : ∀ k, k ≠ i → IsCellCoord (axisBox Z univ k) := fun k _ => isCellCoord_axisBox_univ Z k
  have := locallyCompactSpace_coordBox (G := G)
    (isLocallyClosed_update hs (B := Ici 0) isClosed_Ici.isLocallyClosed)
  simp only [shiftDown, AddMonoidHom.comp_apply, σ.upperBoundary_eq]
  have m₁ := coordBox_mono (G := G)
    (update_subset_update (s := axisBox Z univ) (k := i) (subset_univ (Ioi 0)))
  have o₁ := isOpenEmbedding_coordBox (G := G)
    (update_subset_update (s := axisBox Z univ) (k := i) (subset_univ (Ioi 0)))
    (exists_isOpen_update ⟨Ioi 0, isOpen_Ioi, by simp⟩)
  have hu : ∀ k, update (axisBox Z univ) i univ k ⊆ axisBox Z univ k := fun k =>
    (congrFun (update_axisBox_self hi univ) k).subset
  have o₂ := isOpenEmbedding_coordBox (G := G) hu fun k => ⟨univ, isOpen_univ, by
    rw [congrFun (update_axisBox_self hi univ) k, inter_univ]⟩
  have hv : ∀ k, axisBox (insert i Z) univ k ⊆ update (axisBox Z univ) i {0} k := fun k =>
    (congrFun (update_axisBox_singleton Z i univ).symm k).subset
  have o₃ := isOpenEmbedding_coordBox (G := G) hv fun k => ⟨univ, isOpen_univ, by
    rw [congrFun (update_axisBox_singleton Z i univ).symm k, inter_univ]⟩
  have e₁ : σ.isBundleMap_id.pushK (coordBox_mono hv) o₃ (j + 1) (hb.pushK hm₁ ho₁ (j + 1) x) =
      hb.pushK mC oC (j + 1) x :=
    σ.isBundleMap_id.pushK_pushK hb _ _ _ _ oC (j + 1) x
  have e₂ := hcut.boundary_pushK (τ' := σ') (τ := σ)
    (isCut_Ioi (G := G) (s := axisBox Z univ) (k := i) 0) hb mU mO mC oU oO oC j x
  refine Eq.trans ?_ (congrArg (σ.isBundleMap_id.pushK (coordBox_mono hu) o₂ j)
    (congrArg (σ.isBundleMap_id.pushK m₁ o₁ j) (e₂.trans (congrArg _ e₁.symm))))
  exact ((congrArg (σ.isBundleMap_id.pushK (coordBox_mono hu) o₂ j)
    (σ.isBundleMap_id.pushK_pushK hb m₁ o₁ mO oO (o₁.comp oO) j _)).trans
      (σ.isBundleMap_id.pushK_pushK (σ.isBundleMap_id.comp hb) (coordBox_mono hu) o₂
        (Set.MapsTo.comp m₁ mO) (o₁.comp oO) ho j _)).symm

end KTheory.CompactOperatorBundle

namespace LieStrata

variable {J : Type*} {I : J → Type*}

/-- The sides of a coordinate subspace with one side replaced. -/
private theorem mem_update_axisBox_iff {ι : Type*} [DecidableEq ι] {Z : Finset ι} {i : ι}
    (hi : i ∉ Z) (A : Set ℝ) (v : ι → ℝ) :
    (∀ k, v k ∈ update (axisBox Z univ) i A k) ↔ v i ∈ A ∧ ∀ k ∈ Z, v k = 0 := by
  refine ⟨fun hv => ⟨by simpa using hv i, fun k hk => ?_⟩, fun hv k => ?_⟩
  · simpa [axisBox, hk, ne_of_mem_of_not_mem hk hi] using hv k
  · rcases eq_or_ne k i with rfl | hki
    · simpa using hv.1
    · by_cases hk : k ∈ Z <;> simp [axisBox, hk, hki, hv.2]

/-- The wall of a simple root. -/
def simpleWall : (Σ j, I j) ↪ (Σ j, Option (I j)) where
  toFun k := ⟨k.1, some k.2⟩
  inj' := fun ⟨_, _⟩ ⟨_, _⟩ hk => by cases hk; rfl

/-- Apply lemma of the wall of a simple root. -/
theorem simpleWall_apply (k : Σ j, I j) : simpleWall k = ⟨k.1, some k.2⟩ := rfl

/-- Walls of highest roots are not simple. -/
theorem notMem_map_simpleWall (Z : Finset (Σ j, I j)) (j : J) :
    (⟨j, none⟩ : Σ j, Option (I j)) ∉ Z.map simpleWall := by
  rw [Finset.mem_map]
  rintro ⟨⟨j', i⟩, -, hk⟩
  simp only [simpleWall_apply, Sigma.mk.injEq] at hk
  obtain ⟨rfl, hk⟩ := hk
  exact absurd (eq_of_heq hk) (Option.some_ne_none i)

/-- Sets of simple walls are cells. -/
theorem isCell_map_simpleWall [Fintype J] [DecidableEq J] [∀ j, Fintype (I j)]
    [∀ j, DecidableEq (I j)] (Z : Finset (Σ j, I j)) : IsCell (Z.map simpleWall) :=
  isCell_iff.2 fun j => ⟨none, notMem_map_simpleWall Z j⟩

variable [∀ j, Fintype (I j)] (C : ∀ j, CartanDatum (I j))

/-- The values of the simple roots that are positive off `Z` and below the highest walls. -/
def wallSlab (Z : Finset (Σ j, I j)) : Set ((Σ j, I j) → ℝ) :=
  {v | (∀ k, k ∉ Z → 0 < v k) ∧ ∀ j, ∑ i, ((C j).highestRoot i : ℝ) * v ⟨j, i⟩ < 1}

/-- These values form an open set. -/
theorem isOpen_wallSlab [Fintype J] (Z : Finset (Σ j, I j)) : IsOpen (wallSlab C Z) := by
  rw [show wallSlab C Z = (⋂ k : {k // k ∉ Z}, (fun v => v k.1) ⁻¹' Ioi 0) ∩
      ⋂ j, (fun v => ∑ i, ((C j).highestRoot i : ℝ) * v ⟨j, i⟩) ⁻¹' Iio 1 from
    Set.ext fun v => by simp [wallSlab]]
  exact (isOpen_iInter_of_finite fun k => isOpen_Ioi.preimage (continuous_apply _)).inter
    (isOpen_iInter_of_finite fun j => isOpen_Iio.preimage (by fun_prop))

namespace IsFactorFrame

variable {C} [Fintype J] [DecidableEq J] [∀ j, DecidableEq (I j)] {L : Type*} [LieRing L]
  [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {S : Submonoid (Matrix n n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {B : LieAlgebra.Basis (Σ j, I j) H}
  {θ : L →ₛₗ[starRingEnd ℂ] L} (h : IsFactorFrame S φ C B θ)

include h

/-- **The values of the simple roots as coordinates.** -/
def wallCoord : ((Σ j, I j) → ℝ) ≃L[ℝ] ((Σ j, I j) → ℝ) :=
  (LinearEquiv.ofBijective (LinearMap.pi fun k => wallForm C (simpleWall k))
    ⟨(injective_iff_map_eq_zero _).2 fun v hv =>
        h.toIsCompactFrame.alcoveSystem.eq_zero_of_simple fun ⟨j, i⟩ => by
          rw [h.simple_eq]
          exact congrFun hv ⟨j, i⟩,
      fun u => (h.exists_wallForm_eq u).imp fun _ hv => funext fun ⟨j, i⟩ =>
        hv j i⟩).toContinuousLinearEquiv

/-- A coordinate is the value of its root. -/
theorem wallCoord_apply (y : (Σ j, I j) → ℝ) (k : Σ j, I j) :
    h.wallCoord y k = wallForm C (simpleWall k) y := rfl

/-- **A face through the origin in the wall coordinates.** -/
theorem mem_cellSet_map_iff {Z : Finset (Σ j, I j)} {y : (Σ j, I j) → ℝ} :
    y ∈ h.cellSet (Z.map simpleWall) ↔
      (∀ k ∈ Z, h.wallCoord y k = 0) ∧ h.wallCoord y ∈ wallSlab C Z := by
  simp only [cellSet, mem_ofPred_eq, h.mem_alcove_iff, wallSlab, wallCoord_apply]
  have hsum : ∀ j, ∑ i, ((C j).highestRoot i : ℝ) * wallForm C (simpleWall ⟨j, i⟩) y =
      wallForm C ⟨j, none⟩ y := fun j => (wallForm_none C j y).symm
  simp only [hsum]
  constructor
  · rintro ⟨⟨hpos, hle⟩, hy⟩
    have hiff : ∀ w, w ∈ Z.map simpleWall ↔ wallForm C w y = wallLevel w := fun w => by
      rw [← hy, mem_wallSet]
    refine ⟨fun k hk => (hiff _).1 (Finset.mem_map_of_mem _ hk), fun k hk => ?_, fun j => ?_⟩
    · exact lt_of_le_of_ne (hpos k.1 k.2) fun e =>
        hk ((Finset.mem_map' simpleWall).1 ((hiff _).2 e.symm))
    · exact lt_of_le_of_ne (hle j) fun e => notMem_map_simpleWall Z j ((hiff _).2 e)
  · rintro ⟨hzero, hpos, hlt⟩
    refine ⟨⟨fun j i => ?_, fun j => (hlt j).le⟩, ?_⟩
    · by_cases hk : (⟨j, i⟩ : Σ j, I j) ∈ Z
      · exact (hzero _ hk).ge
      · exact (hpos _ hk).le
    · ext ⟨j, o⟩
      rw [mem_wallSet]
      cases o with
      | none => exact ⟨fun e => absurd e (hlt j).ne, fun e => absurd e (notMem_map_simpleWall Z j)⟩
      | some i =>
        refine ⟨fun e => Finset.mem_map.2 ⟨⟨j, i⟩, ?_, rfl⟩, fun e => ?_⟩
        · by_contra hk
          exact (hpos _ hk).ne' e
        · exact hzero ⟨j, i⟩ ((Finset.mem_map' simpleWall).1 e)

variable {K X 𝓗 P Q : Type*} [Group K] [MulAction K X] [TopologicalSpace X]
  {f : X → (Σ j, I j) → ℝ} (hinv : ∀ (g : K) x, f (g • x) = f x) (hf : IsEmbedding f)
  (hrange : h.toIsCompactFrame.alcoveSystem.alcove ⊆ range f)
  {Φ : X → WithTrivialAction K ((Σ j, I j) → ℝ)} (hΦ : ∀ x, (Φ x).out = h.wallCoord (f x))

include hf hrange hΦ in
/-- A part of the alcove cut out of a box by an open set of coordinates is open in it. -/
theorem isOpenEmbedding_restrict_coord {A W : Set ((Σ j, I j) → ℝ)}
    (hA : A ⊆ h.toIsCompactFrame.alcoveSystem.alcove) {s : (Σ j, I j) → Set ℝ}
    (hW : IsOpen W) (hmem : ∀ y, y ∈ A ↔ (∀ k, h.wallCoord y k ∈ s k) ∧ h.wallCoord y ∈ W)
    (hm : MapsTo Φ (invariantPart f hinv A) (coordBox (G := K) s)) :
    IsOpenEmbedding (hm.restrict Φ (invariantPart f hinv A : Set X)
      (coordBox (G := K) s : Set (WithTrivialAction K ((Σ j, I j) → ℝ)))) := by
  let c : WithTrivialAction K ((Σ j, I j) → ℝ) ≃ₜ ((Σ j, I j) → ℝ) :=
    Homeomorph.refl ((Σ j, I j) → ℝ)
  have he : IsEmbedding (c ∘ Φ) := by
    rw [show c ∘ Φ = h.wallCoord.toHomeomorph ∘ f from funext hΦ]
    exact h.wallCoord.toHomeomorph.isEmbedding.comp hf
  have hΦe : IsEmbedding Φ := c.isEmbedding.of_comp_iff.1 he
  refine ⟨(hΦe.comp IsEmbedding.subtypeVal).codRestrict _ fun x => hm x.2, ?_⟩
  rw [show range (hm.restrict Φ (invariantPart f hinv A : Set X)
      (coordBox (G := K) s : Set (WithTrivialAction K ((Σ j, I j) → ℝ)))) =
      (fun z => c z.1) ⁻¹' W from Set.ext fun z => ⟨?_, fun hz => ?_⟩]
  · exact hW.preimage (c.continuous.comp continuous_subtype_val)
  · rintro ⟨x, rfl⟩
    show (Φ x.1).out ∈ W
    rw [hΦ]
    exact ((hmem _).1 x.2).2
  · have hy : h.wallCoord (h.wallCoord.symm z.1.out) = z.1.out := h.wallCoord.apply_symm_apply _
    have hyA : h.wallCoord.symm z.1.out ∈ A := (hmem _).2 ⟨fun k => by
      rw [hy]; exact z.2 k, by rw [hy]; exact hz⟩
    obtain ⟨x, hx⟩ := hrange (hA hyA)
    refine ⟨⟨x, show f x ∈ A by rw [hx]; exact hyA⟩, Subtype.ext (c.injective ?_)⟩
    show (Φ x).out = z.1.out
    rw [hΦ, hx, hy]

include hΦ in
omit [TopologicalSpace X] in
/-- A face through the origin goes to its coordinate subspace. -/
theorem mapsTo_alcoveCell (Z : Finset (Σ j, I j)) :
    MapsTo Φ (h.alcoveCell hinv (Z.map simpleWall))
      (coordBox (G := K) (axisBox Z univ)) := fun x hx k => by
  rw [hΦ]
  by_cases hk : k ∈ Z
  · simp only [axisBox, hk, if_true, mem_singleton_iff]
    exact ((h.mem_cellSet_map_iff).1 hx).1 k hk
  · simp [axisBox, hk]

include hf hrange hΦ in
/-- **A face through the origin is open in its coordinate subspace.** -/
theorem isOpenEmbedding_alcoveCell (Z : Finset (Σ j, I j)) :
    IsOpenEmbedding ((h.mapsTo_alcoveCell hinv hΦ Z).restrict Φ
      (h.alcoveCell hinv (Z.map simpleWall) : Set X)
      (coordBox (G := K) (axisBox Z univ) : Set (WithTrivialAction K ((Σ j, I j) → ℝ)))) := by
  refine h.isOpenEmbedding_restrict_coord hinv hf hrange hΦ (fun y hy => hy.1)
    (isOpen_wallSlab C Z) (fun y => ?_) _
  rw [h.mem_cellSet_map_iff]
  exact and_congr_left fun _ => ⟨fun hz k => by
    by_cases hk : k ∈ Z <;> simp [axisBox, hk, hz], fun hz k hk => by simpa [axisBox, hk] using hz k⟩

variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [ContinuousSMul K X] [T2Space X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗] [Nontrivial 𝓗]
  [TopologicalSpace P] [MulAction K P] [TopologicalSpace Q] [MulAction K Q]
  {σ' : CompactOperatorBundle K X 𝓗 P}
  {σ : CompactOperatorBundle K (WithTrivialAction K ((Σ j, I j) → ℝ)) 𝓗 Q} {Fm : P → Q}
  (hb : IsBundleMap σ' σ Φ Fm)

include hb hf hrange hΦ

omit [T2Space X] hb hf hrange hΦ in
/-- A face through the origin, seen from one of its facets. -/
private theorem mem_face_iff {Z : Finset (Σ j, I j)} {i : Σ j, I j} (hi : i ∉ Z)
    (y : (Σ j, I j) → ℝ) :
    y ∈ h.cellSet (Z.map simpleWall) ↔
      (∀ k, h.wallCoord y k ∈ update (axisBox Z univ) i (Ioi 0) k) ∧
        h.wallCoord y ∈ wallSlab C (insert i Z) := by
  rw [mem_update_axisBox_iff hi, h.mem_cellSet_map_iff]
  simp only [wallSlab, mem_ofPred_eq, Finset.mem_insert, not_or, mem_Ioi]
  exact ⟨fun hy => ⟨⟨hy.2.1 i hi, hy.1⟩, fun k hk => hy.2.1 k hk.2, hy.2.2⟩, fun hy =>
    ⟨hy.1.2, fun k hk => (eq_or_ne k i).elim (fun e => e ▸ hy.1.1)
      fun e => hy.2.1 k ⟨e, hk⟩, hy.2.2⟩⟩

omit [T2Space X] hb hf hrange hΦ in
/-- A facet through the origin, seen from its face. -/
private theorem mem_facet_iff {Z : Finset (Σ j, I j)} {i : Σ j, I j} (hi : i ∉ Z)
    (y : (Σ j, I j) → ℝ) :
    y ∈ h.cellSet (insert (simpleWall i) (Z.map simpleWall)) ↔
      (∀ k, h.wallCoord y k ∈ update (axisBox Z univ) i {0} k) ∧
        h.wallCoord y ∈ wallSlab C (insert i Z) := by
  rw [mem_update_axisBox_iff hi, ← Finset.map_insert, h.mem_cellSet_map_iff, mem_singleton_iff]
  exact and_congr_left fun _ => ⟨fun hy => ⟨hy i (Finset.mem_insert_self i Z),
    fun k hk => hy k (Finset.mem_insert_of_mem hk)⟩, fun hy k hk =>
      (Finset.mem_insert.1 hk).elim (fun e => e ▸ hy.1) (hy.2 k)⟩

omit [T2Space X] hb hf hrange hΦ in
/-- A face with a facet through the origin. -/
private theorem mem_face_union_iff {Z : Finset (Σ j, I j)} {i : Σ j, I j} (hi : i ∉ Z)
    (y : (Σ j, I j) → ℝ) :
    y ∈ h.cellSet (Z.map simpleWall) ∪ h.cellSet (insert (simpleWall i) (Z.map simpleWall)) ↔
      (∀ k, h.wallCoord y k ∈ update (axisBox Z univ) i (Ici 0) k) ∧
        h.wallCoord y ∈ wallSlab C (insert i Z) := by
  rw [mem_union, h.mem_face_iff hi, h.mem_facet_iff hi, mem_update_axisBox_iff hi, mem_update_axisBox_iff hi,
    mem_update_axisBox_iff hi, ← or_and_right, ← or_and_right]
  simp only [mem_Ioi, mem_singleton_iff, mem_Ici]
  rw [le_iff_lt_or_eq, eq_comm (a := (0 : ℝ))]

/-- **The boundary from a facet to a face through the origin is the shift of degree.** -/
theorem pushK_cellBoundary {Z : Finset (Σ j, I j)} {i : Σ j, I j} (hi : i ∉ Z)
    {r : Finset (Σ j, Option (I j))} (hr : r = (insert i Z).map simpleWall) (j : ℕ)
    (hm : MapsTo Φ (h.alcoveCell hinv (Z.map simpleWall)) (coordBox (G := K) (axisBox Z univ)))
    (ho : IsOpenEmbedding (hm.restrict Φ (h.alcoveCell hinv (Z.map simpleWall) : Set X)
      (coordBox (G := K) (axisBox Z univ) : Set (WithTrivialAction K ((Σ j, I j) → ℝ)))))
    (hm₁ : MapsTo Φ (h.alcoveCell hinv r) (coordBox (G := K) (axisBox (insert i Z) univ)))
    (ho₁ : IsOpenEmbedding (hm₁.restrict Φ (h.alcoveCell hinv r : Set X)
      (coordBox (G := K) (axisBox (insert i Z) univ) :
        Set (WithTrivialAction K ((Σ j, I j) → ℝ)))))
    (x : σ'.PartK (h.alcoveCell hinv r) (j + 1)) :
    hb.pushK hm ho j (σ'.cellBoundary (h.alcoveCell hinv) j r (Z.map simpleWall) x) =
      shiftDown hi j (hb.pushK hm₁ ho₁ (j + 1) x) := by
  obtain rfl : r = insert (simpleWall i) (Z.map simpleWall) := hr.trans (Finset.map_insert _ _ _)
  have hi' : simpleWall i ∉ Z.map simpleWall := fun e => hi ((Finset.mem_map' simpleWall).1 e)
  have hcell : IsCell (insert (simpleWall i) (Z.map simpleWall)) :=
    hr ▸ isCell_map_simpleWall (insert i Z)
  have := h.locallyCompactSpace_cell_facet hinv hf hrange hi' hcell
  have hcut' := h.isCut_cell_facet hinv hf hi' hcell
  refine (congrArg (hb.pushK hm ho j) (cellBoundary_eq (τ := σ') (C := h.alcoveCell hinv)
    hcut' j x)).trans ?_
  have mO : MapsTo Φ (invariantPart f hinv (h.cellSet (Z.map simpleWall)))
      (coordBox (G := K) (update (axisBox Z univ) i (Ioi 0))) := fun y hy k => by
    rw [hΦ]; exact ((h.mem_face_iff hi _).1 hy).1 k
  have oO := h.isOpenEmbedding_restrict_coord hinv hf hrange hΦ (fun y hy => hy.1)
    (isOpen_wallSlab C (insert i Z)) (h.mem_face_iff hi) mO
  have mC : MapsTo Φ (invariantPart f hinv (h.cellSet (insert (simpleWall i) (Z.map simpleWall))))
      (coordBox (G := K) (update (axisBox Z univ) i {0})) := fun y hy k => by
    rw [hΦ]; exact ((h.mem_facet_iff hi _).1 hy).1 k
  have oC := h.isOpenEmbedding_restrict_coord hinv hf hrange hΦ (fun y hy => hy.1)
    (isOpen_wallSlab C (insert i Z)) (h.mem_facet_iff hi) mC
  have mU : MapsTo Φ (invariantPart f hinv (h.cellSet (Z.map simpleWall) ∪
      h.cellSet (insert (simpleWall i) (Z.map simpleWall))))
      (coordBox (G := K) (update (axisBox Z univ) i (Ici 0))) := fun y hy k => by
    rw [hΦ]; exact ((h.mem_face_union_iff hi _).1 hy).1 k
  have oU := h.isOpenEmbedding_restrict_coord hinv hf hrange hΦ
    (union_subset (fun y hy => hy.1) fun y hy => hy.1) (isOpen_wallSlab C (insert i Z))
    (h.mem_face_union_iff hi) mU
  have key := pushK_boundary_eq_shiftDown hb hi hcut' hm ho hm₁ ho₁ mO oO mC oC mU oU j x
  delta IsFactorFrame.alcoveCell
  exact key

variable {sg : Finset (Σ j, Option (I j)) → (Σ j, Option (I j)) → ℤ} (hsg : IsSign sg)
  {e : ∀ R a, ((∀ j, I j → ℤ) →₀ ℤ) →+ σ'.PartK (h.alcoveCell hinv R) a}
  (he₃ : ∀ R i a, i ∉ R → IsCell (insert i R) →
    ∑ j, Fintype.card (I j) ≤ a + (∑ j, Fintype.card (I j) - R.card) →
    Even (a + (∑ j, Fintype.card (I j) - R.card)) → ∀ m,
    σ'.cellBoundary (h.alcoveCell hinv) a (insert i R) R (e (insert i R) (a + 1) m) =
      sg R i • e R a m)

omit hf hrange hΦ [T2Space X] in
/-- The classes of equal faces in equal subspaces. -/
private theorem boxCast_pushK {Z Z' : Finset (Σ j, I j)} (hZ : Z' = Z) (a : ℕ)
    (m : (∀ j, I j → ℤ) →₀ ℤ)
    (hm' : MapsTo Φ (h.alcoveCell hinv (Z'.map simpleWall)) (coordBox (G := K) (axisBox Z' univ)))
    (ho' : IsOpenEmbedding (hm'.restrict Φ (h.alcoveCell hinv (Z'.map simpleWall) : Set X)
      (coordBox (G := K) (axisBox Z' univ) : Set (WithTrivialAction K ((Σ j, I j) → ℝ)))))
    (hm : MapsTo Φ (h.alcoveCell hinv (Z.map simpleWall)) (coordBox (G := K) (axisBox Z univ)))
    (ho : IsOpenEmbedding (hm.restrict Φ (h.alcoveCell hinv (Z.map simpleWall) : Set X)
      (coordBox (G := K) (axisBox Z univ) : Set (WithTrivialAction K ((Σ j, I j) → ℝ))))) :
    σ.boxCast (congrArg (fun T => axisBox T univ) hZ) a
        (hb.pushK hm' ho' a (e (Z'.map simpleWall) a m)) =
      hb.pushK hm ho a (e (Z.map simpleWall) a m) := by
  subst hZ
  exact σ.isBundleMap_id.pushK_pushK hb _ _ _ _ ho a _

include hsg he₃

/-- The class of the open alcove is a shift of that of a face through the origin. -/
private theorem exists_pushK_eq_shiftsDown_face (a : ℕ)
    (ha : ∑ j, Fintype.card (I j) ≤ a + ∑ j, Fintype.card (I j))
    (hae : Even (a + ∑ j, Fintype.card (I j))) (h₀) (ho₀) :
    ∀ (l : List (Σ j, I j)) (hl : l.Nodup) (hm) (ho), ∃ ε : ℤ, ε * ε = 1 ∧ ∀ m,
      hb.pushK (S := coordBox (axisBox (∅ : Finset (Σ j, I j)) univ))
          (S' := h.alcoveCell hinv ∅) h₀ ho₀ a (e ∅ a m) =
        ε • σ.shiftsDown l hl a
          (hb.pushK (S := coordBox (axisBox l.toFinset univ))
            (S' := h.alcoveCell hinv (l.toFinset.map simpleWall)) hm ho (a + l.length)
            (e (l.toFinset.map simpleWall) (a + l.length) m))
  | [], _, hm, ho => ⟨1, one_mul 1, fun m => by
      rw [one_zsmul]
      exact (h.boxCast_pushK hinv hb (e := e) List.toFinset_nil a m hm ho h₀ ho₀).symm⟩
  | i :: l, hl, hm, ho => by
    have hil : i ∉ l.toFinset := fun e => (List.nodup_cons.1 hl).1 (List.mem_toFinset.1 e)
    have hm₁ := h.mapsTo_alcoveCell hinv hΦ l.toFinset
    have ho₁ := h.isOpenEmbedding_alcoveCell hinv hf hrange hΦ l.toFinset
    have hm₂ := h.mapsTo_alcoveCell hinv hΦ (insert i l.toFinset)
    have ho₂ := h.isOpenEmbedding_alcoveCell hinv hf hrange hΦ (insert i l.toFinset)
    obtain ⟨ε, hε, hεm⟩ := exists_pushK_eq_shiftsDown_face a ha hae h₀ ho₀ l
      (List.nodup_cons.1 hl).2 hm₁ ho₁
    set R := l.toFinset.map simpleWall with hR
    refine ⟨ε * sg R (simpleWall i), by rw [mul_mul_mul_comm, hε, hsg.mul_self, mul_one],
      fun m => (hεm m).trans ?_⟩
    have hcard : R.card = l.length := by
      rw [hR, Finset.card_map, List.toFinset_card_of_nodup (List.nodup_cons.1 hl).2]
    have hle : l.length ≤ ∑ j, Fintype.card (I j) := by
      rw [← Fintype.card_sigma, ← List.toFinset_card_of_nodup (List.nodup_cons.1 hl).2]
      exact Finset.card_le_univ _
    have hdeg : a + l.length + (∑ j, Fintype.card (I j) - R.card) =
        a + ∑ j, Fintype.card (I j) := by omega
    have hins : (insert i l.toFinset).map simpleWall = insert (simpleWall i) R :=
      Finset.map_insert _ _ _
    have hbd : σ'.cellBoundary (h.alcoveCell hinv) (a + l.length)
        ((insert i l.toFinset).map simpleWall) R
          (e ((insert i l.toFinset).map simpleWall) (a + l.length + 1) m) =
        sg R (simpleWall i) • e R (a + l.length) m := by
      rw [hins]
      exact he₃ R (simpleWall i) (a + l.length)
        (fun e => hil ((Finset.mem_map' simpleWall).1 e))
        (hins ▸ isCell_map_simpleWall _) (hdeg.symm ▸ ha) (hdeg.symm ▸ hae) m
    have hstep : hb.pushK hm₁ ho₁ (a + l.length) (e R (a + l.length) m) =
        sg R (simpleWall i) • shiftDown hil (a + l.length)
          (hb.pushK hm₂ ho₂ (a + l.length + 1)
            (e ((insert i l.toFinset).map simpleWall) (a + l.length + 1) m)) := by
      rw [← h.pushK_cellBoundary hinv hf hrange hΦ hb hil rfl _ hm₁ ho₁ hm₂ ho₂, hbd, map_zsmul,
        smul_smul, hsg.mul_self, one_zsmul]
    rw [hstep, map_zsmul, smul_smul]
    refine congrArg (_ • ·) ?_
    simp only [shiftsDown, AddMonoidHom.comp_apply]
    exact congrArg _ (congrArg _
      (h.boxCast_pushK hinv hb (e := e) List.toFinset_cons _ m hm ho hm₂ ho₂).symm)

/-- **The class of the open alcove in the wall coordinates.**  Extended by zero to the coordinate
space it is, up to one sign, the shift of the class of the vertex on all simple walls. -/
theorem exists_pushK_eq_shiftsDown {ε : Finset (Σ j, Option (I j)) → ℤ}
    (hε : ∀ R, ε R * ε R = 1)
    {t : ∀ R a, ((∀ j, I j → ℤ) →₀ ℤ) →+ σ'.PartK (h.alcoveCell hinv R) a}
    (he₂ : ∀ R a, IsCell R → R.card = ∑ j, Fintype.card (I j) → ∑ j, Fintype.card (I j) ≤ a →
      Even a → ∀ m, e R a m = ε R • t R a m)
    {a : ℕ} (hae : Even (a + ∑ j, Fintype.card (I j))) (h₀) (ho₀)
    (l : List (Σ j, I j)) (hl : l.Nodup) (hmem : ∀ k, k ∈ l)
    {v₀ : Finset (Σ j, Option (I j))} (hv₀ : v₀ = Finset.univ.map simpleWall) (hm) (ho) :
    ∃ ε₀ : ℤ, ε₀ * ε₀ = 1 ∧ ∀ m,
      hb.pushK (S := coordBox (axisBox (∅ : Finset (Σ j, I j)) univ))
          (S' := h.alcoveCell hinv ∅) h₀ ho₀ a (e ∅ a m) =
        ε₀ • σ.shiftsDown l hl a
          (hb.pushK (S := coordBox (axisBox l.toFinset univ)) (S' := h.alcoveCell hinv v₀)
            hm ho (a + l.length) (t v₀ (a + l.length) m)) := by
  have hl' : l.toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun k => List.mem_toFinset.2 (hmem k)
  have hlen : l.length = ∑ j, Fintype.card (I j) := by
    rw [← List.toFinset_card_of_nodup hl, hl', Finset.card_univ, Fintype.card_sigma]
  obtain rfl : v₀ = l.toFinset.map simpleWall := by rw [hv₀, hl']
  obtain ⟨ε₁, hε₁, hεm⟩ := h.exists_pushK_eq_shiftsDown_face hinv hf hrange hΦ hb hsg he₃ a
    (Nat.le_add_left _ _) hae h₀ ho₀ l hl hm ho
  refine ⟨ε₁ * ε (l.toFinset.map simpleWall),
    by rw [mul_mul_mul_comm, hε₁, hε, mul_one], fun m => (hεm m).trans ?_⟩
  rw [he₂ _ _ (isCell_map_simpleWall _)
    (by rw [Finset.card_map, hl', Finset.card_univ, Fintype.card_sigma]) (by omega)
    (by rw [hlen]; exact hae) m, map_zsmul, map_zsmul, smul_smul]

end IsFactorFrame

end LieStrata
