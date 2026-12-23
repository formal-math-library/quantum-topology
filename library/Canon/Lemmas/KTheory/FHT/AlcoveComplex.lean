/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.AlcoveTower
import Canon.Lemmas.KTheory.FHT.AlcoveFiltration
import Canon.Lemmas.KTheory.Sections.StrataRestrict

/-!
# The complex of a twisting over the alcove

A twisting on a space over the alcove is filtered by the skeleta of the alcove, with one cell for
each set of walls.  When a facet gives a bijection of the groups of the cells and the groups of
the vertices are identified with the functions on the weights by classes of the whole space, all
cells are so identified, with signs as components of the differential.  A twisting of a space
over the alcove that restricts injectively to such a space, with image cut out cell by cell from the invariants of
the walls at the vertices, has their complex as the complex of its strata.

## Main definitions

* `LieStrata.IsFactorFrame.alcoveCell`: the part over the open face of a set of walls.
* `LieStrata.IsFactorFrame.alcoveTower`: the tower of the skeleta of the alcove.

## Main results

* `LieStrata.IsFactorFrame.eq_zero_of_odd`: the cells vanish in the other parity.
* `LieStrata.IsFactorFrame.exists_alcoveNormalForm`: the cells of the alcove.
* `LieStrata.IsFactorFrame.exists_isCellComplex`: the complex of a space over the alcove.
-/

open Topology LieAlgebra QuantumGroup Verlinde.AlcoveComplex KTheory KTheory.CompactOperatorBundle
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace KTheory.CompactOperatorBundle

open scoped ZeroAtInfty
open ZeroAtInftyContinuousMap (mapValues)

/-- Two paths of maps of the values with the same composite give the same map of the groups. -/
private theorem k0Map_mapValues_comp_eq {G Y : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace Y] {A B B' C : Type*}
    [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
    [NonUnitalNormedRing B'] [NormedSpace ℂ B'] [IsScalarTower ℂ B' B'] [SMulCommClass ℂ B' B']
    [NonUnitalNormedRing C] [NormedSpace ℂ C] [IsScalarTower ℂ C C] [SMulCommClass ℂ C C]
    {α : AlgAction G A} {β : AlgAction G B} {β' : AlgAction G B'} {γ : AlgAction G C}
    {f : B →ₙₐ[ℂ] C} {g : A →ₙₐ[ℂ] B} {f' : B' →ₙₐ[ℂ] C} {g' : A →ₙₐ[ℂ] B'}
    (hf : Continuous f) (hg : Continuous g) (hf' : Continuous f') (hg' : Continuous g')
    (ef : β.IsEquivariant γ f) (eg : α.IsEquivariant β g) (ef' : β'.IsEquivariant γ f')
    (eg' : α.IsEquivariant β' g') (h : ∀ a, f (g a) = f' (g' a)) (z : (α.zeroAtInfty Y).k0) :
    AlgAction.k0Map (mapValues Y f hf) (ef.mapValues hf)
        (AlgAction.k0Map (mapValues Y g hg) (eg.mapValues hg) z) =
      AlgAction.k0Map (mapValues Y f' hf') (ef'.mapValues hf')
        (AlgAction.k0Map (mapValues Y g' hg') (eg'.mapValues hg') z) :=
  (AlgAction.k0Map_k0Map _ _ z).trans ((AlgAction.k0Map_congr _ _
    (fun φ => ZeroAtInftyContinuousMap.ext fun y => h (φ y)) z).trans
      (AlgAction.k0Map_k0Map _ _ z).symm)

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X] [LocallyCompactSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P}
  {F : ℕ → SubMulAction G X} (hclosed : ∀ p, IsClosed (F p : Set X))
  (hmono : ∀ p, (F p : Set X) ⊆ F (p + 1)) {T : SubMulAction G X}

/-- **A class of a part with all skeleta is closed on the lowest stratum.** -/
theorem differential_zero_pullK {j : ℕ} (hT : (F 1 : Set X) ⊆ T)
    (hp : IsProperMap (Set.inclusion hT))
    (h₀ : (stratum F 0 : Set X) ⊆ T) (hp₀ : IsProperMap (Set.inclusion h₀))
    (z : τ.PartK T (j + 1)) :
    (τ.skeletaTower hclosed hmono).differential 0 j
      (τ.isBundleMap_id.pullK h₀ hp₀ (j + 1) z) = 0 := by
  have h : (τ.skeletaTower hclosed hmono).inclusion 0 (j + 1)
      (τ.isBundleMap_id.pullK h₀ hp₀ (j + 1) z) = (τ.skeletaTower hclosed hmono).restriction 0
      (j + 1) (τ.isBundleMap_id.pullK hT hp (j + 1) z) := by
    exact k0Map_mapValues_comp_eq (τ.continuous_stratumExtend hclosed 0)
      ((τ.isBundleMap_id.restrictParts h₀).continuous_pullback hp₀)
      (τ.continuous_restrictMap (hmono 0) (hclosed 0))
      ((τ.isBundleMap_id.restrictParts hT).continuous_pullback hp)
      (τ.isEquivariant_stratumExtend hclosed 0)
      ((τ.isBundleMap_id.restrictParts h₀).isEquivariant_pullback hp₀)
      (τ.isEquivariant_restrictMap (hmono 0) (hclosed 0))
      ((τ.isBundleMap_id.restrictParts hT).isEquivariant_pullback hp)
      (fun f => Sections.ext fun q =>
        (τ.isBundleMap_restrict_inclusion _ (stratum_subset F 0)).extend_apply_map
          (isOpenEmbedding_stratum hclosed 0) _ ⟨q.1, q.2⟩) z
  exact (congrArg ((τ.skeletaTower hclosed hmono).boundary 0 j) h).trans
    (((τ.skeletaTower hclosed hmono).exact_below 0 j _).2 ⟨_, rfl⟩)

variable {ι M : Type*} {C : Finset ι → SubMulAction G X} {V : Finset ι → Prop} {N : ℕ}
  {t : ∀ Q a, M → τ.PartK (C Q) a}

/-- Classes of the part with all skeleta give closed classes of the lowest stratum with their
values at the vertices. -/
private theorem exists_cocycle (hclosed : ∀ p, IsClosed (F p : Set X))
    (hmono : ∀ p, (F p : Set X) ⊆ F (p + 1)) (hT : ∀ p, (F p : Set X) ⊆ T)
    (hCT : ∀ v, (C v : Set X) ⊆ T)
    (hsub : ∀ {v}, V v → v.card = N → (C v : Set X) ⊆ stratum F 0)
    (hcell : ∀ {v} (hv : V v) (hN : v.card = N), IsProperMap (Set.inclusion (hsub hv hN)))
    (hproper : ∀ v, V v → v.card = N → IsProperMap (Set.inclusion (hCT v)))
    (hres : ∀ a m, ∃ z : τ.PartK T a, ∀ v (hv : V v) (hN : v.card = N),
      τ.isBundleMap_id.pullK (hCT v) (hproper v hv hN) a z = t v a m) (a : ℕ) (m : M) :
    ∃ x : τ.PartK (stratum F 0) (a + 1),
      (∀ v, V v → v.card = N → τ.cellProj F C 0 (a + 1) v x = t v (a + 1) m) ∧
      (τ.skeletaTower hclosed hmono).differential 0 a x = 0 := by
  refine (hres (a + 1) m).elim fun z hz => ?_
  have hp : ∀ p, IsProperMap (Set.inclusion (hT p)) := fun p =>
    (IsClosedEmbedding.inclusion (hT p)
      ((hclosed p).preimage continuous_subtype_val)).isProperMap
  have h₀ : (stratum F 0 : Set X) ⊆ T := hT 0
  have hp₀ : IsProperMap (Set.inclusion h₀) := hp 0
  refine ⟨τ.isBundleMap_id.pullK h₀ hp₀ (a + 1) z, fun v hv hN => ?_,
    differential_zero_pullK (τ := τ) hclosed hmono (hT 1) (hp 1) h₀ hp₀ z⟩
  exact (cellProj_eq τ (hsub hv hN) (hcell hv hN) _).trans
    ((τ.isBundleMap_id.pullK_pullK τ.isBundleMap_id h₀ hp₀ (hsub hv hN) (hcell hv hN)
      (hproper v hv hN) (a + 1) z).trans (hz v hv hN))

end KTheory.CompactOperatorBundle

namespace LieStrata.IsFactorFrame

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)} {L : Type*} [LieRing L]
  [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {S : Submonoid (Matrix n n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {B : LieAlgebra.Basis (Σ j, I j) H}
  {θ : L →ₛₗ[starRingEnd ℂ] L} (h : IsFactorFrame S φ C B θ)

variable {K X : Type*} [Group K] [MulAction K X] {f : X → (Σ j, I j) → ℝ}
  (hinv : ∀ (g : K) x, f (g • x) = f x)

/-- The part over the open face of a set of walls. -/
abbrev alcoveCell (c : Finset (Σ j, Option (I j))) : SubMulAction K X :=
  invariantPart f hinv (h.cellSet c)

/-- The part over a skeleton of the alcove. -/
abbrev alcoveSkeleton (p : ℕ) : SubMulAction K X :=
  invariantPart f hinv (h.toIsCompactFrame.skeleton p)

/-- The part over the alcove. -/
abbrev alcovePart : SubMulAction K X :=
  invariantPart f hinv h.toIsCompactFrame.alcoveSystem.alcove

/-- A cell lies over the alcove. -/
theorem alcoveCell_subset (c : Finset (Σ j, Option (I j))) :
    (h.alcoveCell hinv c : Set X) ⊆ h.alcovePart hinv :=
  fun _ hx => hx.1

variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [TopologicalSpace X]
  [ContinuousSMul K X] [T2Space X] [LocallyCompactSpace X]
  {𝓗 P : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗] [CompleteSpace 𝓗] [Nontrivial 𝓗]
  [TopologicalSpace P] [MulAction K P] (τ : CompactOperatorBundle K X 𝓗 P) (hf : Continuous f)

/-- **The tower of the skeleta of the alcove.** -/
abbrev alcoveTower :=
  τ.skeletaTower (F := h.alcoveSkeleton hinv) (h.isClosed_skeleton_part hinv hf)
    (h.skeleton_part_mono hinv)

include hf in
/-- The tower of the skeleta has the open faces as its cells. -/
theorem isCellDecomposition_alcoveTower :
    (h.alcoveTower hinv τ hf).IsCellDecomposition
      (E := fun c j => τ.PartK (h.alcoveCell hinv c) j) IsCell (∑ j, Fintype.card (I j))
      (fun p j c => τ.cellProj (h.alcoveSkeleton hinv) (h.alcoveCell hinv) p j c)
      (fun j r c => τ.cellBoundary (h.alcoveCell hinv) j r c) :=
  τ.isCellDecomposition (h.isClosed_skeleton_part hinv hf) (h.skeleton_part_mono hinv)
    (fun _ hcard => h.cell_subset_stratum hinv hcard)
    (fun hc hcard => h.isOpen_cell_stratum hinv hf hc hcard)
    (fun _ _ hx => h.exists_cell_mem hinv hx)
    (fun _ _ _ hne => h.disjoint_cell hinv hne)
    (fun hc _ _ hcr => h.isOpen_cell_facet hinv hf hc hcr)

omit [LocallyCompactSpace X] in
/-- **The cells vanish in the other parity**, if the vertices do and the facets give
bijections. -/
theorem eq_zero_of_odd
    (hfacet : ∀ {P : Finset (Σ j, Option (I j))} {i a}, i ∉ P → IsCell (insert i P) →
      Function.Bijective (τ.cellBoundary (h.alcoveCell hinv) a (insert i P) P))
    (hvert : ∀ {v : Finset (Σ j, Option (I j))} {a}, IsCell v →
      v.card = ∑ j, Fintype.card (I j) → Odd a → ∀ x : τ.PartK (h.alcoveCell hinv v) a, x = 0) :
    ∀ {Q : Finset (Σ j, Option (I j))} {a}, IsCell Q →
      Odd (a + (∑ j, Fintype.card (I j) - Q.card)) →
      ∀ x : τ.PartK (h.alcoveCell hinv Q) a, x = 0 := by
  intro Q a hQ hodd x
  induction hk : ∑ j, Fintype.card (I j) - Q.card generalizing Q a with
  | zero =>
    have := isFaceSystem_product.card_le hQ
    rw [hk, add_zero] at hodd
    exact hvert hQ (by omega) hodd x
  | succ k ih =>
    obtain ⟨i, hi, hQi⟩ := isFaceSystem_product.exists_facet hQ (by omega)
    have hc := Finset.card_insert_of_notMem hi
    obtain ⟨y, rfl⟩ := (hfacet (a := a) hi hQi).2 x
    rw [ih hQi (a := a + 1) ?_ y (by omega), map_zero]
    convert hodd using 1
    omega

variable {t : ∀ Q a, ((∀ j, I j → ℤ) →₀ ℤ) →+ τ.PartK (h.alcoveCell hinv Q) a}

include hf in
/-- The vertices of classes of the whole space extend to closed classes of the lowest
stratum. -/
private theorem exists_cocycle
    (hproper : ∀ v, IsCell v → v.card = ∑ j, Fintype.card (I j) →
      IsProperMap (Set.inclusion (h.alcoveCell_subset hinv v)))
    (hres : ∀ a m, ∃ z : τ.PartK (h.alcovePart hinv) a, ∀ v (hv : IsCell v)
      (hN : v.card = ∑ j, Fintype.card (I j)),
      τ.isBundleMap_id.pullK (h.alcoveCell_subset hinv v) (hproper v hv hN) a z = t v a m)
    (a : ℕ) (m : (∀ j, I j → ℤ) →₀ ℤ) :
    ∃ x : τ.PartK (stratum (h.alcoveSkeleton hinv) 0) (a + 1),
      (∀ v, IsCell v → v.card = ∑ j, Fintype.card (I j) →
        τ.cellProj (h.alcoveSkeleton hinv) (h.alcoveCell hinv) 0 (a + 1) v x = t v (a + 1) m) ∧
      (h.alcoveTower hinv τ hf).differential 0 a x = 0 := by
  exact KTheory.CompactOperatorBundle.exists_cocycle (τ := τ) (F := h.alcoveSkeleton hinv)
    (C := h.alcoveCell hinv) (V := IsCell) (t := fun Q a => t Q a)
    (h.isClosed_skeleton_part hinv hf) (h.skeleton_part_mono hinv) (fun p x hx => hx.1)
    (h.alcoveCell_subset hinv)
    (fun _ hN => h.cell_subset_stratum hinv (p := 0) (by omega))
    (fun hv hN => isProperMap_cell (fun _ hcard => h.cell_subset_stratum hinv hcard)
      (fun hc hcard => h.isOpen_cell_stratum hinv hf hc hcard)
      (fun _ _ hx => h.exists_cell_mem hinv hx) (fun _ _ _ hne => h.disjoint_cell hinv hne)
      (p := 0) hv (by omega))
    hproper hres a m

include hf in
/-- **The cells of the alcove.**  With bijective facets and vertices identified by classes of the
whole space, all cells are identified with the functions on the weights, and the components of
the differential are signs. -/
theorem exists_alcoveNormalForm
    (hfacet : ∀ {P : Finset (Σ j, Option (I j))} {i a}, i ∉ P → IsCell (insert i P) →
      Function.Bijective (τ.cellBoundary (h.alcoveCell hinv) a (insert i P) P))
    (ht : ∀ {v a}, IsCell v → v.card = ∑ j, Fintype.card (I j) →
      ∑ j, Fintype.card (I j) ≤ a → Even a → Function.Bijective (t v a))
    (hproper : ∀ v, IsCell v → v.card = ∑ j, Fintype.card (I j) →
      IsProperMap (Set.inclusion (h.alcoveCell_subset hinv v)))
    (hres : ∀ a m, ∃ z : τ.PartK (h.alcovePart hinv) a, ∀ v (hv : IsCell v)
      (hN : v.card = ∑ j, Fintype.card (I j)),
      τ.isBundleMap_id.pullK (h.alcoveCell_subset hinv v) (hproper v hv hN) a z = t v a m) :
    ∃ (s : Finset (Σ j, Option (I j)) → (Σ j, Option (I j)) → ℤ)
      (ε : Finset (Σ j, Option (I j)) → ℤ)
      (e : ∀ Q a, ((∀ j, I j → ℤ) →₀ ℤ) →+ τ.PartK (h.alcoveCell hinv Q) a),
      IsSign s ∧ (∀ Q, ε Q * ε Q = 1) ∧
      (∀ Q a, IsCell Q → ∑ j, Fintype.card (I j) ≤ a + (∑ j, Fintype.card (I j) - Q.card) →
        Even (a + (∑ j, Fintype.card (I j) - Q.card)) → Function.Bijective (e Q a)) ∧
      (∀ Q a, IsCell Q → Q.card = ∑ j, Fintype.card (I j) → ∑ j, Fintype.card (I j) ≤ a →
        Even a → ∀ m, e Q a m = ε Q • t Q a m) ∧
      ∀ Q i a, i ∉ Q → IsCell (insert i Q) →
        ∑ j, Fintype.card (I j) ≤ a + (∑ j, Fintype.card (I j) - Q.card) →
        Even (a + (∑ j, Fintype.card (I j) - Q.card)) → ∀ m,
        τ.cellBoundary (h.alcoveCell hinv) a (insert i Q) Q (e (insert i Q) (a + 1) m) =
          s Q i • e Q a m := by
  obtain ⟨s, ε, hs, hε, hedge⟩ := exists_sign_product (I := I)
  refine ((h.isCellDecomposition_alcoveTower hinv τ hf).exists_cellNormalForm (t := t)
    isFaceSystem_product hs hε hedge eq_or_eq_of_isCell_insert ht hfacet
    (h.exists_cocycle hinv τ hf hproper hres)).elim fun e he => ?_
  exact ⟨s, ε, e, hs, hε, he⟩

section Restrict

variable {T : Type*} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [CompactSpace T]
  {X' P' : Type*} [TopologicalSpace X'] [MulAction T X'] [ContinuousSMul T X'] [T2Space X']
  [LocallyCompactSpace X'] [TopologicalSpace P'] [MulAction T P']
  {σ : CompactOperatorBundle T X' 𝓗 P'} {ψ : T →* K} {g : X' → X} {Fm : P' → P}
  (hb : IsBundleMapAlong ψ σ τ g Fm) (hψ : Continuous ψ) (hp : IsProperMap g)
  {f' : X' → (Σ j, I j) → ℝ} (hinv' : ∀ (k : T) x, f' (k • x) = f' x) (hf' : Continuous f')
  (hg : ∀ x, f (g x) = f' x)

include hg in
omit [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [TopologicalSpace X]
  [ContinuousSMul K X] [T2Space X] [LocallyCompactSpace X] [TopologicalSpace T]
  [IsTopologicalGroup T] [CompactSpace T]
  [TopologicalSpace X'] [ContinuousSMul T X'] [T2Space X'] [LocallyCompactSpace X'] in
/-- The skeleta of the alcove are the preimages of those of the space. -/
theorem alcoveSkeleton_eq_preimage (p : ℕ) :
    (h.alcoveSkeleton hinv' p : Set X') = g ⁻¹' (h.alcoveSkeleton hinv p : Set X) :=
  Set.ext fun x => iff_of_eq (congrArg (· ∈ h.toIsCompactFrame.skeleton p) (hg x).symm)

/-- Restriction of the strata of the space to those of the alcove. -/
abbrev strataRestrict (p j : ℕ) :
    τ.PartK (stratum (h.alcoveSkeleton hinv) p) j →+
      σ.PartK (stratum (h.alcoveSkeleton hinv') p) j :=
  hb.preimagePullK hψ hp
    (IsBundleMapAlong.stratum_preimage (h.alcoveSkeleton_eq_preimage hinv hinv' hg) p) j

include hf hf' in
/-- Restriction of the strata commutes with the differentials. -/
private theorem strataRestrict_differential (p j : ℕ)
    (x : τ.PartK (stratum (h.alcoveSkeleton hinv) p) (j + 1)) :
    h.strataRestrict hinv τ hb hψ hp hinv' hg (p + 1) j ((h.alcoveTower hinv τ hf).differential p j x) =
      (h.alcoveTower hinv' σ hf').differential p j
        (h.strataRestrict hinv τ hb hψ hp hinv' hg p (j + 1) x) :=
  hb.preimagePullK_differential (F := h.alcoveSkeleton hinv)
    (F' := h.alcoveSkeleton hinv') hψ hp (h.alcoveSkeleton_eq_preimage hinv hinv' hg)
    (h.isClosed_skeleton_part hinv hf) (h.skeleton_part_mono hinv)
    (h.isClosed_skeleton_part hinv' hf') (h.skeleton_part_mono hinv') p j x

variable {ℓ : J → ℤ}
  {t : ∀ Q a, ((∀ j, I j → ℤ) →₀ ℤ) →+ σ.PartK (h.alcoveCell hinv' Q) a}
  {im : ∀ _ R : Finset (Σ j, Option (I j)), ∀ a,
    AddSubgroup (σ.PartK (h.alcoveCell hinv' R) a)}

include hf hb hψ hp hf' hg in
/-- **The complex of the strata.**  If the strata restrict injectively to those of
the alcove, with image cut out cell by cell by the images `im`, which facets carry to each other
and which at the vertices are the invariants of the walls, the complex of the strata is the
complex of invariants in high degrees, the component at no walls being the restriction to the
open alcove in the normal form `e` of its cells. -/
theorem exists_isCellComplex (hC : ∀ j, (C j).IsSimple) (hℓ : ∀ j, 0 < ℓ j)
    (hfacet : ∀ {P : Finset (Σ j, Option (I j))} {i a}, i ∉ P → IsCell (insert i P) →
      Function.Bijective (σ.cellBoundary (h.alcoveCell hinv') a (insert i P) P))
    (ht : ∀ {v a}, IsCell v → v.card = ∑ j, Fintype.card (I j) →
      ∑ j, Fintype.card (I j) ≤ a → Even a → Function.Bijective (t v a))
    (hproper : ∀ v, IsCell v → v.card = ∑ j, Fintype.card (I j) →
      IsProperMap (Set.inclusion (h.alcoveCell_subset hinv' v)))
    (hres : ∀ a m, ∃ z : σ.PartK (h.alcovePart hinv') a, ∀ v (hv : IsCell v)
      (hN : v.card = ∑ j, Fintype.card (I j)),
      σ.isBundleMap_id.pullK (h.alcoveCell_subset hinv' v) (hproper v hv hN) a z = t v a m)
    (hvert : ∀ {v : Finset (Σ j, Option (I j))} {a}, IsCell v →
      v.card = ∑ j, Fintype.card (I j) → Odd a → ∀ x : σ.PartK (h.alcoveCell hinv' v) a, x = 0)
    (im_facet : ∀ {P R : Finset (Σ j, Option (I j))} {i a}, P ⊆ R → i ∉ R →
      IsCell (insert i R) → ∑ j, Fintype.card (I j) ≤ a + (∑ j, Fintype.card (I j) - R.card) →
      Even (a + (∑ j, Fintype.card (I j) - R.card)) →
      (im P (insert i R) (a + 1)).map (σ.cellBoundary (h.alcoveCell hinv') a (insert i R) R) =
        im P R a)
    (im_vertex : ∀ {P v : Finset (Σ j, Option (I j))} {a}, P ⊆ v → IsCell v →
      v.card = ∑ j, Fintype.card (I j) → ∑ j, Fintype.card (I j) ≤ a → Even a →
      im P v a = (invariants C ℓ P).toAddSubgroup.map (t v a))
    (hinj : ∀ {p} j, p ≤ ∑ j, Fintype.card (I j) →
      Function.Injective (h.strataRestrict hinv τ hb hψ hp hinv' hg p j))
    (hrange : ∀ {p j}, p ≤ ∑ j, Fintype.card (I j) → ∀ y,
      y ∈ (h.strataRestrict hinv τ hb hψ hp hinv' hg p j).range ↔
        ∀ P, IsCell P → P.card + p = ∑ j, Fintype.card (I j) →
          σ.cellProj (h.alcoveSkeleton hinv') (h.alcoveCell hinv') p j P y ∈ im P P j)
    {c : ℕ} (hc : ∑ j, Fintype.card (I j) ≤ c) (hce : Even c) :
    ∃ (sg : Finset (Σ j, Option (I j)) → (Σ j, Option (I j)) → ℤ)
      (ε : Finset (Σ j, Option (I j)) → ℤ)
      (e : ∀ R a, ((∀ j, I j → ℤ) →₀ ℤ) →+ σ.PartK (h.alcoveCell hinv' R) a)
      (proj : ∀ p j, τ.PartK (stratum (h.alcoveSkeleton hinv) p) (c + j) →+
        (Finset (Σ j, Option (I j)) → (∀ j, I j → ℤ) →₀ ℤ)),
      IsSign sg ∧ ((h.alcoveTower hinv τ hf).shift c).IsCellComplex (∑ j, Fintype.card (I j))
        (invariants C ℓ) sg proj ∧
      (∀ R, ε R * ε R = 1) ∧
      (∀ R a, IsCell R → ∑ j, Fintype.card (I j) ≤ a + (∑ j, Fintype.card (I j) - R.card) →
        Even (a + (∑ j, Fintype.card (I j) - R.card)) → Function.Bijective (e R a)) ∧
      (∀ R a, IsCell R → R.card = ∑ j, Fintype.card (I j) → ∑ j, Fintype.card (I j) ≤ a →
        Even a → ∀ m, e R a m = ε R • t R a m) ∧
      (∀ R i a, i ∉ R → IsCell (insert i R) →
        ∑ j, Fintype.card (I j) ≤ a + (∑ j, Fintype.card (I j) - R.card) →
        Even (a + (∑ j, Fintype.card (I j) - R.card)) → ∀ m,
        σ.cellBoundary (h.alcoveCell hinv') a (insert i R) R (e (insert i R) (a + 1) m) =
          sg R i • e R a m) ∧
      ∀ {j}, Even (∑ j, Fintype.card (I j) + j) → ∀ x,
        e ∅ (c + j) (proj (∑ j, Fintype.card (I j)) j x ∅) =
          σ.cellProj (h.alcoveSkeleton hinv') (h.alcoveCell hinv')
            (∑ j, Fintype.card (I j)) (c + j) ∅
            (h.strataRestrict hinv τ hb hψ hp hinv' hg (∑ j, Fintype.card (I j)) (c + j) x) := by
  refine (h.exists_alcoveNormalForm hinv' σ hf' hfacet ht hproper hres).elim fun sg h1 =>
    h1.elim fun ε h2 => h2.elim fun e h3 => ?_
  refine h3.elim fun hsg h4 => h4.elim fun hε h5 => h5.elim fun he₁ h6 =>
    h6.elim fun he₂ he₃ => ?_
  refine ((h.isCellDecomposition_alcoveTower hinv' σ hf').exists_isCellComplex
      (T' := h.alcoveTower hinv τ hf) (t := t) (e := e) (im := im) isFaceSystem_product hsg hε he₁ he₂ he₃
      im_facet im_vertex (h.eq_zero_of_odd hinv' σ hfacet hvert)
      (fun P hP => invariants_eq_bot hC hℓ hP) (h.strataRestrict hinv τ hb hψ hp hinv' hg)
      (fun {p j} _ x => h.strataRestrict_differential hinv τ hf hb hψ hp hinv' hf' hg p j x)
      hinj hrange hc hce).elim fun proj h7 => ?_
  exact ⟨sg, ε, e, proj, hsg, h7.1, hε, he₁, he₂, he₃, fun hj => h7.2 hj
    (isCell_iff.2 fun _ => ⟨none, Finset.notMem_empty _⟩)⟩

end Restrict

end LieStrata.IsFactorFrame
