/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.SkeletalTower
import Canon.Lemmas.KTheory.Sections.Cover
import Canon.Lemmas.KTheory.Sections.Exact

/-!
# The groups of a filtration of the base of a twisting

For closed invariant parts `F 0 ⊆ F 1 ⊆ ⋯` of the base of a twisting the differences are the
strata.  The sections over a stratum, over its skeleton and over the skeleton below form an
extension, so the suspended groups of the skeleta and of the strata form a
`KTheory.SkeletalTower`.

## Main results

* `KTheory.CompactOperatorBundle.stratum`: the strata of a filtration.
* `KTheory.CompactOperatorBundle.skeletaTower`: the exact sequences.
* `KTheory.CompactOperatorBundle.IsBundleMap.suspendedK0EquivOfHomeomorph`: invariance under
  homeomorphisms of the base.
* `KTheory.CompactOperatorBundle.suspendedK0EquivRestrict`: a part that is the whole base.
-/

open Topology
open scoped ZeroAtInfty
open ZeroAtInftyContinuousMap

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X H P : Type*} [Group G] [MulAction G X] (F : ℕ → SubMulAction G X)

/-- The strata of a filtration by invariant parts: the lowest part and the differences. -/
def stratum : ℕ → SubMulAction G X
  | 0 => F 0
  | p + 1 =>
    { carrier := (F (p + 1) : Set X) \ F p
      smul_mem' := fun g x hx => ⟨(F (p + 1)).smul_mem g hx.1, fun h => hx.2 (by
        simpa using (F p).smul_mem g⁻¹ h)⟩ }

/-- A stratum lies in its skeleton. -/
theorem stratum_subset : ∀ p, (stratum F p : Set X) ⊆ F p
  | 0 => subset_rfl
  | _ + 1 => fun _ hx => hx.1

/-- The points of the stratum above a skeleton. -/
theorem mem_stratum_succ {p : ℕ} {x : X} :
    x ∈ stratum F (p + 1) ↔ x ∈ F (p + 1) ∧ x ∉ F p :=
  Iff.rfl

variable {F} [TopologicalSpace X] (hclosed : ∀ p, IsClosed (F p : Set X))

include hclosed in
/-- A stratum is open in its skeleton. -/
theorem isOpenEmbedding_stratum (p : ℕ) :
    IsOpenEmbedding fun x : stratum F p => (⟨x.1, stratum_subset F p x.2⟩ : F p) := by
  refine IsOpenEmbedding.inclusion (stratum_subset F p) ?_
  rcases p with _ | p
  · exact (Set.preimage_eq_univ_iff.2 fun x hx => by simpa using hx :
      (Subtype.val ⁻¹' (F 0 : Set X) : Set (F 0 : Set X)) = Set.univ) ▸ isOpen_univ
  · rw [show (Subtype.val ⁻¹' (stratum F (p + 1) : Set X) : Set (F (p + 1) : Set X)) =
      Subtype.val ⁻¹' (F p : Set X)ᶜ from Set.ext fun x => ⟨fun h => h.2, fun h => ⟨x.2, h⟩⟩]
    exact (hclosed p).isOpen_compl.preimage continuous_subtype_val

variable (hmono : ∀ p, (F p : Set X) ⊆ F (p + 1))

omit [TopologicalSpace X] in
/-- A stratum and the skeleton below are complementary in the skeleton. -/
theorem isCompl_stratum (p : ℕ) :
    IsCompl (Set.range fun x : stratum F (p + 1) =>
        (⟨x.1, stratum_subset F (p + 1) x.2⟩ : F (p + 1)))
      (Set.range fun x : F p => (⟨x.1, hmono p x.2⟩ : F (p + 1))) := by
  refine IsCompl.of_eq (Set.eq_empty_iff_forall_notMem.2 fun y hy => ?_)
    (Set.eq_univ_iff_forall.2 fun y => ?_)
  · obtain ⟨⟨x, rfl⟩, z, hz⟩ := hy
    exact x.2.2 ((congrArg Subtype.val hz : z.1 = x.1) ▸ z.2)
  · by_cases h : y.1 ∈ F p
    · exact Or.inr ⟨⟨y.1, h⟩, rfl⟩
    · exact Or.inl ⟨⟨y.1, y.2, h⟩, rfl⟩

variable [TopologicalSpace G] [ContinuousSMul G X] [T2Space X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)

/-- Extension by zero from a stratum to its skeleton. -/
def stratumExtend (p : ℕ) :
    (τ.restrict (stratum F p)).Sections →ₙₐ[ℂ] (τ.restrict (F p)).Sections :=
  (τ.isBundleMap_restrict_inclusion (stratum F p) (stratum_subset F p)).extend
    (isOpenEmbedding_stratum hclosed p)

/-- Extension by zero from a stratum is continuous. -/
theorem continuous_stratumExtend (p : ℕ) : Continuous (τ.stratumExtend hclosed p) :=
  IsBundleMap.continuous_extend _ _

variable [IsTopologicalGroup G] [CompactSpace G]

/-- Extension by zero from a stratum commutes with the actions. -/
theorem isEquivariant_stratumExtend (p : ℕ) :
    (τ.restrict (stratum F p)).sectionsAction.IsEquivariant (τ.restrict (F p)).sectionsAction
      (τ.stratumExtend hclosed p) :=
  IsBundleMap.isEquivariant_extend _ _

variable [LocallyCompactSpace X]

/-- **The sections over a stratum, its skeleton and the skeleton below form an extension.** -/
theorem isExtension_stratum (p : ℕ) :
    AlgAction.IsExtension (τ.restrict (stratum F (p + 1))).sectionsAction
      (τ.restrict (F (p + 1))).sectionsAction (τ.restrict (F p)).sectionsAction
      (τ.stratumExtend hclosed (p + 1)) (τ.restrictMap (hmono p) (hclosed p)) :=
  have : LocallyCompactSpace (F (p + 1)) := (hclosed (p + 1)).locallyCompactSpace
  (τ.isBundleMap_restrict_inclusion (F p) (hmono p)).isExtension
    (τ.isBundleMap_restrict_inclusion (stratum F (p + 1)) (stratum_subset F (p + 1)))
    (isClosedEmbedding_inclusion (hmono p) (hclosed p)) (isOpenEmbedding_stratum hclosed (p + 1))
    (isCompl_stratum hmono p)

omit [LocallyCompactSpace X] in
/-- The lowest stratum is the lowest skeleton, in every suspension. -/
theorem bijective_stratumExtend_zero (Y : Type*) [TopologicalSpace Y] :
    Function.Bijective (AlgAction.k0Map
      (mapValues Y (τ.stratumExtend hclosed 0) (τ.continuous_stratumExtend hclosed 0))
      ((τ.isEquivariant_stratumExtend hclosed 0).mapValues
        (τ.continuous_stratumExtend hclosed 0))) := by
  have hb := τ.isBundleMap_restrict_inclusion (stratum F 0) (stratum_subset F 0)
  have hp : IsProperMap fun x : stratum F 0 => (⟨x.1, stratum_subset F 0 x.2⟩ : F 0) :=
    (Homeomorph.refl (F 0)).isProperMap
  have h₁ : ∀ s, hb.pullback hp (τ.stratumExtend hclosed 0 s) = s := fun s =>
    Sections.ext fun p => hb.extend_apply_map (isOpenEmbedding_stratum hclosed 0) s p
  have h₂ : ∀ s, τ.stratumExtend hclosed 0 (hb.pullback hp s) = s := fun s =>
    Sections.ext fun q => hb.extend_apply_map (isOpenEmbedding_stratum hclosed 0)
      (hb.pullback hp s) ⟨q.1, q.2⟩
  exact (AlgAction.k0Equiv _ (mapValues Y (hb.pullback hp) (hb.continuous_pullback hp))
    ((τ.isEquivariant_stratumExtend hclosed 0).mapValues
      (τ.continuous_stratumExtend hclosed 0))
    ((hb.isEquivariant_pullback hp).mapValues (hb.continuous_pullback hp))
    (fun φ => ZeroAtInftyContinuousMap.ext fun y => h₁ (φ y))
    fun φ => ZeroAtInftyContinuousMap.ext fun y => h₂ (φ y)).bijective

/-- **The exact sequences of a filtration of the base by closed invariant parts**, in all
suspensions. -/
def skeletaTower :
    SkeletalTower
      (fun p j => ↥((τ.restrict (F p)).sectionsAction.zeroAtInfty
        (EuclideanSpace ℝ (Fin j))).k0)
      (fun p j => ↥((τ.restrict (stratum F p)).sectionsAction.zeroAtInfty
        (EuclideanSpace ℝ (Fin j))).k0) :=
  AlgAction.skeletalTower (τ.isExtension_stratum hclosed hmono)
    (τ.continuous_stratumExtend hclosed) (τ.isEquivariant_stratumExtend hclosed)
    fun j => τ.bijective_stratumExtend_zero hclosed (EuclideanSpace ℝ (Fin j))

omit [LocallyCompactSpace X] in
/-- A map of twistings over a homeomorphism gives an isomorphism of the suspended groups. -/
def IsBundleMap.suspendedK0EquivOfHomeomorph {X' P' : Type*} [TopologicalSpace X']
    [MulAction G X'] [ContinuousSMul G X'] [TopologicalSpace P'] [MulAction G P']
    {τ : CompactOperatorBundle G X H P} {τ' : CompactOperatorBundle G X' H P'} {e : X' ≃ₜ X}
    {F' : P' → P} (hb : IsBundleMap τ' τ e F') (Y : Type*) [TopologicalSpace Y] :
    (τ.sectionsAction.zeroAtInfty Y).k0 ≃+ (τ'.sectionsAction.zeroAtInfty Y).k0 :=
  AlgAction.k0Equiv (mapValues Y (hb.pullback e.isProperMap) (hb.continuous_pullback _))
    (mapValues Y (hb.extend e.isOpenEmbedding) (hb.continuous_extend e.isOpenEmbedding))
    ((hb.isEquivariant_pullback _).mapValues (hb.continuous_pullback _))
    ((hb.isEquivariant_extend e.isOpenEmbedding).mapValues
      (hb.continuous_extend e.isOpenEmbedding))
    (fun φ => ZeroAtInftyContinuousMap.ext fun y => Sections.ext fun q => by
      obtain ⟨p, rfl⟩ : q ∈ Set.range F' := by simp [hb.range_eq]
      exact hb.extend_apply_map e.isOpenEmbedding _ p)
    fun φ => ZeroAtInftyContinuousMap.ext fun y => Sections.ext fun p =>
      hb.extend_apply_map e.isOpenEmbedding (φ y) p

omit [LocallyCompactSpace X] in
/-- The groups over an invariant part that is the whole base are those of the base. -/
def suspendedK0EquivRestrict {S : SubMulAction G X} (hS : (S : Set X) = Set.univ) (Y : Type*)
    [TopologicalSpace Y] :
    (τ.sectionsAction.zeroAtInfty Y).k0 ≃+
      ((τ.restrict S).sectionsAction.zeroAtInfty Y).k0 :=
  IsBundleMap.suspendedK0EquivOfHomeomorph
    (e := (Homeomorph.setCongr hS).trans (Homeomorph.Set.univ X)) (τ.isBundleMap_restrict S) Y

end KTheory.CompactOperatorBundle
