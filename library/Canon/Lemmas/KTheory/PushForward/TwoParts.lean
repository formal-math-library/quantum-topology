/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.BundlePush
import Canon.Lemmas.KTheory.FHT.PointRestrict
import Canon.Lemmas.KTheory.Sections.Pieces
import Canon.Lemmas.FurtherNotions.TwistedDegree.Pullback

/-!
# Twisted classes of a space cut into two open parts

A twisted class of a space that is the disjoint union of two open parts is the sum of the extensions
by zero of its restrictions to the parts.

## Main results

* `KTheory.CompactOperatorBundle.IsBundleMap.push_k0Map_add`.
-/

noncomputable section

open Topology

namespace KTheory

/-- A split extension splits the groups. -/
theorem AlgAction.IsExtension.k0Map_add_k0Map {G I A B : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [NonUnitalNormedRing I]
    [NormedSpace ℂ I] [IsScalarTower ℂ I I] [SMulCommClass ℂ I I] [NonUnitalNormedRing A]
    [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [NonUnitalNormedRing B]
    [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
    [CompleteSpace A] [CompleteSpace B] {η : AlgAction G I} {α : AlgAction G A}
    {β : AlgAction G B} {i : I →ₙₐ[ℂ] A} {p : A →ₙₐ[ℂ] B} (h : IsExtension η α β i p)
    {j : B →ₙₐ[ℂ] A} {r : A →ₙₐ[ℂ] I} (hj : β.IsEquivariant α j) (hr : α.IsEquivariant η r)
    (hri : ∀ x, r (i x) = x) (hpj : ∀ y, p (j y) = y) (hrj : ∀ y, r (j y) = 0) (x : α.k0) :
    k0Map j hj (k0Map p h.right_equivariant x) + k0Map i h.left_equivariant (k0Map r hr x) = x :=
  add_eq_of_split (fun y => (k0Map_k0Map _ _ y).trans (k0Map_eq_id _ hpj y))
    (fun y => (k0Map_k0Map _ _ y).trans (k0Map_eq_id _ hri y))
    (fun _ => ⟨h.exists_k0Map_eq, fun ⟨y, hy⟩ => hy ▸ h.k0Map_k0Map_eq_zero y⟩)
    (fun y => (k0Map_k0Map _ _ y).trans (k0Map_eq_zero _ hrj y)) x

namespace CompactOperatorBundle

variable {G X X₀ X₁ H P P₀ P₁ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]
  [TopologicalSpace X₀] [MulAction G X₀] [ContinuousSMul G X₀]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P₀] [MulAction G P₀]
  [TopologicalSpace P₁] [MulAction G P₁] {τ : CompactOperatorBundle G X H P}
  {τ₀ : CompactOperatorBundle G X₀ H P₀} {τ₁ : CompactOperatorBundle G X₁ H P₁}
  {f₀ : X₀ → X} {F₀ : P₀ → P} {f₁ : X₁ → X} {F₁ : P₁ → P}

omit [T2Space X] in
/-- Pull-back along the identity of the group is the map of the sections. -/
theorem IsBundleMap.k0Map_eq_k0Map_pullback {f : X₀ → Along (.id G) X} {F : P₀ → Along (.id G) P}
    (hF : IsBundleMap τ₀ (τ.along (.id G)) f F) (hf : IsProperMap f)
    (h₀ : IsBundleMap τ₀ τ f₀ F₀) (hf₀ : IsProperMap f₀) (e : ∀ q, (F q).out = F₀ q)
    (x : τ.sectionsAction.k0) :
    hF.k0Map hf (τ.twistedKEquiv x).1 = (τ₀.twistedKEquiv (AlgAction.k0Map (h₀.pullback hf₀)
      (h₀.isEquivariant_pullback hf₀) x)).1 := by
  have h₁ := (FurtherNotions.TwistedDegree.k0Map_eq_pullClass hF hf (τ.twistedKEquiv x).1).trans
    ((FurtherNotions.TwistedDegree.isBundleMapAlong_out hF).pullClass_coe hf
      (ContinuousMonoidHom.id G).continuous x)
  refine h₁.trans (congrArg (fun u => (τ₀.twistedKEquiv u).1) ?_)
  have h₂ := AlgAction.k0Map_k0Restrict_id_eq τ.sectionsAction
    (g := h₀.pullback hf₀) (h₀.isEquivariant_pullback hf₀) (h₀.isEquivariant_pullback hf₀) x
  refine Eq.trans (AlgAction.k0Map_congr _ _ (fun s => Sections.ext fun q => ?_) _) h₂
  exact congrArg s (e q)

/-- **A class is the sum of the extensions of its restrictions** to two open parts that are
complements of each other. -/
theorem IsBundleMap.k0Map_extend_add [LocallyCompactSpace X] (h₀ : IsBundleMap τ₀ τ f₀ F₀)
    (h₁ : IsBundleMap τ₁ τ f₁ F₁) (ho₀ : IsOpenEmbedding f₀) (ho₁ : IsOpenEmbedding f₁)
    (hc : IsCompl (Set.range f₀) (Set.range f₁)) (hp₀ : IsProperMap f₀) (hp₁ : IsProperMap f₁)
    (x : τ.sectionsAction.k0) :
    AlgAction.k0Map (h₁.extend ho₁) (h₁.isEquivariant_extend ho₁)
        (AlgAction.k0Map (h₁.pullback hp₁) (h₁.isEquivariant_pullback hp₁) x) +
      AlgAction.k0Map (h₀.extend ho₀) (h₀.isEquivariant_extend ho₀)
        (AlgAction.k0Map (h₀.pullback hp₀) (h₀.isEquivariant_pullback hp₀) x) = x :=
  (h₁.isExtension h₀ (.of_continuous_injective_isClosedMap ho₁.continuous ho₁.injective
    hp₁.isClosedMap) ho₀ hc).k0Map_add_k0Map _ _
      (fun s => Sections.ext fun p => h₀.extend_apply_map ho₀ s p)
      (fun s => Sections.ext fun p => h₁.extend_apply_map ho₁ s p)
      (fun s => h₀.pullback_extend h₁ hp₀ ho₁ hc.symm.disjoint s) x

/-- The extension by zero is the map of the sections. -/
theorem IsBundleMap.push_twistedKEquiv (h₀ : IsBundleMap τ₀ τ f₀ F₀) (hf₀ : IsOpenEmbedding f₀)
    (x : τ₀.sectionsAction.k0) : h₀.push hf₀ (τ₀.twistedKEquiv x).1 =
      (τ.twistedKEquiv (AlgAction.k0Map (h₀.extend hf₀) (h₀.isEquivariant_extend hf₀) x)).1 :=
  rfl

/-- **A twisted class is the sum of the extensions of its restrictions** to two open parts that are
complements of each other. -/
theorem IsBundleMap.push_k0Map_add [LocallyCompactSpace X] (h₀ : IsBundleMap τ₀ τ f₀ F₀)
    (h₁ : IsBundleMap τ₁ τ f₁ F₁) (ho₀ : IsOpenEmbedding f₀) (ho₁ : IsOpenEmbedding f₁)
    (hc : IsCompl (Set.range f₀) (Set.range f₁)) (hp₀ : IsProperMap f₀) (hp₁ : IsProperMap f₁)
    {g₀ : X₀ → Along (.id G) X} {B₀ : P₀ → Along (.id G) P} {g₁ : X₁ → Along (.id G) X}
    {B₁ : P₁ → Along (.id G) P} (hb₀ : IsBundleMap τ₀ (τ.along (.id G)) g₀ B₀)
    (hb₁ : IsBundleMap τ₁ (τ.along (.id G)) g₁ B₁) (hg₀ : IsProperMap g₀) (hg₁ : IsProperMap g₁)
    (e₀ : ∀ q, (B₀ q).out = F₀ q) (e₁ : ∀ q, (B₁ q).out = F₁ q) (x : τ.twistedK) :
    h₁.push ho₁ (hb₁.k0Map hg₁ x.1) + h₀.push ho₀ (hb₀.k0Map hg₀ x.1) = x.1 := by
  obtain ⟨y, rfl⟩ := τ.twistedKEquiv.surjective x
  rw [hb₀.k0Map_eq_k0Map_pullback hg₀ h₀ hp₀ e₀, hb₁.k0Map_eq_k0Map_pullback hg₁ h₁ hp₁ e₁,
    h₀.push_twistedKEquiv, h₁.push_twistedKEquiv]
  have h := h₀.k0Map_extend_add h₁ ho₀ ho₁ hc hp₀ hp₁ y
  exact (congrArg Subtype.val (τ.twistedKEquiv.map_add _ _)).symm.trans
    (congrArg (fun u => (τ.twistedKEquiv u).1) h)

end CompactOperatorBundle

end KTheory
