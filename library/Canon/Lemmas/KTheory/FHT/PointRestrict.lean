/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PointWeights
import Canon.Lemmas.KTheory.Sections.MapsAlong

/-!
# Weights and maps of twistings over points

A map along a homomorphism of the groups of twistings over points gives a homomorphism of the
extensions of corresponding frames, and its pull-back of suspended groups is the restriction of
characters along it.  So the weights of a class are those of its pull-back.

## Main definitions

* `KTheory.CompactOperatorBundle.IsBundleMapAlong.frameExtensionAlong`: the map of the extensions.

## Main results

* `KTheory.CompactOperatorBundle.IsBundleMapAlong.character_pointEquiv_pullback`: the pull-back
  restricts characters.
* `KTheory.CompactOperatorBundle.IsBundleMapAlong.hasPointWeights_pullback`: it keeps weights.
* `KTheory.CompactOperatorBundle.IsBundleMapAlong.hasPointWeights_of_pullback`: it reflects them
  along a homomorphism onto the group.
* `KTheory.CompactOperatorBundle.IsBundleMap.hasPointWeights_pushK`: extension to a point.
* `KTheory.CompactOperatorBundle.IsBundleMapAlong.isPointMap_restrict`: a map to a group over a
  part that goes to one point.
-/

noncomputable section

open scoped ZeroAtInfty
open ZeroAtInftyContinuousMap LieStrata

namespace KTheory.CompactOperatorBundle.IsBundleMapAlong

variable {Γ Δ X₀ X₁ H P₀ P₁ : Type*} [Group Γ] [TopologicalSpace Γ] [Group Δ] [TopologicalSpace Δ]
  [TopologicalSpace X₀] [MulAction Γ X₀] [ContinuousSMul Γ X₀]
  [TopologicalSpace X₁] [MulAction Δ X₁] [ContinuousSMul Δ X₁]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₀] [MulAction Γ P₀] [TopologicalSpace P₁] [MulAction Δ P₁]
  {τ₀ : CompactOperatorBundle Γ X₀ H P₀} {τ₁ : CompactOperatorBundle Δ X₁ H P₁} {ψ : Δ →* Γ}
  {f : X₁ → X₀} {F' : P₁ → P₀} (hb : IsBundleMapAlong ψ τ₁ τ₀ f F')

/-- **The map of the extensions of corresponding frames.** -/
def frameExtensionAlong (q : P₁) : τ₁.FrameExtension q →* τ₀.FrameExtension (F' q) :=
  MonoidHom.codRestrict ((ψ.comp (τ₁.frameHom q)).prod (τ₁.frameUnitary q))
    (τ₀.frameSubgroup (F' q)) fun e => by
      show ψ (τ₁.frameHom q e) • F' q = τ₀.act (F' q) (τ₁.frameUnitary q e)
      rw [← hb.map_smul, τ₁.frameHom_smul, hb.map_act]

/-- The map of the extensions is continuous. -/
theorem continuous_frameExtensionAlong (hψ : Continuous ψ) (q : P₁) :
    Continuous (hb.frameExtensionAlong q) :=
  continuous_induced_rng.2 ((hψ.comp (τ₁.continuous_frameHom q)).prodMk
    (continuous_pi fun x => τ₁.continuous_frameRep_apply q x))

variable [Subsingleton X₀] [Subsingleton X₁] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]
  [IsTopologicalGroup Δ] [CompactSpace Δ] [T2Space Δ] (hψ : Continuous ψ) (hf : IsProperMap f)

/-- **The pull-back to a point restricts characters** along the map of the extensions. -/
theorem character_pointEquiv_pullback (q : P₁) {j m : ℕ} (hj : j = 2 * m)
    (x : (τ₀.sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0)
    (e : τ₁.FrameExtension q) :
    equivariantK0.character e (τ₁.pointEquiv q hj
        (AlgAction.suspendedRestrict (hb.isEquivariant_pullback hψ hf) (hb.continuous_pullback hf)
          (EuclideanSpace ℝ (Fin j)) x)).1 =
      equivariantK0.character (hb.frameExtensionAlong q e) (τ₀.pointEquiv (F' q) hj x).1 := by
  subst hj
  obtain ⟨y, rfl⟩ := (τ₀.sectionsAction.k0EquivEuclideanEven m).surjective x
  rw [AlgAction.suspendedRestrict_k0EquivEuclideanEven hψ (hb.isEquivariant_pullback hψ hf)
    (hb.continuous_pullback hf) m y, τ₁.pointEquiv_k0EquivEuclideanEven q m,
    τ₀.pointEquiv_k0EquivEuclideanEven (F' q) m]
  refine Eq.trans (congrArg (equivariantK0.character e)
    ((τ₀.isCompactOperatorModel (F' q)).k0Equiv_k0Map_k0Restrict
      (τ₁.isCompactOperatorModel q) hψ (hb.continuous_frameExtensionAlong hψ q) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) (hb.isEquivariant_pullback hψ hf) y)) ?_
  rw [equivariantK0.character_restrictMap]

omit [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [IsTopologicalGroup Δ] [CompactSpace Δ]
  [T2Space Δ] [Subsingleton X₀] [Subsingleton X₁] in
/-- The map of the extensions lies over the homomorphism of the groups. -/
theorem frameHom_frameExtensionAlong (q : P₁) (e : τ₁.FrameExtension q) :
    τ₀.frameHom (F' q) (hb.frameExtensionAlong q e) = ψ (τ₁.frameHom q e) :=
  rfl

variable {ι G X P : Type*} [Fintype ι] [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G X H P} {a : (ι → ℝ) → G}

/-- **The pull-back to a point keeps the weights.** -/
theorem hasPointWeights_pullback {q : P₁} {j m : ℕ} (hj : j = 2 * m)
    {x : (τ₀.sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0} {inc : Γ →* G}
    {F : P₀ → P} {C : τ.SplittingClass a} {g : (ι → ℤ) →₀ ℤ}
    (h : HasPointWeights a C inc F (F' q) (τ₀.pointEquiv (F' q) hj x).1 g) :
    HasPointWeights a C (inc.comp ψ) (F ∘ F') q (τ₁.pointEquiv q hj
      (AlgAction.suspendedRestrict (hb.isEquivariant_pullback hψ hf) (hb.continuous_pullback hf)
        (EuclideanSpace ℝ (Fin j)) x)).1 g := fun S hS hSf e z he hr => by
  rw [hb.character_pointEquiv_pullback hψ hf q hj x e]
  exact h S hS hSf _ z he hr

/-- **The weights of a pull-back are those of the class**, for a homomorphism onto the group. -/
theorem hasPointWeights_of_pullback (hsurj : Function.Surjective ψ) {q : P₁} {j m : ℕ}
    (hj : j = 2 * m) {x : (τ₀.sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0}
    {inc : Γ →* G} {F : P₀ → P} {C : τ.SplittingClass a} {g : (ι → ℤ) →₀ ℤ}
    (h : HasPointWeights a C (inc.comp ψ) (F ∘ F') q (τ₁.pointEquiv q hj
      (AlgAction.suspendedRestrict (hb.isEquivariant_pullback hψ hf) (hb.continuous_pullback hf)
        (EuclideanSpace ℝ (Fin j)) x)).1 g) :
    HasPointWeights a C inc F (F' q) (τ₀.pointEquiv (F' q) hj x).1 g := fun S hS hSf e z he hr => by
  have hinj : Function.Injective F' := fun q₁ q₂ hq => by
    obtain ⟨u, rfl⟩ := τ₁.exists_act_eq q₁ q₂ (Subsingleton.elim _ _)
    rw [hb.map_act] at hq
    exact ((τ₁.act_eq_self_iff q₁ u).2 ((τ₀.act_eq_self_iff (F' q₁) u).1 hq.symm)).symm
  obtain ⟨d, hd⟩ := hsurj (τ₀.frameHom (F' q) e)
  have hmem : (d, τ₀.frameUnitary (F' q) e) ∈ τ₁.frameSubgroup q := hinj (by
    rw [hb.map_smul, hb.map_act, hd]
    exact τ₀.frameHom_smul (F' q) e)
  let e' : τ₁.FrameExtension q := (⟨_, hmem⟩ : τ₁.frameSubgroup q)
  have key : hb.frameExtensionAlong q e' = e := τ₀.frameExtension_ext (F' q) hd rfl
  rw [← key, ← hb.character_pointEquiv_pullback hψ hf q hj x e']
  exact h S hS hSf e' z ((congrArg inc hd).trans he) hr

/-- The weights of a class from those of a class equal to its pull-back. -/
theorem hasPointWeights_of_pullback_eq (hsurj : Function.Surjective ψ) {q : P₁} {j m : ℕ}
    (hj : j = 2 * m) {x : (τ₀.sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0}
    {y : (τ₁.sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0}
    (hxy : AlgAction.suspendedRestrict (hb.isEquivariant_pullback hψ hf)
      (hb.continuous_pullback hf) (EuclideanSpace ℝ (Fin j)) x = y)
    {inc : Γ →* G} {F : P₀ → P} {C : τ.SplittingClass a} {g : (ι → ℤ) →₀ ℤ}
    (h : HasPointWeights a C (inc.comp ψ) (F ∘ F') q (τ₁.pointEquiv q hj y).1 g) :
    HasPointWeights a C inc F (F' q) (τ₀.pointEquiv (F' q) hj x).1 g := by
  subst hxy
  exact hb.hasPointWeights_of_pullback hψ hf hsurj hj h

omit [Subsingleton X₀] [Subsingleton X₁] [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ]
  [IsTopologicalGroup Δ] [CompactSpace Δ] [T2Space Δ] in
/-- A map to a twisting over a group along an injective homomorphism, restricted to a part that
goes to the point `c`, is a map of twistings over a point. -/
theorem isPointMap_restrict {inc : Γ →* G} {g : X₀ → X} {F : P₀ → P}
    (hb : IsBundleMapAlong inc τ₀ τ g F) (hinc : Continuous inc) (hinj : Function.Injective inc)
    {S : SubMulAction Γ X₀} {c : X} (hc : ∀ u ∈ S, g u = c) :
    IsPointMap (τ₀.restrict S) τ inc (fun p => F p.1) c where
  continuous_inc := hinc
  injective_inc := hinj
  proj_map p := (hb.proj_map p.1).trans (hc _ p.2)
  map_act p u := hb.map_act p.1 u
  map_smul k p := hb.map_smul k p.1

end KTheory.CompactOperatorBundle.IsBundleMapAlong

namespace KTheory

/-- A map after the change of group along the identity is the map. -/
theorem AlgAction.k0Map_k0Restrict_id_eq {Γ A B : Type*} [Group Γ] [TopologicalSpace Γ]
    [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
    (α : AlgAction Γ A) {β : AlgAction Γ B} {g : A →ₙₐ[ℂ] B}
    (hg' : (α.comap (MonoidHom.id Γ) continuous_id).IsEquivariant β g)
    (hg : α.IsEquivariant β g) (x : α.k0) :
    AlgAction.k0Map g hg' (α.k0Restrict (MonoidHom.id Γ) continuous_id x) =
      AlgAction.k0Map g hg x := by
  have he : (α.comap (MonoidHom.id Γ) continuous_id).IsEquivariant α (NonUnitalAlgHom.id ℂ A) :=
    fun _ _ => rfl
  refine Eq.trans ?_ (congrArg (AlgAction.k0Map g hg) (α.k0Map_k0Restrict_id he (fun _ => rfl) x))
  refine Eq.trans ?_ (AlgAction.k0Map_k0Map he hg
    (α.k0Restrict (MonoidHom.id Γ) continuous_id x)).symm
  exact AlgAction.k0Map_congr hg' (hg.comp he) (fun _ => rfl) _

end KTheory

namespace KTheory.CompactOperatorBundle

variable {Γ X₀ X₁ H P₀ P₁ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [CompactSpace Γ] [TopologicalSpace X₀] [MulAction Γ X₀] [ContinuousSMul Γ X₀]
  [TopologicalSpace X₁] [MulAction Γ X₁] [ContinuousSMul Γ X₁]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₀] [MulAction Γ P₀] [TopologicalSpace P₁] [MulAction Γ P₁]
  {τ₀ : CompactOperatorBundle Γ X₀ H P₀} {τ₁ : CompactOperatorBundle Γ X₁ H P₁} {f : X₁ → X₀}
  {F' : P₁ → P₀} {S : SubMulAction Γ X₀} {S' : SubMulAction Γ X₁}

omit [IsTopologicalGroup Γ] [CompactSpace Γ] in
/-- A map of twistings is a map along the identity of the group. -/
theorem IsBundleMap.isBundleMapAlong_id (hb : IsBundleMap τ₁ τ₀ f F') :
    IsBundleMapAlong (MonoidHom.id Γ) τ₁ τ₀ f F' :=
  ⟨hb.continuous_map, hb.proj_map, hb.map_act, hb.map_smul⟩

/-- The pull-back along a map of twistings, as one along the identity of the group. -/
theorem IsBundleMap.pullK_isBundleMapAlong_id (hb : IsBundleMap τ₁ τ₀ f F')
    (h : Set.MapsTo f S' S) (hp : IsProperMap (h.restrict f S' S)) (j : ℕ)
    (x : τ₀.PartK S j) :
    hb.isBundleMapAlong_id.pullK continuous_id h hp j x = hb.pullK h hp j x := by
  exact (hb.isBundleMapAlong_id.pullK_apply continuous_id h hp j x).trans
    (AlgAction.k0Map_k0Restrict_id_eq _ _ _ x)

/-- **Extension to a part with one point keeps the weights.** -/
theorem IsBundleMap.hasPointWeights_pushK [T2Space X₀] [T2Space Γ] [Subsingleton S] [Subsingleton S']
    (hb : IsBundleMap τ₁ τ₀ f F') (h : Set.MapsTo f S' S)
    (ho : Topology.IsOpenEmbedding (h.restrict f (S' : Set X₁) (S : Set X₀))) {q : τ₁.frames S'}
    {q₀ : τ₀.frames S} (hq₀ : q₀.1 = F' q.1) {j m : ℕ} (hj : j = 2 * m) (x : τ₁.PartK S' j) {ι G X P : Type*} [Fintype ι] [Group G]
    [TopologicalSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P} {a : (ι → ℝ) → G}
    {C : τ.SplittingClass a} {inc : Γ →* G} {F : P₀ → P} {g : (ι → ℤ) →₀ ℤ}
    (hw : HasPointWeights a C inc (fun p => F (F' p.1)) q
      ((τ₁.restrict S').pointEquiv q hj x).1 g) :
    HasPointWeights a C inc (fun p => F p.1) q₀
      ((τ₀.restrict S).pointEquiv q₀ hj (hb.pushK h ho j x)).1 g := by
  obtain rfl : q₀ = ⟨F' q.1, show τ₀.proj (F' q.1) ∈ (S : Set X₀) by
      rw [hb.proj_map]; exact h q.2⟩ := Subtype.ext hq₀
  have hsurj : Function.Surjective (h.restrict f (S' : Set X₁) (S : Set X₀)) := fun y =>
    ⟨⟨τ₁.proj q.1, q.2⟩, @Subsingleton.elim S ‹_› _ y⟩
  have hp : IsProperMap (h.restrict f (S' : Set X₁) (S : Set X₀)) :=
    ((Equiv.ofBijective _ ⟨ho.injective, hsurj⟩).toHomeomorphOfIsInducing
      ho.isInducing).isProperMap
  have key : hb.isBundleMapAlong_id.pullK continuous_id h hp j (hb.pushK h ho j x) = x :=
    (hb.pullK_isBundleMapAlong_id h hp j _).trans (hb.pullK_pushK h ho hp j x)
  exact (hb.isBundleMapAlong_id.restrictParts h).hasPointWeights_of_pullback_eq continuous_id hp
    (fun k => ⟨k, rfl⟩) hj (hxy := key) hw

end KTheory.CompactOperatorBundle
