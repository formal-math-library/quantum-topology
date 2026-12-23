/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.IdempotentOps
import Canon.Lemmas.KTheory.FHT.ClassCharacter
import Canon.Lemmas.KTheory.FHT.TwistedInvariants
import Canon.Lemmas.KTheory.Sections.PointGroups

/-!
# The weights of a class at a point

A twisting over one point, whose frames map to the frames of a twisting over a point fixed by a
torus, has for a class of splittings at that point a representation of the coordinates in the
extension of a frame.  The weights of a class in the representation ring of the extension are the
coefficients of its character along this representation.  They are unique and natural in the
group.

## Main definitions

* `KTheory.CompactOperatorBundle.IsPointMap`: the map of the frames.
* `KTheory.CompactOperatorBundle.HasPointWeights`: the weights of a class.

## Main results

* `KTheory.CompactOperatorBundle.IsPointMap.exists_section`: the representation.
* `KTheory.CompactOperatorBundle.IsPointMap.hasPointWeights_unique`: uniqueness.
* `KTheory.CompactOperatorBundle.HasPointWeights.comapGroup`: naturality.
-/

noncomputable section

open LieStrata Topology

namespace KTheory

/-- The character of a restriction is the character at the image. -/
theorem equivariantK0.character_restrictMap {G K : Type*} [Group G] [Group K] [TopologicalSpace G]
    [TopologicalSpace K] {φ : K →* G} (hφ : Continuous φ) (k : K)
    (y : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))) :
    equivariantK0.character k (KTheory.restrictMap (σ := (1 : G →* (ℂ →ₐ[ℂ] ℂ)))
        (σ' := (1 : K →* (ℂ →ₐ[ℂ] ℂ))) (f := AlgHom.id ℂ ℂ) (fun _ _ => rfl) hφ y) =
      equivariantK0.character (φ k) y := by
  obtain ⟨P, Q, rfl⟩ := exists_eq_of_sub_of y
  simp [KTheory.restrictMap_of, equivariantK0.character_of, mapIdempotent, Matrix.map_id]

/-- The coefficients of a finite combination of characters of weights are unique. -/
theorem eq_of_weightExp_sum_eq {ι : Type*} [Fintype ι] {g g' : (ι → ℤ) →₀ ℤ}
    (h : ∀ z, (g.sum fun μ a => (a : ℂ) * weightExp μ z) =
      g'.sum fun μ a => (a : ℂ) * weightExp μ z) : g = g' := by
  let c : (ι → ℤ) → (Multiplicative (ι → ℝ) →* ℂ) := fun μ =>
    { toFun := fun z => (weightExp μ z.toAdd : ℂ)
      map_one' := by simp [weightExp]
      map_mul' := fun z z' => by simp [weightExp_add] }
  have hc : Function.Injective c := fun μ ν hμν => weightExp_injective (funext fun z =>
    Subtype.ext (DFunLike.congr_fun hμν (Multiplicative.ofAdd z)))
  refine Finsupp.mapDomain_injective hc (LieStrata.eq_of_hom_sum_eq fun z => ?_)
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by push_cast; ring),
    Finsupp.sum_mapDomain_index (fun _ => by simp) fun _ _ _ => by push_cast; ring]
  exact h z.toAdd

namespace CompactOperatorBundle

variable {ι G X H P Γ X₀ P₀ : Type*} [Fintype ι] [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G X H P} {a : (ι → ℝ) → G}
  [Group Γ] [TopologicalSpace Γ] [TopologicalSpace X₀] [MulAction Γ X₀] [ContinuousSMul Γ X₀]
  [TopologicalSpace P₀] [MulAction Γ P₀] {τ₀ : CompactOperatorBundle Γ X₀ H P₀}

/-- `F` maps the frames of a twisting over one point to the frames over the point `c`, along the
injective continuous homomorphism `inc`. -/
structure IsPointMap (τ₀ : CompactOperatorBundle Γ X₀ H P₀) (τ : CompactOperatorBundle G X H P)
    (inc : Γ →* G) (F : P₀ → P) (c : X) : Prop where
  /-- The homomorphism is continuous. -/
  continuous_inc : Continuous inc
  /-- The homomorphism is injective. -/
  injective_inc : Function.Injective inc
  /-- The frames lie over the point. -/
  proj_map : ∀ q, τ.proj (F q) = c
  /-- The map commutes with changes of frames. -/
  map_act : ∀ q u, F (τ₀.act q u) = τ.act (F q) u
  /-- The map commutes with the groups. -/
  map_smul : ∀ (g : Γ) q, F (g • q) = inc g • F q

/-- The class `y` in the representation ring of the extension of the frame `p₀` **has the weights
`g`** for the class `C` of splittings: for every representative `S` with the frame `F p₀`, at an
element over the torus point of `z` that acts by `S.rep z` its character is the combination with
coefficients `g` of the characters of the weights at `z`. -/
def HasPointWeights (a : (ι → ℝ) → G) (C : τ.SplittingClass a) (inc : Γ →* G) (F : P₀ → P)
    (p₀ : P₀) (y : equivariantK0 (1 : τ₀.FrameExtension p₀ →* (ℂ →ₐ[ℂ] ℂ)))
    (g : (ι → ℤ) →₀ ℤ) : Prop :=
  ∀ S : τ.TorusSplitting a, S.toClass = C → S.frame = F p₀ → ∀ (e : τ₀.FrameExtension p₀) z,
    inc (τ₀.frameHom p₀ e) = a z → τ₀.frameRep p₀ e = (S.rep z : H →L[ℂ] H) →
      equivariantK0.character e y = g.sum fun μ k => (k : ℂ) * weightExp μ z

/-- The weights add. -/
theorem HasPointWeights.add {C : τ.SplittingClass a} {inc : Γ →* G} {F : P₀ → P} {p₀ : P₀}
    {y y' : equivariantK0 (1 : τ₀.FrameExtension p₀ →* (ℂ →ₐ[ℂ] ℂ))} {g g' : (ι → ℤ) →₀ ℤ}
    (h : HasPointWeights a C inc F p₀ y g) (h' : HasPointWeights a C inc F p₀ y' g') :
    HasPointWeights a C inc F p₀ (y + y') (g + g') := fun S hS hf e z he hr => by
  rw [map_add, h S hS hf e z he hr, h' S hS hf e z he hr,
    Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by push_cast; ring]

/-- **The weights are natural in the group.** -/
theorem HasPointWeights.comapGroup {inc : Γ →* G} {F : P₀ → P} {p₀ : P₀} {K : Type*} [Group K] [TopologicalSpace K] [MulAction K X₀]
    [ContinuousSMul K X₀] [MulAction K P₀] (φ : K →* Γ) (hφ : Continuous φ)
    (hX : ∀ (k : K) (x : X₀), k • x = φ k • x) (hP : ∀ (k : K) (q : P₀), k • q = φ k • q)
    {C : τ.SplittingClass a} {y : equivariantK0 (1 : τ₀.FrameExtension p₀ →* (ℂ →ₐ[ℂ] ℂ))}
    {g : (ι → ℤ) →₀ ℤ} (h : HasPointWeights a C inc F p₀ y g) :
    HasPointWeights (τ₀ := τ₀.comapGroup φ hφ hX hP) a C (inc.comp φ) F p₀
      (KTheory.restrictMap (σ := (1 : τ₀.FrameExtension p₀ →* (ℂ →ₐ[ℂ] ℂ)))
        (σ' := (1 : (τ₀.comapGroup φ hφ hX hP).FrameExtension p₀ →* (ℂ →ₐ[ℂ] ℂ)))
        (f := AlgHom.id ℂ ℂ) (fun _ _ => rfl) (τ₀.continuous_frameExtensionMap p₀ φ hφ hX hP) y)
      g := fun S hS hf e z he hr => by
  rw [equivariantK0.character_restrictMap]
  exact h S hS hf _ z he hr

namespace IsPointMap

variable {inc : Γ →* G} {F : P₀ → P} {c : X} (hF : IsPointMap τ₀ τ inc F c) {p₀ : P₀}

include hF

variable [Subsingleton X₀]

/-- The map of the frames is injective. -/
theorem injective : Function.Injective F := fun q q' h => by
  obtain ⟨u, rfl⟩ := τ₀.exists_act_eq q q' (Subsingleton.elim _ _)
  rw [hF.map_act] at h
  exact ((τ₀.act_eq_self_iff q u).2 ((τ.act_eq_self_iff (F q) u).1 h.symm)).symm

omit [Fintype ι] in
/-- **The representation of the coordinates in the extension** given by a splitting at the point,
for a torus in the image of the group. -/
theorem exists_section [CompactSpace Γ] [T2Space G] (ha : Continuous a)
    (ha_add : ∀ z z', a (z + z') = a z * a z') (ha_int : ∀ m : ι → ℤ, a (fun i => (m i : ℝ)) = 1)
    (harange : ∀ z, a z ∈ Set.range inc) (S : τ.TorusSplitting a) (hS : S.frame = F p₀) :
    ∃ s : (ι → ℝ) → τ₀.FrameExtension p₀, Continuous s ∧ (∀ z z', s (z + z') = s z * s z') ∧
      (∀ m : ι → ℤ, s (fun i => (m i : ℝ)) = 1) ∧
      ∀ z, inc (τ₀.frameHom p₀ (s z)) = a z ∧ τ₀.frameRep p₀ (s z) = (S.rep z : H →L[ℂ] H) := by
  choose a₀ ha₀ using harange
  have hmem : ∀ z, (a₀ z, S.rep z) ∈ τ₀.frameSubgroup p₀ := fun z => hF.injective (by
    rw [hF.map_smul, hF.map_act, ha₀, ← hS]
    exact S.smul_frame z)
  let s : (ι → ℝ) → τ₀.FrameExtension p₀ := fun z => (⟨_, hmem z⟩ : τ₀.frameSubgroup p₀)
  have hinj : ∀ {e e' : τ₀.FrameExtension p₀}, inc (τ₀.frameHom p₀ e) = inc (τ₀.frameHom p₀ e') →
      τ₀.frameRep p₀ e = τ₀.frameRep p₀ e' → e = e' :=
    fun h₁ h₂ => τ₀.frameExtension_ext p₀ (hF.injective_inc h₁) h₂
  refine ⟨s, continuous_induced_rng.2 (Continuous.prodMk ?_ (continuous_pi fun v =>
      S.continuous_rep v)), fun z z' => hinj ?_ ?_, fun m => hinj ?_ ?_, fun z => ⟨ha₀ z, rfl⟩⟩
  · exact ((hF.continuous_inc.isClosedEmbedding hF.injective_inc).isInducing.continuous_iff).2
      (ha.congr fun z => (ha₀ z).symm)
  · rw [map_mul, map_mul]
    exact (ha₀ _).trans ((ha_add z z').trans (congrArg₂ (· * ·) (ha₀ z).symm (ha₀ z').symm))
  · rw [map_mul]
    exact congrArg (fun u : unitary (H →L[ℂ] H) => (u : H →L[ℂ] H)) (S.rep_add z z')
  · rw [map_one, map_one]
    exact (ha₀ _).trans (ha_int m)
  · rw [map_one]
    exact congrArg (fun u : unitary (H →L[ℂ] H) => (u : H →L[ℂ] H)) (S.rep_int m)

omit [Subsingleton X₀] in
/-- It is enough to check the weights along one such representation. -/
theorem hasPointWeights_of_section {S : τ.TorusSplitting a} (hS : S.frame = F p₀)
    {s : (ι → ℝ) → τ₀.FrameExtension p₀}
    (hs : ∀ z, inc (τ₀.frameHom p₀ (s z)) = a z ∧ τ₀.frameRep p₀ (s z) = (S.rep z : H →L[ℂ] H))
    {y : equivariantK0 (1 : τ₀.FrameExtension p₀ →* (ℂ →ₐ[ℂ] ℂ))} {g : (ι → ℤ) →₀ ℤ}
    (h : ∀ z, equivariantK0.character (s z) y = g.sum fun μ k => (k : ℂ) * weightExp μ z) :
    HasPointWeights a S.toClass inc F p₀ y g := fun S' hS' hf e z he hr => by
  have heq : e = s z := by
    refine τ₀.frameExtension_ext p₀ (hF.injective_inc (he.trans (hs z).1.symm)) ?_
    rw [hr, (hs z).2, rep_eq_of_toClass_eq hS'.symm (hf.trans hS.symm)]
  rw [heq]
  exact h z

/-- **The weights are unique.** -/
theorem hasPointWeights_unique [CompactSpace Γ] [T2Space G] (ha : Continuous a)
    (ha_add : ∀ z z', a (z + z') = a z * a z') (ha_int : ∀ m : ι → ℤ, a (fun i => (m i : ℝ)) = 1)
    (harange : ∀ z, a z ∈ Set.range inc) {C : τ.SplittingClass a} (hC : C.point = c)
    {y : equivariantK0 (1 : τ₀.FrameExtension p₀ →* (ℂ →ₐ[ℂ] ℂ))} {g g' : (ι → ℤ) →₀ ℤ}
    (h : HasPointWeights a C inc F p₀ y g) (h' : HasPointWeights a C inc F p₀ y g') : g = g' := by
  obtain ⟨S, rfl, hS⟩ := exists_toClass_eq_and_frame_eq (hC.trans (hF.proj_map p₀).symm)
  obtain ⟨s, -, -, -, hs⟩ := hF.exists_section ha ha_add ha_int harange S hS
  exact eq_of_weightExp_sum_eq fun z =>
    (h S rfl hS (s z) z (hs z).1 (hs z).2).symm.trans (h' S rfl hS (s z) z (hs z).1 (hs z).2)

omit [Subsingleton X₀] in
/-- The map for a group that maps injectively. -/
theorem comapGroup {K : Type*} [Group K] [TopologicalSpace K] [MulAction K X₀]
    [ContinuousSMul K X₀] [MulAction K P₀] (φ : K →* Γ) (hφ : Continuous φ)
    (hinj : Function.Injective φ) (hX : ∀ (k : K) (x : X₀), k • x = φ k • x)
    (hP : ∀ (k : K) (q : P₀), k • q = φ k • q) :
    IsPointMap (τ₀.comapGroup φ hφ hX hP) τ (inc.comp φ) F c where
  continuous_inc := hF.continuous_inc.comp hφ
  injective_inc := hF.injective_inc.comp hinj
  proj_map := hF.proj_map
  map_act := hF.map_act
  map_smul k q := by rw [hP, hF.map_smul]; rfl

end IsPointMap

end CompactOperatorBundle

end KTheory
