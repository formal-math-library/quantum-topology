/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Sections.Cube
import Canon.Lemmas.KTheory.Sections.LocalSplitting

/-!
# Equivariant `K`-theory of a twisting on a closed box

Let a compact group act trivially on a base that a real coordinate map embeds, and let the image
contain a closed box.  Near each point of the box a matrix algebra splits the groups of the small
boxes, so restriction from a box to each of its points is a bijection on the equivariant `K_0` of
the sections in every degree.

## Main results

* `KTheory.CompactOperatorBundle.splitsNear_boxRestriction`: the split subgroups near a point.
* `KTheory.CompactOperatorBundle.isPointwise_boxRestriction`: restriction to a point is bijective.
-/

open Function Set Topology
open scoped ZeroAtInfty Matrix.Norms.Operator
open ZeroAtInftyContinuousMap (mapValues)

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X H P ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [T2Space X] [LocallyCompactSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [Fintype ι] [DecidableEq ι] {c : X → ι → ℝ}
  (τ : CompactOperatorBundle G X H P) (hG : ∀ (g : G) x, c (g • x) = c x) (hc : IsEmbedding c)
  {a₀ b₀ : ι → ℝ} (hrange : Icc a₀ b₀ ⊆ range c)

variable {S : SubMulAction G X} {n : ℕ} {β : AlgAction G (Matrix (Fin n) (Fin n) ℂ)}
  {φ : Matrix (Fin n) (Fin n) ℂ →ₙₐ[ℂ] (τ.restrict S).Sections}
  (hφ : β.IsEquivariant (τ.restrict S).sectionsAction φ) (hφc : Continuous φ) {j : ℕ}

/-- The classes over a box that a map of a matrix algebra into the sections over a larger set
gives. -/
def boxSplitHom (hcc : Continuous c) {a b : ι → ℝ} (h : (boxSet hG a b : Set X) ⊆ S) :
    (β.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0 →+ τ.BoxK hG j a b :=
  AlgAction.k0Map
    (mapValues (EuclideanSpace ℝ (Fin j))
      ((τ.restrictMap h (isClosed_boxSet hG hcc a b)).comp φ)
      ((τ.continuous_restrictMap h (isClosed_boxSet hG hcc a b)).comp hφc))
    (((τ.isEquivariant_restrictMap h (isClosed_boxSet hG hcc a b)).comp hφ).mapValues
      ((τ.continuous_restrictMap h (isClosed_boxSet hG hcc a b)).comp hφc))

omit [T2Space G] [T2Space X] [LocallyCompactSpace X] [Fintype ι] [DecidableEq ι] in
/-- These classes restrict to the classes over the smaller box. -/
theorem res_boxSplitHom (hcc : Continuous c) {a b a' b' : ι → ℝ} (h₁ : a ≤ a') (h₂ : b' ≤ b)
    (h : (boxSet hG a b : Set X) ⊆ S) (h' : (boxSet hG a' b' : Set X) ⊆ S)
    (y : (β.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0) :
    (τ.boxRestriction hG hcc).res h₁ h₂ (τ.boxSplitHom hG hφ hφc hcc h y) =
      τ.boxSplitHom hG hφ hφc hcc h' y :=
  (AlgAction.k0Map_k0Map _ _ y).trans (AlgAction.k0Map_congr _ _ (fun _ => rfl) y)

include hc in
omit [T2Space X] [LocallyCompactSpace X] [Fintype ι] [DecidableEq ι] in
/-- Over one point they are all the classes when the value at the unit has the rank of the
matrices there. -/
theorem bijective_boxSplitHom (hn : n ≠ 0) {x : X} (f : τ.frames S) (hf : τ.proj f.1 = x)
    (hrank : Module.finrank ℂ (φ 1 f : H →ₗ[ℂ] H).range = n)
    (h : (boxSet hG (c x) (c x) : Set X) ⊆ S) :
    Bijective (τ.boxSplitHom hG (j := j) hφ hφc hc.continuous h) := by
  have hbox : ∀ y : boxSet hG (c x) (c x), (y : X) = x := fun y =>
    hc.injective (le_antisymm y.2.2 y.2.1)
  have : Subsingleton (boxSet hG (c x) (c x)) :=
    ⟨fun u v => Subtype.ext ((hbox u).trans (hbox v).symm)⟩
  have hfT : f.1 ∈ τ.frames (boxSet hG (c x) (c x)) := by
    show c (τ.proj f.1) ∈ Icc (c x) (c x)
    rw [hf]
    exact ⟨le_rfl, le_rfl⟩
  exact (τ.restrict (boxSet hG (c x) (c x))).bijective_k0Map_point hn
    ((τ.isEquivariant_restrictMap h (isClosed_boxSet hG hc.continuous _ _)).comp hφ) _
    ⟨f.1, hfT⟩ hrank j

open scoped Classical in
/-- The classes over a box that the matrices give when the box lies in their set, and none
otherwise. -/
def boxSplitGroup (hcc : Continuous c) (a b : ι → ℝ) : AddSubgroup (τ.BoxK hG j a b) :=
  if h : (boxSet hG a b : Set X) ⊆ S then (τ.boxSplitHom hG hφ hφc hcc h).range else ⊥

omit [T2Space G] [T2Space X] [LocallyCompactSpace X] [Fintype ι] [DecidableEq ι] in
/-- Over a box in the set of the matrices these are the classes that they give. -/
private theorem boxSplitGroup_eq (hcc : Continuous c) {a b : ι → ℝ}
    (h : (boxSet hG a b : Set X) ⊆ S) :
    τ.boxSplitGroup hG hφ hφc hcc (j := j) a b = (τ.boxSplitHom hG hφ hφc hcc h).range :=
  dif_pos h

omit [T2Space G] [T2Space X] [LocallyCompactSpace X] [Fintype ι] [DecidableEq ι] in
/-- These classes restrict to these classes. -/
private theorem res_mem_boxSplitGroup (hcc : Continuous c) {a b a' b' : ι → ℝ} (h₁ : a ≤ a')
    (h₂ : b' ≤ b) {y : τ.BoxK hG j a b} (hy : y ∈ τ.boxSplitGroup hG hφ hφc hcc a b) :
    (τ.boxRestriction hG hcc).res h₁ h₂ y ∈ τ.boxSplitGroup hG hφ hφc hcc a' b' := by
  by_cases h : (boxSet hG a b : Set X) ⊆ S
  · rw [τ.boxSplitGroup_eq hG hφ hφc hcc h] at hy
    obtain ⟨z, rfl⟩ := hy
    rw [τ.boxSplitGroup_eq hG hφ hφc hcc ((boxSet_mono hG h₁ h₂).trans h)]
    exact ⟨z, (τ.res_boxSplitHom hG hφ hφc hcc h₁ h₂ h _ z).symm⟩
  · rw [boxSplitGroup, dif_neg h, AddSubgroup.mem_bot] at hy
    rw [hy, map_zero]
    exact zero_mem _

include hc in
omit [T2Space X] [LocallyCompactSpace X] [Fintype ι] [DecidableEq ι] in
/-- They restrict bijectively to a point of rank the size of the matrices. -/
private theorem bijective_res_boxSplitGroup (hn : n ≠ 0) {x : X} (f : τ.frames S)
    (hf : τ.proj f.1 = x)
    (hrank : Module.finrank ℂ (φ 1 f : H →ₗ[ℂ] H).range = n) {a b : ι → ℝ} (ha : a ≤ c x)
    (hb : c x ≤ b) (h : (boxSet hG a b : Set X) ⊆ S) :
    Bijective fun s : τ.boxSplitGroup hG hφ hφc hc.continuous (j := j) a b =>
      (τ.boxRestriction hG hc.continuous).res ha hb (s : τ.BoxK hG j a b) := by
  have hp : (boxSet hG (c x) (c x) : Set X) ⊆ S := (boxSet_mono hG ha hb).trans h
  have hbij := τ.bijective_boxSplitHom hG hc hφ hφc hn (j := j) f hf hrank hp
  have hres := τ.res_boxSplitHom hG hφ hφc hc.continuous (j := j) ha hb h hp
  have hmem : ∀ y, y ∈ τ.boxSplitGroup hG hφ hφc hc.continuous (j := j) a b ↔
      ∃ z, τ.boxSplitHom hG hφ hφc hc.continuous h z = y := fun y => by
    rw [τ.boxSplitGroup_eq hG hφ hφc hc.continuous h, AddMonoidHom.mem_range]
  refine ⟨fun s t hst => ?_, fun z => ?_⟩
  · obtain ⟨y, hy⟩ := (hmem _).1 s.2
    obtain ⟨y', hy'⟩ := (hmem _).1 t.2
    refine Subtype.ext ?_
    simp only [← hy, ← hy', hres] at hst
    rw [← hy, ← hy', hbij.1 hst]
  · obtain ⟨y, rfl⟩ := hbij.2 z
    exact ⟨⟨_, (hmem _).2 ⟨y, rfl⟩⟩, hres y⟩

include hc hrange in
omit [Fintype ι] [DecidableEq ι] in
/-- **Near each point of the box the groups of the boxes split.** -/
theorem splitsNear_boxRestriction {q : ι → ℝ} (hq : q ∈ Icc a₀ b₀) :
    SplitsNear (τ.boxRestriction hG hc.continuous) a₀ b₀ q := by
  obtain ⟨x₀, rfl⟩ := hrange hq
  obtain ⟨S, n, β, φ, hφ, hn, hφc, U, hU, hUS, hU'⟩ :=
    τ.exists_local_matrixHom (q := x₀) fun g => hc.injective (hG g x₀)
  rw [hc.isInducing.nhds_eq_comap] at hU
  obtain ⟨W, hW, hWU⟩ := Filter.mem_comap.1 hU
  refine ⟨W, hW, fun j a b => τ.boxSplitGroup hG hφ hφc hc.continuous a b,
    fun j a b a' b' h₁ h₂ y hy => τ.res_mem_boxSplitGroup hG hφ hφc hc.continuous h₁ h₂ hy,
    fun j a b p hab hap hpb hbb hsubW => ?_⟩
  obtain ⟨x, rfl⟩ := hrange ⟨hab.trans hap, hpb.trans hbb⟩
  obtain ⟨f, hfx, hfr⟩ := hU' x (hWU (hsubW ⟨hap, hpb⟩))
  exact τ.bijective_res_boxSplitGroup hG hc hφ hφc hn f hfx hfr hap hpb
    fun y hy => hUS (hWU (hsubW hy))

include hc hrange in
/-- **Restriction of a twisting on a box to each of its points is bijective in every degree.** -/
theorem isPointwise_boxRestriction {a b : ι → ℝ} (h₁ : a₀ ≤ a) (h₂ : a ≤ b) (h₃ : b ≤ b₀) :
    IsPointwise (τ.boxRestriction hG hc.continuous) a b :=
  (τ.isBoxSystem hG hc.continuous a₀ b₀).bijective_res
    (fun _ hq => τ.splitsNear_boxRestriction hG hc hrange hq) h₁ h₂ h₃

end KTheory.CompactOperatorBundle
