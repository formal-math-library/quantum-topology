/-
Paths of hyperbolic 3-space from a point to its image under an isometry, extended to curves on
the real line, and the covering transformations represented by closed curves.
-/
import Canon.Hyperbolic.CurveClass
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Lifts of closed curves

* `Hyperbolic.equivariantExtension γ a`: the curve on the real line that runs along the path `a`
  on `[0, 1]` and is moved by the isometry `γ` when the parameter increases by one.
* `Hyperbolic.CompleteStructure.represents_iff_exists_equivariant`: a closed curve represents a
  covering transformation `γ` exactly when it is freely homotopic to the projection of a curve on
  the real line that `γ` moves by the unit translation of the parameter.
* `Hyperbolic.apply_add_intCast_of_apply_add_one`: a curve that `γ` moves by the unit translation
  of the parameter is moved by `γ ^ k` by the translation by `k`.
* `Hyperbolic.homotopic_of_trans_homotopic_trans`: two loops `l`, `l'` with `l · β` homotopic to
  `β · l'` for a path `β` trace freely homotopic closed curves.
* `Hyperbolic.CompleteStructure.homotopic_of_apply_one_eq`: the projections of two paths of `H³`
  from a point to its image under one element of the group are freely homotopic closed curves.
* `Hyperbolic.CompleteStructure.Represents.of_homotopy`,
  `Hyperbolic.CompleteStructure.HasSlope.represents`: what a curve represents depends only on its
  free homotopy class, and a curve of slope `(p, q)` represents `m ^ p * l ^ q`.
-/

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

/-- The equivariant extension of a path: for an isometry `γ` of `H³` and a path `a` in `H³`, the
curve on the real line that on each interval `[n, n + 1)` is the path `a`, moved by `γ ^ n`. -/
def equivariantExtension (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (a : C(unitInterval, UpperHalfSpace)) (s : ℝ) : UpperHalfSpace :=
  (γ ^ ⌊s⌋) (a (Set.projIcc 0 1 zero_le_one (Int.fract s)))

/-- The equivariant extension is moved by `γ` when the parameter increases by one. -/
theorem equivariantExtension_add_one (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (a : C(unitInterval, UpperHalfSpace)) (s : ℝ) :
    equivariantExtension γ a (s + 1) = γ (equivariantExtension γ a s) := by
  unfold equivariantExtension
  rw [Int.floor_add_one, Int.fract_add_one, add_comm, zpow_one_add]
  rfl

/-- The equivariant extension of a path from a point to its image under `γ` is continuous. -/
theorem continuous_equivariantExtension {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {a : C(unitInterval, UpperHalfSpace)} (h : a 1 = γ (a 0)) :
    Continuous (equivariantExtension γ a) := by
  have hlf : LocallyFinite fun n : ℤ => Set.Icc (n : ℝ) (n + 1) :=
    locallyFinite_Icc_of_tendsto tendsto_intCast_atTop_atTop
      (Filter.tendsto_atBot_add_const_right _ 1 (tendsto_intCast_atBot_iff.2 Filter.tendsto_id))
  refine hlf.continuous (Set.eq_univ_of_forall fun s => Set.mem_iUnion.2
    ⟨⌊s⌋, Int.floor_le s, (Int.lt_floor_add_one s).le⟩) (fun n => isClosed_Icc) fun n => ?_
  have hcont : Continuous fun s : ℝ =>
      (γ ^ n) (a (Set.projIcc 0 1 zero_le_one (s - n))) :=
    (γ ^ n).continuous.comp
      (a.continuous.comp (continuous_projIcc.comp (continuous_id.sub continuous_const)))
  refine hcont.continuousOn.congr fun s hs => ?_
  unfold equivariantExtension
  rcases eq_or_lt_of_le hs.2 with h1 | h1
  · have e : s = ((n + 1 : ℤ) : ℝ) := by
      rw [h1]
      push_cast
      rfl
    rw [e, Int.floor_intCast, Int.fract_intCast, add_comm n 1, zpow_one_add]
    have e2 : (((1 + n : ℤ) : ℝ) - n) = 1 := by
      push_cast
      ring
    change (γ * γ ^ n) (a (Set.projIcc 0 1 zero_le_one 0)) =
      (γ ^ n) (a (Set.projIcc 0 1 zero_le_one (((1 + n : ℤ) : ℝ) - n)))
    rw [e2, Set.projIcc_left, Set.projIcc_right]
    change (γ * γ ^ n) (a 0) = (γ ^ n) (a 1)
    rw [h]
    change (γ * γ ^ n) (a 0) = (γ ^ n * γ) (a 0)
    rw [← zpow_one_add, ← zpow_add_one, add_comm]
  · have hfl : ⌊s⌋ = n := Int.floor_eq_iff.2 ⟨hs.1, h1⟩
    rw [Int.fract, hfl]

/-- A curve on the real line that the isometry `γ` moves by the unit translation of the parameter
is moved by `γ ^ k` by the translation by the integer `k`. -/
theorem apply_add_intCast_of_apply_add_one {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {σ : ℝ → UpperHalfSpace} (h : ∀ s, σ (s + 1) = γ (σ s)) (k : ℤ) (s : ℝ) :
    σ (s + k) = (γ ^ k) (σ s) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    have e : s + ((i + 1 : ℤ) : ℝ) = s + (i : ℤ) + 1 := by
      push_cast
      ring
    rw [e, h, ih, add_comm (i : ℤ) 1, zpow_one_add]
    rfl
  | pred i ih =>
    have h1 := h (s + ((-(i : ℤ) - 1 : ℤ) : ℝ))
    have e : s + ((-(i : ℤ) - 1 : ℤ) : ℝ) + 1 = s + ((-(i : ℤ) : ℤ) : ℝ) := by
      push_cast
      ring
    rw [e, ih] at h1
    have e2 : (γ ^ (-(i : ℤ) - 1)) (σ s) = γ⁻¹ ((γ ^ (-(i : ℤ))) (σ s)) := by
      rw [show -(i : ℤ) - 1 = -1 + -(i : ℤ) by ring, zpow_add, zpow_neg_one]
      rfl
    rw [e2, h1]
    exact (γ.symm_apply_apply _).symm

/-- Two loops `l`, `l'`, based at the two ends of a path `β`, such that `l · β` is homotopic to
`β · l'` relative to the end points, trace freely homotopic closed curves. The path `β` is given
twice, with the end points written in two ways. -/
theorem homotopic_of_trans_homotopic_trans {Y : Type*} [TopologicalSpace Y] {x y z w : Y}
    (l : Path x y) (β₁ : Path y z) (β₂ : Path x w) (l' : Path w z)
    (h : (l.trans β₁).Homotopic (β₂.trans l')) (hβ : ∀ t, β₁ t = β₂ t) {ℓ ℓ' : C(Circle, Y)}
    (hℓ : ∀ t : unitInterval, ℓ (Circle.exp (2 * Real.pi * t)) = l t)
    (hℓ' : ∀ t : unitInterval, ℓ' (Circle.exp (2 * Real.pi * t)) = l' t) : ℓ.Homotopic ℓ' := by
  have hy : y = x := by simpa using hβ 0
  have hz : z = w := by simpa using hβ 1
  subst hy hz
  have hβ' : β₁ = β₂ := Path.ext (funext hβ)
  subst hβ'
  have s1 : l.Homotopic (l.trans (Path.refl y)) := ⟨(Path.Homotopy.transRefl l).symm⟩
  have s2 : (l.trans (Path.refl y)).Homotopic (l.trans (β₁.trans β₁.symm)) :=
    Path.Homotopic.hcomp (Path.Homotopic.refl l) ⟨Path.Homotopy.reflTransSymm β₁⟩
  have s3 : (l.trans (β₁.trans β₁.symm)).Homotopic ((l.trans β₁).trans β₁.symm) :=
    ⟨(Path.Homotopy.transAssoc l β₁ β₁.symm).symm⟩
  have s4 : ((l.trans β₁).trans β₁.symm).Homotopic ((β₁.trans l').trans β₁.symm) :=
    Path.Homotopic.hcomp h (Path.Homotopic.refl _)
  have s5 : ((β₁.trans l').trans β₁.symm).Homotopic (β₁.trans (l'.trans β₁.symm)) :=
    ⟨Path.Homotopy.transAssoc β₁ l' β₁.symm⟩
  obtain ⟨ℓ₁, hℓ₁⟩ := FundamentalGroup.exists_circleMap (β₁.trans (l'.trans β₁.symm))
  exact (FundamentalGroup.homotopic_of_path_homotopic
    (s1.trans (s2.trans (s3.trans (s4.trans s5)))) hℓ hℓ₁).trans
    (FundamentalGroup.homotopic_of_conj β₁ l' hℓ₁ hℓ')

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) {M : Type*}
  [TopologicalSpace M]

/-- The projections of two paths of `H³`, each from a point to its image under the same element
`γ` of the group, are freely homotopic closed curves of `X`: hyperbolic space is simply
connected. -/
theorem homotopic_of_apply_one_eq {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hγ : γ ∈ S.Γ)
    {a a' : C(unitInterval, UpperHalfSpace)} (ha : a 1 = γ (a 0)) (ha' : a' 1 = γ (a' 0))
    {ℓ ℓ' : C(Circle, X)}
    (hℓ : ∀ t : unitInterval, ℓ (Circle.exp (2 * Real.pi * t)) = S.proj (a t))
    (hℓ' : ∀ t : unitInterval, ℓ' (Circle.exp (2 * Real.pi * t)) = S.proj (a' t)) :
    ℓ.Homotopic ℓ' := by
  let b : Path (a 0) (a' 0) := PathConnectedSpace.somePath _ _
  let pa : Path (a 0) (γ (a 0)) := ⟨a, rfl, ha⟩
  let pa' : Path (a' 0) (γ (a' 0)) := ⟨a', rfl, ha'⟩
  have hsc : (pa.trans (b.map γ.continuous)).Homotopic (b.trans pa') :=
    SimplyConnectedSpace.paths_homotopic _ _
  have hmap := hsc.map ⟨S.proj, S.proj_continuous⟩
  rw [Path.map_trans, Path.map_trans] at hmap
  exact homotopic_of_trans_homotopic_trans _ _ _ _ hmap
    (fun t => S.proj_apply_of_mem hγ (b t)) hℓ hℓ'

/-- The projection is invariant under the powers of an element of the group. -/
theorem proj_zpow_apply (γ : S.Γ) (n : ℤ) (p : UpperHalfSpace) :
    S.proj (((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ n) p) = S.proj p :=
  S.proj_apply_of_mem (S.Γ.zpow_mem γ.2 n) p

/-- The equivariant form of the relation: a closed curve `c` represents the covering
transformation `γ` exactly when it is freely homotopic to the closed curve
`e^{2πis} ↦ ι (S.proj (σ s))` of a continuous curve `σ` of `H³` on the real line with
`σ (s + 1) = γ (σ s)`. -/
theorem represents_iff_exists_equivariant {ι : X → M} {c : Circle → M} {γ : S.Γ} :
    S.Represents ι c γ ↔ ∃ (σ : ℝ → UpperHalfSpace) (H : C(Circle × unitInterval, M)),
      Continuous σ ∧ (∀ s, σ (s + 1) = (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (σ s)) ∧
        (∀ u, H (u, 0) = c u) ∧
        ∀ s : ℝ, H (Circle.exp (2 * Real.pi * s), 1) = ι (S.proj (σ s)) := by
  constructor
  · rintro ⟨a, H, ha, hH0, hH1⟩
    refine ⟨equivariantExtension γ a, H, continuous_equivariantExtension ha,
      equivariantExtension_add_one γ a, hH0, fun s => ?_⟩
    have hfr : Int.fract s ∈ unitInterval := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    have hexp : Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * Int.fract s) := by
      have e : 2 * Real.pi * s = 2 * Real.pi * Int.fract s + ⌊s⌋ * (2 * Real.pi) := by
        unfold Int.fract
        ring
      rw [e]
      exact Circle.periodic_exp.int_mul ⌊s⌋ _
    have h1 := hH1 ⟨Int.fract s, hfr⟩
    rw [hexp, h1]
    unfold equivariantExtension
    rw [proj_zpow_apply, Set.projIcc_of_mem _ hfr]
  · rintro ⟨σ, H, hσ, hσγ, hH0, hH1⟩
    refine ⟨⟨fun s => σ s, hσ.comp continuous_subtype_val⟩, H, ?_, hH0, fun s => hH1 s⟩
    change σ ((1 : unitInterval) : ℝ) =
      (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (σ ((0 : unitInterval) : ℝ))
    rw [← hσγ]
    congr 1
    simp

/-- The covering transformations that a closed curve represents depend only on its free homotopy
class: a closed curve that is freely homotopic in `M` to a curve representing `γ` represents
`γ`. -/
theorem Represents.of_homotopy {S : CompleteStructure X} {ι : X → M} {c c' : Circle → M} {γ : S.Γ}
    (h : S.Represents ι c γ) (F : C(Circle × unitInterval, M)) (hF0 : ∀ w, F (w, 0) = c w)
    (hF1 : ∀ w, F (w, 1) = c' w) : S.Represents ι c' γ := by
  obtain ⟨a, H, ha, hH0, hH1⟩ := h
  let G₁ : ContinuousMap.Homotopy (F.comp ⟨fun w => (w, 1), by fun_prop⟩)
      (F.comp ⟨fun w => (w, 0), by fun_prop⟩) :=
    { toFun := fun x => F (x.2, unitInterval.symm x.1)
      continuous_toFun := F.continuous.comp
        (continuous_snd.prodMk (unitInterval.continuous_symm.comp continuous_fst))
      map_zero_left := fun w => by
        change F (w, unitInterval.symm 0) = F (w, 1)
        rw [unitInterval.symm_zero]
      map_one_left := fun w => by
        change F (w, unitInterval.symm 1) = F (w, 0)
        rw [unitInterval.symm_one] }
  let G₂ : ContinuousMap.Homotopy (F.comp ⟨fun w => (w, 0), by fun_prop⟩)
      (H.comp ⟨fun w => (w, 1), by fun_prop⟩) :=
    { toFun := fun x => H (x.2, x.1)
      continuous_toFun := H.continuous.comp (continuous_snd.prodMk continuous_fst)
      map_zero_left := fun w => by
        change H (w, 0) = F (w, 0)
        rw [hH0, hF0]
      map_one_left := fun w => rfl }
  refine ⟨a, ⟨fun x => (G₁.trans G₂) (x.2, x.1),
    (G₁.trans G₂).continuous.comp (continuous_snd.prodMk continuous_fst)⟩, ha, fun w => ?_,
    fun s => ?_⟩
  · change (G₁.trans G₂) (0, w) = c' w
    rw [ContinuousMap.Homotopy.apply_zero]
    exact hF1 w
  · change (G₁.trans G₂) (1, Circle.exp (2 * Real.pi * s)) = _
    rw [ContinuousMap.Homotopy.apply_one]
    exact hH1 s

open scoped Manifold in
/-- A closed curve with a slope lies on the boundary. -/
theorem HasSlope.mem_boundary {S : CompleteStructure X} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] {ι : X → N} {c : Circle → N} {m l : S.Γ} {p q : ℤ}
    (h : S.HasSlope ι c m l p q) (w : Circle) : c w ∈ (𝓡∂ 3).boundary N := by
  obtain ⟨-, -, -, -, f, -, hf, -, k, hk, -⟩ := h
  have hw : c w ∈ Set.range f := ⟨k w, hk w⟩
  rw [hf] at hw
  exact connectedComponentIn_subset _ _ hw

/-- A closed curve of slope `(p, q)` represents `m ^ p * l ^ q`. -/
theorem HasSlope.represents {S : CompleteStructure X} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] {ι : X → N} {c : Circle → N} {m l : S.Γ} {p q : ℤ}
    (h : S.HasSlope ι c m l p q) : S.Represents ι c (m ^ p * l ^ q) := by
  obtain ⟨-, -, -, -, f, hf, -, hr, k, hk, ⟨K⟩⟩ := h
  let F : C(Circle × unitInterval, N) :=
    ⟨fun x => f (K.symm (x.2, x.1)),
      hf.continuous.comp (K.symm.continuous.comp (continuous_snd.prodMk continuous_fst))⟩
  exact Represents.of_homotopy (hr p q) F (fun w => congrArg f (K.symm.apply_zero w))
    (fun w => (congrArg f (K.symm.apply_one w)).trans (hk w))

end CompleteStructure

end Hyperbolic
