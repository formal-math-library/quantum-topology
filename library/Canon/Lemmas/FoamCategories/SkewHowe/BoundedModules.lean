/-
Finite-dimensional modules of the quantum group of gl_m with bounded weights.
-/
import Canon.FoamCategories.SkewHowe
import Canon.Lemmas.FoamCategories.GlHeight
import Canon.Lemmas.QuantumGroup.Reducibility.Casimir
import Canon.Lemmas.QuantumGroup.Reducibility.HighestWeight
import Canon.Lemmas.QuantumGroup.Reducibility.Vanishing
import Mathlib.Data.Int.Interval
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Modules with bounded weights

Operators `e i`, `f i`, `g μ` with the relations of `U_q(gl_m)` other than the Serre relations
act on a finite-dimensional space which is the sum of weight spaces at `n`-bounded weights. Then
the vectors `f_{j₁} ⋯ f_{jᵣ} p` with `p` primitive span the space, and a weight vector of the
span of one primitive vector that is itself primitive is a multiple of it. Both facts come from
the quantum Casimir element.

* `FoamCat.IsBoundedModule`: the hypothesis.
* `FoamCat.primitiveSpan`: the span of the `f`-words applied to primitive weight vectors.
* `FoamCat.IsBoundedModule.primitiveSpan_eq_top`: it is everything.
* `FoamCat.IsBoundedModule.mem_span_of_highest`: highest vectors in the span of one.
-/

open QuantumGroup QuantumGroup.Triangular QuantumGroup.Words

noncomputable section

namespace FoamCat

variable {m : ℕ}

/-- The lattice data of the quantum group of `gl_m`, indexed by the coweights. -/
abbrev glLattice (m : ℕ) :
    LatticeDatum (ReductiveDatum.gl m).cartan ((Fin m → ℤ) →+ ℤ) :=
  (ReductiveDatum.gl m).latticeDatum

/-- The sum of the simple roots of a word. -/
def wordWeight (w : List (Fin (m - 1))) : Fin m → ℤ :=
  (w.map (ReductiveDatum.gl m).root).sum

/-- The height of a word is its length. -/
theorem glHeight_wordWeight (w : List (Fin (m - 1))) :
    glHeight m (wordWeight w) = w.length := by
  induction w with
  | nil => simp [wordWeight]
  | cons j w ih =>
    rw [wordWeight, List.map_cons, List.sum_cons, map_add, glHeight_root, List.length_cons]
    rw [wordWeight] at ih
    rw [ih]
    push_cast
    ring

/-- The symmetrisers of `gl_m` are one. -/
theorem glCartan_d (i : Fin (m - 1)) : (ReductiveDatum.gl m).cartan.d i = 1 :=
  rfl

/-- The pairing of a simple root with a word is the value of the coroot on its weight. -/
theorem pair_eq_coroot (i : Fin (m - 1)) (w : List (Fin (m - 1))) :
    pair (ReductiveDatum.gl m).cartan i w = (ReductiveDatum.gl m).coroot i (wordWeight w) := by
  induction w with
  | nil => simp [wordWeight, pair]
  | cons j w ih =>
    rw [pair_cons, ih, wordWeight, wordWeight, List.map_cons, List.sum_cons, map_add,
      (ReductiveDatum.gl m).coroot_root, CartanDatum.pairing, glCartan_d, Nat.cast_one, one_mul]

variable {k : Type*} [Field k] {q : kˣ} {n : ℕ} {V : Type*} [AddCommGroup V] [Module k V]
  {e f : Fin (m - 1) → Module.End k V} {g : ((Fin m → ℤ) →+ ℤ) → Module.End k V}
  {W : (Fin m → ℤ) → Submodule k V}

/-- A space with weight spaces at `n`-bounded weights of `gl_m` and operators that shift the
weights and satisfy the relations of the quantum group other than the Serre relations. -/
structure IsBoundedModule (n : ℕ) (q : kˣ) (e f : Fin (m - 1) → Module.End k V)
    (g : ((Fin m → ℤ) →+ ℤ) → Module.End k V) (W : (Fin m → ℤ) → Submodule k V) : Prop where
  /-- The relations. -/
  preRep : IsPreRep (preDatum q (glLattice m)) e f g
  /-- The torus acts on a weight space by the weight. -/
  g_apply : ∀ μ ν, ∀ v ∈ W ν, g μ v = ((q ^ μ ν : kˣ) : k) • v
  /-- Raising operators raise the weight. -/
  e_mem : ∀ i ν, ∀ v ∈ W ν, e i v ∈ W (ν + (ReductiveDatum.gl m).root i)
  /-- Lowering operators lower the weight. -/
  f_mem : ∀ i ν, ∀ v ∈ W ν, f i v ∈ W (ν - (ReductiveDatum.gl m).root i)
  /-- The weights are bounded. -/
  eq_bot : ∀ ν, ¬ IsBounded n ν → W ν = ⊥
  /-- The weight spaces span. -/
  iSup_eq_top : ⨆ ν, W ν = ⊤

/-- A weight vector killed by the raising operators. -/
def IsHighest (e : Fin (m - 1) → Module.End k V) (W : (Fin m → ℤ) → Submodule k V)
    (ν : Fin m → ℤ) (p : V) : Prop :=
  p ∈ W ν ∧ ∀ i, e i p = 0

/-- The span of the `f`-words applied to the highest weight vectors. -/
def primitiveSpan (e f : Fin (m - 1) → Module.End k V) (W : (Fin m → ℤ) → Submodule k V) :
    Submodule k V :=
  Submodule.span k {x | ∃ (ν : Fin m → ℤ) (p : V) (w : List (Fin (m - 1))),
    IsHighest e W ν p ∧ (w.map f).prod p = x}

/-- A factor of the projection: it kills the eigenvalue `q ^ s` of one coordinate of the torus
and fixes the eigenvalue of the weight `ν`. -/
def weightFactor (q : kˣ) (g : ((Fin m → ℤ) →+ ℤ) → Module.End k V) (ν : Fin m → ℤ)
    (p : Fin m × ℕ) : Module.End k V :=
  if (p.2 : ℤ) = ν p.1 then 1 else
    (((q ^ ν p.1 : kˣ) : k) - ((q ^ (p.2 : ℤ) : kˣ) : k))⁻¹ •
      (g (Pi.evalAddMonoidHom (fun _ => ℤ) p.1) - ((q ^ (p.2 : ℤ) : kˣ) : k) • 1)

/-- The scalar by which a factor acts at the weight `ν'`. -/
def weightScalar (q : kˣ) (ν ν' : Fin m → ℤ) (p : Fin m × ℕ) : k :=
  if (p.2 : ℤ) = ν p.1 then 1 else
    (((q ^ ν p.1 : kˣ) : k) - ((q ^ (p.2 : ℤ) : kˣ) : k))⁻¹ *
      (((q ^ ν' p.1 : kˣ) : k) - ((q ^ (p.2 : ℤ) : kˣ) : k))

/-- The projection onto the weight space of a bounded weight, as a product of polynomials in
the torus. -/
def weightProj (n : ℕ) (q : kˣ) (g : ((Fin m → ℤ) →+ ℤ) → Module.End k V) (ν : Fin m → ℤ) :
    Module.End k V :=
  ((List.finRange m ×ˢ List.range (n + 1)).map (weightFactor q g ν)).prod

/-- The projection at a vector on which the torus acts by a weight. -/
theorem weightProj_apply {ν ν' : Fin m → ℤ} {x : V}
    (hx : ∀ μ, g μ x = ((q ^ μ ν' : kˣ) : k) • x) :
    weightProj n q g ν x =
      ((List.finRange m ×ˢ List.range (n + 1)).map (weightScalar q ν ν')).prod • x := by
  rw [weightProj]
  induction (List.finRange m ×ˢ List.range (n + 1)) with
  | nil => simp
  | cons p l ih =>
    have hp : weightFactor q g ν p x = weightScalar q ν ν' p • x := by
      rw [weightFactor, weightScalar]
      split_ifs with hs
      · simp
      · rw [LinearMap.smul_apply, LinearMap.sub_apply, hx, LinearMap.smul_apply,
          Module.End.one_apply, ← sub_smul, smul_smul]
        rfl
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, map_smul, hp, smul_smul,
      List.map_cons, List.prod_cons, mul_comm]

/-- At its own weight the projection is the identity. -/
theorem weightProj_apply_same (hq : ∀ j : ℕ, j ≠ 0 → q ^ j ≠ 1) {ν : Fin m → ℤ} {x : V}
    (hx : ∀ μ, g μ x = ((q ^ μ ν : kˣ) : k) • x) : weightProj n q g ν x = x := by
  rw [weightProj_apply hx, List.prod_eq_one, one_smul]
  intro c hc
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hc
  rw [weightScalar]
  split_ifs with hs
  · rfl
  · exact inv_mul_cancel₀ fun h0 =>
      hs (zpow_injective_of_not_root hq (Units.ext (sub_eq_zero.1 h0))).symm

/-- A product of operators maps a stable subspace to itself. -/
theorem prod_apply_mem {S : Submodule k V} {l : List (Module.End k V)}
    (h : ∀ T ∈ l, ∀ x ∈ S, T x ∈ S) {x : V} (hx : x ∈ S) : l.prod x ∈ S := by
  induction l with
  | nil => simpa using hx
  | cons T l ih =>
    rw [List.prod_cons, Module.End.mul_apply]
    exact h T List.mem_cons_self _ (ih fun T' hT' => h T' (List.mem_cons_of_mem _ hT'))

/-- A dominant weight below a dominant weight has a positive Casimir exponent unless equal. -/
theorem casExp_pos_of_dominant {ν ν' : Fin m → ℤ} {w : List (Fin (m - 1))}
    (hν : ∀ j, 0 ≤ (ReductiveDatum.gl m).coroot j ν)
    (hν' : ∀ j, 0 ≤ (ReductiveDatum.gl m).coroot j ν') (hw : ν - wordWeight w = ν')
    (hne : w ≠ []) :
    0 < casExp (ReductiveDatum.gl m).cartan (fun j => (ReductiveDatum.gl m).coroot j ν) w := by
  refine casExp_pos hν (fun j _ => ?_) hne
  rw [pair_eq_coroot, glCartan_d, Nat.cast_one, one_mul, ← map_sub, hw]
  exact hν' j

/-- A vector in the span of eigenvectors with eigenvalues other than `c` is no eigenvector for
`c` unless it is zero. -/
theorem _root_.Module.End.eq_zero_of_mem_span_eigen {T : Module.End k V} {S : Set V} {c : k}
    (hS : ∀ x ∈ S, ∃ d, d ≠ c ∧ T x = d • x) {v : V} (hv : v ∈ Submodule.span k S)
    (hT : T v = c • v) : v = 0 := by
  have h1 : v ∈ ⨆ (d : k) (_ : d ≠ c), T.eigenspace d := by
    refine (Submodule.span_le.2 fun x hx => ?_) hv
    obtain ⟨d, hd, hx'⟩ := hS x hx
    exact Submodule.mem_iSup_of_mem d
      (Submodule.mem_iSup_of_mem hd (Module.End.mem_eigenspace_iff.2 hx'))
  exact Submodule.disjoint_def.1 (Module.End.eigenspaces_iSupIndep T c) v
    (Module.End.mem_eigenspace_iff.2 hT) h1

/-- The span of the words on highest weight vectors is stable under the lowering operators. -/
theorem f_primitiveSpan_mem (i : Fin (m - 1)) {x : V} (hx : x ∈ primitiveSpan e f W) :
    f i x ∈ primitiveSpan e f W := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨ν, p, w, hp, rfl⟩ := hy
    exact Submodule.subset_span ⟨ν, p, i :: w, hp, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul r y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy

/-- A property of bounded weights has a weight of greatest height. -/
theorem exists_top_weight {P : (Fin m → ℤ) → Prop}
    (hb : ∀ ν, P ν → IsBounded n ν) (hP : ∃ ν, P ν) :
    ∃ ν, P ν ∧ ∀ i, ¬ P (ν + (ReductiveDatum.gl m).root i) := by
  have hfin : {ν | P ν}.Finite :=
    (Set.Finite.pi fun _ => Set.finite_Icc (0 : ℤ) n).subset fun ν hν a _ =>
      ⟨(hb ν hν a).1, (hb ν hν a).2⟩
  obtain ⟨ν, hν, hmax⟩ := Set.exists_max_image _ (glHeight m) hfin hP
  refine ⟨ν, hν, fun i hi => ?_⟩
  have h1 := hmax _ hi
  rw [map_add, glHeight_root] at h1
  omega

namespace IsBoundedModule

variable (h : IsBoundedModule n q e f g W) (hq : ∀ j : ℕ, j ≠ 0 → q ^ j ≠ 1)

include h

/-- A word of raising operators raises the weight by its weight. -/
theorem prod_e_mem (w : List (Fin (m - 1))) {ν : Fin m → ℤ} {v : V} (hv : v ∈ W ν) :
    (w.map e).prod v ∈ W (ν + wordWeight w) := by
  induction w with
  | nil => simpa [wordWeight] using hv
  | cons j w ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply,
      show ν + wordWeight (j :: w) = ν + wordWeight w + (ReductiveDatum.gl m).root j by
        simp [wordWeight]; abel]
    exact h.e_mem j _ _ ih

/-- A word of lowering operators lowers the weight by its weight. -/
theorem prod_f_mem (w : List (Fin (m - 1))) {ν : Fin m → ℤ} {v : V} (hv : v ∈ W ν) :
    (w.map f).prod v ∈ W (ν - wordWeight w) := by
  induction w with
  | nil => simpa [wordWeight] using hv
  | cons j w ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply,
      show ν - wordWeight (j :: w) = ν - wordWeight w - (ReductiveDatum.gl m).root j by
        simp [wordWeight]; abel]
    exact h.f_mem j _ _ ih

/-- A non-zero weight vector has a bounded weight. -/
theorem bounded_of_ne {ν : Fin m → ℤ} {v : V} (hv : v ∈ W ν) (h0 : v ≠ 0) : IsBounded n ν := by
  by_contra hb
  rw [h.eq_bot ν hb, Submodule.mem_bot] at hv
  exact h0 hv

include hq in
/-- The projection fixes its weight space. -/
theorem weightProj_apply_self {ν : Fin m → ℤ} {v : V} (hv : v ∈ W ν) :
    weightProj n q g ν v = v :=
  weightProj_apply_same hq fun μ => h.g_apply μ ν v hv

/-- The projection kills the other weight spaces. -/
theorem weightProj_apply_of_ne {ν ν' : Fin m → ℤ} (hne : ν' ≠ ν) {v : V} (hv : v ∈ W ν') :
    weightProj n q g ν v = 0 := by
  by_cases hv0 : v = 0
  · rw [hv0, map_zero]
  obtain ⟨a, ha⟩ : ∃ a, ν' a ≠ ν a := Function.ne_iff.1 hne
  obtain ⟨h0, h1⟩ := h.bounded_of_ne hv hv0 a
  obtain ⟨s, hs⟩ : ∃ s : ℕ, (s : ℤ) = ν' a := ⟨(ν' a).toNat, Int.toNat_of_nonneg h0⟩
  rw [weightProj_apply fun μ => h.g_apply μ ν' v hv, List.prod_eq_zero, zero_smul]
  refine List.mem_map.2 ⟨(a, s), List.mem_product.2 ⟨List.mem_finRange a,
    List.mem_range.2 (by omega)⟩, ?_⟩
  rw [weightScalar, if_neg (hs ▸ ha), hs, sub_self, mul_zero]

include hq in
/-- A vector on which the torus acts by a weight lies in its weight space. -/
theorem mem_weightSpace {ν : Fin m → ℤ} {x : V}
    (hx : ∀ μ, g μ x = ((q ^ μ ν : kˣ) : k) • x) : x ∈ W ν := by
  rw [← weightProj_apply_same (n := n) hq hx]
  have htop : x ∈ ⨆ ν', W ν' := by rw [h.iSup_eq_top]; exact Submodule.mem_top
  refine Submodule.iSup_induction W (motive := fun y => weightProj n q g ν y ∈ W ν) htop
    (fun ν' y hy => ?_) (by rw [map_zero]; exact Submodule.zero_mem _)
    fun y z hy hz => by rw [map_add]; exact Submodule.add_mem _ hy hz
  by_cases he : ν' = ν
  · subst he
    rwa [h.weightProj_apply_self hq hy]
  · rw [h.weightProj_apply_of_ne he hy]
    exact Submodule.zero_mem _

include hq in
/-- A weight vector in the span of weight vectors is in the span of those of its weight. -/
theorem mem_span_of_weight {ι : Type*} {x : ι → V} {wt : ι → Fin m → ℤ}
    (hx : ∀ a, x a ∈ W (wt a)) {ν : Fin m → ℤ} {v : V} (hv : v ∈ W ν)
    (hs : v ∈ Submodule.span k (Set.range x)) :
    v ∈ Submodule.span k (x '' {a | wt a = ν}) := by
  rw [← h.weightProj_apply_self hq hv]
  clear hv
  induction hs using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    by_cases he : wt a = ν
    · rw [h.weightProj_apply_self hq (he ▸ hx a)]
      exact Submodule.subset_span ⟨a, he, rfl⟩
    · rw [h.weightProj_apply_of_ne he (hx a)]
      exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul r y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy

/-- The torus element of a root acts on a weight space by the coroot. -/
theorem g_root_apply {ν : Fin m → ℤ} {v : V} (hv : v ∈ W ν) (i : Fin (m - 1)) :
    g ((glLattice m).root i) v =
      ((q ^ (ReductiveDatum.gl m).coroot i ν : kˣ) : k) • v := by
  rw [h.g_apply _ ν v hv, ReductiveDatum.latticeDatum_root, glCartan_d, Nat.cast_one, one_smul]

include hq in
/-- The weight of a vector that is highest modulo a stable subspace is dominant. -/
theorem coroot_nonneg {N : Submodule k V} (hNe : ∀ i, ∀ x ∈ N, e i x ∈ N)
    (hNf : ∀ i, ∀ x ∈ N, f i x ∈ N) {ν : Fin m → ℤ} {w : V} (hw : w ∈ W ν) (hwN : w ∉ N)
    (hwe : ∀ i, e i w ∈ N) (i : Fin (m - 1)) : 0 ≤ (ReductiveDatum.gl m).coroot i ν := by
  by_contra hneg
  rw [not_le] at hneg
  set c := (ReductiveDatum.gl m).coroot i ν with hc
  have h3 := Words.isQuantumSl2Triple h.preRep i
  rw [glCartan_d, pow_one] at h3
  have hpw : ∀ r : ℕ, ∀ x ∈ N, (f i ^ r) x ∈ N := by
    intro r
    induction r with
    | zero => intro x hx; simpa using hx
    | succ r ih =>
      intro x hx
      rw [pow_succ', Module.End.mul_apply]
      exact hNf i _ (ih x hx)
  have hK : g ((glLattice m).root i) w = ((q ^ c : kˣ) : k) • w := h.g_root_apply hw i
  have hK' : g (-(glLattice m).root i) w = ((q ^ c : kˣ) : k)⁻¹ • w :=
    g_neg_apply h.preRep hK
  have key : ∀ r : ℕ, (f i ^ r) w ∉ N := by
    intro r
    induction r with
    | zero => simpa using hwN
    | succ r ih =>
      intro hmem
      have h5 := LinearMap.congr_fun (h3.E_mul_F_pow r) w
      simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply, hK, hK',
        map_smul, smul_smul, ← sub_smul] at h5
      have hl : ((q : k) - (q : k)⁻¹) ^ 2 •
          (e i ((f i ^ (r + 1)) w) - (f i ^ (r + 1)) (e i w)) ∈ N :=
        N.smul_mem _ (N.sub_mem (hNe i _ hmem) (hpw _ _ (hwe i)))
      rw [h5] at hl
      refine ih ((Submodule.smul_mem_iff _ ?_).1 hl)
      have hinj : ∀ a b : ℤ, a ≠ b → ((q : k) ^ a) - (q : k) ^ b ≠ 0 := fun a b hab h0 =>
        hab (zpow_injective_of_not_root hq (Units.ext (by simpa using sub_eq_zero.1 h0)))
      have hq0 : (q : k) ≠ 0 := q.ne_zero
      have e₁ : (q : k) ^ (r + 1) - (q : k)⁻¹ ^ (r + 1) =
          (q : k) ^ ((r : ℤ) + 1) - (q : k) ^ (-((r : ℤ) + 1)) := by
        rw [zpow_neg, ← inv_zpow]
        norm_cast
      have e₂ : (q : k)⁻¹ ^ r * ((q ^ c : kˣ) : k) - (q : k) ^ r * ((q ^ c : kˣ) : k)⁻¹ =
          (q : k) ^ (c - r) - (q : k) ^ ((r : ℤ) - c) := by
        rw [zpow_sub₀ hq0, zpow_sub₀ hq0, Units.val_zpow_eq_zpow_val, zpow_natCast]
        rw [inv_pow]
        ring
      rw [e₁, e₂]
      exact mul_ne_zero (hinj _ _ (by omega)) (hinj _ _ (by omega))
  have hb := h.bounded_of_ne hw fun h0 => hwN (h0 ▸ N.zero_mem)
  obtain ⟨r, hr⟩ : ∃ r : ℕ, ν (leftUpright i) < r :=
    ⟨(ν (leftUpright i)).toNat + 1, by omega⟩
  refine key r ?_
  have hmem : (f i ^ r) w ∈ W (ν - wordWeight (List.replicate r i)) := by
    simpa using h.prod_f_mem (List.replicate r i) hw
  rw [h.eq_bot _ ?_, Submodule.mem_bot] at hmem
  · rw [hmem]
    exact N.zero_mem
  · intro hb'
    have h1 := (hb' (leftUpright i)).1
    simp [wordWeight, ReductiveDatum.gl, leftUpright] at h1 hr
    omega

include hq in
/-- The Casimir operator of the module, for a stable subspace. -/
theorem exists_casimir [FiniteDimensional k V] (N : Submodule k V)
    (hNe : ∀ i, ∀ x ∈ N, e i x ∈ N) (hNf : ∀ i, ∀ x ∈ N, f i x ∈ N)
    (hNg : ∀ μ, ∀ x ∈ N, g μ x ∈ N) :
    ∃ Ω : Module.End k V, (∀ μ, g μ * Ω = Ω * g μ) ∧
      (∀ i, e i * Ω = g ((glLattice m).root i) * g ((glLattice m).root i) * Ω * e i) ∧
      (∀ i, Ω * f i = f i * Ω * (g ((glLattice m).root i) * g ((glLattice m).root i))) ∧
      (∀ x, (∀ i, e i x = 0) → Ω x = x) ∧ ∀ w, (∀ i, e i w ∈ N) → Ω w - w ∈ N := by
  classical
  let A : Subalgebra k (Module.End k V) :=
    { carrier := {T | ∀ x ∈ N, T x ∈ N}
      mul_mem' := fun {a b} ha hb x hx => ha _ (hb x hx)
      one_mem' := fun x hx => hx
      add_mem' := fun {a b} ha hb x hx => N.add_mem (ha x hx) (hb x hx)
      zero_mem' := fun x _ => N.zero_mem
      algebraMap_mem' := fun r x hx => N.smul_mem r hx }
  let e' : Fin (m - 1) → A := fun i => ⟨e i, hNe i⟩
  let f' : Fin (m - 1) → A := fun i => ⟨f i, hNf i⟩
  let g' : ((Fin m → ℤ) →+ ℤ) → A := fun μ => ⟨g μ, hNg μ⟩
  have h' : IsPreRep (preDatum q (glLattice m)) e' f' g' :=
    { g_zero := Subtype.ext h.preRep.g_zero
      g_add := fun μ ν => Subtype.ext (h.preRep.g_add μ ν)
      g_e := fun μ i => Subtype.ext (h.preRep.g_e μ i)
      g_f := fun μ i => Subtype.ext (h.preRep.g_f μ i)
      e_f := fun i => Subtype.ext (h.preRep.e_f i)
      e_f_ne := fun i j hij => Subtype.ext (h.preRep.e_f_ne i j hij) }
  have hC := (ReductiveDatum.gl m).isFiniteType
  obtain ⟨L, hL⟩ := exists_length_bound hC hq h.preRep
  have hre : ∀ (ν : Multiset (Fin (m - 1))) (x : List (Fin (m - 1)) →₀ k), x ∈ wt k ν →
      x ∈ radical q (ReductiveDatum.gl m).cartan → eval e' x = 0 := fun ν x hx hr =>
    Subtype.ext ((map_eval A.val e' x).trans
      (eval_e_eq_zero_of_mem_radical hC hq h.preRep hx hr))
  have hrf : ∀ (ν : Multiset (Fin (m - 1))) (x : List (Fin (m - 1)) →₀ k), x ∈ wt k ν →
      x ∈ radical q (ReductiveDatum.gl m).cartan →
        evalRev (fun j => f' j * g' ((glLattice m).root j)) x = 0 := fun ν x hx hr =>
    Subtype.ext ((map_evalRev A.val _ x).trans
      (evalRev_fg_eq_zero_of_mem_radical hC hq h.preRep hx hr))
  have hN' : ∀ w : List (Fin (m - 1)), L ≤ w.length → (w.map e').prod = 0 := fun w hw =>
    Subtype.ext (((map_list_prod A.val _).trans (by rw [List.map_map]; rfl)).trans (hL w hw).1)
  obtain ⟨Ω, h1, h2, h3, h4⟩ := Words.exists_casimir h' (cst_ne_zero hq) hre hrf L hN'
  refine ⟨Ω, fun μ => congrArg Subtype.val (h1 μ), fun i => congrArg Subtype.val (h2 i),
    fun i => congrArg Subtype.val (h3 i), fun x hx => ?_, fun w hw => ?_⟩
  · have key : ∀ a ∈ Ideal.span (Set.range e'), (a : Module.End k V) x = 0 := by
      intro a ha
      induction ha using Submodule.span_induction with
      | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hx i
      | zero => rfl
      | add y z _ _ hy hz =>
        rw [Subalgebra.coe_add, LinearMap.add_apply, hy, hz, add_zero]
      | smul b y _ hy => rw [smul_eq_mul, Subalgebra.coe_mul, Module.End.mul_apply, hy, map_zero]
    simpa [sub_eq_zero] using key _ h4
  · have key : ∀ a ∈ Ideal.span (Set.range e'), (a : Module.End k V) w ∈ N := by
      intro a ha
      induction ha using Submodule.span_induction with
      | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hw i
      | zero => exact N.zero_mem
      | add y z _ _ hy hz =>
        rw [Subalgebra.coe_add, LinearMap.add_apply]
        exact N.add_mem hy hz
      | smul b y _ hy =>
        rw [smul_eq_mul, Subalgebra.coe_mul, Module.End.mul_apply]
        exact b.2 _ hy
    simpa using key _ h4

/-- A highest weight vector with a word, lowered: its weight. -/
theorem prod_f_highest_mem {ν : Fin m → ℤ} {p : V} (hp : IsHighest e W ν p)
    (w : List (Fin (m - 1))) : (w.map f).prod p ∈ W (ν - wordWeight w) :=
  h.prod_f_mem w hp.1

/-- The Casimir operator on a lowered highest weight vector. -/
theorem casimir_apply {Ω : Module.End k V}
    (hΩ : ∀ i, Ω * f i = f i * Ω * (g ((glLattice m).root i) * g ((glLattice m).root i)))
    (hΩv : ∀ x, (∀ i, e i x = 0) → Ω x = x) {ν : Fin m → ℤ} {p : V}
    (hp : IsHighest e W ν p) (w : List (Fin (m - 1))) :
    Ω ((w.map f).prod p) =
      ((q ^ casExp (ReductiveDatum.gl m).cartan
        (fun j => (ReductiveDatum.gl m).coroot j ν) w : kˣ) : k) • (w.map f).prod p := by
  have hsq : ∀ j, (((q ^ (ReductiveDatum.gl m).coroot j ν : kˣ) : k)) ^ 2 =
      ((q ^ (2 * (((ReductiveDatum.gl m).cartan.d j : ℤ) *
        (ReductiveDatum.gl m).coroot j ν)) : kˣ) : k) := by
    intro j
    rw [glCartan_d, Nat.cast_one, one_mul, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
      ← zpow_mul, mul_comm]
    rfl
  rw [casimir_apply_prod_f h.preRep hΩ (fun j => h.g_root_apply hp.1 j) (hΩv p hp.2) w,
    casEig_eq_zpow hsq w]

include hq in
/-- The weight of a highest weight vector is dominant. -/
theorem highest_coroot_nonneg {ν : Fin m → ℤ} {p : V} (hp : IsHighest e W ν p) (h0 : p ≠ 0)
    (i : Fin (m - 1)) : 0 ≤ (ReductiveDatum.gl m).coroot i ν :=
  h.coroot_nonneg hq (N := ⊥) (fun j x hx => by simp_all) (fun j x hx => by simp_all) hp.1
    (by simpa using h0) (fun j => by simpa using hp.2 j) i

include hq in
/-- A highest weight vector in the span of the words on another one is a multiple of it. -/
theorem mem_span_of_highest [FiniteDimensional k V] {ν ν' : Fin m → ℤ} {p z : V}
    (hp : IsHighest e W ν p) (hp0 : p ≠ 0) (hz : IsHighest e W ν' z) (hz0 : z ≠ 0)
    (hzs : z ∈ Submodule.span k (Set.range fun w : List (Fin (m - 1)) => (w.map f).prod p)) :
    ν' = ν ∧ z ∈ Submodule.span k {p} := by
  obtain ⟨Ω, -, -, hΩ3, hΩv, -⟩ := h.exists_casimir hq ⊤ (fun _ _ _ => trivial)
    (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  have hs := h.mem_span_of_weight hq (wt := fun w => ν - wordWeight w)
    (fun w => h.prod_f_highest_mem hp w) hz.1 hzs
  by_cases hν : ν' = ν
  · refine ⟨hν, Submodule.span_mono ?_ hs⟩
    rintro _ ⟨w, hw, rfl⟩
    have hw0 : wordWeight w = 0 := sub_eq_self.1 (hw.trans hν)
    have hl := glHeight_wordWeight w
    rw [hw0, map_zero] at hl
    obtain rfl : w = [] := List.length_eq_zero_iff.1 (by omega)
    simp
  · refine absurd (Module.End.eq_zero_of_mem_span_eigen (T := Ω) (c := 1) ?_ hs
      (by rw [hΩv z hz.2, one_smul])) hz0
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨_, ?_, h.casimir_apply hΩ3 hΩv hp w⟩
    have hne : w ≠ [] := by
      rintro rfl
      exact hν (by simpa [wordWeight] using hw.symm)
    have hpos := casExp_pos_of_dominant (h.highest_coroot_nonneg hq hp hp0)
      (h.highest_coroot_nonneg hq hz hz0) hw hne
    intro h1
    have := zpow_injective_of_not_root hq
      ((Units.val_injective (h1.trans Units.val_one.symm)).trans (zpow_zero q).symm)
    omega

/-- The span of the words on highest weight vectors is stable under the raising operators. -/
theorem e_primitiveSpan_mem (i : Fin (m - 1)) {x : V} (hx : x ∈ primitiveSpan e f W) :
    e i x ∈ primitiveSpan e f W := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨ν, p, w, hp, rfl⟩ := hy
    refine Submodule.span_mono ?_
      (e_apply_prod_f_mem h.preRep (fun j => h.g_root_apply hp.1 j) hp.2 i w)
    rintro _ ⟨w', rfl⟩
    exact ⟨ν, p, w', hp, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul r y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy

/-- The span of the words on highest weight vectors is stable under the torus. -/
theorem g_primitiveSpan_mem (μ : (Fin m → ℤ) →+ ℤ) {x : V} (hx : x ∈ primitiveSpan e f W) :
    g μ x ∈ primitiveSpan e f W := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨ν, p, w, hp, rfl⟩ := hy
    rw [h.g_apply μ _ _ (h.prod_f_highest_mem hp w)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ν, p, w, hp, rfl⟩)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul r y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy

include hq in
/-- Complete reducibility: the words on highest weight vectors span the module. -/
theorem primitiveSpan_eq_top [FiniteDimensional k V] : primitiveSpan e f W = ⊤ := by
  set N := primitiveSpan e f W with hN
  by_contra hne
  have hex : ∃ ν, ¬ W ν ≤ N := by
    by_contra hall
    push Not at hall
    exact hne (eq_top_iff.2 (h.iSup_eq_top ▸ iSup_le hall))
  obtain ⟨ν, hν, hmax⟩ := exists_top_weight (n := n) (P := fun ν => ¬ W ν ≤ N)
    (fun ν hν => by_contra fun hb => hν (by rw [h.eq_bot ν hb]; exact bot_le)) hex
  obtain ⟨w, hw, hwN⟩ := SetLike.not_le_iff_exists.1 hν
  have hwe : ∀ i, e i w ∈ N := fun i => not_not.1 (hmax i) (h.e_mem i ν w hw)
  have hNe : ∀ i, ∀ x ∈ N, e i x ∈ N := fun i _ hx => h.e_primitiveSpan_mem i hx
  have hNf : ∀ i, ∀ x ∈ N, f i x ∈ N := fun i _ hx => f_primitiveSpan_mem i hx
  obtain ⟨Ω, hΩ1, hΩ2, hΩ3, hΩv, hΩN⟩ := h.exists_casimir hq N hNe hNf
    (fun μ _ hx => h.g_primitiveSpan_mem μ hx)
  have hdom := h.coroot_nonneg hq hNe hNf hw hwN hwe
  have hΩW : ∀ {ν' : Fin m → ℤ} {x : V}, x ∈ W ν' → Ω x ∈ W ν' := fun {ν' x} hx =>
    h.mem_weightSpace hq fun μ => by
      rw [← Module.End.mul_apply, hΩ1, Module.End.mul_apply, h.g_apply μ ν' x hx, map_smul]
  let gen : {a : (Fin m → ℤ) × V × List (Fin (m - 1)) // IsHighest e W a.1 a.2.1} → V :=
    fun a => (a.1.2.2.map f).prod a.1.2.1
  have hgen : N ≤ Submodule.span k (Set.range gen) := Submodule.span_le.2 (by
    rintro _ ⟨ν', p, l, hp, rfl⟩
    exact Submodule.subset_span ⟨⟨(ν', p, l), hp⟩, rfl⟩)
  have hgenN : ∀ a, gen a ∈ N := fun a =>
    Submodule.subset_span ⟨_, _, _, a.2, rfl⟩
  have hwt : ∀ {ν' : Fin m → ℤ} {x : V}, x ∈ W ν' → x ∈ N →
      x ∈ Submodule.span k (gen '' {a | a.1.1 - wordWeight a.1.2.2 = ν'}) := fun hx hxN =>
    h.mem_span_of_weight hq (fun a => h.prod_f_highest_mem a.2 _) hx (hgen hxN)
  have hgW : Submodule.span k (gen '' {a | a.1.1 - wordWeight a.1.2.2 = ν}) ≤ W ν :=
    Submodule.span_le.2 (by
      rintro _ ⟨a, ha, rfl⟩
      rw [← (ha : _ = ν)]
      exact h.prod_f_highest_mem a.2 _)
  -- split off the part on which `Ω - 1` is invertible
  have hsplit : ∀ u ∈ Submodule.span k (gen '' {a | a.1.1 - wordWeight a.1.2.2 = ν}),
      ∃ t ∈ Submodule.span k (gen '' {a | a.1.1 - wordWeight a.1.2.2 = ν}),
        ∀ i, e i (u - (Ω t - t)) = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      by_cases h0 : a.1.2.1 = 0
      · exact ⟨0, Submodule.zero_mem _, fun i => by simp [gen, h0]⟩
      by_cases hnil : a.1.2.2 = []
      · refine ⟨0, Submodule.zero_mem _, fun i => ?_⟩
        simp [gen, hnil, a.2.2 i]
      · have hpos := casExp_pos_of_dominant (h.highest_coroot_nonneg hq a.2 h0) hdom ha hnil
        have hc : ((q ^ casExp (ReductiveDatum.gl m).cartan
            (fun j => (ReductiveDatum.gl m).coroot j a.1.1) a.1.2.2 : kˣ) : k) - 1 ≠ 0 := by
          intro h1
          have := zpow_injective_of_not_root hq
            ((Units.val_injective ((sub_eq_zero.1 h1).trans Units.val_one.symm)).trans
              (zpow_zero q).symm)
          omega
        refine ⟨(((q ^ casExp (ReductiveDatum.gl m).cartan
          (fun j => (ReductiveDatum.gl m).coroot j a.1.1) a.1.2.2 : kˣ) : k) - 1)⁻¹ • gen a,
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, rfl⟩), fun i => ?_⟩
        simp only [gen, map_smul, h.casimir_apply hΩ3 hΩv a.2, smul_smul, ← sub_smul, ← mul_sub_one,
          inv_mul_cancel₀ hc, one_smul, sub_self, map_zero]
    | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨t₁, ht₁, h₁⟩ := hx
      obtain ⟨t₂, ht₂, h₂⟩ := hy
      refine ⟨t₁ + t₂, Submodule.add_mem _ ht₁ ht₂, fun i => ?_⟩
      have := h₁ i
      have := h₂ i
      rw [map_add Ω, show x + y - (Ω t₁ + Ω t₂ - (t₁ + t₂)) =
        (x - (Ω t₁ - t₁)) + (y - (Ω t₂ - t₂)) by abel, map_add, h₁ i, h₂ i, add_zero]
    | smul r x _ hx =>
      obtain ⟨t, ht, h₁⟩ := hx
      refine ⟨r • t, Submodule.smul_mem _ r ht, fun i => ?_⟩
      rw [map_smul Ω, ← smul_sub, ← smul_sub, map_smul, h₁ i, smul_zero]
  obtain ⟨t, ht, hte⟩ := hsplit _
    (hwt (Submodule.sub_mem _ (hΩW hw) hw) (hΩN w hwe))
  have htN : t ∈ N := (Submodule.span_le.2 (by rintro _ ⟨a, -, rfl⟩; exact hgenN a)) ht
  have hw₁ : w - t ∈ W ν := Submodule.sub_mem _ hw (hgW ht)
  refine hwN ?_
  suffices hhi : IsHighest e W ν (w - t) by
    have h1 := N.add_mem (Submodule.subset_span ⟨ν, w - t, [], hhi, rfl⟩ :
      (([] : List (Fin (m - 1))).map f).prod (w - t) ∈ N) htN
    simpa using h1
  refine ⟨hw₁, fun i => ?_⟩
  set u := e i (w - t) with hu
  have huN : u ∈ N := by
    rw [hu, map_sub]
    exact N.sub_mem (hwe i) (hNe i _ htN)
  have huW : u ∈ W (ν + (ReductiveDatum.gl m).root i) := h.e_mem i ν _ hw₁
  have h5 : g ((glLattice m).root i) (g ((glLattice m).root i) (Ω u)) = u := by
    have h6 := LinearMap.congr_fun (hΩ2 i) (w - t)
    simp only [Module.End.mul_apply] at h6
    rw [← hu] at h6
    rw [← h6, show Ω (w - t) = (w - t) + (Ω w - w - (Ω t - t)) by rw [map_sub]; abel, map_add,
      hte i, add_zero]
  rw [h.g_root_apply (hΩW huW), map_smul, h.g_root_apply (hΩW huW), smul_smul] at h5
  set d := (ReductiveDatum.gl m).coroot i (ν + (ReductiveDatum.gl m).root i) with hd
  have hd2 : d = (ReductiveDatum.gl m).coroot i ν + 2 := by
    rw [hd, map_add, (ReductiveDatum.gl m).coroot_root, CartanDatum.cartan_diag]
  refine Module.End.eq_zero_of_mem_span_eigen (T := Ω) (c := ((q ^ (-2 * d) : kˣ) : k)) ?_
    (hwt huW huN) ?_
  swap
  · calc Ω u = ((q ^ (-2 * d) : kˣ) : k) •
          (((q ^ d : kˣ) : k) * ((q ^ d : kˣ) : k)) • Ω u := by
          rw [smul_smul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add,
            show -2 * d + (d + d) = 0 by ring, zpow_zero, Units.val_one, one_smul]
      _ = _ := by rw [h5]
  rintro _ ⟨a, ha, rfl⟩
  by_cases h0 : a.1.2.1 = 0
  · exact ⟨((q ^ (-2 * d) : kˣ) : k) + 1, by simp, by simp [gen, h0]⟩
  refine ⟨_, ?_, h.casimir_apply hΩ3 hΩv a.2 _⟩
  have hpos := casExp_add_pos (C := (ReductiveDatum.gl m).cartan)
    (m := fun j => (ReductiveDatum.gl m).coroot j a.1.1)
    (μ := fun j => (ReductiveDatum.gl m).coroot j ν) (i := i) (w := a.1.2.2)
    (sum_pair_nonneg (ReductiveDatum.gl m).isFiniteType _) hdom (fun j => by
      rw [pair_eq_coroot, glCartan_d, Nat.cast_one, one_mul, one_mul, CartanDatum.pairing,
        glCartan_d, Nat.cast_one, one_mul, ← map_sub, (ha : _ = _), map_add,
        (ReductiveDatum.gl m).coroot_root])
  intro h1
  have := zpow_injective_of_not_root hq (Units.val_injective h1)
  simp only [glCartan_d, Nat.cast_one, one_mul] at hpos
  omega

end IsBoundedModule

end FoamCat
