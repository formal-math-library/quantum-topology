/-
Operators of finite order along the diagonal are polydifferential.
-/
import Canon.Lemmas.FieldTheory.BV.Insertion.Basic
import Canon.Lemmas.FieldTheory.BV.PolyOperator
import Canon.Lemmas.FieldTheory.BV.DiffOp.Calculus
import Canon.Lemmas.FieldTheory.BV.Slice
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Operators of finite order along the diagonal

An insertion whose value at a point vanishes on every product with `r + 1` functions that vanish at
the point of the diagonal is a differential operator on the power of the manifold followed by
restriction to the diagonal.  Near a point of the manifold the operator is continued from the
diagonal by translations in a chart, and a partition of unity in the first argument puts the pieces
together.

## Main statements

* `FurtherNotions.ClassicalObservables.isDiffOpOfOrder_of_vanishing`: the order through products.
* `FurtherNotions.ClassicalObservables.hasFiniteOrder_of_isInsertion`: the operator.
-/

open scoped Manifold ContDiff Topology
open Set Filter BVTheory

noncomputable section

universe u

namespace FurtherNotions.ClassicalObservables

section Order

variable {EX : Type*} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type*}
  [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} {X : Type*} [TopologicalSpace X]
  [ChartedSpace HX X] {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {r : ℕ} {A : (X → V) → X → W}

/-- Iterated commutators of an operator that is linear on smooth maps are linear there and do not
see constants in the functions. -/
theorem iteratedCommutator_sub_const
    (hadd : ∀ u v, ContMDiff IX 𝓘(ℝ, V) ∞ u → ContMDiff IX 𝓘(ℝ, V) ∞ v → A (u + v) = A u + A v)
    (hsmul : ∀ (c : ℝ) u, ContMDiff IX 𝓘(ℝ, V) ∞ u → A (c • u) = c • A u) (x : X)
    (fs : List (X → ℝ)) (hf : ∀ f ∈ fs, ContMDiff IX 𝓘(ℝ, ℝ) ∞ f) :
    (∀ u v, ContMDiff IX 𝓘(ℝ, V) ∞ u → ContMDiff IX 𝓘(ℝ, V) ∞ v →
        iteratedCommutator fs A (u + v) = iteratedCommutator fs A u + iteratedCommutator fs A v) ∧
      (∀ (c : ℝ) u, ContMDiff IX 𝓘(ℝ, V) ∞ u →
        iteratedCommutator fs A (c • u) = c • iteratedCommutator fs A u) ∧
      ∀ u, ContMDiff IX 𝓘(ℝ, V) ∞ u →
        iteratedCommutator (fs.map fun f y => f y - f x) A u = iteratedCommutator fs A u := by
  induction fs with
  | nil => exact ⟨hadd, hsmul, fun _ _ => rfl⟩
  | cons f fs ih =>
    obtain ⟨h1, h2, h3⟩ := ih fun g hg => hf g (List.mem_cons_of_mem _ hg)
    have hfs := hf f List.mem_cons_self
    refine ⟨fun u v hu hv => ?_, fun c u hu => ?_, fun u hu => ?_⟩
    · show iteratedCommutator fs A (f • (u + v)) - f • iteratedCommutator fs A (u + v) =
        (iteratedCommutator fs A (f • u) - f • iteratedCommutator fs A u) +
          (iteratedCommutator fs A (f • v) - f • iteratedCommutator fs A v)
      rw [smul_add, h1 _ _ (hfs.smul hu) (hfs.smul hv), h1 u v hu hv, smul_add]
      abel
    · show iteratedCommutator fs A (f • c • u) - f • iteratedCommutator fs A (c • u) =
        c • (iteratedCommutator fs A (f • u) - f • iteratedCommutator fs A u)
      rw [smul_comm f c u, h2 c _ (hfs.smul hu), h2 c u hu, smul_sub, smul_comm f c]
    · have hsub : ContMDiff IX 𝓘(ℝ, ℝ) ∞ fun y => f y - f x := hfs.sub contMDiff_const
      show iteratedCommutator (fs.map fun f y => f y - f x) A ((fun y => f y - f x) • u) -
          (fun y => f y - f x) • iteratedCommutator (fs.map fun f y => f y - f x) A u =
        iteratedCommutator fs A (f • u) - f • iteratedCommutator fs A u
      have hc : ContMDiff IX 𝓘(ℝ, V) ∞ ((-f x) • u) :=
        (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := -f x)).smul hu
      rw [h3 _ (hsub.smul hu), h3 u hu, show (fun y => f y - f x) • u = f • u + (-f x) • u from
        funext fun y => by simp [add_smul, sub_eq_add_neg], h1 _ _ (hfs.smul hu) hc, h2 _ u hu]
      funext y
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.smul_apply', sub_smul,
        neg_smul]
      abel

/-- **The order of an operator through products**: an operator that is linear on smooth maps has
order at most `r` if at each point it kills the products with `r + 1` functions that vanish
there. -/
theorem isDiffOpOfOrder_of_vanishing
    (hsm : ∀ u, ContMDiff IX 𝓘(ℝ, V) ∞ u → ContMDiff IX 𝓘(ℝ, W) ∞ (A u))
    (hadd : ∀ u v, ContMDiff IX 𝓘(ℝ, V) ∞ u → ContMDiff IX 𝓘(ℝ, V) ∞ v → A (u + v) = A u + A v)
    (hsmul : ∀ (c : ℝ) u, ContMDiff IX 𝓘(ℝ, V) ∞ u → A (c • u) = c • A u)
    (hord : ∀ fs : List (X → ℝ), fs.length = r + 1 → (∀ f ∈ fs, ContMDiff IX 𝓘(ℝ, ℝ) ∞ f) →
      ∀ x, (∀ f ∈ fs, f x = 0) → ∀ u, ContMDiff IX 𝓘(ℝ, V) ∞ u → A (fs.prod • u) x = 0) :
    IsDiffOpOfOrder IX r A := by
  refine ⟨hsm, hadd, hsmul, fun fs hlen hf u hu => funext fun x => ?_⟩
  rw [← (iteratedCommutator_sub_const hadd hsmul x fs hf).2.2 u hu,
    iteratedCommutator_apply_of_eq_zero _ x (fun g hg => by
      obtain ⟨f, -, rfl⟩ := List.mem_map.1 hg
      exact sub_self _)]
  refine hord _ (by rwa [List.length_map]) (fun g hg => ?_) x (fun g hg => ?_) u hu
  all_goals obtain ⟨f, hf', rfl⟩ := List.mem_map.1 hg
  exacts [(hf f hf').sub contMDiff_const, sub_self _]

end Order

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- **Translations in a chart**: near a point there is a smooth family of maps of the power of the
manifold that take a point of the diagonal to a given tuple, and are the identity for tuples in the
diagonal. -/
theorem exists_translation {k : ℕ} [T2Space M] (i₀ : Fin k) (x₀ : M) :
    ∃ (τ : (Fin k → M) × (Fin k → M) → Fin k → M) (O : Set M), IsOpen O ∧ x₀ ∈ O ∧
      ContMDiff ((powModel n k).prod (powModel n k)) (powModel n k) ∞ τ ∧
        (∀ y : Fin k → M, (∀ i, y i ∈ O) → τ (y, fun _ => y i₀) = y) ∧
          ∀ (x : M) (z : Fin k → M), (∀ i, z i ∈ O) → τ (fun _ => x, z) = z := by
  obtain ⟨g, hg, hinv⟩ := exists_global_chart_symm (n := n) x₀
  obtain ⟨b⟩ : Nonempty (SmoothBumpFunction (𝓡 n) x₀) := inferInstance
  obtain ⟨κ, hκ, hev⟩ : ∃ κ : M → EuclideanSpace ℝ (Fin n),
      ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ κ ∧ ∀ᶠ x in 𝓝 x₀, g (κ x) = x := by
    refine ⟨fun x => b x • extChartAt (𝓡 n) x₀ x, b.contMDiff_smul contMDiffOn_extChartAt, ?_⟩
    filter_upwards [hinv, b.eventuallyEq_one] with x hx hb
    simpa [hb] using hx
  obtain ⟨O, hO, hOo, hxO⟩ := mem_nhds_iff.1 hev
  refine ⟨fun q i => g (κ (q.2 i) + κ (q.1 i) - κ (q.1 i₀)), O, hOo, hxO,
    contMDiff_pow_iff.2 fun i => hg.comp
      (((hκ.comp ((contMDiff_pow_apply i).comp contMDiff_snd)).add
        (hκ.comp ((contMDiff_pow_apply i).comp contMDiff_fst))).sub
          (hκ.comp ((contMDiff_pow_apply i₀).comp contMDiff_fst))),
    fun y hy => funext fun i => ?_, fun x z hz => funext fun i => ?_⟩
  · simpa using hO (hy i)
  · simpa using hO (hz i)

variable [T2Space M] {E : FieldBundle n M} {k r : ℕ} {e : ℤ} {B : MultiOp E k}
  (hB : IsInsertion e B)
  (hord : ∀ fs : List ((Fin k → M) → ℝ), fs.length = r + 1 →
    (∀ f ∈ fs, ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ f) → ∀ x : M, (∀ f ∈ fs, f (fun _ => x) = 0) →
      ∀ s : Kernel E k, IsSmoothKernel s → B (fs.prod • s) x = 0)
include hB hord

/-- **An insertion of finite order along the diagonal is local there.** -/
theorem apply_congr_diag {s t : Kernel E k} (hs : IsSmoothKernel s) (ht : IsSmoothKernel t) {x : M}
    (h : s =ᶠ[𝓝 fun _ => x] t) : B s x = B t x := by
  obtain ⟨W, hW, hWo, hxW⟩ := mem_nhds_iff.1 h
  obtain ⟨χ, hχ, -, hsub, h1⟩ := exists_pow_bump (n := n) hWo hxW
  let f : (Fin k → M) → ℝ := fun y => 1 - χ y
  have hw : IsSmoothKernel (s + (-1 : ℝ) • t) := hs.add (ht.const_smul _)
  have hprod : (List.replicate (r + 1) f).prod • (s + (-1 : ℝ) • t) = s + (-1 : ℝ) • t := by
    funext y
    rw [List.prod_replicate]
    by_cases hy : y ∈ tsupport χ
    · simp [show s y = t y from hW (hsub hy)]
    · simp [f, image_eq_zero_of_notMem_tsupport hy]
  have h0 := hord (List.replicate (r + 1) f) (by simp) (fun g hg => by
      rw [List.eq_of_mem_replicate hg]
      exact contMDiff_const.sub hχ) x (fun g hg => by
      rw [List.eq_of_mem_replicate hg]
      exact sub_eq_zero.2 h1.self_of_nhds.symm) _ hw
  rw [hprod, hB.map_add hs (ht.const_smul _), hB.map_smul _ ht] at h0
  simpa [sub_eq_zero, ← sub_eq_add_neg] using h0

/-- **Near a point of the manifold the operator is continued from the diagonal** by translations in
a chart. -/
theorem exists_local_extension (i₀ : Fin k) (x₀ : M) :
    ∃ (D : Kernel E k → (Fin k → M) → Fin E.size → ℝ) (O : Set M), IsOpen O ∧ x₀ ∈ O ∧
      IsDiffOpOfOrder (powModel n k) r D ∧
        ∀ s, IsSmoothKernel s → ∀ x ∈ O, D s (fun _ => x) = B s x := by
  obtain ⟨τ, O, hOo, hxO, hτ, hτ1, hτ2⟩ := exists_translation (n := n) i₀ x₀
  obtain ⟨ψ, hψ, -, hψO, hψ1⟩ :=
    exists_bump_eq_one (n := n) hOo (finite_singleton x₀) (singleton_subset_iff.2 hxO)
  have hτy : ∀ y, ContMDiff (powModel n k) (powModel n k) ∞ fun z => τ (y, z) := fun y =>
    hτ.comp (contMDiff_const.prodMk contMDiff_id)
  have hsτ : ∀ {s : Kernel E k}, IsSmoothKernel s → ∀ y, IsSmoothKernel fun z => s (τ (y, z)) :=
    fun hs y => ContMDiff.comp hs (hτy y)
  have hχ : ContMDiff (powModel n k) 𝓘(ℝ, ℝ) ∞ fun y : Fin k → M => ∏ i, ψ (y i) :=
    contMDiff_finsetProd fun i _ => hψ.comp (contMDiff_pow_apply i)
  have hχO : ∀ y : Fin k → M, ∏ i, ψ (y i) ≠ 0 → ∀ i, y i ∈ O := fun y hy i =>
    hψO (subset_tsupport _ (Finset.prod_ne_zero_iff.1 hy i (Finset.mem_univ i)))
  refine ⟨fun s y => (∏ i, ψ (y i)) • B (fun z => s (τ (y, z))) (y i₀),
    O ∩ interior {x | ψ x = 1}, hOo.inter isOpen_interior,
    ⟨hxO, mem_interior_iff_mem_nhds.2 (hψ1 x₀ rfl)⟩, ?_, fun s hs x hx => ?_⟩
  · refine isDiffOpOfOrder_of_vanishing (fun s hs => ?_) (fun s t hs ht => ?_) (fun c s hs => ?_)
      fun fs hlen hf y hy s hs => ?_
    · have h := hB.contMDiff_apply 0 k i₀ (fun _ y z => s (τ (y, z))) (ContMDiff.comp hs
        (hτ.comp ((contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd)))
      exact hχ.smul (h.comp
        ((contMDiff_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).prodMk contMDiff_id))
    · funext y
      exact (congrArg (fun v : M → Fin E.size → ℝ => (∏ i, ψ (y i)) • v (y i₀))
        (hB.map_add (hsτ hs y) (hsτ ht y))).trans (smul_add _ _ _)
    · funext y
      exact (congrArg (fun v : M → Fin E.size → ℝ => (∏ i, ψ (y i)) • v (y i₀))
        (hB.map_smul c (hsτ hs y))).trans
          (smul_comm (∏ i, ψ (y i)) c (B (fun z => s (τ (y, z))) (y i₀)))
    · by_cases hχy : ∏ i, ψ (y i) = 0
      · exact (congrArg (· • B (fun z => (fs.prod • s) (τ (y, z))) (y i₀)) hχy).trans
          (zero_smul _ _)
      · have hτd := hτ1 y (hχO y hχy)
        have e : (fun z => (fs.prod • s) (τ (y, z))) =
            (fs.map fun f z => f (τ (y, z))).prod • fun z => s (τ (y, z)) := by
          funext z
          simp [Pi.list_prod_apply, Function.comp_def]
        have h0 := hord (fs.map fun f z => f (τ (y, z))) (by rwa [List.length_map])
          (fun f hf' => by
            obtain ⟨f, hf'', rfl⟩ := List.mem_map.1 hf'
            exact (hf f hf'').comp (hτy y)) (y i₀) (fun f hf' => by
            obtain ⟨f, hf'', rfl⟩ := List.mem_map.1 hf'
            exact (congrArg f hτd).trans (hy f hf'')) _ (hsτ hs y)
        exact (congrArg (fun v => (∏ i, ψ (y i)) • B v (y i₀)) e).trans
          ((congrArg ((∏ i, ψ (y i)) • ·) h0).trans (smul_zero _))
  · have h1 : ∏ _i : Fin k, ψ x = 1 := by
      rw [show ψ x = 1 from interior_subset (s := {x | ψ x = 1}) hx.2, Finset.prod_const_one]
    have h2 := apply_congr_diag hB hord (hsτ hs fun _ => x) hs (x := x) <| by
      filter_upwards [eventually_all.2 fun i : Fin k =>
        ((continuous_apply i).tendsto fun _ => x).eventually (hOo.eventually_mem hx.1)] with z hz
      exact congrArg s (hτ2 x z hz)
    exact (congrArg₂ (· • ·) h1 h2).trans (one_smul _ _)

/-- **An insertion of finite order along the diagonal is polydifferential**, of finite order. -/
theorem hasFiniteOrder_of_isInsertion [SigmaCompactSpace M] (i₀ : Fin k) : HasFiniteOrder B := by
  choose D O hOo hxO hD hDB using exists_local_extension hB hord i₀
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 n) isClosed_univ O hOo
    fun x _ => mem_iUnion.2 ⟨x, hxO x⟩
  have hfin : ∀ s : Kernel E k, LocallyFinite fun i => Function.support
      fun y : Fin k → M => ρ i (y i₀) • D i s y := fun s =>
    (ρ.locallyFinite.preimage_continuous (continuous_apply i₀)).subset fun i y hy h0 =>
      hy ((congrArg (· • D i s y) h0).trans (zero_smul _ _))
  have hpt : ∀ (s : Kernel E k) (y : Fin k → M),
      (Function.support fun i => ρ i (y i₀) • D i s y).Finite := fun s y =>
    (hfin s).point_finite y
  refine ⟨fun s y => ∑ᶠ i, ρ i (y i₀) • D i s y, ⟨r, isDiffOpOfOrder_of_vanishing
    (fun s hs => ?_) (fun s t hs ht => funext fun y => ?_) (fun c s hs => funext fun y => ?_)
      fun fs hlen hf y hy s hs => ?_⟩, fun s hs x => ?_⟩
  · exact contMDiff_finsum (fun i => ((ρ i).contMDiff.comp (contMDiff_pow_apply i₀)).smul
      ((hD i).contMDiff_apply s hs)) (hfin s)
  · refine Eq.trans ?_ (finsum_add_distrib (hpt s y) (hpt t y))
    refine finsum_congr fun i => ?_
    rw [(hD i).map_add s t hs ht, Pi.add_apply, smul_add]
  · refine Eq.trans ?_ (smul_finsum' c (hpt s y)).symm
    refine finsum_congr fun i => ?_
    rw [(hD i).map_smul c s hs, Pi.smul_apply, smul_comm]
  · refine finsum_eq_zero_of_forall_eq_zero fun i => ?_
    rw [← iteratedCommutator_apply_of_eq_zero (A := D i) fs y hy,
      (hD i).iteratedCommutator_eq_zero fs hlen hf s hs, Pi.zero_apply, smul_zero]
  · have h1 : ∀ i, ρ i x • D i s (fun _ => x) = ρ i x • B s x := fun i => by
      by_cases hx : ρ i x = 0
      · rw [hx, zero_smul, zero_smul]
      · rw [hDB i s hs x (hρ i (subset_tsupport _ hx))]
    refine Eq.trans ?_ (finsum_congr h1).symm
    rw [← finsum_smul, ρ.sum_eq_one (mem_univ x), one_smul]

end FurtherNotions.ClassicalObservables
