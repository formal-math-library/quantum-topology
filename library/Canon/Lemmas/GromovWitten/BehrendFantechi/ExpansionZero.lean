/-
Differentials with values in a line bundle and their expansions.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.FrameForms

/-!
# Expansions of differentials with values in a line bundle

Let `θ` be a regular differential of a nodal curve with values in the pull back of `O(l)`.  Near a
smooth point `y` it is a power series in a local coordinate `T`, and the coefficients are the
residues of `θ` divided by the powers of `T - T(y)`.  A differential is zero when all coefficients
are zero at one point of every component.  As these differentials have finite dimension, finitely
many coefficients suffice.

## Main definitions

* `GromovWitten.FixedMaps.taylorResidue`: the coefficients.
* `GromovWitten.FixedMaps.taylorDual`: the coefficients as linear forms.

## Main results

* `GromovWitten.FixedMaps.finite_lineForms`: the differentials have finite dimension.
* `GromovWitten.FixedMaps.eq_zero_of_taylorResidue_eq_zero`: the coefficients determine them.
* `GromovWitten.FixedMaps.exists_span_taylorDual_eq_top`: finitely many coefficients span the dual.
* `GromovWitten.FixedMaps.exists_forall_taylorResidue_eq_zero`: finitely many coefficients suffice.
-/

open Filter Set Topology Module RiemannSurface TopologicalRecursion StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

/-- An analytic function is zero if it has no residues when it is divided by the powers of a
coordinate. -/
theorem TopologicalRecursion.eventually_eq_zero_of_residue_div_eq_zero {F G : ℂ → ℂ} {c : ℂ}
    (hF : AnalyticAt ℂ F c) (hG : AnalyticAt ℂ G c) (hG' : deriv G c ≠ 0)
    (h : ∀ k : ℕ, residue (fun z => F z / (G z - G c) ^ (k + 1)) c = 0) : ∀ᶠ z in 𝓝 c, F z = 0 := by
  by_contra h0
  obtain ⟨n, F', hF', hF0, hFe⟩ := hF.exists_eventuallyEq_pow_smul_nonzero_iff.2 h0
  have hd : AnalyticAt ℂ (dslope G c) c :=
    hG.elim fun _ h => ⟨_, h.has_fpower_series_dslope_fslope⟩
  have hd0 : dslope G c c ≠ 0 := by rwa [dslope_same]
  have h1 : AnalyticAt ℂ (fun z => F' z / dslope G c z ^ (n + 1)) c :=
    hF'.div (hd.pow _) (pow_ne_zero _ hd0)
  refine div_ne_zero hF0 (pow_ne_zero (n + 1) hd0) ((residue_div_sub h1).symm.trans
    (Eq.trans (residue_congr ?_) (h n)))
  filter_upwards [mem_nhdsWithin_of_mem_nhds hFe, self_mem_nhdsWithin] with z hz (hzc : z ≠ c)
  have h2 : G z - G c = (z - c) * dslope G c z := (sub_smul_dslope G c z).symm
  rw [hz, h2, smul_eq_mul, mul_pow, pow_succ (z - c), mul_assoc,
    mul_div_mul_left _ _ (pow_ne_zero n (sub_ne_zero.2 hzc)), div_div, mul_comm]

section Dual

variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- If the linear forms of a family separate the vectors then finitely many span the dual space. -/
private theorem exists_span_eq_top [FiniteDimensional k V] (δ : ι → ℕ → Dual k V)
    (h : ∀ v, (∀ i n, δ i n v = 0) → v = 0) :
    ∃ K : ℕ, Submodule.span k (range fun x : ι × Fin K => δ x.1 x.2) = ⊤ := by
  let W : ℕ →o Submodule k (Dual k V) :=
    { toFun K := Submodule.span k (range fun x : ι × Fin K => δ x.1 x.2)
      monotone' K L hKL := Submodule.span_mono (range_subset_iff.2 fun x =>
        ⟨(x.1, Fin.castLE hKL x.2), rfl⟩) }
  obtain ⟨K, hK⟩ := monotone_stabilizes_iff_noetherian.2 inferInstance W
  refine ⟨K, ?_⟩
  change W K = ⊤
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W K),
    (Submodule.eq_bot_iff _).2 fun v hv => h v fun i n =>
      (Submodule.mem_dualCoannihilator _).1 hv (δ i n) ?_, Submodule.dualAnnihilator_bot]
  rw [hK (max K (n + 1)) (le_max_left _ _)]
  exact Submodule.subset_span ⟨(i, ⟨n, by omega⟩), rfl⟩

private theorem eq_zero_of_span_eq_top {S : Set (Dual k V)} (h : Submodule.span k S = ⊤) {v : V}
    (hv : ∀ δ ∈ S, δ v = 0) : v = 0 :=
  (Module.forall_dual_apply_eq_zero_iff k v).1 fun δ => Submodule.span_induction
    (p := fun δ _ => δ v = 0) hv rfl (fun δ ε _ _ h1 h2 => by rw [LinearMap.add_apply, h1, h2,
      add_zero]) (fun a δ _ h1 => by rw [LinearMap.smul_apply, h1, smul_zero])
    (h.symm ▸ Submodule.mem_top : δ ∈ Submodule.span k S)

end Dual

namespace GromovWitten.FixedMaps

variable {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {node : κ → Y × Y}
  {φ : Y → OnePoint ℂ} {l : ℤ}

/-- The **coefficient** of a differential with values in a line bundle at a power of the function
`T - T(y)`: the residue at `y` of the quotient, in the frame `b` of the line bundle. -/
def taylorResidue (b : Bool) (T : Y → ℂ) (k : ℕ) (y : Y) (θ : Bool → atlas ℂ Y → ℂ → ℂ) : ℂ :=
  residueAt (fun e z => θ b e z / (T (e.1.symm z) - T y) ^ (k + 1)) y

variable [RiemannSurface Y] [Finite κ] {b : Bool} {T : Y → ℂ} {y : Y}
  {θ : Bool → atlas ℂ Y → ℂ → ℂ}

private theorem analyticAt_of_mem (hφ : Continuous φ) (hθ : θ ∈ lineForms node φ l)
    (hy : y ∉ branches node) (hb : φ y ≠ framePole b) :
    AnalyticAt ℂ (θ b (chartMem y)) (chartAt ℂ y y) :=
  analyticAt_of_mem_lineForms hφ hθ ⟨mem_chart_target ℂ y, by
    rw [mem_preimage, show (chartMem y).1.symm (chartAt ℂ y y) = y from
      (chartAt ℂ y).left_inv (mem_chart_source ℂ y)]
    exact not_or.2 ⟨hy, hb⟩⟩

private theorem meromorphicAt_div (hφ : Continuous φ) (hθ : θ ∈ lineForms node φ l)
    (hy : y ∉ branches node) (hb : φ y ≠ framePole b)
    (hT : AnalyticAt ℂ (T ∘ (chartAt ℂ y).symm) (chartAt ℂ y y)) (k : ℕ) :
    _root_.MeromorphicAt (fun z => θ b (chartMem y) z / (T ((chartAt ℂ y).symm z) - T y) ^ (k + 1))
      (chartAt ℂ y y) :=
  (analyticAt_of_mem hφ hθ hy hb).meromorphicAt.div
    ((hT.sub analyticAt_const).pow (k + 1)).meromorphicAt

/-- The coefficient at a smooth point as a linear form on the differentials. -/
def taylorDual (hφ : Continuous φ) (hy : y ∉ branches node) (hb : φ y ≠ framePole b)
    (hT : AnalyticAt ℂ (T ∘ (chartAt ℂ y).symm) (chartAt ℂ y y)) (k : ℕ) :
    Dual ℂ (lineForms node φ l) where
  toFun θ := taylorResidue b T k y θ
  map_add' θ η := (congrArg (residue · _) (funext fun _ => add_div _ _ _)).trans (residue_add
    (meromorphicAt_div hφ θ.2 hy hb hT k) (meromorphicAt_div hφ η.2 hy hb hT k))
  map_smul' c θ := (congrArg (residue · _) (funext fun _ => mul_div_assoc _ _ _)).trans
    (residue_const_mul (meromorphicAt_div hφ θ.2 hy hb hT k) c)

@[simp]
theorem taylorDual_apply (hφ : Continuous φ) (hy : y ∉ branches node) (hb : φ y ≠ framePole b)
    (hT : AnalyticAt ℂ (T ∘ (chartAt ℂ y).symm) (chartAt ℂ y y)) (k : ℕ) (θ : lineForms node φ l) :
    taylorDual hφ hy hb hT k θ = taylorResidue b T k y θ :=
  rfl

/-- A differential whose coefficients at a smooth point are zero is zero next to it. -/
theorem eventually_eq_zero_of_taylorResidue_eq_zero (hφ : Continuous φ)
    (hθ : θ ∈ lineForms node φ l) (hy : y ∉ branches node) (hb : φ y ≠ framePole b)
    (hT : AnalyticAt ℂ (T ∘ (chartAt ℂ y).symm) (chartAt ℂ y y))
    (hT' : deriv (T ∘ (chartAt ℂ y).symm) (chartAt ℂ y y) ≠ 0)
    (h : ∀ k, taylorResidue b T k y θ = 0) : ∀ᶠ z in 𝓝 (chartAt ℂ y y), θ b (chartMem y) z = 0 :=
  eventually_eq_zero_of_residue_div_eq_zero (analyticAt_of_mem hφ hθ hy hb) hT hT' fun k => by
    simp only [Function.comp_apply, (chartAt ℂ y).left_inv (mem_chart_source ℂ y)]
    exact h k

section Compact

variable [CompactSpace Y] (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ)
  (hn : ∀ k, φ (node k).1 = φ (node k).2)

include hφ hn

/-- **The regular differentials with values in the line bundle have finite dimension.** -/
theorem finite_lineForms : Module.Finite ℂ (lineForms node φ l) := by
  obtain ⟨l, rfl⟩ : ∃ m, l = -m := ⟨-l, (neg_neg l).symm⟩
  have hfin : (branches node).Finite := (finite_range _).union (finite_range _)
  classical
  obtain ⟨s, Q, hs, hQ⟩ := exists_isLineFrame hφ l hfin
  exact Module.Finite.of_injective _ (hs.toForms_injective (A := hfin.toFinset ∪ Q) hφ hn hQ
    (by simp))

variable {ι : Type*} [Finite ι] {p : ι → Y} {c : ι → Bool} {S : ι → Y → ℂ}
  (hp : ∀ x, ∃ i, p i ∈ connectedComponent x) (hpn : ∀ i, p i ∉ branches node)
  (hc : ∀ i, φ (p i) ≠ framePole (c i))
  (hS : ∀ i, AnalyticAt ℂ (S i ∘ (chartAt ℂ (p i)).symm) (chartAt ℂ (p i) (p i)))
  (hS' : ∀ i, deriv (S i ∘ (chartAt ℂ (p i)).symm) (chartAt ℂ (p i) (p i)) ≠ 0)

include hp hpn hc hS hS'

/-- **A regular differential with values in the line bundle is zero** if all its coefficients are
zero at one point of every component. -/
theorem eq_zero_of_taylorResidue_eq_zero (hθ : θ ∈ lineForms node φ l)
    (h : ∀ i k, taylorResidue (c i) (S i) k (p i) θ = 0) : θ = 0 := by
  obtain ⟨l, rfl⟩ : ∃ m, l = -m := ⟨-l, (neg_neg l).symm⟩
  have hfin : (branches node).Finite := (finite_range _).union (finite_range _)
  classical
  obtain ⟨s, Q, hs, hQ⟩ := exists_isLineFrame hφ l hfin
  have hA : branches node ∪ Q ⊆ (hfin.toFinset ∪ Q : Finset Y) := by simp
  suffices h0 : (hs.toForms hφ hn hQ hA ⟨θ, hθ⟩ : atlas ℂ Y → ℂ → ℂ) = 0 from
    congrArg Subtype.val ((injective_iff_map_eq_zero _).1 (hs.toForms_injective hφ hn hQ hA)
      ⟨θ, hθ⟩ (Subtype.ext h0))
  refine eq_zero_of_formOrder_eq_top (T := (finite_range p).toFinset) (fun x => ?_)
    (mem_formsOn_of_mem_simplePoleForms (hs.toForms hφ hn hQ hA ⟨θ, hθ⟩).2)
    (fun x hx => meromorphicAt_of_mem_simplePoleForms (hs.toForms hφ hn hQ hA ⟨θ, hθ⟩).2 hx)
    fun t ht => ?_
  · obtain ⟨i, hi⟩ := hp x
    exact ⟨p i, by simp, hi⟩
  · obtain ⟨i, rfl⟩ := (finite_range p).mem_toFinset.1 ht
    refine meromorphicOrderAt_eq_top_iff.2 ?_
    have h1 := eventually_eq_zero_of_taylorResidue_eq_zero hφ.continuous hθ (hpn i) (hc i) (hS i)
      (hS' i) (h i)
    have hx := (chartAt ℂ (p i)).left_inv (mem_chart_source ℂ (p i))
    filter_upwards [eventually_chartAt_symm_notMem (hfin.toFinset ∪ Q).finite_toSet (p i),
      mem_nhdsWithin_of_mem_nhds h1, mem_nhdsWithin_of_mem_nhds (lineProduct_eventuallyEq
        (e := chartMem (p i)) hs.eq_zpow_mul hθ hφ.continuous (mem_chart_target ℂ (p i))
          (by rw [show (chartMem (p i)).1.symm (chartAt ℂ (p i) (p i)) = p i from hx]; exact hc i))]
      with z hz h2 h3
    rw [hs.toForms_apply hφ hn hQ hA ⟨θ, hθ⟩ (e := chartMem (p i)) hz, h3, h2, mul_zero]

/-- **Finitely many coefficients** at one point of every component span the dual of the regular
differentials with values in the line bundle. -/
theorem exists_span_taylorDual_eq_top : ∃ K : ℕ, Submodule.span ℂ (range fun x : ι × Fin K =>
    (taylorDual hφ.continuous (hpn x.1) (hc x.1) (hS x.1) x.2 : Dual ℂ (lineForms node φ l))) =
      ⊤ := by
  have := finite_lineForms (l := l) hφ hn
  exact exists_span_eq_top (fun i k => taylorDual hφ.continuous (hpn i) (hc i) (hS i) k)
    fun θ h => Subtype.ext (eq_zero_of_taylorResidue_eq_zero hφ hn hp hpn hc hS hS' θ.2 h)

/-- **Finitely many coefficients** at one point of every component determine a regular differential
with values in the line bundle. -/
theorem exists_forall_taylorResidue_eq_zero : ∃ K : ℕ, ∀ θ ∈ lineForms node φ l,
    (∀ i, ∀ k < K, taylorResidue (c i) (S i) k (p i) θ = 0) → θ = 0 := by
  obtain ⟨K, hK⟩ := exists_span_taylorDual_eq_top (l := l) hφ hn hp hpn hc hS hS'
  exact ⟨K, fun θ hθ h => congrArg Subtype.val (eq_zero_of_span_eq_top hK (v := ⟨θ, hθ⟩)
    (forall_mem_range.2 fun x => h x.1 x.2 x.2.2))⟩

end Compact

end GromovWitten.FixedMaps
