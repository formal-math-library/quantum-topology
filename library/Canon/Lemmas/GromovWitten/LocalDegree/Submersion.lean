/-
Polar parts at the marks of a smooth curve and the dual of its holomorphic differentials.
-/
import Canon.Lemmas.GromovWitten.BranchMap.PairingForm
import Canon.Lemmas.GromovWitten.LocalDegree.Infinitesimal
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.CanonicalDegree

/-!
# Polar parts and differentials on smooth curves

On a smooth curve of genus `g` let polar parts of order `μ i` at most be given at the marks, as
polynomials in the inverses of coordinates.  If the sum of the `μ i` is larger than `2 g - 2`, their
residues against the holomorphic differentials can be prescribed: a differential which is
orthogonal to them all has more than `2 g - 2` zeros.

## Main definitions

* `GromovWitten.poleFunctional`: the residue against a power of an inverse coordinate.
* `GromovWitten.polarMap`: the pairing as a linear map of the coefficients of the polar parts.

## Main results

* `GromovWitten.surjective_polarMap`.
* `GromovWitten.polarPairing_eq_polarMap`: the polar parts that are used.
-/

open Set Filter Topology Function RiemannSurface TopologicalRecursion StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

/-- A function with a simple pole has a residue that is not zero. -/
theorem residue_ne_zero {F : ℂ → ℂ} {a : ℂ} (h : meromorphicOrderAt F a = ((-1 : ℤ) : WithTop ℤ)) :
    residue F a ≠ 0 := by
  have hm : _root_.MeromorphicAt F a := meromorphicAt_of_meromorphicOrderAt_ne_zero (by simp [h])
  obtain ⟨G, hG, hG0, hev⟩ := (meromorphicOrderAt_eq_int_iff hm).1 h
  rw [residue_congr (g := fun z => G z / (z - a)) (hev.mono fun z hz => by
    rw [hz, zpow_neg_one, smul_eq_mul, inv_mul_eq_div]), residue_div_sub hG]
  exact hG0

/-- **Vanishing from residues**: a function whose residues against `ζ⁻¹`, …, `ζ ^ (-N)` vanish, for
a coordinate `ζ`, has a zero of order `N` at least. -/
theorem le_meromorphicOrderAt_of_residue {t ζ : ℂ → ℂ} {a : ℂ} (ht : AnalyticAt ℂ t a)
    (hζ : meromorphicOrderAt ζ a = 1) {N : ℕ}
    (h : ∀ k < N, residue (fun w => (ζ w)⁻¹ ^ (k + 1) * t w) a = 0) :
    ((N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt t a := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨l, hl⟩ := WithTop.ne_top_iff_exists.1 hlt.ne_top
  have h0 := ht.meromorphicOrderAt_nonneg
  rw [← hl] at hlt h0
  have h1 : l < N := by exact_mod_cast hlt
  have h2 : 0 ≤ l := by exact_mod_cast h0
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h2
  refine residue_ne_zero ?_ (h k (by omega))
  have hm : _root_.MeromorphicAt ζ a := meromorphicAt_of_meromorphicOrderAt_ne_zero (by simp [hζ])
  change meromorphicOrderAt (ζ⁻¹ ^ (k + 1) * t) a = _
  rw [meromorphicOrderAt_mul (hm.inv.pow _) ht.meromorphicAt, meromorphicOrderAt_pow hm.inv,
    meromorphicOrderAt_inv, hζ, ← hl]
  exact congrArg ((↑) : ℤ → WithTop ℤ) (by push_cast; ring : ((k + 1 : ℕ) : ℤ) * -1 + k = -1)

variable {g n : ℕ} {C : StableNodalCurve g n} {μ : Fin n → ℕ}

/-- Without nodes the regular differentials are the holomorphic ones. -/
theorem mem_holomorphicOneForms_of_nodes_eq_zero (hC : C.nodes = 0) {θ : atlas ℂ C.carrier → ℂ → ℂ}
    (hθ : θ ∈ regularOneForms C.node) : θ ∈ holomorphicOneForms C.carrier := by
  have : IsEmpty (Fin C.nodes) := by rw [hC]; infer_instance
  have hb : branches C.node = ∅ := by rw [branches, range_eq_empty, range_eq_empty, union_empty]
  intro e e'
  have h := hθ.1 e e'
  rwa [hb, compl_empty, preimage_univ, inter_univ] at h

/-- The residue at a mark of a regular differential divided by a power of a meromorphic function, as
a functional. -/
def poleFunctional {z : C.carrier → ℂ} {i : Fin n}
    (hz : RiemannSurface.MeromorphicAt z (C.mark i)) (j : ℕ) :
    Module.Dual ℂ (regularOneForms C.node) where
  toFun θ := residueAt (fun e w => (z (e.1.symm w) ^ j)⁻¹ * θ.1 e w) (C.mark i)
  map_add' θ θ' := by
    have hm := ((hz.pow j).inv)
    refine Eq.trans ?_ (residue_add (hm.mul (analyticAt_mark θ.2 i).meromorphicAt)
      (hm.mul (analyticAt_mark θ'.2 i).meromorphicAt))
    exact congrArg (residue · _) (funext fun w => mul_add _ _ _)
  map_smul' a θ := by
    have hm := ((hz.pow j).inv)
    refine Eq.trans ?_ (residue_const_mul (hm.mul (analyticAt_mark θ.2 i).meromorphicAt) a)
    exact congrArg (residue · _) (funext fun w => mul_left_comm _ _ _)

variable {z : Fin n → C.carrier → ℂ}

/-- **A holomorphic differential with many zeros at the marks is zero**: if `∑ i, μ i` is larger
than `2 g - 2` and its residues against the first `μ i` powers of an inverse coordinate at each
mark vanish. -/
theorem eq_zero_of_poleFunctional (hC : C.nodes = 0) (hμ : 2 * g < 2 + ∑ i, μ i)
    (hz : ∀ i, RiemannSurface.order (z i) (C.mark i) = 1)
    (hm : ∀ i, RiemannSurface.MeromorphicAt (z i) (C.mark i)) (θ : regularOneForms C.node)
    (h : ∀ i, ∀ j < μ i, poleFunctional (hm i) (j + 1) θ = 0) : θ = 0 := by
  have := C.compactSpace
  obtain ⟨hconn, hg⟩ := connectedSpace_of_nodes_eq_zero hC
  have hθ := mem_holomorphicOneForms_of_nodes_eq_zero hC θ.2
  by_contra h0
  have h0' : θ.1 ≠ 0 := fun h' => h0 (Subtype.ext h')
  have hne : ∀ x, formOrder θ.1 x ≠ ⊤ := fun x hx => h0' (eq_zero_of_formOrder_eq_top hθ hx)
  have hsum := finsum_formOrder_eq_of_mem hθ h0'
  rw [finrank_holomorphicOneForms, hg] at hsum
  have hmark : ∀ i, ((μ i : ℤ) : WithTop ℤ) ≤ formOrder θ.1 (C.mark i) := fun i =>
    le_meromorphicOrderAt_of_residue (analyticAt_mark θ.2 i) (hz i) fun k hk => by
      refine Eq.trans (congrArg (residue · _) (funext fun w => ?_)) (h i k hk)
      simp
  classical
  have hfin := (isMeromorphicFamily_of_mem hθ).finite_formOrder_ne_zero hne
  have hnonneg : ∀ x, 0 ≤ (formOrder θ.1 x).untop₀ := fun x => by
    have h1 : 0 ≤ formOrder θ.1 x := (StableMappingClass.Moduli.analyticAt_coefficient hθ
      (chartMem x) (mem_chart_target ℂ x)).meromorphicOrderAt_nonneg
    obtain ⟨o, ho⟩ := WithTop.ne_top_iff_exists.1 (hne x)
    rw [← ho] at h1 ⊢
    exact_mod_cast h1
  have hle : ∑ i, (μ i : ℤ) ≤ ∑ᶠ x, (formOrder θ.1 x).untop₀ := by
    rw [finsum_eq_sum_of_support_subset (s := hfin.toFinset ∪ Finset.univ.image C.mark) _
      fun x hx => Finset.mem_coe.2 <| Finset.mem_union_left _ <| (Set.Finite.mem_toFinset _).2
        fun h0 => hx (by simp [h0])]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
      fun x _ _ => hnonneg x)
    rw [Finset.sum_image fun i _ j _ hij => C.injective_mark hij]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := hmark i
    obtain ⟨o, ho⟩ := WithTop.ne_top_iff_exists.1 (hne (C.mark i))
    rw [← ho] at h1 ⊢
    exact_mod_cast h1
  rw [hsum] at hle
  have : ((∑ i, μ i : ℕ) : ℤ) = ∑ i, (μ i : ℤ) := by push_cast; rfl
  omega

/-- **The polar parts map onto the dual of the regular differentials**: the functionals of the first
`μ i` powers of an inverse coordinate at each mark span it. -/
theorem span_poleFunctional (hC : C.nodes = 0) (hμ : 2 * g < 2 + ∑ i, μ i)
    (hz : ∀ i, RiemannSurface.order (z i) (C.mark i) = 1)
    (hm : ∀ i, RiemannSurface.MeromorphicAt (z i) (C.mark i)) :
    Submodule.span ℂ (range fun k : (i : Fin n) × Fin (μ i) =>
      poleFunctional (hm k.1) (k.2 + 1)) = ⊤ := by
  have := C.compactSpace
  set W := Submodule.span ℂ (range fun k : (i : Fin n) × Fin (μ i) =>
    poleFunctional (hm k.1) (k.2 + 1))
  have hW : W.dualCoannihilator = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun θ hθ => eq_zero_of_poleFunctional hC hμ hz hm θ ?_
    exact fun i j hj => (Submodule.mem_dualCoannihilator θ).1 hθ _
      (Submodule.subset_span ⟨⟨i, ⟨j, hj⟩⟩, rfl⟩)
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq W
  rw [hW, finrank_bot, add_zero] at h
  exact Submodule.eq_top_of_finrank_eq (h.trans Subspace.dual_finrank_eq.symm)

variable (μ) in
/-- The pairing of polar parts with regular differentials, as a linear map of the coefficients of
the powers of inverse coordinates at the marks. -/
def polarMap (hm : ∀ i, RiemannSurface.MeromorphicAt (z i) (C.mark i)) :
    ((i : Fin n) → Fin (μ i) → ℂ) →ₗ[ℂ] Module.Dual ℂ (regularOneForms C.node) where
  toFun p := ∑ i, ∑ j, p i j • poleFunctional (hm i) (j + 1)
  map_add' p q := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a p := by simp only [Pi.smul_apply, smul_assoc, Finset.smul_sum, RingHom.id_apply]

/-- The pairing as a sum. -/
theorem polarMap_apply (hm : ∀ i, RiemannSurface.MeromorphicAt (z i) (C.mark i))
    (p : (i : Fin n) → Fin (μ i) → ℂ) (θ : regularOneForms C.node) :
    polarMap μ hm p θ = ∑ i, ∑ j, p i j * poleFunctional (hm i) (j + 1) θ := by
  change (∑ i, ∑ j, p i j • poleFunctional (hm i) (j + 1)) θ = _
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

/-- **Polar parts pair with the regular differentials as they like** on a smooth curve, if the poles
are many. -/
theorem surjective_polarMap (hC : C.nodes = 0) (hμ : 2 * g < 2 + ∑ i, μ i)
    (hz : ∀ i, RiemannSurface.order (z i) (C.mark i) = 1)
    (hm : ∀ i, RiemannSurface.MeromorphicAt (z i) (C.mark i)) :
    Surjective (polarMap μ hm) := by
  classical
  refine LinearMap.range_eq_top.1 (eq_top_iff.2 ?_)
  rw [← span_poleFunctional hC hμ hz hm, Submodule.span_le]
  rintro _ ⟨⟨i, j⟩, rfl⟩
  refine ⟨Pi.single i (Pi.single j 1), LinearMap.ext fun θ => ?_⟩
  rw [polarMap_apply, Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    simp [hj']
  · exact fun h => absurd (Finset.mem_univ j) h
  · intro i' _ hi'
    simp [hi']
  · exact fun h => absurd (Finset.mem_univ i) h

/-- The pairing of polynomials in inverse coordinates is given by their coefficients. -/
theorem polarPairing_eq_polarMap {Q : Fin n → Polynomial ℂ} (hQ : ∀ i, (Q i).natDegree ≤ μ i)
    (u : Fin n → ℂ) (hm : ∀ i, RiemannSurface.MeromorphicAt (z i) (C.mark i))
    (θ : regularOneForms C.node) :
    polarPairing C (fun i => polarPart (Q i) (u i) (z i)) θ =
      polarMap μ hm (fun i j => (Q i).coeff (j + 1) * u i ^ (j + 1 : ℕ)) θ := by
  rw [polarPairing_polarPart θ.2 hQ u hm, polarMap_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_range_succ', Fin.sum_univ_eq_sum_range (fun j => (Q i).coeff (j + 1) *
    u i ^ (j + 1 : ℕ) * poleFunctional (hm i) (j + 1) θ) (μ i)]
  have h0 : residueAt (fun e w => (z i (e.1.symm w) ^ 0)⁻¹ * θ.1 e w) (C.mark i) = 0 := by
    refine Eq.trans (congrArg (residue · _) (funext fun w => ?_))
      (residue_eq_zero_of_analyticAt (analyticAt_mark θ.2 i))
    simp
  rw [h0, mul_zero, add_zero]
  rfl

end GromovWitten
