/-
Values of bordisms from their matrices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Agree
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.ClassChains

/-!
# Values of bordisms from their matrices

The matrix of a bordism is evaluated on cycles for the classes at the incoming ends and cocycles for
the linear forms at the outgoing ones.  The matrix is taken for fixed orders of the ends.

## Main definitions

* `FurtherProofs.InstantonKnot.Entries.value`: the values of a matrix.
* `FurtherProofs.InstantonKnot.Numbers.value`: the values of a bordism.

## Main results

* `FurtherProofs.InstantonKnot.Numbers.value_isIsomorphism`: values of isomorphic bordisms.
* `FurtherProofs.InstantonKnot.Numbers.value_reindex`: values for other orders of the ends.
* `FurtherProofs.InstantonKnot.Numbers.value_mu`,
  `FurtherProofs.InstantonKnot.Numbers.value_muPoint`: surfaces and points may be moved.
-/

open Module Function Finset Matrix InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap)
open scoped Quaternion

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}

theorem Bordism.isIsomorphism_refl (X : Bordism N N') :
    X.IsIsomorphism X (.refl X.Space) fun _ => .refl ℝ ℍ[ℝ] where
  source_eq := rfl
  target_eq := rfl
  isPositive := (MetricBundle.AgreesAlong.refl X.bundle.toMetricBundle).isPositive
  map_mul _ _ _ := rfl
  isCovered := (MetricBundle.AgreesAlong.refl X.bundle.toMetricBundle).isCovered
  exists_incoming _ := ⟨0, fun _ _ => ⟨rfl, rfl⟩⟩
  exists_outgoing _ := ⟨0, fun _ _ => ⟨rfl, rfl⟩⟩

namespace Bordism.IsCircleFunction

variable {X : Bordism N N'} {θ : X.Space → ℂ} {f : ∀ i, (N i).Space → ℂ}
  {g : ∀ k, (N' k).Space → ℂ} (h : X.IsCircleFunction θ f g)

include h

theorem isCircleMap_incoming (i : ι) : IsCircleMap (f i) := by
  have h1 := h.contMDiff.comp_contMDiffOn (X.agreesAlong_incoming i).isPositive.contMDiffOn
  rw [show f i = fun y => θ (X.incoming i (-2, y)) from
    funext fun y => (h.incoming i (-2, y) (by norm_num)).symm]
  exact ⟨h1.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun y => by
    simp [X.source_incoming], fun y => h.norm_eq_one _⟩

theorem isCircleMap_outgoing (k : κ) : IsCircleMap (g k) := by
  have h1 := h.contMDiff.comp_contMDiffOn (X.agreesAlong_outgoing k).isPositive.contMDiffOn
  rw [show g k = fun y => θ (X.outgoing k (2, y)) from
    funext fun y => (h.outgoing k (2, y) (by norm_num)).symm]
  exact ⟨h1.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun y => by
    simp [X.source_outgoing], fun y => h.norm_eq_one _⟩

end Bordism.IsCircleFunction

/-- A fixed order of a finite set. -/
def finiteOrder (ι : Type*) [Finite ι] (i : ι) : ℕ := Finite.equivFin ι i

theorem finiteOrder_injective (ι : Type*) [Finite ι] : Injective (finiteOrder ι) :=
  Fin.val_injective.comp (Finite.equivFin ι).injective

namespace Entries

variable (ρ : ∀ N : FloerSlice, N.Retraction) [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ]

/-- The values of a matrix at classes and linear forms. -/
def value (c : Entries N N') : MultilinearMap ℂ (fun i => (N i).homology)
    (MultilinearMap ℂ (fun k => Dual ℂ (N' k).homology) ℂ) :=
  ((MultilinearMap.compLinearMapₗ fun k => (ρ (N' k)).cochain).compMultilinearMap
    (evaluation c)).compLinearMap fun i => (ρ (N i)).chain

theorem value_apply (c : Entries N N') (x ξ) : c.value ρ x ξ =
    evaluation c (fun i => (ρ (N i)).chain (x i)) fun k => (ρ (N' k)).cochain (ξ k) := rfl

/-- A factor which depends on the degrees is a constant for classes with degrees. -/
theorem value_degree (σ : (ι → ZMod 2) → (κ → ZMod 2) → ℂ) (c : Entries N N') {x ξ p q}
    (hx : FloerSlice.HasDegree x p) (hξ : FloerSlice.HasDualDegree ξ q) :
    Entries.value ρ (fun x y => σ (degrees x) (degrees y) * c x y) x ξ = σ p q * c.value ρ x ξ :=
  evaluation_degree σ c (fun i => (ρ (N i)).isInDegree_chain (hx i))
    fun k => (ρ (N' k)).isInDegree_cochain (hξ k)

end Entries

namespace Numbers

variable (D : Numbers) (ρ : ∀ N : FloerSlice, N.Retraction)

include D in
theorem parity_eq_of_transpose {N : FloerSlice} {s t : N.Generator}
    (h : N.differentialᵀ s t ≠ 0) : N.parity t = N.parity s + 1 := by
  have h1 : ∀ u v : ZMod 2, u = v + 1 → v = u + 1 := by decide
  exact h1 _ _ (D.parity_of_differential_ne_zero h)

section Fintype

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {r : ι → ℕ} {r' : κ → ℕ}
  {c c' : Entries N N'} {X X' : Bordism N N'}

include D in
theorem evaluation_eq_zero (h : c.IsNullHomotopic r r') {a : ∀ i, (N i).Generator → ℂ}
    {φ : ∀ k, (N' k).Generator → ℂ} (ha : ∀ i, a i ᵥ* (N i).differential = 0)
    (hφ : ∀ k, φ k ᵥ* (N' k).differentialᵀ = 0) : evaluation c a φ = 0 := by
  obtain ⟨h, σ, σ', hc⟩ := h
  exact evaluation_eq_zero_of_forall_eq (r := r) (r' := r') (d := fun i => (N i).parity)
    (d' := fun k => (N' k).parity) (fun i s t => D.parity_of_differential_ne_zero)
    (fun k s t => D.parity_eq_of_transpose) h σ σ' hc ha hφ

include D in
theorem value_eq_zero (h : c.IsNullHomotopic r r') (x ξ) : c.value ρ x ξ = 0 :=
  D.evaluation_eq_zero h (fun i => (ρ (N i)).chain_vecMul (x i))
    fun k => (ρ (N' k)).cochain_vecMul (ξ k)

include D in
/-- A matrix which is homotopic to a multiple of another one has the same multiples as values. -/
theorem value_eq_mul {a : ℂ} (h : Entries.IsNullHomotopic r r' (c' - a • c)) (x ξ) :
    c'.value ρ x ξ = a * c.value ρ x ξ := by
  have h1 := D.value_eq_zero ρ h x ξ
  rw [Entries.value_apply] at h1 ⊢
  rw [Entries.value_apply, ← evaluation_mul, ← zero_add (evaluation (fun x y => a * c x y) _ _),
    ← h1, ← evaluation_add]
  simp

/-- Matrices of isomorphic bordisms for the same orders have the same values up to a factor. -/
theorem exists_value_eq_mul {j U} (h : X.IsIsomorphism X' j U) (hc : D.IsMatrix X r r' c)
    (hc' : D.IsMatrix X' r r' c') : ∃ a : ℂ, a ≠ 0 ∧ ∀ x ξ, c'.value ρ x ξ = a * c.value ρ x ξ :=
  (D.isNullHomotopic_sub h hc hc').imp fun _ h => ⟨h.1, D.value_eq_mul ρ h.2⟩

theorem isChainMap (hc : D.IsMatrix X r r' c) :
    IsChainMap r r' (fun i => (N i).parity) (fun k => (N' k).parity)
      (fun i => (N i).differential) (fun k => (N' k).differentialᵀ) c :=
  D.differentialRight_eq hc

end Fintype

/-- The values of a bordism come from a matrix for the fixed orders. -/
theorem exists_value (X : Bordism N N') : ∃ v : MultilinearMap ℂ (fun i => (N i).homology)
    (MultilinearMap ℂ (fun k => Dual ℂ (N' k).homology) ℂ),
    ∀ [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ], ∃ c : Entries N N',
      D.IsMatrix X (finiteOrder ι) (finiteOrder κ) c ∧ v = c.value ρ := by
  classical
  by_cases h : Finite ι ∧ Finite κ
  · obtain ⟨h1, h2⟩ := h
    obtain ⟨c, hc⟩ := D.exists_isMatrix X (finiteOrder_injective ι) (finiteOrder_injective κ)
    let := Fintype.ofFinite ι
    let := Fintype.ofFinite κ
    exact ⟨c.value ρ, fun {_ _ _ _} => ⟨c, hc, by congr!⟩⟩
  · exact ⟨0, fun {_ _ _ _} => absurd ⟨inferInstance, inferInstance⟩ h⟩

/-- The values of a bordism. -/
def value (X : Bordism N N') : MultilinearMap ℂ (fun i => (N i).homology)
    (MultilinearMap ℂ (fun k => Dual ℂ (N' k).homology) ℂ) :=
  (D.exists_value ρ X).choose

section Laws

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem exists_value_eq (X : Bordism N N') : ∃ c : Entries N N',
    D.IsMatrix X (finiteOrder ι) (finiteOrder κ) c ∧ ∀ x ξ, D.value ρ X x ξ =
      evaluation c (fun i => (ρ (N i)).chain (x i)) fun k => (ρ (N' k)).cochain (ξ k) := by
  obtain ⟨c, hc, h⟩ := (D.exists_value ρ X).choose_spec
  exact ⟨c, hc, fun x ξ => congrArg (fun v => v x ξ) h⟩

/-- The values of a bordism for another order of the ends. -/
theorem exists_order_value (X : Bordism N N') {r r'} (hr : Injective r) (hr' : Injective r') :
    ∃ (c : Entries N N') (σ : (ι → ZMod 2) → (κ → ZMod 2) → ℂ), D.IsMatrix X r r' c ∧
      (∀ p q, σ p q ≠ 0) ∧ ∀ {x ξ p q}, FloerSlice.HasDegree x p → FloerSlice.HasDualDegree ξ q →
        c.value ρ x ξ = σ p q * D.value ρ X x ξ := by
  obtain ⟨c, hc, h⟩ := D.exists_value_eq ρ X
  obtain ⟨σ, hσ, h1⟩ := D.exists_order hc hr hr'
  exact ⟨_, σ, h1, hσ, fun hx hξ => (Entries.value_degree ρ σ c hx hξ).trans
    (congrArg _ (h _ _).symm)⟩

end Laws

include D in
/-- The values of a matrix which is homotopic to a multiple of the unit matrix. -/
theorem value_eq_mul_apply {N : FloerSlice} {c : Entries (fun _ : Unit => N) fun _ : Unit => N}
    {r r'} {a : ℂ} (h : Entries.IsNullHomotopic r r' fun x y =>
      c x y - a * (1 : Matrix N.Generator N.Generator ℂ) (x ()) (y ())) (x ξ) :
    c.value ρ x ξ = a * ξ () (x ()) := by
  refine (D.value_eq_mul ρ (c := fun x y => (1 : Matrix _ _ ℂ) (x ()) (y ())) h x ξ).trans ?_
  rw [Entries.value_apply, evaluation_apply, ← (ρ N).sum_cochain_mul_chain,
    ← (Equiv.funUnique Unit _).symm.sum_comp]
  refine congrArg (a * ·) (sum_congr rfl fun s _ => ?_)
  rw [← (Equiv.funUnique Unit _).symm.sum_comp]
  simp [one_apply]

theorem value_cylinder {N : FloerSlice} {X : Bordism (fun _ : Unit => N) fun _ : Unit => N}
    (h : X.IsCylinder) : ∃ c : ℂ, c ≠ 0 ∧ ∀ x ξ, D.value ρ X x ξ = c * ξ () (x ()) := by
  obtain ⟨c, hc, hv⟩ := D.exists_value_eq ρ X
  obtain ⟨a, ha, h1⟩ := D.isNullHomotopic_of_isCylinder h hc
  exact ⟨a, ha, fun x ξ => (hv x ξ).trans (D.value_eq_mul_apply ρ h1 x ξ)⟩

theorem value_isIsomorphism [Finite ι] [Finite κ] {X X' : Bordism N N'} {j U}
    (h : X.IsIsomorphism X' j U) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x ξ, D.value ρ X' x ξ = c * D.value ρ X x ξ := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  obtain ⟨c, hc, hv⟩ := D.exists_value_eq ρ X
  obtain ⟨c', hc', hv'⟩ := D.exists_value_eq ρ X'
  simp only [hv, hv']
  exact D.exists_value_eq_mul ρ h hc hc'

theorem value_reindex [Finite ι] [Finite κ] {ι' κ' : Type} (X : Bordism N N') (e : ι' ≃ ι)
    (e' : κ' ≃ κ) : ∃ σ : (ι → ZMod 2) → (κ → ZMod 2) → ℂ, (∀ p q, σ p q ≠ 0) ∧ ∀ x ξ p q,
      FloerSlice.HasDegree x p → FloerSlice.HasDualDegree ξ q →
        D.value ρ (X.reindex e e') (fun i => x (e i)) (fun k => ξ (e' k)) =
          σ p q * D.value ρ X x ξ := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  let := Fintype.ofEquiv _ e.symm
  let := Fintype.ofEquiv _ e'.symm
  obtain ⟨c, hc, hv⟩ := D.exists_value_eq ρ X
  obtain ⟨c', σ, h1, hσ, hv'⟩ := D.exists_order_value ρ (X.reindex e e')
    ((finiteOrder_injective ι).comp e.injective) ((finiteOrder_injective κ).comp e'.injective)
  obtain ⟨a, ha, h2⟩ := D.exists_value_eq_mul ρ X.isIsomorphism_refl hc (D.isMatrix_reindex h1)
  refine ⟨fun p q => (σ (fun i => p (e i)) fun k => q (e' k))⁻¹ * a,
    fun p q => mul_ne_zero (inv_ne_zero (hσ _ _)) ha, fun x ξ p q hx hξ => ?_⟩
  have h3 := h2 x ξ
  have h4 := hv' (fun i => hx (e i)) fun k => hξ (e' k)
  have h5 := evaluation_reindex e e' c' (fun i => (ρ (N i)).chain (x i))
    fun k => (ρ (N' k)).cochain (ξ k)
  rw [Entries.value_apply, Entries.value_apply, h5, ← hv] at h3
  rw [Entries.value_apply] at h4
  rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ (hσ _ _), ← h4, ← h3]

omit D in
/-- The values of a matrix with a degree have this degree. -/
theorem sum_eq_of_value_ne_zero [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {c : Entries N N'} {s : ZMod 2}
    (hs : ∀ u v, c u v ≠ 0 → ∑ k, degrees v k = ∑ i, degrees u i + s) {x ξ p q}
    (hx : FloerSlice.HasDegree x p) (hξ : FloerSlice.HasDualDegree ξ q)
    (h : c.value ρ x ξ ≠ 0) : ∑ k, q k = ∑ i, p i + s := by
  rw [Entries.value_apply, evaluation_apply] at h
  obtain ⟨u, -, hu⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨v, -, huv⟩ := exists_ne_zero_of_sum_ne_zero hu
  have h1 := prod_ne_zero_iff.1 (right_ne_zero_of_mul huv)
  have h2 := prod_ne_zero_iff.1 (right_ne_zero_of_mul (left_ne_zero_of_mul huv))
  have h3 := hs u v (left_ne_zero_of_mul (left_ne_zero_of_mul huv))
  simpa only [degrees, fun i => (ρ (N i)).isInDegree_chain (hx i) _ (h2 i (mem_univ i)),
    fun k => (ρ (N' k)).isInDegree_cochain (hξ k) _ (h1 k (mem_univ k))] using h3

theorem exists_degree_value [Fintype ι] [Fintype κ] (X : Bordism N N') : ∃ s : ZMod 2,
    ∀ x ξ p q, FloerSlice.HasDegree x p → FloerSlice.HasDualDegree ξ q → D.value ρ X x ξ ≠ 0 →
      ∑ k, q k = ∑ i, p i + s := by
  classical
  obtain ⟨c, hc, hv⟩ := D.exists_value_eq ρ X
  obtain ⟨s, hs⟩ := D.exists_degree hc
  exact ⟨s, fun x ξ p q hx hξ h => sum_eq_of_value_ne_zero ρ hs hx hξ (hv x ξ ▸ h)⟩

theorem degree_value_eq [Fintype ι] [Fintype κ] {X : Bordism N N'} {s : ZMod 2} (hX : X.HasShift s)
    {x ξ p q} (hx : FloerSlice.HasDegree x p) (hξ : FloerSlice.HasDualDegree ξ q)
    (h : D.value ρ X x ξ ≠ 0) : ∑ k, q k = ∑ i, p i + s := by
  classical
  obtain ⟨c, hc, hv⟩ := D.exists_value_eq ρ X
  exact sum_eq_of_value_ne_zero ρ (D.degree_eq hc hX) hx hξ (hv x ξ ▸ h)

section Operator

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {X : Bordism N N'} {r r'}
  {c : Entries N N'} (hc : D.IsMatrix X r r' c) (x : ∀ i, (N i).homology)
  (ξ : ∀ k, Dual ℂ (N' k).homology)

include hc

/-- Operators on the homology of an incoming end. -/
theorem evaluation_update_chain {i : ι} {T : ((N i).Generator →₀ ℂ) →ₗ[ℂ] (N i).Generator →₀ ℂ}
    (hT : Commute (N i).differential ((N i).matrix T)) :
    evaluation c (fun j => (ρ (N j)).chain
        (update x i ((N i).orientation.inducedMap T (x i)) j)) (fun k => (ρ (N' k)).cochain (ξ k)) =
      evaluation (fun x y => ∑ s, (N i).matrix T (x i) s * c (update x i s) y)
        (fun j => (ρ (N j)).chain (x j)) fun k => (ρ (N' k)).cochain (ξ k) := by
  obtain ⟨b, hb⟩ := (ρ (N i)).exists_chain_inducedMap hT (x i)
  rw [evaluation_factor]
  simp only [apply_update fun j => (ρ (N j)).chain]
  rw [hb, MultilinearMap.map_update_add, _root_.add_apply, add_eq_left]
  exact (D.isChainMap hc).evaluation_eq_zero (fun i s t => D.parity_of_differential_ne_zero)
    (fun k s t => D.parity_eq_of_transpose) b (fun j _ => (ρ (N j)).chain_vecMul (x j))
    fun k => (ρ (N' k)).cochain_vecMul (ξ k)

/-- Operators on the homology of an outgoing end. -/
theorem evaluation_update_cochain {k : κ}
    {T : ((N' k).Generator →₀ ℂ) →ₗ[ℂ] (N' k).Generator →₀ ℂ}
    (hT : Commute (N' k).differential ((N' k).matrix T)) :
    evaluation c (fun i => (ρ (N i)).chain (x i)) (fun l => (ρ (N' l)).cochain
        (update ξ k (ξ k ∘ₗ (N' k).orientation.inducedMap T) l)) =
      evaluation (fun x y => ∑ s, (N' k).matrix T s (y k) * c x (update y k s))
        (fun i => (ρ (N i)).chain (x i)) fun k => (ρ (N' k)).cochain (ξ k) := by
  obtain ⟨b, hb⟩ := (ρ (N' k)).exists_cochain_inducedMap hT (ξ k)
  rw [← evaluation_swap, ← evaluation_swap (fun x y => ∑ s, _)]
  refine Eq.trans ?_ (evaluation_factor (fun y x => c x y) _ _ k ((N' k).matrix T)ᵀ).symm
  simp only [apply_update fun j => (ρ (N' j)).cochain]
  rw [hb, MultilinearMap.map_update_add, _root_.add_apply, add_eq_left]
  exact (D.isChainMap hc).swap.evaluation_eq_zero (fun k s t => D.parity_eq_of_transpose)
    (fun i s t => D.parity_of_differential_ne_zero) b
    (fun j _ => (ρ (N' j)).cochain_vecMul (ξ j)) fun i => (ρ (N i)).chain_vecMul (x i)

end Operator

theorem value_mu [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {X : Bordism N N'}
    {θ f g} (h : X.IsCircleFunction θ f g) (x ξ) :
    ∑ i, D.value ρ X (update x i ((N i).orientation.muOfMap (f i) (x i))) ξ =
      ∑ k, D.value ρ X x (update ξ k (ξ k ∘ₗ (N' k).orientation.muOfMap (g k))) := by
  obtain ⟨c, hc, hv⟩ := D.exists_value_eq ρ X
  simp only [hv]
  have h1 := D.value_eq_zero ρ (D.isNullHomotopic_surfaceMatrix hc h) x ξ
  simp only [Entries.value_apply, factorSum, evaluation_sub, evaluation_sum, sub_eq_zero,
    transpose_apply] at h1
  refine (sum_congr rfl fun i _ => ?_).trans (h1.trans (sum_congr rfl fun k _ => ?_))
  · exact (D.evaluation_update_chain ρ hc x ξ
      (D.commute_surfaceMatrix (h.isCircleMap_incoming i))).trans (evaluation_sum _ _ _ _)
  · exact ((D.evaluation_update_cochain ρ hc x ξ
      (D.commute_surfaceMatrix (h.isCircleMap_outgoing k))).trans (evaluation_sum _ _ _ _)).symm

/-- The values of a matrix, if a point is moved from one end of a component to another. -/
theorem value_muPoint_of_isMatrix [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {X : Bordism N N'} {r r'} {c : Entries N N'} (hc : D.IsMatrix X r r' c) (x ξ) :
    let a : ι ⊕ κ → ℂ := Sum.elim
      (fun i => c.value ρ (update x i ((N i).orientation.muPoint (x i))) ξ)
      fun k => c.value ρ x (update ξ k (ξ k ∘ₗ (N' k).orientation.muPoint))
    ∀ e e', ∀ y ∈ X.target e, ∀ y' ∈ X.target e', y' ∈ connectedComponent y → a e = a e' := by
  intro a e e' y hy y' hy' hyy'
  let A : ι ⊕ κ → Entries N N' := Sum.elim
    (fun i x y => ∑ s, (N i).pointMatrix (x i) s * c (update x i s) y)
    fun k x y => ∑ s, (N' k).pointMatrix s (y k) * c x (update y k s)
  have h1 : ∀ e, a e = (A e).value ρ x ξ
    | .inl i => D.evaluation_update_chain ρ hc x ξ (D.commute_pointMatrix (N i))
    | .inr k => D.evaluation_update_cochain ρ hc x ξ (D.commute_pointMatrix (N' k))
  have h2 := D.value_eq_zero ρ (D.isNullHomotopic_pointMatrix hc e e' y hy y' hy' hyy') x ξ
  rw [h1, h1, ← sub_eq_zero, ← h2]
  exact (evaluation_sub _ _ _ _).symm

theorem value_muPoint [Finite ι] [Finite κ] [DecidableEq ι] [DecidableEq κ] {X : Bordism N N'}
    (x ξ) :
    let a : ι ⊕ κ → ℂ := Sum.elim
      (fun i => D.value ρ X (update x i ((N i).orientation.muPoint (x i))) ξ)
      fun k => D.value ρ X x (update ξ k (ξ k ∘ₗ (N' k).orientation.muPoint))
    ∀ e e', ∀ y ∈ X.target e, ∀ y' ∈ X.target e', y' ∈ connectedComponent y → a e = a e' := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  obtain ⟨c, hc, hv⟩ := D.exists_value_eq ρ X
  have hv' (x ξ) : D.value ρ X x ξ = c.value ρ x ξ := hv x ξ
  simp only [hv']
  exact D.value_muPoint_of_isMatrix ρ hc x ξ

end Numbers

end FurtherProofs.InstantonKnot
