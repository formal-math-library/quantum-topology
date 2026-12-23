import Canon.Lemmas.Links3.Cluster.CrossingList
import Canon.Published3.Cluster.PathProduct
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Path-ordered products of scattering diagrams

The coefficients of the path-ordered product along an admissible path are those of the product over
any list of its crossings to a sufficient order; the product along the path run backwards is the
inverse; and a scattering diagram is consistent exactly when the product depends only on the end
points.

## Main statements

* `Published3.Cluster.coeff_pathProduct`: the coefficients, from a list of crossings.
* `Published3.Cluster.isQuantumConsistent_iff_pathProduct`: consistency.
* `Published3.Cluster.crossingComp_pathProduct_reverse`: the path run backwards.
-/

open Set Finset

namespace Cluster.ScatteringDiagram

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]
variable {𝔇 : ScatteringDiagram B k} {γ : ℝ → ι → ℝ} {N N' : ℕ} {l : List (ℝ × Wall B k)}

open Classical in
/-- The crossings to a lower order are those of the walls that are non-trivial to this order. -/
theorem IsCrossingList.filter (hl : 𝔇.IsCrossingList γ N l) (h : N' ≤ N) :
    𝔇.IsCrossingList γ N' (l.filter fun x => x.2.NontrivialAt N') := by
  refine ⟨hl.1.filter _, hl.2.1.filter _, fun x => ?_⟩
  rw [List.mem_filter, hl.2.2 x, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h0, h1, hW, -, hs⟩, hN⟩
    exact ⟨h0, h1, hW, hN, hs⟩
  · rintro ⟨h0, h1, hW, hN, hs⟩
    obtain ⟨j, hj, hjN, hc⟩ := hN
    exact ⟨⟨h0, h1, hW, ⟨j, hj, hjN.trans h, hc⟩, hs⟩, j, hj, hjN, hc⟩

/-- The crossings of the path run backwards. -/
theorem IsCrossingList.reverse (hl : 𝔇.IsCrossingList γ N l) :
    𝔇.IsCrossingList (fun t => γ (1 - t)) N (l.reverse.map fun x => (1 - x.1, x.2)) := by
  have hinj : Function.Injective fun x : ℝ × Wall B k => (1 - x.1, x.2) := fun x y h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (by simpa using h1) h2
  refine ⟨(List.nodup_reverse.2 hl.1).map hinj, ?_, fun x => ?_⟩
  · exact List.pairwise_map.2 (List.pairwise_reverse.2 (hl.2.1.imp fun h => sub_le_sub_left h 1))
  · have hx : x = (fun x : ℝ × Wall B k => (1 - x.1, x.2)) (1 - x.1, x.2) :=
      Prod.ext (by simp) rfl
    rw [hx, List.mem_map_of_injective hinj, List.mem_reverse, hl.2.2]
    simp only [Set.mem_preimage, sub_sub_cancel]
    constructor <;> rintro ⟨h0, h1, h⟩ <;> exact ⟨by linarith, by linarith, h⟩

/-- The path run backwards is admissible. -/
theorem IsAdmissiblePath.reverse (hγ : 𝔇.IsAdmissiblePath γ) :
    𝔇.IsAdmissiblePath fun t => γ (1 - t) := by
  have hd : ∀ t, deriv (fun s => γ (1 - s)) t = -deriv γ (1 - t) := deriv_comp_const_sub γ 1
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨hγ.1.comp (contDiff_const.sub contDiff_id), fun t ht => ?_,
    fun t ht => hγ.2.2.1 _ (hI t ht), by simpa using hγ.2.2.2.2.1, by simpa using hγ.2.2.2.1,
    fun t ht W hW hs => ?_⟩
  · rw [hd, neg_ne_zero]
    exact hγ.2.1 _ (hI t ht)
  · have h := hγ.2.2.2.2.2 _ (hI t ht) W hW hs
    rw [hd]
    simpa [intPairing] using h

variable [DecidableEq ι]

open Classical in
/-- The walls that are trivial to an order do not change the product to this order. -/
theorem agreeTo_pathOrderedProduct_filter (q : kˣ) (γ : ℝ → ι → ℝ) (N : ℕ)
    (l : List (ℝ × Wall B k)) : AgreeTo N (pathOrderedProduct q γ l)
      (pathOrderedProduct q γ (l.filter fun x => x.2.NontrivialAt N)) := by
  induction l with
  | nil => exact AgreeTo.refl _ _
  | cons x l ih =>
    by_cases hx : x.2.NontrivialAt N
    · rw [List.filter_cons_of_pos (by simpa using hx)]
      exact AgreeTo.crossingComp ih (AgreeTo.refl _ _)
    · rw [List.filter_cons_of_neg (by simpa using hx), pathOrderedProduct_cons]
      refine (AgreeTo.crossingComp (AgreeTo.refl N _)
        (fun m ν hν => ?_ : AgreeTo N _ fun _ => 1)).trans ?_
      · exact x.2.coeff_crossing_of_not_nontrivialAt q _ m hx hν
      · rw [crossingComp_one_right]
        exact ih

end Cluster.ScatteringDiagram

namespace Published3.Cluster

open _root_.Cluster ScatteringDiagram

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι} {B : Matrix ι ex ℤ}
variable {k : Type*} [CommRing k] {𝔇 : ScatteringDiagram B k} {γ : ℝ → ι → ℝ}

/-- The coefficients of the path-ordered product along an admissible path are those of the product
over any list of the crossings to a sufficient order. -/
theorem coeff_pathProduct (hγ : 𝔇.IsAdmissiblePath γ) (q : kˣ) {N : ℕ} {l : List (ℝ × Wall B k)}
    (hl : 𝔇.IsCrossingList γ N l) {ν : ex →₀ ℕ} (hν : ν.degree ≤ N) (m : ι → ℤ) :
    MvPowerSeries.coeff ν (pathProduct 𝔇 q γ m) =
      MvPowerSeries.coeff ν (pathOrderedProduct q γ l m) := by
  classical
  obtain ⟨l₀, hl₀⟩ := hγ.exists_isCrossingList ν.degree
  obtain ⟨l₁, hl₁, h⟩ := Classical.epsilon_spec (p := fun c => ∃ l, 𝔇.IsCrossingList γ ν.degree l ∧
    MvPowerSeries.coeff ν (pathOrderedProduct q γ l m) = c) ⟨_, l₀, hl₀, rfl⟩
  refine Eq.trans (b := MvPowerSeries.coeff ν (pathOrderedProduct q γ l₁ m)) h.symm ?_
  rw [agreeTo_pathOrderedProduct_filter q γ ν.degree l m ν le_rfl]
  exact hγ.coeff_pathOrderedProduct_eq q hl₁ (hl.filter hν) m

/-- Along a path that crosses the walls at different times, the coefficients of the path-ordered
product are those of the product over the list of the crossings. -/
theorem coeff_pathProduct_of_pairwise_lt (q : kˣ) {ν : ex →₀ ℕ} {l : List (ℝ × Wall B k)}
    (hl : 𝔇.IsCrossingList γ ν.degree l) (h : l.Pairwise fun x y => x.1 < y.1) (m : ι → ℤ) :
    MvPowerSeries.coeff ν (pathProduct 𝔇 q γ m) =
      MvPowerSeries.coeff ν (pathOrderedProduct q γ l m) := by
  obtain ⟨l', hl', hc⟩ := Classical.epsilon_spec (p := fun c =>
    ∃ l, 𝔇.IsCrossingList γ ν.degree l ∧ MvPowerSeries.coeff ν (pathOrderedProduct q γ l m) = c)
    ⟨_, l, hl, rfl⟩
  rw [hl.eq_of_pairwise_lt h hl'] at hc
  exact hc.symm

/-- To each degree the path-ordered product along an admissible path agrees with the product over a
list of the crossings. -/
theorem agreeTo_pathProduct (hγ : 𝔇.IsAdmissiblePath γ) (q : kˣ) {N : ℕ}
    {l : List (ℝ × Wall B k)} (hl : 𝔇.IsCrossingList γ N l) :
    AgreeTo N (pathProduct 𝔇 q γ) (pathOrderedProduct q γ l) :=
  fun m _ hν => coeff_pathProduct hγ q hl hν m

/-- A scattering diagram is consistent exactly when the path-ordered product along an admissible
path depends only on its end points. -/
theorem isQuantumConsistent_iff_pathProduct (𝔇 : ScatteringDiagram B k) (q : kˣ) :
    𝔇.IsQuantumConsistent q ↔ ∀ γ γ' : ℝ → ι → ℝ, 𝔇.IsAdmissiblePath γ → 𝔇.IsAdmissiblePath γ' →
      γ 0 = γ' 0 → γ 1 = γ' 1 → pathProduct 𝔇 q γ = pathProduct 𝔇 q γ' := by
  constructor
  · intro h γ γ' hγ hγ' h0 h1
    funext m
    ext ν
    obtain ⟨l, hl⟩ := hγ.exists_isCrossingList ν.degree
    obtain ⟨l', hl'⟩ := hγ'.exists_isCrossingList ν.degree
    rw [coeff_pathProduct hγ q hl le_rfl, coeff_pathProduct hγ' q hl' le_rfl]
    exact h γ γ' hγ hγ' h0 h1 ν l l' hl hl' m
  · intro h γ γ' hγ hγ' h0 h1 ν l l' hl hl' m
    rw [← coeff_pathProduct hγ q hl le_rfl, ← coeff_pathProduct hγ' q hl' le_rfl,
      h γ γ' hγ hγ' h0 h1]

/-- The finite product over the crossings of the path run backwards is the inverse. -/
theorem crossingComp_pathOrderedProduct_reverse (q : kˣ) (γ : ℝ → ι → ℝ)
    (l : List (ℝ × Wall B k))
    (hl : ∀ x ∈ l, intPairing (wallNormal x.2.normal) (deriv γ x.1) ≠ 0) :
    crossingComp B (pathOrderedProduct q (fun t => γ (1 - t))
      (l.reverse.map fun x => (1 - x.1, x.2))) (pathOrderedProduct q γ l) = fun _ => 1 := by
  have happ : ∀ (γ' : ℝ → ι → ℝ) (l₁ l₂ : List (ℝ × Wall B k)),
      pathOrderedProduct q γ' (l₁ ++ l₂) =
        crossingComp B (pathOrderedProduct q γ' l₂) (pathOrderedProduct q γ' l₁) := by
    intro γ' l₁ l₂
    induction l₁ with
    | nil => rw [List.nil_append, pathOrderedProduct_nil, crossingComp_one_right]
    | cons x l₁ ih =>
      rw [List.cons_append, pathOrderedProduct_cons, ih, pathOrderedProduct_cons, crossingComp_assoc]
  induction l with
  | nil => exact crossingComp_one_left _
  | cons x l ih =>
    have hx := hl x List.mem_cons_self
    have hs : SignType.sign (intPairing (wallNormal x.2.normal)
        (deriv (fun t => γ (1 - t)) (1 - x.1))) =
          -SignType.sign (intPairing (wallNormal x.2.normal) (deriv γ x.1)) := by
      rw [deriv_comp_const_sub, sub_sub_cancel, ← Left.sign_neg]
      simp [intPairing]
    rw [List.reverse_cons, List.map_append, happ, List.map_singleton, pathOrderedProduct_cons,
      pathOrderedProduct_nil, crossingComp_one_left, pathOrderedProduct_cons, hs,
      ← crossingComp_assoc, crossingComp_assoc (pathOrderedProduct q _ _),
      ih fun y hy => hl y (List.mem_cons_of_mem x hy), crossingComp_one_left,
      x.2.crossingComp_crossing_neg q (sign_ne_zero.2 hx)]

/-- The path-ordered product along the path run backwards is the inverse. -/
theorem crossingComp_pathProduct_reverse (hγ : 𝔇.IsAdmissiblePath γ) (q : kˣ) :
    crossingComp B (pathProduct 𝔇 q fun t => γ (1 - t)) (pathProduct 𝔇 q γ) = fun _ => 1 := by
  funext m
  ext ν
  obtain ⟨l, hl⟩ := hγ.exists_isCrossingList ν.degree
  rw [AgreeTo.crossingComp (agreeTo_pathProduct hγ.reverse q hl.reverse)
    (agreeTo_pathProduct hγ q hl) m ν le_rfl, crossingComp_pathOrderedProduct_reverse q γ l]
  intro x hx
  obtain ⟨h0, h1, hW, -, hs⟩ := (hl.2.2 x).1 hx
  exact hγ.2.2.2.2.2 x.1 ⟨h0.le, h1.le⟩ x.2 hW hs

end Published3.Cluster
