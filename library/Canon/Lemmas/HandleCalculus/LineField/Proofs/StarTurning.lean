/-
The turning round a singular vertex.
-/
import Canon.Lemmas.HandleCalculus.LineField.AnnulusPower
import Canon.Lemmas.HandleCalculus.LineField.Proofs.TriangleSums

/-!
# The turning round a vertex

Round an interior vertex whose triangles lie in one chart, with the coordinate affine on each of
them, a function that is the `m`th power of the coordinate about the vertex times an exponential
turns `m` times along the rim, each rim side counted with the sign of its triangle.

## Main definitions and results

* `HandleCalculus.LineField.rimSum`: a quantity summed over the rim side of a triangle at a vertex.
* `HandleCalculus.LineField.sum_star_eq_zero`: what is read from the spokes cancels.
* `HandleCalculus.LineField.sum_star_turn`: the turning along the rim.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex
open Complex (segTurn triangleDet)
open scoped Real

namespace HandleCalculus.LineField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {k : ℕ}
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E}
  {C K : SimplicialComplex ℝ (Fin k → ℝ)} {f : (Fin k → ℝ) → E}
  {g : (Fin 4 → ℝ) → E} {κ : Fin 3} {O : Set E} {N : Set (Fin k → ℝ)} {x : Fin k → ℝ}
  {T : Finset (Finset (Fin k → ℝ))}

/-- The mean over the two directions of the side opposite `x`. -/
def rimSum {V : Type*} [DecidableEq V] (x : V) (h : V → V → ℝ) (t : Finset V) : ℝ :=
  (1 / 2 : ℝ) * ∑ v ∈ t.erase x, ∑ w ∈ (t.erase x).erase v, h v w

/-- The mean for a listed triangle. -/
theorem rimSum_triangle {V : Type*} [DecidableEq V] {v w x : V} (h1 : v ≠ w) (h2 : w ≠ x)
    (h3 : x ≠ v) (h : V → V → ℝ) :
    rimSum x h {v, w, x} = (1 / 2 : ℝ) * (h v w + h w v) := by
  have e : ({v, w, x} : Finset V).erase x = {v, w} := by
    ext z
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hz, rfl | rfl | rfl⟩ <;> simp_all
    · rintro (rfl | rfl)
      · exact ⟨h3.symm, Or.inl rfl⟩
      · exact ⟨h2, Or.inr (Or.inl rfl)⟩
  have e1 : ({v, w} : Finset V).erase v = {w} := by
    ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hz, rfl | rfl⟩ <;> [exact absurd rfl hz; rfl]
    · rintro rfl; exact ⟨h1.symm, Or.inr rfl⟩
  have e2 : ({v, w} : Finset V).erase w = {v} := by
    ext z; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hz, rfl | rfl⟩ <;> [rfl; exact absurd rfl hz]
    · rintro rfl; exact ⟨h1, Or.inl rfl⟩
  rw [rimSum, e, Finset.sum_pair h1, e1, e2, Finset.sum_singleton, Finset.sum_singleton]

/-- The sum of the three sides of a listed triangle, read about its vertex `x`. -/
theorem exists_rim {V : Type*} [DecidableEq V] {t : Finset V} (ht : t.card = 3) {x : V}
    (hx : x ∈ t) : ∃ v w, v ≠ w ∧ w ≠ x ∧ x ≠ v ∧ t = {v, w, x} := by
  obtain ⟨v, w, hvw, he⟩ := Finset.card_eq_two.1
    (by rw [Finset.card_erase_of_mem hx, ht] : (t.erase x).card = 2)
  have hv : v ∈ t.erase x := he ▸ Finset.mem_insert_self v _
  have hw : w ∈ t.erase x := he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
  refine ⟨v, w, hvw, Finset.ne_of_mem_erase hw, (Finset.ne_of_mem_erase hv).symm, ?_⟩
  rw [← Finset.insert_erase hx, he]
  ext z; simp; tauto

/-- The triangles of a star in one chart with the coordinate affine on each. -/
structure IsStarChart (K : SimplicialComplex ℝ (Fin k → ℝ)) (f : (Fin k → ℝ) → E)
    (g : (Fin 4 → ℝ) → E) (N : Set (Fin k → ℝ)) (x : Fin k → ℝ)
    (T : Finset (Finset (Fin k → ℝ))) : Prop where
  mem_iff : ∀ t, t ∈ T ↔ t ∈ K.faces ∧ t.card = 3 ∧ x ∈ t
  spoke : ∀ v w, ({v, w, x} : Finset (Fin k → ℝ)) ∈ T → v ≠ w → w ≠ x → x ≠ v →
    (T.filter fun t => v ∈ t).card = 2
  chart : ∀ t ∈ T, convexHull ℝ (t : Set (Fin k → ℝ)) ⊆ N ∧
    ∃ a : (Fin k → ℝ) →ᴬ[ℝ] ℂ, EqOn (sheetParam g f) a (convexHull ℝ (t : Set (Fin k → ℝ)))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] in
/-- A triangle of a star as listed. -/
theorem IsStarChart.spec (hT : IsStarChart K f g N x T) {v w y : Fin k → ℝ}
    (ht : ({v, w, y} : Finset (Fin k → ℝ)) ∈ T) :
    ({v, w, y} : Finset (Fin k → ℝ)) ∈ K.faces ∧ convexHull ℝ {v, w, y} ⊆ N ∧
      ∃ a : (Fin k → ℝ) →ᴬ[ℝ] ℂ, EqOn (sheetParam g f) a (convexHull ℝ {v, w, y}) := by
  obtain ⟨h1, a, ha⟩ := hT.chart _ ht
  exact ⟨((hT.mem_iff _).1 ht).1, by simpa using h1, a, by simpa using ha⟩

/-- **The spokes cancel.**  A quantity on the spokes that changes sign with the direction, with
the sign of the triangle, sums to zero. -/
theorem IsStarChart.sum_star_eq_zero (hT : IsStarChart K f g N x T)
    (hc : IsSheetChart ω X C f g κ O N) {D : (Fin k → ℝ) → (Fin k → ℝ) → ℝ}
    (hD : ∀ v w, ({v, w, x} : Finset (Fin k → ℝ)) ∈ T → v ≠ w → w ≠ x → x ≠ v →
      D x v = -D v x) :
    ∑ t ∈ T, rimSum x (fun v w => Real.sign (paramDet g f v w x) * (D w x + D x v)) t = 0 := by
  classical
  have hswap : ∀ v w y, paramDet g f w v y = -paramDet g f v w y := fun v w y =>
    Complex.triangleDet_swap _ _ _
  have hrot : ∀ v w y, paramDet g f w y v = paramDet g f v w y := fun v w y =>
    Complex.triangleDet_rotate _ _ _
  let Φ : (Fin k → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) → ℝ := fun v w y =>
    if v = x then Real.sign (paramDet g f v w y) * D x w
    else if w = x then Real.sign (paramDet g f w v y) * D x v else 0
  have hsym : ∀ v w y, Φ v w y = Φ w v y := fun v w y => by
    by_cases hv : v = x <;> by_cases hw : w = x
    · subst hv hw; rfl
    · simp [Φ, hv, hw]
    · simp [Φ, hv, hw]
    · simp [Φ, hv, hw]
  have hlist : ∀ v w, ({v, w, x} : Finset (Fin k → ℝ)) ∈ T → v ≠ w → w ≠ x → x ≠ v →
      Φ v w x + Φ w x v + Φ x v w =
        rimSum x (fun v w => Real.sign (paramDet g f v w x) * (D w x + D x v)) {v, w, x} := by
    intro v w ht h1 h2 h3
    have ht' : ({w, v, x} : Finset (Fin k → ℝ)) ∈ T := by
      rwa [show ({w, v, x} : Finset (Fin k → ℝ)) = {v, w, x} by ext z; simp; tauto]
    have hxw := hD w v ht' h1.symm h3.symm h2.symm
    have hxv := hD v w ht h1 h2 h3
    have e2 : paramDet g f x w v = -paramDet g f v w x := by
      rw [hswap w x v, hrot v w x]
    have e3 : paramDet g f x v w = paramDet g f v w x := by rw [← hrot x v w]
    have n : ∀ d : ℝ, Real.sign (-d) = -Real.sign d := fun d => Real.sign_neg
    rw [rimSum_triangle h1 h2 h3]
    simp only [Φ, if_neg (Ne.symm h3), if_neg h2, if_pos, zero_add, e2, e3, hswap v w x, n, hxw,
      hxv]
    ring
  refine sum_triangles_eq_zero (T := T) (fun t ht => ((hT.mem_iff t).1 ht).2.1) (Φ := Φ)
    hsym ?_ ?_
  · intro v w y ht h1 h2 h3
    have hx := ((hT.mem_iff _).1 ht).2.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · rw [show ({x, w, y} : Finset (Fin k → ℝ)) = {w, y, x} by ext z; simp; tauto] at ht ⊢
      rw [← hlist w y ht h2 h3 h1]
      ring
    · rw [show ({v, x, y} : Finset (Fin k → ℝ)) = {y, v, x} by ext z; simp; tauto] at ht ⊢
      rw [← hlist y v ht h3 h1 h2]
      ring
    · exact (hlist v w ht h1 h2 h3).symm
  · intro v w y ht h1 h2 h3
    have hx := ((hT.mem_iff _).1 ht).2.2
    by_cases hvw : v = x ∨ w = x
    · -- a spoke
      refine Or.inr ?_
      obtain ⟨u, hu, hux, hfil⟩ : ∃ u, ({u, x} : Finset (Fin k → ℝ)) = {v, w} ∧ u ≠ x ∧
          (T.filter fun t => v ∈ t ∧ w ∈ t) = T.filter fun t => u ∈ t := by
        rcases hvw with e | e <;> subst e
        · refine ⟨w, Finset.pair_comm _ _, h1.symm, Finset.filter_congr fun t ht => ?_⟩
          exact ⟨And.right, fun h => ⟨((hT.mem_iff t).1 ht).2.2, h⟩⟩
        · refine ⟨v, rfl, h1, Finset.filter_congr fun t ht => ?_⟩
          exact ⟨And.left, fun h => ⟨h, ((hT.mem_iff t).1 ht).2.2⟩⟩
      have ht3 : ({v, w, y} : Finset (Fin k → ℝ)) = {u, y, x} := by
        rw [show ({u, y, x} : Finset (Fin k → ℝ)) = insert y {u, x} by ext z; simp; tauto, hu]
        ext z; simp; tauto
      have hxy : x ≠ y := fun e => by
        subst e
        rcases hvw with e | e
        · exact h3 e.symm
        · exact h2 e
      have huy : u ≠ y := fun e => by
        have hu' : u ∈ ({v, w} : Finset (Fin k → ℝ)) := hu ▸ Finset.mem_insert_self u _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
        rcases hu' with e' | e'
        · exact h3 (e.symm.trans e')
        · exact h2 (e'.symm.trans e)
      have hcard := hT.spoke u y (ht3 ▸ ht) huy hxy.symm hux.symm
      have hmem : ({v, w, y} : Finset (Fin k → ℝ)) ∈ T.filter fun t => u ∈ t :=
        Finset.mem_filter.2 ⟨ht, ht3 ▸ Finset.mem_insert_self u _⟩
      obtain ⟨t', he⟩ := Finset.card_eq_one.1 (by
        rw [Finset.card_erase_of_mem hmem, hcard] :
          ((T.filter fun t => u ∈ t).erase {v, w, y}).card = 1)
      have ht' : t' ∈ (T.filter fun t => u ∈ t).erase {v, w, y} :=
        he ▸ Finset.mem_singleton_self t'
      obtain ⟨hne, ht'T, hut'⟩ : t' ≠ {v, w, y} ∧ t' ∈ T ∧ u ∈ t' := by
        simpa [Finset.mem_erase, Finset.mem_filter] using ht'
      obtain ⟨hf', hc3, hxt'⟩ := (hT.mem_iff t').1 ht'T
      obtain ⟨y', hy'⟩ := Finset.card_eq_one.1 (by
        rw [Finset.card_sdiff_of_subset (by
          rw [← hu]; simp [Finset.insert_subset_iff, hut', hxt']), hc3,
          Finset.card_pair h1] : (t' \ {v, w}).card = 1)
      have hy'm : y' ∈ t' \ {v, w} := hy' ▸ Finset.mem_singleton_self y'
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hy'm
      have ht'e : t' = {v, w, y'} := by
        rw [← Finset.union_sdiff_of_subset (s := {v, w}) (t := t') (by
          rw [← hu]; simp [Finset.insert_subset_iff, hut', hxt']), hy']
        ext z; simp
      subst ht'e
      have hyy : y' ≠ y := fun e => hne (by rw [e])
      refine ⟨y', hyy, hy'm.2.1, hy'm.2.2, ?_, ?_⟩
      · rw [hfil, ← Finset.insert_erase hmem, he]
      · obtain ⟨hf, hsub, a, ha⟩ := hT.spec ht
        obtain ⟨-, hsub', a', ha'⟩ := hT.spec ht'T
        have hneg := paramDet_mul_neg hc hf hf' h1 h2 h3 (Ne.symm hy'm.2.2) hy'm.2.1 hyy.symm
          hsub hsub' ha ha'
        have hs : Real.sign (paramDet g f v w y) + Real.sign (paramDet g f v w y') = 0 := by
          rcases mul_neg_iff.1 hneg with ⟨p, q⟩ | ⟨p, q⟩ <;>
            simp [Real.sign_of_pos, Real.sign_of_neg, p, q]
        rcases hvw with e | e
        · subst e
          simp only [Φ, if_pos]
          linear_combination (D v w) * hs
        · subst e
          simp only [Φ, if_neg h1, if_pos, hswap v w, Real.sign_neg]
          linear_combination (-D w v) * hs
    · -- a rim side
      push Not at hvw
      refine Or.inl ⟨Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨ht, by simp⟩,
        fun t ht' => ?_⟩, by simp [Φ, hvw.1, hvw.2]⟩
      obtain ⟨ht'T, hvt, hwt⟩ := Finset.mem_filter.1 ht'
      have hx' : x = y := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with e | e | e
        · exact absurd e.symm hvw.1
        · exact absurd e.symm hvw.2
        · exact e
      subst hx'
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · simp [Finset.insert_subset_iff, hvt, hwt, ((hT.mem_iff t).1 ht'T).2.2]
      · rw [((hT.mem_iff t).1 ht'T).2.1, ((hT.mem_iff _).1 ht).2.1]

/-- A point of a triangle with all weights positive lies in no other triangle. -/
theorem notMem_other_triangle {v w y : Fin k → ℝ} {t : Finset (Fin k → ℝ)}
    (ht : ({v, w, y} : Finset (Fin k → ℝ)) ∈ K.faces) (h1 : v ≠ w) (h2 : w ≠ y) (h3 : y ≠ v)
    (ht' : t ∈ K.faces) (hcard : t.card = 3) (hne : t ≠ {v, w, y}) {α β γ : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hγ : 0 < γ) (hsum : α + β + γ = 1) :
    α • v + β • w + γ • y ∉ convexHull ℝ (t : Set (Fin k → ℝ)) := by
  intro hz
  have hzt : α • v + β • w + γ • y ∈
      convexHull ℝ (({v, w, y} : Finset (Fin k → ℝ)) : Set (Fin k → ℝ)) := by
    have := (convex_convexHull ℝ ({v, w, y} : Set (Fin k → ℝ))).sum_mem (t := Finset.univ)
      (w := ![α, β, γ]) (z := ![v, w, y]) (fun i _ => by fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_three]; linarith)
      fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp)
    simpa [Fin.sum_univ_three] using this
  have hmem := K.inter_subset_convexHull ht ht' ⟨hzt, hz⟩
  obtain ⟨q, hq, hqt⟩ : ∃ q ∈ ({v, w, y} : Finset (Fin k → ℝ)), q ∉ t := by
    by_contra hcon
    push Not at hcon
    exact hne (Finset.eq_of_subset_of_card_le hcon (by
      rw [hcard, Finset.card_eq_three.2 ⟨v, w, y, h1, h3.symm, h2, rfl⟩])).symm
  classical
  obtain ⟨ψ, hψ⟩ := Canon.exists_affine_interpolation (K.indep ht)
    fun z => if z = q then (1 : ℝ) else 0
  have h0 : ψ (α • v + β • w + γ • y) = 0 := by
    refine convexHull_min (t := {z | ψ z = 0}) (fun z hz => ?_) (fun p hp p' hp' s s' _ _ hs => ?_)
      hmem
    · show ψ z = 0
      rw [hψ z hz.1, if_neg]
      exact fun e => hqt (e ▸ hz.2)
    · show ψ _ = 0
      have := Convex.combo_affine_apply (f := (ψ : (Fin k → ℝ) →ᵃ[ℝ] ℝ)) (x := p) (y := p') hs
      simp only [ContinuousAffineMap.coe_toAffineMap] at this
      rw [this, show ψ p = 0 from hp, show ψ p' = 0 from hp', smul_zero, smul_zero, add_zero]
  have e : α • v + β • w + γ • y = β • (w - v) + γ • (y - v) + v := by
    rw [show α = 1 - β - γ by linarith]; module
  have hlin : ψ (α • v + β • w + γ • y) = α * ψ v + β * ψ w + γ * ψ y := by
    rw [e, ← vadd_eq_add (_ + _) v, show ψ ((β • (w - v) + γ • (y - v)) +ᵥ v) =
      (ψ : (Fin k → ℝ) →ᵃ[ℝ] ℝ).linear (β • (w - v) + γ • (y - v)) +ᵥ ψ v from
        (ψ : (Fin k → ℝ) →ᵃ[ℝ] ℝ).map_vadd v _, map_add, map_smul, map_smul]
    simp only [← vsub_eq_sub, AffineMap.linearMap_vsub]
    simp only [vsub_eq_sub, vadd_eq_add, smul_eq_mul, ContinuousAffineMap.coe_toAffineMap]
    linear_combination (-ψ v) * hsum
  rw [hlin, hψ v (by simp), hψ w (by simp), hψ y (by simp)] at h0
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl <;>
    simp [h1, h2, h3, h1.symm, h2.symm, h3.symm] at h0 <;> linarith

/-- **The turning along the rim.**  A function that is `(u - u x) ^ m` times an exponential on an
annulus about the vertex that contains the rim turns by `2 π m` along it. -/
theorem IsStarChart.sum_star_turn (hT : IsStarChart K f g N x T)
    (hc : IsSheetChart ω X C f g κ O N) (hne : T.Nonempty) {F : (Fin k → ℝ) → ℂ} {l : ℂ → ℂ}
    {δ R : ℝ} (hδ : 0 < δ) {m : ℤ} (hl : ContinuousOn l (Complex.closedAnnulus δ R))
    (hrim : ∀ v w, ({v, w, x} : Finset (Fin k → ℝ)) ∈ T → v ≠ w → w ≠ x → x ≠ v →
      ∀ z ∈ segment ℝ v w,
        sheetParam g f z - sheetParam g f x ∈ Complex.closedAnnulus δ R ∧
        F z = (sheetParam g f z - sheetParam g f x) ^ m *
          Complex.exp (l (sheetParam g f z - sheetParam g f x))) :
    ∑ t ∈ T, rimSum x (fun v w => Real.sign (paramDet g f v w x) * segTurn F v w) t =
      2 * π * m := by
  classical
  set u := sheetParam g f
  -- an inner point of one triangle near the vertex
  obtain ⟨t₁, ht₁⟩ := hne
  obtain ⟨v₁, w₁, n1, n2, n3, rfl⟩ :=
    exists_rim ((hT.mem_iff t₁).1 ht₁).2.1 ((hT.mem_iff t₁).1 ht₁).2.2
  obtain ⟨hf₁, hN₁, a₁, ha₁⟩ := hT.spec ht₁
  set M := ‖a₁ v₁ - a₁ x‖ + ‖a₁ w₁ - a₁ x‖ + 1
  set τ := min (1 / 2) (δ / (2 * M))
  have hM : 0 < M := by positivity
  have hτ : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ1 : τ ≤ 1 / 2 := min_le_left _ _
  set z₁ := (τ / 3) • v₁ + (τ / 3) • w₁ + (1 - 2 * τ / 3) • x
  have hz₁ : z₁ ∈ convexHull ℝ ({v₁, w₁, x} : Set (Fin k → ℝ)) := by
    have := (convex_convexHull ℝ ({v₁, w₁, x} : Set (Fin k → ℝ))).sum_mem (t := Finset.univ)
      (w := ![τ / 3, τ / 3, 1 - 2 * τ / 3]) (z := ![v₁, w₁, x])
      (fun i _ => by fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_three]; ring)
      fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp)
    simpa [z₁, Fin.sum_univ_three] using this
  set u₁ := u z₁
  have hu₁ : u₁ = (τ / 3) • a₁ v₁ + (τ / 3) • a₁ w₁ + (1 - 2 * τ / 3) • a₁ x := by
    have e : z₁ = (τ / 3) • (v₁ - x) + (τ / 3) • (w₁ - x) + x := by
      simp only [z₁]; module
    rw [show u₁ = a₁ z₁ from ha₁ hz₁, e, ← vadd_eq_add (_ + _) x,
      show a₁ (((τ / 3) • (v₁ - x) + (τ / 3) • (w₁ - x)) +ᵥ x) =
        (a₁ : (Fin k → ℝ) →ᵃ[ℝ] ℂ).linear ((τ / 3) • (v₁ - x) + (τ / 3) • (w₁ - x)) +ᵥ a₁ x from
        (a₁ : (Fin k → ℝ) →ᵃ[ℝ] ℂ).map_vadd x _, map_add, map_smul, map_smul]
    simp only [← vsub_eq_sub, AffineMap.linearMap_vsub]
    simp only [vsub_eq_sub, vadd_eq_add, ContinuousAffineMap.coe_toAffineMap]
    module
  have hclose : ‖u₁ - u x‖ < δ / 2 := by
    rw [hu₁, show u x = a₁ x from ha₁ (subset_convexHull ℝ _ (by simp)),
      show (τ / 3) • a₁ v₁ + (τ / 3) • a₁ w₁ + (1 - 2 * τ / 3) • a₁ x - a₁ x =
        (τ / 3) • ((a₁ v₁ - a₁ x) + (a₁ w₁ - a₁ x)) by module, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    have h1 : τ * (2 * M) ≤ δ := by
      rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    nlinarith [norm_add_le (a₁ v₁ - a₁ x) (a₁ w₁ - a₁ x),
      mul_le_mul_of_nonneg_left (show ‖(a₁ v₁ - a₁ x) + (a₁ w₁ - a₁ x)‖ ≤ M by
        simp only [M]; linarith [norm_add_le (a₁ v₁ - a₁ x) (a₁ w₁ - a₁ x)]) hτ.le]
  -- rim data
  have hrim' : ∀ v w, ({v, w, x} : Finset (Fin k → ℝ)) ∈ T → v ≠ w → w ≠ x → x ≠ v →
      ContinuousOn u (segment ℝ v w) ∧ (∀ z ∈ segment ℝ v w, u z ≠ u₁) ∧
        segTurn F v w = m * segTurn (fun z => u z - u₁) v w +
          ((m * Complex.arg ((u w - u x) / (u w - u₁)) + (l (u w - u x)).im) -
            (m * Complex.arg ((u v - u x) / (u v - u₁)) + (l (u v - u x)).im)) := by
    intro v w ht h1 h2 h3
    obtain ⟨-, -, a, ha⟩ := hT.spec ht
    have hsub : segment ℝ v w ⊆ convexHull ℝ {v, w, x} :=
      segment_subset_convexHull (by simp) (by simp)
    have huc : ContinuousOn u (segment ℝ v w) :=
      a.continuous.continuousOn.congr fun z hz => ha (hsub hz)
    have hann := fun z hz => (hrim v w ht h1 h2 h3 z hz).1
    have hne' : ∀ z ∈ segment ℝ v w, u z ≠ u₁ := fun z hz e => by
      have := (hann z hz).1
      rw [e] at this
      linarith
    have hq : ∀ z ∈ segment ℝ v w, (u z - u x) / (u z - u₁) ∈ Complex.slitPlane := fun z hz => by
      refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
      have h0 : u z - u₁ ≠ 0 := sub_ne_zero.2 (hne' z hz)
      have e : (u z - u x) / (u z - u₁) = 1 + (u₁ - u x) / (u z - u₁) := by
        field_simp; ring
      have hlt : ‖(u₁ - u x) / (u z - u₁)‖ < 1 := by
        rw [norm_div, div_lt_one (norm_pos_iff.2 h0)]
        have := norm_sub_norm_le (u z - u x) (u₁ - u x)
        rw [show u z - u x - (u₁ - u x) = u z - u₁ by ring] at this
        linarith [(hann z hz).1]
      rw [e, Complex.add_re, Complex.one_re]
      linarith [(abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hlt)).1]
    refine ⟨huc, hne', ?_⟩
    have hm : ∀ t : unitInterval, AffineMap.lineMap v w (t : ℝ) ∈ segment ℝ v w := fun t => by
      rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ t.2
    set γ := fun t : unitInterval => u (AffineMap.lineMap v w (t : ℝ))
    have hγ : Continuous γ := huc.comp_continuous
      (AffineMap.lineMap_continuous.comp continuous_subtype_val) hm
    have h0 : ∀ t, γ t - u₁ ≠ 0 := fun t => sub_ne_zero.2 (hne' _ (hm t))
    have hqc : Continuous fun t => (γ t - u x) / (γ t - u₁) :=
      (hγ.sub continuous_const).div (hγ.sub continuous_const) h0
    have e1 : Complex.logChange (fun t => γ t - u x) = Complex.logChange (fun t => γ t - u₁) +
        (Complex.log ((γ 1 - u x) / (γ 1 - u₁)) - Complex.log ((γ 0 - u x) / (γ 0 - u₁))) := by
      rw [← Complex.logChange_of_mem_slitPlane hqc fun t => hq _ (hm t),
        ← Complex.logChange_mul (γ := fun t => γ t - u₁) (hγ.sub continuous_const) h0 hqc
          fun t => Complex.slitPlane_ne_zero (hq _ (hm t))]
      congr 1
      funext t
      rw [mul_div_cancel₀ _ (h0 t)]
    rw [segTurn, show (fun t : unitInterval => F (AffineMap.lineMap v w (t : ℝ))) =
      fun t => (γ t - u x) ^ m * Complex.exp (l (γ t - u x)) from
        funext fun t => (hrim v w ht h1 h2 h3 _ (hm t)).2,
      Complex.logChange_zpow_mul_exp_annulus (F := fun q => q ^ m * Complex.exp (l q)) hδ hl
        (fun _ _ => rfl) (γ := fun t => γ t - u x) (hγ.sub continuous_const)
        fun t => hann _ (hm t), e1, segTurn]
    simp [γ, Complex.log_im]
    ring
  -- turning about the inner point
  have hloop : ∀ v w, ({v, w, x} : Finset (Fin k → ℝ)) ∈ T → v ≠ w → w ≠ x → x ≠ v →
      Real.sign (paramDet g f v w x) * (segTurn (fun z => u z - u₁) v w +
        segTurn (fun z => u z - u₁) w x + segTurn (fun z => u z - u₁) x v) =
      if ({v, w, x} : Finset (Fin k → ℝ)) = {v₁, w₁, x} then 2 * π else 0 := by
    intro v w ht h1 h2 h3
    obtain ⟨hf, hN, a, ha⟩ := hT.spec ht
    have hmem : ∀ {p}, p ∈ ({v, w, x} : Set (Fin k → ℝ)) → p ∈ convexHull ℝ {v, w, x} :=
      fun hp => subset_convexHull ℝ _ hp
    have hseg : ∀ {p q}, p ∈ ({v, w, x} : Set (Fin k → ℝ)) → q ∈ ({v, w, x} : Set (Fin k → ℝ)) →
        EqOn (fun z => u z - u₁) (fun z => a z - u₁) (segment ℝ p q) := fun hp hq z hz => by
      simp only [ha (segment_subset_convexHull hp hq hz), u]
    by_cases he : ({v, w, x} : Finset (Fin k → ℝ)) = {v₁, w₁, x}
    · rw [if_pos he, Complex.segTurn_congr (hseg (by simp) (by simp)),
        Complex.segTurn_congr (hseg (p := w) (q := x) (by simp) (by simp)),
        Complex.segTurn_congr (hseg (p := x) (q := v) (by simp) (by simp))]
      let b : (Fin k → ℝ) →ᵃ[ℝ] ℂ :=
        (a : (Fin k → ℝ) →ᵃ[ℝ] ℂ) - AffineMap.const ℝ (Fin k → ℝ) u₁
      have hb : ⇑b = fun z => a z - u₁ := rfl
      have hD : triangleDet (b v) (b w) (b x) = paramDet g f v w x := by
        simp only [hb, paramDet, ha (hmem (p := v) (by simp)), ha (hmem (p := w) (by simp)),
          ha (hmem (p := x) (by simp))]
        simp [triangleDet]
      rw [← hb, ← hD]
      have hvw : (v = v₁ ∧ w = w₁) ∨ (v = w₁ ∧ w = v₁) := by
        have hv : v ∈ ({v₁, w₁, x} : Finset (Fin k → ℝ)) := he ▸ Finset.mem_insert_self v _
        have hw : w ∈ ({v₁, w₁, x} : Finset (Fin k → ℝ)) := he ▸ by simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
        rcases hv with e | e | e <;> rcases hw with e' | e' | e' <;>
          first
            | exact absurd (e.trans e'.symm) h1
            | exact absurd e h3.symm
            | exact absurd e' h2
            | exact Or.inl ⟨e, e'⟩
            | exact Or.inr ⟨e, e'⟩
      have hav : a v₁ = a₁ v₁ ∧ a w₁ = a₁ w₁ ∧ a x = a₁ x := by
        have key : ∀ p ∈ ({v₁, w₁, x} : Set (Fin k → ℝ)), a p = a₁ p := fun p hp => by
          rw [← ha₁ (subset_convexHull ℝ _ hp)]
          refine (ha (subset_convexHull ℝ _ ?_)).symm
          have : p ∈ ({v₁, w₁, x} : Finset (Fin k → ℝ)) := by simpa using hp
          rw [← he] at this
          simpa using this
        exact ⟨key _ (by simp), key _ (by simp), key _ (by simp)⟩
      have hz : (τ / 3) • b v + (τ / 3) • b w + (1 - 2 * τ / 3) • b x = 0 := by
        simp only [hb]
        rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        · simp only [hav.1, hav.2.1, hav.2.2, hu₁]
          module
      refine Complex.sign_mul_segTurn_triangle (a := b) (by positivity) (by positivity)
        (by linarith) (by ring) hz ?_
      rw [hD, paramDet, ha (hmem (p := v) (by simp)), ha (hmem (p := w) (by simp)),
        ha (hmem (p := x) (by simp))]
      exact Complex.triangleDet_ne_zero_of_injOn (a := (a : (Fin k → ℝ) →ᵃ[ℝ] ℂ))
        (affineIndependent_triangle hf h1 h2 h3) ((hc.injOn_param.mono hN).congr ha)
    · rw [if_neg he]
      have hne' : ∀ z ∈ convexHull ℝ ({v, w, x} : Set (Fin k → ℝ)), u z - u₁ ≠ 0 :=
        fun z hz e => by
        refine notMem_other_triangle hf₁ n1 n2 n3 hf ((hT.mem_iff _).1 ht).2.1 he
          (α := τ / 3) (β := τ / 3) (γ := 1 - 2 * τ / 3) (by positivity) (by positivity)
          (by linarith) (by ring) ?_
        rw [show (τ / 3) • v₁ + (τ / 3) • w₁ + (1 - 2 * τ / 3) • x = z₁ from rfl,
          ← hc.injOn_param (hN hz) (hN₁ hz₁) (sub_eq_zero.1 e)]
        simpa using hz
      have hcont : ContinuousOn (fun z => u z - u₁) (convexHull ℝ {v, w, x}) :=
        (a.continuous.continuousOn.congr ha).sub continuousOn_const
      rw [Complex.segTurn_triangle hcont hne', mul_zero]
  -- the two cancellations
  set θ := fun p q : Fin k → ℝ => segTurn (fun z => u z - u₁) p q
  set L := fun p : Fin k → ℝ =>
    if p = x then 0 else (m : ℝ) * Complex.arg ((u p - u x) / (u p - u₁)) + (l (u p - u x)).im
  have hF : ∀ t ∈ T, rimSum x (fun v w => Real.sign (paramDet g f v w x) * segTurn F v w) t =
      (m : ℝ) * rimSum x (fun v w => Real.sign (paramDet g f v w x) * θ v w) t -
        rimSum x (fun v w => Real.sign (paramDet g f v w x) *
          ((L x - L w) + (L v - L x))) t := by
    intro t ht
    obtain ⟨v, w, h1, h2, h3, rfl⟩ := exists_rim ((hT.mem_iff t).1 ht).2.1 ((hT.mem_iff t).1 ht).2.2
    have ht' : ({w, v, x} : Finset (Fin k → ℝ)) ∈ T := by
      rwa [show ({w, v, x} : Finset (Fin k → ℝ)) = {v, w, x} by ext z; simp; tauto]
    simp only [rimSum_triangle h1 h2 h3]
    rw [(hrim' v w ht h1 h2 h3).2.2, (hrim' w v ht' h1.symm h3.symm h2.symm).2.2]
    simp only [θ, L, if_neg (Ne.symm h3), if_neg h2]
    ring
  have hspoke : ∀ v w, ({v, w, x} : Finset (Fin k → ℝ)) ∈ T → v ≠ w → w ≠ x → x ≠ v →
      (fun p q => L q - L p) x v = -(fun p q => L q - L p) v x := fun v w _ _ _ _ => by simp
  have hsum₁ : ∑ t ∈ T, rimSum x (fun v w => Real.sign (paramDet g f v w x) * θ v w) t =
      2 * π := by
    have hux : ∀ v w, ({v, w, x} : Finset (Fin k → ℝ)) ∈ T → v ≠ w → w ≠ x → x ≠ v →
        θ x v = -θ v x := fun v w ht h1 h2 h3 => by
      obtain ⟨-, hN, a, ha⟩ := hT.spec ht
      have hsub : segment ℝ v x ⊆ convexHull ℝ ({v, w, x} : Set (Fin k → ℝ)) :=
        segment_subset_convexHull (by simp) (by simp)
      refine Complex.segTurn_symm ((a.continuous.continuousOn.congr
        fun z hz => ha (hsub hz)).sub continuousOn_const) fun z hz e => ?_
      -- the inner point is on no spoke
      have hzz : z = z₁ := hc.injOn_param (hN (hsub hz)) (hN₁ hz₁) (sub_eq_zero.1 e)
      by_cases he : ({v, w, x} : Finset (Fin k → ℝ)) = {v₁, w₁, x}
      · obtain ⟨p, q, hp, hq, hpq, hpz⟩ := hz
        obtain ⟨hf, -⟩ := hT.spec ht
        have hv : v = v₁ ∨ v = w₁ := by
          have hv : v ∈ ({v₁, w₁, x} : Finset (Fin k → ℝ)) := he ▸ Finset.mem_insert_self v _
          simpa [h3.symm] using hv
        have h0 := (affineIndependent_iff.1 (affineIndependent_triangle hf₁ n1 n2 n3)) Finset.univ
          ![τ / 3 - if v = v₁ then p else 0, τ / 3 - if v = v₁ then 0 else p, 1 - 2 * τ / 3 - q]
          (by split_ifs <;> simp [Fin.sum_univ_three] <;> linarith) (by
            have e' : z₁ - (p • v + q • x) = 0 := by rw [← hzz, hpz, sub_self]
            rw [← e']
            rcases hv with rfl | rfl
            · simp [z₁, Fin.sum_univ_three]; module
            · simp [z₁, Fin.sum_univ_three, n1.symm]; module)
        rcases hv with rfl | rfl
        · have := h0 1 (Finset.mem_univ _); simp at this; linarith
        · have := h0 0 (Finset.mem_univ _); simp [n1.symm] at this; linarith
      · obtain ⟨hf, -⟩ := hT.spec ht
        refine notMem_other_triangle hf₁ n1 n2 n3 hf ((hT.mem_iff _).1 ht).2.1 he
          (α := τ / 3) (β := τ / 3) (γ := 1 - 2 * τ / 3) (by positivity) (by positivity)
          (by linarith) (by ring) ?_
        rw [show (τ / 3) • v₁ + (τ / 3) • w₁ + (1 - 2 * τ / 3) • x = z₁ from rfl, ← hzz]
        simpa using hsub hz
    have h0 := hT.sum_star_eq_zero hc (D := θ) hux
    have hloopt : ∀ t ∈ T, rimSum x (fun v w => Real.sign (paramDet g f v w x) * θ v w) t +
        rimSum x (fun v w => Real.sign (paramDet g f v w x) * (θ w x + θ x v)) t =
          if t = {v₁, w₁, x} then 2 * π else 0 := by
      intro t ht
      obtain ⟨v, w, h1, h2, h3, rfl⟩ :=
        exists_rim ((hT.mem_iff t).1 ht).2.1 ((hT.mem_iff t).1 ht).2.2
      have ht' : ({w, v, x} : Finset (Fin k → ℝ)) ∈ T := by
        rwa [show ({w, v, x} : Finset (Fin k → ℝ)) = {v, w, x} by ext z; simp; tauto]
      have e1 := hloop v w ht h1 h2 h3
      have e2 := hloop w v ht' h1.symm h3.symm h2.symm
      rw [show ({w, v, x} : Finset (Fin k → ℝ)) = {v, w, x} by ext z; simp; tauto] at e2
      simp only [rimSum_triangle h1 h2 h3, θ]
      linear_combination (1 / 2 : ℝ) * e1 + (1 / 2 : ℝ) * e2
    have h1 := Finset.sum_congr rfl hloopt
    rw [Finset.sum_add_distrib, h0, add_zero, Finset.sum_ite_eq' T, if_pos ht₁] at h1
    exact h1
  rw [Finset.sum_congr rfl hF, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum₁,
    hT.sum_star_eq_zero hc (D := fun p q => L q - L p) hspoke]
  ring

end HandleCalculus.LineField

end
