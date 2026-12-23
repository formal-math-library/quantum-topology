/-
The sign of a circle put in and taken out.
-/
import Canon.Lemmas.FoamCategories.Sweep.LevelChoices
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepPaths
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepMonochrome
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepTurns

/-!
# The sign of a circle

A step that puts a circle in, away from the vertices of the web, and the step that takes it out
again have weights whose product is minus the inverse of `∏_{j ≠ a} (x_a - x_j)`, for the pigment
`a` of the circle: this is why a sphere with `N - 1` dots is minus one.  With data at the levels
that differ by the circle only, both steps have the same circles with references, so only the
monochrome surface of `a` and the pairs with `a` are left in the two weights.

* `FoamCat.prod_pigmentPairs_mem`: the pairs with a given pigment.
* `FoamCat.parted_coloursAt_of_mem_crossings`: pigments part at a crossing.
* `FoamCat.transferWeight_circle`: the product of the two weights.
-/

open GlFoam LinkPoly.FoamEvaluation Triangulation

namespace FoamCat

variable {n : ℕ} [NeZero n] {N : ℕ} {Γ Γ' : PlaneWeb} {P : Fin n → ℝ × ℝ} {left : Bool}

/-- The product of the differences over the pairs with the pigment `a`, read from `a`. -/
theorem prod_pigmentPairs_mem (a : Fin N) :
    ∏ p ∈ (pigmentPairs N).filter (fun p => p.1 = a ∨ p.2 = a), diagonal ℤ p.1 p.2 =
      (-1) ^ (a : ℕ) * ∏ j ∈ Finset.univ.erase a, diagonal ℤ a j := by
  have hb : ∏ p ∈ (pigmentPairs N).filter (fun p => p.1 = a ∨ p.2 = a), diagonal ℤ p.1 p.2 =
      ∏ j ∈ Finset.univ.erase a, (if j < a then (-1 : RatFun (Fin N) ℤ) else 1) *
        diagonal ℤ a j := by
    symm
    refine Finset.prod_bij' (fun j _ => if j < a then (j, a) else (a, j))
      (fun p _ => if p.1 = a then p.2 else p.1) (fun j hj => ?_) (fun p hp => ?_)
      (fun j hj => ?_) (fun p hp => ?_) (fun j hj => ?_)
    · have hne := (Finset.mem_erase.1 hj).1
      rcases lt_or_gt_of_ne hne with h | h
      · simp [pigmentPairs, h]
      · simp [pigmentPairs, h, not_lt.2 h.le]
    · simp only [pigmentPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨h, rfl | rfl⟩
      · simp [h.ne']
      · simp [h.ne]
    · have hne := (Finset.mem_erase.1 hj).1
      split_ifs with h₁ h₂ <;> simp_all
    · simp only [pigmentPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨h, rfl | rfl⟩
      · simp [not_lt.2 h.le]
      · simp [h, h.ne]
    · split_ifs with h
      · simp [LinkPoly.FoamEvaluation.diagonal]
      · simp
  rw [hb, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
    mul_one]
  congr 2
  rw [show (Finset.univ.erase a).filter (fun j => j < a) = Finset.Iio a by
    ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Iio]
    exact ⟨fun h => h.2, fun h => ⟨h.ne, h⟩⟩, Fin.card_Iio]

/-- At a crossing of positive arcs the pigments part. -/
theorem parted_coloursAt_of_mem_crossings {γ : Fin Γ.numEdges → Finset (Fin N)}
    (hγ : Γ.IsColouring γ) {i j : Fin N} {p : ℝ × ℝ}
    (hp : p ∈ Γ.upCrossings γ i j ∨ p ∈ Γ.downCrossings γ i j) :
    Parted (Γ.coloursAt γ p) i j := by
  rcases hp with ⟨x, y, w, -, hy, hw, hi, hj, hturn⟩ | ⟨x, y, w, -, hy, hw, hi, hj, hturn⟩
  · have hne : y ≠ w := by
      rintro rfl
      simp only [Bool.false_eq_true, if_false] at hturn
      exact not_turnsLeft_self _ _ hturn
    have hd := hγ.2.2.1 y w hne (hy.trans hw.symm)
    exact ⟨⟨_, ⟨y, Or.inl hy, rfl⟩, hi, fun h => Finset.disjoint_left.1 hd h hj⟩,
      _, ⟨w, Or.inl hw, rfl⟩, hj, Finset.disjoint_left.1 hd hi⟩
  · have hne : y ≠ w := by
      rintro rfl
      simp only [if_true] at hturn
      exact not_turnsLeft_self _ _ hturn
    have hd := hγ.2.1 y w hne (hy.trans hw.symm)
    exact ⟨⟨_, ⟨y, Or.inr hy, rfl⟩, hi, fun h => Finset.disjoint_left.1 hd h hj⟩,
      _, ⟨w, Or.inr hw, rfl⟩, hj, Finset.disjoint_left.1 hd hi⟩

open Classical in
/-- **A circle put in and taken out.**  The coloured step `y` puts in a circle of pigment `a` on a
cycle that meets no vertex, so that the crossings of the coloured webs are the same; `y'` takes it
out again.  The product of their weights is minus the inverse of `∏_{j ≠ a} (x_a - x_j)`. -/
theorem transferWeight_circle (h : IsCycleStep Γ Γ' 1 P left)
    (hflow : ∀ k, Γ'.netFlow (P k) (P (k + 1)) = 1) (ex : HasExits Γ Γ' P)
    (ex' : HasExits Γ' Γ (P ∘ Fin.rev)) (D D' : MvPolynomial.symmetricSubalgebra (Fin 1) ℤ)
    (y : Colouring N h.foam) (y' : Colouring N h.symm.foam) {a : Fin N}
    (hS : y.1 h.membraneFacet = {a})
    (e₀ : (h.symm.slab D').bottomPigments y' = (h.slab D).topPigments y)
    (e₁ : (h.symm.slab D').topPigments y' = (h.slab D).bottomPigments y)
    (hb : FoamBetween.IsFillable ((h.slab D).bottomPigments y))
    (ht : FoamBetween.IsFillable ((h.slab D).topPigments y))
    (hup : ∀ i j, Γ'.upCrossings ((h.slab D).topPigments y) i j =
      Γ.upCrossings ((h.slab D).bottomPigments y) i j)
    (hdown : ∀ i j, Γ'.downCrossings ((h.slab D).topPigments y) i j =
      Γ.downCrossings ((h.slab D).bottomPigments y) i j) :
    SlabFoam.transferWeight (h.slab D) y * SlabFoam.transferWeight (h.symm.slab D') y' *
      ∏ j ∈ Finset.univ.erase a, diagonal ℤ a j = -1 := by
  set γ := (h.slab D).bottomPigments y
  set γ' := (h.slab D).topPigments y
  have hγ : Γ.IsColouring γ := (h.slab D).isColouring_bottomPigments y
  have hγ' : Γ'.IsColouring γ' := (h.slab D).isColouring_topPigments y
  -- the flows along the sides and the membrane of the step back
  have hz : ∀ k i, Γ.pigmentFlow γ i (P k) (P (k + 1)) = 0 := fun k i =>
    pigmentFlow_eq_zero_of_netFlow hγ (by
      have := h.netFlow_side k
      rw [hflow k] at this
      omega) i
  have ho : ∀ k i, Γ'.pigmentFlow γ' i (P k) (P (k + 1)) = if i = a then 1 else 0 := fun k i => by
    rw [h.pigmentFlow_side D y i k, hz, hS, zero_add]
    simp
  have hrev : ∀ k : Fin n, (k + 1).rev + 1 = k.rev := fun k => rev_add_one_add_one k
  have hS' : y'.1 h.symm.membraneFacet = {a} := by
    ext i
    have e := h.symm.pigmentFlow_side D' y' i 0
    simp only [e₀, e₁, Function.comp_apply] at e
    rw [PlaneWeb.pigmentFlow_swap, PlaneWeb.pigmentFlow_swap Γ', ← hrev 0, hz, ho] at e
    rw [Finset.mem_singleton]
    by_cases hia : i = a <;> by_cases him : i ∈ y'.1 h.symm.membraneFacet <;>
      simp [hia] at e him ⊢ <;> first | assumption | simp [him] at e
  have turn : ∀ i k, turnFlow Γ γ P i k = 0 := fun i k => by
    have := hz (k - 1) i
    rw [sub_add_cancel] at this
    simp [turnFlow, this, hz k i]
  have turn' : ∀ i k, turnFlow Γ' γ' (P ∘ Fin.rev) i k = 0 := fun i k => by
    rw [turnFlow_rev h.injective h.three_le (h.isPigmentStep D y) i k, turn]
  -- the surfaces
  have mono : ∀ i, eulerChar (h.slab D).vertex (y.monochrome i) = if i = a then 1 else 0 :=
    fun i => by
    have e := h.two_mul_eulerChar_monochrome D y i
    simp only [hS, Finset.mem_singleton] at e
    split_ifs at e ⊢ with hia
    · rw [Finset.filter_false_of_mem fun k _ => by simp only [γ] at turn; simp [turn]] at e
      simp at e
      omega
    · omega
  have mono' : ∀ i, eulerChar (h.symm.slab D').vertex (y'.monochrome i) =
      if i = a then 1 else 0 := fun i => by
    have e := h.symm.two_mul_eulerChar_monochrome D' y' i
    simp only [hS', Finset.mem_singleton, e₀] at e
    split_ifs at e ⊢ with hia
    · rw [Finset.filter_false_of_mem fun k _ => by simp [turn']] at e
      simp at e
      omega
    · omega
  have bi : ∀ i j, eulerChar (h.slab D).vertex (y.bichrome i j) =
      if (i = a ↔ j = a) then 0 else 1 := fun i j => by
    have e := h.two_mul_eulerChar_bichrome D y i j
    simp only [hS, Finset.mem_singleton] at e
    split_ifs at e ⊢ with hia
    · omega
    · rw [Finset.filter_false_of_mem fun k _ => by simp only [γ] at turn; simp [turn]] at e
      simp at e
      omega
  have bi' : ∀ i j, eulerChar (h.symm.slab D').vertex (y'.bichrome i j) =
      if (i = a ↔ j = a) then 0 else 1 := fun i j => by
    have e := h.symm.two_mul_eulerChar_bichrome D' y' i j
    simp only [hS', Finset.mem_singleton, e₀] at e
    split_ifs at e ⊢ with hia
    · omega
    · rw [Finset.filter_false_of_mem fun k _ => by simp [turn']] at e
      simp at e
      omega
  -- the data at the levels
  choose E hE using fun i j : Fin N => exists_eventLevel hb i j
  let L₀ : LevelData N := ⟨fun i j => eventRefs (E i j),
    fun i => (Γ.circlesOf (Finset.univ.filter fun e => i ∈ γ e) : ℤ),
    fun i j => (Γ.circlesOf (Finset.univ.filter fun e => ¬ (i ∈ γ e ↔ j ∈ γ e)) : ℤ)⟩
  let L₁ : LevelData N := ⟨L₀.refs, fun i => L₀.mono i + if i = a then 1 else 0,
    fun i j => L₀.bi i j + if (i = a ↔ j = a) then 0 else 1⟩
  have hL₀ : L₀.Fits γ := ⟨fun i j _ => (hE i j).refs,
    ⟨fun i => Even.add_self _, fun i j _ => Even.add_self _⟩⟩
  obtain ⟨pm, pb⟩ := even_eulerChar_add_circlesOf (W := h.slab D) (y := y) hb ht
  have hL₁ : L₁.Fits γ' := by
    refine ⟨fun i j _ => ?_, ⟨fun i => ?_, fun i j _ => ?_⟩⟩
    · rw [hup, hdown]
      exact (hE i j).refs
    · have e := pm i
      erw [mono i] at e
      convert e using 1
      simp only [L₁, L₀]
      ring!
    · have e := pb i j
      erw [bi i j] at e
      convert e using 1
      simp only [L₁, L₀]
      ring!
  have g₀ : SlabFoam.levelGauge L₀ γ ≠ 0 := SlabFoam.levelGauge_ne_zero hb
  have g₁ : SlabFoam.levelGauge L₁ γ' ≠ 0 := SlabFoam.levelGauge_ne_zero ht
  have hw := SlabFoam.transferWeight_mul_levelGauge_of_fits (h.slab D) y hb ht hL₀ hL₁
  have hw' := SlabFoam.transferWeight_mul_levelGauge_of_fits (h.symm.slab D') y'
    (e₀.symm ▸ ht) (e₁.symm ▸ hb) (e₀.symm ▸ hL₁) (e₁.symm ▸ hL₀)
  rw [e₀, e₁] at hw'
  have key : SlabFoam.transferWeight (h.slab D) y * SlabFoam.transferWeight (h.symm.slab D') y' =
      y.openWeight L₀ L₁ * y'.openWeight L₁ L₀ := by
    refine mul_right_cancel₀ (mul_ne_zero g₀ g₁) ?_
    linear_combination (norm := ring!) (SlabFoam.transferWeight (h.symm.slab D') y' * SlabFoam.levelGauge L₁ γ') * hw +
      SlabFoam.levelGauge L₁ γ' * y.openWeight L₀ L₁ * hw'
  -- both steps have the same circles
  have count : ∀ i j, i < j →
      y.openCircleCount i j (L₀.refs i j) (L₁.refs i j) =
        y'.openCircleCount i j (L₁.refs i j) (L₀.refs i j) := by
    intro i j _
    set U := Γ.upCrossings γ i j
    set V := Γ.downCrossings γ i j
    let sP : ↥U ⊕ ↥V → (ℝ × ℝ) × ℝ := Sum.elim (fun p => (p.1, 0)) fun p => (p.1, 1)
    let tP : ↥U ⊕ ↥V → (ℝ × ℝ) × ℝ := Sum.elim (fun p => (p.1, 1)) fun p => (p.1, 0)
    have hinj : Function.Injective sP := by
      rintro (p | p) (q | q) e <;> simp [sP, Subtype.ext_iff] at e ⊢ <;> exact e
    have par : ∀ p, p ∈ U ∨ p ∈ V →
        Parted (Γ.coloursAt γ p) i j ∧ Parted (Γ'.coloursAt γ' p) i j := fun p hp =>
      ⟨parted_coloursAt_of_mem_crossings hγ hp,
        parted_coloursAt_of_mem_crossings hγ' (by rwa [hup, hdown])⟩
    have hs : ∀ v : (ℝ × ℝ) × ℝ, (∃ x, sP x = v) ↔
        (v.2 = 0 ∧ v.1 ∈ U) ∨ (v.2 = 1 ∧ v.1 ∈ V) := fun v => by
      constructor
      · rintro ⟨p | p, rfl⟩ <;> simp [sP]
      · rintro (⟨e, hv⟩ | ⟨e, hv⟩)
        · exact ⟨.inl ⟨_, hv⟩, Prod.ext rfl e.symm⟩
        · exact ⟨.inr ⟨_, hv⟩, Prod.ext rfl e.symm⟩
    have htP : ∀ v : (ℝ × ℝ) × ℝ, (∃ x, tP x = v) ↔
        (v.2 = 0 ∧ v.1 ∈ V) ∨ (v.2 = 1 ∧ v.1 ∈ U) := fun v => by
      constructor
      · rintro ⟨p | p, rfl⟩ <;> simp [tP]
      · rintro (⟨e, hv⟩ | ⟨e, hv⟩)
        · exact ⟨.inr ⟨_, hv⟩, Prod.ext rfl e.symm⟩
        · exact ⟨.inl ⟨_, hv⟩, Prod.ext rfl e.symm⟩
    have r₀ := hL₀.refs i j ‹_›
    have r₁ := hL₁.refs i j ‹_›
    have conn : ∀ x, Relation.EqvGen (SlabFoam.StepArc
        (fun p => Parted (Γ.coloursAt γ p) i j) (fun p => Parted (Γ'.coloursAt γ' p) i j)
        fun p q => Parted (rimColours P γ γ' (y.1 h.membraneFacet) p q) i j) (sP x) (tP x) := by
      rintro (⟨p, hp⟩ | ⟨p, hp⟩)
      · exact SlabFoam.eqvGen_stepArc_lower_upper (par p (.inl hp)).1 (par p (.inl hp)).2 (.refl _)
      · exact (SlabFoam.eqvGen_stepArc_lower_upper (par p (.inr hp)).1 (par p (.inr hp)).2
          (.refl _)).symm _ _
    have conn' : ∀ x, Relation.EqvGen (SlabFoam.StepArc
        (fun p => Parted (Γ'.coloursAt γ' p) i j) (fun p => Parted (Γ.coloursAt γ p) i j)
        fun p q => Parted (rimColours (P ∘ Fin.rev) γ' γ (y'.1 h.symm.membraneFacet) p q) i j)
        (sP x) (tP x) := by
      rintro (⟨p, hp⟩ | ⟨p, hp⟩)
      · exact SlabFoam.eqvGen_stepArc_lower_upper (par p (.inl hp)).2 (par p (.inl hp)).1 (.refl _)
      · exact (SlabFoam.eqvGen_stepArc_lower_upper (par p (.inr hp)).2 (par p (.inr hp)).1
          (.refl _)).symm _ _
    have c₁ := h.openCircleCount_eq_paths D ex y hb ht r₀ r₁ hinj conn
      (fun v => by rw [hdown]; exact hs v) fun v => by rw [hup]; exact htP v
    have c₂ := h.symm.openCircleCount_eq_paths D' ex' y' (e₀.symm ▸ ht) (e₁.symm ▸ hb)
      (by rw [e₀]; exact r₁) (by rw [e₁]; exact r₀) hinj
      (fun x => by rw [e₀, e₁]; exact conn' x)
      (fun v => by rw [e₀, e₁, hup]; exact hs v) fun v => by rw [e₀, e₁, hdown]; exact htP v
    exact c₁.trans c₂.symm
  -- the two weights
  have hsign : y.openSign L₀ L₁ + y'.openSign L₁ L₀ = ((a : ℕ) + 1 : ℤ) + 2 *
      ∑ p ∈ pigmentPairs N, ((y.openCircleCount p.1 p.2 (L₀.refs p.1 p.2) (L₁.refs p.1 p.2) +
        (L₀.refs p.1 p.2).card : ℕ) : ℤ) := by
    unfold Colouring.openSign
    rw [Finset.mul_sum]
    have c' : ∑ p ∈ pigmentPairs N,
        ((y'.openCircleCount p.1 p.2 (L₁.refs p.1 p.2) (L₀.refs p.1 p.2) +
          (L₁.refs p.1 p.2).card : ℕ) : ℤ) = ∑ p ∈ pigmentPairs N,
        ((y.openCircleCount p.1 p.2 (L₀.refs p.1 p.2) (L₁.refs p.1 p.2) +
          (L₀.refs p.1 p.2).card : ℕ) : ℤ) :=
      Finset.sum_congr rfl fun p hp => by rw [count _ _ (Finset.mem_filter.1 hp).2]
    erw [c', Finset.sum_congr rfl fun (i : Fin N) _ => show ((i : ℕ) + 1 : ℤ) *
        ((eulerChar (h.slab D).vertex (y.monochrome i) + L₁.mono i - L₀.mono i) / 2) =
          if i = a then ((a : ℕ) + 1 : ℤ) else 0 by
        rw [mono i]; simp only [L₁]
        split_ifs with hia
        · rw [show (1 : ℤ) + (L₀.mono i + 1) - L₀.mono i = 2 by ring, hia]; norm_num
        · simp,
      Finset.sum_congr rfl fun (i : Fin N) _ => show ((i : ℕ) + 1 : ℤ) *
        ((eulerChar (h.symm.slab D').vertex (y'.monochrome i) + L₀.mono i - L₁.mono i) / 2) =
          0 by
        rw [mono' i]; simp only [L₁]
        split_ifs
        · rw [show (1 : ℤ) + L₀.mono i - (L₀.mono i + 1) = 0 by ring]; simp
        · simp]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, ← Finset.mul_sum]
    ring
  have hden : y.openDenominator L₀ L₁ * y'.openDenominator L₁ L₀ =
      (-1) ^ (a : ℕ) * ∏ j ∈ Finset.univ.erase a, diagonal ℤ a j := by
    rw [← prod_pigmentPairs_mem, Finset.prod_filter]
    unfold Colouring.openDenominator
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hlt : p.1 < p.2 := (Finset.mem_filter.1 hp).2
    erw [bi p.1 p.2, bi' p.1 p.2]
    simp only [L₁]
    by_cases h₁ : p.1 = a <;> by_cases h₂ : p.2 = a
    · exact absurd (h₁.trans h₂.symm) hlt.ne
    all_goals simp [h₁, h₂, LinkPoly.FoamEvaluation.diagonal,
      show ∀ b : ℤ, (1 : ℤ) + (b + 1) - b = 2 from fun b => by ring,
      show ∀ b : ℤ, (1 : ℤ) + b - (b + 1) = 0 from fun b => by ring]
  have hd : ∏ j ∈ Finset.univ.erase a, diagonal ℤ a j ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j hj =>
      diagonal_ne_zero (R := ℤ) (Finset.mem_erase.1 hj).1.symm
  rw [key, Colouring.openWeight, Colouring.openWeight, div_mul_div_comm, hden,
    ← zpow_add₀ (neg_ne_zero.2 one_ne_zero), hsign, zpow_add₀ (neg_ne_zero.2 one_ne_zero),
    (even_two_mul _).neg_one_zpow, mul_one, div_mul_eq_mul_div, mul_div_mul_right _ _ hd,
    show ((a : ℕ) + 1 : ℤ) = (((a : ℕ) + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, pow_succ,
    mul_div_assoc]
  rcases neg_one_pow_eq_or (RatFun (Fin N) ℤ) (a : ℕ) with e | e <;> rw [e] <;> norm_num

end FoamCat
