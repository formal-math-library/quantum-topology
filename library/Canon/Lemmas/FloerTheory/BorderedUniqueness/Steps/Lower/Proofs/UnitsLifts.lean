/-
Lemmas only: domains of a triple in which one family turns into the lifts of another.
-/
import Canon.Lemmas.FloerApplications.Based.HS.PairData
import Canon.Lemmas.FloerApplications.Based.Isotopy.BandDomains
import Canon.Lemmas.FloerAnalysis.ISO.CircleWitness
import Canon.Lemmas.FloerAnalysis.ISO.MultiLift
import Canon.Lemmas.FloerAnalysis.MOV.CircleCuts
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.UnitsSectors

/-!
# Domains of a triple with a family near another

Let the cuts of one family of a triple have lifts against those of a second with values supported
in thin sets off the basepoints and a witness of the second and the third family.  Then a
multi-periodic domain that is non-negative off a set is a combination of these values, and it is
zero when each circle of the first family crosses one of the second where the value is seen to
vanish.  So the triple is admissible and a class is determined by one of small support.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.eq_zero_of_lifts`: the vanishing.
-/

open Set Filter Topology Function HeegaardFloer Manifold3 FarFloer.Based
open FloerAnalysis.Isotopy
open scoped Manifold

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

section Lifts

variable {S : Type*} [TopologicalSpace S] {ι : Type*} [Fintype ι] {W C : CutFamily S ι}
  {b : Set S} {n m : ι → ℤ} {L : C(S, ℝ)}

/-- The value of a lift is continuous off its cuts. -/
theorem continuousAt_liftValue {x : S} (hx : x ∉ W.union ∪ C.union) :
    ContinuousAt (liftValue W C n m L) x :=
  L.continuous.continuousAt.sub ((W.continuousAt_combo_of_notMem n fun h => hx (Or.inl h)).add
    (C.continuousAt_combo_of_notMem m fun h => hx (Or.inr h)))

/-- An inequality of values off closed cuts extends from a dense set within an open one. -/
theorem le_liftValue_of_dense {D : Set S} (hD : Dense D) {O : Set S} (hO : IsOpen O) {x : S}
    (hxO : x ∈ O) (hx : x ∉ W.union ∪ C.union) {a : ℝ}
    (h : ∀ y ∈ O ∩ D, a ≤ liftValue W C n m L y) : a ≤ liftValue W C n m L x :=
  isClosed_Ici.closure_subset (closure_mono (image_subset_iff.2 h)
    ((continuousAt_liftValue hx).continuousWithinAt.mem_closure_image
      (hD.open_subset_closure_inter hO hxO)))

end Lifts

variable {M : MultiDiagram 3} {i j l : Fin 3}

/-- **Vanishing by lifts.**  Let the witness be one for the families `i` and `l`.  Let every cut
of the family `j` have a lift against cuts of the family `l` with the value zero off a closed set
`Z`, and let it cross `l` at a point about which, in coordinates, it is a graph with both signs,
outside `E`, and either none of these sets meets the outside of the two lines or only that of a
circle `s` does and this point is not on `s`.  Then a multi-periodic domain that is non-negative
off `E` vanishes off the circles. -/
theorem eq_zero_of_lifts (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {Q E : Set M.Surface}
    (hwit : IsCircleWitness (range M.w) Q (M.curve l) (M.curve i))
    (hQoff : ∀ y ∈ range M.w ∪ Q, y ∉ circleSet (M.curve j))
    (hE : IsClosed E) (hEQ : Disjoint Q E) {Z : Fin M.d → Set M.Surface}
    (hZ : ∀ k, IsClosed (Z k)) (hZQ : ∀ k, Disjoint (range M.w ∪ Q) (Z k))
    (hconv : ∀ W C : CutFamily M.Surface (Fin M.d), (∀ k, W.curve k = range (M.curve j k)) →
      range C.curve = range (range ∘ M.curve l) → ∀ k, ∃ (κ : Fin M.d → ℤ) (Λ : C(M.Surface, ℝ)),
        IsPeriodicLift W C (range M.w) (Pi.single k 1) κ Λ ∧
        ∀ x ∉ W.union ∪ C.union, x ∉ Z k → liftValue W C (Pi.single k 1) κ Λ x = 0)
    (s : Fin M.d)
    (hcorner : ∀ k, ∃ (θ : ℝ) (Ω : Set (ℝ × ℝ)) (g : ℝ × ℝ → M.Surface) (h : ℝ → ℝ),
      Ω ∈ 𝓝 (θ, 0) ∧ Continuous g ∧ (∀ O, IsOpen O → O ⊆ Ω → IsOpen (g '' O)) ∧
      Continuous h ∧ h θ = 0 ∧ θ ∈ closure {t | 0 < h t} ∧ θ ∈ closure {t | h t < 0} ∧
      (∀ p ∈ Ω, g p ∈ circleSet (M.curve l) ↔ p.2 = 0) ∧
      (∀ p ∈ Ω, g p ∈ circleSet (M.curve j) ↔ p.2 = h p.1) ∧
      g (θ, 0) ∈ range (M.curve j k) ∧
      (∀ p ∈ Ω, g p ∉ E) ∧
      ∀ p ∈ Ω, p.2 < min 0 (h p.1) ∨ max 0 (h p.1) < p.2 →
        ∀ k', g p ∈ Z k' → k' = s ∧ k ≠ s)
    {φ : M.Surface → ℤ} (hφ : M.IsMultiPeriodicDomain φ)
    (hpos : ∀ x ∉ ⋃ a, circleSet (M.curve a), x ∉ E → 0 ≤ φ x) {x : M.Surface}
    (hx : x ∉ ⋃ a, circleSet (M.curve a)) : φ x = 0 := by
  classical
  have : LocallyConnectedSpace M.Surface := ChartedSpace.locallyConnectedSpace ℂ M.Surface
  have : ConnectedSpace M.Surface := M.isOfType.connectedSpace
  obtain ⟨hd, C, A, hCr, hAr, hw⟩ := hwit
  obtain ⟨W, hW⟩ := exists_cutFamily_of_circles (M.curve_isSmoothEmbedding j)
    (M.curve_disjoint j)
  have hWu : W.union = circleSet (M.curve j) := union_eq_circleSet (congrArg range (funext hW))
  have hCu := union_eq_circleSet hCr
  have hAu := union_eq_circleSet hAr
  set F : Fin 3 → CutFamily M.Surface (Fin M.d) :=
    fun r => if r = i then A else if r = j then W else C with hFdef
  have hcases : ∀ r : Fin 3, r = i ∨ r = j ∨ r = l := fun r => by omega
  have hFu : ∀ r, (F r).union = circleSet (M.curve r) := fun r => by
    rcases hcases r with rfl | rfl | rfl
    · simp [hFdef, hAu]
    · simp [hFdef, hij.symm, hWu]
    · simp [hFdef, hil.symm, hjl.symm, hCu]
  have hall : (⋃ r, (F r).union) = ⋃ r, circleSet (M.curve r) := iUnion_congr hFu
  have hother : ∀ r, otherCuts F r = ⋃ r' ∈ {r' | r' ≠ r}, circleSet (M.curve r') := fun r => by
    simp only [otherCuts, hFu]
  have hX : CrossesSeparately F := by
    intro a a' hne p hp
    rw [hFu, hFu] at hp
    refine ⟨?_, fun r hr hr' hpr => ?_⟩
    · rw [hFu, hother]
      exact M.exists_isCrossingChart a ⟨hp.1, mem_iUnion₂.2 ⟨a', hne.symm, hp.2⟩⟩
    · rw [hFu] at hpr
      obtain ⟨c₁, h₁⟩ := mem_iUnion.1 hp.1
      obtain ⟨c₂, h₂⟩ := mem_iUnion.1 hp.2
      obtain ⟨c₃, h₃⟩ := mem_iUnion.1 hpr
      exact (M.no_triple_point a a' r hne hr'.symm hr.symm c₁ c₂ c₃).le ⟨⟨h₁, h₂⟩, h₃⟩
  obtain ⟨N, L, hL⟩ := exists_multiLift hX (b := range M.w) (φ := φ) fun r => by
    rw [hFu, hother]
    exact hφ r
  have hFi : F i = A := if_pos rfl
  have hFj : F j = W := by rw [hFdef]; simp [hij.symm]
  have hFl : F l = C := by rw [hFdef]; simp [hil.symm, hjl.symm]
  have hsum : ∀ x ∉ ⋃ r, circleSet (M.curve r),
      L x = φ x + (A.combo (N i) x + W.combo (N j) x + C.combo (N l) x) := fun x hx => by
    rw [hL x (hall ▸ hx), show (Finset.univ : Finset (Fin 3)) = {i, j, l} from
        Finset.ext fun r => by simpa using hcases r,
      Finset.sum_insert (by simp [hij, hil]), Finset.sum_pair hjl, hFi, hFj, hFl, add_assoc]
  set D : Set M.Surface := (⋃ r, circleSet (M.curve r))ᶜ with hDdef
  have hD : Dense D := M.dense_compl_curves
  have hDoff : ∀ x ∈ D, ∀ r, x ∉ circleSet (M.curve r) := fun x hx r h =>
    hx (mem_iUnion.2 ⟨r, h⟩)
  have hDWC : ∀ x ∈ D, x ∉ W.union ∪ C.union := fun x hx h => h.elim
    (fun h => hDoff x hx j (hWu ▸ h)) fun h => hDoff x hx l (hCu ▸ h)
  have hbD : ∀ y ∈ range M.w ∪ Q, y ∈ D := fun y hy h => by
    obtain ⟨r, hr⟩ := mem_iUnion.1 h
    rcases hcases r with rfl | rfl | rfl
    · exact disjoint_left.1 hd hy (Or.inr hr)
    · exact hQoff y hy hr
    · exact disjoint_left.1 hd hy (Or.inl hr)
  choose κ Λ hΛ hΛ0 using hconv W C hW hCr
  -- the lift against `l` and the witness
  set Λ' : C(M.Surface, ℝ) := ⟨fun x => L x - ∑ k, (N j k : ℝ) * Λ k x,
    L.continuous.sub (continuous_finsetSum _ fun k _ => continuous_const.mul (Λ k).continuous)⟩
  set m' : Fin M.d → ℤ := fun r => N l r - ∑ k, N j k * κ k r with hm'
  have hsplitW : ∀ x, W.combo (N j) x =
      ∑ k, (N j k : ℝ) * W.combo (Pi.single k 1) x := fun x => by
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [CutFamily.combo, Finset.sum_eq_single k (fun r _ hr => by simp [hr]) (by simp)]
    simp
  have hval : ∀ x ∈ D, liftValue C A m' (N i) Λ' x =
      φ x - ∑ k, (N j k : ℝ) * liftValue W C (Pi.single k 1) (κ k) (Λ k) x := fun x hx => by
    have hC : C.combo m' x = C.combo (N l) x - ∑ k, (N j k : ℝ) * C.combo (κ k) x := by
      simp only [CutFamily.combo, hm', Int.cast_sub, Int.cast_sum, Int.cast_mul, sub_mul,
        Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    have hT : ∑ k, (N j k : ℝ) * liftValue W C (Pi.single k 1) (κ k) (Λ k) x =
        (∑ k, (N j k : ℝ) * Λ k x) - W.combo (N j) x -
          ∑ k, (N j k : ℝ) * C.combo (κ k) x := by
      rw [hsplitW, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [liftValue]; ring
    rw [hT]
    simp only [liftValue, Λ', ContinuousMap.coe_mk, hC, hsum x hx]
    ring
  have hval0 : ∀ y ∈ range M.w ∪ Q,
      ∀ k, liftValue W C (Pi.single k 1) (κ k) (Λ k) y = 0 := fun y hy k =>
    hΛ0 k y (hDWC y (hbD y hy)) (disjoint_left.1 (hZQ k) hy)
  have hint : ∀ x ∈ D, ∃ z : ℤ, liftValue C A m' (N i) Λ' x = z := fun x hx => by
    choose z hz using fun k => (hΛ k).exists_int x
    exact ⟨φ x - ∑ k, N j k * z k, by rw [hval x hx]; simp [hz]⟩
  have hlift : IsPeriodicLift C A (range M.w) m' (N i) Λ' := by
    refine ⟨fun x => congrFun (Continuous.ext_on
      (f := fun y => ((C.combo m' y + A.combo (N i) y : ℝ) : AddCircle (1 : ℝ)))
      (g := fun y => (Λ' y : AddCircle (1 : ℝ))) hD ?_
      ((AddCircle.continuous_mk' 1).comp Λ'.continuous) fun y hy => ?_) x, fun y hy => ?_⟩
    · simp only [AddCircle.coe_add]
      exact (C.continuous_coe_combo _).add (A.continuous_coe_combo _)
    · obtain ⟨z, hz⟩ := hint y hy
      refine sub_eq_zero.1 ?_
      rw [← AddCircle.coe_sub]
      refine (AddCircle.coe_eq_zero_iff 1).2 ⟨-z, ?_⟩
      rw [zsmul_one, Int.cast_neg, ← hz, liftValue]
      ring
    · rw [hval y (hbD y (Or.inl hy)), (hφ i).2.1 y hy, Finset.sum_eq_zero fun k _ => by
        rw [hval0 y (Or.inl hy) k, mul_zero], Int.cast_zero, sub_zero]
  obtain ⟨hm0, hi0⟩ := hw m' (N i) Λ' hlift fun q hq => by
    rw [hval q (hbD q (Or.inr hq)), Finset.sum_eq_zero fun k _ => by
      rw [hval0 q (Or.inr hq) k, mul_zero], sub_zero]
    exact_mod_cast hpos q (hbD q (Or.inr hq)) (disjoint_left.1 hEQ hq)
  have hb0 : (range M.w).Nonempty :=
    let ⟨r, _, _⟩ := M.component 0 x fun h => hx (mem_iUnion.2 ⟨0, h⟩)
    ⟨_, mem_range_self r⟩
  have hfree : ∀ y ∈ D, (φ y : ℝ) =
      ∑ k, (N j k : ℝ) * liftValue W C (Pi.single k 1) (κ k) (Λ k) y := fun y hy => by
    have h := hval y hy
    rw [hm0, hi0] at h hlift
    rw [hlift.value_eq_zero hb0 y] at h
    linarith
  -- the pair `j`, `l` alone
  have hpairD : ∀ y ∈ D, liftValue W C (N j) (N l) L y = φ y := fun y hy => by
    rw [liftValue, hsum y hy, hi0, CutFamily.combo_zero, Pi.zero_apply]
    ring
  have hpair : IsPeriodicLift W C (range M.w) (N j) (N l) L := by
    refine ⟨fun x => congrFun (Continuous.ext_on
      (f := fun y => ((W.combo (N j) y + C.combo (N l) y : ℝ) : AddCircle (1 : ℝ)))
      (g := fun y => (L y : AddCircle (1 : ℝ))) hD ?_
      ((AddCircle.continuous_mk' 1).comp L.continuous) fun y hy => ?_) x, fun y hy => ?_⟩
    · simp only [AddCircle.coe_add]
      exact (W.continuous_coe_combo _).add (C.continuous_coe_combo _)
    · refine sub_eq_zero.1 ?_
      rw [← AddCircle.coe_sub]
      refine (AddCircle.coe_eq_zero_iff 1).2 ⟨-φ y, ?_⟩
      have h := hpairD y hy
      rw [liftValue] at h
      rw [zsmul_one, Int.cast_neg, ← h]
      ring
    · rw [hpairD y (hbD y (Or.inl hy)), (hφ i).2.1 y hy, Int.cast_zero]
  have hin : ∀ y ∉ W.union ∪ C.union, y ∉ E → 0 ≤ liftValue W C (N j) (N l) L y :=
    fun y hy hyE => le_liftValue_of_dense hD hE.isOpen_compl hyE hy fun z hz => by
      rw [hpairD z hz.2]
      exact_mod_cast hpos z hz.2 hz.1
  have hzero : ∀ k, (k ≠ s → N j s = 0) → N j k = 0 := fun k hk => by
    obtain ⟨θ, Ω, g, h, hΩ, hg, hopen, hh, h0, hp, hn, hgC, hgW, hgk, hgE, hgZ⟩ := hcorner k
    obtain ⟨r, hr⟩ := C.mem_union.1
      (hCu ▸ (hgC (θ, 0) (mem_of_mem_nhds hΩ)).2 rfl : g (θ, 0) ∈ C.union)
    refine (coeff_eq_zero_of_sectors hpair hΩ hg hopen hh h0 hp hn (by rwa [hCu])
      (by rwa [hWu]) (fun p hpΩ ho => ?_) (fun p hpΩ h1 h2 => hin _ ?_ (hgE p hpΩ))
      (hW k ▸ hgk) hr).1
    · -- outside the lines the values vanish
      set T : Set M.Surface := ⋃ k' ∈ {k' | N j k' ≠ 0}, Z k' with hT
      have hgT : g p ∉ T := fun hmem => by
        obtain ⟨k', hk', hmem⟩ := mem_iUnion₂.1 hmem
        obtain ⟨rfl, hks⟩ := hgZ p hpΩ ho k' hmem
        exact hk' (hk hks)
      have hgWC : g p ∉ W.union ∪ C.union := by
        rintro (hm | hm)
        · have e := (hgW p hpΩ).1 (hWu ▸ hm)
          rcases ho with ho | ho
          · linarith [min_le_right 0 (h p.1)]
          · linarith [le_max_right 0 (h p.1)]
        · have e := (hgC p hpΩ).1 (hCu ▸ hm)
          rcases ho with ho | ho
          · linarith [min_le_left 0 (h p.1)]
          · linarith [le_max_left 0 (h p.1)]
      have hTo : IsOpen Tᶜ := ((Set.toFinite _).isClosed_biUnion fun k' _ => hZ k').isOpen_compl
      have key : ∀ z ∈ Tᶜ ∩ D, liftValue W C (N j) (N l) L z = 0 := fun z hz => by
        rw [hpairD z hz.2, hfree z hz.2]
        refine Finset.sum_eq_zero fun k' _ => ?_
        rcases eq_or_ne (N j k') 0 with h' | h'
        · simp [h']
        · rw [hΛ0 k' z (hDWC z hz.2) fun hm => hz.1 (mem_iUnion₂.2 ⟨k', h', hm⟩), mul_zero]
      exact isClosed_singleton.closure_subset (closure_mono
        (show liftValue W C (N j) (N l) L '' (Tᶜ ∩ D) ⊆ {0} from image_subset_iff.2 key)
        ((continuousAt_liftValue hgWC).continuousWithinAt.mem_closure_image
          (hD.open_subset_closure_inter hTo hgT)))
    · rintro (hm | hm)
      · have e := (hgW p hpΩ).1 (hWu ▸ hm)
        rcases le_total 0 (h p.1) with h' | h' <;> simp [h'] at h1 h2 <;> linarith
      · have e := (hgC p hpΩ).1 (hCu ▸ hm)
        rcases le_total 0 (h p.1) with h' | h' <;> simp [h'] at h1 h2 <;> linarith
  have hs : N j s = 0 := hzero s fun h => absurd rfl h
  have := hfree x hx
  rw [Finset.sum_eq_zero fun k _ => by simp [hzero k fun _ => hs]] at this
  exact_mod_cast this

end FloerTheory.BorderedUniqueness.Lower

end
