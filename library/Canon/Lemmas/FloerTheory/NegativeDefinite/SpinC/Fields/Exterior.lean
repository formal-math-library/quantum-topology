/-
The field of a second diagram joined to that of the first on the lower body with the tunnels.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.Join
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.Lifts
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.SideMatch
import Canon.Lemmas.FloerAnalysis.SpinClass.TriangleBands

/-!
# Fields joined on the lower body with tunnels

Let a field equal a gradient-like field of a first diagram off the tuple of that diagram and let
a map given on the lower body and on finitely many tunnels, the field of a second diagram carried
over, be joined to that gradient-like field by segments off the points of a second tuple.  If the
two tuples lie in short rectangles of the lower bands, the lift of the segments turns at its far
end along the edges of these bands as lifts over the caps do, and along one line beside each circle
    of a tunnel the
lifts over the tunnel turn alike, the two are homotopic on the lower body with the tunnels without
zeros off finitely many instants.  Off the rectangles the homotopy is the segment run backwards,
in that their lifts agree up to exponentials.

## Main results

* `FloerTheory.NegativeDefinite.exists_homotopy_exterior`
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function PoleDegree EulerVect FloerAnalysis.SpinClass
  FloerAnalysis.SpinClass.LowerFlow

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : ℕ}
  {w : ∀ q : M, TangentSpace (𝓡 3) q} {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- A function without zeros on a part of the surface in a tunnel extends over the tunnel when it
has a logarithm there. -/
theorem exists_extension_of_logs {κ : Type*} [Finite κ] {D : κ → Set M}
    (hD : ∀ j, IsClosed (D j)) (hd : Pairwise fun j k => Disjoint (D j) (D k)) {K : Set M}
    (hK : IsClosed K) {ρ : M → ℂ}
    (hlog : ∀ j, ∃ l : M → ℂ, ContinuousOn l (K ∩ D j) ∧ ∀ q ∈ K ∩ D j, Complex.exp (l q) = ρ q) :
    ∃ C : M → ℂ, ContinuousOn C (⋃ j, D j) ∧ (∀ q ∈ ⋃ j, D j, C q ≠ 0) ∧
      ∀ q ∈ K ∩ ⋃ j, D j, C q = ρ q := by
  classical
  choose l hl hle using hlog
  have huniq : ∀ {j k : κ} {q : M}, q ∈ D j → q ∈ D k → j = k := fun {j k q} hj hk =>
    not_ne_iff.1 fun e => disjoint_left.1 (hd e) hj hk
  let l₀ : M → ℂ := fun q => if h : ∃ j, q ∈ D j then l h.choose q else 0
  have hl₀ : ∀ j, ∀ q ∈ K ∩ D j, l₀ q = l j q := fun j q hq => by
    have h : ∃ k, q ∈ D k := ⟨j, hq.2⟩
    simp only [l₀, dif_pos h]
    rw [huniq h.choose_spec hq.2]
  obtain ⟨H, hH, hHe⟩ := exists_continuous_eqOn
    (isClosed_iUnion_of_finite fun j => hK.inter (hD j))
    ((locallyFinite_of_finite fun j => K ∩ D j).continuousOn_iUnion (fun j => hK.inter (hD j))
      fun j => (hl j).congr (hl₀ j))
  refine ⟨fun q => Complex.exp (H q), (Complex.continuous_exp.comp hH).continuousOn,
    fun q _ => Complex.exp_ne_zero _, fun q hq => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 hq.2
  show Complex.exp (H q) = ρ q
  rw [hHe (mem_iUnion.2 ⟨j, hq.1, hj⟩), hl₀ j q ⟨hq.1, hj⟩, hle j q ⟨hq.1, hj⟩]

/-- **Fields joined on the lower body with the tunnels.** -/
theorem exists_homotopy_exterior (F : LowerFlow w g) (B : F.Bands L)
    (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) (hLi : ∀ q, Injective (L q))
    (hC : ∀ i, IsCompact (F.circle i)) (hne : ∀ i, (F.circle i).Nonempty) {O : Set M}
    (hO : ∃ U, IsOpen U ∧ O = U ∩ F.level) (hOb : ∀ i, Disjoint O (B.band i))
    (hext : ∀ (q : M → ℂ) (W : Set M), IsOpen W → (∀ i, F.circle i ⊆ W) →
      ContinuousOn q (F.level \ O) → (∀ p ∈ F.level \ O, q p ≠ 0) →
      (∀ p ∈ (F.level \ O) ∩ W, q p = 1) →
      ∃ A : M → ℂ, ContinuousOn A F.below ∧ (∀ p ∈ F.below, A p ≠ 0) ∧
        ∀ p ∈ F.level \ O, A p = q p)
    {η : ℝ} (hη0 : 0 < η) {r : Fin g → ℝ} (hrπ : ∀ i, r i < π) {θx θy θm : Fin g → ℝ}
    (hx : ∀ i, |θx i - θm i| + η ≤ r i) (hy : ∀ i, |θy i - θm i| + η ≤ r i)
    {S₀ : Set M} (hS₀ : interior S₀ = ∅)
    {κ : Type*} [Finite κ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E}
    (hCc : IsCompact C) {p₀ : E} (hp₀ : p₀ ∈ C) (hstar : StarConvex ℝ p₀ C) {φ : κ → E → M}
    (hφc : ∀ j, ContinuousOn (φ j) C) (hφi : ∀ j, InjOn (φ j) C)
    (hφd : Pairwise fun j k => Disjoint (φ j '' C) (φ k '' C))
    {n n' : M → ℝ × ℂ} (hn : Continuous n) (hn0 : ∀ q, n q ≠ 0)
    (hn' : ContinuousOn n' (F.below ∪ ⋃ j, φ j '' C))
    (hn0' : ∀ q ∈ F.below ∪ ⋃ j, φ j '' C, n' q ≠ 0)
    (hnx : ∀ q ∈ (⋃ i, B.caps i) ∪ F.level \ (O ∪ ⋃ i, B.openRect i (θx i) η),
      n q = L q (w q))
    {P : Set M} (hPc : IsCompact P) (hPl : P ⊆ F.level)
    (hPy : F.level \ (O ∪ ⋃ i, B.openRect i (θy i) η) ⊆ P)
    (hseg : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ P, segmentAt τ (n' q) (L q (w q)) ≠ 0)
    (hedge : ∀ S : ℝ × M → ℂ × ℂ, ContinuousOn S (Icc 0 1 ×ˢ P) →
      (∀ τ ∈ Icc (0 : ℝ) 1, ∀ q ∈ P,
        IsSpinor (segmentAt τ (n' q) (L q (w q))) (S (τ, q)) ∧ S (τ, q) ≠ 0) →
      ∀ t : M → ℂ × ℂ, ContinuousOn t F.below →
      (∀ q ∈ F.below, IsSpinor (n' q) (t q) ∧ t q ≠ 0) → (∀ q ∈ P, S (0, q) = t q) →
      ∀ i, B.HasEdgeTurns i fun q => S (1, q))
    {ℓ : κ → ℝ → M} {Y : κ → ℝ → ℝ × ℂ} (hℓ : ∀ j, Continuous (ℓ j))
    (hℓp : ∀ j, Periodic (ℓ j) (2 * π))
    (hℓm : ∀ j θ, ℓ j θ ∈ φ j '' C ∩ (F.level \ (O ∪ ⋃ i, B.openRect i (θm i) (r i))))
    (hY : ∀ j, Continuous (Y j)) (hYp : ∀ j, Periodic (Y j) (2 * π))
    (hYn : ∀ j θ, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ c : ℝ,
      Y j θ ≠ c • segmentAt τ (n' (ℓ j θ)) (L (ℓ j θ) (w (ℓ j θ))))
    (hturn : ∀ j, ∃ m : ℤ,
      (∀ s : M → ℂ × ℂ, ContinuousOn s (φ j '' C) →
        (∀ q ∈ φ j '' C, IsSpinor (n q) (s q) ∧ s q ≠ 0) →
        Winds (fun θ => normal (s (ℓ j θ)) (Y j θ)) m) ∧
      ∀ t : M → ℂ × ℂ, ContinuousOn t (φ j '' C) →
        (∀ q ∈ φ j '' C, IsSpinor (n' q) (t q) ∧ t q ≠ 0) →
        Winds (fun θ => normal (t (ℓ j θ)) (Y j θ)) m)
    (hlog : ∀ (j : κ) (ρ : M → ℂ), ContinuousOn ρ (F.below ∩ φ j '' C) →
      (∀ q ∈ F.below ∩ φ j '' C, ρ q ≠ 0) → Winds (fun θ => ρ (ℓ j θ)) 0 →
      ∃ l : M → ℂ, ContinuousOn l (F.below ∩ φ j '' C) ∧
        ∀ q ∈ F.below ∩ φ j '' C, Complex.exp (l q) = ρ q) :
    ∃ (Z : Set (ℝ × M)) (H : ℝ → M → ℝ × ℂ), Z.Finite ∧
      (∀ p ∈ Z, p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∉ S₀) ∧
      ContinuousOn (fun p : ℝ × M => H p.1 p.2) (Icc 0 1 ×ˢ (F.below ∪ ⋃ j, φ j '' C)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ F.below ∪ ⋃ j, φ j '' C, (t, q) ∉ Z → H t q ≠ 0) ∧
      (∀ q ∈ F.below ∪ ⋃ j, φ j '' C, H 0 q = n q ∧ H 1 q = n' q) ∧
      ∃ (U S : ℝ × M → ℂ × ℂ) (c : M → ℂ),
        ContinuousOn U (Icc 0 1 ×ˢ (F.level \ (O ∪ ⋃ i, B.openRect i (θm i) (r i)))) ∧
        ContinuousOn S (Icc 0 1 ×ˢ (F.level \ (O ∪ ⋃ i, B.openRect i (θm i) (r i)))) ∧
        ContinuousOn c (F.level \ (O ∪ ⋃ i, B.openRect i (θm i) (r i))) ∧
        ∀ q ∈ F.level \ (O ∪ ⋃ i, B.openRect i (θm i) (r i)), q ∈ P ∧
          (∀ t ∈ Icc (0 : ℝ) 1, (IsSpinor (segmentAt t (n' q) (L q (w q))) (S (t, q)) ∧
            S (t, q) ≠ 0) ∧ ((t, q) ∉ Z → IsSpinor (H t q) (U (t, q)) ∧ U (t, q) ≠ 0)) ∧
          U (1, q) = S (0, q) ∧
          U (0, q) = (Complex.exp (c q) * (S (1, q)).1, Complex.exp (c q) * (S (1, q)).2) := by
  classical
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  let : PseudoMetricSpace M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric M
  set D : κ → Set M := fun j => φ j '' C
  have hDc : ∀ j, IsClosed (D j) := fun j => (hCc.image_of_continuousOn (hφc j)).isClosed
  have hsubD : ∀ j, D j ⊆ F.below ∪ ⋃ k, D k := fun j =>
    (subset_iUnion D j).trans subset_union_right
  -- lifts on the lower body
  obtain ⟨s₁, hs₁, hs₁p⟩ := F.exists_lift_below hn hn0
  obtain ⟨t₁, ht₁, ht₁p⟩ := exists_lift_below_of_continuousOn F (hn'.mono subset_union_left)
    fun q hq => hn0' q (Or.inl hq)
  -- lifts on the tunnels
  choose sD hsD hsDp using fun j => exists_lift_starConvex hCc hstar hp₀ (hφc j) (hφi j)
    (n := n) hn.continuousOn fun q _ => hn0 q
  choose tD htD htDp using fun j => exists_lift_starConvex hCc hstar hp₀ (hφc j) (hφi j)
    (n := n') (hn'.mono (hsubD j)) fun q hq => hn0' q (hsubD j hq)
  have glue : ∀ r : κ → M → ℂ × ℂ, (∀ j, ContinuousOn (r j) (D j)) →
      ∃ R : M → ℂ × ℂ, ContinuousOn R (⋃ j, D j) ∧ ∀ j, ∀ q ∈ D j, R q = r j q := by
    intro r hr
    let R : M → ℂ × ℂ := fun q => if h : ∃ j, q ∈ D j then r h.choose q else 0
    have hR : ∀ j, ∀ q ∈ D j, R q = r j q := fun j q hq => by
      have h : ∃ k, q ∈ D k := ⟨j, hq⟩
      simp only [R, dif_pos h]
      rw [not_ne_iff.1 fun e => disjoint_left.1 (hφd e) h.choose_spec hq]
    exact ⟨R, (locallyFinite_of_finite D).continuousOn_iUnion hDc fun j => (hr j).congr (hR j), hR⟩
  obtain ⟨s₂, hs₂, hs₂e⟩ := glue sD hsD
  obtain ⟨t₂, ht₂, ht₂e⟩ := glue tD htD
  have hs₂p : ∀ q ∈ ⋃ j, D j, IsSpinor (n q) (s₂ q) ∧ s₂ q ≠ 0 := fun q hq => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hq
    rw [hs₂e j q hj]
    exact hsDp j q hj
  have ht₂p : ∀ q ∈ ⋃ j, D j, IsSpinor (n' q) (t₂ q) ∧ t₂ q ≠ 0 := fun q hq => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 hq
    rw [ht₂e j q hj]
    exact htDp j q hj
  -- against the gradient-like field on the level
  have hPb : P ⊆ F.below := fun q hq => F.mem_below_of_level (hPl hq)
  have hPK : P ⊆ F.below ∪ ⋃ j, D j := hPb.trans subset_union_left
  have hwL : Continuous fun q => L q (w q) := hLc.comp F.field_smooth.continuous
  obtain ⟨S, hS, hSp, hS0⟩ := exists_lift_path hPc (hn'.mono hPK) hwL.continuousOn hseg
    (ht₁.mono hPb) fun q hq => ht₁p q (hPb hq)
  have hS1p : ∀ q ∈ P, IsSpinor (L q (w q)) (S (1, q)) ∧ S (1, q) ≠ 0 := fun q hq => by
    simpa [segmentAt] using hSp 1 (right_mem_Icc.2 zero_le_one) q hq
  have hS1e : ∀ i, B.HasEdgeTurns i fun q => S (1, q) :=
    hedge S hS hSp t₁ ht₁ ht₁p fun q hq => hS0 q hq
  -- the lower side
  have hxsub : (⋃ i, B.caps i) ∪ F.level \ (O ∪ ⋃ i, B.openRect i (θx i) η) ⊆ F.below :=
    union_subset (iUnion_subset fun i q hq => ((B.caps_spec i (hC i) (hne i)).2 q hq).1)
      fun q hq => F.mem_below_of_level hq.1
  obtain ⟨A, h, hA, hA0, hh, he⟩ := exists_side_factor B hLc hLi hC hne hO hOb hext hη0 hrπ hx hy
    (s := s₁) (t := fun q => S (1, q)) (hs₁.mono (subset_union_right.trans hxsub))
    (hS.comp (continuous_const.prodMk continuous_id).continuousOn
      fun q hq => ⟨right_mem_Icc.2 zero_le_one, hPy hq⟩)
    (fun q hq => hnx q (Or.inr hq) ▸ hs₁p q (hxsub (Or.inr hq))) (fun q hq => hS1p q (hPy hq))
    (fun i => B.hasEdgeTurns_of_caps i hLc hLi
      (hs₁.mono (((subset_iUnion B.caps i).trans subset_union_left).trans hxsub)) fun q hq =>
        hnx q (Or.inl (mem_iUnion.2 ⟨i, hq⟩)) ▸
          hs₁p q (hxsub (Or.inl (mem_iUnion.2 ⟨i, hq⟩))))
    hS1e
  -- along the lines of the tunnels
  have hsub : ∀ θ' : Fin g → ℝ, (∀ i, |θ' i - θm i| + η ≤ r i) →
      F.level \ (O ∪ ⋃ i, B.openRect i (θm i) (r i)) ⊆
        F.level \ (O ∪ ⋃ i, B.openRect i (θ' i) η) := fun θ' h' =>
    sdiff_subset_sdiff_right (union_subset_union_right _ (iUnion_mono fun i =>
      image_mono (Set.prod_mono le_rfl (Ioo_subset_Ioo
        (by linarith [h' i, neg_abs_le (θ' i - θm i)])
        (by linarith [h' i, le_abs_self (θ' i - θm i)])))))
  have hw : ∀ j, Winds (fun θ => spinorFactor (t₁ (ℓ j θ)) (t₂ (ℓ j θ)) /
      spinorFactor (s₁ (ℓ j θ)) (s₂ (ℓ j θ)) * A (ℓ j θ)) 0 := fun j => by
    set Q := range (ℓ j)
    have hQD : Q ⊆ D j := range_subset_iff.2 fun θ => (hℓm j θ).1
    have hQm : Q ⊆ F.level \ (O ∪ ⋃ i, B.openRect i (θm i) (r i)) :=
      range_subset_iff.2 fun θ => (hℓm j θ).2
    have hQP : Q ⊆ P := (hQm.trans (hsub θy hy)).trans hPy
    have hQb : Q ⊆ F.below := hQP.trans hPb
    have hQU : Q ⊆ ⋃ k, D k := hQD.trans (subset_iUnion D j)
    have hnw : ∀ q ∈ Q, n q = L q (w q) := fun q hq =>
      hnx q (Or.inr (hsub θx hx (hQm hq)))
    obtain ⟨m, hms, hmt⟩ := hturn j
    exact winds_ratio_zero (a := n') (b := fun q => L q (w q)) (hn'.mono (hQP.trans hPK))
      hwL.continuousOn (fun τ hτ q hq => hseg τ hτ q (hQP hq)) (hs₁.mono hQb) (hs₂.mono hQU)
      (ht₂.mono hQU) (fun q hq => hnw q hq ▸ hs₁p q (hQb hq))
      (fun q hq => hnw q hq ▸ hs₂p q (hQU hq)) (fun q hq => ht₂p q (hQU hq))
      (hS.mono (prod_mono subset_rfl hQP)) (fun τ hτ q hq => hSp τ hτ q (hQP hq))
      (fun q hq => hS0 q (hQP hq)) (hA.mono hQb) (fun q hq => hA0 q (hQb hq)) (hh.mono hQm)
      (fun q hq => he q (hQm hq)) (hℓ j) (hℓp j) (fun θ => mem_range_self θ) (hY j) (hYp j)
      (hYn j)
      (hms s₂ (hs₂.mono (subset_iUnion D j)) fun q hq => hs₂p q (mem_iUnion.2 ⟨j, hq⟩))
      (hmt t₂ (ht₂.mono (subset_iUnion D j)) fun q hq => ht₂p q (mem_iUnion.2 ⟨j, hq⟩))
  obtain ⟨Z, H, h1, h2, h3, h4, h5, U, hU, hUp, hU01⟩ :=
    exists_homotopy_off_finite_of_loops hS₀ F.isClosed_below (isClosed_iUnion_of_finite hDc)
    hn.continuousOn hn' (fun q _ => hn0 q) hn0' hs₁ hs₂ ht₁ ht₂ hs₁p hs₂p ht₁p ht₂p hA hA0
    (η := ℓ) hw fun ρ hρ hρ0 hρw => exists_extension_of_logs hDc hφd F.isClosed_below fun j =>
      hlog j ρ (hρ.mono (inter_subset_inter_right _ (subset_iUnion D j)))
        (fun q hq => hρ0 q ⟨hq.1, mem_iUnion.2 ⟨j, hq.2⟩⟩) (hρw j)
  have hmP : F.level \ (O ∪ ⋃ i, B.openRect i (θm i) (r i)) ⊆ P := (hsub θy hy).trans hPy
  refine ⟨Z, H, h1, h2, h3, h4, h5, U, S, fun q => -h q,
    hU.mono (prod_mono subset_rfl (hmP.trans hPb)), hS.mono (prod_mono subset_rfl hmP), hh.neg,
    fun q hq => ⟨hmP hq, fun t ht => ⟨hSp t ht q (hmP hq),
      hUp t ht q (hPb (hmP hq))⟩, (hU01 q (hPb (hmP hq))).2.trans (hS0 q (hmP hq)).symm, ?_⟩⟩
  have hn1 := hnx q (Or.inr (hsub θx hx hq))
  have hs := hs₁p q (hPb (hmP hq))
  rw [hn1] at hs
  have hwq : L q (w q) ≠ 0 := hn1 ▸ hn0 q
  have e := eq_spinorFactor hwq hs.1 hs.2 (hS1p q (hmP hq)).1
  rw [he q hq] at e
  rw [(hU01 q (hPb (hmP hq))).1, e, Complex.exp_neg]
  have := Complex.exp_ne_zero (h q)
  refine Prod.ext ?_ ?_ <;> field_simp

end FloerTheory.NegativeDefinite

end
