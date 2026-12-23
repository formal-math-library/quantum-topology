/-
The families of equations between the links of a cube exist.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.AddedTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.CubeData
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.FirstTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.WallTerms

/-!
# Families between the links of a cube

Between two links of a cube there are families of equations with given metrics and with the terms of
given perturbations of the pairs of links.  The terms are finite sums: the coefficients are
functions of the times of the changes, and the perturbations live near the walls of the links.

## Main result

* `FurtherProofs.Orbifold.IsClockCube.exists_hasCubeTerms`: **the families exist**.
-/

open scoped ContDiff Topology
open Set Manifold
open FurtherProofs.PropertyP (FormSpace)
open SingularInstanton (differing differing_nonempty endCutoff)

noncomputable section

namespace FurtherProofs.Orbifold

open SingularCube

/-- Functions which are switched on are sums of products. -/
private theorem exists_onset_eq (N : ℕ) :
    ∃ (c : Finset (Fin N) → Fin 2 → (Fin N → ℝ) → ℝ) (ψ : Fin 2 → ℝ → ℝ),
      (∀ A i, ContDiff ℝ ∞ (c A i)) ∧ (∀ i, ContDiff ℝ ∞ (ψ i)) ∧ (∀ i, ∀ a ≤ 1 / 4, ψ i a = 0) ∧
        (∀ i a, 1 ≤ a → ψ i a = 1) ∧ (∀ A τ, c A 0 τ + c A 1 τ = 1) ∧
          ∀ A, A.Nonempty → ∀ τ a, onset A τ a = c A 0 τ * ψ 0 a + c A 1 τ * ψ 1 a := by
  refine ⟨fun A => ![crowding A, fun τ => 1 - crowding A τ],
    ![fun a => Real.smoothTransition (4 * a - 1), endCutoff], fun A => ?_, ?_, ?_, ?_,
      fun A τ => by simp, fun A hA τ a => by simp [onset, hA.ne_empty]⟩
  · exact Fin.forall_fin_two.2 ⟨contDiff_crowding, contDiff_const.sub contDiff_crowding⟩
  · have h (c : ℝ) : ContDiff ℝ ∞ fun a => Real.smoothTransition (c * a - 1) :=
      Real.smoothTransition.contDiff.comp (by fun_prop)
    exact Fin.forall_fin_two.2 ⟨h 4, h 2⟩
  · exact Fin.forall_fin_two.2 ⟨fun a ha => Real.smoothTransition.zero_of_nonpos (by linarith),
      fun a ha => Real.smoothTransition.zero_of_nonpos (by linarith)⟩
  · exact Fin.forall_fin_two.2 ⟨fun a ha => Real.smoothTransition.one_of_one_le (by linarith),
      fun a ha => Real.smoothTransition.one_of_one_le (by linarith)⟩

/-- A matrix of which only one row and one column count. -/
private theorem sum_sum_eq {ι V : Type*} [Fintype ι] [AddCommMonoid V] {G : ι → ι → V} {s : ι}
    (hs : G s s = 0) (h : ∀ i j, i ≠ s → j ≠ s → G i j = 0) :
    ∑ i, ∑ j, G i j = ∑ j, (G s j + G j s) := by
  classical
  have h1 (i j) : G i j = (if i = s then G s j else 0) + if j = s then G i s else 0 := by
    split_ifs with h2 h3 h3
    · rw [h2, h3, hs, add_zero]
    · rw [h2, add_zero]
    · rw [h3, zero_add]
    · rw [h i j h2 h3, add_zero]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j]
  simp [Finset.sum_add_distrib]

/-- The perturbations of a slice are linear in the coefficients. -/
private theorem TermSpace.exists_liftForm_value_eq {N : SliceDatum (𝓡 3)} (V : TermSpace N) {B}
    (hB : N.bundle.IsConnection B) (y : N.Slice) : ∃ L : SumSpace →ₗ[ℝ] FormSpace, ∀ a x,
      liftForm (V.value a x B y) = a • liftForm (N.term.toFun B y) + L x := by
  have h1 (c a b : ℝ) (x x' : SumSpace) : liftForm (V.value (a + c * b) (x + c • x') B y) =
      liftForm (V.value a x B y) + c • liftForm (V.value b x' B y) := by
    rw [V.value_add_smul hB]
    exact PiLp.ext (Fin.cases ((zero_add _).trans (smul_zero c)).symm fun _ => rfl)
  have h2 (a : ℝ) : V.value a 0 B y = a • N.term.toFun B y := by simp [TermSpace.value]
  have h3 : liftForm 0 = 0 := PiLp.ext (Fin.cases rfl fun _ => rfl)
  refine ⟨{ toFun := fun x => liftForm (V.value 0 x B y)
            map_add' := fun x x' => by simpa using h1 1 0 0 x x'
            map_smul' := fun c x => by simpa [h2, h3] using h1 c 0 0 0 x }, fun a x => ?_⟩
  simpa [h2, add_comm] using h1 a 0 1 x 0

variable {M : Type} [TopologicalSpace M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M]
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F : QuaternionBundle T} {r b : ℝ}

/-- The neighbourhood of a wall. -/
private theorem Wall.mem_core {N : SliceDatum (𝓡 3)} (K : Wall F N r) {x : M}
    (hx : |K.place x| < r + 4) : x ∈ K.core := K.target_subset (K.mem_target_iff.2 hx)

variable {n m : ℕ} {S : (Fin n → Fin (m + 2)) → FloerSlice} {B : Set (Fin n → Fin (m + 2))}
  {K : ∀ v : B, Wall F (S v).datum r} {t : M → ℝ} {g : ℝ × ℝ → ℝ}
  {q : (Fin n → Fin (m + 2)) → M → ℝ} {R R' : ℝ} {O : Set M} {v u s w : B}

namespace IsClockCube

variable (h : IsClockCube t g q K)
include h

/-- All vertices below that of a link are those of links. -/
private theorem exists_resolution_eq {ρ : Fin n → Fin 2} (hv : ρ ≤ resolution v.1) :
    ∃ s : B, resolution s.1 = ρ := by
  let s (i : Fin n) : Fin (m + 2) := if ρ i = 0 then 0 else v.1 i
  have h1 : s ≤ v.1 := fun i => by
    by_cases h2 : ρ i = 0
    · simp [s, h2]
    · simp [s, h2]
  refine ⟨⟨s, h.isLowerSet h1 v.2⟩, funext fun i => ?_⟩
  have h2 := hv i
  simp only [resolution, s] at h2 ⊢
  by_cases h3 : ρ i = 0
  · simp [h3]
  have h4 : ρ i = 1 := by omega
  by_cases h5 : v.1 i = 0
  · simp [h5, h4] at h2
  · simp [h5, h4]

private theorem resolution_lt_iff : resolution s.1 < resolution w.1 ↔ s < w :=
  ⟨fun h1 => ((resolution_le_iff (h.le_one s.2)).1 h1.le).lt_of_ne fun h2 => h1.ne (h2 ▸ rfl),
    h.resolution_lt⟩

/-- Long cylinders are over links which are before or after each other. -/
private theorem le_or_le (hR : 0 ≤ R) {τ : Fin n → ℝ} (hu : u ≤ s) (hv : s ≤ v) (hu' : u ≤ w)
    (hv' : w ≤ v)
    (hs : cylinderWeight R (resolution v.1) (resolution s.1) (resolution u.1) τ ≠ 0)
    (hw : cylinderWeight R (resolution v.1) (resolution w.1) (resolution u.1) τ ≠ 0) :
    s ≤ w ∨ w ≤ s := by
  by_contra! h0
  obtain ⟨i, hi⟩ := not_forall.1 (mt (resolution_le_iff (h.le_one s.2)).1 h0.1)
  obtain ⟨j, hj⟩ := not_forall.1 (mt (resolution_le_iff (h.le_one w.2)).1 h0.2)
  have key : ∀ a b c d : Fin 2, ¬b ≤ c → b ≤ a → d ≤ c → a ≠ c ∧ b ≠ d := by decide
  have h1 := key _ _ _ _ hi (resolution_mono hv i) (resolution_mono hu' i)
  have h2 := key _ _ _ _ hj (resolution_mono hv' j) (resolution_mono hu j)
  linarith [lt_of_cylinderWeight_ne_zero hs j (mem_differing.2 h2.1) i (mem_differing.2 h1.2),
    lt_of_cylinderWeight_ne_zero hw i (mem_differing.2 h1.1) j (mem_differing.2 h2.2)]

/-- The places of other links. -/
private theorem le_abs_place (hsw : s ≤ w ∨ w ≤ s) (hne : s ≠ w) {x : M} (hx : x ∈ (K s).core) :
    r + 4 ≤ |(K w).place x| := by
  rcases hsw with hs | hs
  · exact (h.le_place (hs.lt_of_ne hne) hx).trans (le_abs_self _)
  · exact le_abs.2 (.inr (by linarith [h.place_le (hs.lt_of_ne' hne) hx]))

private theorem le_place_of_le (hs : s ≤ w) {x : M} (hx : x ∈ (K s).core)
    (hx' : r + 1 ≤ (K s).place x) : r + 1 ≤ (K w).place x := by
  rcases hs.eq_or_lt with rfl | hs
  exacts [hx', by linarith [h.le_place hs hx]]

private theorem place_le_of_le (hs : w ≤ s) {x : M} (hx : x ∈ (K s).core)
    (hx' : (K s).place x ≤ -(r + 1)) : (K w).place x ≤ -(r + 1) := by
  rcases hs.eq_or_lt with rfl | hs
  exacts [hx', by linarith [h.place_le hs hx]]

end IsClockCube

variable [MeasurableSpace M] [BorelSpace M]

/-- A larger set. -/
private theorem Perturbation.IsInside.mono {P : Perturbation F} {C C' : Set M} (h : P.IsInside C)
    (hC : C ⊆ C') : P.IsInside C' :=
  ⟨h.support_subset.trans hC, fun hfg => h.majorant_congr (hfg.mono hC), fun f _ hx =>
    h.majorant_eq_zero f (notMem_subset hC hx)⟩

section Part

variable {κ : Type} {N : κ → SliceDatum (𝓡 3)} {w : ∀ k, Wall F (N k) r} {ε : κ → ℝ}
  (X : WallPart w ε) {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- Points off the ends or early on them. -/
private theorem WallPart.time_le_two (hr : 0 ≤ r) {x : X.part}
    (hx : ∀ k, ε k * (w k).place x ≤ -(r + 1)) : X.ends.time x ≤ 2 := by
  by_contra! h
  obtain ⟨k, q, hq, hqx⟩ := X.ends.isEndSystem.exists_map_eq (two_pos.trans h)
  have h0 : x ∈ (X.ends.endAt k).map.target := hqx ▸ (X.ends.endAt k).map.map_source hq
  obtain ⟨t, ht, y, rfl⟩ := X.isPiece.exists_map_eq k hr ((X.isPiece.mem_target_iff k hr).1 h0)
  have h1 := (X.isPiece.place_map k hr ht y).symm.trans_le (hx k)
  have h2 : ε k * (ε k * t) = t := by rw [← mul_assoc, X.ends.sign_mul_self, one_mul]
  have h3 := X.ends.time_map k (p := (ε k * t, y)) (h2.symm ▸ ht)
  rw [h3, h2] at h
  have h4 := strictMonoOn_endPlace hr (show (2 : ℝ) ∈ Ioi (-1) by norm_num)
    (show -1 < t by linarith) h
  rw [endPlace_of_le hr (by linarith)] at h4
  linarith

/-- The late term lives near the walls. -/
private theorem WallPart.late_eq_zero (hr : 0 ≤ r) {x : X.part}
    (hx : ∀ k, r + 4 ≤ |(w k).place x|) {A : X.part → FormSpace} : X.late.toFun A x = 0 := by
  refine X.late.eq_zero fun h => ?_
  obtain ⟨k, q, hq, hqx⟩ := X.ends.isEndSystem.exists_map_eq
    (one_pos.trans_le (X.isLateTerm.le_time x h))
  have h0 : x ∈ (X.ends.endAt k).map.target := hqx ▸ (X.ends.endAt k).map.map_source hq
  have h1 := (X.isPiece.mem_target_iff k hr).1 h0
  have h2 := X.isPiece.mem_iff.1 x.2 k
  have h3 : |ε k * (w k).place x| = |(w k).place x| := by
    rcases mul_self_eq_one_iff.1 (X.ends.sign_mul_self k) with h3 | h3 <;> simp [h3]
  linarith [hx k, abs_lt.2 ⟨h1, h2⟩]

/-- **Families with given metrics**, whose terms are sums. -/
private theorem WallPart.exists_family (hb : 2 ≤ b) {Q : Λ → X.frame.Stretch}
    (hQs : MetricFrame.IsSmoothFamily Q) (hQt : ∀ l x, IsStraight ((Q l).toFun x))
    (hQ : ∀ l x, 1 ≤ X.ends.time x → ∀ᶠ y in 𝓝 x, (Q l).toFun y = 1) {ι : Type} [Fintype ι]
    {R : ι → Perturbation X.bundle} (hR : ∀ i, (R i).IsInside {x | X.ends.time x ≤ b})
    {c : ι → Λ → ℝ} (hc : ∀ i, ContDiff ℝ ∞ (c i)) : ∃ P : Family X.bundle Λ, P.metric = Q ∧
      P.IsOver X.ends X.late ∧ P.IsCylindricalAfter X.ends b ∧
        ∀ l A x, P.term l A x = X.late.toFun A x + ∑ i, c i l • (R i).toFun A x := by
  have hK := X.ends.isEndSystem.isCompact_le b
  let P : Family X.bundle Λ :=
    { metric := Q
      isSmoothFamily_metric := hQs
      core := {x | X.ends.time x ≤ b}
      isCompact_core := hK
      metric_eq_one := fun l x hx => (hQ l x (by
        have h1 : b < X.ends.time x := not_le.1 hx
        linarith)).self_of_nhds
      fixedTerm := X.late
      Index := ι
      localTerm := R
      hasCompactDomain := fun i => (hR i).hasCompactDomain hK
      support_subset := fun i => (hR i).support_subset
      coefficient := c
      contDiff_coefficient := hc }
  have h1 : P.IsCylindricalAfter X.ends b := by
    refine ⟨hQt, fun h => h, fun k A hA t y ht => X.isSliceTermAfter k A hA t y (hb.trans_lt ht),
      X.isLateTerm.isLocalOver.mono fun x y h => by rw [h], fun i => (hR i).isLocalOver ?_⟩
    intro x hx y hy
    rw [max_eq_left hx, max_eq_left hy]
  refine ⟨P, rfl, ⟨h1.isCylindrical, rfl, fun l x hx => hQ l x ?_⟩, h1, fun _ _ _ => rfl⟩
  exact closure_minimal (fun y hy => X.isLateTerm.le_time y hy)
    (isClosed_le continuous_const X.ends.isEndSystem.contMDiff.continuous) hx

end Part

variable [T2Space M] {V : ∀ s : B, TermSpace (S s).datum}
  {d : (Fin n → Fin 2) → (Fin n → Fin 2) → PairTerm n}

/-- **The perturbations of the links** between two links. -/
private theorem IsClockCube.exists_vertexTerms (h : IsClockCube t g q K) (hr : 0 < r) (huv : u < v)
    (p : Passage (K v) (K u)) (hR : 0 ≤ R) :
    ∃ (ι : Type) (_ : Fintype ι) (P : ι → Perturbation p.bundle) (c : ι → (Fin n → ℝ) → ℝ),
      (∀ i, (P i).IsInside {x | p.ends.time x ≤ 2}) ∧ (∀ i, ContDiff ℝ ∞ (c i)) ∧
        ∀ τ A, (∀ s, u ≤ s → s ≤ v →
          cylinderWeight R (resolution v.1) (resolution s.1) (resolution u.1) τ ≠ 0 →
            p.bundle.IsConnection A → ∀ q y (h : (K s).map (q, y) ∈ p.part), |q| < r + 4 →
              p.late.toFun A ⟨_, h⟩ + ∑ i, c i τ • (P i).toFun A ⟨_, h⟩ =
                vertexOnset R (resolution v.1) (resolution s.1) (resolution u.1) τ
                  (r + 33 / 8 + q) (r + 33 / 8 - q) •
                    liftForm ((S s).datum.term.toFun (p.wallSlice s A q) y)) ∧
          ∀ x : p.part, (∀ s, u ≤ s → s ≤ v →
            cylinderWeight R (resolution v.1) (resolution s.1) (resolution u.1) τ ≠ 0 →
              r + 4 ≤ |(K s).place x|) → p.late.toFun A x + ∑ i, c i τ • (P i).toFun A x = 0 := by
  obtain ⟨c, ψ, hc, hψ, h0, h1, hc1, hon⟩ := exists_onset_eq n
  choose E hE hE' using fun z : Fin 2 × Fin 2 => p.exists_endTerm hr (hψ z.1) (hψ z.2)
    (fun a ha => ⟨h0 _ a ha, h0 _ a ha⟩) fun a ha => ⟨h1 _ a ha, h1 _ a ha⟩
  let φ (z : Fin 2 × Fin 2) (q : ℝ) : ℝ := ψ z.1 (r + 33 / 8 - q) * ψ z.2 (r + 33 / 8 + q)
  have hφ (z) : ContDiff ℝ ∞ (φ z) :=
    ((hψ _).comp (contDiff_const.sub contDiff_id)).mul
      ((hψ _).comp (contDiff_const.add contDiff_id))
  have hφs (z) : tsupport (φ z) ⊆ Icc (-(r + 31 / 8)) (r + 31 / 8) :=
    closure_minimal (fun q hq => by
      obtain ⟨h2, h3⟩ := mul_ne_zero_iff.1 hq
      have h2 := not_le.1 (mt (h0 _ _) h2)
      have h3 := not_le.1 (mt (h0 _ _) h3)
      exact ⟨by linarith, by linarith⟩) isClosed_Icc
  choose P hP hP' using fun (s : {s : B // u < s ∧ s < v}) (z : Fin 2 × Fin 2) =>
    h.exists_sliceTerm hr s.2.1.le s.2.2.le p (S s.1).datum.term (hφ z)
      (a := -(r + 31 / 8)) (b := r + 31 / 8) (by linarith) (by linarith)
      (fun hs => (s.2.2.ne hs).elim) (fun hs => (s.2.1.ne' hs).elim) (hφs z)
  have _ : Fintype {s : B // u < s ∧ s < v} := Fintype.ofFinite _
  refine ⟨(Fin 2 × Fin 2) ⊕ ({s : B // u < s ∧ s < v} × Fin 2 × Fin 2), inferInstance,
    Sum.elim E fun z => P z.1 z.2, Sum.elim
      (fun z τ => c (differing (resolution v.1) (resolution u.1)) z.1 (-τ) *
        c (differing (resolution v.1) (resolution u.1)) z.2 τ)
      fun z τ => cylinderWeight R (resolution v.1) (resolution z.1.1.1) (resolution u.1) τ *
        (c (differing (resolution z.1.1.1) (resolution u.1)) z.2.1 (-τ) *
          c (differing (resolution v.1) (resolution z.1.1.1)) z.2.2 τ), ?_, ?_, fun τ A => ?_⟩
  · refine Sum.rec (fun z => (hE z).mono fun x hx => p.time_le_two hr.le ?_) fun z =>
      (hP z.1 z.2).mono fun x hx => p.time_le_two hr.le ?_
    · rcases hx with hx | hx
      · refine Sum.rec (fun _ => ?_) fun _ => ?_
        · show -1 * (K v).place x ≤ _
          linarith [hx.1]
        · show 1 * (K u).place x ≤ _
          linarith [h.place_le huv ((K v).mem_core
            (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩))]
      · refine Sum.rec (fun _ => ?_) fun _ => ?_
        · show -1 * (K v).place x ≤ _
          linarith [h.le_place huv ((K u).mem_core
            (abs_lt.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩))]
        · show 1 * (K u).place x ≤ _
          linarith [hx.1]
    · have h2 := (K z.1.1).mem_core (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      refine Sum.rec (fun _ => ?_) fun _ => ?_
      · show -1 * (K v).place x ≤ _
        linarith [h.le_place z.1.2.2 h2]
      · show 1 * (K u).place x ≤ _
        linarith [h.place_le z.1.2.1 h2]
  · exact Sum.rec (fun z => ((hc _ _).comp contDiff_neg).mul (hc _ _)) fun z =>
      contDiff_cylinderWeight.mul (((hc _ _).comp contDiff_neg).mul (hc _ _))
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  have hoff {x : p.part} (z : {s : B // u < s ∧ s < v} × Fin 2 × Fin 2)
      (hx : cylinderWeight R (resolution v.1) (resolution z.1.1.1) (resolution u.1) τ ≠ 0 →
        r + 4 ≤ |(K z.1.1).place x|) :
      (cylinderWeight R (resolution v.1) (resolution z.1.1.1) (resolution u.1) τ *
        (c (differing (resolution z.1.1.1) (resolution u.1)) z.2.1 (-τ) *
          c (differing (resolution v.1) (resolution z.1.1.1)) z.2.2 τ)) •
            (P z.1 z.2).toFun A x = 0 := by
    by_cases h2 : cylinderWeight R (resolution v.1) (resolution z.1.1.1) (resolution u.1) τ = 0
    · rw [h2, zero_mul, zero_smul]
    · rw [(P z.1 z.2).eq_zero fun h3 => ?_, smul_zero]
      have h4 := hx h2
      obtain ⟨h5, h6⟩ := (hP z.1 z.2).support_subset h3
      linarith [abs_le.2 ⟨h5, h6⟩]
  have hEoff {x : p.part} (hx : r + 4 ≤ |(K v).place x|) (hx' : r + 4 ≤ |(K u).place x|) (z) :
      (E z).toFun A x = 0 := (E z).eq_zero fun h3 => by
    rcases (hE z).support_subset h3 with h4 | h4
    · linarith [abs_le.2 ⟨by linarith [h4.1], h4.2⟩]
    · linarith [abs_neg ((K u).place x), abs_le.2 ⟨by linarith [h4.1], h4.2⟩]
  refine ⟨fun s hu hv hs hA q y hqy hq => ?_, fun x hx => ?_⟩
  · have h2 : (K s).map (q, y) ∈ (K s).core := (K s).target_subset
      ((K s).map.map_source ((K s).source_eq.superset ⟨abs_lt.1 hq, mem_univ _⟩))
    have h3 (A) (τ : Fin n → ℝ) : c A 1 τ = 1 - c A 0 τ := by linarith [hc1 A τ]
    have h4 {s w : B} (hs : s < w) := hon _ (differing_nonempty (h.resolution_lt hs))
    rcases hv.eq_or_lt with rfl | hv
    · rw [Finset.sum_eq_zero fun z _ => hoff z fun _ =>
        h.le_abs_place (.inr z.1.2.2.le) z.1.2.2.ne' h2, add_zero]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, fun z => (hE' z hA).1 hqy hq]
      have h5 : differing (resolution s.1) (resolution s.1) = ∅ := by simp [differing]
      rw [vertexOnset, cylinderWeight, h5, Finset.prod_empty, onset_empty, h4 huv, h3, h3]
      module
    rcases hu.eq_or_lt with rfl | hu
    · rw [Finset.sum_eq_zero fun z _ => hoff z fun _ =>
        h.le_abs_place (.inl z.1.2.1.le) z.1.2.1.ne h2, add_zero]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, fun z => (hE' z hA).2 hqy hq]
      have h5 : differing (resolution u.1) (resolution u.1) = ∅ := by simp [differing]
      rw [vertexOnset, cylinderWeight, h5]
      simp only [Finset.prod_empty, Finset.prod_const_one]
      rw [onset_empty, h4 huv, h3, h3]
      module
    · have h5 := h.le_abs_place (.inl hv.le) hv.ne h2
      have h6 := h.le_abs_place (.inr hu.le) hu.ne' h2
      rw [p.late_eq_zero hr.le (Sum.rec (fun _ => h5) fun _ => h6), zero_add,
        Finset.sum_eq_zero fun z _ => by rw [hEoff h5 h6, smul_zero], zero_add,
        Fintype.sum_prod_type, Finset.sum_eq_single ⟨s, hu, hv⟩]
      · simp only [Fintype.sum_prod_type, Fin.sum_univ_two, fun z => hP' ⟨s, hu, hv⟩ z hA hqy hq]
        rw [vertexOnset, h4 hu, h4 hv]
        module
      · exact fun w _ hw => Finset.sum_eq_zero fun z _ => hoff (w, z) fun h7 => h.le_abs_place
          (h.le_or_le hR hu.le hv.le w.2.1.le w.2.2.le hs h7) (fun h => hw (Subtype.ext h.symm)) h2
      · exact fun h => (h (Finset.mem_univ _)).elim
  · have h2 := hx v huv.le le_rfl (by simp [cylinderWeight, differing])
    have h3 := hx u le_rfl huv.le (by simp [cylinderWeight, differing])
    rw [Finset.sum_eq_zero fun z _ => by rw [hEoff h2 h3, smul_zero],
      Finset.sum_eq_zero fun z _ => hoff z (hx _ z.1.2.1.le z.1.2.2.le),
      p.late_eq_zero hr.le (Sum.rec (fun _ => h2) fun _ => h3), add_zero, add_zero]

/-- **The perturbations of the pairs** between two links. -/
private theorem IsClockCube.exists_pairTerms (h : IsClockCube t g q K) (hr : 0 < r)
    (p : Passage (K v) (K u)) (hR : 0 ≤ R) (hd : ∀ s r, r < s → (d s r).IsFor R' s r)
    (hdp : ∀ s w : B, u ≤ w → w < s → s ≤ v → ∃ P, p.IsPairTerm V s w
      (d (resolution s.1) (resolution w.1)).before (d (resolution s.1) (resolution w.1)).after P) :
    ∃ (ι : Type) (_ : Fintype ι) (P : ι → Perturbation p.bundle) (c : ι → (Fin n → ℝ) → ℝ),
      (∀ i, (P i).IsInside {x | p.ends.time x ≤ 2}) ∧ (∀ i, ContDiff ℝ ∞ (c i)) ∧
        ∀ τ A, (∀ s, u ≤ s → s ≤ v →
          cylinderWeight R (resolution v.1) (resolution s.1) (resolution u.1) τ ≠ 0 →
            p.bundle.IsConnection A → ∀ q y (h : (K s).map (q, y) ∈ p.part), |q| < r + 4 →
              ∑ i, c i τ • (P i).toFun A ⟨_, h⟩ = liftForm ((V s).value 0
                (pairSum d R (resolution v.1) (resolution s.1) (resolution u.1) τ
                  (r + 33 / 8 + q) (r + 33 / 8 - q)) (p.wallSlice s A q) y)) ∧
          ∀ x : p.part, (∀ s, u ≤ s → s ≤ v →
            cylinderWeight R (resolution v.1) (resolution s.1) (resolution u.1) τ ≠ 0 →
              r + 4 ≤ |(K s).place x|) → ∑ i, c i τ • (P i).toFun A x = 0 := by
  classical
  choose! P hP using hdp
  let I : Type := {s : B // u ≤ s ∧ s ≤ v}
  have _ : Fintype I := Fintype.ofFinite _
  let c (z : I × I) (τ : Fin n → ℝ) : ℝ :=
    cylinderWeight R (resolution v.1) (resolution z.1.1.1) (resolution u.1) τ *
      cylinderWeight R (resolution v.1) (resolution z.2.1.1) (resolution u.1) τ *
        (d (resolution z.1.1.1) (resolution z.2.1.1)).coefficient τ
  refine ⟨{z : I × I // z.2.1 < z.1.1}, inferInstance, fun z => P z.1.1.1 z.1.2.1,
    fun z => c z.1, fun ⟨⟨s, w⟩, hws⟩ => ?_, fun ⟨⟨s, w⟩, hws⟩ => ?_, fun τ A => ?_⟩
  · refine (hP s.1 w.1 w.2.1 hws s.2.2).isInside.mono fun x hx => p.time_le_two hr.le ?_
    have h2 : r + 1 ≤ (K v).place x ∧ (K u).place x ≤ -(r + 1) := by
      rcases hx with hx | hx
      · have h3 := (K s.1).mem_core (abs_lt.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩)
        exact ⟨h.le_place_of_le s.2.2 h3 (by linarith [hx.2]),
          by linarith [h.place_le (w.2.1.trans_lt hws) h3]⟩
      · have h3 := (K w.1).mem_core (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        exact ⟨by linarith [h.le_place (hws.trans_le s.2.2) h3],
          h.place_le_of_le w.2.1 h3 (by linarith [hx.2])⟩
    exact Sum.rec (fun _ => show -1 * (K v).place x ≤ _ by linarith [h2.1]) fun _ =>
      show 1 * (K u).place x ≤ _ by linarith [h2.2]
  · exact (contDiff_cylinderWeight.mul contDiff_cylinderWeight).mul
      (hd _ _ (h.resolution_lt hws)).contDiff_coefficient
  let G (x : p.part) (s w : I) : FormSpace :=
    if w.1 < s.1 then c (s, w) τ • (P s.1 w.1).toFun A x else 0
  have h1 (x : p.part) : ∑ z : {z : I × I // z.2.1 < z.1.1},
      c z.1 τ • (P z.1.1.1 z.1.2.1).toFun A x = ∑ s, ∑ w, G x s w :=
    (Finset.sum_subtype (Finset.univ.filter fun z : I × I => z.2.1 < z.1.1) (by simp)
      fun z => c z τ • (P z.1.1 z.2.1).toFun A x).symm.trans
        ((Finset.sum_filter _ _).trans (Fintype.sum_prod_type _))
  simp only [h1]
  have hoff {x : p.part} {s w : I} (hs : cylinderWeight R (resolution v.1) (resolution s.1.1)
      (resolution u.1) τ ≠ 0 → r + 4 ≤ |(K s.1).place x|) (hw : cylinderWeight R (resolution v.1)
        (resolution w.1.1) (resolution u.1) τ ≠ 0 → r + 4 ≤ |(K w.1).place x|) : G x s w = 0 := by
    refine ite_eq_right_iff.2 fun hws => of_not_not fun h2 => ?_
    obtain ⟨h2, h3⟩ := smul_ne_zero_iff.1 h2
    obtain ⟨h4, h5⟩ := mul_ne_zero_iff.1 (left_ne_zero_of_mul h2)
    rcases (hP s.1 w.1 w.2.1 hws s.2.2).isInside.support_subset
      (of_not_not (mt (P s.1 w.1).eq_zero h3)) with h6 | h6
    · exact (hs h4).not_gt (abs_lt.2 ⟨by linarith [h6.2], by linarith [h6.1]⟩)
    · exact (hw h5).not_gt (abs_lt.2 ⟨by linarith [h6.1], by linarith [h6.2]⟩)
  refine ⟨fun s hu hv hs hA q y hqy hq => ?_, fun x hx => ?_⟩
  · have h2 : (K s).map (q, y) ∈ (K s).core := (K s).target_subset
      ((K s).map.map_source ((K s).source_eq.superset ⟨abs_lt.1 hq, mem_univ _⟩))
    obtain ⟨L, hL⟩ :=
      (V s).exists_liftForm_value_eq (p.isConnection_wallSlice h hr hu hv hA hqy hq) y
    rw [sum_sum_eq (G := G _) (s := ⟨s, hu, hv⟩) (if_neg (lt_irrefl _)) fun i j hi hj => hoff
      (fun h3 => h.le_abs_place (h.le_or_le hR hu hv i.2.1 i.2.2 hs h3)
        (fun h => hi (Subtype.ext h.symm)) h2) fun h3 => h.le_abs_place
          (h.le_or_le hR hu hv j.2.1 j.2.2 hs h3) (fun h => hj (Subtype.ext h.symm)) h2,
      hL, zero_smul, zero_add, pairSum, map_sum]
    refine Finset.sum_bij (fun j _ => resolution j.1.1) (fun j _ => ?_) (fun j _ j' _ h3 => ?_)
      (fun ρ hρ => ?_) fun j _ => ?_
    · exact Finset.mem_Icc.2 ⟨resolution_mono j.2.1, resolution_mono j.2.2⟩
    · exact Subtype.ext (h.resolution_inj.1 h3)
    · obtain ⟨h3, h4⟩ := Finset.mem_Icc.1 hρ
      obtain ⟨j, rfl⟩ := h.exists_resolution_eq h4
      exact ⟨⟨j, (resolution_le_iff (h.le_one u.2)).1 h3, (resolution_le_iff (h.le_one j.2)).1 h4⟩,
        Finset.mem_univ _, rfl⟩
    rw [map_smul]
    by_cases h3 : j.1 < s
    · have h4 := (hP s j.1 j.2.1 h3 hv).eq_before hA hqy hq
      rw [hL, zero_smul, zero_add] at h4
      rw [pairPath_of_lt (h.resolution_lt h3), map_smul, smul_smul, ← h4]
      exact (congrArg₂ (· + ·) (if_pos h3) (if_neg h3.not_gt)).trans (add_zero _)
    by_cases h4 : s < j.1
    · have h5 := (hP j.1 s hu h4 j.2.2).eq_after hA hqy hq
      rw [hL, zero_smul, zero_add] at h5
      rw [pairPath_of_gt (h.resolution_lt h4), map_smul, smul_smul, ← h5,
        mul_comm (cylinderWeight _ _ (resolution s.1) _ _)]
      exact (congrArg₂ (· + ·) (if_neg h3) (if_pos h4)).trans (zero_add _)
    · rw [pairPath, if_neg fun h5 => h3 (h.resolution_lt_iff.1 h5),
        if_neg fun h5 => h4 (h.resolution_lt_iff.1 h5), map_zero, smul_zero]
      exact (congrArg₂ (· + ·) (if_neg h3) (if_neg h4)).trans (add_zero _)
  · exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun w _ =>
      hoff (hx _ s.2.1 s.2.2) (hx _ w.2.1 w.2.2)

/-- **The families exist**, if the perturbations of pairs do. -/
theorem IsClockCube.exists_hasCubeTerms (h : IsClockCube t g q K) (hb : 3 ≤ b) (hr : b + 2 ≤ r)
    (hO : ∀ x ∈ O, ∀ v : B, x ∉ (K v).core) (huv : u < v) (p : Passage (K v) (K u))
    {Q : Times (changes v.1 u.1) → p.frame.Stretch} (hQs : MetricFrame.IsSmoothFamily Q)
    (hQt : ∀ l (x : p.part), IsStraight ((Q l).toFun x))
    (hQ : ∀ l (x : p.part), (∀ w, u < w → w < v → (x : M) ∉ (K w).core) → (Q l).toFun x = 1)
    (hR : 1 ≤ R) (hd : ∀ s r, r < s → (d s r).IsFor R' s r)
    (hdp : ∀ s w : B, u ≤ w → w < s → s ≤ v → ∃ P, p.IsPairTerm V s w
      (d (resolution s.1) (resolution w.1)).before (d (resolution s.1) (resolution w.1)).after P) :
    ∃ P : Family p.bundle (Times (changes v.1 u.1)), P.metric = Q ∧ p.HasCubeTerms R V d P ∧
      P.IsIn p.ends p.late (p.dataOff O) ∧ P.IsCylindricalAfter p.ends b := by
  have hr' : 0 < r := by linarith
  have hR' : 0 ≤ R := by linarith
  obtain ⟨ι₁, _, P₁, c₁, hP₁, hc₁, h₁⟩ := h.exists_vertexTerms hr' huv p hR'
  obtain ⟨ι₂, _, P₂, c₂, hP₂, hc₂, h₂⟩ := h.exists_pairTerms hr' p hR' hd hdp
  have hl : ContDiff ℝ ∞ fun l : Times (changes v.1 u.1) => lastPieces l.1 :=
    contDiff_pi.2 fun i => (contDiff_apply ℝ ℝ (i, 0)).comp
      (Times (changes v.1 u.1)).subtypeL.contDiff
  have hC : IsClosed (⋃ w ∈ Ioo u v, (K w).core) :=
    (toFinite _).isClosed_biUnion fun w _ => (K w).isCompact_core.isClosed
  have hQ' (l) (x : p.part) (hx : 1 ≤ p.ends.time x) : ∀ᶠ y in 𝓝 x, (Q l).toFun y = 1 := by
    have h0 : (x : M) ∈ (⋃ w ∈ Ioo u v, (K w).core)ᶜ := fun h' => by
      obtain ⟨w, ⟨hu, hv⟩, hw⟩ := mem_iUnion₂.1 h'
      obtain ⟨k | k, q, hq, hqx⟩ := p.ends.isEndSystem.exists_map_eq (one_pos.trans_le hx)
      · exact disjoint_left.1 (h.areApart hv).disjoint_core (p.isPiece.mem_core (.inl k) hr'.le
          (hqx ▸ (p.ends.endAt (.inl k)).map.map_source hq)) hw
      · exact disjoint_left.1 (h.areApart hu).disjoint_core hw (p.isPiece.mem_core (.inr k) hr'.le
          (hqx ▸ (p.ends.endAt (.inr k)).map.map_source hq))
    filter_upwards [(hC.isOpen_compl.preimage continuous_subtype_val).eventually_mem h0] with y hy
    exact hQ l y fun w hu hv hw => hy (mem_biUnion (show w ∈ Ioo u v from ⟨hu, hv⟩) hw)
  have hb' {x : p.part} (hx : p.ends.time x ≤ 2) : p.ends.time x ≤ b := by linarith
  obtain ⟨P, hPQ, hP, hPc, hPt⟩ := p.exists_family (b := b) (by linarith) hQs hQt hQ'
    (R := Sum.elim P₁ P₂) (Sum.rec (fun i => (hP₁ i).mono fun x => hb') fun i =>
      (hP₂ i).mono fun x => hb') (c := Sum.elim (fun i l => c₁ i (lastPieces l.1)) fun i l =>
        c₂ i (lastPieces l.1)) (Sum.rec (fun i => (hc₁ i).comp hl) fun i => (hc₂ i).comp hl)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← add_assoc] at hPt
  have hT : p.HasCubeTerms R V d P :=
    { term_eq := fun {s} hu hv {l} hs A hA q y hqy hq => by
        obtain ⟨L, hL⟩ :=
          (V s).exists_liftForm_value_eq (p.isConnection_wallSlice h hr' hu hv hA hqy hq) y
        rw [hPt, (h₁ _ A).1 s hu hv hs hA q y hqy hq, (h₂ _ A).1 s hu hv hs hA q y hqy hq, hL, hL,
          zero_smul, zero_add]
      term_eq_zero := fun {l A} _ {x} hx => by
        rw [hPt, (h₁ _ A).2 x hx, (h₂ _ A).2 x hx, add_zero] }
  exact ⟨P, hPQ, hT, ⟨hP, fun l => hT.mem_dataOff h hr' huv hO hR hd fun x hx =>
    hPQ ▸ hQ l x hx⟩, hPc⟩

end FurtherProofs.Orbifold
