/-
Cycles of a Koszul factorization of zero are concentrated at large sizes.
-/
import Canon.Lemmas.FoamCategories.Comparison.Contraction
import Canon.Lemmas.FoamCategories.CrossingLine.ExtendedFamily
import Canon.Lemmas.FoamCategories.CrossingLine.HomotopicRegular
import Mathlib.Algebra.Algebra.Tower
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Purity of a Koszul factorization of zero

Take a Koszul factorization of zero whose lowering entries lie in the ideal of an exact
subfamily.  The homology of the lowering part is then free over the quotient by that ideal, and
the raising part is a differential on it.  If a regular sequence of the quotient lies in the ideal
of all entries, each of its members acts null-homotopically, so this differential is exact in the
sizes below the length of the sequence, and every cycle differs by a boundary from one whose
sizes are at least this length.

## Main results

* `FoamCat.Koszul.exists_atLeast_sub_differential`: **the concentration**.
-/

noncomputable section

namespace FoamCat.Koszul

variable {R : Type*} [CommRing R] {N : ℕ}

/-- The square of the raising part is zero. -/
theorem raising_raising (a : Fin N → R) (x : Finset (Fin N) →₀ R) :
    raising a (raising a x) = 0 := by
  have h : differential a (0 : Fin N → R) (differential a 0 x) =
      (∑ r, a r * (0 : Fin N → R) r) • x := linearCombination_linearCombination _ _ _
  simpa [differential_eq, lowering] using h

/-- The raising and the lowering part anticommute up to the potential. -/
theorem raising_lowering_add (a b : Fin N → R) (x : Finset (Fin N) →₀ R) :
    raising a (lowering b x) + lowering b (raising a x) = (∑ r, a r * b r) • x := by
  have h : differential a b (differential a b x) = (∑ r, a r * b r) • x :=
    linearCombination_linearCombination a b x
  rw [differential_eq] at h
  simp only [LinearMap.add_apply, map_add, raising_raising, lowering_lowering, zero_add,
    add_zero] at h
  rw [← h]
  abel

/-- An element of the ideal of lowering entries times a cycle is a boundary. -/
theorem smul_mem_range_lowering {b : Fin N → R} {T : Set (Fin N)} {g : R}
    (hg : g ∈ Ideal.span (b '' T)) {z : Finset (Fin N) →₀ R} (hz : lowering b z = 0) :
    g • z ∈ LinearMap.range (lowering b) := by
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨r, -, rfl⟩ := hg
    exact ⟨wedge r z, by rw [lowering_wedge, hz, map_zero, sub_zero]⟩
  | zero => simp
  | add g g' _ _ h h' =>
    rw [add_smul]
    exact add_mem h h'
  | smul c g _ h =>
    rw [smul_eq_mul, mul_smul]
    exact Submodule.smul_mem _ c h

/-- A regular sequence modulo an ideal is regular in the quotient. -/
theorem mk_mul_mem_span_imp {I : Ideal R} {d : ℕ} {g : Fin d → R}
    (hreg : ∀ r p, g r * p ∈ I ⊔ Ideal.span (g '' {s | s < r}) →
      p ∈ I ⊔ Ideal.span (g '' {s | s < r})) (r : Fin d) (p : R ⧸ I)
    (hp : Ideal.Quotient.mk I (g r) * p ∈
      Ideal.span ((fun s => Ideal.Quotient.mk I (g s)) '' {s | s < r})) :
    p ∈ Ideal.span ((fun s => Ideal.Quotient.mk I (g s)) '' {s | s < r}) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
  rw [show (fun s => Ideal.Quotient.mk I (g s)) = Ideal.Quotient.mk I ∘ g from rfl, Set.image_comp,
    ← Ideal.map_span] at hp ⊢
  rw [← map_mul, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hp
  obtain ⟨q, hq, hqp⟩ := hp
  refine (Ideal.mem_quotient_iff_mem_sup).2 ?_
  rw [sup_comm]
  refine hreg r p ?_
  rw [show g r * p = (g r * p - q) + q by ring]
  exact add_mem (Ideal.mem_sup_left (Ideal.Quotient.eq.1 hqp.symm)) (Ideal.mem_sup_right hq)

/-- **Cycles are concentrated at large sizes.** -/
theorem exists_atLeast_sub_differential {a b : Fin N → R} (hab : ∑ r, a r * b r = 0)
    {T₀ : Finset (Fin N)} (h₀ : IsExactOn b T₀) (hmem : ∀ r, b r ∈ Ideal.span (b '' T₀)) {d : ℕ}
    {g : Fin d → R}
    (hg : ∀ r, g r ∈ Ideal.span (Set.range a) ⊔ Ideal.span (b '' T₀))
    (hreg : ∀ r p, g r * p ∈ Ideal.span (b '' T₀) ⊔ Ideal.span (g '' {s | s < r}) →
      p ∈ Ideal.span (b '' T₀) ⊔ Ideal.span (g '' {s | s < r}))
    {x : Finset (Fin N) →₀ R} (hx : differential a b x = 0) :
    ∃ y, AtLeast d (x - differential a b y) := by
  classical
  obtain ⟨s, ζ, deg, hdeg, hζ, hspan, hind⟩ := exists_cycleBasis b T₀ h₀ hmem
  set I := Ideal.span (b '' T₀)
  let Φ : (Fin s → R) →ₗ[R] (Finset (Fin N) →₀ R) := Fintype.linearCombination R ζ
  let π := (LinearMap.range (lowering b)).mkQ
  have hπ : ∀ z, π z = 0 ↔ z ∈ LinearMap.range (lowering b) := fun z =>
    Submodule.Quotient.mk_eq_zero _
  have hΦcyc : ∀ c, lowering b (Φ c) = 0 := fun c => by
    simp [Φ, Fintype.linearCombination_apply, hζ]
  have hΦcard : ∀ i c, (∀ j, deg j ≠ i → c j = 0) → InCard i (Φ c) := fun i c hc S hS => by
    simp only [Φ, Fintype.linearCombination_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : deg j = i
    · rw [hdeg j S (hj ▸ hS), smul_zero]
    · rw [hc j hj, zero_smul]
  let q : (Fin s → R) →ₗ[R] (Fin s → R ⧸ I) := LinearMap.pi fun j => I.mkQ ∘ₗ LinearMap.proj j
  have hq : Function.Surjective q := fun c =>
    ⟨fun j => (c j).out, funext fun j => Ideal.Quotient.mk_out (c j)⟩
  have hker : ∀ c, q c = 0 ↔ π (Φ c) = 0 := fun c => by
    rw [show q c = 0 ↔ ∀ j, c j ∈ I by simp [q, funext_iff, Ideal.Quotient.eq_zero_iff_mem], hπ]
    refine ⟨fun h => ?_, fun ⟨y, hy⟩ => hind c y ?_⟩
    · simp only [Φ, Fintype.linearCombination_apply]
      exact sum_mem fun j _ => smul_mem_range_lowering (h j) (hζ j)
    · simp [hy, Φ, Fintype.linearCombination_apply]
  let Ψ : (Fin s → R ⧸ I) →ₗ[R] (Finset (Fin N) →₀ R) ⧸ LinearMap.range (lowering b) :=
    (LinearMap.ker q).liftQ (π ∘ₗ Φ) (fun c hc => (hker c).1 hc) ∘ₗ
      (q.quotKerEquivOfSurjective hq).symm.toLinearMap
  have hΨ : ∀ c, Ψ (q c) = π (Φ c) := fun c => by
    simp only [Ψ, LinearMap.comp_apply, LinearEquiv.coe_coe,
      show (q.quotKerEquivOfSurjective hq).symm (q c) = Submodule.Quotient.mk c from
        (LinearEquiv.symm_apply_eq _).2 rfl]
    exact Submodule.liftQ_apply _ _ _
  have hΨinj : Function.Injective Ψ := (injective_iff_map_eq_zero _).2 fun c hc => by
    obtain ⟨c, rfl⟩ := hq c
    rwa [hΨ, ← hker] at hc
  -- classes of cycles of one size
  have hclass : ∀ z, lowering b z = 0 → ∃ c, Ψ c = π z := fun z hz => by
    obtain ⟨c, y, rfl⟩ := hspan z hz
    exact ⟨q c, by
      rw [hΨ, map_add π, (hπ _).2 ⟨y, rfl⟩, add_zero]
      rfl⟩
  have hgraded : ∀ i z, InCard i z → lowering b z = 0 →
      ∃ c : Fin s → R ⧸ I, (∀ j, deg j ≠ i → c j = 0) ∧ Ψ c = π z := fun i z hz hz0 => by
    obtain ⟨c, y, hcy⟩ := hspan z hz0
    refine ⟨q fun j => if deg j = i then c j else 0, fun j hj => by simp [q, hj], ?_⟩
    rw [hΨ, ← sub_eq_zero, ← map_sub, hπ]
    refine ⟨-cardPart (i + 1) y, ?_⟩
    rw [map_neg, ← cardPart_lowering, show lowering b y = z - ∑ j, c j • ζ j by rw [hcy]; abel,
      map_sub, hz.cardPart_eq, map_sum, neg_sub]
    congr 1
    simp only [Φ, Fintype.linearCombination_apply, map_smul, ite_smul, zero_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [← h, (hdeg j).cardPart_eq]
    · rw [(hdeg j).cardPart_eq_zero (Ne.symm h), smul_zero]
  have hrep : ∀ i (c : Fin s → R ⧸ I), (∀ j, deg j ≠ i → c j = 0) →
      ∃ z, InCard i z ∧ lowering b z = 0 ∧ Ψ c = π z := fun i c hc => by
    refine ⟨Φ fun j => if deg j = i then (c j).out else 0,
      hΦcard i _ fun j hj => if_neg hj, hΦcyc _, ?_⟩
    rw [← hΨ]
    refine congrArg Ψ (funext fun j => ?_)
    by_cases hj : deg j = i
    · exact (Ideal.Quotient.mk_out (c j)).symm.trans (by simp [q, hj])
    · simp [q, hj, hc j hj]
  -- maps anticommuting with the lowering part act on the classes
  have hlift : ∀ F : (Finset (Fin N) →₀ R) →ₗ[R] (Finset (Fin N) →₀ R),
      (∀ z, F (lowering b z) + lowering b (F z) = 0) →
      ∃ G : (Fin s → R ⧸ I) →ₗ[R ⧸ I] (Fin s → R ⧸ I),
        (∀ z c, Ψ c = π z → Ψ (G c) = π (F z)) ∧
        ∀ i i', (∀ z, InCard i z → InCard i' (F z)) → ∀ c, (∀ j, deg j ≠ i → c j = 0) →
          ∀ j, deg j ≠ i' → G c j = 0 := by
    intro F hF
    have hle : LinearMap.range (lowering b) ≤ (LinearMap.range (lowering b)).comap F := by
      rintro - ⟨z, rfl⟩
      exact ⟨-F z, by rw [map_neg, neg_eq_of_add_eq_zero_left (hF z)]⟩
    have hcyc : ∀ z, lowering b z = 0 → lowering b (F z) = 0 := fun z hz => by
      simpa [hz] using hF z
    have hrange : ∀ v, Submodule.mapQ _ _ F hle (Ψ v) ∈ LinearMap.range Ψ := fun v => by
      obtain ⟨c, rfl⟩ := hq v
      rw [hΨ]
      exact hclass _ (hcyc _ (hΦcyc c))
    let G := (LinearEquiv.ofInjective _ hΨinj).symm.toLinearMap ∘ₗ
      (Submodule.mapQ _ _ F hle ∘ₗ Ψ).codRestrict _ hrange
    have hG : ∀ z c, Ψ c = π z → Ψ (G c) = π (F z) := fun z c h => by
      simp only [G, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.ofInjective_symm_apply, LinearMap.codRestrict_apply, h]
      rfl
    refine ⟨LinearMap.extendScalarsOfSurjective Ideal.Quotient.mk_surjective G, hG,
      fun i i' hcard c hc j hj => ?_⟩
    obtain ⟨z, hz, hz0, hzc⟩ := hrep i c hc
    obtain ⟨c', hc', hc'z⟩ := hgraded i' (F z) (hcard z hz) (hcyc z hz0)
    rw [show LinearMap.extendScalarsOfSurjective Ideal.Quotient.mk_surjective G c = c' from
      hΨinj ((hG z c hzc).trans hc'z.symm)]
    exact hc' j hj
  obtain ⟨D, hD, hDdeg⟩ := hlift (raising a) fun z => by
    rw [raising_lowering_add, hab, zero_smul]
  have hDD : ∀ c, D (D c) = 0 := fun c => by
    obtain ⟨c, rfl⟩ := hq c
    refine hΨinj ?_
    rw [hD _ _ (hD _ _ (hΨ c)), raising_raising, map_zero, map_zero]
  -- the members of the sequence act null-homotopically
  have hH : ∀ r, ∃ H : (Fin s → R ⧸ I) →ₗ[R ⧸ I] (Fin s → R ⧸ I),
      (∀ i c, (∀ j, deg j ≠ i → c j = 0) → ∀ j, deg j + 1 ≠ i → H c j = 0) ∧
        ∀ c, Ideal.Quotient.mk I (g r) • c = H (D c) + D (H c) := by
    intro r
    obtain ⟨g₁, hg₁, g₂, hg₂, hgr⟩ := Submodule.mem_sup.1 (hg r)
    obtain ⟨u, hu⟩ := Ideal.mem_span_range_iff_exists_fun.1 hg₁
    let F : (Finset (Fin N) →₀ R) →ₗ[R] (Finset (Fin N) →₀ R) := ∑ i, u i • contract i
    obtain ⟨H, hH, hHdeg⟩ := hlift F fun z => by
      simp [F, ← Finset.sum_add_distrib, ← smul_add, contract_lowering_add]
    refine ⟨H, fun i c hc j hj => ?_, fun c => ?_⟩
    · rcases i with _ | i
      · obtain ⟨z, hz, -, hzc⟩ := hrep 0 c hc
        have h0 : F z = 0 := by
          rw [hz.eq_single]
          simp [F, contract]
        rw [show H c = 0 from hΨinj (by rw [hH z c hzc, h0, map_zero, map_zero]), Pi.zero_apply]
      · refine hHdeg (i + 1) i (fun z hz S hS => ?_) c hc j (by omega)
        simp only [F, LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.finsetSum_apply,
          Finsupp.smul_apply, contract_apply]
        refine Finset.sum_eq_zero fun l _ => ?_
        split_ifs with h
        · exact smul_zero _
        · rw [hz _ (by rw [Finset.card_insert_of_notMem h]; omega), mul_zero, smul_zero]
    · obtain ⟨c, rfl⟩ := hq c
      have hc : ∀ i, contract i (raising a (Φ c)) + raising a (contract i (Φ c)) = a i • Φ c :=
        fun i => by
          have h := contract_differential_add a b i (Φ c)
          rw [differential_eq] at h
          simp only [LinearMap.add_apply, map_add] at h
          rwa [add_add_add_comm, contract_lowering_add, add_zero] at h
      refine hΨinj ?_
      rw [map_add, hH _ _ (hD _ _ (hΨ c)), hD _ _ (hH _ _ (hΨ c)),
        show Ideal.Quotient.mk I (g r) • q c = g r • q c from algebraMap_smul _ _ _, map_smul,
        hΨ, ← map_add, ← map_smul, ← sub_eq_zero, ← map_sub, hπ, ← hgr, add_smul]
      convert smul_mem_range_lowering hg₂ (hΦcyc c) using 1
      simp only [F, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
        ← Finset.sum_add_distrib, ← smul_add, hc, smul_smul, ← Finset.sum_smul, hu]
      abel
  choose H hHdeg hgH using hH
  -- the induction on the least size
  suffices key : ∀ i ≤ d, ∃ y, AtLeast i (x - differential a b y) from key d le_rfl
  intro i hi
  induction i with
  | zero => exact ⟨0, fun S hS => absurd hS (by omega)⟩
  | succ i ih =>
    obtain ⟨y, hy⟩ := ih (by omega)
    set x' := x - differential a b y with hx'
    have hdx : differential a b x' = 0 := by
      rw [hx', map_sub, hx, zero_sub, neg_eq_zero]
      exact (linearCombination_linearCombination a b y).trans (by rw [hab, zero_smul])
    have hparts : ∀ j, cardPart j (raising a x') + lowering b (cardPart (j + 1) x') = 0 :=
      fun j => by
        rw [← cardPart_lowering, ← map_add, ← LinearMap.add_apply, ← differential_eq, hdx,
          map_zero]
    set z := cardPart i x' with hzdef
    have hz : InCard i z := inCard_cardPart i x'
    have hz0 : lowering b z = 0 := by
      rcases i with _ | j
      · exact hz.lowering_eq_zero b
      · have h := hparts j
        rwa [(hy.raising a).cardPart_eq_zero (by omega), zero_add] at h
    obtain ⟨v, hv, hvz⟩ := hgraded i z hz hz0
    have hDv : D v = 0 := hΨinj (by
      rw [hD z v hvz, map_zero, hπ]
      have h := hparts (i + 1)
      rw [cardPart_raising] at h
      exact ⟨-cardPart (i + 1 + 1) x', by rw [map_neg, neg_eq_of_add_eq_zero_left h]⟩)
    obtain ⟨v', hv', hDv'⟩ := exists_eq_of_homotopic_regular deg D
      (fun l c hc => hDdeg l (l + 1) (fun z hz => hz.raising a) c hc) hDD
      (fun r => Ideal.Quotient.mk I (g r)) (mk_mul_mem_span_imp hreg) H hHdeg hgH
      (Nat.lt_of_succ_le hi) hv hDv
    -- `z` is a value of the raising part, up to the lowering part
    obtain ⟨z', w, hw, hlz', hzeq⟩ : ∃ z' w, InCard (i + 1) w ∧ lowering b z' = 0 ∧
        z = raising a z' + lowering b w := by
      rcases i with _ | i
      · rw [show v' = 0 from funext fun j => hv' j (by omega), map_zero] at hDv'
        rw [← hDv', map_zero, eq_comm, hπ] at hvz
        obtain ⟨w, hw⟩ := hvz
        refine ⟨0, cardPart 1 w, inCard_cardPart _ _, map_zero _, ?_⟩
        rw [map_zero, zero_add, ← cardPart_lowering, hw, hz.cardPart_eq]
      · obtain ⟨z', hz', hz'0, hvz'⟩ := hrep i v' fun j hj => hv' j (by omega)
        rw [← hDv', hD z' v' hvz'] at hvz
        obtain ⟨w, hw⟩ := (hπ (z - raising a z')).1 (by rw [map_sub, hvz, sub_self])
        refine ⟨z', cardPart (i + 1 + 1) w, inCard_cardPart _ _, hz'0, ?_⟩
        rw [← cardPart_lowering, hw, map_sub, hz.cardPart_eq, (hz'.raising a).cardPart_eq]
        abel
    refine ⟨y + (z' + w), fun S hS => ?_⟩
    have hd : differential a b (z' + w) = z + raising a w := by
      rw [differential_eq, LinearMap.add_apply, map_add, map_add, hlz', zero_add, hzeq]
      abel
    rw [map_add, hd, ← sub_sub, ← hx', Finsupp.sub_apply, Finsupp.add_apply,
      (hw.raising a) S (by omega), add_zero, hzdef, cardPart_apply]
    split_ifs with h
    · exact sub_self _
    · rw [sub_zero]
      exact hy S (by omega)

end FoamCat.Koszul
