import Canon.Lemmas.Lie.TrigonometricRMatrix.HighestRoot
import Canon.Lemmas.Lie.WeylLift

/-!
# Positive systems of affine roots

A positive system of the affine roots `(β, k)` of a simple Lie algebra that contains the roots of
large `k` is given by the least level `q β` of each root: `q (-β) = 1 - q β`, and `q` is
subadditive.
The standard system has the level `0` on positive and `1` on negative roots. The reflections in
the simple affine roots decrease the number of standard positive affine roots outside a system, so
an automorphism that preserves the Cartan subalgebra and a shift of the levels by an element of
the Cartan subalgebra carry every system to the standard one.

## Main definitions

* `LieAlgebra.IsKilling.IsLevelFunction`: the levels of a positive system.
* `LieAlgebra.IsKilling.startLevel`: the levels of the standard system.

## Main results

* `LieAlgebra.IsKilling.exists_standard_level`: every system is conjugate to the standard one.
-/

noncomputable section

open Module LieModule

namespace LieAlgebra.IsKilling

variable {K g : Type*} [Field K] [CharZero K] [LieRing g] [LieAlgebra K g] [FiniteDimensional K g]
  [IsKilling K g] {H : LieSubalgebra K g} [H.IsCartanSubalgebra]
  [IsTriangularizable K H g]

/-- The least levels of a positive system of affine roots. -/
structure IsLevelFunction (q : H.root → ℤ) : Prop where
  neg : ∀ {α β : H.root}, (rootSystem H).root β = -(rootSystem H).root α → q β = 1 - q α
  add : ∀ {α β γ : H.root},
    (rootSystem H).root γ = (rootSystem H).root α + (rootSystem H).root β → q γ ≤ q α + q β

variable (base : (rootSystem H).Base)

open Classical in
/-- The least levels of the standard positive system. -/
def startLevel (β : H.root) : ℤ := if base.IsPos β then 0 else 1

theorem startLevel_of_pos {β : H.root} (h : base.IsPos β) : startLevel base β = 0 := if_pos h

theorem startLevel_of_not {β : H.root} (h : ¬base.IsPos β) : startLevel base β = 1 := if_neg h

theorem startLevel_neg {α β : H.root} (h : (rootSystem H).root β = -(rootSystem H).root α) :
    startLevel base β = 1 - startLevel base α := by
  let := (rootSystem H).indexNeg
  obtain rfl : β = -α := (rootSystem H).root.injective
    (by rw [h, BelavinDrinfeldTriple.root_neg])
  by_cases hα : base.IsPos α
  · rw [startLevel_of_pos base hα,
      startLevel_of_not base fun h' ↦ (RootPairing.Base.IsPos.neg_iff_not base α).mp h' hα]
    norm_num
  · rw [startLevel_of_not base hα,
      startLevel_of_pos base ((RootPairing.Base.IsPos.neg_iff_not base α).mpr hα)]
    norm_num

variable {base} {θ : H.root} (hθ : ∀ β : H.root, base.height β ≤ base.height θ) {q : H.root → ℤ}

theorem IsLevelFunction.comp_reflection (hq : IsLevelFunction q) (α : H.root) {c : H.root → ℤ}
    {u : H} (hc : ∀ β : H.root, (c β : K) = β.1 u) :
    IsLevelFunction fun β ↦ q ((rootSystem H).reflectionPerm α β) - c β where
  neg {β γ} h := by
    have h1 : (c γ : K) = -c β := by
      rw [hc, hc]
      exact LinearMap.congr_fun h u
    have h2 : c γ = -c β := Int.cast_injective (α := K) (by push_cast; exact h1)
    have h3 : q ((rootSystem H).reflectionPerm α γ) =
        1 - q ((rootSystem H).reflectionPerm α β) := hq.neg (by
      rw [RootPairing.root_reflectionPerm, RootPairing.root_reflectionPerm, h, map_neg])
    omega
  add {β γ δ} h := by
    have h1 : (c δ : K) = c β + c γ := by
      rw [hc, hc, hc]
      exact LinearMap.congr_fun h u
    have h2 : c δ = c β + c γ := Int.cast_injective (α := K) (by push_cast; exact h1)
    have h3 : q ((rootSystem H).reflectionPerm α δ) ≤
        q ((rootSystem H).reflectionPerm α β) + q ((rootSystem H).reflectionPerm α γ) := hq.add (by
      rw [RootPairing.root_reflectionPerm, RootPairing.root_reflectionPerm,
        RootPairing.root_reflectionPerm, h, map_add])
    omega

theorem exists_pairing_int (β α : H.root) :
    ∃ c : ℤ, (c : K) = β.1 (coroot α.1) :=
  ⟨(rootSystem H).pairingIn ℤ β α, by
    rw [← eq_intCast (algebraMap ℤ K), RootPairing.algebraMap_pairingIn]; rfl⟩

variable [IsSimple K g]

include hθ in
theorem startLevel_reflection_highest {β : H.root} (hne : β ≠ θ)
    (hne' : (rootSystem H).root β ≠ -(rootSystem H).root θ) {c : ℤ}
    (hc : (c : K) = β.1 (coroot θ.1)) :
    startLevel base ((rootSystem H).reflectionPerm θ β) - c = startLevel base β := by
  classical
  let := (rootSystem H).indexNeg
  suffices key : ∀ (γ : H.root), base.IsPos γ → γ ≠ θ → ∀ d : ℤ, (d : K) = γ.1 (coroot θ.1) →
      startLevel base ((rootSystem H).reflectionPerm θ γ) - d = 0 by
    by_cases hβ : base.IsPos β
    · rw [startLevel_of_pos base hβ]; exact key β hβ hne c hc
    · have hneg := BelavinDrinfeldTriple.root_neg (H := H) β
      have hk := key (-β) ((RootPairing.Base.IsPos.neg_iff_not base β).mpr hβ)
        (fun h ↦ hne' (by rw [← h, hneg, neg_neg])) (-c)
        (by push_cast; rw [hc]; exact (LinearMap.congr_fun hneg (coroot θ.1)).symm)
      have h2 := startLevel_neg base (α := (rootSystem H).reflectionPerm θ β)
        (β := (rootSystem H).reflectionPerm θ (-β)) (by
          rw [RootPairing.root_reflectionPerm, RootPairing.root_reflectionPerm, hneg, map_neg])
      rw [startLevel_of_not base hβ]
      omega
  intro γ hγ hγθ d hd
  set δ := (rootSystem H).reflectionPerm θ γ
  have hroot : (rootSystem H).root δ =
      (rootSystem H).root γ - (d : K) • (rootSystem H).root θ := by
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply, hd]
    rfl
  have hcoef : ∀ i, rootCoef base δ i = rootCoef base γ i - d * rootCoef base θ i := by
    intro i
    refine Int.cast_injective (α := K) ?_
    push_cast
    rw [rootCoef_cast, rootCoef_cast, rootCoef_cast, hroot, map_sub, map_smul,
      Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
  have hle := fun i ↦ rootCoef_le_highest hθ γ i
  have hm := fun i ↦ one_le_rootCoef_highest hθ i
  have hpos := fun i ↦ rootCoef_nonneg base hγ i
  have hne0 : ¬∀ i, rootCoef base γ i = 0 := fun h ↦ by
    have := (base.isPos_iff (i := γ)).mp hγ
    rw [height_eq_sum_rootCoef base γ] at this
    simp [h] at this
  have hneθ : ¬∀ i, rootCoef base γ i = rootCoef base θ i := fun h ↦
    hγθ (eq_of_rootCoef_eq base h)
  rcases lt_trichotomy d 0 with hd0 | rfl | hd0
  · refine absurd (fun i ↦ ?_) hne0
    have h1 := rootCoef_le_highest hθ δ i
    rw [hcoef] at h1
    have h2 := hm i
    have h3 := hpos i
    nlinarith
  · have : δ = γ := (rootSystem H).root.injective (by simpa using hroot)
    rw [this, startLevel_of_pos base hγ, sub_zero]
  · rcases (show d = 1 ∨ 2 ≤ d by omega) with rfl | hd2
    · rw [startLevel_of_not base, sub_self]
      intro hδ
      refine hneθ fun i ↦ ?_
      have h1 := rootCoef_nonneg base hδ i
      rw [hcoef] at h1
      have h2 := hle i
      omega
    · refine absurd (fun i ↦ ?_) hneθ
      have h1 := neg_rootCoef_highest_le hθ δ i
      rw [hcoef] at h1
      have h2 := hm i
      have h3 := hle i
      nlinarith

include hθ in
theorem IsLevelFunction.eq_startLevel (hq : IsLevelFunction q)
    (h1 : ∀ i : base.support, q i.1 ≤ 0) (h0 : 0 ≤ q θ) (β : H.root) :
    q β = startLevel base β := by
  let := (rootSystem H).indexNeg
  have hpos : ∀ γ, base.IsPos γ → q γ ≤ 0 := fun γ hγ ↦
    hγ.induction_on_add (p := fun γ ↦ q γ ≤ 0) (fun i hi ↦ h1 ⟨i, hi⟩) fun i j k hk hi hj ↦ by
      have := hq.add hk
      have := h1 ⟨j, hj⟩
      dsimp at this
      omega
  have hneg : ∀ n : ℕ, ∀ γ, base.IsPos γ → base.height θ - base.height γ = n → 0 ≤ q γ := by
    intro n
    induction n with
    | zero =>
      intro γ hγ hn
      by_cases hγθ : γ = θ
      · rwa [hγθ]
      · obtain ⟨i, δ, hδ⟩ := exists_add_simple hθ hγ hγθ
        have := base.height_add hδ
        have := hθ δ
        have := base.height_one_of_mem_support i.2
        omega
    | succ n ih =>
      intro γ hγ hn
      have hγθ : γ ≠ θ := fun h ↦ by rw [h] at hn; omega
      obtain ⟨i, δ, hδ⟩ := exists_add_simple hθ hγ hγθ
      have hh := base.height_add hδ
      have hi := base.height_one_of_mem_support i.2
      have := ih δ (hγ.add (base.isPos_of_mem_support i.2) hδ) (by omega)
      have := hq.add hδ
      have := h1 i
      omega
  have hge : ∀ γ, base.IsPos γ → 0 ≤ q γ := fun γ hγ ↦
    hneg (base.height θ - base.height γ).toNat γ hγ (by have := hθ γ; omega)
  by_cases hβ : base.IsPos β
  · rw [startLevel_of_pos base hβ]
    exact le_antisymm (hpos β hβ) (hge β hβ)
  · have hβ' := (RootPairing.Base.IsPos.neg_iff_not base β).mpr hβ
    rw [startLevel_of_not base hβ]
    have := hq.neg (α := β) (BelavinDrinfeldTriple.root_neg β)
    have := hpos _ hβ'
    have := hge _ hβ'
    omega

include hθ in
/-- An automorphism preserving the Cartan subalgebra and a shift of the levels carry a positive
system to the standard one. -/
theorem exists_standard_level (hq : IsLevelFunction q) :
    ∃ (φ : g ≃ₗ⁅K⁆ g) (e : H ≃ₗ[K] H) (t : H), (∀ x : H, φ x = (e x : g)) ∧
      ∀ β : H.root, ∃ β' : H.root, (∀ x, β'.1 (e x) = β.1 x) ∧
        ((q β - startLevel base β' : ℤ) : K) = β.1 t := by
  classical
  induction hM : ∑ β : H.root, (q β - startLevel base β).toNat using Nat.strong_induction_on
    generalizing q with
  | _ M ih =>
    by_cases hend : (∀ i : base.support, q i.1 ≤ 0) ∧ 0 ≤ q θ
    · refine ⟨1, LinearEquiv.refl K H, 0, fun x ↦ rfl, fun β ↦ ⟨β, fun x ↦ rfl, ?_⟩⟩
      simp [hq.eq_startLevel hθ hend.1 hend.2 β]
    · have step : ∀ (α : H.root) (c : H.root → ℤ) (u : H), (∀ β : H.root, (c β : K) = β.1 u) →
          ∑ β, (q β - (c ((rootSystem H).reflectionPerm α β) +
            startLevel base ((rootSystem H).reflectionPerm α β))).toNat < M →
          ∃ (φ : g ≃ₗ⁅K⁆ g) (e : H ≃ₗ[K] H) (t : H), (∀ x : H, φ x = (e x : g)) ∧
            ∀ β : H.root, ∃ β' : H.root, (∀ x, β'.1 (e x) = β.1 x) ∧
              ((q β - startLevel base β' : ℤ) : K) = β.1 t := by
        intro α c u hc hlt
        obtain ⟨φ, e, t, hφ, hβ⟩ := ih _ hlt (hq.comp_reflection α hc) (by
          rw [← Equiv.sum_comp ((rootSystem H).reflectionPerm α)
            fun β ↦ (q ((rootSystem H).reflectionPerm α β) - c β - startLevel base β).toNat]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          rw [RootPairing.reflectionPerm_self]
          omega)
        obtain ⟨φ₀, hφ₀, -⟩ := exists_lieEquiv_reflection α
        have ha2 : α.1 (coroot α.1) = 2 := root_apply_coroot (H.isNonZero_coe_root α)
        let s : H ≃ₗ[K] H :=
          Module.reflection (x := coroot α.1) (f := Weight.toLinear K H g α.1) ha2
        have hs : ∀ y, s y = y - α.1 y • coroot α.1 := fun y ↦ Module.reflection_apply y ha2
        refine ⟨φ₀.trans φ, s.trans e, s (t + u), fun x ↦ ?_, fun β ↦ ?_⟩
        · rw [LieEquiv.trans_apply, hφ₀, LinearEquiv.trans_apply, ← hφ, hs]
          rfl
        · set γ := (rootSystem H).reflectionPerm α β with hγ
          obtain ⟨β', h1, h2⟩ := hβ γ
          have hγs : ∀ y, γ.1 y = β.1 (s y) := by
            intro y
            have := LinearMap.congr_fun ((rootSystem H).root_reflectionPerm α β) y
            rw [RootPairing.reflection_apply] at this
            rw [hs, map_sub, map_smul, smul_eq_mul]
            change γ.1 y = _ at this
            rw [this]
            change β.1 y - β.1 (coroot α.1) * α.1 y = _
            ring
          have hinv : ∀ y, s (s y) = y := fun y ↦ Module.involutive_reflection ha2 y
          refine ⟨β', fun x ↦ ?_, ?_⟩
          · rw [LinearEquiv.trans_apply, h1, hγs, hinv]
          · have hu : (c γ : K) = β.1 (s u) := by rw [hc, hγs]
            have ht : γ.1 t = β.1 (s t) := hγs t
            rw [map_add, map_add, ← hu, ← ht, ← h2]
            have hqq : q ((rootSystem H).reflectionPerm α γ) = q β := by
              rw [hγ, RootPairing.reflectionPerm_self]
            push_cast [hqq]
            ring
      let := (rootSystem H).indexNeg
      rw [not_and_or] at hend
      rcases hend with hend | hend
      · push Not at hend
        obtain ⟨i, hi⟩ := hend
        refine step i.1 0 0 (fun β ↦ by simp) ?_
        rw [← hM]
        have hself : startLevel base ((rootSystem H).reflectionPerm i.1 i.1) = 1 := by
          rw [← RootPairing.indexNeg_neg,
            startLevel_neg base (α := i.1) (BelavinDrinfeldTriple.root_neg i.1),
            startLevel_of_pos base (base.isPos_of_mem_support i.2)]
          norm_num
        refine Finset.sum_lt_sum (fun β _ ↦ ?_) ⟨i.1, Finset.mem_univ _, ?_⟩
        · by_cases h1 : β = i.1
          · subst h1
            rw [hself, startLevel_of_pos base (base.isPos_of_mem_support i.2)]
            simp
          by_cases h2 : β = -i.1
          · have := hq.neg (α := i.1) (BelavinDrinfeldTriple.root_neg i.1)
            subst h2
            rw [RootPairing.indexNeg_neg] at this ⊢
            rw [RootPairing.reflectionPerm_self, hself,
              startLevel_of_pos base (base.isPos_of_mem_support i.2)]
            simp only [Pi.zero_apply, zero_add]
            omega
          · suffices startLevel base ((rootSystem H).reflectionPerm i.1 β) = startLevel base β by
              simp [this]
            by_cases hβ : base.IsPos β
            · rw [startLevel_of_pos base hβ,
                startLevel_of_pos base (hβ.reflectionPerm i.2 h1)]
            · have hn := ((RootPairing.Base.IsPos.neg_iff_not base β).mpr hβ).reflectionPerm i.2
                (fun h ↦ h2 (by rw [← h, neg_neg]))
              have h3 := startLevel_neg base (α := (rootSystem H).reflectionPerm i.1 β)
                (β := (rootSystem H).reflectionPerm i.1 (-β)) (by
                  rw [RootPairing.root_reflectionPerm, RootPairing.root_reflectionPerm,
                    BelavinDrinfeldTriple.root_neg, map_neg])
              rw [startLevel_of_pos base hn] at h3
              rw [startLevel_of_not base hβ]
              omega
        · rw [hself, startLevel_of_pos base (base.isPos_of_mem_support i.2)]
          simp; omega
      · push Not at hend
        choose c hc using fun β : H.root ↦ exists_pairing_int β θ
        refine step θ c (coroot θ.1) hc ?_
        rw [← hM]
        have hθpos := isPos_of_forall_height_le hθ
        have hnegθ := BelavinDrinfeldTriple.root_neg (H := H) θ
        have hcθ : c θ = 2 := Int.cast_injective (α := K)
          (by rw [hc, root_apply_coroot (H.isNonZero_coe_root θ)]; norm_num)
        have hcs : ∀ β, c ((rootSystem H).reflectionPerm θ β) = -c β := by
          intro β
          refine Int.cast_injective (α := K) ?_
          push_cast
          have := LinearMap.congr_fun ((rootSystem H).root_reflectionPerm θ β) (coroot θ.1)
          rw [RootPairing.reflection_apply] at this
          change _ = β.1 (coroot θ.1) - β.1 (coroot θ.1) * θ.1 (coroot θ.1) at this
          rw [hc, hc]
          refine this.trans ?_
          rw [root_apply_coroot (H.isNonZero_coe_root θ)]
          ring
        have hcn : c (-θ) = -2 := by rw [RootPairing.indexNeg_neg, hcs, hcθ]
        have hsl : startLevel base (-θ) = 1 := by
          rw [startLevel_neg base hnegθ, startLevel_of_pos base hθpos]; norm_num
        have hqn := hq.neg hnegθ
        have hsn : (rootSystem H).reflectionPerm θ (-θ) = θ := by
          rw [RootPairing.indexNeg_neg, RootPairing.reflectionPerm_self]
        refine Finset.sum_lt_sum (fun β _ ↦ ?_) ⟨-θ, Finset.mem_univ _, ?_⟩
        · by_cases h1 : β = θ
          · rw [h1, ← RootPairing.indexNeg_neg, hsl, hcn, startLevel_of_pos base hθpos]
            omega
          by_cases h2 : β = -θ
          · rw [h2, hsn, hcθ, startLevel_of_pos base hθpos, hsl]
            omega
          · have := startLevel_reflection_highest hθ h1
              (fun h ↦ h2 ((rootSystem H).root.injective (h.trans hnegθ.symm))) (hc β)
            have := hcs β
            omega
        · rw [hsn, hcθ, startLevel_of_pos base hθpos, hsl]
          omega

end LieAlgebra.IsKilling

end
