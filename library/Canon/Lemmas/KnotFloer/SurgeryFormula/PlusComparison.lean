/-
The comparison of a cyclic cone with a window from isomorphisms of the plus complexes.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.CyclicLevels

/-!
# Comparisons on the levels `i ≥ 0`

The large surgery theorem identifies the plus complex of each label with `A⁺ₛ` and that of a copy
with `B⁺`, with the maps agreeing with `v` and `h` up to homotopies commuting with `U`.  These
restrict to the kernels of every power of `U`, and so do maps bijective on the plus homology.  So
the twisted triangle gives the kernel form of the surgery formula at `n` from statements on the
levels `i ≥ 0` and the vanishing of one map below the level `n` on each far label.

## Main definitions

* `KnotFloer.SurgeryFormula.IsPlusComparison`: the identifications on the levels `i ≥ 0`.

## Main results

* `KnotFloer.SurgeryFormula.quasiIso_levels_of_plus`: quasi-isomorphisms restrict to levels.
* `KnotFloer.SurgeryFormula.IsPlusComparison.isWindowComparison`: those on the levels below `n`.
* `KnotFloer.SurgeryFormula.exists_window_equiv_of_plusCone`: the kernels agree, given the cone.
* `KnotFloer.SurgeryFormula.exists_window_equiv_of_plus`: the kernels agree.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.ConeTails FloerAnalysis.FlavourLevels
  FloerAnalysis.GradedTower
open scoped Polynomial

namespace KnotFloer.SurgeryFormula

section Restriction

variable {X Y : Type*} [Finite X] [Finite Y] {cX : X → X → ℤ → ZMod 2} {MX : X → ℤ}
  {cY : Y → Y → ℤ → ZMod 2} {MY : Y → ℤ} {f : X → Y → ℤ → ZMod 2}

/-- **A quasi-isomorphism of plus complexes restricts to the levels below `n`.** -/
theorem quasiIso_levels_of_plus (HX : IsGradedBy cX MX) (HY : IsGradedBy cY MY)
    (hsqX : ∀ v, levelDifferential cX Flavour.plus.levels
      (levelDifferential cX Flavour.plus.levels v) = 0)
    (hsqY : ∀ v, levelDifferential cY Flavour.plus.levels
      (levelDifferential cY Flavour.plus.levels v) = 0)
    (hneg : ∀ x y k, k < 0 → f x y k = 0)
    (hfd : ∀ v, levelMap f Flavour.plus.levels (levelDifferential cX Flavour.plus.levels v) =
      levelDifferential cY Flavour.plus.levels (levelMap f Flavour.plus.levels v))
    (hinj : ∀ v, levelDifferential cX Flavour.plus.levels v = 0 →
      levelMap f Flavour.plus.levels v ∈
          LinearMap.range (levelDifferential cY Flavour.plus.levels) →
        v ∈ LinearMap.range (levelDifferential cX Flavour.plus.levels))
    (hsurj : ∀ w, levelDifferential cY Flavour.plus.levels w = 0 →
      ∃ v, levelDifferential cX Flavour.plus.levels v = 0 ∧
        levelMap f Flavour.plus.levels v - w ∈
          LinearMap.range (levelDifferential cY Flavour.plus.levels))
    (n : ℕ) :
    (∀ u, levelDifferential cX (Set.Ico (0 : ℤ) n) u = 0 →
      levelMap f (Set.Ico (0 : ℤ) n) u ∈
          LinearMap.range (levelDifferential cY (Set.Ico (0 : ℤ) n)) →
        u ∈ LinearMap.range (levelDifferential cX (Set.Ico (0 : ℤ) n))) ∧
    ∀ w, levelDifferential cY (Set.Ico (0 : ℤ) n) w = 0 →
      ∃ u, levelDifferential cX (Set.Ico (0 : ℤ) n) u = 0 ∧
        levelMap f (Set.Ico (0 : ℤ) n) u - w ∈
          LinearMap.range (levelDifferential cY (Set.Ico (0 : ℤ) n)) := by
  have hord : Set.OrdConnected Flavour.plus.levels := ordConnected_levels _
  have hbdd : BddBelow Flavour.plus.levels := ⟨0, fun _ h => h⟩
  obtain ⟨hi, hs⟩ := delta_quasiIso (isPlusComplex_levels HX hsqX) (isPlusComplex_levels HY hsqY)
    (levelMap f Flavour.plus.levels) hfd
    (fun v => (LinearMap.congr_fun
      (lowerLevel_levelMap_of_ordConnected hbdd hneg) v).symm) hinj hsurj n
  have hdX : ∀ u, levelIncl X n (levelDifferential cX (Set.Ico (0 : ℤ) n) u) =
      levelDifferential cX Flavour.plus.levels (levelIncl X n u) :=
    levelIncl_levelMap HX.eq_zero_of_neg n
  have hdY : ∀ u, levelIncl Y n (levelDifferential cY (Set.Ico (0 : ℤ) n) u) =
      levelDifferential cY Flavour.plus.levels (levelIncl Y n u) :=
    levelIncl_levelMap HY.eq_zero_of_neg n
  have hkX := pow_eq_zero_iff_levelIncl
    (LinearEquiv.refl (ZMod 2) (X × Flavour.plus.levels →₀ ZMod 2))
    (U' := lowerLevel (ZMod 2) X Flavour.plus.levels) (fun _ => rfl) n
  have hkY := pow_eq_zero_iff_levelIncl
    (LinearEquiv.refl (ZMod 2) (Y × Flavour.plus.levels →₀ ZMod 2))
    (U' := lowerLevel (ZMod 2) Y Flavour.plus.levels) (fun _ => rfl) n
  have hX : Function.Injective (levelIncl X n) := mapDomain_injective (levelPlace_injective n)
  have hY : Function.Injective (levelIncl Y n) := mapDomain_injective (levelPlace_injective n)
  refine ⟨fun u hu hfu => ?_, fun w hw => ?_⟩
  · obtain ⟨z, hz⟩ := hfu
    obtain ⟨v, hv, hdv⟩ := hi (levelIncl X n u) ((hkX _).2 ⟨u, rfl⟩)
      (by rw [← hdX, hu, map_zero])
      ⟨levelIncl Y n z, (hkY _).2 ⟨z, rfl⟩,
        by rw [← hdY, hz, levelIncl_levelMap hneg]⟩
    obtain ⟨v', rfl⟩ := (hkX v).1 hv
    exact ⟨v', hX (by rw [hdX]; exact hdv)⟩
  · obtain ⟨v, hv, hdv, z, hz, hdz⟩ := hs (levelIncl Y n w) ((hkY _).2 ⟨w, rfl⟩)
      (by rw [← hdY, hw, map_zero])
    obtain ⟨v', rfl⟩ := (hkX v).1 hv
    obtain ⟨z', rfl⟩ := (hkY z).1 hz
    refine ⟨v', hX (by rw [hdX, map_zero]; exact hdv), z', hY ?_⟩
    rw [hdY, map_sub, levelIncl_levelMap hneg]
    exact hdz

end Restriction

variable {G : Type*} {C : KnotComplex G} {G₁ G₂ G₀ : Type*}

/-- The identifications on the levels `i ≥ 0` of the labels in `[M, N')` of the middle diagram
with `A⁺` and of the third diagram with `B⁺`: maps `Φ`, bijective on the window (a label outside
`[a, a + m + step)` has no generators), and `Φ₀`, of one degree `c`, commuting
with the differentials and with `U`, and homotopies `Kv`, `Kh` from `v`, `h` to the counted maps. -/
structure IsPlusComparison (hC : HasFlipEquivalence C) {s : ℤ → ℤ} (sh : ℤ → ℤ)
    (c₀ : G₀ → G₀ → ℤ → ZMod 2) (c₂ : G₂ → G₂ → ℤ → ZMod 2) (lab : G₂ → ℤ)
    (fv fh : G₂ → G₀ → ℤ → ZMod 2) {m : ℕ} (step : ℤ) (gr' : G₂ ⊕ G₀ × ZMod m → ℤ) (c M N' : ℤ)
    (Φ : ∀ k, ({x // lab x = k} × Flavour.plus.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (aComplex C (s k)).Chain)
    (Φ₀ : (G₀ × Flavour.plus.levels →₀ ZMod 2) ≃ₗ[ZMod 2] (bComplex C).Chain)
    (Kv Kh : ∀ k, ({x // lab x = k} × Flavour.plus.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (bComplex C).Chain) : Prop where
  /-- The labels map bijectively. -/
  Φ_bijective : ∀ k ∈ Set.Ico M N', Function.Bijective (Φ k)
  /-- The labels map by chain maps. -/
  Φ_comm : ∀ k ∈ Set.Ico M N', ∀ u,
    Φ k (levelDifferential (fun x y : {x // lab x = k} => c₂ x y) Flavour.plus.levels u) =
      (aComplex C (s k)).differential (Φ k u)
  /-- They commute with `U`. -/
  Φ_U : ∀ k ∈ Set.Ico M N', ∀ u, Φ k (lowerLevel (ZMod 2) _ Flavour.plus.levels u) =
    (aComplex C (s k)).U (Φ k u)
  /-- The copy maps by a chain map. -/
  Φ₀_comm : ∀ u, Φ₀ (levelDifferential c₀ Flavour.plus.levels u) =
    (bComplex C).differential (Φ₀ u)
  /-- It commutes with `U`. -/
  Φ₀_U : ∀ u, Φ₀ (lowerLevel (ZMod 2) G₀ Flavour.plus.levels u) = (bComplex C).U (Φ₀ u)
  /-- The first homotopy commutes with `U`. -/
  Kv_U : ∀ k ∈ Set.Ico M N', ∀ u, Kv k (lowerLevel (ZMod 2) _ Flavour.plus.levels u) =
    (bComplex C).U (Kv k u)
  /-- So does the second. -/
  Kh_U : ∀ k ∈ Set.Ico M N', ∀ u, Kh k (lowerLevel (ZMod 2) _ Flavour.plus.levels u) =
    (bComplex C).U (Kh k u)
  /-- The first map is `v` up to homotopy. -/
  v_homotopic : ∀ k ∈ Set.Ico M N', ∀ u, (verticalMap C (s k)).1 (Φ k u) +
      Φ₀ (levelMap (fun x : {x // lab x = k} => fv x) Flavour.plus.levels u) =
    Kv k (levelDifferential (fun x y : {x // lab x = k} => c₂ x y) Flavour.plus.levels u) +
      (bComplex C).differential (Kv k u)
  /-- The second is `h` up to homotopy. -/
  h_homotopic : ∀ k ∈ Set.Ico M N', ∀ u, (horizontalMap C (s k) hC).1 (Φ k u) +
      Φ₀ (levelMap (fun x : {x // lab x = k} => fh x) Flavour.plus.levels u) =
    Kh k (levelDifferential (fun x y : {x // lab x = k} => c₂ x y) Flavour.plus.levels u) +
      (bComplex C).differential (Kh k u)
  /-- The labels keep the degrees up to `c`. -/
  Φ_degree : ∀ k ∈ Set.Ico M N', IsHomogeneous
    (levelDegree fun x : {x // lab x = k} => gr' (Sum.inl x.1))
    (fun q => shiftGrading C s sh (Sum.inl ⟨k, q⟩)) c (Φ k)
  /-- So do the copies. -/
  Φ₀_degree : ∀ t ∈ Set.Ico (M + step) N', IsHomogeneous
    (levelDegree fun y : G₀ => gr' (Sum.inr (y, (t : ZMod m))))
    (fun q => shiftGrading C s sh (Sum.inr (t, q))) c Φ₀.toLinearMap
  /-- So does the first homotopy. -/
  Kv_degree : ∀ k ∈ Set.Ico M N', IsHomogeneous
    (levelDegree fun x : {x // lab x = k} => gr' (Sum.inl x.1))
    (fun q => shiftGrading C s sh (Sum.inr (k, q))) c (Kv k)
  /-- So does the second. -/
  Kh_degree : ∀ k ∈ Set.Ico M N', IsHomogeneous
    (levelDegree fun x : {x // lab x = k} => gr' (Sum.inl x.1))
    (fun q => shiftGrading C s sh (Sum.inr (k + step, q))) c (Kh k)

/-- A homogeneous map on the levels `i ≥ 0` is homogeneous on those below `n`. -/
theorem isHomogeneous_comp_levelIncl {X B : Type*} {M₀ : X → ℤ} {gr : B → ℤ} {c : ℤ}
    {f : (X × Flavour.plus.levels →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2)}
    (hf : IsHomogeneous (levelDegree M₀) gr c f) (n : ℕ) :
    IsHomogeneous (levelDegree M₀) gr c (f ∘ₗ levelIncl X n) := fun p q hq => by
  refine hf (levelPlace X n p) q ?_
  simpa [levelIncl] using hq

variable [Finite G₂] [Finite G₀] {c₀ : G₀ → G₀ → ℤ → ZMod 2} {c₂ : G₂ → G₂ → ℤ → ZMod 2}
  {lab : G₂ → ℤ} {fv fh : G₂ → G₀ → ℤ → ZMod 2} {m : ℕ} {step : ℤ}
  {gr' : G₂ ⊕ G₀ × ZMod m → ℤ} {hC : HasFlipEquivalence C} {s sh : ℤ → ℤ} {c M N' a : ℤ}
  {Φ : ∀ k, ({x // lab x = k} × Flavour.plus.levels →₀ ZMod 2) →ₗ[ZMod 2]
    (aComplex C (s k)).Chain}
  {Φ₀ : (G₀ × Flavour.plus.levels →₀ ZMod 2) ≃ₗ[ZMod 2] (bComplex C).Chain}
  {Kv Kh : ∀ k, ({x // lab x = k} × Flavour.plus.levels →₀ ZMod 2) →ₗ[ZMod 2]
    (bComplex C).Chain}

/-- **The comparison on the levels below `n`.** -/
theorem IsPlusComparison.isWindowComparison
    (W : IsPlusComparison hC sh c₀ c₂ lab fv fh step gr' c M N' Φ Φ₀ Kv Kh)
    (hneg₂ : ∀ x y k, k < 0 → c₂ x y k = 0) (hneg₀ : ∀ x y k, k < 0 → c₀ x y k = 0)
    (hnegv : ∀ x y k, k < 0 → fv x y k = 0) (hnegh : ∀ x y k, k < 0 → fh x y k = 0) (n : ℕ) :
    IsWindowComparison hC sh (levelCone c₀ c₂ lab fv fh m step (Set.Ico (0 : ℤ) n) gr' a) n c M N'
      (fun k => Φ k ∘ₗ levelIncl _ n) (Φ₀.toLinearMap ∘ₗ levelIncl G₀ n)
      (fun k => Kv k ∘ₗ levelIncl _ n) fun k => Kh k ∘ₗ levelIncl _ n := by
  refine ⟨fun k hk u => ?_, fun k hk u => ?_, fun k hk => (W.Φ_bijective k hk).1.comp
      (mapDomain_injective (levelPlace_injective n)),
    fun k hk => pow_eq_zero_iff_levelIncl (LinearEquiv.ofBijective (Φ k) (W.Φ_bijective k hk))
      (W.Φ_U k hk) n, fun u => ?_, fun u => ?_,
    Φ₀.injective.comp (mapDomain_injective (levelPlace_injective n)),
    pow_eq_zero_iff_levelIncl Φ₀ W.Φ₀_U n, fun k hk u => ?_,
    fun k hk u => ?_, fun k hk u => ?_, fun k hk u => ?_,
    fun k hk => isHomogeneous_comp_levelIncl (W.Φ_degree k hk) n,
    fun t ht => isHomogeneous_comp_levelIncl (W.Φ₀_degree t ht) n,
    fun k hk => isHomogeneous_comp_levelIncl (W.Kv_degree k hk) n,
    fun k hk => isHomogeneous_comp_levelIncl (W.Kh_degree k hk) n⟩ <;>
    simp only [levelCone, LinearMap.comp_apply, LinearEquiv.coe_coe]
  · exact (congrArg (Φ k) (levelIncl_levelMap
      (c := fun x y : {x // lab x = k} => c₂ x y) (fun x y => hneg₂ x y) n u)).trans
      (W.Φ_comm k hk _)
  · rw [levelIncl_lowerLevel, W.Φ_U k hk]
  · exact (congrArg Φ₀ (levelIncl_levelMap hneg₀ n u)).trans (W.Φ₀_comm _)
  · rw [levelIncl_lowerLevel, W.Φ₀_U]
  · rw [levelIncl_lowerLevel, W.Kv_U k hk]
  · rw [levelIncl_lowerLevel, W.Kh_U k hk]
  · rw [levelIncl_levelMap (c := fun x : {x // lab x = k} => fv x) (fun x y => hnegv x y)]
    refine (W.v_homotopic k hk _).trans (congrArg (· + _) (congrArg (Kv k) ?_))
    exact (levelIncl_levelMap
      (c := fun x y : {x // lab x = k} => c₂ x y) (fun x y => hneg₂ x y) n u).symm
  · rw [levelIncl_levelMap (c := fun x : {x // lab x = k} => fh x) (fun x y => hnegh x y)]
    refine (W.h_homotopic k hk _).trans (congrArg (· + _) (congrArg (Kh k) ?_))
    exact (levelIncl_levelMap
      (c := fun x y : {x // lab x = k} => c₂ x y) (fun x y => hneg₂ x y) n u).symm

variable [NeZero m] [Finite G₁] {c₁ : G₁ → G₁ → ℤ → ZMod 2} {M₁ : G₁ → ℤ}
  {g : G₁ ⊕ G₀ × ZMod m ≃ G₂} {f₁ : G₁ → G₂ → ℤ → ZMod 2}
  {Hn : G₁ → G₀ × ZMod m → ℤ → ZMod 2} {Q : Type*} [LinearOrder Q] {A : G₂ → Q}

/-- A chain map of plus complexes of counts bijective on homology. -/
def IsPlusQuasiIso {X Y : Type*} (cX : X → X → ℤ → ZMod 2) (cY : Y → Y → ℤ → ZMod 2)
    (f : X → Y → ℤ → ZMod 2) : Prop :=
  (∀ v, levelMap f Flavour.plus.levels (levelDifferential cX Flavour.plus.levels v) =
      levelDifferential cY Flavour.plus.levels (levelMap f Flavour.plus.levels v)) ∧
    (∀ v, levelDifferential cX Flavour.plus.levels v = 0 →
      levelMap f Flavour.plus.levels v ∈
          LinearMap.range (levelDifferential cY Flavour.plus.levels) →
        v ∈ LinearMap.range (levelDifferential cX Flavour.plus.levels)) ∧
    ∀ w, levelDifferential cY Flavour.plus.levels w = 0 →
      ∃ v, levelDifferential cX Flavour.plus.levels v = 0 ∧
        levelMap f Flavour.plus.levels v - w ∈
          LinearMap.range (levelDifferential cY Flavour.plus.levels)

/-- **The kernel form of the surgery formula from an identification with the cone.**  Complexes
of the labels and of a copy on the levels `i ≥ 0`, comparisons with `A⁺` and `B⁺` on the window
and on each label outside one map zero below the level `n` and the other bijective on the plus
homology turn an identification with the cone on the levels below `n` into one with the kernel of
`U ^ n` in the window. -/
theorem exists_window_equiv_of_plusCone (H₁ : IsGradedBy c₁ M₁)
    (hsq₁ : ∀ v, levelDifferential c₁ Flavour.plus.levels
      (levelDifferential c₁ Flavour.plus.levels v) = 0) {n : ℕ}
    (hnegC : ∀ x y k, k < 0 →
      coneCoeff c₂ (copiesCoeff c₀ m) (splitCoeff lab fv fh m step) x y k = 0)
    (hsqC : ∀ z, (levelCone c₀ c₂ lab fv fh m step (Set.Ico (0 : ℤ) n) gr' a).δ
      ((levelCone c₀ c₂ lab fv fh m step (Set.Ico (0 : ℤ) n) gr' a).δ z) = 0)
    (hgr' : IsGradedBy (coneCoeff c₂ (copiesCoeff c₀ m) (splitCoeff lab fv fh m step)) gr')
    (hcone : HasRelativelyGradedEquiv (R := ZMod 2)
      (homologyPiece (lowerLevel (ZMod 2) G₁ (Set.Ico (0 : ℤ) n))
        (levelDifferential c₁ (Set.Ico (0 : ℤ) n)) (levelDegree M₁))
      (homologyPiece (levelCone c₀ c₂ lab fv fh m step (Set.Ico (0 : ℤ) n) gr' a).U
        (levelCone c₀ c₂ lab fv fh m step (Set.Ico (0 : ℤ) n) gr' a).δ
        (levelCone c₀ c₂ lab fv fh m step (Set.Ico (0 : ℤ) n) gr' a).gr))
    (hlab : ∀ x, lab x ∈ Set.Ico a (a + (m + step)))
    (hsq₂ : ∀ k ∈ Set.Ico a (a + (m + step)), ∀ v,
      levelDifferential (fun x y : {x // lab x = k} => c₂ x y) Flavour.plus.levels
        (levelDifferential (fun x y : {x // lab x = k} => c₂ x y) Flavour.plus.levels v) = 0)
    (hsq₀ : ∀ v, levelDifferential c₀ Flavour.plus.levels
      (levelDifferential c₀ Flavour.plus.levels v) = 0)
    (hc₂ : ∀ x y k, c₂ x y k ≠ 0 → lab x = lab y)
    (hnegv : ∀ x y k, k < 0 → fv x y k = 0) (hnegh : ∀ x y k, k < 0 → fh x y k = 0)
    (hsh : ∀ k, sh (k + step) = sh k + 2 * s k) (hwin : IsWindow C s step M N')
    (hMa : a ≤ M) (hNa : N' ≤ a + (m + step)) (h₂ : N' ≤ M + step + m) (h₃ : N' ≤ M + m)
    (hv : ∀ x, lab x < M → ∀ y, ∀ j < (n : ℤ), fv x y j = 0)
    (hh : ∀ x, N' ≤ lab x → ∀ y, ∀ j < (n : ℤ), fh x y j = 0)
    (hfh : ∀ k ∈ Set.Ico a M,
      IsPlusQuasiIso (fun x y : {x // lab x = k} => c₂ x y) c₀ fun x => fh x.1)
    (hfv : ∀ k ∈ Set.Ico N' (a + (m + step)),
      IsPlusQuasiIso (fun x y : {x // lab x = k} => c₂ x y) c₀ fun x => fv x.1)
    (W : IsPlusComparison hC sh c₀ c₂ lab fv fh step gr' c M N' Φ Φ₀ Kv Kh) :
    ∃ PW : IsPlusComplex (windowEnd (coneU C s) (window C s step M N'))
        (windowEnd (coneDifferential C hC s step) (window C s step M N'))
        (fun x : window C s step M N' => shiftGrading C s sh x),
      HasRelativelyGradedEquiv (R := ZMod 2)
        (deltaPiece (isPlusComplex_levels H₁ hsq₁).commute (levelDegree M₁) n)
        (deltaPiece PW.commute (fun x : window C s step M N' => shiftGrading C s sh x) n) := by
  have hneg₂ : ∀ x y k, k < 0 → c₂ x y k = 0 := fun x y k hk => by
    simpa [coneCoeff] using hnegC (Sum.inl x) (Sum.inl y) k hk
  have hneg₀ : ∀ x y k, k < 0 → c₀ x y k = 0 := fun x y k hk => by
    simpa [coneCoeff, copiesCoeff] using hnegC (Sum.inr (x, 0)) (Sum.inr (y, 0)) k hk
  have L₀ : (levelCone c₀ c₂ lab fv fh m step (Set.Ico (0 : ℤ) n) gr' a).IsLawful :=
    isLawful_levelCone bddBelow_Ico hlab hneg₂ hneg₀ hnegv hnegh hc₂
  have H₂ : ∀ k, IsGradedBy (fun x y : {x // lab x = k} => c₂ x y)
      fun x => gr' (Sum.inl x.1) := fun k =>
    ⟨fun x y => hneg₂ x y, fun x y j h => hgr'.degree_eq (Sum.inl x.1) (Sum.inl y.1) j
      (by simpa [coneCoeff] using h)⟩
  have H₀ : IsGradedBy c₀ fun y => gr' (Sum.inr (y, 0)) :=
    ⟨hneg₀, fun x y j h => hgr'.degree_eq (Sum.inr (x, 0)) (Sum.inr (y, 0)) j
      (by simpa [coneCoeff, copiesCoeff] using h)⟩
  have hfar : ∀ k ∈ (levelCone c₀ c₂ lab fv fh m step (Set.Ico (0 : ℤ) n) gr' a).far M N',
      k ∈ Set.Ico a (a + (m + step)) ∧
      ∃ f : {x // lab x = k} → G₀ → ℤ → ZMod 2, (∀ x y j, j < 0 → f x y j = 0) ∧
        IsPlusQuasiIso (fun x y : {x // lab x = k} => c₂ x y) c₀ f ∧
        (levelCone c₀ c₂ lab fv fh m step (Set.Ico (0 : ℤ) n) gr' a).matchedMap M k =
          levelMap f (Set.Ico (0 : ℤ) n) := by
    intro k hk
    obtain ⟨⟨hk₁, hk₂⟩, hk₃⟩ := CyclicCone.mem_of_mem_far hk
    change a ≤ k at hk₁
    change k < a + (m + step) at hk₂
    refine ⟨⟨hk₁, hk₂⟩, ?_⟩
    by_cases h : k < M
    · exact ⟨fun x => fh x.1, fun x y => hnegh x y, hfh k ⟨hk₁, h⟩, if_pos h⟩
    · exact ⟨fun x => fv x.1, fun x y => hnegv x y, hfv k ⟨by omega, hk₂⟩, if_neg h⟩
  refine exists_window_equiv_of_cone H₁ hsq₁ hnegC hsqC hgr' hcone L₀ hsh hwin hMa hNa h₂ h₃ hv hh
    (fun k hk u hu hfu => ?_) (fun k hk w hw => ?_)
    (W.isWindowComparison hneg₂ hneg₀ hnegv hnegh n)
  · obtain ⟨hk', f, hneg, ⟨hfd, hi, hs⟩, hf⟩ := hfar k hk
    rw [hf] at hfu
    exact (quasiIso_levels_of_plus (H₂ k) H₀ (hsq₂ k hk') hsq₀ hneg hfd hi hs n).1 u hu hfu
  · obtain ⟨hk', f, hneg, ⟨hfd, hi, hs⟩, hf⟩ := hfar k hk
    rw [hf]
    exact (quasiIso_levels_of_plus (H₂ k) H₀ (hsq₂ k hk') hsq₀ hneg hfd hi hs n).2 w hw


/-- **The kernel form of the surgery formula from the levels `i ≥ 0`.**  A twisted triangle with
labels in `[a, a + m + step)` below the level `n`, complexes of the labels and of a copy on the
levels `i ≥ 0`, comparisons with `A⁺` and `B⁺` on the window and on each label
outside one map zero below the level `n` and the other bijective on the plus homology give the
kernel of `U ^ n` in the window. -/
theorem exists_window_equiv_of_plus (H₁ : IsGradedBy c₁ M₁)
    (hsq₁ : ∀ v, levelDifferential c₁ Flavour.plus.levels
      (levelDifferential c₁ Flavour.plus.levels v) = 0) {n : ℕ}
    (T : IsTwistedTriangle {j : ℤ | j < (n : ℤ)} g c₁ c₂ (copiesCoeff c₀ m) f₁
      (splitCoeff lab fv fh m step) Hn A)
    (hgr' : IsGradedBy (coneCoeff c₂ (copiesCoeff c₀ m) (splitCoeff lab fv fh m step)) gr')
    {d : ℤ} (hlead : ∀ x, gr' (Sum.inl (g (Sum.inl x))) = M₁ x + d)
    (hlab : ∀ x, lab x ∈ Set.Ico a (a + (m + step)))
    (hsq₂ : ∀ k ∈ Set.Ico a (a + (m + step)), ∀ v,
      levelDifferential (fun x y : {x // lab x = k} => c₂ x y) Flavour.plus.levels
        (levelDifferential (fun x y : {x // lab x = k} => c₂ x y) Flavour.plus.levels v) = 0)
    (hsq₀ : ∀ v, levelDifferential c₀ Flavour.plus.levels
      (levelDifferential c₀ Flavour.plus.levels v) = 0)
    (hc₂ : ∀ x y k, c₂ x y k ≠ 0 → lab x = lab y)
    (hnegv : ∀ x y k, k < 0 → fv x y k = 0) (hnegh : ∀ x y k, k < 0 → fh x y k = 0)
    (hsh : ∀ k, sh (k + step) = sh k + 2 * s k) (hwin : IsWindow C s step M N')
    (hMa : a ≤ M) (hNa : N' ≤ a + (m + step)) (h₂ : N' ≤ M + step + m) (h₃ : N' ≤ M + m)
    (hv : ∀ x, lab x < M → ∀ y, ∀ j < (n : ℤ), fv x y j = 0)
    (hh : ∀ x, N' ≤ lab x → ∀ y, ∀ j < (n : ℤ), fh x y j = 0)
    (hfh : ∀ k ∈ Set.Ico a M,
      IsPlusQuasiIso (fun x y : {x // lab x = k} => c₂ x y) c₀ fun x => fh x.1)
    (hfv : ∀ k ∈ Set.Ico N' (a + (m + step)),
      IsPlusQuasiIso (fun x y : {x // lab x = k} => c₂ x y) c₀ fun x => fv x.1)
    (W : IsPlusComparison hC sh c₀ c₂ lab fv fh step gr' c M N' Φ Φ₀ Kv Kh) :
    ∃ PW : IsPlusComplex (windowEnd (coneU C s) (window C s step M N'))
        (windowEnd (coneDifferential C hC s step) (window C s step M N'))
        (fun x : window C s step M N' => shiftGrading C s sh x),
      HasRelativelyGradedEquiv (R := ZMod 2)
        (deltaPiece (isPlusComplex_levels H₁ hsq₁).commute (levelDegree M₁) n)
        (deltaPiece PW.commute (fun x : window C s step M N' => shiftGrading C s sh x) n) := by
  have hD : ∀ i ∈ Set.Ico (0 : ℤ) n, ∀ j ∈ Set.Ico (0 : ℤ) n, i - j ∈ {j : ℤ | j < (n : ℤ)} :=
    fun i hi j hj => show i - j < (n : ℤ) by linarith [hi.2, hj.1]
  exact exists_window_equiv_of_plusCone H₁ hsq₁ (coneCoeff_neg T.neg₂ T.negQ T.neg_second)
    (fun z => LinearMap.congr_fun (T.cone_differential_sq bddBelow_Ico hD) z) hgr'
    (T.hasRelativelyGradedEquiv bddBelow_Ico hD M₁ gr' d
      (fun x y i _ j _ h => by have := H₁.degree_eq x y _ h; omega)
      (fun x y i _ j _ h => by have := hgr'.degree_eq x y _ h; omega) hlead)
    hlab hsq₂ hsq₀ hc₂ hnegv hnegh hsh hwin hMa hNa h₂ h₃ hv hh hfh hfv W

end KnotFloer.SurgeryFormula
