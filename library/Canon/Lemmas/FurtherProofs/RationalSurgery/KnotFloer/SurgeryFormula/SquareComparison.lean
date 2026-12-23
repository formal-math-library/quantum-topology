/-
A twisted triangle and a naturality square give the kernel form of the surgery formula.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.TwistedClass
import Canon.Lemmas.KnotFloer.SurgeryFormula.WeightedNaturality
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.PlusComparison

/-!
# Reading the second map at another basepoint

The twisted triangle has its second map read at the basepoint of the surgery; the comparisons
with `A⁺` and `B⁺` use the counts of the moved diagram, read at the first basepoint of the knot.
A naturality square whose two maps are bijective on hat homology identifies the two cones on the
levels below `n`, so the triangle and the comparisons give the kernel of `U ^ n` in the window.

## Main results

* `KnotFloer.SurgeryFormula.exists_window_equiv_of_square`: the kernels agree.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.ConeTails FloerAnalysis.FlavourLevels
  FurtherProofs.RationalSurgery.FloerAnalysis.GradedTower
open scoped Polynomial

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- Counts that square to zero on the levels `i ≥ 0` square to zero at each multiplicity. -/
theorem convolve_eq_zero_of_plus {X : Type*} [Finite X] {c : X → X → ℤ → ZMod 2}
    (hneg : ∀ x y k, k < 0 → c x y k = 0)
    (hsq : ∀ v, levelDifferential c Flavour.plus.levels
      (levelDifferential c Flavour.plus.levels v) = 0) (x y : X) (j : ℤ) :
    convolve c c x y j = 0 := by
  rcases lt_or_ge j 0 with hj | hj
  · exact convolve_of_neg _ _ _ _ hj
  · have hord : Set.OrdConnected Flavour.plus.levels := ordConnected_levels _
    have hbdd : BddBelow Flavour.plus.levels := ⟨0, fun _ h => h⟩
    have hcc : ∀ x y k, k < 0 → convolve c c x y k = 0 := fun x y k hk => convolve_of_neg _ _ _ _ hk
    have h := DFunLike.congr_fun (hsq (single (x, ⟨j, hj⟩) 1))
      (y, (⟨0, le_refl (0 : ℤ)⟩ : Flavour.plus.levels))
    rw [show levelDifferential c Flavour.plus.levels = levelMap c Flavour.plus.levels from rfl,
      ← LinearMap.comp_apply, levelMap_comp_of_bddBelow hbdd hneg hneg,
      levelMap_single_apply (isSummable_of_bddBelow hcc hbdd), one_mul] at h
    simpa using h

variable {G : Type*} {C : KnotComplex G} {G₁ G₂ G₀ X₂ XQ : Type*} [Finite G₁] [Finite G₂]
  [Finite G₀] [Finite X₂] [Finite XQ] {c₀ : G₀ → G₀ → ℤ → ZMod 2} {c₂ : G₂ → G₂ → ℤ → ZMod 2}
  {lab : G₂ → ℤ} {fv fh : G₂ → G₀ → ℤ → ZMod 2} {m : ℕ} [NeZero m] {step : ℤ}
  {gr' : G₂ ⊕ G₀ × ZMod m → ℤ} {hC : HasFlipEquivalence C} {s sh : ℤ → ℤ} {c M N' a : ℤ}
  {Φ : ∀ k, ({x // lab x = k} × Flavour.plus.levels →₀ ZMod 2) →ₗ[ZMod 2]
    (aComplex C (s k)).Chain}
  {Φ₀ : (G₀ × Flavour.plus.levels →₀ ZMod 2) ≃ₗ[ZMod 2] (bComplex C).Chain}
  {Kv Kh : ∀ k, ({x // lab x = k} × Flavour.plus.levels →₀ ZMod 2) →ₗ[ZMod 2]
    (bComplex C).Chain}
  {c₁ : G₁ → G₁ → ℤ → ZMod 2} {M₁ : G₁ → ℤ} {g : G₁ ⊕ XQ ≃ X₂} {b₂ : X₂ → X₂ → ℤ → ZMod 2}
  {bQ : XQ → XQ → ℤ → ZMod 2} {f₁ : G₁ → X₂ → ℤ → ZMod 2} {f₂ : X₂ → XQ → ℤ → ZMod 2}
  {Hn : G₁ → XQ → ℤ → ZMod 2} {P : Type*} [LinearOrder P] {A : X₂ → P}
  {gm : X₂ → G₂ → ℤ → ZMod 2} {km : XQ → G₀ × ZMod m → ℤ → ZMod 2}
  {Hs : X₂ → G₀ × ZMod m → ℤ → ZMod 2}

/-- **The kernel form of the surgery formula through a naturality square.**  A twisted triangle
below the level `n`, a square from its cone to the cone read at the first basepoint with both maps
bijective on hat homology, and the comparisons of that cone with `A⁺` and `B⁺` give the kernel of
`U ^ n` in the window. -/
theorem exists_window_equiv_of_square (H₁ : IsGradedBy c₁ M₁)
    (hsq₁ : ∀ v, levelDifferential c₁ Flavour.plus.levels
      (levelDifferential c₁ Flavour.plus.levels v) = 0) {n : ℕ} (hn : 0 < n)
    (T : IsTwistedTriangle {j : ℤ | j < (n : ℤ)} g c₁ b₂ bQ f₁ f₂ Hn A)
    {gr₀ : X₂ ⊕ XQ → ℤ} (hgr₀ : IsGradedBy (coneCoeff b₂ bQ f₂) gr₀)
    {d : ℤ} (hlead : ∀ x, gr₀ (Sum.inl (g (Sum.inl x))) = M₁ x + d)
    (S : IsNaturalitySquare {j : ℤ | j < (n : ℤ)} b₂ bQ f₂ c₂ (copiesCoeff c₀ m)
      (splitCoeff lab fv fh m step) gm km Hs)
    (hgm : IsHatBijective b₂ c₂ gm) (hkm : IsHatBijective bQ (copiesCoeff c₀ m) km) {d' : ℤ}
    (hdeg : ∀ p q j, squareCoeff gm km Hs p q j ≠ 0 → gr' q = gr₀ p + 2 * j + d')
    (hgr' : IsGradedBy (coneCoeff c₂ (copiesCoeff c₀ m) (splitCoeff lab fv fh m step)) gr')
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
  classical
  have hneg₂ : ∀ x y k, k < 0 → c₂ x y k = 0 := fun x y k hk => by
    simpa [coneCoeff] using S.neg_target (Sum.inl x) (Sum.inl y) k hk
  have hneg₀ : ∀ x y k, k < 0 → c₀ x y k = 0 := fun x y k hk => by
    simpa [coneCoeff, copiesCoeff] using S.neg_target (Sum.inr (x, 0)) (Sum.inr (y, 0)) k hk
  -- each label and each copy squares to zero, so the whole target does
  have hc₂sq : ∀ x y j, convolve c₂ c₂ x y j = 0 := by
    intro x y j
    have hkeep : KeepsClass (Subtype.val : {z // lab z = lab x} → G₂) Subtype.val c₂ :=
      fun z w i h => ⟨⟨w, (hc₂ _ w i h).symm.trans z.2⟩, rfl⟩
    by_cases hy : lab y = lab x
    · have := convolve_eq_zero_of_plus (c := fun z w : {z // lab z = lab x} => c₂ z w)
        (fun z w => hneg₂ z w) (hsq₂ (lab x) (hlab x)) ⟨x, rfl⟩ ⟨y, hy⟩ j
      exact (convolve_comapCoeff (μ := Subtype.val) Subtype.val_injective c₂ hkeep ⟨x, rfl⟩
        ⟨y, hy⟩ j).symm.trans this
    · refine finsum_eq_zero_of_forall_eq_zero fun z => Finset.sum_eq_zero fun i _ => ?_
      by_contra h
      exact hy ((hc₂ _ _ _ (right_ne_zero_of_mul h)).symm.trans
        (hc₂ _ _ _ (left_ne_zero_of_mul h)).symm)
  have hc₀sq : ∀ p q j, convolve (copiesCoeff c₀ m) (copiesCoeff c₀ m) p q j = 0 := by
    rintro ⟨x, t⟩ ⟨y, t'⟩ j
    by_cases ht : t = t'
    · subst ht
      have hkeep : KeepsClass (fun z : G₀ => (z, t)) (fun z : G₀ => (z, t)) (copiesCoeff c₀ m) :=
        fun z w i h => ⟨w.1, Prod.ext rfl (by
          by_contra he
          exact h (if_neg he))⟩
      have e : comapCoeff (fun z : G₀ => (z, t)) (fun z : G₀ => (z, t)) (copiesCoeff c₀ m) = c₀ :=
        funext fun z => funext fun w => funext fun i => by simp [comapCoeff, copiesCoeff]
      rw [← convolve_comapCoeff (μ := fun z : G₀ => (z, t)) (fun _ _ h => congrArg Prod.fst h)
        (copiesCoeff c₀ m) hkeep x y j, e]
      exact convolve_eq_zero_of_plus hneg₀ hsq₀ x y j
    · refine finsum_eq_zero_of_forall_eq_zero fun z => Finset.sum_eq_zero fun i _ => ?_
      simp only [copiesCoeff]
      split_ifs with h₁ h₂
      · exact absurd (h₁.trans h₂) ht
      all_goals simp
  have hD : ∀ i ∈ Set.Ico (0 : ℤ) n, ∀ j ∈ Set.Ico (0 : ℤ) n, i - j ∈ {j : ℤ | j < (n : ℤ)} :=
    fun i hi j hj => show i - j < (n : ℤ) by linarith [hi.2, hj.1]
  have hsqT := coneDifferential_sq_of_convolve bddBelow_Ico hD hneg₂
    (fun p q k hk => by simp [copiesCoeff, hneg₀ _ _ k hk])
    (fun x q k hk => by simp [splitCoeff, hnegv _ _ k hk, hnegh _ _ k hk])
    (fun x y j _ => hc₂sq x y j) (fun p q j _ => hc₀sq p q j) S.comm_target
  refine exists_window_equiv_of_plusCone H₁ hsq₁ S.neg_target
    (fun z => LinearMap.congr_fun hsqT z) hgr'
    (hasRelativelyGradedEquiv_trans
      (T.hasRelativelyGradedEquiv bddBelow_Ico hD M₁ gr₀ d
        (fun x y i _ j _ h => by have := H₁.degree_eq x y _ h; omega)
        (fun x y i _ j _ h => by have := hgr₀.degree_eq x y _ h; omega) hlead)
      (S.hasRelativelyGradedEquiv hD bddBelow_Ico (show (0 : ℤ) < n by omega)
        (T.cone_differential_sq bddBelow_Ico hD) hsqT hgm hkm gr₀ gr' d'
        (fun x y i _ j _ h => by have := hgr₀.degree_eq x y _ h; omega)
        (fun x y i _ j _ h => by have := hgr'.degree_eq x y _ h; omega)
        (fun x y i _ j _ h => by have := hdeg x y _ h; omega)))
    hlab hsq₂ hsq₀ hc₂ hnegv hnegh hsh hwin hMa hNa h₂ h₃ hv hh hfh hfv W

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula
