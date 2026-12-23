/-
Contracting homotopies from matchings, and filtered homotopy inverses from acyclic cones.
-/
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Matchings with a degree and a level

Let an endomorphism of square zero of the free module on a basis lower a degree by one and not
raise a level, each degree having finitely many basis elements.  If the basis is matched in pairs
of one level, with coefficient one and with every other coefficient going strictly down in a
rank, the complex has a contracting homotopy that raises the degree by one and does not raise
the level.  Applied to a cone, this gives a filtered homotopy inverse of a chain map.

## Main results

* `GridConcordance.exists_contraction_of_matching`: the contracting homotopy.
* `GridConcordance.exists_homotopyInverse_of_matching`: the inverse of a chain map with a
  matched cone.
-/

namespace GridConcordance

variable {k ι κ β : Type*} [CommRing k]

/-- A coefficient of a composite map that does not vanish passes through a basis element at which
both maps have coefficients that do not vanish. -/
theorem exists_of_comp_single_apply_ne_zero {μ : Type*} (f : (ι →₀ k) →ₗ[k] κ →₀ k)
    (g : (κ →₀ k) →ₗ[k] μ →₀ k) {x : ι} {z : μ}
    (h : g (f (Finsupp.single x 1)) z ≠ 0) :
    ∃ y, f (Finsupp.single x 1) y ≠ 0 ∧ g (Finsupp.single y 1) z ≠ 0 := by
  classical
  rw [← (f (Finsupp.single x 1)).sum_single, Finsupp.sum, map_sum, Finsupp.finsetSum_apply] at h
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul] at hy
  exact ⟨y, left_ne_zero_of_mul hy, right_ne_zero_of_mul hy⟩

/-- An endomorphism that is the identity up to terms strictly lower in a rank has an inverse
that preserves the degree and does not raise the level. -/
private theorem exists_inverse_of_unitriangular [LinearOrder β] {deg lev : ι → ℤ}
    {rank : ι → β} (hfin : ∀ d, {x | deg x = d}.Finite) (T : (ι →₀ k) →ₗ[k] ι →₀ k)
    (hdiag : ∀ x, T (Finsupp.single x 1) x = 1)
    (hT : ∀ x y, T (Finsupp.single x 1) y ≠ 0 →
      deg y = deg x ∧ lev y ≤ lev x ∧ (y = x ∨ rank y < rank x)) :
    ∃ G : (ι →₀ k) →ₗ[k] ι →₀ k, (∀ z, T (G z) = z) ∧ (∀ z, G (T z) = z) ∧
      ∀ x y, G (Finsupp.single x 1) y ≠ 0 → deg y = deg x ∧ lev y ≤ lev x := by
  classical
  have hsum : ∀ (z : ι →₀ k) y, T z y = ∑ x ∈ z.support, z x * T (Finsupp.single x 1) y := by
    intro z y
    conv_lhs => rw [← z.sum_single]
    rw [Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hinj : ∀ z, T z = 0 → z = 0 := by
    intro z hz
    by_contra hne
    obtain ⟨x, hx, hmax⟩ := z.support.exists_max_image rank (Finsupp.support_nonempty_iff.2 hne)
    refine Finsupp.mem_support_iff.1 hx ?_
    have h := hsum z x
    rw [hz, Finsupp.zero_apply, Finset.sum_eq_single x, hdiag, mul_one] at h
    · exact h.symm
    · intro y hy hyx
      by_contra h
      rcases (hT y x (right_ne_zero_of_mul h)).2.2 with h' | h'
      · exact hyx h'.symm
      · exact absurd h' (not_lt.2 (hmax y hy))
    · exact fun h => absurd hx h
  have hsol : ∀ x, ∃ u, T u = Finsupp.single x 1 ∧
      ∀ y, u y ≠ 0 → deg y = deg x ∧ lev y ≤ lev x := by
    intro x
    have key : ∀ (s : ℕ) (x : ι),
        ((hfin (deg x)).toFinset.filter fun y => rank y < rank x).card < s →
        ∃ u, T u = Finsupp.single x 1 ∧ ∀ y, u y ≠ 0 → deg y = deg x ∧ lev y ≤ lev x := by
      intro s
      induction s with
      | zero => exact fun x h => absurd h (Nat.not_lt_zero _)
      | succ s ih =>
        intro x hs
        set e := T (Finsupp.single x 1) - Finsupp.single x 1 with he
        have hex : e x = 0 := by simp [he, hdiag]
        have hprop : ∀ y ∈ e.support, deg y = deg x ∧ lev y ≤ lev x ∧ rank y < rank x := by
          intro y hy
          have hy' := Finsupp.mem_support_iff.1 hy
          have hyx : y ≠ x := fun h => hy' (h ▸ hex)
          have hne : T (Finsupp.single x 1) y ≠ 0 := fun h => hy' (by simp [he, h, hyx.symm])
          obtain ⟨h1, h2, h3⟩ := hT x y hne
          exact ⟨h1, h2, h3.resolve_left hyx⟩
        have hu : ∀ y ∈ e.support, ∃ u, T u = Finsupp.single y 1 ∧
            ∀ w, u w ≠ 0 → deg w = deg y ∧ lev w ≤ lev y := by
          intro y hy
          obtain ⟨h1, -, h3⟩ := hprop y hy
          refine ih y (lt_of_lt_of_le (Finset.card_lt_card ?_) (Nat.lt_succ_iff.1 hs))
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨y, by simp [h1, h3], by simp⟩
          · intro w hw
            simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hw ⊢
            exact ⟨hw.1.trans h1, hw.2.trans h3⟩
        choose u hu1 hu2 using hu
        refine ⟨Finsupp.single x 1 - ∑ y ∈ e.support.attach, e y.1 • u y.1 y.2, ?_, ?_⟩
        · rw [map_sub, map_sum]
          simp only [map_smul, hu1, Finsupp.smul_single, smul_eq_mul, mul_one]
          rw [Finset.sum_attach e.support fun y => Finsupp.single y (e y)]
          change T (Finsupp.single x 1) - e.sum Finsupp.single = _
          rw [Finsupp.sum_single, he]
          abel
        · intro w hw
          by_cases hwx : w = x
          · exact hwx ▸ ⟨rfl, le_rfl⟩
          · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hwx, zero_sub, neg_ne_zero,
              Finsupp.finsetSum_apply] at hw
            obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
            rw [Finsupp.smul_apply, smul_eq_mul] at hy
            obtain ⟨h1, h2, -⟩ := hprop y.1 y.2
            obtain ⟨h3, h4⟩ := hu2 y.1 y.2 w (right_ne_zero_of_mul hy)
            exact ⟨h3.trans h1, h4.trans h2⟩
    exact key _ x (Nat.lt_succ_self _)
  choose u hu1 hu2 using hsol
  set G := Finsupp.linearCombination k u with hG
  have hGs : ∀ x, G (Finsupp.single x 1) = u x := fun x => by
    rw [hG, Finsupp.linearCombination_single, one_smul]
  have hTG : ∀ z, T (G z) = z := by
    intro z
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single x c => rw [← Finsupp.smul_single_one x c, map_smul, map_smul, hGs, hu1]
  refine ⟨G, hTG, fun z => ?_, fun x y h => hu2 x y (by rwa [hGs] at h)⟩
  exact sub_eq_zero.1 (hinj _ (by rw [map_sub, hTG, sub_self]))

/-- **A contracting homotopy from a matching.**  The matched pairs lie in one level, the first
of a pair is one degree above the second and has coefficient one at it, and every other
coefficient goes strictly down in the rank. -/
theorem exists_contraction_of_matching [LinearOrder β] {deg lev : ι → ℤ} {rank : ι → β}
    (hfin : ∀ d, {x | deg x = d}.Finite) (D : (ι →₀ k) →ₗ[k] ι →₀ k)
    (hDD : ∀ z, D (D z) = 0)
    (hD : ∀ x y, D (Finsupp.single x 1) y ≠ 0 → deg y = deg x - 1 ∧ lev y ≤ lev x)
    (σ : ι → ι) (hσσ : ∀ x, σ (σ x) = x) (src : ι → Prop) (hsrc : ∀ x, src (σ x) ↔ ¬ src x)
    (hrank : ∀ x, rank (σ x) = rank x)
    (hσ : ∀ x, src x → deg (σ x) = deg x - 1 ∧ lev (σ x) = lev x)
    (hone : ∀ x, src x → D (Finsupp.single x 1) (σ x) = 1)
    (hlt : ∀ x y, D (Finsupp.single x 1) y ≠ 0 → (src x ∧ y = σ x) ∨ rank y < rank x) :
    ∃ h : (ι →₀ k) →ₗ[k] ι →₀ k,
      (∀ x y, h (Finsupp.single x 1) y ≠ 0 → deg y = deg x + 1 ∧ lev y ≤ lev x) ∧
        ∀ z, D (h z) + h (D z) = z := by
  classical
  set h₀ : (ι →₀ k) →ₗ[k] ι →₀ k :=
    Finsupp.linearCombination k fun x => if src x then 0 else Finsupp.single (σ x) 1 with hh₀
  have hh₀s : ∀ x, h₀ (Finsupp.single x 1) = if src x then 0 else Finsupp.single (σ x) 1 :=
    fun x => by rw [hh₀, Finsupp.linearCombination_single, one_smul]
  have hback : ∀ x, ¬ src x → src (σ x) := fun x hx => (hsrc x).2 hx
  have hdσ : ∀ x, ¬ src x → deg (σ x) = deg x + 1 ∧ lev (σ x) = lev x := fun x hx => by
    obtain ⟨h1, h2⟩ := hσ _ (hback x hx)
    rw [hσσ] at h1 h2
    exact ⟨by omega, h2.symm⟩
  have hh₀apply : ∀ (z : ι →₀ k) y, h₀ z y = if src y then z (σ y) else 0 := by
    intro z y
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, Finsupp.add_apply, ha, hb]
      split_ifs <;> simp
    | single x c =>
      rw [← Finsupp.smul_single_one x c, map_smul, Finsupp.smul_apply, hh₀s, Finsupp.smul_apply,
        Finsupp.single_apply]
      by_cases hx : src x
      · rw [if_pos hx, Finsupp.zero_apply, smul_zero]
        split_ifs with hy he
        · exact absurd hx (fun h => ((hsrc y).1 (he ▸ h)) hy)
        · rw [smul_zero]
        · rfl
      · rw [if_neg hx, Finsupp.single_apply]
        by_cases he : σ x = y
        · rw [if_pos he, if_pos (he ▸ hback x hx), if_pos (by rw [← he, hσσ])]
        · rw [if_neg he]
          split_ifs with hy hxy <;> try simp only [smul_eq_mul, mul_zero, mul_one]
          exact absurd (by rw [hxy, hσσ]) he
  set T := D ∘ₗ h₀ + h₀ ∘ₗ D with hT
  have hTap : ∀ x y, T (Finsupp.single x 1) y =
      (if src x then 0 else D (Finsupp.single (σ x) 1) y) +
        if src y then D (Finsupp.single x 1) (σ y) else 0 := by
    intro x y
    rw [hT, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, Finsupp.add_apply,
      hh₀apply, hh₀s]
    split_ifs <;> simp
  have hdiag : ∀ x, T (Finsupp.single x 1) x = 1 := by
    intro x
    rw [hTap]
    by_cases hx : src x
    · rw [if_pos hx, if_pos hx, hone x hx, zero_add]
    · rw [if_neg hx, if_neg hx, add_zero]
      have h := hone _ (hback x hx)
      rwa [hσσ] at h
  have hTlow : ∀ x y, T (Finsupp.single x 1) y ≠ 0 →
      deg y = deg x ∧ lev y ≤ lev x ∧ (y = x ∨ rank y < rank x) := by
    intro x y hne
    rw [hTap] at hne
    by_cases h1 : (if src x then 0 else D (Finsupp.single (σ x) 1) y) = 0
    · rw [h1, zero_add] at hne
      obtain ⟨hy, hne⟩ : src y ∧ D (Finsupp.single x 1) (σ y) ≠ 0 :=
        ⟨by by_contra h; simp [h] at hne, by by_contra h; simp [h] at hne⟩
      obtain ⟨h2, h3⟩ := hD x _ hne
      obtain ⟨h4, h5⟩ := hσ y hy
      refine ⟨by omega, by omega, ?_⟩
      rcases hlt x _ hne with ⟨-, h⟩ | h
      · exact Or.inl (by rw [← hσσ y, h, hσσ])
      · exact Or.inr (by rwa [hrank] at h)
    · obtain ⟨hx, hne⟩ : ¬ src x ∧ D (Finsupp.single (σ x) 1) y ≠ 0 :=
        ⟨fun h => h1 (if_pos h), fun h => h1 (by simp [h])⟩
      obtain ⟨h2, h3⟩ := hD _ y hne
      obtain ⟨h4, h5⟩ := hdσ x hx
      refine ⟨by omega, by omega, ?_⟩
      rcases hlt _ y hne with ⟨-, h⟩ | h
      · exact Or.inl (by rw [h, hσσ])
      · exact Or.inr (by rwa [hrank] at h)
  obtain ⟨G, hTG, hGT, hG⟩ := exists_inverse_of_unitriangular hfin T hdiag hTlow
  have hcomm : ∀ z, T (D z) = D (T z) := fun z => by simp [hT, hDD]
  have hGD : ∀ z, G (D z) = D (G z) := fun z => by
    conv_lhs => rw [← hTG z, ← hcomm, hGT]
  refine ⟨h₀ ∘ₗ G, fun x y hne => ?_, fun z => ?_⟩
  · obtain ⟨w, hw, hwy⟩ := exists_of_comp_single_apply_ne_zero G h₀ hne
    obtain ⟨h1, h2⟩ := hG x w hw
    rw [hh₀s] at hwy
    obtain ⟨hw', rfl⟩ : ¬ src w ∧ σ w = y := by
      by_cases hs : src w
      · simp [hs] at hwy
      · rw [if_neg hs] at hwy
        by_contra h
        exact hwy (Finsupp.single_eq_of_ne fun e => h ⟨hs, e.symm⟩)
    obtain ⟨h4, h5⟩ := hdσ w hw'
    exact ⟨by omega, by omega⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hGD]
    exact hTG z

/-- The differential of the cone of `φ`. -/
noncomputable def coneMap (dB : (ι →₀ k) →ₗ[k] ι →₀ k) (dC : (κ →₀ k) →ₗ[k] κ →₀ k)
    (φ : (ι →₀ k) →ₗ[k] κ →₀ k) : (ι ⊕ κ →₀ k) →ₗ[k] ι ⊕ κ →₀ k :=
  Finsupp.linearCombination k (Sum.elim
    (fun x => -Finsupp.mapDomain Sum.inl (dB (Finsupp.single x 1)) +
      Finsupp.mapDomain Sum.inr (φ (Finsupp.single x 1)))
    fun y => Finsupp.mapDomain Sum.inr (dC (Finsupp.single y 1)))

section coneMap

variable (dB : (ι →₀ k) →ₗ[k] ι →₀ k) (dC : (κ →₀ k) →ₗ[k] κ →₀ k) (φ : (ι →₀ k) →ₗ[k] κ →₀ k)

/-- The cone on the source. -/
theorem coneMap_inl (z : ι →₀ k) :
    coneMap dB dC φ (Finsupp.mapDomain Sum.inl z) =
      -Finsupp.mapDomain Sum.inl (dB z) + Finsupp.mapDomain Sum.inr (φ z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [Finsupp.mapDomain_add, map_add, ha, hb]
    abel
  | single x c =>
    rw [← Finsupp.smul_single_one x c, Finsupp.mapDomain_smul, map_smul, map_smul, map_smul,
      Finsupp.mapDomain_smul, Finsupp.mapDomain_smul, Finsupp.mapDomain_single, coneMap,
      Finsupp.linearCombination_single, one_smul, ← smul_neg, ← smul_add]
    rfl

/-- The cone on the target. -/
theorem coneMap_inr (z : κ →₀ k) :
    coneMap dB dC φ (Finsupp.mapDomain Sum.inr z) = Finsupp.mapDomain Sum.inr (dC z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Finsupp.mapDomain_add, map_add, ha, hb]
  | single x c =>
    rw [← Finsupp.smul_single_one x c, Finsupp.mapDomain_smul, map_smul, map_smul,
      Finsupp.mapDomain_smul, Finsupp.mapDomain_single, coneMap,
      Finsupp.linearCombination_single, one_smul]
    rfl

/-- The parts of a chain on the source and on the target. -/
theorem exists_mapDomain_add (z : ι ⊕ κ →₀ k) :
    ∃ a c, z = Finsupp.mapDomain Sum.inl a + Finsupp.mapDomain Sum.inr c := by
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨0, 0, by simp⟩
  | add u v hu hv =>
    obtain ⟨a, c, rfl⟩ := hu
    obtain ⟨a', c', rfl⟩ := hv
    exact ⟨a + a', c + c', by simp only [Finsupp.mapDomain_add]; abel⟩
  | single x r =>
    rcases x with x | x
    · exact ⟨Finsupp.single x r, 0, by simp⟩
    · exact ⟨0, Finsupp.single x r, by simp⟩

end coneMap

/-- **A filtered homotopy inverse from a matched cone.**  Here `φ` preserves the degree and
does not raise the level; the source has degree one higher in the cone. -/
theorem exists_homotopyInverse_of_matching [LinearOrder β] {degB levB : ι → ℤ}
    {degC levC : κ → ℤ} {rank : ι ⊕ κ → β} (hfinB : ∀ d, {x | degB x = d}.Finite)
    (hfinC : ∀ d, {x | degC x = d}.Finite) (dB : (ι →₀ k) →ₗ[k] ι →₀ k)
    (dC : (κ →₀ k) →ₗ[k] κ →₀ k) (φ : (ι →₀ k) →ₗ[k] κ →₀ k)
    (hBB : ∀ z, dB (dB z) = 0) (hCC : ∀ z, dC (dC z) = 0) (hφd : ∀ z, φ (dB z) = dC (φ z))
    (hdB : ∀ x y, dB (Finsupp.single x 1) y ≠ 0 → degB y = degB x - 1 ∧ levB y ≤ levB x)
    (hdC : ∀ x y, dC (Finsupp.single x 1) y ≠ 0 → degC y = degC x - 1 ∧ levC y ≤ levC x)
    (hφ : ∀ x y, φ (Finsupp.single x 1) y ≠ 0 → degC y = degB x ∧ levC y ≤ levB x)
    (σ : ι ⊕ κ → ι ⊕ κ) (hσσ : ∀ x, σ (σ x) = x) (src : ι ⊕ κ → Prop)
    (hsrc : ∀ x, src (σ x) ↔ ¬ src x) (hrank : ∀ x, rank (σ x) = rank x)
    (hσ : ∀ x, src x → Sum.elim (fun a => degB a + 1) degC (σ x) =
        Sum.elim (fun a => degB a + 1) degC x - 1 ∧ Sum.elim levB levC (σ x) = Sum.elim levB levC x)
    (hone : ∀ x, src x → coneMap dB dC φ (Finsupp.single x 1) (σ x) = 1)
    (hlt : ∀ x y, coneMap dB dC φ (Finsupp.single x 1) y ≠ 0 →
      (src x ∧ y = σ x) ∨ rank y < rank x) :
    ∃ (g : (κ →₀ k) →ₗ[k] ι →₀ k) (a : (ι →₀ k) →ₗ[k] ι →₀ k) (e : (κ →₀ k) →ₗ[k] κ →₀ k),
      (∀ x y, g (Finsupp.single x 1) y ≠ 0 → degB y = degC x ∧ levB y ≤ levC x) ∧
      (∀ x y, a (Finsupp.single x 1) y ≠ 0 → degB y = degB x + 1 ∧ levB y ≤ levB x) ∧
      (∀ x y, e (Finsupp.single x 1) y ≠ 0 → degC y = degC x + 1 ∧ levC y ≤ levC x) ∧
      (∀ z, g (dC z) = dB (g z)) ∧ (∀ z, g (φ z) = z + dB (a z) + a (dB z)) ∧
      ∀ z, φ (g z) + dC (e z) + e (dC z) = z := by
  classical
  set D := coneMap dB dC φ
  have hl : ∀ x : ι, Finsupp.single (Sum.inl x : ι ⊕ κ) (1 : k) =
      Finsupp.mapDomain Sum.inl (Finsupp.single x 1) := fun x => by
    rw [Finsupp.mapDomain_single]
  have hr : ∀ x : κ, Finsupp.single (Sum.inr x : ι ⊕ κ) (1 : k) =
      Finsupp.mapDomain Sum.inr (Finsupp.single x 1) := fun x => by
    rw [Finsupp.mapDomain_single]
  have hlr : ∀ (z : κ →₀ k) (y : ι), Finsupp.mapDomain (Sum.inr : κ → ι ⊕ κ) z (Sum.inl y) = 0 :=
    fun z y => Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  have hrl : ∀ (z : ι →₀ k) (y : κ), Finsupp.mapDomain (Sum.inl : ι → ι ⊕ κ) z (Sum.inr y) = 0 :=
    fun z y => Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  obtain ⟨h, hh, hhom⟩ := exists_contraction_of_matching
    (deg := Sum.elim (fun a => degB a + 1) degC) (lev := Sum.elim levB levC) (fun d => by
      refine (((hfinB (d - 1)).image Sum.inl).union ((hfinC d).image Sum.inr)).subset ?_
      rintro (x | x) hx
      · exact Or.inl ⟨x, by simp only [Set.mem_ofPred_eq, Sum.elim_inl] at hx ⊢; omega, rfl⟩
      · exact Or.inr ⟨x, by simpa using hx, rfl⟩)
    D (fun z => by
      obtain ⟨a, c, rfl⟩ := exists_mapDomain_add z
      simp only [D, map_add, map_neg, coneMap_inl, coneMap_inr, hBB, hCC, hφd,
        Finsupp.mapDomain_zero, add_zero, neg_zero, zero_add]
      abel)
    (fun x y hne => by
      rcases x with x | x <;> rcases y with y | y
      · rw [hl, coneMap_inl, Finsupp.add_apply, Finsupp.neg_apply, hlr, add_zero, neg_ne_zero,
          Finsupp.mapDomain_apply Sum.inl_injective] at hne
        obtain ⟨h1, h2⟩ := hdB x y hne
        simp only [Sum.elim_inl]
        omega
      · rw [hl, coneMap_inl, Finsupp.add_apply, Finsupp.neg_apply, hrl, neg_zero, zero_add,
          Finsupp.mapDomain_apply Sum.inr_injective] at hne
        obtain ⟨h1, h2⟩ := hφ x y hne
        simp only [Sum.elim_inl, Sum.elim_inr]
        omega
      · rw [hr, coneMap_inr, hlr] at hne
        exact absurd rfl hne
      · rw [hr, coneMap_inr, Finsupp.mapDomain_apply Sum.inr_injective] at hne
        exact hdC x y hne)
    σ hσσ src hsrc hrank hσ hone hlt
  let ιl : (ι →₀ k) →ₗ[k] ι ⊕ κ →₀ k := Finsupp.lmapDomain k k Sum.inl
  let ιr : (κ →₀ k) →ₗ[k] ι ⊕ κ →₀ k := Finsupp.lmapDomain k k Sum.inr
  let pl : (ι ⊕ κ →₀ k) →ₗ[k] ι →₀ k := Finsupp.lcomapDomain Sum.inl Sum.inl_injective
  let pr : (ι ⊕ κ →₀ k) →ₗ[k] κ →₀ k := Finsupp.lcomapDomain Sum.inr Sum.inr_injective
  have hple : ∀ z y, pl z y = z (Sum.inl y) := fun z y => rfl
  have hpre : ∀ z y, pr z y = z (Sum.inr y) := fun z y => rfl
  have hsplit : ∀ z, Finsupp.mapDomain Sum.inl (pl z) + Finsupp.mapDomain Sum.inr (pr z) = z := by
    intro z
    ext (y | y)
    · rw [Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inl_injective, hlr, add_zero, hple]
    · rw [Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inr_injective, hrl, zero_add, hpre]
  have hDl : ∀ z, pl (D z) = -dB (pl z) := fun z => by
    ext y
    conv_lhs => rw [← hsplit z]
    rw [hple, map_add, coneMap_inl, coneMap_inr, Finsupp.add_apply, Finsupp.add_apply, hlr, hlr,
      Finsupp.neg_apply, Finsupp.mapDomain_apply Sum.inl_injective, Finsupp.neg_apply, add_zero,
      add_zero]
  have hDr : ∀ z, pr (D z) = φ (pl z) + dC (pr z) := fun z => by
    ext y
    conv_lhs => rw [← hsplit z]
    rw [hpre, map_add, coneMap_inl, coneMap_inr, Finsupp.add_apply, Finsupp.add_apply,
      Finsupp.neg_apply, hrl, neg_zero, zero_add, Finsupp.mapDomain_apply Sum.inr_injective,
      Finsupp.mapDomain_apply Sum.inr_injective, Finsupp.add_apply]
  have hll : ∀ z, pl (ιl z) = z := fun z => by
    ext y
    exact Finsupp.mapDomain_apply Sum.inl_injective _ _
  have hlr' : ∀ z, pl (ιr z) = 0 := fun z => by
    ext y
    exact hlr _ _
  have hrr : ∀ z, pr (ιr z) = z := fun z => by
    ext y
    exact Finsupp.mapDomain_apply Sum.inr_injective _ _
  have hιl : ∀ x, ιl (Finsupp.single x 1) = Finsupp.single (Sum.inl x) 1 := fun x => (hl x).symm
  have hιr : ∀ x, ιr (Finsupp.single x 1) = Finsupp.single (Sum.inr x) 1 := fun x => (hr x).symm
  refine ⟨pl ∘ₗ h ∘ₗ ιr, pl ∘ₗ h ∘ₗ ιl, pr ∘ₗ h ∘ₗ ιr, fun x y hne => ?_, fun x y hne => ?_,
    fun x y hne => ?_, fun z => ?_, fun z => ?_, fun z => ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hιr, hple] at hne
    have := hh _ _ hne
    simp only [Sum.elim_inl, Sum.elim_inr] at this
    omega
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hιl, hple] at hne
    have := hh _ _ hne
    simp only [Sum.elim_inl] at this
    omega
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, hιr, hpre] at hne
    have := hh _ _ hne
    simp only [Sum.elim_inr] at this
    omega
  · have := congrArg pl (hhom (ιr z))
    simp only [map_add, hDl, hlr', show D (ιr z) = ιr (dC z) from coneMap_inr _ _ _ z] at this
    simp only [LinearMap.comp_apply]
    exact (neg_add_eq_zero.1 this).symm
  · have := congrArg pl (hhom (ιl z))
    simp only [map_add, hDl, hll, show D (ιl z) = -ιl (dB z) + ιr (φ z) from coneMap_inl _ _ _ z,
      map_neg] at this
    simp only [LinearMap.comp_apply]
    calc pl (h (ιr (φ z))) = -dB (pl (h (ιl z))) + (-pl (h (ιl (dB z))) + pl (h (ιr (φ z)))) +
          dB (pl (h (ιl z))) + pl (h (ιl (dB z))) := by abel
      _ = _ := by rw [this]
  · have := congrArg pr (hhom (ιr z))
    simp only [map_add, hDr, hrr, show D (ιr z) = ιr (dC z) from coneMap_inr _ _ _ z] at this
    simp only [LinearMap.comp_apply]
    exact this

end GridConcordance
