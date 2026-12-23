import Canon.Lemmas.KnotContact.AugmentationSet
import Canon.Lemmas.KnotContact.Stabilisation
import Canon.Lemmas.Braid.KnotBraid

/-!
# The augmentation set is a Markov invariant of knot braids

For braids whose permutation is one cycle, whether the scaled twist is augmentable at given
parameters is unchanged by conjugation and by the two stabilisations, so words whose braids are
Markov equivalent and close to knots have the same augmentation set.
-/

noncomputable section

namespace KnotContact

open NgDGA Braid Braid.BraidGroup

variable {R : Type*} [CommRing R]

/-- Whether a point is augmentable does not change under conjugation of a knot braid. -/
theorem isAugmentablePoint_conj {n : ℕ} {β : BraidGroup n} {lam μ U V : Rˣ}
    (hβ : ∀ x y, (toPerm n β).SameCycle x y) (α : BraidGroup n)
    (h : IsAugmentablePoint lam μ U V β) : IsAugmentablePoint lam μ U V (α⁻¹ * β * α) := by
  refine Augmentable.of_prod_eq ((forall_sameCycle_toPerm_conj α β).2 hβ) ?_ (h.conj_braid α)
  simp only [Function.comp_apply]
  rw [Equiv.prod_comp (toPerm n α) (longitudeScale lam μ U V β)]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [longitudeScale, mul_comm]

/-- The product of the longitude scaling is its entry on the first strand. -/
theorem prod_longitudeScale {n : ℕ} (lam μ U V : Rˣ) (β : BraidGroup (n + 1)) :
    ∏ i, longitudeScale lam μ U V β i = lam * μ ^ Multiplicative.toAdd (exponentSum (n + 1) β) *
      (U * V⁻¹) ^ (-((Multiplicative.toAdd (exponentSum (n + 1) β) - (n + 1 : ℕ) + 1) / 2)) := by
  simp [longitudeScale]

/-- The scaling of the strands of a stabilisation that comes from a scaling `c` of the old ones. -/
private def stabScale {m : ℕ} (c : Fin (m + 1) → Rˣ) (χ : Rˣ) : Fin (m + 1 + 1) → Rˣ := fun i =>
  (Fin.snoc c 1 : Fin (m + 1 + 1) → Rˣ) (Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)) i) *
    lastScale χ i

private theorem prod_stabScale {m : ℕ} (c : Fin (m + 1) → Rˣ) (χ : Rˣ) :
    ∏ i, stabScale c χ i = (∏ i, c i) * χ := by
  simp only [stabScale, Finset.prod_mul_distrib]
  rw [Equiv.prod_comp _ (Fin.snoc c 1 : Fin (m + 1 + 1) → Rˣ)]
  simp [Fin.prod_snoc, lastScale]

private theorem scaleTwist_stabScale {m : ℕ} (c : Fin (m + 1) → Rˣ) (χ : Rˣ) :
    scaleTwist (stabScale c χ) = scaleTwist (R := R)
      ((Fin.snoc c 1 : Fin (m + 1 + 1) → Rˣ) ∘
        Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1))) * scaleTwist (lastScale χ) := by
  rw [scaleTwist_mul]
  rfl

private theorem braidTwist_σ_last (m : ℕ) :
    (braidTwist R (m + 1 + 1) (σ (Fin.last m)) : Twist R (Fin (m + 1 + 1))) =
      swapTwist R (p := (Fin.last m).castSucc) (q := Fin.last (m + 1))
        (Fin.castSucc_lt_last _).ne := by
  exact braidTwist_σ _

private theorem braidTwist_σ_inv_last (m : ℕ) :
    (braidTwist R (m + 1 + 1) (σ (Fin.last m))⁻¹ : Twist R (Fin (m + 1 + 1))) =
      swapTwist R (p := Fin.last (m + 1)) (q := (Fin.last m).castSucc)
        (Fin.castSucc_lt_last _).ne' := by
  rw [map_inv, braidTwist, lift_σ]
  rfl

/-- A point is augmentable for a positive stabilisation exactly when it is for the knot braid. -/
theorem isAugmentablePoint_stab_pos_iff {m : ℕ} {γ : BraidGroup (m + 1)} (lam μ U V : Rˣ)
    (hγ : ∀ x y, (toPerm (m + 2) (inclSucc (m + 1) γ * σ (n := m + 2) (Fin.last m))).SameCycle x y) :
    IsAugmentablePoint lam μ U V (inclSucc (m + 1) γ * σ (n := m + 2) (Fin.last m)) ↔
      IsAugmentablePoint lam μ U V γ := by
  set c := longitudeScale lam μ U V γ
  have hT := (extends_braidTwist (R := R) γ).mul (extends_scaleTwist c)
  have hprod : ∏ i, longitudeScale lam μ U V (inclSucc (m + 1) γ * σ (n := m + 2) (Fin.last m)) i =
      ∏ i, stabScale c μ i := by
    rw [prod_stabScale, prod_longitudeScale, prod_longitudeScale, toAdd_exponentSum_inclSucc_mul_σ,
      show ∀ e : ℤ, e + 1 - ((m + 1 + 1 : ℕ) : ℤ) + 1 = e - ((m + 1 : ℕ) : ℤ) + 1 by
        intro e; push_cast; ring, zpow_add_one]
    simp only [mul_assoc, mul_comm μ]
  have e : ∀ χ : Rˣ,
      ((braidTwist R (m + 1 + 1) (inclSucc (m + 1) γ * σ (n := m + 2) (Fin.last m))) :
          Twist R (Fin (m + 1 + 1))) *
          scaleTwist (stabScale c χ) =
        (braidTwist R (m + 1 + 1) (inclSucc (m + 1) γ) : Twist R (Fin (m + 1 + 1))) *
          scaleTwist (Fin.snoc c 1) * swapTwist R (p := (Fin.last m).castSucc)
            (q := Fin.last (m + 1)) (Fin.castSucc_lt_last _).ne * scaleTwist (lastScale χ) := by
    intro χ
    rw [map_mul, Units.val_mul, braidTwist_σ_last, scaleTwist_stabScale, mul_assoc, mul_assoc,
      ← mul_assoc (swapTwist R _), swapTwist_mul_scaleTwist, Function.comp_assoc]
    simp [Function.comp_def, mul_assoc]
  constructor
  · intro h
    obtain ⟨ε, hε⟩ := Augmentable.of_prod_eq hγ hprod h
    rw [e] at hε
    exact ⟨_, hε.of_stab_pos hT⟩
  · rintro ⟨ε, hε⟩
    refine Augmentable.of_prod_eq hγ hprod.symm ?_
    rw [e]
    exact ⟨_, hε.stab_pos hT⟩

/-- A point is augmentable for a negative stabilisation exactly when it is for the knot braid. -/
theorem isAugmentablePoint_stab_neg_iff {m : ℕ} {γ : BraidGroup (m + 1)} (lam μ U V : Rˣ)
    (hγ : ∀ x y,
      (toPerm (m + 2) (inclSucc (m + 1) γ * (σ (n := m + 2) (Fin.last m))⁻¹)).SameCycle x y) :
    IsAugmentablePoint lam μ U V (inclSucc (m + 1) γ * (σ (n := m + 2) (Fin.last m))⁻¹) ↔
      IsAugmentablePoint lam μ U V γ := by
  set c := longitudeScale lam μ U V γ
  have hT := (extends_braidTwist (R := R) γ).mul (extends_scaleTwist c)
  have hprod :
      ∏ i, longitudeScale lam μ U V (inclSucc (m + 1) γ * (σ (n := m + 2) (Fin.last m))⁻¹) i =
      ∏ i, stabScale c (U * (V * μ)⁻¹) i := by
    rw [prod_stabScale, prod_longitudeScale, prod_longitudeScale, toAdd_exponentSum_inclSucc_mul_σ_inv,
      show ∀ e : ℤ, -((e - 1 - ((m + 1 + 1 : ℕ) : ℤ) + 1) / 2) =
          -((e - ((m + 1 : ℕ) : ℤ) + 1) / 2) + 1 by intro e; omega,
      zpow_sub_one, zpow_add_one, mul_inv]
    simp only [mul_assoc, mul_comm, mul_left_comm]
  have e : ∀ χ : Rˣ,
      ((braidTwist R (m + 1 + 1) (inclSucc (m + 1) γ * (σ (n := m + 2) (Fin.last m))⁻¹)) :
          Twist R (Fin (m + 1 + 1))) *
          scaleTwist (stabScale c χ) =
        (braidTwist R (m + 1 + 1) (inclSucc (m + 1) γ) : Twist R (Fin (m + 1 + 1))) *
          scaleTwist (Fin.snoc c 1) * swapTwist R (p := Fin.last (m + 1))
            (q := (Fin.last m).castSucc) (Fin.castSucc_lt_last _).ne' * scaleTwist (lastScale χ) := by
    intro χ
    rw [map_mul, Units.val_mul, braidTwist_σ_inv_last, scaleTwist_stabScale, mul_assoc, mul_assoc,
      ← mul_assoc (swapTwist R _), swapTwist_mul_scaleTwist, Function.comp_assoc]
    simp [Equiv.swap_comm (Fin.last (m + 1)), Function.comp_def, mul_assoc]
  constructor
  · intro h
    obtain ⟨ε, hε⟩ := Augmentable.of_prod_eq hγ hprod h
    rw [e] at hε
    exact ⟨_, hε.of_stab_neg hT⟩
  · rintro ⟨ε, hε⟩
    refine Augmentable.of_prod_eq hγ hprod.symm ?_
    rw [e]
    exact ⟨_, hε.stab_neg hT⟩

private theorem forall_sameCycle_inclSucc_mul_σ {m : ℕ} (γ : BraidGroup (m + 1)) :
    (∀ i j, (toPerm (m + 2) (inclSucc (m + 1) γ * σ (n := m + 2) (Fin.last m))).SameCycle i j) ↔
      ∀ i j, (toPerm (m + 1) γ).SameCycle i j := by
  obtain ⟨h1, h2, h3⟩ := toPerm_inclSucc_mul_adjSwap γ (Fin.last m) rfl
  have e : toPerm (m + 2) (inclSucc (m + 1) γ * σ (n := m + 2) (Fin.last m)) =
      toPerm (m + 1 + 1) (inclSucc (m + 1) γ) * adjSwap (m + 1 + 1) (Fin.last m) := by
    rw [map_mul, toPerm_σ_eq_swap]
    rfl
  rw [e]
  exact Equiv.Perm.forall_sameCycle_iff_of_insert_last h1 h2 h3

private theorem forall_sameCycle_inclSucc_mul_σ_inv {m : ℕ} (γ : BraidGroup (m + 1)) :
    (∀ i j, (toPerm (m + 2) (inclSucc (m + 1) γ * (σ (n := m + 2) (Fin.last m))⁻¹)).SameCycle i j) ↔
      ∀ i j, (toPerm (m + 1) γ).SameCycle i j := by
  obtain ⟨h1, h2, h3⟩ := toPerm_inclSucc_mul_adjSwap γ (Fin.last m) rfl
  have e : toPerm (m + 2) (inclSucc (m + 1) γ * (σ (n := m + 2) (Fin.last m))⁻¹) =
      toPerm (m + 1 + 1) (inclSucc (m + 1) γ) * adjSwap (m + 1 + 1) (Fin.last m) := by
    rw [map_mul, toPerm_σ_inv]
  rw [e]
  exact Equiv.Perm.forall_sameCycle_iff_of_insert_last h1 h2 h3

/-- For Markov equivalent braids, one of which closes to a knot, the same points are augmentable. -/
theorem isAugmentablePoint_iff_of_markovEquiv {x y : Σ n, BraidGroup n} (h : MarkovEquiv x y)
    (hx : ∀ i j, (toPerm x.1 x.2).SameCycle i j) (lam μ U V : Rˣ) :
    (∀ i j, (toPerm y.1 y.2).SameCycle i j) ∧
      (IsAugmentablePoint lam μ U V x.2 ↔ IsAugmentablePoint lam μ U V y.2) := by
  have hcyc := MarkovEquiv.eq_of_invariant (fun n β => ∀ i j, (toPerm n β).SameCycle i j)
    (fun n α γ => propext (forall_sameCycle_toPerm_conj α γ))
    (fun n γ => propext (forall_sameCycle_inclSucc_mul_σ γ))
    (fun n γ => propext (forall_sameCycle_inclSucc_mul_σ_inv γ)) h
  have haug := MarkovEquiv.eq_of_invariant
    (fun n β => (∀ i j, (toPerm n β).SameCycle i j) ∧ IsAugmentablePoint lam μ U V β)
    (fun n α γ => propext ⟨fun ⟨h1, h2⟩ => ⟨(forall_sameCycle_toPerm_conj α γ).1 h1, by
        simpa [mul_assoc] using isAugmentablePoint_conj h1 α⁻¹ h2⟩,
      fun ⟨h1, h2⟩ => ⟨(forall_sameCycle_toPerm_conj α γ).2 h1, isAugmentablePoint_conj h1 α h2⟩⟩)
    (fun n γ => propext ⟨fun ⟨h1, h2⟩ => ⟨(forall_sameCycle_inclSucc_mul_σ γ).1 h1,
        (isAugmentablePoint_stab_pos_iff lam μ U V h1).1 h2⟩,
      fun ⟨h1, h2⟩ => ⟨(forall_sameCycle_inclSucc_mul_σ γ).2 h1,
        (isAugmentablePoint_stab_pos_iff lam μ U V
          ((forall_sameCycle_inclSucc_mul_σ γ).2 h1)).2 h2⟩⟩)
    (fun n γ => propext ⟨fun ⟨h1, h2⟩ => ⟨(forall_sameCycle_inclSucc_mul_σ_inv γ).1 h1,
        (isAugmentablePoint_stab_neg_iff lam μ U V h1).1 h2⟩,
      fun ⟨h1, h2⟩ => ⟨(forall_sameCycle_inclSucc_mul_σ_inv γ).2 h1,
        (isAugmentablePoint_stab_neg_iff lam μ U V
          ((forall_sameCycle_inclSucc_mul_σ_inv γ).2 h1)).2 h2⟩⟩) h
  have hy : ∀ i j, (toPerm y.1 y.2).SameCycle i j := hcyc.mp hx
  exact ⟨hy, ⟨fun h2 => (haug.mp ⟨hx, h2⟩).2, fun h2 => (haug.mpr ⟨hy, h2⟩).2⟩⟩

/-- Words with Markov equivalent braids that close to knots have the same augmentation set. -/
theorem augmentationSet_eq_of_markovEquiv {n n' : ℕ} {w : List (Fin (n - 1) × Bool)}
    {w' : List (Fin (n' - 1) × Bool)}
    (h : MarkovEquiv ⟨n, mk n (FreeGroup.mk w)⟩ ⟨n', mk n' (FreeGroup.mk w')⟩)
    (hw : IsKnotWord n w) :
    augmentationSet n w = augmentationSet n' w' := by
  have hpos : (0 < n) = (0 < n') := MarkovEquiv.eq_of_invariant (fun m _ => 0 < m)
    (fun _ _ _ => rfl) (fun _ _ => by simp) (fun _ _ => by simp) h
  have hw' : IsKnotWord n' w' :=
    ⟨hpos.mp hw.1, (isAugmentablePoint_iff_of_markovEquiv (R := ℂ) h hw.2 1 1 1 1).1⟩
  ext p
  simp only [mem_augmentationSet_iff, hw, hw', true_and]
  refine exists_congr fun lam => exists_congr fun μ => exists_congr fun U => exists_congr fun V =>
    and_congr_right fun _ => (isAugmentablePoint_iff_of_markovEquiv h hw.2 lam μ U V).2

end KnotContact
