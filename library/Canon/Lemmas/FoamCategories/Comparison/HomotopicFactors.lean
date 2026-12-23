/-
Homotopic and rescaled differentials of the complexes of the factors.
-/
import Canon.Lemmas.FoamCategories.Comparison.TotalPotential

/-!
# Homotopic and rescaled differentials of complexes

The homology of a tensor product sees the differential `δ` of the complex of each factor only up
to homotopy and up to non-zero scalars on the basis.

* `FoamCat.ColouredKR.Factor.IsHomotopyRescaling`: the relation on factors.
* `FoamCat.ColouredKR.nonempty_totalHomology_equiv_of_rescaling`: it keeps the homology.
-/

namespace FoamCat.ColouredKR

open MvPolynomial

variable {k σ : Type} [CommRing k]

namespace Factor

/-- A factor with another differential of its complex. -/
noncomputable abbrev withDelta (F : Factor k σ) (δ' : F.Gen → F.Gen →₀ MvPolynomial σ k) :
    Factor k σ :=
  ⟨F.Gen, fun g => ((F.2 g).1, F.d g, δ' g)⟩

/-- Coefficients multiplied by scalars on the basis. -/
noncomputable def rescale (F : Factor k σ) (c : F.Gen → k) :
    (F.Gen →₀ MvPolynomial σ k) →ₗ[MvPolynomial σ k] (F.Gen →₀ MvPolynomial σ k) :=
  Finsupp.linearCombination (MvPolynomial σ k) fun h => Finsupp.single h (C (c h))

/-- The factor `F'` is `F` with a differential `δ'` that is, after multiplying the basis by units
that are constant along `d`, homotopic to that of `F`. -/
def IsHomotopyRescaling (F F' : Factor k σ) : Prop :=
  ∃ (c : F.Gen → kˣ) (δ' η : F.Gen → F.Gen →₀ MvPolynomial σ k), F' = F.withDelta δ' ∧
    (∀ g h, F.d g h ≠ 0 → c h = c g) ∧
    (∀ g h, η g h ≠ 0 →
      F.parity h = F.parity g + 1 ∧ F.homDegree h = F.homDegree g + 1) ∧
    ∀ g, δ' g - ((c g)⁻¹ : kˣ).val • F.rescale (fun h => (c h : k)) (F.δ g) =
      Finsupp.linearCombination (MvPolynomial σ k) η (F.d g) +
        Finsupp.linearCombination (MvPolynomial σ k) F.d (η g)

/-- The coefficients of a rescaled element. -/
theorem rescale_apply (F : Factor k σ) (c : F.Gen → k) (x : F.Gen →₀ MvPolynomial σ k)
    (h : F.Gen) : F.rescale c x h = C (c h) * x h := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Finsupp.add_apply, hx, hy, Finsupp.add_apply, mul_add]
  | single g p =>
    rw [rescale, Finsupp.linearCombination_single]
    by_cases e : g = h
    · subst e
      simp [mul_comm]
    · simp [e]

/-- A factor is its own rescaling. -/
theorem IsHomotopyRescaling.refl (F : Factor k σ) : F.IsHomotopyRescaling F :=
  ⟨fun _ => 1, F.δ, fun _ => 0, rfl, fun _ _ _ => rfl, fun _ _ h => absurd rfl h, fun g => by
    have h1 : F.rescale (fun _ => (1 : k)) (F.δ g) = F.δ g :=
      Finsupp.ext fun h => by rw [rescale_apply, map_one, one_mul]
    simp [h1, Finsupp.linearCombination_apply]⟩

end Factor

variable {m : ℕ} {F : Fin m → Factor k σ} {wt : σ → ℤ}

/-- A change of parity at one place changes the sign of the later places. -/
theorem negOnePow_parityBefore_update {g : ∀ i, (F i).Gen} {i : Fin m} {u : (F i).Gen}
    (hu : (F i).parity u = (F i).parity (g i) + 1) (j : Fin m) :
    ((parityBefore F (Function.update g i u) j).negOnePow : ℤ) =
      (if i < j then -1 else 1) * ((parityBefore F g j).negOnePow : ℤ) := by
  simp only [parityBefore, sum_update (fun l x => (((F l).parity x).val : ℤ)) g i u,
    Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h
  · rw [negOnePow_parity_add, if_neg (by rw [hu]; simp)]
  · simp

/-- A change at one place that keeps the homological degree keeps that before every place. -/
theorem homDegreeBefore_update {g : ∀ i, (F i).Gen} {i : Fin m} {u : (F i).Gen}
    {j : Fin m} (hu : i < j → (F i).homDegree u = (F i).homDegree (g i)) :
    homDegreeBefore F (Function.update g i u) j = homDegreeBefore F g j := by
  simp only [homDegreeBefore, sum_update (fun l x => (F l).homDegree x) g i u,
    Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h <;> simp [hu, h]

/-- **Homotopic differentials of the complexes of the factors give the same homology.** -/
theorem cocycles_coboundaries_withDelta {γ : ℤ} {w : Fin m → MvPolynomial σ k}
    (hF : ∀ i, (F i).IsMorphic wt γ (w i))
    (δ' η : ∀ i, (F i).Gen → (F i).Gen →₀ MvPolynomial σ k)
    (hη : ∀ i g h, η i g h ≠ 0 →
      (F i).parity h = (F i).parity g + 1 ∧ (F i).homDegree h = (F i).homDegree g + 1)
    (hh : ∀ i g, δ' i g - (F i).δ g =
      Finsupp.linearCombination (MvPolynomial σ k) (η i) ((F i).d g) +
        Finsupp.linearCombination (MvPolynomial σ k) (F i).d (η i g))
    (ε : ZMod 2) (i j : ℤ) :
    cocycles (fun l => (F l).withDelta (δ' l)) wt ε i j = cocycles F wt ε i j ∧
      coboundaries (fun l => (F l).withDelta (δ' l)) wt ε i j = coboundaries F wt ε i j := by
  classical
  let F' : Fin m → Factor k σ := fun l => (F l).withDelta (δ' l)
  set s : Fin m → (∀ i, (F i).Gen) → ℤ := fun l g => ((parityBefore F g l).negOnePow : ℤ) with hs
  set s' : Fin m → (∀ i, (F i).Gen) → ℤ := fun l g => ((homDegreeBefore F g l).negOnePow : ℤ)
    with hs'
  let T : Fin m → Total F →ₗ[MvPolynomial σ k] Total F := fun l =>
    Finsupp.linearCombination (MvPolynomial σ k)
      fun h => s l h • ((F l).d (h l)).mapDomain (Function.update h l)
  let H : Fin m → Total F →ₗ[MvPolynomial σ k] Total F := fun l =>
    Finsupp.linearCombination (MvPolynomial σ k)
      fun h => (s l h * s' l h) • (η l (h l)).mapDomain (Function.update h l)
  have hsq : ∀ l g, s l g * s l g = 1 := fun l g => by
    simp only [hs, ← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hdp : ∀ (g : ∀ i, (F i).Gen) l, ∀ u ∈ ((F l).d (g l)).support,
      (F l).parity u = (F l).parity (g l) + 1 ∧ (F l).homDegree u = (F l).homDegree (g l) :=
    fun g l u hu => by
      simpa using not_imp_comm.1 ((hF l).d_mem (g l) u).1 (Finsupp.mem_support_iff.1 hu)
  have hdupd : ∀ (g : ∀ i, (F i).Gen) l l', ∀ u ∈ ((F l).d (g l)).support,
      s l' (Function.update g l u) = (if l < l' then -1 else 1) * s l' g ∧
        s' l' (Function.update g l u) = s' l' g := fun g l l' u hu =>
    ⟨negOnePow_parityBefore_update (hdp g l u hu).1 l',
      by rw [hs']; simp only [homDegreeBefore_update fun _ => (hdp g l u hu).2]⟩
  have heupd : ∀ (g : ∀ i, (F i).Gen) l l', ∀ u ∈ (η l (g l)).support,
      s l' (Function.update g l u) = (if l < l' then -1 else 1) * s l' g := fun g l l' u hu =>
    negOnePow_parityBefore_update (hη l _ u (Finsupp.mem_support_iff.1 hu)).1 l'
  have hanti : ∀ g l l', l ≠ l' →
      H l (T l' (Finsupp.single g 1)) + T l' (H l (Finsupp.single g 1)) = 0 := fun g l l' hne => by
    simp only [T, H, Finsupp.linearCombination_single, one_smul]
    rw [slot_comm (s l') (fun g => s l g * s' l g) (fun l => (F l).d) η g hne.symm (-1)
        fun u hu v hv => ?_, neg_one_smul, neg_add_cancel]
    rw [(hdupd g l' l u hu).1, (hdupd g l' l u hu).2, heupd g l l' v hv]
    rcases lt_or_gt_of_ne hne with h | h <;> simp [h, h.not_gt] <;> ring
  have hdiag : ∀ g l, H l (T l (Finsupp.single g 1)) + T l (H l (Finsupp.single g 1)) =
      s' l g • (δ' l (g l) - (F l).δ (g l)).mapDomain (Function.update g l) := fun g l => by
    simp only [T, H, Finsupp.linearCombination_single, one_smul]
    rw [slot_self (s l) (fun g => s l g * s' l g) (fun l => (F l).d) η g l fun u hu => by
        rw [(hdupd g l l u hu).1, (hdupd g l l u hu).2, if_neg (lt_irrefl l), one_mul],
      slot_self (fun g => s l g * s' l g) (s l) η (fun l => (F l).d) g l fun u hu => by
        rw [heupd g l l u hu, if_neg (lt_irrefl l), one_mul]]
    rw [hh, Finsupp.mapDomain_add, smul_add]
    congr 1
    · rw [← mul_assoc, hsq, one_mul]
    · rw [mul_right_comm, hsq, one_mul]
  have hD : totalD F = ∑ l, T l := Finsupp.lhom_ext fun g p => by
    simp only [totalD, T, LinearMap.sum_apply, Finsupp.linearCombination_single, Finset.smul_sum]
    rfl
  have hΔ : ∀ x, totalDelta F' x - totalDelta F x =
      (∑ l, H l) (totalD F x) + totalD F ((∑ l, H l) x) := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add] at hx hy ⊢
      rw [add_sub_add_comm, hx, hy]
      abel
    | single g p =>
      rw [show Finsupp.single g p = p • Finsupp.single g (1 : MvPolynomial σ k) by simp,
        map_smul, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_sub, ← smul_add]
      refine congrArg (p • ·) ?_
      rw [totalDelta, totalDelta, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, one_smul, one_smul, ← Finset.sum_sub_distrib, hD]
      simp only [LinearMap.sum_apply, map_sum]
      rw [Finset.sum_comm (f := fun l' l => T l (H l' _)), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_eq_single l
        (fun l' _ hne => hanti g l' l hne) (fun h => absurd (Finset.mem_univ l) h),
        hdiag, Finsupp.mapDomain_sub, smul_sub]
      rfl
  have hcyc : ∀ x, totalD F x = 0 →
      totalDelta F' x - totalDelta F x ∈ LinearMap.range ((totalD F).restrictScalars k) :=
    fun x hx => ⟨(∑ l, H l) x, by
      rw [hΔ, hx, map_zero, zero_add, LinearMap.restrictScalars_apply]⟩
  have hco : cocycles F' wt ε i j = cocycles F wt ε i j := by
    ext x
    refine and_congr_right fun hx => ?_
    exact (Submodule.sub_mem_iff_left _ (hcyc x hx.2)).symm.trans
      (by rw [LinearMap.restrictScalars_apply, sub_sub_cancel]; rfl)
  have hbo : coboundaries F' wt ε i j = coboundaries F wt ε i j := by
    refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;>
      rintro _ ⟨x, hx, rfl⟩
    · rw [LinearMap.restrictScalars_apply, ← sub_add_cancel (totalDelta F' x) (totalDelta F x)]
      exact add_mem (le_sup_left (α := Submodule k (Total F)) (hcyc x hx.2))
        (le_sup_right (α := Submodule k (Total F)) ⟨x, hx, rfl⟩)
    · rw [LinearMap.restrictScalars_apply, ← sub_sub_cancel (totalDelta F' x) (totalDelta F x)]
      exact sub_mem (le_sup_right (α := Submodule k (Total F)) ⟨x, hx, rfl⟩)
        (le_sup_left (α := Submodule k (Total F)) (hcyc x hx.2))
  exact ⟨hco, hbo⟩

/-- The coefficients of an element rescaled on the basis of the tensor product. -/
theorem totalScale_apply {ι : Type} (P : ι → k) (x : ι →₀ MvPolynomial σ k) (g : ι) :
    Finsupp.linearCombination (MvPolynomial σ k) (fun h => Finsupp.single h (C (P h))) x g =
      C (P g) * x g := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, Finsupp.add_apply, hx, hy, Finsupp.add_apply, mul_add]
  | single g' p =>
    rw [Finsupp.linearCombination_single]
    by_cases e : g' = g
    · subst e
      simp [mul_comm]
    · simp [e]

/-- Units on the bases that are constant along `d` commute with `d`, and carry `δ` to its
conjugate. -/
theorem scale_totalD {m : ℕ} (F : Fin m → Factor k σ) (c : ∀ l, (F l).Gen → kˣ)
    (hc : ∀ l g h, (F l).d g h ≠ 0 → c l h = c l g) (x : Total F) :
    let π : Total F →ₗ[MvPolynomial σ k] Total F := Finsupp.linearCombination (MvPolynomial σ k)
      fun g => Finsupp.single g (C (∏ l, (c l (g l) : k)))
    π (totalD F x) = totalD F (π x) ∧
      π (totalDelta F x) = totalDelta (fun l => (F l).withDelta fun g =>
        ((c l g)⁻¹ : kˣ).val • (F l).rescale (fun h => (c l h : k)) ((F l).δ g)) (π x) := by
  classical
  intro π
  have hupd : ∀ (g : ∀ l, (F l).Gen) l u,
      (∏ l', (c l' (Function.update g l u l') : k)) =
        (∏ l', (c l' (g l') : k)) * (((c l (g l))⁻¹ : kˣ).val * c l u) := by
    intro g l u
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), Function.update_self,
      Finset.prod_congr rfl fun l' hl' => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hl')]]
    linear_combination (-(c l u : k) *
      ∏ l' ∈ Finset.univ.erase l, (c l' (g l') : k)) * Units.mul_inv (c l (g l))
  have hslot : ∀ (g : ∀ l, (F l).Gen) l (y : (F l).Gen →₀ MvPolynomial σ k),
      π (y.mapDomain (Function.update g l)) =
        (C (∏ l', (c l' (g l') : k)) : MvPolynomial σ k) •
          (((c l (g l))⁻¹ : kˣ).val • (F l).rescale (fun h => (c l h : k)) y).mapDomain
            (Function.update g l) := fun g l y => by
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y z hy hz =>
      simp only [map_add, Finsupp.mapDomain_add, smul_add, hy, hz]
    | single u p =>
      simp only [π, Factor.rescale, Finsupp.mapDomain_single, Finsupp.linearCombination_single,
        Finsupp.smul_single, smul_eq_mul, hupd, map_mul, MvPolynomial.smul_eq_C_mul]
      congr 1
      ring
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx.1, hy.1, hx.2, hy.2, and_self]
  | single g p =>
    have hd : ∀ l, ((c l (g l))⁻¹ : kˣ).val • (F l).rescale (fun h => (c l h : k))
        ((F l).d (g l)) = (F l).d (g l) := fun l => Finsupp.ext fun h => by
      rw [Finsupp.smul_apply, Factor.rescale_apply, MvPolynomial.smul_eq_C_mul, ← mul_assoc,
        ← map_mul]
      by_cases e : (F l).d (g l) h = 0
      · rw [e, mul_zero]
      · rw [hc l (g l) h e, Units.inv_mul, map_one, one_mul]
    have hg : π (Finsupp.single g p) =
        Finsupp.single g (p * C (∏ l, (c l (g l) : k))) := by
      simp [π]
    rw [hg]
    constructor
    · rw [totalD, Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smul,
        map_sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_zsmul, hslot, hd, smul_comm _ (C _ : MvPolynomial σ k), smul_smul]
    · rw [totalDelta, Finsupp.linearCombination_single]
      refine Eq.trans ?_ (Finsupp.linearCombination_single _ _ _).symm
      rw [map_smul, map_sum, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_zsmul, hslot, smul_comm _ (C _ : MvPolynomial σ k), smul_smul]
      rfl

/-- Rescaling the bases by units constant along `d` keeps a factor morphic. -/
theorem Factor.IsMorphic.rescaled {F : Factor k σ} {γ : ℤ} {w : MvPolynomial σ k}
    (hF : F.IsMorphic wt γ w) (c : F.Gen → kˣ) (hc : ∀ g h, F.d g h ≠ 0 → c h = c g) :
    (F.withDelta fun g => ((c g)⁻¹ : kˣ).val • F.rescale (fun h => (c h : k)) (F.δ g)).IsMorphic
      wt γ w := by
  refine ⟨hF.sq, fun g => ?_, hF.d_mem, fun g h hne => hF.δ_label g h fun h0 => hne ?_⟩
  · have hr : ∀ y : F.Gen →₀ MvPolynomial σ k,
        F.rescale (fun h => (c h : k)) (Finsupp.linearCombination _ F.d y) =
          Finsupp.linearCombination _ F.d (F.rescale (fun h => (c h : k)) y) := fun y => by
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y z hy hz => simp only [map_add, hy, hz]
      | single u p =>
        refine Finsupp.ext fun h => ?_
        rw [Finsupp.linearCombination_single, map_smul, Finsupp.smul_apply, Factor.rescale_apply,
          show F.rescale (fun h => (c h : k)) (Finsupp.single u p) =
              Finsupp.single u (p * C (c u : k)) by simp [Factor.rescale],
          Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
        by_cases e : F.d u h = 0
        · simp [e]
        · rw [hc u h e]
          ring
    show Finsupp.linearCombination _ _ (F.d g) = Finsupp.linearCombination _ F.d (_ • _)
    rw [LinearMap.map_smul_of_tower, ← hr, ← hF.comm, Finsupp.linearCombination_apply,
      Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [map_smul, ← hc g h (Finsupp.mem_support_iff.1 hh), smul_comm]
    rfl
  · show (_ • _ : F.Gen →₀ MvPolynomial σ k) h = 0
    rw [Finsupp.smul_apply, Factor.rescale_apply, h0, mul_zero, smul_zero]

/-- **Differentials that differ by units on the basis and homotopies give the same homology.** -/
theorem nonempty_totalHomology_equiv_of_rescaling {γ : ℤ} {w : Fin m → MvPolynomial σ k}
    (hT : IsTotalComplex F wt γ) (hF : ∀ i, (F i).IsMorphic wt γ (w i)) {m' : ℕ}
    {F' : Fin m' → Factor k σ} (hm : m = m')
    (hF' : ∀ i, (F i).IsHomotopyRescaling (F' (Fin.cast hm i))) (ε : ZMod 2) (i j : ℤ) :
    Nonempty (totalHomology F wt ε i j ≃ₗ[k] totalHomology F' wt ε i j) := by
  classical
  subst hm
  choose c δ' η hF'' hc hη hh using hF'
  obtain rfl : F' = fun l => (F l).withDelta (δ' l) := funext hF''
  let δ₁ : ∀ l, (F l).Gen → (F l).Gen →₀ MvPolynomial σ k := fun l g =>
    ((c l g)⁻¹ : kˣ).val • (F l).rescale (fun h => (c l h : k)) ((F l).δ g)
  let P : (∀ l, (F l).Gen) → k := fun g => ∏ l, (c l (g l) : k)
  let Q : (∀ l, (F l).Gen) → k := fun g => ∏ l, (((c l (g l))⁻¹ : kˣ) : k)
  have hPQ : ∀ g, P g * Q g = 1 := fun g => by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun l _ => Units.mul_inv _
  let π : Total F →ₗ[MvPolynomial σ k] Total F :=
    Finsupp.linearCombination (MvPolynomial σ k) fun g => Finsupp.single g (C (P g))
  let π' : Total F →ₗ[MvPolynomial σ k] Total F :=
    Finsupp.linearCombination (MvPolynomial σ k) fun g => Finsupp.single g (C (Q g))
  have hcomm := fun x => scale_totalD F c hc x
  have h₁ : ∀ ε i j, ∀ x ∈ totalPiece F wt ε i j,
      π.restrictScalars k x ∈ totalPiece F wt ε i j := fun ε i j x hx g => by
    refine ⟨fun h => ?_, ?_⟩
    · rw [LinearMap.restrictScalars_apply, totalScale_apply, (hx g).1 h, mul_zero]
    · rw [LinearMap.restrictScalars_apply, totalScale_apply, ← zero_add (j - _)]
      exact (isWeightedHomogeneous_C wt _).mul (hx g).2
  obtain ⟨e⟩ := (transfer_totalHomology_bijective (F' := fun l => (F l).withDelta (δ₁ l))
    hT
    (π.restrictScalars k) (fun x => (hcomm x).1) (fun x => (hcomm x).2) h₁
    ⟨Function.LeftInverse.injective (g := π') fun x => Finsupp.ext fun g => by
      rw [LinearMap.restrictScalars_apply, totalScale_apply, totalScale_apply, ← mul_assoc,
        ← map_mul, mul_comm (Q g), hPQ, map_one, one_mul],
    Function.RightInverse.surjective (g := π') fun x => Finsupp.ext fun g => by
      rw [LinearMap.restrictScalars_apply, totalScale_apply, totalScale_apply, ← mul_assoc,
        ← map_mul, hPQ, map_one, one_mul]⟩).2 ε i j
  obtain ⟨hco, hbo⟩ := cocycles_coboundaries_withDelta (F := fun l => (F l).withDelta (δ₁ l))
    (fun l => (hF l).rescaled (c l) (hc l)) δ' η hη hh ε i j
  suffices f : totalHomology (fun l => (F l).withDelta (δ₁ l)) wt ε i j ≃ₗ[k]
      totalHomology (fun l => ((F l).withDelta (δ₁ l)).withDelta (δ' l)) wt ε i j from ⟨e.trans f⟩
  show ((cocycles (fun l => (F l).withDelta (δ₁ l)) wt ε i j).map
      (coboundaries (fun l => (F l).withDelta (δ₁ l)) wt ε i j).mkQ) ≃ₗ[k]
    ((cocycles (fun l => ((F l).withDelta (δ₁ l)).withDelta (δ' l)) wt ε i j).map
      (coboundaries (fun l => ((F l).withDelta (δ₁ l)).withDelta (δ' l)) wt ε i j).mkQ)
  rw [hco, hbo]

end FoamCat.ColouredKR
