/-
Ladders of divided powers and the values of a skew Howe functor on them.
-/
import Canon.Lemmas.FoamCategories.SkewHowe.Weights
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.QuantumGroup.Idempotented
import Canon.Lemmas.QuantumGroup.KBinomial

/-!
# Ladders of divided powers

* `FoamCat.diagEq_powerE`, `FoamCat.diagEq_powerF`: a rung of label `r` and a rung of label `1` in
  the same direction are `[r + 1]` times the rung of label `r + 1`.
* `FoamCat.ladderPower_zero`, `FoamCat.ladderPower_succ_E`, `FoamCat.ladderPower_succ_F`: the same
  between ladders at bounded weights.
* `FoamCat.map_glPower`: linear maps that respect products and units and send the generators to
  their ladders send the divided powers to the ladders with one rung of that label.
-/

universe u

open CategoryTheory PresentedBicategory QuantumGroup Skein Skein.CKM Skein.PlanarWebSignature
  Skein.PlanarWebCategory

namespace FoamCat

section Diagrams

variable {n : ℕ} {K : Type u} [CommRing K] (v : Kˣ)

/-- A rung to the left of label `r`, then one of label `1`. -/
theorem diagEq_powerE {r a b : ℕ} (ha : a + (r + 1) ≤ n) (h : r + 1 ≤ b) (hb : b ≤ n) :
    DiagEq (relations n v) ((strand n a) ++ (strand n b))
      ((strand n (a + (r + 1))) ++ (strand n (b - (r + 1))))
      (rungE K r a b * rungE K 1 (a + r) (b - r))
      (qInt v ((r : ℤ) + 1) • rungE K (r + 1) a b) := by
  have μa : mergeWeb (n := n) K a r ∈ webSpan K ((strand n a) ++ (strand n r)) (strand n (a + r))
      := mergeWeb_mem a r
  have σ' : splitWeb (n := n) K 1 (b - (r + 1)) ∈ webSpan K (strand n (b - r))
      ((strand n 1) ++ (strand n (b - (r + 1)))) :=
    split_mem_of_eq (by omega)
  have e₁ := diagEq_slide (rel := relations n v) [] [] [] μa σ'
  have ea := ((splitAssoc_diagEq v (K := K) (a := r) (b := 1) (c := b - (r + 1))
    (show r + 1 + (b - (r + 1)) ≤ n by omega)).whisk (strand n a) []).symm
  rw [show r + 1 + (b - (r + 1)) = b by omega, show 1 + (b - (r + 1)) = b - r by omega] at ea
  have ec := (mergeAssoc_diagEq v (K := K) (a := a) (b := r) (c := 1) (by omega)).whisk []
    (strand n (b - (r + 1)))
  rw [show a + r + 1 = a + (r + 1) by omega] at ec
  have ed := (bigon_diagEq v (K := K) (a := r) (b := 1) (show r + 1 ≤ n by omega)).whisk
    (strand n a) (strand n (b - (r + 1)))
  rw [Skein.CKM.qBinomial_succ_self] at ed
  simp only [List.append_assoc, List.nil_append, List.append_nil, map_mul, map_smul, map_one,
    whisk_whisk] at e₁ ea ec ed
  have hS : whisk K (strand n a) [] (splitWeb (n := n) K r (b - r)) ∈
      webSpan K ((strand n a) ++ (strand n b))
        ((strand n a) ++ ((strand n r) ++ (strand n (b - r)))) :=
    whisk_mem _ _ (split_mem_of_eq (show r + (b - r) = b by omega)) (by simp) (by simp)
  have hM : whisk K [] (strand n (b - (r + 1))) (mergeWeb (n := n) K (a + r) 1) ∈
      webSpan K ((strand n (a + r)) ++ ((strand n 1) ++ (strand n (b - (r + 1)))))
        ((strand n (a + (r + 1))) ++ (strand n (b - (r + 1)))) :=
    whisk_mem _ _ (mergeWeb_mem (a + r) 1) (by simp)
      (by simp [show a + r + 1 = a + (r + 1) by omega])
  have hS0 : whisk K (strand n a) [] (splitWeb (n := n) K (r + 1) (b - (r + 1))) ∈
      webSpan K ((strand n a) ++ (strand n b))
        ((strand n a) ++ ((strand n (r + 1)) ++ (strand n (b - (r + 1))))) :=
    whisk_mem _ _ (split_mem_of_eq (show r + 1 + (b - (r + 1)) = b by omega)) (by simp) (by simp)
  have hM0 : whisk K [] (strand n (b - (r + 1))) (mergeWeb (n := n) K a (r + 1)) ∈
      webSpan K ((strand n a) ++ ((strand n (r + 1)) ++ (strand n (b - (r + 1)))))
        ((strand n (a + (r + 1))) ++ (strand n (b - (r + 1)))) :=
    whisk_mem _ _ (mergeWeb_mem a (r + 1)) (by simp) (by simp)
  have h₁ := ((DiagEq.refl (rel := relations n v) hS).mul e₁).mul
    (DiagEq.refl (rel := relations n v) hM)
  have h₂ := ea.mul ec
  have h₃ := ((DiagEq.refl (rel := relations n v) hS0).mul ed).mul
    (DiagEq.refl (rel := relations n v) hM0)
  refine (DiagEq.of_eq h₁.mem_left ?_).symm.trans (h₁.trans ?_)
  · simp only [rungE_eq (show r ≤ b by omega), rungE_eq (show 1 ≤ b - r by omega),
      show b - r - 1 = b - (r + 1) by omega, mul_assoc]
  refine (DiagEq.of_eq h₂.mem_left ?_).symm.trans (h₂.trans ?_)
  · simp only [mul_assoc]
  refine (DiagEq.of_eq h₃.mem_left ?_).symm.trans (h₃.trans (DiagEq.of_eq h₃.mem_right ?_))
  · simp only [mul_assoc]
  · simp only [rungE_eq h, mul_smul_comm, smul_mul_assoc, mul_one]

/-- A rung to the right of label `1`, then one of label `r`. -/
theorem diagEq_powerF {r a b : ℕ} (h : r + 1 ≤ a) (ha : a ≤ n) (hb : b + (r + 1) ≤ n) :
    DiagEq (relations n v) ((strand n a) ++ (strand n b))
      ((strand n (a - (r + 1))) ++ (strand n (b + (r + 1))))
      (rungF K 1 a b * rungF K r (a - 1) (b + 1))
      (qInt v ((r : ℤ) + 1) • rungF K (r + 1) a b) := by
  have e := baseRelation.squareRemoval (v := v) a b r 1 ha h hb
  rw [Skein.CKM.qBinomial_succ_self] at e
  exact baseRelation_diagEq v e
    (mul_mem_cells (y := (strand n (a - 1)) ++ (strand n (b + 1))) (rungF_mem (by omega) rfl)
      (rungF_mem (by omega) (by omega)))
    (Submodule.smul_mem _ _ (rungF_mem (by omega) (by omega)))

end Diagrams

variable {m : ℕ} (n : ℕ)

/-- A ladder with a rung of label `0` is made of vertical strands. -/
theorem ladderPower_zero {lam : Fin m → ℤ} (hl : IsBounded n lam) (e : ℤˣ) (i : Fin (m - 1))
    (h : lam + (((0 : ℕ) : ℤ) * (e : ℤ)) • (ReductiveDatum.gl m).root i = lam) :
    ladderPower n 0 e i lam lam h = 𝟙 _ := by
  have ha := hl (leftUpright i)
  have hb := hl (rightUpright i)
  have hd : rungDiagram n 0 e i lam = 1 := by
    have h₁ : ¬ n < (lam (leftUpright i)).toNat := by omega
    have h₂ : ¬ n < (lam (rightUpright i)).toNat := by omega
    simp [rungDiagram, rungE, rungF, splitWeb, mergeWeb, h₁, h₂]
  rw [ladderPower, dif_pos ⟨hl, hl⟩]
  exact homMk_congr hd

/-- The entries at the two uprights after a rung of label `r`. -/
theorem power_entries {r : ℕ} {e : ℤˣ} {i : Fin (m - 1)} {lam mu : Fin m → ℤ}
    (h : lam + ((r : ℤ) * (e : ℤ)) • (ReductiveDatum.gl m).root i = mu) :
    mu (leftUpright i) = lam (leftUpright i) + r * (e : ℤ) ∧
      mu (rightUpright i) = lam (rightUpright i) - r * (e : ℤ) ∧
      ∀ a, a ≠ leftUpright i → a ≠ rightUpright i → mu a = lam a := by
  have hne : leftUpright i ≠ rightUpright i := fun he => by
    simp [leftUpright, rightUpright, Fin.ext_iff] at he
  have val : ∀ a, mu a = lam a + ((r : ℤ) * (e : ℤ)) * ((if a = leftUpright i then 1 else 0) -
      if a = rightUpright i then 1 else 0) := fun a => by
    rw [← h]
    simp only [ReductiveDatum.gl, Pi.single_apply, leftUpright, rightUpright,
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    split_ifs <;> simp_all [Fin.ext_iff]
  refine ⟨?_, ?_, fun a h₁ h₂ => ?_⟩ <;> rw [val]
  · rw [if_pos rfl, if_neg hne]; ring
  · rw [if_neg hne.symm, if_pos rfl]; ring
  · rw [if_neg h₁, if_neg h₂]; ring

/-- A weight between two bounded weights on the path of a divided power is bounded. -/
theorem isBounded_between_power {r s : ℕ} (hs : s ≤ r) {e : ℤˣ} {i : Fin (m - 1)}
    {lam mid mu : Fin m → ℤ} (hl : IsBounded n lam) (hm : IsBounded n mu)
    (h : lam + ((r : ℤ) * (e : ℤ)) • (ReductiveDatum.gl m).root i = mu)
    (h' : lam + ((s : ℤ) * (e : ℤ)) • (ReductiveDatum.gl m).root i = mid) : IsBounded n mid := by
  intro a
  obtain ⟨p₁, p₂, p₃⟩ := power_entries h
  obtain ⟨q₁, q₂, q₃⟩ := power_entries h'
  have := hl a
  have := hm a
  by_cases h₁ : a = leftUpright i
  · subst h₁; rcases Int.units_eq_one_or e with rfl | rfl <;> push_cast at * <;> omega
  by_cases h₂ : a = rightUpright i
  · subst h₂; rcases Int.units_eq_one_or e with rfl | rfl <;> push_cast at * <;> omega
  rw [q₃ a h₁ h₂]; exact hl a

/-- The labels outside the two uprights are not changed by a rung. -/
theorem power_outside {r : ℕ} {e : ℤˣ} {i : Fin (m - 1)} {lam mu : Fin m → ℤ}
    (h : lam + ((r : ℤ) * (e : ℤ)) • (ReductiveDatum.gl m).root i = mu) :
    (labels mu).take i = (labels lam).take i ∧
      (labels mu).drop (i + 2) = (labels lam).drop (i + 2) := by
  obtain ⟨-, -, p₃⟩ := power_entries h
  constructor
  · exact take_labels_congr fun a ha => p₃ a (fun hc => by subst hc; simp [leftUpright] at ha)
      (fun hc => by subst hc; simp [rightUpright] at ha)
  · exact drop_labels_congr fun a ha => p₃ a (fun hc => by subst hc; simp [leftUpright] at ha)
      (fun hc => by subst hc; simp [rightUpright] at ha)

/-- The words around the two uprights of a node. -/
theorem labelWord_cut {lam : Fin m → ℤ} (i : Fin (m - 1)) {a b : ℕ}
    (ha : (lam (leftUpright i)).toNat = a) (hb : (lam (rightUpright i)).toNat = b) :
    labelWord n ((labels lam).take i) ++ (strand n a ++ strand n b) ++
      labelWord n ((labels lam).drop (i + 2)) = (weightObj n lam).word := by
  conv_rhs =>
    rw [weightObj, labels_eq_cut lam (show (rightUpright i : ℕ) = leftUpright i + 1 from rfl)]
  subst ha hb
  simp [labelWord, leftUpright, rightUpright, List.append_assoc]

/-- `E^(r)` then `E` is `[r + 1]` times `E^(r + 1)` on ladders. -/
theorem ladderPower_succ_E {r : ℕ} {i : Fin (m - 1)} {lam mid mu : Fin m → ℤ}
    (hl : IsBounded n lam) (hm : IsBounded n mu)
    (h₁ : lam + ((r : ℤ) * ((1 : ℤˣ) : ℤ)) • (ReductiveDatum.gl m).root i = mid)
    (h₂ : mid + ((1 : ℤˣ) : ℤ) • (ReductiveDatum.gl m).root i = mu)
    (h : lam + (((r + 1 : ℕ) : ℤ) * ((1 : ℤˣ) : ℤ)) • (ReductiveDatum.gl m).root i = mu) :
    ladderPower n r 1 i lam mid h₁ ≫ ladderRung n 1 i mid mu h₂ =
      qInt Udot.indeterminate ((r : ℤ) + 1) • ladderPower n (r + 1) 1 i lam mu h := by
  have hd := isBounded_between_power n (show r ≤ r + 1 by omega) hl hm h h₁
  rw [ladderRung, ladderPower, ladderPower, ladderPower, dif_pos ⟨hl, hd⟩, dif_pos ⟨hd, hm⟩,
    dif_pos ⟨hl, hm⟩]
  obtain ⟨q₁, q₂, -⟩ := power_entries h₁
  obtain ⟨p₁, p₂, -⟩ := power_entries h
  obtain ⟨ht, hr⟩ := power_outside h₁
  obtain ⟨ht', hr'⟩ := power_outside h
  have := hl (leftUpright i); have := hl (rightUpright i)
  have := hm (leftUpright i); have := hm (rightUpright i)
  push_cast at q₁ q₂ p₁ p₂
  obtain ⟨a, hx⟩ : ∃ a : ℕ, lam (leftUpright i) = a := ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
  obtain ⟨b, hy⟩ : ∃ b : ℕ, lam (rightUpright i) = b := ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
  have key := (diagEq_powerE Udot.indeterminate (n := n) (K := RatFunc ℚ) (r := r) (a := a)
    (b := b) (by omega) (by omega) (by omega)).whisk (labelWord n ((labels lam).take i))
      (labelWord n ((labels lam).drop (i + 2)))
  have hx' := labelWord_cut n i (show (lam (leftUpright i)).toNat = a by omega)
    (show (lam (rightUpright i)).toNat = b by omega)
  have hy' := labelWord_cut n (lam := mu) i (show (mu (leftUpright i)).toNat = a + (r + 1) by omega)
    (show (mu (rightUpright i)).toNat = b - (r + 1) by omega)
  rw [ht', hr'] at hy'
  refine (Hom₂.comp_mk _ _).trans (Eq.trans ?_ (Hom₂.mk_smul _ _))
  refine Eq.trans ?_ ((key.cast hx' hy').mk_eq.trans ?_)
  · refine homMk_congr ?_
    simp only [rungDiagram, map_mul, if_pos]
    rw [ht, hr, show (mid (leftUpright i)).toNat = a + r by omega,
      show (mid (rightUpright i)).toNat = b - r by omega,
      show (lam (leftUpright i)).toNat = a by omega,
      show (lam (rightUpright i)).toNat = b by omega]
  · refine homMk_congr ?_
    simp only [rungDiagram, map_smul, if_pos]
    rw [show (lam (leftUpright i)).toNat = a by omega,
      show (lam (rightUpright i)).toNat = b by omega]

/-- `F` then `F^(r)` is `[r + 1]` times `F^(r + 1)` on ladders. -/
theorem ladderPower_succ_F {r : ℕ} {i : Fin (m - 1)} {lam mid mu : Fin m → ℤ}
    (hl : IsBounded n lam) (hm : IsBounded n mu)
    (h₁ : lam + ((-1 : ℤˣ) : ℤ) • (ReductiveDatum.gl m).root i = mid)
    (h₂ : mid + ((r : ℤ) * ((-1 : ℤˣ) : ℤ)) • (ReductiveDatum.gl m).root i = mu)
    (h : lam + (((r + 1 : ℕ) : ℤ) * ((-1 : ℤˣ) : ℤ)) • (ReductiveDatum.gl m).root i = mu) :
    ladderRung n (-1) i lam mid h₁ ≫ ladderPower n r (-1) i mid mu h₂ =
      qInt Udot.indeterminate ((r : ℤ) + 1) • ladderPower n (r + 1) (-1) i lam mu h := by
  have h₁' : lam + (((1 : ℕ) : ℤ) * ((-1 : ℤˣ) : ℤ)) • (ReductiveDatum.gl m).root i = mid := by
    simpa using h₁
  have hd := isBounded_between_power n (show 1 ≤ r + 1 by omega) hl hm h h₁'
  rw [ladderRung, ladderPower, ladderPower, ladderPower, dif_pos ⟨hl, hd⟩, dif_pos ⟨hd, hm⟩,
    dif_pos ⟨hl, hm⟩]
  obtain ⟨q₁, q₂, -⟩ := power_entries h₁'
  obtain ⟨p₁, p₂, -⟩ := power_entries h
  obtain ⟨ht, hr⟩ := power_outside h₁'
  obtain ⟨ht', hr'⟩ := power_outside h
  have := hl (leftUpright i); have := hl (rightUpright i)
  have := hm (leftUpright i); have := hm (rightUpright i)
  push_cast at q₁ q₂ p₁ p₂
  obtain ⟨a, hx⟩ : ∃ a : ℕ, lam (leftUpright i) = a := ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
  obtain ⟨b, hy⟩ : ∃ b : ℕ, lam (rightUpright i) = b := ⟨_, (Int.toNat_of_nonneg (by omega)).symm⟩
  have key := (diagEq_powerF Udot.indeterminate (n := n) (K := RatFunc ℚ) (r := r) (a := a)
    (b := b) (by omega) (by omega) (by omega)).whisk (labelWord n ((labels lam).take i))
      (labelWord n ((labels lam).drop (i + 2)))
  have hx' := labelWord_cut n i (show (lam (leftUpright i)).toNat = a by omega)
    (show (lam (rightUpright i)).toNat = b by omega)
  have hy' := labelWord_cut n (lam := mu) i (show (mu (leftUpright i)).toNat = a - (r + 1) by omega)
    (show (mu (rightUpright i)).toNat = b + (r + 1) by omega)
  rw [ht', hr'] at hy'
  refine (Hom₂.comp_mk _ _).trans (Eq.trans ?_ (Hom₂.mk_smul _ _))
  refine Eq.trans ?_ ((key.cast hx' hy').mk_eq.trans ?_)
  · refine homMk_congr ?_
    simp only [rungDiagram, map_mul, if_neg (show ¬ (-1 : ℤˣ) = 1 by decide)]
    rw [ht, hr, show (mid (leftUpright i)).toNat = a - 1 by omega,
      show (mid (rightUpright i)).toNat = b + 1 by omega,
      show (lam (leftUpright i)).toNat = a by omega,
      show (lam (rightUpright i)).toNat = b by omega]
  · refine homMk_congr ?_
    simp only [rungDiagram, map_smul, if_neg (show ¬ (-1 : ℤˣ) = 1 by decide)]
    rw [show (lam (leftUpright i)).toNat = a by omega,
      show (lam (rightUpright i)).toNat = b by omega]

/-- The class of a divided power. -/
theorem glPower_eq_mk (r : ℕ) (e : ℤˣ) (i : Fin (m - 1)) (lam mu : Fin m → ℤ)
    (h : lam + ((r : ℤ) * (e : ℤ)) • (ReductiveDatum.gl m).root i = mu) :
    glPower r e i lam mu h = UdotOver.mk (glCartan m) (ReductiveDatum.gl m).root
      (ReductiveDatum.gl m).coroot (RatFunc ℚ) Udot.indeterminate lam mu
      (Udot.wtDiv (ReductiveDatum.gl m).root [(e, i, r)]) (by simpa [Udot.wtDiv] using h)
      ⟨_, UdotOver.divWordFree_mem_wtSpan (glCartan m) (ReductiveDatum.gl m).root (RatFunc ℚ)
          Udot.indeterminate [(e, i, r)]⟩ :=
  rfl

/-- The products of a divided power and a generator are multiples of the next divided power. -/
theorem glPower_succ (r : ℕ) (e : ℤˣ) (i : Fin (m - 1)) {lam mid mid' mu : Fin m → ℤ}
    (h₁ : lam + ((r : ℤ) * (e : ℤ)) • (ReductiveDatum.gl m).root i = mid)
    (h₂ : mid + (e : ℤ) • (ReductiveDatum.gl m).root i = mu)
    (h₁' : lam + (e : ℤ) • (ReductiveDatum.gl m).root i = mid')
    (h₂' : mid' + ((r : ℤ) * (e : ℤ)) • (ReductiveDatum.gl m).root i = mu)
    (h : lam + (((r + 1 : ℕ) : ℤ) * (e : ℤ)) • (ReductiveDatum.gl m).root i = mu) :
    UdotOver.comp (glCartan m) (ReductiveDatum.gl m).root (ReductiveDatum.gl m).coroot (RatFunc ℚ)
        Udot.indeterminate lam mid mu (glGen e i mid mu h₂) (glPower r e i lam mid h₁) =
        qInt Udot.indeterminate ((r : ℤ) + 1) • glPower (r + 1) e i lam mu h ∧
      UdotOver.comp (glCartan m) (ReductiveDatum.gl m).root (ReductiveDatum.gl m).coroot (RatFunc ℚ)
        Udot.indeterminate lam mid' mu (glPower r e i mid' mu h₂') (glGen e i lam mid' h₁') =
        qInt Udot.indeterminate ((r : ℤ) + 1) • glPower (r + 1) e i lam mu h := by
  have hv : ∀ j : ℕ, j ≠ 0 → Udot.indeterminate ^ j ≠ 1 := fun j hj he => by
    have := ratFuncX_zpow_eq_one (j : ℤ) ((zpow_natCast _ j).trans he)
    omega
  have hq : Udot.indeterminate ^ (glCartan m).d i = Udot.indeterminate := pow_one _
  let x := FreeAlgebra.ι (RatFunc ℚ) ((e, i) : ℤˣ × Fin (m - 1))
  have hw : ∀ s : ℕ, UdotOver.divWordFree (glCartan m) (RatFunc ℚ) Udot.indeterminate [(e, i, s)] =
      dividedPowerB Udot.indeterminate x s := fun s => by
    rw [UdotOver.divWordFree_singleton, hq]
  have scale : ∀ a : FreeAlgebra (RatFunc ℚ) (ℤˣ × Fin (m - 1)),
      a = qInt Udot.indeterminate ((r : ℤ) + 1) • dividedPowerB Udot.indeterminate x (r + 1) →
      UdotOver.mkFrom (glCartan m) (ReductiveDatum.gl m).root (ReductiveDatum.gl m).coroot
        (RatFunc ℚ) Udot.indeterminate lam a =
      qInt Udot.indeterminate ((r : ℤ) + 1) • (glPower (r + 1) e i lam mu h).1 := fun a ha => by
    rw [ha, UdotOver.mkFrom_smul, ← hw]
    rfl
  rw [glGen, glGen, glPower_eq_mk 1, glPower_eq_mk r, glPower_eq_mk 1, glPower_eq_mk r,
    UdotOver.comp_mk, UdotOver.comp_mk]
  refine ⟨Subtype.ext (scale _ ?_), Subtype.ext (scale _ ?_)⟩
  · simp only [hw]
    rw [show dividedPowerB Udot.indeterminate x 1 = x by simp [dividedPowerB]]
    exact KBinomial.mul_dividedPower hv x r
  · simp only [hw]
    rw [show dividedPowerB Udot.indeterminate x 1 = x by simp [dividedPowerB]]
    exact KBinomial.dividedPower_mul hv x r

variable {n}

/-- Maps with the properties of a functor of skew Howe duality on the idempotents, products and
generators send each divided power to the ladder with one rung of that label. -/
theorem map_glPower
    (φ : ∀ lam mu : Fin m → ℤ,
      GlUdotHom lam mu →ₗ[RatFunc ℚ] (weightObj n lam ⟶ weightObj n mu))
    (h0 : ∀ lam mu, ¬ (IsBounded n lam ∧ IsBounded n mu) → φ lam mu = 0)
    (h1 : ∀ lam, IsBounded n lam → φ lam lam (UdotOver.one (glCartan m)
      (ReductiveDatum.gl m).root (ReductiveDatum.gl m).coroot (RatFunc ℚ) Udot.indeterminate lam) =
        𝟙 _)
    (hc : ∀ lam mu nu (x : GlUdotHom mu nu) (y : GlUdotHom lam mu),
      φ lam nu (UdotOver.comp (glCartan m) (ReductiveDatum.gl m).root
        (ReductiveDatum.gl m).coroot (RatFunc ℚ) Udot.indeterminate lam mu nu x y) =
          φ lam mu y ≫ φ mu nu x)
    (hg : ∀ e i lam mu h, φ lam mu (glGen e i lam mu h) = ladderRung n e i lam mu h)
    (r : ℕ) : ∀ (e : ℤˣ) (i : Fin (m - 1)) (lam mu : Fin m → ℤ)
      (h : lam + ((r : ℤ) * (e : ℤ)) • (ReductiveDatum.gl m).root i = mu),
      φ lam mu (glPower r e i lam mu h) = ladderPower n r e i lam mu h := by
  induction r with
  | zero =>
    intro e i lam mu h
    obtain rfl : lam = mu := by simpa using h
    by_cases hl : IsBounded n lam
    · rw [ladderPower_zero n hl, ← h1 lam hl]
      refine congrArg _ (Subtype.ext (congrArg (UdotOver.mkFrom _ _ _ _ _ lam) ?_))
      simp [UdotOver.divWordFree_singleton, dividedPowerB, qFactorial_zero]
    · rw [h0 lam lam fun hb => hl hb.1, ladderPower, dif_neg fun hb => hl hb.1]
      rfl
  | succ r ih =>
    intro e i lam mu h
    by_cases hb : IsBounded n lam ∧ IsBounded n mu
    swap
    · rw [h0 lam mu hb, ladderPower, dif_neg hb]
      rfl
    have key : ∀ {mid mid'} (h₁ : lam + ((r : ℤ) * (e : ℤ)) • (ReductiveDatum.gl m).root i = mid)
        (h₂ : mid + (e : ℤ) • (ReductiveDatum.gl m).root i = mu)
        (h₁' : lam + (e : ℤ) • (ReductiveDatum.gl m).root i = mid')
        (h₂' : mid' + ((r : ℤ) * (e : ℤ)) • (ReductiveDatum.gl m).root i = mu),
        qInt Udot.indeterminate ((r : ℤ) + 1) • φ lam mu (glPower (r + 1) e i lam mu h) =
          qInt Udot.indeterminate ((r : ℤ) + 1) • ladderPower n (r + 1) e i lam mu h := by
      intro mid mid' h₁ h₂ h₁' h₂'
      obtain ⟨gE, gF⟩ := glPower_succ r e i h₁ h₂ h₁' h₂' h
      rcases Int.units_eq_one_or e with rfl | rfl
      · rw [← map_smul, ← gE, hc, ih, hg, ladderPower_succ_E n hb.1 hb.2 h₁ h₂ h]
      · rw [← map_smul, ← gF, hc, ih, hg, ladderPower_succ_F n hb.1 hb.2 h₁' h₂' h]
    exact smul_right_injective _
      (qInt_ne_zero Udot.indeterminate (fun j hj => ratFuncX_zpow_eq_one j hj)
        (show (r : ℤ) + 1 ≠ 0 by omega))
      (key rfl (by rw [← h]; push_cast; module) rfl (by rw [← h]; push_cast; module))

end FoamCat
