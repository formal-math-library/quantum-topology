import Canon.Lemmas.FurtherTheory.Soergel.KoszulPair
import Canon.Lemmas.Soergel.Crossing
import Canon.Soergel.ReducedHomology
import Mathlib.Algebra.MvPolynomial.Division

/-!
# Reduced homology of one crossing over any domain

One positive crossing on two strands closes to the unknot.  Its reduced homology is spanned by one
class, over every domain; over a field of characteristic zero this also follows from the invariance
under the Markov moves.

## Main results

* `FurtherTheory.exists_smul_reducedHomology_crossing`.
-/

noncomputable section

open Soergel BimoduleComplex TwistedAction
open scoped TensorProduct

namespace FurtherTheory

variable {k : Type} [CommRing k]

/-- On two strands the homology at the first strand is spanned by the class of `g` if every cycle is
a multiple of `g` up to boundaries and multiples of the variable. -/
theorem exists_smul_basepointHomology {M : BimoduleComplex k 2} {g : M.carrier}
    (hg : M.theta 1 g = 0) (hgd : M.d g = 0)
    (h0 : ∀ m n, M.theta 1 m = 0 → M.theta 1 n = 0 → M.d m = M.xl 0 n →
      ∃ (c : k) (e n' : M.carrier),
        M.theta 1 e = 0 ∧ M.theta 1 n' = 0 ∧ m = c • g + M.d e + M.xl 0 n')
    (h1 : ∀ m n p, M.d m = M.xl 0 n + M.theta 1 p → ∃ e n' p',
      m = M.d e + M.xl 0 n' + M.theta 1 p') :
    ∃ G : M.BasepointHomology (Finset.univ.erase 0) 0, ∀ z, ∃ c : k, z = c • G := by
  have hk : ∀ a b : M.carrier, M.theta 1 a = 0 →
      koszulPair a b ∈ LinearMap.ker (M.koszulOn (Finset.univ.erase 0)) := fun a b h => by
    rw [LinearMap.mem_ker, koszulOn_koszulPair, h]
    exact funext fun I => ite_self _
  have hk' : ∀ a b : M.carrier,
      koszulPair a b ∈ LinearMap.ker (M.koszulOn (Finset.univ.erase 0)) → M.theta 1 a = 0 :=
    fun a b h => by
      rw [LinearMap.mem_ker, koszulOn_koszulPair] at h
      exact (if_neg (Finset.singleton_ne_empty _)).symm.trans
        (congrFun h (⟨{1}, by decide⟩ : {I : Finset (Fin 2) // I ⊆ Finset.univ.erase 0}))
  let cls : ∀ a b : M.carrier, M.theta 1 a = 0 → M.HochschildTotal (Finset.univ.erase 0) :=
    fun a b h => Submodule.Quotient.mk ⟨koszulPair a b, hk a b h⟩
  have hcls : ∀ v : M.HochschildTotal (Finset.univ.erase 0), ∃ a b h, v = cls a b h := fun v => by
    obtain ⟨φ, rfl⟩ := Submodule.mkQ_surjective _ v
    have hφ := eq_koszulPair φ.1
    exact ⟨_, _, hk' _ _ (hφ ▸ φ.2), congrArg Submodule.Quotient.mk (Subtype.ext hφ)⟩
  have hθd : ∀ a, M.theta 1 a = 0 → M.theta 1 (M.d a) = 0 := fun a h => by
    have := LinearMap.congr_fun (commute_theta M (d_mem_biCentralizer M) 1).eq a
    rw [Module.End.mul_apply, Module.End.mul_apply, h, map_zero] at this
    exact this.symm
  have hθx : ∀ a, M.theta 1 a = 0 → M.theta 1 (M.xl 0 a) = 0 := fun a h => by
    have := LinearMap.congr_fun (commute_theta M (xl_mem_biCentralizer M 0) 1).eq a
    rw [Module.End.mul_apply, Module.End.mul_apply, h, map_zero] at this
    exact this.symm
  have hf : ∀ (f : Module.End k M.carrier) (a b : M.carrier),
      M.componentwise _ f (koszulPair a b) = koszulPair (f a) (f b) :=
    fun f a b => funext fun I => apply_ite f _ _ _
  have hd : ∀ a b h, M.hochschildDifferential (Finset.univ.erase 0) (cls a b h) =
      cls (M.d a) (M.d b) (hθd a h) := fun a b h =>
    congrArg Submodule.Quotient.mk (Subtype.ext (hf M.d a b))
  have hx : ∀ a b h, hochschildX M (Finset.univ.erase 0) 0 (cls a b h) =
      cls (M.xl 0 a) (M.xl 0 b) (hθx a h) := fun a b h =>
    congrArg Submodule.Quotient.mk (Subtype.ext (hf (M.xl 0) a b))
  have heq : ∀ a b h a' b' h', cls a b h = cls a' b' h' ↔ a = a' ∧ ∃ p, b - b' = M.theta 1 p := by
    intro a b h a' b' h'
    refine (Submodule.Quotient.eq _).trans ⟨?_, ?_⟩
    · rintro ⟨χ, hχ⟩
      rw [eq_koszulPair χ, koszulOn_koszulPair] at hχ
      refine ⟨?_, χ ⟨∅, Finset.empty_subset _⟩, ?_⟩
      · exact (sub_eq_zero.mp ((if_pos rfl).symm.trans (congrFun hχ
          (⟨∅, Finset.empty_subset _⟩ : {I : Finset (Fin 2) // I ⊆ Finset.univ.erase 0}))).symm)
      · exact ((if_neg (Finset.singleton_ne_empty _)).symm.trans (congrFun hχ
          (⟨{1}, by decide⟩ : {I : Finset (Fin 2) // I ⊆ Finset.univ.erase 0}))).symm
    · rintro ⟨rfl, p, hp⟩
      refine ⟨koszulPair p 0, ?_⟩
      rw [koszulOn_koszulPair, ← hp]
      exact funext fun I => by
        change (if I.1 = ∅ then 0 else b - b') =
          (if I.1 = ∅ then a else b) - (if I.1 = ∅ then a else b')
        split <;> simp
  let G₀ : M.HochschildTotal (Finset.univ.erase 0) ⧸
      LinearMap.range (hochschildX M (Finset.univ.erase 0) 0) := Submodule.Quotient.mk (cls g 0 hg)
  have hz : M.theta 1 (0 : M.carrier) = 0 := map_zero _
  have hG : G₀ ∈ LinearMap.ker (basepointD M (Finset.univ.erase 0) 0) := by
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨cls 0 0 hz, ?_⟩
    refine (hx 0 0 hz).trans (Eq.trans ?_ (hd g 0 hg).symm)
    exact (heq _ _ (hθx 0 hz) _ _ (hθd g hg)).mpr ⟨by rw [hgd, map_zero], 0, by simp⟩
  refine ⟨Submodule.Quotient.mk ⟨G₀, hG⟩, fun z => ?_⟩
  obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.mkQ_surjective _ z
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ w
  obtain ⟨m, b, hm, rfl⟩ := hcls v
  obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).mp hw
  obtain ⟨n, n₁, hn, rfl⟩ := hcls y
  obtain ⟨hmn, p, hp⟩ := (heq _ _ (hθx n hn) _ _ (hθd m hm)).mp
    ((hx n n₁ hn).symm.trans (hy.trans (hd m b hm)))
  obtain ⟨c, e, n', he, hn', hm'⟩ := h0 m n hm hn hmn.symm
  obtain ⟨e₁, n₁', p', hb⟩ := h1 b n₁ (-p) (by rw [map_neg, ← hp]; abel)
  refine ⟨c, (Submodule.Quotient.eq _).mpr ⟨Submodule.Quotient.mk (cls e e₁ he), ?_⟩⟩
  have hneg : M.theta 1 (-n') = 0 := by rw [map_neg, hn', neg_zero]
  have hsub : M.theta 1 (M.d e - (m - c • g)) = 0 := by
    rw [map_sub, map_sub, map_smul, hθd e he, hm, hg, smul_zero, sub_zero, sub_zero]
  refine (Submodule.Quotient.eq _).mpr ⟨cls (-n') (-n₁') hneg, (hx _ _ hneg).trans ?_⟩
  refine ((heq _ _ (hθx _ hneg) (M.d e - (m - c • g)) (M.d e₁ - (b - c • 0)) hsub).mpr
    ⟨?_, p', ?_⟩).trans ?_
  · rw [hm', map_neg]
    abel
  · rw [hb, map_neg, smul_zero]
    abel
  · refine Eq.trans ?_ (congrArg (· - (cls m b hm - c • cls g 0 hg)) (hd e e₁ he).symm)
    refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun I => ?_))
    change (if I.1 = ∅ then M.d e - (m - c • g) else M.d e₁ - (b - c • 0)) =
      (if I.1 = ∅ then M.d e else M.d e₁) -
        ((if I.1 = ∅ then m else b) - c • (if I.1 = ∅ then g else 0))
    split <;> rfl

/-- A polynomial in two variables is a constant and multiples of the variables. -/
theorem exists_eq_C_add_two (f : MvPolynomial (Fin 2) k) :
    ∃ (c : k) (g₀ g₁ : MvPolynomial (Fin 2) k),
      f = MvPolynomial.C c + MvPolynomial.X 0 * g₀ + MvPolynomial.X 1 * g₁ := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨a, 0, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨c, g₀, g₁, rfl⟩ := hp
    obtain ⟨c', g₀', g₁', rfl⟩ := hq
    exact ⟨c + c', g₀ + g₀', g₁ + g₁', by rw [map_add]; ring⟩
  | mul_X p j hp =>
    fin_cases j
    · exact ⟨0, p, 0, by simp; ring⟩
    · exact ⟨0, 0, p, by simp; ring⟩

/-- The reduced homology of one positive crossing, whose closure is the unknot, is spanned by one
class. -/
theorem exists_smul_reducedHomology_crossing [IsDomain k] :
    ∃ G : ReducedHomology k 2 [(0, true)] 0, ∀ z, ∃ c : k, z = c • G := by
  let A := positiveEH k 2 0
  let M := A.tensor (Soergel.regular k 2)
  let B := MvPolynomial (Fin 2) k ⊗[invariants k 2 0] MvPolynomial (Fin 2) k
  suffices h : ∃ G : M.BasepointHomology (Finset.univ.erase 0) 0, ∀ z, ∃ c : k, z = c • G from h
  let mk : B → MvPolynomial (Fin 2) k → M.carrier := fun b f =>
    rightUnitEquiv A ((b, f) : B × MvPolynomial (Fin 2) k)
  have hmk : ∀ m : M.carrier, ∃ b f, m = mk b f := fun m => by
    obtain ⟨a, rfl⟩ := (rightUnitEquiv A).surjective m
    exact ⟨a.1, a.2, rfl⟩
  have hinj : ∀ {b f b' f'}, mk b f = mk b' f' → b = b' ∧ f = f' := fun h =>
    Prod.mk.inj ((rightUnitEquiv A).injective h)
  have hadd : ∀ b f b' f', mk b f + mk b' f' = mk (b + b') (f + f') := fun b f b' f' =>
    (map_add (rightUnitEquiv A) _ _).symm
  have hsmul : ∀ (c : k) b f, c • mk b f = mk (c • b) (c • f) := fun c b f =>
    (map_smul (rightUnitEquiv A) c _).symm
  have h0 : mk 0 0 = 0 := map_zero (rightUnitEquiv A)
  have hθ : ∀ b f, M.theta 1 (mk b f) = mk (-(Crossing.xi k 2 0 0 * b)) 0 := fun b f => by
    have h : Crossing.xi k 2 0 1 * b = -(Crossing.xi k 2 0 0 * b) := by
      linear_combination (exp := 1) b * Crossing.xi_one_eq k
    refine (congrArg₂ (· - ·) ((rightUnitEquiv_isBimodHom A).xl 1 _)
      ((rightUnitEquiv_isBimodHom A).xr 1 _)).symm.trans
        ((map_sub (rightUnitEquiv A) _ _).symm.trans
          (congrArg (rightUnitEquiv A) (Prod.ext ?_ (sub_self _))))
    exact (Crossing.soergel_theta k 2 0 1 b).trans h
  have hd : ∀ b f, M.d (mk b f) = mk 0 (mulMap k 2 0 b) := fun b f =>
    (rightUnitEquiv_d A _).symm.trans (congrArg (rightUnitEquiv A) (Prod.ext rfl
      ((congrArg (mulMap k 2 0 b + ·) (LinearMap.congr_fun
        (shift_d_eq_zero (Soergel.regular k 2) (-1) 1 rfl) f)).trans (add_zero _))))
  have hx : ∀ b f, M.xl 0 (mk b f) =
      mk ((MvPolynomial.X 0 ⊗ₜ[invariants k 2 0] 1) * b) (MvPolynomial.X 0 * f) := fun b f => rfl
  refine exists_smul_basepointHomology (g := mk 0 1) ?_ ?_ (fun m n hm hn hmn => ?_)
    (fun m n p hmn => ?_)
  · rw [hθ, mul_zero, neg_zero, h0]
  · rw [hd, map_zero, h0]
  · obtain ⟨b, f, rfl⟩ := hmk m
    obtain ⟨b', f', rfl⟩ := hmk n
    rw [hθ, ← h0] at hm
    have hb : Crossing.xi k 2 0 0 * b = 0 := neg_eq_zero.mp (hinj hm).1
    rw [hd, hx] at hmn
    obtain ⟨p, hp⟩ : MvPolynomial.X 0 ∣ Crossing.nu k 2 0 b := by
      have h := (Crossing.mulMap_eq_two k hb).symm.trans (hinj hmn).2
      refine ((MvPolynomial.X_prime (i := 0)).dvd_or_dvd (a := MvPolynomial.X 1)
        ⟨Crossing.nu k 2 0 b - f', by linear_combination -h⟩).resolve_left fun h1 => ?_
      exact absurd (MvPolynomial.X_dvd_X.mp h1) (by simp)
    obtain ⟨c, g₀, g₁, rfl⟩ := exists_eq_C_add_two f
    refine ⟨c, mk (unitMap k 2 0 (-g₁)) 0, mk (unitMap k 2 0 p) (g₀ + g₁), ?_, ?_, ?_⟩
    · rw [hθ, Crossing.xi_mul_unitMap, neg_zero, h0]
    · rw [hθ, Crossing.xi_mul_unitMap, neg_zero, h0]
    · rw [hsmul, hd, hx, hadd, hadd]
      congr 1
      · rw [← unitMap_X_mul, ← hp, Crossing.unitMap_nu_two k hb, smul_zero, add_zero, zero_add]
      · rw [Crossing.mulMap_unitMap_two, MvPolynomial.smul_eq_C_mul]
        ring
  · obtain ⟨b, f, rfl⟩ := hmk m
    obtain ⟨b', f', rfl⟩ := hmk n
    obtain ⟨b'', f'', rfl⟩ := hmk p
    rw [hd, hx, hθ, hadd] at hmn
    refine ⟨mk (Crossing.incl k 2 0 f) 0, mk (Crossing.incl k 2 0 f') 0,
      mk (Crossing.incl k 2 0 (Crossing.nu k 2 0 b)) 0, ?_⟩
    rw [hd, hx, hθ, hadd, hadd]
    congr 1
    · have h := Crossing.eq_incl_sub_two k b
      have hμ : Crossing.incl k 2 0 (mulMap k 2 0 b) =
          (MvPolynomial.X 0 ⊗ₜ[invariants k 2 0] 1) * Crossing.incl k 2 0 f' := by
        rw [(hinj hmn).2, add_zero, Crossing.incl_apply, Crossing.incl_apply,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      linear_combination (exp := 1) h + hμ
    · rw [Crossing.mulMap_incl]
      ring

end FurtherTheory
