/-
The homology of the unknot as a Frobenius algebra.
-/
import Canon.Lemmas.FoamCategories.Lasagna.CircleHomology
import Canon.Lemmas.FoamCategories.Lasagna.LatticeCircles
import Canon.Lemmas.FoamCategories.Lasagna.UnknotProduct
import Canon.Lemmas.KhovanovStudies.LasagnaIntegral.EmptyTorsion

/-!
# The algebra of the unknot

A disc with `i` dots that fills the unknot has a class in its homology.  Over every ring `k` these
classes are the powers of `X` in `k[X] / (X ^ N)`: those with `i < N` are a basis and the others
vanish, a pair of pants multiplies them, and the cap takes the coefficient of `X ^ (N - 1)`, with a
sign.

## Main results

* `Supplements.Unknot.exists_generator`: over every ring a circle has cyclic homology in its
  degrees.
* `Supplements.Unknot.exists_frobenius`: **the homology of the unknot as a Frobenius algebra.**
-/

open GlFoam GlFoam.Witness FoamCat FloerLinks FloerLinks.RootValue
open KhovanovStudies.LasagnaAlgebra KhovanovStudies.LasagnaIntegral
open Supplements.LatticeStep
open scoped Polynomial

namespace Supplements.Unknot

set_option maxSynthPendingDepth 3

variable {N : ℕ} {k : Type} [CommRing k]

/-- Over every ring the homology of a circle in one of the degrees `2 i + 1 - N` consists of the
multiples of one class. -/
theorem exists_generator {D : DrawnDiagram} (hD : IsPlainCircle D) {i : ℕ} (hi : i < N) :
    ∃ x : KhR.part N k D (0, 2 * (i : ℤ) + 1 - N), ∀ y, ∃ a : k, y = a • x := by
  let D₀ := DrawnCurves.diamond true 1 one_pos
  obtain ⟨e₁⟩ := nonempty_part_equiv_of_homotopy (hD.gradedHomotopyEquivalent .diamond N) k
    (0, 2 * (i : ℤ) + 1 - N)
  obtain ⟨e₂⟩ := Crossingless.nonempty_homology_crossingless N k D₀ rfl 0 (2 * (i : ℤ) + 1 - N)
  let e : KhR.part N k D (0, 2 * (i : ℤ) + 1 - N) ≃ₗ[k]
      D₀.specialPart N ℤ k 0 (2 * (i : ℤ) + 1 - N) :=
    (e₁.trans (LinearEquiv.ofInjective _ (KhR.of_injective _ _)).symm).trans e₂
  obtain ⟨F, hF⟩ := Crossingless.exists_cups_span_diamond k N
  have hx : (F ⟨i, hi⟩).specialMap k 0 (emptyCycle N k).1 ∈
      D₀.specialPart N ℤ k 0 (2 * (i : ℤ) + 1 - N) := by
    have := (F ⟨i, hi⟩).specialMap_mem k 0 0 (emptyCycle N k).2.1
    rwa [show (0 : ℤ) + (2 * ((⟨i, hi⟩ : Fin N) : ℕ) - ((N : ℤ) - 1)) = 2 * (i : ℤ) + 1 - N by
      push_cast; ring] at this
  refine ⟨e.symm ⟨_, hx⟩, fun y => ?_⟩
  suffices h : ∃ a : k, (e y).1 = a • (F ⟨i, hi⟩).specialMap k 0 (emptyCycle N k).1 by
    obtain ⟨a, ha⟩ := h
    exact ⟨a, e.injective (by rw [map_smul, e.apply_symm_apply]; exact Subtype.ext ha)⟩
  have hle : D₀.specialPart N ℤ k 0 (2 * (i : ℤ) + 1 - N) ≤
      k ∙ (F ⟨i, hi⟩).specialMap k 0 (emptyCycle N k).1 := by
    refine (hF _).trans (iSup_le fun l => ?_)
    rintro _ ⟨w, hw, rfl⟩
    by_cases hl : l = ⟨i, hi⟩
    · subst hl
      obtain ⟨a, ha⟩ := (emptyChains N k).1 w
      exact Submodule.mem_span_singleton.2 ⟨a, by rw [ha, map_smul]; rfl⟩
    · rw [(emptyChains N k).2 _ fun e => hl (Fin.ext (show (l : ℕ) = i by omega))] at hw
      rw [(Submodule.mem_bot k).1 hw, map_zero]
      exact zero_mem _
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hle (e y).2)
  exact ⟨a, ha.symm⟩

/-- The hexagon is one circle. -/
theorem isPlainCircle_whole : IsPlainCircle whole := by
  let r : Fin 6 → Fin 6 → Prop := whole.Follows
  have next : ∀ e, r e (e + 1) := fun e => congrArg intPoint
    ((by decide +kernel :
      ∀ e : Fin 6, (wholeSegments.get (e + 1 : Fin 6)).1 = (wholeSegments.get e).2) e)
  have le : ∀ {e e' : Fin 6}, e ≤ e' → Relation.ReflTransGen r e e' := fun h =>
    reflTransGen_of_succ_of_le r (fun l hl => by
      rw [(by decide : ∀ l : Fin 6, l < 5 → Order.succ l = l + 1) l (hl.2.trans_le (Fin.le_last _))]
      exact next l) h
  have all : ∀ e e' : Fin 6, Relation.ReflTransGen r e e' := fun e e' => (le (Fin.le_last e)).trans
    ((Relation.ReflTransGen.single (next 5)).trans (le (Fin.zero_le e')))
  exact ⟨rfl, fun _ => rfl, all, ⟨(0 : Fin 6)⟩⟩

/-- A chain map moves the degree. -/
theorem homologyMap_mem {D D' : DrawnDiagram} {d : ℤ} (F : GradedChainMap N D D' d) {p : ℤ × ℤ}
    {x : KhR N k D} (hx : x ∈ KhR.part N k D p) :
    F.homologyMap k x ∈ KhR.part N k D' (p.1, p.2 + d) := by
  obtain ⟨z, rfl⟩ := hx
  exact homologyMap_of_mem F p z

/-- A disc with `a` dots and a cap with `b` dots are a sphere with `a + b` dots: the value is minus
one if there are `N - 1` dots and zero otherwise. -/
theorem cap_disc {a b : ℕ} {F : GradedChainMap N emptyDiagram whole (2 * a - (N - 1))}
    {G : GradedChainMap N whole emptyDiagram (2 * b - (N - 1))}
    (hF : IsStepMap hexagon (0, 0) a F) (hG : IsStepMap (hexagon ∘ Fin.rev) (0, 0) b G) :
    G.homologyMap k (F.homologyMap k (emptyUnit N k)) =
      if a + b + 1 = N then -emptyUnit N k else 0 := by
  split_ifs with h
  · exact LinearMap.congr_fun (isStep_hexagon.homologyMap_comp_eq_neg_id (by simp) rfl rfl
      isDrawnBy_empty (isDrawnBy_drawing isPicture_whole) h (by omega) hF hG k) _
  · exact Crossingless.eq_zero_of_mem_part rfl
      (fun _ => (emptyChains N k).2 _ (by dsimp only; omega))
      (homologyMap_mem G (homologyMap_mem F (emptyUnit_mem_part N k)))

variable (N) in
/-- The cap with dots. -/
theorem exists_cap (b : ℕ) : ∃ G : GradedChainMap N whole emptyDiagram (2 * b - (N - 1)),
    IsStepMap (hexagon ∘ Fin.rev) (0, 0) b G :=
  isStep_hexagon.exists_isStepMap_rev (by simp) rfl rfl isDrawnBy_empty
    (isDrawnBy_drawing isPicture_whole) b

/-- In its degree the class of a disc with less than `N` dots generates. -/
theorem exists_eq_smul_disc {i : ℕ} (hi : i < N)
    {F : GradedChainMap N emptyDiagram whole (2 * i - (N - 1))}
    (hF : IsStepMap hexagon (0, 0) i F) {y : KhR N k whole}
    (hy : y ∈ KhR.part N k whole (0, 2 * (i : ℤ) + 1 - N)) :
    ∃ a : k, y = a • F.homologyMap k (emptyUnit N k) := by
  obtain ⟨x, hx⟩ := exists_generator (k := k) isPlainCircle_whole hi
  obtain ⟨G, hG⟩ := exists_cap N (N - 1 - i)
  have h1 := homologyMap_mem F (emptyUnit_mem_part N k)
  rw [show ((0 : ℤ), (0 : ℤ)).2 + (2 * (i : ℤ) - (N - 1)) = 2 * (i : ℤ) + 1 - N by simp; ring] at h1
  obtain ⟨a, ha⟩ := hx ⟨_, h1⟩
  obtain ⟨b, hb⟩ := hx ⟨y, hy⟩
  obtain ⟨c, hc⟩ := exists_eq_smul_emptyUnit N k (G.homologyMap k x)
  replace ha := congrArg Subtype.val ha
  replace hb := congrArg Subtype.val hb
  simp only [Submodule.coe_smul] at ha hb
  have h := cap_disc (k := k) hF hG
  rw [if_pos (by omega), ha, map_smul, hc, smul_smul] at h
  have hac : a * c + 1 = 0 := smul_emptyUnit_eq_zero (N := N)
    (by rw [add_smul, h, one_smul, neg_add_cancel])
  refine ⟨-(b * c), ?_⟩
  rw [ha, hb, smul_smul]
  congr 1
  linear_combination b * hac

/-- **The homology of the unknot is the Frobenius algebra `k[X] / (X ^ N)`**, over every ring `k`.
The power `X ^ i` is the class of a disc with `i` dots, a pair of pants multiplies, and the cap
takes the coefficient of `X ^ (N - 1)` with the sign of the foam evaluation, where a sphere with
`N - 1` dots is minus one. -/
theorem exists_frobenius (N : ℕ) (k : Type) [CommRing k] :
    ∃ φ : k[X] →ₗ[k] KhR N k whole, Function.Surjective φ ∧ (∀ p, φ p = 0 ↔ Polynomial.X ^ N ∣ p) ∧
      (∀ i : ℕ, ∃ F : GradedChainMap N emptyDiagram whole (2 * i - (N - 1)),
        IsStepMap hexagon (0, 0) i F ∧
        F.homologyMap k (emptyUnit N k) = φ (Polynomial.X ^ i)) ∧
      (∃ F : GradedChainMap N both whole (N - 1), IsStepMap square (0, 0) 0 F ∧ ∀ i j : ℕ,
        ∃ (F₁ : GradedChainMap N emptyDiagram left (2 * i - (N - 1)))
          (F₂ : GradedChainMap N left both (2 * j - (N - 1))),
          IsStepMap leftPolygon (-3, 0) i F₁ ∧ IsStepMap rightPolygon (3, 0) j F₂ ∧
            F.homologyMap k (F₂.homologyMap k (F₁.homologyMap k (emptyUnit N k))) =
              φ (Polynomial.X ^ i * Polynomial.X ^ j)) ∧
      ∃ G : GradedChainMap N whole emptyDiagram (1 - N), IsStepMap (hexagon ∘ Fin.rev) (0, 0) 0 G ∧
        ∀ i : ℕ, G.homologyMap k (φ (Polynomial.X ^ i)) =
          if i + 1 = N then -emptyUnit N k else 0 := by
  choose F hF using exists_disc N
  let u : ℕ → KhR N k whole := fun i => (F i).homologyMap k (emptyUnit N k)
  let φ : k[X] →ₗ[k] KhR N k whole := Polynomial.lsum fun i => LinearMap.toSpanSingleton k _ (u i)
  have hφ : ∀ (i : ℕ) (a : k), φ (Polynomial.monomial i a) = a • u i := fun i a => by
    rw [Polynomial.lsum_apply, Polynomial.sum_monomial_index _ _ (by simp)]
    simp
  have hφ' : ∀ i : ℕ, φ (Polynomial.X ^ i) = u i := fun i => by
    rw [Polynomial.X_pow_eq_monomial, hφ, one_smul]
  have hu : ∀ i : ℕ, u i ∈ KhR.part N k whole (0, 2 * (i : ℤ) + 1 - N) := fun i => by
    have h := homologyMap_mem (F i) (emptyUnit_mem_part N k)
    rwa [show ((0 : ℤ), (0 : ℤ)).2 + (2 * (i : ℤ) - (N - 1)) = 2 * (i : ℤ) + 1 - N by
      simp; ring] at h
  have hzero : ∀ i, N ≤ i → u i = 0 := fun i hi => by
    have := isPlainCircle_whole.subsingleton_part (N := N) k (p := (0, 2 * (i : ℤ) + 1 - N))
      fun _ l hl => by dsimp only; omega
    exact congrArg Subtype.val (Subsingleton.elim (⟨u i, hu i⟩ : KhR.part N k whole _) 0)
  have hcap : ∀ {i b : ℕ}, i + b + 1 = N → ∀ {G : GradedChainMap N whole emptyDiagram
      (2 * b - (N - 1))}, IsStepMap (hexagon ∘ Fin.rev) (0, 0) b G → ∀ p, G.homologyMap k (φ p) =
        -(p.coeff i • emptyUnit N k) := fun {i b} hb {G} hG p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.coeff_add, add_smul, neg_add]
    | monomial l a =>
      rw [hφ, map_smul, cap_disc (hF l) hG, Polynomial.coeff_monomial]
      by_cases hl : l = i
      · rw [if_pos hl, if_pos (by omega), smul_neg]
      · rw [if_neg hl, if_neg (by omega), smul_zero, zero_smul, neg_zero]
  refine ⟨φ, fun y => ?_, fun p => ⟨fun hp => ?_, ?_⟩, fun i => ⟨F i, hF i, (hφ' i).symm⟩, ?_, ?_⟩
  · induction y using KhR.induction_on with
    | zero => exact ⟨0, map_zero φ⟩
    | add x y hx hy =>
      obtain ⟨p, rfl⟩ := hx
      obtain ⟨q, rfl⟩ := hy
      exact ⟨p + q, map_add φ p q⟩
    | of i j z =>
      have hz : KhR.of N k whole i j z ∈ KhR.part N k whole (i, j) := ⟨z, rfl⟩
      by_cases h : i = 0 ∧ ∃ l < N, j = 2 * (l : ℤ) + 1 - N
      · obtain ⟨rfl, l, hl, rfl⟩ := h
        obtain ⟨a, ha⟩ := exists_eq_smul_disc hl (hF l) hz
        exact ⟨Polynomial.monomial l a, (hφ l a).trans ha.symm⟩
      · have := isPlainCircle_whole.subsingleton_part (N := N) k (p := (i, j))
          fun hi l hl e => h ⟨hi, l, hl, e⟩
        exact ⟨0, (map_zero φ).trans (congrArg Subtype.val
          (Subsingleton.elim 0 (⟨_, hz⟩ : KhR.part N k whole (i, j))))⟩
  · refine Polynomial.X_pow_dvd_iff.2 fun i hi => ?_
    obtain ⟨G, hG⟩ := exists_cap N (N - 1 - i)
    have h := hcap (i := i) (by omega) hG p
    rw [hp, map_zero] at h
    exact smul_emptyUnit_eq_zero (neg_eq_zero.1 h.symm)
  · rintro ⟨q, rfl⟩
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [mul_add, map_add, hp, hq, add_zero]
    | monomial l a =>
      rw [Polynomial.X_pow_mul_monomial, hφ, hzero _ (Nat.le_add_left _ _), smul_zero]
  · obtain ⟨m, hm⟩ := exists_pants N
    refine ⟨m, hm, fun i j => ?_⟩
    obtain ⟨F₁, h₁⟩ := exists_disc_left N i
    obtain ⟨F₂, h₂⟩ := exists_disc_right N j
    refine ⟨F₁, F₂, h₁, h₂, ?_⟩
    rw [← pow_add, hφ']
    exact LinearMap.congr_fun (homologyMap_pants k h₁ h₂ hm (hF (i + j))) (emptyUnit N k)
  · have key : ∃ G : GradedChainMap N whole emptyDiagram (2 * (0 : ℕ) - (N - 1)),
        IsStepMap (hexagon ∘ Fin.rev) (0, 0) 0 G ∧ ∀ i : ℕ, G.homologyMap k (φ (Polynomial.X ^ i)) =
          if i + 1 = N then -emptyUnit N k else 0 := by
      obtain ⟨G, hG⟩ := exists_cap N 0
      exact ⟨G, hG, fun i => by rw [hφ', cap_disc (hF i) hG, add_zero]⟩
    rwa [show 2 * ((0 : ℕ) : ℤ) - (N - 1) = 1 - N by simp] at key

end Supplements.Unknot
