/-
The cross-ratio of four lines as a chart of their space.
-/
import Canon.Lemmas.FockGoncharov.FourLineModel
import Canon.Lemmas.FockGoncharov.MarkedDiscLimit
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The cross-ratio of four lines

The space of four lines in the plane up to projective transformations has a birational
coordinate, the `t` for which the lines are a transform of `∞, -1, 0, t`.  It takes on the torus
every value but `-1`.

## Main results

* `FockGoncharov.FourLineModel.exists_hasCrossRatio`: four lines in general position have one.
* `FockGoncharov.FourLineModel.exists_isLimit_hasCrossRatio`: such quadruples are dense.
* `FockGoncharov.FourLineModel.exists_not_isLimit`: the quadruples of one class are not.
-/

open Filter Topology Matrix FurtherNotions.MarkedDisc
open scoped MatrixGroups

noncomputable section

namespace FockGoncharov.FourLineModel

variable {K : Type} [Field K]

/-- The lines of `L` are a transform of `∞, -1, 0, t` with `t` neither `0` nor `-1`. -/
def HasCrossRatio (L : FramedLocalSystem K 2 punctures) (t : K) : Prop :=
  t ≠ 0 ∧ t + 1 ≠ 0 ∧ HasLines t L

/-- Two matrices with proportional first columns give one flag. -/
theorem flag_eq_of_first_column {g h : GL (Fin 2) K} (c : K)
    (e : ∀ r, (h : Matrix (Fin 2) (Fin 2) K) r 0 = c * (g : Matrix (Fin 2) (Fin 2) K) r 0) :
    (g : Flag K 2) = (h : Flag K 2) := by
  refine QuotientGroup.eq.2 fun i j hij => ?_
  obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = 0 := by
    fin_cases i <;> fin_cases j <;> simp_all
  have h1 : (((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *
      (g : Matrix (Fin 2) (Fin 2) K)) 1 0 = 0 := by
    rw [← Units.val_mul, inv_mul_cancel]
    rfl
  rw [mul_apply, Fin.sum_univ_two] at h1
  rw [Units.val_mul, mul_apply, Fin.sum_univ_two, e, e]
  linear_combination c * h1

/-- The determinant of the first columns of two matrices. -/
def bracket (g h : Matrix (Fin 2) (Fin 2) K) : K := g 0 0 * h 1 0 - g 1 0 * h 0 0

/-- The determinant of the first columns vanishes when the lines are equal. -/
theorem bracket_eq_zero_iff {g h : GL (Fin 2) K} :
    bracket (g : Matrix (Fin 2) (Fin 2) K) h = 0 ↔ (g : Flag K 2) = (h : Flag K 2) := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have hd := (g.isUnit.map Matrix.detMonoidHom).ne_zero
    rw [coe_detMonoidHom, det_fin_two] at hd
    rw [bracket] at e
    by_cases h0 : (g : Matrix (Fin 2) (Fin 2) K) 0 0 = 0
    · have h1 : (g : Matrix (Fin 2) (Fin 2) K) 1 0 ≠ 0 := fun h1 => hd (by rw [h0, h1]; ring)
      refine flag_eq_of_first_column ((h : Matrix (Fin 2) (Fin 2) K) 1 0 /
        (g : Matrix (Fin 2) (Fin 2) K) 1 0) fun r => ?_
      fin_cases r
      · have : (h : Matrix (Fin 2) (Fin 2) K) 0 0 = 0 := by simpa [h0, h1] using e
        simp [h0, this]
      · simp [h1]
    · refine flag_eq_of_first_column ((h : Matrix (Fin 2) (Fin 2) K) 0 0 /
        (g : Matrix (Fin 2) (Fin 2) K) 0 0) fun r => ?_
      fin_cases r
      · simp [h0]
      · simp only [Fin.mk_one]
        field_simp
        linear_combination e
  · obtain ⟨c, hc⟩ := first_column e
    rw [bracket, hc, hc]
    ring

/-- **Three different lines are a projective transform of `∞, -1, 0`.** -/
theorem exists_smul_frames {F : Fin 3 → Flag K 2} (hF : Function.Injective F) (x : K) :
    ∃ a : PGL(2, K), ∀ i : Fin 3, F i = a • (frames x i.castSucc : Flag K 2) := by
  choose g hg using fun i => QuotientGroup.mk_surjective (F i)
  obtain rfl : (fun i => (g i : Flag K 2)) = F := funext hg
  let b : Fin 3 → Fin 3 → K := fun i j => bracket (g i : Matrix (Fin 2) (Fin 2) K) (g j)
  have hb : ∀ i j, i ≠ j → b i j ≠ 0 := fun i j hij h => hij (hF (bracket_eq_zero_iff.1 h))
  have h01 := hb 0 1 (by decide)
  have h02 := hb 0 2 (by decide)
  have h12 := hb 1 2 (by decide)
  let M : Fin 3 → Fin 2 → K := fun i r => (g i : Matrix (Fin 2) (Fin 2) K) r 0
  let w : GL (Fin 2) K := GeneralLinearGroup.mkOfDetNeZero
    !![-(b 1 2) * M 0 0, b 0 1 * M 2 0; -(b 1 2) * M 0 1, b 0 1 * M 2 1] (by
      have e : (!![-(b 1 2) * M 0 0, b 0 1 * M 2 0; -(b 1 2) * M 0 1, b 0 1 * M 2 1]).det =
          -(b 1 2 * b 0 1 * b 0 2) := by
        simp [det_fin_two, M, b, bracket]
        ring
      rw [e]
      exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero h12 h01) h02))
  refine ⟨ProjGenLinGroup.mk w, fun i => ?_⟩
  show _ = ((w * frames x i.castSucc : GL (Fin 2) K) : Flag K 2)
  refine flag_eq_of_first_column (![-(b 1 2), b 0 2, b 0 1] i) fun r => ?_
  rw [Units.val_mul, mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases r <;>
    simp [w, frames, GeneralLinearGroup.mkOfDetNeZero] <;> simp [M, b, bracket] <;> ring

/-- **Four different lines have a cross-ratio.** -/
theorem exists_hasCrossRatio {L : FramedLocalSystem K 2 punctures}
    (hL : Function.Injective (centreFlag L)) : ∃ t, HasCrossRatio L t := by
  have hL' : Function.Injective fun i => centreFlag L (puncture i) := fun i j h => by
    simpa using congrArg index (hL h)
  obtain ⟨a, ha⟩ := exists_smul_frames (hL'.comp (Fin.castSucc_injective 3)) (0 : K)
  obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective (a⁻¹ • centreFlag L (puncture 3))
  have hne : ∀ i : Fin 3, (h : Flag K 2) ≠ (frames (0 : K) i.castSucc : Flag K 2) := fun i e => by
    have e' := congrArg (a • ·) (hh.symm.trans e)
    simp only [smul_inv_smul, ← ha i] at e'
    exact absurd (hL' e') (Fin.castSucc_lt_last i).ne'
  have hb : ∀ i : Fin 3, bracket (h : Matrix (Fin 2) (Fin 2) K) (frames (0 : K) i.castSucc) ≠ 0 :=
    fun i e => hne i (bracket_eq_zero_iff.1 e)
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  simp [bracket, frames, GeneralLinearGroup.mkOfDetNeZero] at h0 h1 h2
  refine ⟨(h : Matrix (Fin 2) (Fin 2) K) 0 0 / (h : Matrix (Fin 2) (Fin 2) K) 1 0,
    div_ne_zero h2 h0, ?_, a, fun p => ?_⟩
  · rw [div_add_one h0]
    exact div_ne_zero h1 h0
  · obtain ⟨i, rfl⟩ : ∃ i, puncture i = p := ⟨index p, puncture_index p⟩
    rw [index_puncture]
    induction i using Fin.lastCases with
    | last =>
      rw [← smul_inv_smul a (centreFlag L (puncture (Fin.last 3)))]
      refine congrArg (a • ·) (hh.symm.trans ?_)
      refine flag_eq_of_first_column ((h : Matrix (Fin 2) (Fin 2) K) 1 0)⁻¹ fun r => ?_
      fin_cases r <;> simp [frames, GeneralLinearGroup.mkOfDetNeZero, h0, Fin.last, div_eq_inv_mul]
    | cast i =>
      rw [frames_castSucc _ 0]
      exact ha i

/-- A quadratic with nonzero leading coefficient vanishes at no point near `0` but perhaps `0`. -/
theorem eventually_quadratic_ne_zero (a b c : ℂ) (hc : c ≠ 0) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), a + b * z + c * z ^ 2 ≠ 0 := by
  let p : Polynomial ℂ := Polynomial.C a + Polynomial.C b * Polynomial.X +
    Polynomial.C c * Polynomial.X ^ 2
  have hp : p ≠ 0 := fun h => hc (by simpa [p] using congrArg (fun q => Polynomial.coeff q 2) h)
  have hfin := Polynomial.finite_setOfPred_isRoot hp
  rw [eventually_nhdsWithin_iff]
  filter_upwards [(hfin.sdiff (t := {0})).isClosed.isOpen_compl.mem_nhds
    (show (0 : ℂ) ∈ ({z | p.IsRoot z} \ {0})ᶜ by simp)] with z hz h0 e
  exact hz ⟨by simpa [p, Polynomial.IsRoot] using e, h0⟩

/-- **Families of different lines are dense**: every finite family of complex lines is a limit of
families of different lines. -/
theorem exists_tendsto_injective {ι : Type*} [Finite ι] (F : ι → Flag ℂ 2) :
    ∃ Fseq : ℕ → ι → Flag ℂ 2, (∀ k, Function.Injective (Fseq k)) ∧
      ∀ i, Tendsto (fun k => Fseq k i) atTop (𝓝 (F i)) := by
  choose g hg using fun i => QuotientGroup.mk_surjective (F i)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  let G : ι → ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun i z =>
    (g i : Matrix (Fin 2) (Fin 2) ℂ) + z • !![1, 0; (e i : ℂ), 1]
  have hG : ∀ i, Continuous (G i) := fun i =>
    continuous_const.add (continuous_id.smul continuous_const)
  have hG0 : ∀ i, G i 0 = g i := fun i => by simp only [G, zero_smul, add_zero]
  have hdet : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ i, (G i z).det ≠ 0 := eventually_all.2 fun i =>
    (((hG i).matrix_det).continuousAt.eventually_ne (by
      rw [hG0]
      exact ((g i).isUnit.map Matrix.detMonoidHom).ne_zero)).filter_mono nhdsWithin_le_nhds
  have hbr : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ i j, i ≠ j → bracket (G i z) (G j z) ≠ 0 :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      by_cases hij : i = j
      · exact Eventually.of_forall fun z h => absurd hij h
      refine (eventually_quadratic_ne_zero (bracket (g i : Matrix (Fin 2) (Fin 2) ℂ) (g j))
        ((g i : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * e j + (g j : Matrix (Fin 2) (Fin 2) ℂ) 1 0 -
          ((g i : Matrix (Fin 2) (Fin 2) ℂ) 1 0 + e i * (g j : Matrix (Fin 2) (Fin 2) ℂ) 0 0))
        ((e j : ℂ) - e i) ?_).mono fun z hz _ h => hz ?_
      · exact sub_ne_zero.2 fun h => hij (e.injective (Fin.ext (by exact_mod_cast h.symm)))
      · rw [← h]
        simp [bracket, G]
        ring
  obtain ⟨t, ht, htg⟩ := exists_seq_forall_of_frequently (hdet.and hbr).frequently
  refine ⟨fun k i => (GeneralLinearGroup.mkOfDetNeZero _ ((htg k).1 i) : GL (Fin 2) ℂ),
    fun k i j h => ?_, fun i => ?_⟩
  · by_contra hij
    exact (htg k).2 i j hij (bracket_eq_zero_iff.2 h)
  · rw [← hg i]
    refine (QuotientGroup.continuous_mk.tendsto _).comp (tendsto_units_of_tendsto_val ?_)
    have h := ((hG i).tendsto 0).comp (tendsto_nhdsWithin_iff.1 ht).1
    rw [hG0] at h
    exact h

/-- **Systems with different lines are dense** on the disc with marked points. -/
theorem exists_isLimit_injective {P : Finset Disc} [Fact (∀ p ∈ P, ‖(p : ℂ)‖ = 1)]
    (L : FramedLocalSystem ℂ 2 P) : ∃ Lseq : ℕ → FramedLocalSystem ℂ 2 P,
      FramedLocalSystem.IsLimit Lseq L ∧ ∀ k, Function.Injective (centreFlag (Lseq k)) := by
  obtain ⟨F, hF, hlim⟩ := exists_tendsto_injective (centreFlag L)
  refine ⟨fun k => constantSystem (F k), isLimit_iff.2 ⟨fun _ => 1, fun p => ?_⟩, fun k p q h => ?_⟩
  · simpa using hlim p
  · exact hF k (by simpa using h)

/-- Quadruples with a cross-ratio are dense among all complex ones. -/
theorem exists_isLimit_hasCrossRatio (L : FramedLocalSystem ℂ 2 punctures) :
    ∃ Lseq : ℕ → FramedLocalSystem ℂ 2 punctures,
      FramedLocalSystem.IsLimit Lseq L ∧ ∀ k, ∃ t, HasCrossRatio (Lseq k) t :=
  (exists_isLimit_injective L).imp fun _ h => ⟨h.1, fun k => exists_hasCrossRatio (h.2 k)⟩

/-- A relation between the first columns of four matrices which depends only on the lines that they
span, up to projective transformations: it says that the products of two pairs of determinants have
a given ratio. -/
def relation (α β : K) (g : Fin 4 → Matrix (Fin 2) (Fin 2) K) : K :=
  α * (bracket (g 0) (g 1) * bracket (g 2) (g 3)) + β * (bracket (g 0) (g 2) * bracket (g 1) (g 3))

/-- The relation passes to projective transforms of the lines. -/
theorem relation_eq_zero {α β : K} {g h : Fin 4 → GL (Fin 2) K} {a : PGL(2, K)}
    (ha : ∀ i, (h i : Flag K 2) = a • (g i : Flag K 2))
    (hg : relation α β (fun i => (g i : Matrix (Fin 2) (Fin 2) K)) = 0) :
    relation α β (fun i => (h i : Matrix (Fin 2) (Fin 2) K)) = 0 := by
  obtain ⟨w, rfl⟩ := ProjGenLinGroup.mk_surjective a
  have key : ∀ i, ∃ c : K, ∀ r, (h i : Matrix (Fin 2) (Fin 2) K) r 0 =
      c * ((w * g i : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) r 0 := fun i =>
    first_column (ha i).symm
  choose c hc using key
  simp only [relation, bracket, hc, Units.val_mul, mul_apply, Fin.sum_univ_two] at hg ⊢
  linear_combination (c 0 * c 1 * c 2 * c 3 *
    ((w : Matrix (Fin 2) (Fin 2) K) 0 0 * (w : Matrix (Fin 2) (Fin 2) K) 1 1 -
      (w : Matrix (Fin 2) (Fin 2) K) 0 1 * (w : Matrix (Fin 2) (Fin 2) K) 1 0) ^ 2) * hg

/-- The relation is closed: it passes to limits of the lines. -/
theorem relation_eq_zero_of_tendsto {α β : ℂ} {F : ℕ → Fin 4 → Flag ℂ 2} {h : Fin 4 → GL (Fin 2) ℂ}
    (hlim : ∀ i, Tendsto (fun k => F k i) atTop (𝓝 (h i : Flag ℂ 2)))
    (hF : ∀ k (g : Fin 4 → GL (Fin 2) ℂ), (∀ i, (g i : Flag ℂ 2) = F k i) →
      relation α β (fun i => (g i : Matrix (Fin 2) (Fin 2) ℂ)) = 0) :
    relation α β (fun i => (h i : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
  let f : (Fin 4 → GL (Fin 2) ℂ) → ℂ := fun g =>
    relation α β fun i => (g i : Matrix (Fin 2) (Fin 2) ℂ)
  have he : ∀ (i : Fin 4) (r : Fin 2), Continuous fun g : Fin 4 → GL (Fin 2) ℂ =>
      (g i : Matrix (Fin 2) (Fin 2) ℂ) r 0 := fun i r =>
    (Units.continuous_val.comp (continuous_apply i)).matrix_elem r 0
  have hb : ∀ i j, Continuous fun g : Fin 4 → GL (Fin 2) ℂ =>
      bracket (g i : Matrix (Fin 2) (Fin 2) ℂ) (g j) := fun i j =>
    ((he i 0).mul (he j 1)).sub ((he i 1).mul (he j 0))
  have hf : Continuous f := (continuous_const.mul ((hb 0 1).mul (hb 2 3))).add
    (continuous_const.mul ((hb 0 2).mul (hb 1 3)))
  by_contra h0
  obtain ⟨W, hW, hWs⟩ : ∃ W : Fin 4 → Set (GL (Fin 2) ℂ),
      (∀ i, W i ∈ 𝓝 (h i)) ∧ Set.univ.pi W ⊆ {g | f g ≠ 0} := by
    have hn := (isOpen_compl_singleton.preimage hf).mem_nhds (show h ∈ _ from h0)
    rw [nhds_pi, Filter.mem_pi'] at hn
    obtain ⟨J, W, hW, hWs⟩ := hn
    exact ⟨W, hW, fun g hg => hWs fun i _ => hg i trivial⟩
  have hev : ∀ i, ∀ᶠ k in atTop, F k i ∈ (fun u : GL (Fin 2) ℂ => (u : Flag ℂ 2)) '' W i :=
    fun i => hlim i (QuotientGroup.isOpenQuotientMap_mk.isOpenMap.image_mem_nhds (hW i))
  obtain ⟨k, hk⟩ := (eventually_all.2 hev).exists
  choose g hgW hg using hk
  exact hWs (fun i _ => hgW i) (hF k g hg)

/-- **No class of quadruples of lines is dense**: for every system there is another which is no
limit of systems isomorphic to the first. -/
theorem exists_not_isLimit (L₀ : FramedLocalSystem ℂ 2 punctures) :
    ∃ L, ∀ Lseq : ℕ → FramedLocalSystem ℂ 2 punctures, (∀ k, L₀.IsIsomorphic (Lseq k)) →
      ¬ FramedLocalSystem.IsLimit Lseq L := by
  choose g hg using fun i => QuotientGroup.mk_surjective (centreFlag L₀ (puncture i))
  obtain ⟨α, β, h0, hαβ⟩ : ∃ α β : ℂ,
      relation α β (fun i => (g i : Matrix (Fin 2) (Fin 2) ℂ)) = 0 ∧ (α ≠ 0 ∨ β ≠ 0) := by
    let r := bracket (g 0 : Matrix (Fin 2) (Fin 2) ℂ) (g 1) *
      bracket (g 2 : Matrix (Fin 2) (Fin 2) ℂ) (g 3)
    let s := bracket (g 0 : Matrix (Fin 2) (Fin 2) ℂ) (g 2) *
      bracket (g 1 : Matrix (Fin 2) (Fin 2) ℂ) (g 3)
    by_cases h : r = 0 ∧ s = 0
    · exact ⟨1, 1, by
        show 1 * r + 1 * s = 0
        rw [h.1, h.2]
        ring, Or.inl one_ne_zero⟩
    · exact ⟨s, -r, by
        show s * r + -r * s = 0
        ring, by
        by_contra! hc
        exact h ⟨neg_eq_zero.1 hc.2, hc.1⟩⟩
  obtain ⟨t, ht⟩ : ∃ t : ℂ,
      relation α β (fun i => (frames t i : Matrix (Fin 2) (Fin 2) ℂ)) ≠ 0 := by
    have e : ∀ t : ℂ, relation α β (fun i => (frames t i : Matrix (Fin 2) (Fin 2) ℂ)) =
        -(α * t + β * (t + 1)) := fun t => by
      simp [relation, bracket, frames, GeneralLinearGroup.mkOfDetNeZero]
      ring
    simp only [e, neg_ne_zero]
    by_contra! hc
    have h1 := hc 0
    have h2 := hc (-1)
    simp at h1 h2
    exact hαβ.elim (fun h => h h2) fun h => h h1
  refine ⟨system t, fun Lseq hiso hlim => ht ?_⟩
  obtain ⟨a, ha⟩ := isLimit_iff.1 hlim
  refine relation_eq_zero_of_tendsto (F := fun k i => a k • centreFlag (Lseq k) (puncture i))
    (fun i => ?_) fun k g' hg' => ?_
  · have h := ha (puncture i)
    rw [system, centreFlag_constantSystem, index_puncture] at h
    exact h
  · obtain ⟨b, hb⟩ := isIsomorphic_iff.1 (hiso k)
    exact relation_eq_zero (a := a k * b) (fun i => by rw [hg', hb, mul_smul, hg]) h0

end FockGoncharov.FourLineModel

end
