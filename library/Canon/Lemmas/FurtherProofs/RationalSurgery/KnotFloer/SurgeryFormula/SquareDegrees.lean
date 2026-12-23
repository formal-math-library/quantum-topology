/-
The degrees of the parts of a naturality square between cones.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.DegreeMatching
import Canon.Lemmas.KnotFloer.SurgeryFormula.WeightedNaturality
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Flavours.Equivalence
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.CyclicLevels
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SweepSquare

/-!
# The degrees of a naturality square

Let a square go to a graded cone over copies, with one shift on each label and each copy.  Where
the part of the source's second map from a label to a copy has one degree, and some homogeneous
cycle of the label is carried to no boundary, that degree is the shifted one, as homotopic maps
have one degree.  Between graded cones the homotopy may be replaced by its part of degree zero.

## Main results

* `KnotFloer.SurgeryFormula.IsNaturalitySquare.shift_eq`: the degree of one part.
* `KnotFloer.SurgeryFormula.IsNaturalitySquare.exists_homogeneous`: a square of degree zero.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels
  FurtherProofs.RationalSurgery.FloerAnalysis.FlavourLevels
  FurtherProofs.RationalSurgery.FloerAnalysis.GradedTower

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsNaturalitySquare

open _root_.KnotFloer _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {X₂ XQ G₂ G₀ : Type*} [Finite X₂] [Finite XQ] [Finite G₂] [Finite G₀] {m : ℕ}
  {D : Set ℤ} {b₂ : X₂ → X₂ → ℤ → ZMod 2} {bQ : XQ → XQ → ℤ → ZMod 2}
  {f₂ : X₂ → XQ → ℤ → ZMod 2} {c₂ : G₂ → G₂ → ℤ → ZMod 2}

section Homotopy

variable {Q' : Type*} {d' : Q' → Q' → ℤ → ZMod 2} {f' : G₂ → Q' → ℤ → ZMod 2}
  {gm : X₂ → G₂ → ℤ → ZMod 2} {km : XQ → Q' → ℤ → ZMod 2} {Hs : X₂ → Q' → ℤ → ZMod 2}
  {gr₀ : X₂ ⊕ XQ → ℤ} {gr' : G₂ ⊕ Q' → ℤ}

omit [Finite X₂] [Finite XQ] [Finite G₂] in
/-- **A homogeneous homotopy.**  In a square between graded cones with maps of degree zero the
homotopy may be replaced by its part of degree zero. -/
theorem exists_homogeneous (h : IsNaturalitySquare D b₂ bQ f₂ c₂ d' f' gm km Hs)
    (h₀ : IsGradedBy (coneCoeff b₂ bQ f₂) gr₀) (h' : IsGradedBy (coneCoeff c₂ d' f') gr')
    (hgm : ∀ x y n, gm x y n ≠ 0 → gr' (.inl y) = gr₀ (.inl x) + 2 * n)
    (hkm : ∀ q p n, km q p n ≠ 0 → gr' (.inr p) = gr₀ (.inr q) + 2 * n) :
    ∃ Hs', IsNaturalitySquare D b₂ bQ f₂ c₂ d' f' gm km Hs' ∧
      ∀ p q j, squareCoeff gm km Hs' p q j ≠ 0 → gr' q = gr₀ p + 2 * j := by
  classical
  refine ⟨fun x p n => if gr' (.inr p) = gr₀ (.inl x) + 2 * n then Hs x p n else 0,
    ⟨h.neg_source, h.neg_target, ?_, h.comm_source, h.comm_target, h.comm_left, h.comm_right,
      fun x q n hn => ?_⟩, ?_⟩
  · rintro (x | x) (y | y) n hn
    · exact h.neg_square (.inl x) (.inl y) n hn
    · simp only [squareCoeff]
      split_ifs
      exacts [h.neg_square (.inl x) (.inr y) n hn, rfl]
    · rfl
    · exact h.neg_square (.inr x) (.inr y) n hn
  · have hb : ∀ x y k, b₂ x y k ≠ 0 → gr₀ (.inl x) - gr₀ (.inl y) + 2 * k = 1 := fun x y k hk =>
      h₀.degree_eq (.inl x) (.inl y) k (by simpa [coneCoeff] using hk)
    have hd : ∀ p q k, d' p q k ≠ 0 → gr' (.inr p) - gr' (.inr q) + 2 * k = 1 := fun p q k hk =>
      h'.degree_eq (.inr p) (.inr q) k (by simpa [coneCoeff] using hk)
    by_cases hq : gr' (.inr q) = gr₀ (.inl x) + 2 * n - 1
    · refine (h.null x q n hn).trans (congrArg₂ (· + ·) ?_ ?_)
      · refine finsum_congr fun y => Finset.sum_congr rfl fun k _ => ?_
        rcases eq_or_ne (b₂ x y k) 0 with h0 | h0
        · simp [h0]
        · have := hb x y k h0
          dsimp only
          rw [if_pos (by omega)]
      · refine finsum_congr fun y => Finset.sum_congr rfl fun k _ => ?_
        rcases eq_or_ne (d' y q (n - k)) 0 with h0 | h0
        · simp [h0]
        · have := hd y q _ h0
          dsimp only
          rw [if_pos (by omega)]
    · have hl₁ : convolve gm f' x q n = 0 := by
        refine finsum_eq_zero_of_forall_eq_zero fun y => Finset.sum_eq_zero fun k _ => ?_
        by_contra hne
        have := hgm x y k (left_ne_zero_of_mul hne)
        have := h'.degree_eq (.inl y) (.inr q) (n - k) (right_ne_zero_of_mul hne)
        omega
      have hl₂ : convolve f₂ km x q n = 0 := by
        refine finsum_eq_zero_of_forall_eq_zero fun y => Finset.sum_eq_zero fun k _ => ?_
        by_contra hne
        have := hkm y q (n - k) (right_ne_zero_of_mul hne)
        have := h₀.degree_eq (.inl x) (.inr y) k (left_ne_zero_of_mul hne)
        omega
      rw [hl₁, hl₂, add_zero]
      refine (add_eq_zero_iff_eq_neg.2 ?_).symm
      rw [ZModModule.neg_eq_self]
      refine (finsum_eq_zero_of_forall_eq_zero fun y => Finset.sum_eq_zero fun k _ => ?_).trans
        (finsum_eq_zero_of_forall_eq_zero fun y => Finset.sum_eq_zero fun k _ => ?_).symm
      · dsimp only
        split_ifs with he
        · rcases eq_or_ne (b₂ x y k) 0 with h0 | h0
          · simp [h0]
          · have := hb x y k h0
            omega
        · exact mul_zero _
      · dsimp only
        split_ifs with he
        · rcases eq_or_ne (d' y q (n - k)) 0 with h0 | h0
          · simp [h0]
          · have := hd y q _ h0
            omega
        · exact zero_mul _
  · rintro (x | x) (y | y) j hj <;> simp only [squareCoeff] at hj
    · exact hgm x y j hj
    · split_ifs at hj with he
      exacts [he, absurd rfl hj]
    · exact absurd rfl hj
    · exact hkm x y j hj

end Homotopy

variable [NeZero m] {c₀ : G₀ → G₀ → ℤ → ZMod 2} {f' : G₂ → G₀ × ZMod m → ℤ → ZMod 2}
  {gm : X₂ → G₂ → ℤ → ZMod 2} {km : XQ → G₀ × ZMod m → ℤ → ZMod 2}
  {Hs : X₂ → G₀ × ZMod m → ℤ → ZMod 2} {gr' : G₂ ⊕ G₀ × ZMod m → ℤ}
  {lab₂ : X₂ → ℤ} {lab : G₂ → ℤ} {copy : XQ → ZMod m} {M₂ : X₂ → ℤ} {MQ : XQ → ℤ}
  {σ₂ : ℤ → ℤ} {σQ : ZMod m → ℤ} {L : Set ℤ} [L.OrdConnected]
  (h : IsNaturalitySquare D b₂ bQ f₂ c₂ (copiesCoeff c₀ m) f' gm km Hs)
  (h' : IsGradedBy (coneCoeff c₂ (copiesCoeff c₀ m) f') gr')
  (hkeep : ∀ x y n, b₂ x y n ≠ 0 → lab₂ x = lab₂ y)
  (hlab : ∀ x y n, gm x y n ≠ 0 → lab y = lab₂ x)
  (hgm : ∀ x y n, gm x y n ≠ 0 → gr' (.inl y) = M₂ x + σ₂ (lab₂ x) + 2 * n)
  (hkm : ∀ q p n, km q p n ≠ 0 →
    p.2 = copy q ∧ gr' (.inr p) = MQ q + σQ (copy q) + 2 * n)
  (hL : BddBelow L) (hD : ∀ i ∈ L, ∀ j ∈ L, i - j ∈ D)

include h h' hkeep hlab hgm hkm hL hD

omit [Finite XQ] in
/-- **The degree of a part of the second map.**  If it has one degree from a label to a copy and
some homogeneous cycle of the label is carried by the maps read at the first basepoint of the knot
to no boundary of the copy, that degree is the one of the pulled back grading. -/
theorem shift_eq (hb₂ : IsGradedBy b₂ M₂) {k e : ℤ} {t : ZMod m}
    (hpart : ∀ x q n, f₂ x q n ≠ 0 → lab₂ x = k → copy q = t → MQ q = M₂ x + 2 * n + e)
    {a : ℤ} {z : {x // lab₂ x = k} × L →₀ ZMod 2}
    (hz : z ∈ supported (ZMod 2) (ZMod 2)
      {p | levelDegree (fun x : {x // lab₂ x = k} => M₂ x) p = a})
    (hzd : levelDifferential (fun x y : {x // lab₂ x = k} => b₂ x y) L z = 0)
    (hne : ∀ v, levelDifferential c₀ L v ≠ levelMap (copyRestrict lab k t f') L
      (levelMap (fun (x : {x // lab₂ x = k}) (y : {y // lab y = k}) => gm x y) L z)) :
    e + σQ t = σ₂ k - 1 := by
  classical
  have := Fintype.ofFinite X₂
  have := Fintype.ofFinite G₂
  set gk : {x // lab₂ x = k} → {y // lab y = k} → ℤ → ZMod 2 := fun x y => gm x y
  set grA : {x // lab₂ x = k} × L → ℤ := levelDegree fun x : {x // lab₂ x = k} => M₂ x
  set grB : G₀ × L → ℤ := levelDegree fun y => gr' (.inr (y, t))
  have ngm : ∀ x y n, n < 0 → gm x y n = 0 := fun x y n hn =>
    h.neg_square (.inl x) (.inl y) n hn
  have nf' : ∀ x y n, n < 0 → f' x y n = 0 := fun x y n hn =>
    h.neg_target (.inl x) (.inr y) n hn
  have nb : ∀ x y n, n < 0 → b₂ x y n = 0 := hb₂.eq_zero_of_neg
  have nH : ∀ x y n, n < 0 → copyRestrict lab₂ k t Hs x y n = 0 := fun x y n hn =>
    h.neg_square (.inl x.1) (.inr (y, t)) n hn
  have nd : ∀ x y n, n < 0 → c₀ x y n = 0 := fun x y n hn => by
    simpa [coneCoeff, copiesCoeff] using h.neg_target (.inr (x, t)) (.inr (y, t)) n hn
  -- the composite through the middle, computed on the label
  have hgk : KeepsClass (Subtype.val : {x // lab₂ x = k} → X₂)
      (Subtype.val : {y // lab y = k} → G₂) gm :=
    fun x y n hxy => ⟨⟨y, (hlab _ y n hxy).trans x.2⟩, rfl⟩
  have eP : convolve gk (copyRestrict lab k t f') =
      copyRestrict lab₂ k t (convolve gm f') := funext fun x => funext fun y => funext fun n =>
    convolve_comapCoeff (μ := fun y : G₀ => (y, t)) Subtype.val_injective f' hgk x y n
  set P := copyRestrict lab₂ k t (convolve gm f')
  set Q := copyRestrict lab₂ k t (convolve f₂ km)
  set K := copyRestrict lab₂ k t Hs
  have nP : ∀ x y n, n < 0 → P x y n = 0 := fun x y n hn => convolve_of_neg _ _ _ _ hn
  have nQ : ∀ x y n, n < 0 → Q x y n = 0 := fun x y n hn => convolve_of_neg _ _ _ _ hn
  have hom : ∀ {c : ℤ} {F : {x // lab₂ x = k} → G₀ → ℤ → ZMod 2},
      (∀ x y n, n < 0 → F x y n = 0) →
      (∀ x y n, F x y n ≠ 0 → gr' (.inr (y, t)) = M₂ x + 2 * n + c) →
      IsHomogeneous grA grB c (levelMap F L) := by
    rintro c F hF hdeg ⟨x, i⟩ ⟨y, j⟩ hp
    rw [mem_support_iff, levelMap_single_apply (isSummable_of_bddBelow hF hL), one_mul] at hp
    have := hdeg x y _ hp
    simp only [grA, grB, levelDegree]
    omega
  have hPdeg : ∀ x y n, P x y n ≠ 0 → gr' (.inr (y, t)) = M₂ x.1 + 2 * n + (σ₂ k - 1) := by
    intro x y n hp
    obtain ⟨g, hg⟩ := not_forall.1 fun hc => hp (finsum_eq_zero_of_forall_eq_zero hc)
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
    have h1 := hgm x.1 g i (left_ne_zero_of_mul hi)
    have := h'.degree_eq (.inl g) (.inr (y, t)) (n - i) (right_ne_zero_of_mul hi)
    rw [x.2] at h1
    omega
  have hQdeg : ∀ x y n, Q x y n ≠ 0 → gr' (.inr (y, t)) = M₂ x.1 + 2 * n + (e + σQ t) := by
    intro x y n hp
    obtain ⟨q, hq⟩ := not_forall.1 fun hc => hp (finsum_eq_zero_of_forall_eq_zero hc)
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
    obtain ⟨hcopy, hdeg⟩ := hkm q (y, t) (n - i) (right_ne_zero_of_mul hi)
    have := hpart x.1 q i (left_ne_zero_of_mul hi) x.2 hcopy.symm
    rw [← hcopy] at hdeg
    dsimp only at hdeg
    omega
  have hd : IsHomogeneous grB grB (-1) (levelDifferential c₀ L) := by
    rintro ⟨x, i⟩ ⟨y, j⟩ hp
    rw [mem_support_iff, show levelDifferential c₀ L = levelMap c₀ L from rfl,
      levelMap_single_apply (isSummable_of_bddBelow nd hL), one_mul] at hp
    have := h'.degree_eq (.inr (x, t)) (.inr (y, t)) ((i : ℤ) - j)
      (by simpa [coneCoeff, copiesCoeff] using hp)
    simp only [grB, levelDegree]
    omega
  set bk : {x // lab₂ x = k} → {x // lab₂ x = k} → ℤ → ZMod 2 := fun x y => b₂ x y
  have nbk : ∀ x y n, n < 0 → bk x y n = 0 := fun x y n hn => nb _ _ n hn
  have key : levelMap (Q + P) L = levelMap (convolve bk K + convolve K c₀) L :=
    levelMap_congr hD fun x y n hn => by
      simp only [Pi.add_apply, Q, P, K, bk, copyRestrict]
      rw [← convolve_copyRestrict hkeep x y n, ← convolve_copyRestrict_copiesCoeff c₀ x y n,
        add_comm]
      exact h.null x.1 (y, t) n hn
  have hhomotopy : ∀ u, levelMap Q L u + levelMap P L u =
      levelMap K L (levelDifferential bk L u) + levelDifferential c₀ L (levelMap K L u) := by
    intro u
    have := LinearMap.congr_fun key u
    simp only [levelMap_add (isSummable_of_bddBelow nQ hL) (isSummable_of_bddBelow nP hL),
      levelMap_add (isSummable_of_bddBelow (fun x y n hn => convolve_of_neg _ _ x y hn) hL)
        (isSummable_of_bddBelow (fun x y n hn => convolve_of_neg _ _ x y hn) hL),
      LinearMap.add_apply, ← levelMap_comp_of_bddBelow hL nbk nH,
      ← levelMap_comp_of_bddBelow hL nH nd, LinearMap.comp_apply] at this
    exact this
  refine degree_eq_of_homotopic (hom nQ hQdeg) (hom nP hPdeg) hd hhomotopy hz hzd fun v => ?_
  rw [← eP, ← levelMap_comp_of_bddBelow hL (fun x y n hn => ngm x.1 y.1 n hn)
    fun x y n hn => nf' x.1 (y, t) n hn, LinearMap.comp_apply]
  exact hne v

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsNaturalitySquare

end
