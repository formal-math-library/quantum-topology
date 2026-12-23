/-
The square into the glued middle complex and the maps of its labels to the copies.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.FlipCounts
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.GlueData
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.LabelSquare

/-!
# The square into the glued complex

Let every label of a middle complex in `[a, top)` have a class map of one degree, let the first
map to the copies be below a level their coefficients at `w` from `M` on and zero before, and let
the second be below it homotopic to the flip after their coefficients at `z` before `N'` and zero
after.  Glue the models of `A⁺ₛ` on a window.  The glued complex with the same two maps, built
from its class maps and the counts of the flip, makes a graded cone, and the gluing is a square of
degree zero to it with the identity of the copies.  On the glued labels the second map is the flip
after the coefficients at `z`, with no homotopy.

## Main definitions

* `KnotFloer.SurgeryFormula.gluedFirst`, `KnotFloer.SurgeryFormula.gluedSecond`: the two maps.
* `KnotFloer.SurgeryFormula.gluedDegree`: the grading of the glued complex.

## Main results

* `KnotFloer.SurgeryFormula.exists_gluedLevelMaps`: the maps of the glued labels.
* `KnotFloer.SurgeryFormula.isGradedBy_gluedCone`: the grading.
* `KnotFloer.SurgeryFormula.exists_gluedSquare`: the square.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels
  FurtherProofs.RationalSurgery.FloerAnalysis.GradedTower

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
@[reducible] private def FU : Type := MvPolynomial (Fin 1) (ZMod 2)

variable {X G G₀ : Type} {C : KnotComplex G} {s : ℤ → ℤ} {lab : X → ℤ} {W : Finset ℤ}

variable (C s W) in
/-- The first map to the copies: from `M` on the coefficients at `w`. -/
def gluedFirst (Ψ : ∀ k, ({x // lab x = k} →₀ FU) →ₗ[FU] (G →₀ FU)) (e₀ : G₀ ≃ G) (M : ℤ)
    (p : GluedLabels lab W G) : G₀ → ℤ → ZMod 2 :=
  if M ≤ gluedLabel lab W p then gluedClassCounts C s W Ψ e₀ (fun _ _ => 0) p else 0

variable (C s W) in
/-- The second: before `N'` the counts `T` of the flip after the coefficients at `z`. -/
def gluedSecond (Ψ : ∀ k, ({x // lab x = k} →₀ FU) →ₗ[FU] (G →₀ FU)) (e₀ : G₀ ≃ G) (N' : ℤ)
    (T : G₀ → G₀ → ℤ → ZMod 2) (p : GluedLabels lab W G) : G₀ → ℤ → ZMod 2 :=
  if gluedLabel lab W p < N' then
    convolve (gluedClassCounts C s W Ψ e₀ fun k v => C.alexander v - s k) T p
  else 0

variable (C s lab W) in
/-- The grading: the old one off the window, the models' shifted by `σ` on it. -/
def gluedDegree (gr : X → ℤ) (σ : ℤ → ℤ) : GluedLabels lab W G → ℤ :=
  Sum.elim (fun x => gr x.1) fun p =>
    C.maslov p.2 - 2 * ((C.alexander p.2 - s p.1).toNat : ℤ) + σ p.1

/-- A composite with counts that keep the labels is computed on a label. -/
private theorem convolve_label {Y Z : Type*} {lab : Y → ℤ} {c : Y → Y → ℤ → ZMod 2}
    (hc : ∀ x y n, c x y n ≠ 0 → lab x = lab y) (g : Y → Z → ℤ → ZMod 2) {k : ℤ}
    (x : {y // lab y = k}) (z : Z) (n : ℤ) :
    convolve (fun u v : {y // lab y = k} => c u v) (fun u : {y // lab y = k} => g u) x z n =
      convolve c g x z n := by
  refine convolve_comapCoeff (μ := fun v : Z => v) Subtype.val_injective g ?_ x z n
  exact fun u v i h => ⟨⟨v, (hc _ v i h).symm.trans u.2⟩, rfl⟩

/-- A condition on the label passes through counts that keep it. -/
private theorem convolve_ite {Y Y' Z : Type*} {lab : Y → ℤ} {lab' : Y' → ℤ}
    {g : Y → Y' → ℤ → ZMod 2} (hg : ∀ x y n, g x y n ≠ 0 → lab' y = lab x) (P : ℤ → Prop)
    [DecidablePred P] (h : Y' → Z → ℤ → ZMod 2) (x : Y) :
    convolve g (fun y => if P (lab' y) then h y else 0) x =
      if P (lab x) then convolve g h x else 0 := by
  refine funext₂ fun z n => ?_
  by_cases hP : P (lab x)
  · rw [if_pos hP]
    refine finsum_congr fun y => Finset.sum_congr rfl fun i _ => ?_
    rcases eq_or_ne (g x y i) 0 with h0 | h0
    · simp [h0]
    · simp [hg x y i h0, hP]
  · rw [if_neg hP]
    refine finsum_eq_zero_of_forall_eq_zero fun y => Finset.sum_eq_zero fun i _ => ?_
    rcases eq_or_ne (g x y i) 0 with h0 | h0
    · simp [h0]
    · simp [hg x y i h0, hP]

/-- The coefficients of all maps on one label. -/
private theorem classCounts_label (Ψ : ∀ k, ({x // lab x = k} →₀ FU) →ₗ[FU] (G →₀ FU))
    (e₀ : G₀ ≃ G) (e : ℤ → G → ℤ) {k : ℤ} (x : {x // lab x = k}) :
    classCounts Ψ e₀ e x.1 = coeffCounts (Ψ k) e₀ (e k) x := by
  obtain ⟨x, rfl⟩ := x
  rfl

/-- The copies are graded by the degree of the knot complex and a shift on each copy. -/
theorem degree_eq_copiesCoeff {m : ℕ} {e₀ : G₀ ≃ G} {c₀ : G₀ → G₀ → ℤ → ZMod 2}
    (hneg : ∀ x y j, j < 0 → c₀ x y j = 0)
    (hc₀ : ∀ x y (j : ℕ), c₀ x y j = (C.differential (single (e₀ x) 1) (e₀ y)).coeff (single 0 j))
    (τ : ZMod m → ℤ) (p q : G₀ × ZMod m) (n : ℤ) (hn : copiesCoeff c₀ m p q n ≠ 0) :
    C.maslov (e₀ p.1) + τ p.2 - (C.maslov (e₀ q.1) + τ q.2) + 2 * n = 1 := by
  simp only [copiesCoeff] at hn
  split_ifs at hn with ht
  · rcases lt_or_ge n 0 with h0 | h0
    · exact absurd (hneg _ _ n h0) hn
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = j := ⟨_, (Int.toNat_of_nonneg h0).symm⟩
      rw [hc₀] at hn
      have := C.maslov_differential _ _ _ (MvPolynomial.mem_support_iff.2 hn)
      rw [single_eq_same] at this
      rw [ht]
      omega
  · exact absurd rfl hn

variable [Finite X] [Finite G] [Finite G₀] {e₀ : G₀ ≃ G}
  {Ψ : ∀ k, ({x // lab x = k} →₀ FU) →ₗ[FU] (G →₀ FU)}
  {δ : ∀ k, ({x // lab x = k} →₀ FU) →ₗ[FU] ({x // lab x = k} →₀ FU)}
  {b : X → X → ℤ → ZMod 2} {c₀ : G₀ → G₀ → ℤ → ZMod 2} {gr : X → ℤ} {σ : ℤ → ℤ}
  {m : ℕ} {τ : ZMod m → ℤ} {step a top M N' : ℤ} {hC : HasFlipEquivalence C}
  {T : G₀ → G₀ → ℤ → ZMod 2}
  (hlev : ∀ k ∈ Set.Ico a top, HasLevelLE (Ψ k) C.alexander (s k))
  (hδ : ∀ k ∈ Set.Ico a top, ∀ (x y : {x // lab x = k}) (j : ℕ),
    b x y j = (δ k (single x 1) y).coeff (single 0 j))
  (hfd : ∀ k ∈ Set.Ico a top, Ψ k ∘ₗ δ k = C.differential ∘ₗ Ψ k)
  (hhook : ∀ k ∈ Set.Ico a top, k ∉ W →
    Function.Bijective (hookPart (Ψ k) C.alexander (s k)))
  (hdeg : ∀ k ∈ Set.Ico a top, ∀ (x : {x // lab x = k}) v, ∀ μ ∈ (Ψ k (single x 1) v).support,
    C.maslov v - 2 * (μ 0 : ℤ) + σ k = gr x)
  (hTneg : ∀ x y n, n < 0 → T x y n = 0)
  (hT : ∀ u, copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander) (levelMap T plusLevels u) =
    (flipEquivalence C hC).1
      (copyModel e₀ (fun v => -C.alexander v) (mem_bRegion'_iff C.alexander) u))

omit [Finite G₀] in
/-- The first map after the gluing. -/
private theorem convolve_glueMap_gluedFirst (hW : ∀ k ∈ W, HasLevelLE (Ψ k) C.alexander (s k))
    (M : ℤ) (x : X) (y : G₀) {n : ℤ} (hn : 0 ≤ n) :
    convolve (glueMap lab W (windowCounts C s Ψ)) (gluedFirst C s W Ψ e₀ M) x y n =
      if M ≤ lab x then classCounts Ψ e₀ (fun _ _ => 0) x y n else 0 := by
  classical
  rw [show gluedFirst C s W Ψ e₀ M = fun p => if M ≤ gluedLabel lab W p then
    gluedClassCounts C s W Ψ e₀ (fun _ _ => 0) p else 0 from rfl,
    convolve_ite gluedLabel_eq_of_glueMap (M ≤ ·)]
  split_ifs
  · exact convolve_glueMap_classCounts e₀ hW (fun _ _ _ => Int.natCast_nonneg _) x y hn
  · rfl

/-- The second map after the gluing. -/
private theorem convolve_glueMap_gluedSecond (hlev : ∀ x, HasLevelLE (Ψ (lab x)) C.alexander
      (s (lab x))) (hW : ∀ k ∈ W, HasLevelLE (Ψ k) C.alexander (s k))
    (hT : ∀ x y n, n < 0 → T x y n = 0) (N' : ℤ) (x : X) :
    convolve (glueMap lab W (windowCounts C s Ψ)) (gluedSecond C s W Ψ e₀ N' T) x =
      if lab x < N' then convolve (classCounts Ψ e₀ fun k v => C.alexander v - s k) T x
      else 0 := by
  classical
  have hz : convolve (glueMap lab W (windowCounts C s Ψ))
      (gluedClassCounts C s W Ψ e₀ fun k v => C.alexander v - s k) =
        classCounts Ψ e₀ fun k v => C.alexander v - s k := funext₃ fun x y n => by
    rcases lt_or_ge n 0 with hn | hn
    · rw [convolve_of_neg _ _ _ _ hn]
      exact (coeffCounts_shift_neg (hlev x) e₀ _ _ _ hn).symm
    · exact convolve_glueMap_classCounts e₀ hW (fun k _ v => Int.self_le_toNat _) x y hn
  rw [show gluedSecond C s W Ψ e₀ N' T = fun p => if gluedLabel lab W p < N' then
    convolve (gluedClassCounts C s W Ψ e₀ fun k v => C.alexander v - s k) T p else 0 from rfl,
    convolve_ite gluedLabel_eq_of_glueMap (· < N'),
    ← convolve_assoc (glueMap_neg (g := windowCounts C s Ψ) fun x v n hn =>
      coeffCounts_neg _ _ _ _ _ hn) ?_ hT, hz]
  intro p v i hi
  rcases p with z | l
  · exact coeffCounts_shift_neg (hlev z.1) e₀ _ _ _ hi
  · exact coeffCounts_shift_neg hasLevelLE_hookInclusion e₀ _ _ _ hi

include hlev hδ hfd hhook hdeg hTneg hT

omit [Finite X] [Finite G] in
/-- **The maps of the glued labels**: of level at most the label, bijective onto the hook, with
the glued differential and degree, the first map their coefficients at `w` and the second, in the
model, the flip after those at `z`. -/
theorem exists_gluedLevelMaps :
    ∃ (f : ∀ k, ({p // gluedLabel lab W (G := G) p = k} →₀ FU) →ₗ[FU] (G →₀ FU))
      (δ' : ∀ k, ({p // gluedLabel lab W (G := G) p = k} →₀ FU) →ₗ[FU]
        ({p // gluedLabel lab W (G := G) p = k} →₀ FU)),
      ∀ k ∈ Set.Ico a top, HasLevelLE (f k) C.alexander (s k) ∧
        Function.Bijective (hookPart (f k) C.alexander (s k)) ∧
        (∀ p q (j : ℕ), gluedCoeff lab W b (fun k =>
            coeffCounts (hookDifferential (s k) C) (Equiv.refl G) fun _ => 0) p.1 q.1 j =
          (δ' k (single p 1) q).coeff (single 0 j)) ∧
        f k ∘ₗ δ' k = C.differential ∘ₗ f k ∧
        (∀ p v, ∀ μ ∈ (f k (single p 1) v).support,
          C.maslov v - 2 * (μ 0 : ℤ) + σ k = gluedDegree C s lab W gr σ p.1) ∧
        (M ≤ k → ∀ p, gluedFirst C s W Ψ e₀ M p.1 = coeffCounts (f k) e₀ (fun _ => 0) p) ∧
        (k < N' → (∀ p, gluedSecond C s W Ψ e₀ N' T p.1 =
            convolve (coeffCounts (f k) e₀ fun v => C.alexander v - s k) T p) ∧
          ∀ u, (flipEquivalence C hC).1 (copyModel e₀ (fun v => -C.alexander v)
              (mem_bRegion'_iff C.alexander)
                (levelMap (coeffCounts (f k) e₀ fun v => C.alexander v - s k) plusLevels u)) +
            copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander) (levelMap
              (fun p : {p // gluedLabel lab W (G := G) p = k} =>
                gluedSecond C s W Ψ e₀ N' T p.1) plusLevels u) = 0) := by
  classical
  obtain ⟨f, δ', h⟩ := exists_gluedClassMaps (C := C) (s := s) (W := W) (Ψ := Ψ) (b := b) (δ := δ)
    (Set.Ico a top) (fun k hk _ => hlev k hk) hhook (fun k hk _ => hδ k hk) fun k hk _ => hfd k hk
  refine ⟨f, δ', fun k hk => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h k hk
  refine ⟨h₁, h₂, h₃, h₄, fun p v μ hμ => ?_, fun hM p => ?_, fun hN => ?_⟩
  · rw [h₅] at hμ
    obtain ⟨x | ⟨l, u⟩, rfl⟩ := p
    · exact hdeg _ hk ⟨x.1, rfl⟩ v μ hμ
    · simp only [gluedImage, Sum.elim_inr, hookInclusion_apply, single_apply] at hμ
      split_ifs at hμ with e
      · subst e
        rw [mul_one, MvPolynomial.support_monomial, if_neg one_ne_zero,
          Finset.mem_singleton] at hμ
        subst hμ
        simp [gluedDegree, gluedLabel, hookExponent]
      · simp at hμ
  · rw [gluedFirst, if_pos (p.2.symm ▸ hM)]
    exact funext₂ fun y j => h₆ e₀ (fun _ _ => 0) p y j
  · have hp : ∀ p : {p // gluedLabel lab W (G := G) p = k}, gluedSecond C s W Ψ e₀ N' T p.1 =
        convolve (coeffCounts (f k) e₀ fun v => C.alexander v - s k) T p := fun p => by
      rw [gluedSecond, if_pos (p.2.symm ▸ hN)]
      refine funext₂ fun y j => finsum_congr fun z => Finset.sum_congr rfl fun i _ => ?_
      rw [h₆ e₀ (fun k v => C.alexander v - s k) p z i]
    refine ⟨hp, fun u => ?_⟩
    rw [funext hp, copyModel_levelMap_flipCounts h₁ hTneg hT]
    exact ZModModule.add_self _

variable (hbgr : IsGradedBy b gr) (hb : ∀ x y n, b x y n ≠ 0 → lab x = lab y)
  (hlab : ∀ x, lab x ∈ Set.Ico a top) (hW : ∀ k ∈ W, k ∈ Set.Ico a top)
  (hneg₀ : ∀ x y j, j < 0 → c₀ x y j = 0)
  (hc₀ : ∀ x y (j : ℕ), c₀ x y j = (C.differential (single (e₀ x) 1) (e₀ y)).coeff (single 0 j))
  (hTdeg : ∀ x y n, T x y n ≠ 0 →
    C.maslov (e₀ y) = C.maslov (e₀ x) - 2 * C.alexander (e₀ x) + 2 * n)
  (hτv : ∀ k ∈ Set.Ico M top, τ (k : ZMod m) = σ k - 1)
  (hτh : ∀ k ∈ Set.Ico a N', τ ((k + step : ℤ) : ZMod m) = σ k + 2 * s k - 1)

include hbgr hb hlab hW hneg₀ hc₀

omit hdeg in
/-- Both maps commute with the differentials. -/
theorem convolve_gluedMaps_comm (p : GluedLabels lab W G) (y : G₀) (n : ℤ) :
    let c := gluedCoeff lab W b fun k =>
      coeffCounts (hookDifferential (s k) C) (Equiv.refl G) fun _ => 0
    convolve c (gluedFirst C s W Ψ e₀ M) p y n =
        convolve (gluedFirst C s W Ψ e₀ M) c₀ p y n ∧
      convolve c (gluedSecond C s W Ψ e₀ N' T) p y n =
        convolve (gluedSecond C s W Ψ e₀ N' T) c₀ p y n := by
  classical
  intro c
  set k := gluedLabel lab W p with hkp
  have hk : k ∈ Set.Ico a top := by
    rcases p with x | q
    · exact hlab x.1
    · exact hW _ q.1.2
  obtain ⟨f, δ', h⟩ := exists_gluedClassMaps (C := C) (s := s) (W := W) (Ψ := Ψ) (b := b) (δ := δ)
    (Set.Ico a top) (fun k hk _ => hlev k hk) hhook (fun k hk _ => hδ k hk) fun k hk _ => hfd k hk
  obtain ⟨h₁, h₂, h₃, h₄, -, h₆⟩ := h k hk
  have hc : ∀ p q n, c p q n ≠ 0 → gluedLabel lab W p = gluedLabel lab W q :=
    gluedLabel_eq_of_gluedCoeff hb
  have hneg : ∀ p q n, n < 0 → c p q n = 0 :=
    gluedCoeff_neg hbgr.eq_zero_of_neg fun k _ => coeffCounts_neg _ _
  let P : {q // gluedLabel lab W (G := G) q = k} := ⟨p, rfl⟩
  constructor
  · rw [← convolve_label hc _ P]
    by_cases hM : M ≤ k
    · have e : ∀ q : {q // gluedLabel lab W (G := G) q = k}, gluedFirst C s W Ψ e₀ M q.1 =
          coeffCounts (f k) e₀ (fun _ => 0) q := fun q => by
        rw [gluedFirst, if_pos (q.2.symm ▸ hM)]
        exact funext₂ fun y j => h₆ e₀ (fun _ _ => 0) q y j
      rw [funext e, convolve_coeffCounts_comm hneg₀ hc₀ (fun x y => hneg x.1 y.1) h₃ h₄ P y n]
      exact (finsum_congr fun z => Finset.sum_congr rfl fun i _ => by rw [← e P])
    · refine (finsum_eq_zero_of_forall_eq_zero fun q => Finset.sum_eq_zero fun i _ => ?_).trans
        (finsum_eq_zero_of_forall_eq_zero fun q => Finset.sum_eq_zero fun i _ => ?_).symm
      · simp [gluedFirst, q.2, hM]
      · simp [gluedFirst, ← hkp, hM]
  · rw [← convolve_label hc _ P]
    by_cases hN : k < N'
    · have e : ∀ q : {q // gluedLabel lab W (G := G) q = k}, gluedSecond C s W Ψ e₀ N' T q.1 =
          convolve (coeffCounts (f k) e₀ fun v => C.alexander v - s k) T q := fun q => by
        rw [gluedSecond, if_pos (q.2.symm ▸ hN)]
        refine funext₂ fun y j => finsum_congr fun z => Finset.sum_congr rfl fun i _ => ?_
        rw [h₆ e₀ (fun k v => C.alexander v - s k) q z i]
      rw [funext e, convolve_flipCounts_comm hneg₀ hc₀ (fun x y => hneg x.1 y.1) h₃ h₄ h₁ hTneg hT
        P y n]
      exact (finsum_congr fun z => Finset.sum_congr rfl fun i _ => by rw [← e P])
    · refine (finsum_eq_zero_of_forall_eq_zero fun q => Finset.sum_eq_zero fun i _ => ?_).trans
        (finsum_eq_zero_of_forall_eq_zero fun q => Finset.sum_eq_zero fun i _ => ?_).symm
      · simp [gluedSecond, q.2, hN]
      · simp [gluedSecond, ← hkp, hN]

include hTdeg hτv hτh

omit [Finite X] [Finite G] hb in
/-- **The grading** of the glued cone. -/
theorem isGradedBy_gluedCone :
    IsGradedBy
      (coneCoeff (gluedCoeff lab W b fun k =>
          coeffCounts (hookDifferential (s k) C) (Equiv.refl G) fun _ => 0) (copiesCoeff c₀ m)
        (splitCoeff (gluedLabel lab W) (gluedFirst C s W Ψ e₀ M)
          (gluedSecond C s W Ψ e₀ N' T) m step))
      (Sum.elim (gluedDegree C s lab W gr σ) fun q => C.maslov (e₀ q.1) + τ q.2) := by
  classical
  have hneg : ∀ p q n, n < 0 → gluedCoeff lab W b (fun k =>
      coeffCounts (hookDifferential (s k) C) (Equiv.refl G) fun _ => 0) p q n = 0 :=
    gluedCoeff_neg hbgr.eq_zero_of_neg fun k _ => coeffCounts_neg _ _
  obtain ⟨f, δ', h⟩ := exists_gluedLevelMaps (M := M) (N' := N') hlev hδ hfd hhook hdeg hTneg hT
  have hmem : ∀ p : GluedLabels lab W G, gluedLabel lab W p ∈ Set.Ico a top := by
    rintro (x | q)
    exacts [hlab x.1, hW _ q.1.2]
  refine ⟨?_, ?_⟩
  · rintro (p | p) (q | q) n hn <;> simp only [coneCoeff, neg_eq_zero]
    · exact hneg p q n hn
    · obtain ⟨h₁, -, -, -, -, h₆, h₇⟩ := h _ (hmem p)
      simp only [splitCoeff]
      have hv : gluedFirst C s W Ψ e₀ M p q.1 n = 0 := by
        by_cases hM : M ≤ gluedLabel lab W p
        · rw [h₆ hM ⟨p, rfl⟩]
          exact coeffCounts_neg _ _ _ _ _ hn
        · simp [gluedFirst, hM]
      have hh : gluedSecond C s W Ψ e₀ N' T p q.1 n = 0 := by
        by_cases hN : gluedLabel lab W p < N'
        · rw [(h₇ hN).1 ⟨p, rfl⟩]
          exact convolve_of_neg _ _ _ _ hn
        · simp [gluedSecond, hN]
      simp [hv, hh]
    · simp [copiesCoeff, hneg₀ _ _ n hn]
  · rintro (p | ⟨x, t⟩) (q | ⟨y, t'⟩) n hn <;>
      simp only [coneCoeff, ne_eq, neg_eq_zero, not_true] at hn <;>
      simp only [Sum.elim_inl, Sum.elim_inr]
    · rcases p with x | ⟨k, u⟩ <;> rcases q with y | ⟨l, v⟩ <;>
        simp only [gluedCoeff, Sum.elim_inl, Sum.elim_inr, not_true] at hn <;>
        simp only [gluedDegree, Sum.elim_inl, Sum.elim_inr]
      · exact hbgr.degree_eq x.1 y.1 n hn
      · split_ifs at hn with e
        · subst e
          have := (isGradedBy_hookDifferential C (s k)).degree_eq u v n hn
          omega
        · exact absurd rfl hn
    · obtain ⟨h₁, -, -, -, h₅, h₆, h₇⟩ := h _ (hmem p)
      simp only [splitCoeff] at hn
      by_cases hfv : (if t' = ((gluedLabel lab W p : ℤ) : ZMod m) then
          gluedFirst C s W Ψ e₀ M p y n else 0) = 0
      · rw [hfv, zero_add] at hn
        split_ifs at hn with ht
        · by_cases hN : gluedLabel lab W p < N'
          · rw [(h₇ hN).1 ⟨p, rfl⟩] at hn
            obtain ⟨z, hz⟩ := not_forall.1 fun hc => hn (finsum_eq_zero_of_forall_eq_zero hc)
            obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
            have hT' := hTdeg z y (n - i) (right_ne_zero_of_mul hi)
            have hi := left_ne_zero_of_mul hi
            simp only [coeffCounts] at hi
            split_ifs at hi with hpos
            · have hd := h₅ ⟨p, rfl⟩ _ _ (MvPolynomial.mem_support_iff.2 hi)
              simp only [single_eq_same, Int.toNat_of_nonneg hpos] at hd
              have := hτh _ ⟨(hmem p).1, hN⟩
              rw [ht]
              omega
            · exact absurd rfl hi
          · simp [gluedSecond, hN] at hn
        · exact absurd rfl hn
      · split_ifs at hfv with ht
        · by_cases hM : M ≤ gluedLabel lab W p
          · rw [h₆ hM ⟨p, rfl⟩, coeffCounts] at hfv
            split_ifs at hfv with hpos
            · have hd := h₅ ⟨p, rfl⟩ _ _ (MvPolynomial.mem_support_iff.2 hfv)
              simp only [single_eq_same, Int.toNat_of_nonneg hpos] at hd
              have := hτv _ ⟨hM, (hmem p).2⟩
              rw [ht]
              omega
            · exact absurd rfl hfv
          · simp [gluedFirst, hM] at hfv
        · exact absurd rfl hfv
    · exact degree_eq_copiesCoeff hneg₀ hc₀ τ (x, t) (y, t') n hn

variable [NeZero m] {ev eh : X → G₀ → ℤ → ZMod 2} {N : ℕ}
  (hev : ∀ x y, ∀ j < (N : ℤ),
    ev x y j = if M ≤ lab x then classCounts Ψ e₀ (fun _ _ => 0) x y j else 0)
  (nev : ∀ x y j, j < 0 → ev x y j = 0) (neh : ∀ x y j, j < 0 → eh x y j = 0)
  (heh₀ : ∀ x, N' ≤ lab x → ∀ y, ∀ j < (N : ℤ), eh x y j = 0)
  (hehd : ∀ x y, ∀ j < (N : ℤ), convolve b eh x y j = convolve eh c₀ x y j)
  (hflip : ∀ k ∈ Set.Ico a top, k < N' →
    ∃ H : ({x // lab x = k} × plusLevels →₀ ZMod 2) →ₗ[ZMod 2] (bComplex C).Chain,
      (∀ u, H (lowerLevel (ZMod 2) _ plusLevels u) = (bComplex C).U (H u)) ∧
      IsHomogeneous (levelDegree fun x : {x // lab x = k} => gr x) (bComplex C).grading
        (1 - σ k - 2 * s k) H ∧
      ∀ u, (flipEquivalence C hC).1 (copyModel e₀ (fun v => -C.alexander v)
          (mem_bRegion'_iff C.alexander)
            (levelMap (coeffCounts (Ψ k) e₀ fun v => C.alexander v - s k) plusLevels u)) +
          copyModel e₀ (fun _ => 0) (mem_bRegion_iff C.alexander)
            (levelMap (fun x : {x // lab x = k} => eh x) plusLevels u) =
        H (levelDifferential (fun x y : {x // lab x = k} => b x y) plusLevels u) +
          (bComplex C).differential (H u))

include hev nev neh heh₀ hehd hflip

omit hτv hTdeg in
/-- **The square** into the glued complex, of degree zero, with the identity of the copies. -/
theorem exists_gluedSquare :
    ∃ Hh : X → G₀ → ℤ → ZMod 2,
      IsNaturalitySquare {j : ℤ | j < (N : ℤ)} b (copiesCoeff c₀ m) (splitCoeff lab ev eh m step)
        (gluedCoeff lab W b fun k =>
          coeffCounts (hookDifferential (s k) C) (Equiv.refl G) fun _ => 0) (copiesCoeff c₀ m)
        (splitCoeff (gluedLabel lab W) (gluedFirst C s W Ψ e₀ M)
          (gluedSecond C s W Ψ e₀ N' T) m step)
        (glueMap lab W (windowCounts C s Ψ))
        (mapCoeff (ZMod 2) (id : G₀ × ZMod m → G₀ × ZMod m)) (splitCoeff lab 0 Hh m step) ∧
      ∀ p q j, squareCoeff (glueMap lab W (windowCounts C s Ψ))
          (mapCoeff (ZMod 2) (id : G₀ × ZMod m → G₀ × ZMod m)) (splitCoeff lab 0 Hh m step)
          p q j ≠ 0 →
        Sum.elim (gluedDegree C s lab W gr σ) (fun q => C.maslov (e₀ q.1) + τ q.2) q =
          Sum.elim gr (fun q : G₀ × ZMod m => C.maslov (e₀ q.1) + τ q.2) p + 2 * j := by
  classical
  have hnb := hbgr.eq_zero_of_neg
  have hK : ∀ k, ∃ K : {x // lab x = k} → G₀ → ℤ → ZMod 2, k ∈ Set.Ico a top → k < N' →
      (∀ x y n, n < 0 → K x y n = 0) ∧
      (∀ x y n, K x y n ≠ 0 → C.maslov (e₀ y) = gr x + 2 * n + (1 - σ k - 2 * s k)) ∧
      ∀ x y n, convolve (coeffCounts (Ψ k) e₀ fun v => C.alexander v - s k) T x y n + eh x y n =
        convolve (fun x y : {x // lab x = k} => b x y) K x y n + convolve K c₀ x y n := by
    intro k
    by_cases hk : k ∈ Set.Ico a top ∧ k < N'
    · obtain ⟨H, hU, hh, hH⟩ := hflip k hk.1 hk.2
      obtain ⟨K, hK⟩ := exists_homotopyCounts (f := Ψ k)
        (c := fun x y : {x // lab x = k} => b x y) (F := fun x : {x // lab x = k} => eh x)
        (gr := fun x : {x // lab x = k} => gr x) hneg₀ hc₀ (fun x y => hnb x.1 y.1) (hlev k hk.1)
        hTneg hT (fun x => neh x.1) hU hh hH
      exact ⟨K, fun _ _ => hK⟩
    · exact ⟨0, fun h h' => absurd ⟨h, h'⟩ hk⟩
  choose K hK using hK
  set Hh : X → G₀ → ℤ → ZMod 2 := fun x => if lab x < N' then K (lab x) ⟨x, rfl⟩ else 0 with hHh
  have nHh : ∀ x y n, n < 0 → Hh x y n = 0 := fun x y n hn => by
    simp only [hHh]
    split_ifs with h
    exacts [(hK _ (hlab x) h).1 _ _ _ hn, rfl]
  have ng : ∀ x q n, n < 0 → glueMap lab W (windowCounts C s Ψ) x q n = 0 :=
    glueMap_neg fun x v n hn => coeffCounts_neg _ _ _ _ _ hn
  have hgl : ∀ x q n, glueMap lab W (windowCounts C s Ψ) x q n ≠ 0 →
      gluedLabel lab W q = lab x := gluedLabel_eq_of_glueMap
  have hcm := fun p y n => convolve_gluedMaps_comm (M := M) (N' := N') hlev hδ hfd hhook hTneg hT
    hbgr hb hlab hW hneg₀ hc₀ p y n
  have hf : ∀ p q n, n < 0 → gluedFirst C s W Ψ e₀ M p q n = 0 ∧
      gluedSecond C s W Ψ e₀ N' T p q n = 0 := by
    intro p q n hn
    constructor
    · simp only [gluedFirst]
      split_ifs
      · rcases p with x | l <;>
          exact coeffCounts_neg _ _ _ _ _ hn
      · rfl
    · simp only [gluedSecond]
      split_ifs
      exacts [convolve_of_neg _ _ _ _ hn, rfl]
  refine ⟨Hh, isNaturalitySquare_split hnb
    (gluedCoeff_neg hnb fun k _ => coeffCounts_neg _ _) hneg₀ nev neh
    (fun p q n hn => (hf p q n hn).1) (fun p q n hn => (hf p q n hn).2) ng (fun _ _ _ _ => rfl)
    nHh hb (gluedLabel_eq_of_gluedCoeff hb) hgl (fun x y n hn => ?_)
    (fun x y n hn => hehd x y n hn) (fun p y n _ => (hcm p y n).1) (fun p y n _ => (hcm p y n).2)
    (fun x q n _ => convolve_glueMap_windowCounts_comm hb hnb (fun k hk => hlev k (hW k hk))
      (fun k hk => hδ k (hW k hk)) (fun k hk => hfd k (hW k hk)) x q n)
    (fun x y n hn h0 => ?_) (fun x y n hn h0 => ?_), ?_⟩
  · -- the first map of the source is a chain map
    have hn' : n < (N : ℤ) := hn
    set ev' : X → G₀ → ℤ → ZMod 2 := fun x y j =>
      if M ≤ lab x then classCounts Ψ e₀ (fun _ _ => 0) x y j else 0 with hev'
    rw [convolve_congr (a' := b) (b' := ev') (fun _ _ _ _ => rfl)
        fun z w j hj => hev z w j (by omega),
      convolve_congr (a' := ev') (b' := c₀) (fun z w j hj => hev z w j (by omega))
        fun _ _ _ _ => rfl]
    let P : {z // lab z = lab x} := ⟨x, rfl⟩
    rw [← convolve_label hb _ P]
    by_cases hM : M ≤ lab x
    · have e : ∀ z : {z // lab z = lab x}, ev' z.1 =
          coeffCounts (Ψ (lab x)) e₀ (fun _ => 0) z := fun z => funext₂ fun w j => by
        simp only [hev', z.2, hM, if_true, classCounts_label]
      rw [funext e, convolve_coeffCounts_comm hneg₀ hc₀ (fun x y => hnb x.1 y.1)
        (hδ _ (hlab x)) (hfd _ (hlab x)) P y n]
      exact (finsum_congr fun z => Finset.sum_congr rfl fun i _ => by rw [← e P])
    · refine (finsum_eq_zero_of_forall_eq_zero fun z => Finset.sum_eq_zero fun i _ => ?_).trans
        (finsum_eq_zero_of_forall_eq_zero fun z => Finset.sum_eq_zero fun i _ => ?_).symm
      · simp [hev', z.2, hM]
      · simp [hev', hM]
  · -- the first homotopy is zero
    rw [convolve_glueMap_gluedFirst (fun k hk => hlev k (hW k hk)) M x y h0, hev x y n hn]
    simp [convolve, ZModModule.add_self]
  · -- the second is that of the flip
    rw [convolve_glueMap_gluedSecond (fun z => hlev _ (hlab z)) (fun k hk => hlev k (hW k hk))
      hTneg]
    let P : {z // lab z = lab x} := ⟨x, rfl⟩
    rw [← convolve_label hb Hh P]
    by_cases hN : lab x < N'
    · rw [if_pos hN]
      have e : ∀ z : {z // lab z = lab x}, Hh z.1 = K (lab x) z := fun z => by
        obtain ⟨z, hz⟩ := z
        simp only [hHh, hz, hN, if_true]
        congr <;> simp [hz]
      rw [funext e]
      refine Eq.trans ?_ (((hK _ (hlab x) hN).2.2 P y n).trans ?_)
      · refine congrArg₂ (· + ·) ?_ rfl
        exact finsum_congr fun z => Finset.sum_congr rfl fun i _ => rfl
      · refine congrArg₂ (· + ·) rfl ?_
        exact (finsum_congr fun z => Finset.sum_congr rfl fun i _ => by rw [← e P])
    · rw [if_neg hN, Pi.zero_apply, Pi.zero_apply, heh₀ x (not_lt.1 hN) y n hn, zero_add]
      refine (add_eq_zero_iff_eq_neg.2 ?_).symm
      rw [ZModModule.neg_eq_self]
      refine (finsum_eq_zero_of_forall_eq_zero fun z => Finset.sum_eq_zero fun i _ => ?_).trans
        (finsum_eq_zero_of_forall_eq_zero fun z => Finset.sum_eq_zero fun i _ => ?_).symm
      · simp [hHh, z.2, hN]
      · simp [hHh, hN]
  · rintro (x | ⟨u, t⟩) (q | ⟨y, t'⟩) j hj <;>
      simp only [squareCoeff, ne_eq, not_true] at hj <;>
      simp only [Sum.elim_inl, Sum.elim_inr]
    · rcases q with z | ⟨l, v⟩ <;>
        simp only [glueMap, Sum.elim_inl, Sum.elim_inr, mapCoeff, id_eq] at hj <;>
        simp only [gluedDegree, Sum.elim_inl, Sum.elim_inr]
      · split_ifs at hj with e
        · rw [e.1, e.2]
          simp
        · exact absurd rfl hj
      · split_ifs at hj with e
        · simp only [windowCounts, coeffCounts, Equiv.refl_apply, add_zero, hookFactor_single,
            MvPolynomial.coeff_divMonomial, hookExponent, ← single_add] at hj
          split_ifs at hj with hpos
          · have := hdeg _ (hlab x) ⟨x, rfl⟩ v _ (MvPolynomial.mem_support_iff.2 hj)
            simp only [single_eq_same] at this
            rw [← e]
            omega
          · exact absurd rfl hj
        · exact absurd rfl hj
    · simp only [splitCoeff, Pi.zero_apply, ite_self, zero_add] at hj
      split_ifs at hj with ht
      · simp only [hHh] at hj
        split_ifs at hj with hN
        · have := (hK _ (hlab x) hN).2.1 _ _ _ hj
          simp only at this
          have := hτh _ ⟨(hlab x).1, hN⟩
          rw [ht]
          omega
        · exact absurd rfl hj
      · exact absurd rfl hj
    · simp only [mapCoeff, id_eq] at hj
      split_ifs at hj with e
      · obtain ⟨e, rfl⟩ := e
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        simp
      · exact absurd rfl hj

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
