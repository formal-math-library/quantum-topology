/-
A coloured cycle step followed by the step back.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.LevelFitting
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepMonochrome
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepPaths
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepTurns

/-!
# A coloured cycle step and the step back

The step back is the mirror image of the step: its surfaces have the same Euler characteristics
and, with the references exchanged, its circles are the same.  So the product of the two weights
has the sign of the monochrome surfaces and of the references, over the differences to the powers
of the bichrome surfaces.

* `GlFoam.SlabFoam.hasEvenSurfaces_of_fillable`: parities of data between fillable colourings.
* `GlFoam.IsCycleStep.openCircleCount_symm`: the circles of the step back.
* `GlFoam.IsCycleStep.transferWeight_mul_symm_of_fits`: the product of the weights.
-/

namespace GlFoam

namespace SlabFoam

variable {Γ Γ' : PlaneWeb} {N : ℕ}

/-- Between fillable colourings data with the parity of the circles make all surfaces even. -/
theorem hasEvenSurfaces_of_fillable (W : SlabFoam Γ Γ') (y : Colouring N W.toFoam)
    (hb : FoamBetween.IsFillable (W.bottomPigments y))
    (ht : FoamBetween.IsFillable (W.topPigments y)) {L₀ L₁ : LevelData N}
    (h₀ : L₀.HasParity (W.bottomPigments y)) (h₁ : L₁.HasParity (W.topPigments y)) :
    y.HasEvenSurfaces L₀ L₁ := by
  obtain ⟨F, G₀, c₀, e₀⟩ := id hb
  obtain ⟨F₁, G, c₁, e₁⟩ := id ht
  obtain ⟨hxl, hyu⟩ := restrict_glueColouring F.toSlab W (F.lowerColouring G₀ c₀) y e₀
  set p := F.toSlab.glueColouring W (F.lowerColouring G₀ c₀) y e₀
  have htop : (F.toSlab.stack W).topPigments p =
      G.toSlab.bottomPigments (F₁.upperColouring G c₁) := by
    rw [topPigments_stack, hyu]
    exact e₁.symm.trans (F₁.topPigments_lowerColouring G c₁)
  obtain ⟨hpl, hzu⟩ :=
    restrict_glueColouring (F.toSlab.stack W) G.toSlab p (F₁.upperColouring G c₁) htop
  set c := (F.toSlab.stack W).glueColouring G.toSlab p (F₁.upperColouring G c₁) htop
  have hclosed : ((F.toSlab.stack W).stack G.toSlab).toFoam.IsClosed := isClosed_of_empty _
  have hF₁ := FoamBetween.isClosed_stack F₁ G
  have hx := hasEvenSurfaces_lower F (F.lowerColouring G₀ c₀) e₀ hb h₀
  have hx₁ := hasEvenSurfaces_lower F₁ (F₁.lowerColouring G c₁) e₁ ht h₁
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · obtain ⟨a, ha⟩ := c.even_eulerChar_monochrome hclosed i
    obtain ⟨u, hu⟩ := hx.mono i
    obtain ⟨v, hv⟩ := hx₁.mono i
    obtain ⟨w, hw⟩ := c₁.even_eulerChar_monochrome hF₁ i
    rw [eulerChar_monochrome_stack, hpl, hzu, eulerChar_monochrome_stack, hxl, hyu,
      PlaneWeb.IsColouring.eulerOf_monochrome (isColouring_topPigments _ _),
      PlaneWeb.IsColouring.eulerOf_monochrome (isColouring_topPigments _ _)] at ha
    rw [F₁.eulerChar_monochrome_stack G,
      (F₁.isColouring_topPigments _).eulerOf_monochrome] at hw
    simp only [LevelData.empty, Pi.zero_apply] at hu hv
    refine ⟨a - u + v - w, ?_⟩
    have k₁ : eulerChar F.toSlab.vertex ((F.lowerColouring G₀ c₀).monochrome i) =
        eulerChar F.vertex ((F.lowerColouring G₀ c₀).monochrome i) := rfl
    have k₂ : eulerChar G.toSlab.vertex ((F₁.upperColouring G c₁).monochrome i) =
        eulerChar G.vertex ((F₁.upperColouring G c₁).monochrome i) := rfl
    omega
  · obtain ⟨a, ha⟩ := c.even_eulerChar_bichrome hclosed i j
    obtain ⟨u, hu⟩ := hx.bi i j hij
    obtain ⟨v, hv⟩ := hx₁.bi i j hij
    obtain ⟨w, hw⟩ := c₁.even_eulerChar_bichrome hF₁ i j
    rw [eulerChar_bichrome_stack, hpl, hzu, eulerChar_bichrome_stack, hxl, hyu] at ha
    rw [F₁.eulerChar_bichrome_stack G] at hw
    have h₂ := PlaneWeb.eulerOf_bichrome (F.toSlab.isColouring_topPigments
      (F.lowerColouring G₀ c₀)) i j
    have h₃ := PlaneWeb.eulerOf_bichrome ((F.toSlab.stack W).isColouring_topPigments p) i j
    have h₄ := PlaneWeb.eulerOf_bichrome (F₁.isColouring_topPigments
      (F₁.lowerColouring G c₁)) i j
    simp only [LevelData.empty, Pi.zero_apply] at hu hv
    refine ⟨a - u + v - w, ?_⟩
    have k₁ : eulerChar F.toSlab.vertex ((F.lowerColouring G₀ c₀).bichrome i j) =
        eulerChar F.vertex ((F.lowerColouring G₀ c₀).bichrome i j) := rfl
    have k₂ : eulerChar G.toSlab.vertex ((F₁.upperColouring G c₁).bichrome i j) =
        eulerChar G.vertex ((F₁.upperColouring G c₁).bichrome i j) := rfl
    omega

end SlabFoam

/-- Reversing all arcs does not change the circles. -/
theorem arcCircleCount_swap {E V : Type*} (s t : E → V) : arcCircleCount t s = arcCircleCount s t :=
  Nat.card_congr
    { toFun := Quot.lift (Quot.mk _) fun _ _ h =>
        (Quot.sound (r := fun e e' => t e = s e') h.symm).symm
      invFun := Quot.lift (Quot.mk _) fun _ _ h =>
        (Quot.sound (r := fun e e' => s e = t e') h.symm).symm
      left_inv := fun q => Quot.inductionOn q fun _ => rfl
      right_inv := fun q => Quot.inductionOn q fun _ => rfl }

/-- The height turned over. -/
noncomputable def mirrorHeight (v : (ℝ × ℝ) × ℝ) : (ℝ × ℝ) × ℝ :=
  (v.1, 1 - v.2)

/-- Turning the height over twice does nothing. -/
theorem mirrorHeight_mirrorHeight (v : (ℝ × ℝ) × ℝ) : mirrorHeight (mirrorHeight v) = v :=
  Prod.ext rfl (sub_sub_cancel 1 v.2)

/-- The arcs of a step read with the height turned over. -/
theorem SlabFoam.eqvGen_stepArc_mirror {A A' : ℝ × ℝ → Prop} {B B' : ℝ × ℝ → ℝ × ℝ → Prop}
    (hB : ∀ p q, B p q → B' p q) {v w : (ℝ × ℝ) × ℝ}
    (h : Relation.EqvGen (SlabFoam.StepArc A A' B) v w) :
    Relation.EqvGen (SlabFoam.StepArc A' A B') (mirrorHeight v) (mirrorHeight w) := by
  induction h with
  | rel v w h =>
    cases h with
    | lower p hp =>
      refine (Relation.EqvGen.rel _ _ ?_).symm _ _
      simp only [mirrorHeight, sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      exact .upper p hp
    | upper p hp =>
      refine (Relation.EqvGen.rel _ _ ?_).symm _ _
      simp only [mirrorHeight, sub_self, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      exact .lower p hp
    | side p q hpq =>
      refine Relation.EqvGen.rel _ _ ?_
      simp only [mirrorHeight, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      exact .side p q (hB p q hpq)
  | refl v => exact .refl _
  | symm v w _ ih => exact ih.symm _ _
  | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂

namespace IsCycleStep

variable {n : ℕ} [NeZero n] {N m : ℕ} {Γ Γ' : PlaneWeb} {P : Fin n → ℝ × ℝ} {a : Bool}
  (hs : IsCycleStep Γ Γ' m P a) (D D' : MvPolynomial.symmetricSubalgebra (Fin m) ℤ)
  (y : Colouring N hs.foam) (y' : Colouring N hs.symm.foam)
  (hb' : (hs.symm.slab D').bottomPigments y' = (hs.slab D).topPigments y)
  (ht' : (hs.symm.slab D').topPigments y' = (hs.slab D).bottomPigments y)
include hb' ht'

open Classical in
/-- **The surfaces of a pigment in the step back.** -/
theorem eulerChar_monochrome_symm (i : Fin N) :
    eulerChar (hs.symm.slab D').vertex (y'.monochrome i) =
      eulerChar (hs.slab D).vertex (y.monochrome i) := by
  refine mul_left_cancel₀ (two_ne_zero' ℤ) ?_
  rw [hs.symm.two_mul_eulerChar_monochrome D' y' i, hs.two_mul_eulerChar_monochrome D y i,
    hs.membrane_symm D D' hb' ht', hb']
  split_ifs
  · simp only [turnFlow_rev hs.injective hs.three_le (hs.isPigmentStep D y)]
    congr 2
    exact Finset.card_equiv Fin.revPerm fun k => by simp
  · rfl

/-- **The circles of the step back.**  With the references exchanged they are as many as those of
the step, given crossings paired as they are joined along it. -/
theorem openCircleCount_symm (e : HasExits Γ Γ' P) (e' : HasExits Γ' Γ (P ∘ Fin.rev))
    (hb : FoamBetween.IsFillable ((hs.slab D).bottomPigments y))
    (ht : FoamBetween.IsFillable ((hs.slab D).topPigments y))
    {R₀ R₁ : Finset ((ℝ × ℝ) × (ℝ × ℝ))} {i j : Fin N}
    (h₀ : IsLevelReference R₀ (Γ.upCrossings ((hs.slab D).bottomPigments y) i j)
      (Γ.downCrossings ((hs.slab D).bottomPigments y) i j))
    (h₁ : IsLevelReference R₁ (Γ'.upCrossings ((hs.slab D).topPigments y) i j)
      (Γ'.downCrossings ((hs.slab D).topPigments y) i j))
    {ι : Type} {sP tP : ι → (ℝ × ℝ) × ℝ} (hinj : Function.Injective sP)
    (hinj' : Function.Injective tP)
    (hconn : ∀ x, Relation.EqvGen (SlabFoam.StepArc
      (fun p => Parted (Γ.coloursAt ((hs.slab D).bottomPigments y) p) i j)
      (fun p => Parted (Γ'.coloursAt ((hs.slab D).topPigments y) p) i j)
      fun p q => Parted (rimColours P ((hs.slab D).bottomPigments y)
        ((hs.slab D).topPigments y) (y.1 hs.membraneFacet) p q) i j) (sP x) (tP x))
    (hstarts : ∀ v : (ℝ × ℝ) × ℝ, (∃ x, sP x = v) ↔
      (v.2 = 0 ∧ v.1 ∈ Γ.upCrossings ((hs.slab D).bottomPigments y) i j) ∨
        (v.2 = 1 ∧ v.1 ∈ Γ'.downCrossings ((hs.slab D).topPigments y) i j))
    (hends : ∀ v : (ℝ × ℝ) × ℝ, (∃ x, tP x = v) ↔
      (v.2 = 0 ∧ v.1 ∈ Γ.downCrossings ((hs.slab D).bottomPigments y) i j) ∨
        (v.2 = 1 ∧ v.1 ∈ Γ'.upCrossings ((hs.slab D).topPigments y) i j)) :
    y.openCircleCount i j R₀ R₁ = y'.openCircleCount i j R₁ R₀ := by
  have hm := hs.membrane_symm D D' hb' ht'
  have hflip : Function.Injective mirrorHeight :=
    Function.LeftInverse.injective mirrorHeight_mirrorHeight
  have hrim : ∀ p q, rimColours (P ∘ Fin.rev) ((hs.slab D).topPigments y)
      ((hs.slab D).bottomPigments y) (y.1 hs.membraneFacet) p q =
        rimColours P ((hs.slab D).bottomPigments y) ((hs.slab D).topPigments y)
          (y.1 hs.membraneFacet) p q := fun p q => by
    have hside : (∃ k, s((P ∘ Fin.rev) k, (P ∘ Fin.rev) (k + 1)) = s(p, q)) ↔
        ∃ k, s(P k, P (k + 1)) = s(p, q) := by
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨(k + 1).rev, ?_⟩
        rw [rev_add_one_add_one, ← hk, Sym2.eq_swap]
        rfl
      · rintro ⟨k, hk⟩
        refine ⟨(k + 1).rev, ?_⟩
        simp only [Function.comp_apply, Fin.rev_rev, rev_add_one_add_one]
        rw [← hk, Sym2.eq_swap]
    ext S
    simp only [rimColours, Set.mem_ofPred_eq, hside]
    exact or_left_comm
  have hflipmem : ∀ (v : (ℝ × ℝ) × ℝ) (f : ι → (ℝ × ℝ) × ℝ),
      (∃ x, mirrorHeight (f x) = v) ↔ ∃ x, f x = mirrorHeight v := fun v f => exists_congr fun x =>
    ⟨fun h => by rw [← h, mirrorHeight_mirrorHeight], fun h => by rw [h, mirrorHeight_mirrorHeight]⟩
  rw [hs.openCircleCount_eq_paths D e y hb ht h₀ h₁ hinj hconn hstarts hends,
    hs.symm.openCircleCount_eq_paths D' e' y' (hb'.symm ▸ ht) (ht'.symm ▸ hb) (hb'.symm ▸ h₁)
      (ht'.symm ▸ h₀) (sP := mirrorHeight ∘ tP) (tP := mirrorHeight ∘ sP) (hflip.comp hinj')
      (fun x => ?_) (fun v => ?_) fun v => ?_]
  · rw [← arcCircleCount_swap]
    refine (arcCircleCount_congr (Equiv.sumCongr (Equiv.refl ι) (Equiv.sumComm _ _)) hflip ?_ ?_).symm
    · rintro (x | r | r) <;> simp [mirrorHeight]
    · rintro (x | r | r) <;> simp [mirrorHeight]
  · rw [hb', ht', hm]
    exact (SlabFoam.eqvGen_stepArc_mirror (fun p q h => by rw [hrim]; exact h) (hconn x)).symm _ _
  · rw [hb', ht']
    refine ((hflipmem v tP).trans (hends _)).trans ?_
    simp only [mirrorHeight, sub_eq_zero, sub_eq_self, @eq_comm ℝ 1 v.2]
    exact or_comm
  · rw [hb', ht']
    refine ((hflipmem v sP).trans (hstarts _)).trans ?_
    simp only [mirrorHeight, sub_eq_zero, sub_eq_self, @eq_comm ℝ 1 v.2]
    exact or_comm

open Classical in
/-- **The weight there and back.**  If the circles of the step back are those of the step with the
references exchanged, the product of the weights has the sign of the monochrome surfaces and the
references, over the powers of the bichrome surfaces. -/
theorem transferWeight_mul_symm_of_fits
    (hb : FoamBetween.IsFillable ((hs.slab D).bottomPigments y))
    (ht : FoamBetween.IsFillable ((hs.slab D).topPigments y)) {L₀ L₁ : LevelData N}
    (h₀ : L₀.Fits ((hs.slab D).bottomPigments y)) (h₁ : L₁.Fits ((hs.slab D).topPigments y))
    (hoc : ∀ p ∈ pigmentPairs N,
      y.openCircleCount p.1 p.2 (L₀.refs p.1 p.2) (L₁.refs p.1 p.2) =
        y'.openCircleCount p.1 p.2 (L₁.refs p.1 p.2) (L₀.refs p.1 p.2)) :
    SlabFoam.transferWeight (hs.slab D) y * SlabFoam.transferWeight (hs.symm.slab D') y' =
      (-1) ^ ((∑ i : Fin N, ((i : ℕ) + 1 : ℤ) * eulerChar (hs.slab D).vertex (y.monochrome i)) +
          ∑ p ∈ pigmentPairs N, (((L₀.refs p.1 p.2).card : ℤ) + (L₁.refs p.1 p.2).card)) /
        ∏ p ∈ pigmentPairs N, LinkPoly.FoamEvaluation.diagonal ℤ p.1 p.2 ^
          eulerChar (hs.slab D).vertex (y.bichrome p.1 p.2) := by
  have w₁ := (hs.slab D).transferWeight_mul_levelGauge_of_fits y hb ht h₀ h₁
  have w₂ := (hs.symm.slab D').transferWeight_mul_levelGauge_of_fits y' (hb'.symm ▸ ht)
    (ht'.symm ▸ hb) (hb'.symm ▸ h₁) (ht'.symm ▸ h₀)
  rw [hb', ht'] at w₂
  have g₀ := SlabFoam.levelGauge_ne_zero (L := L₀) hb
  have g₁ := SlabFoam.levelGauge_ne_zero (L := L₁) ht
  have key : ∀ {R : Type} [CommRing R] [IsDomain R] {t t' x y o o' : R}, t * x = y * o →
      t' * y = x * o' → x ≠ 0 → y ≠ 0 → t * t' = o * o' :=
    fun {R} _ _ {t t' x y o o'} h h' hx hy =>
      mul_right_cancel₀ (mul_ne_zero hx hy) (by linear_combination t' * y * h + y * o * h')
  refine (key w₁ w₂ g₀ g₁).trans ?_
  have ev := (hs.slab D).hasEvenSurfaces_of_fillable y hb ht h₀.parity h₁.parity
  have hne : (-1 : FractionRing (MvPolynomial (Fin N) ℤ)) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hden : y.openDenominator L₀ L₁ * y'.openDenominator L₁ L₀ =
      ∏ p ∈ pigmentPairs N, LinkPoly.FoamEvaluation.diagonal ℤ p.1 p.2 ^
        eulerChar (hs.slab D).vertex (y.bichrome p.1 p.2) := by
    rw [Colouring.openDenominator, Colouring.openDenominator, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hlt := (Finset.mem_filter.1 hp).2
    rw [← zpow_add₀ (algebraMap_X_sub_X_ne_zero hlt.ne)]
    refine congrArg₂ (· ^ ·) rfl ?_
    obtain ⟨u, hu⟩ := ev.bi p.1 p.2 hlt
    have hu' : eulerChar (hs.slab D).vertex (y.bichrome p.1 p.2) + L₁.bi p.1 p.2 - L₀.bi p.1 p.2 =
        u + u := hu
    have e₃ : eulerChar (hs.symm.slab D').vertex (y'.bichrome p.1 p.2) =
        eulerChar (hs.slab D).vertex (y.bichrome p.1 p.2) :=
      hs.eulerChar_bichrome_symm D D' hb' ht' p.1 p.2
    show (eulerChar (hs.slab D).vertex (y.bichrome p.1 p.2) + L₁.bi p.1 p.2 - L₀.bi p.1 p.2) / 2 +
      (eulerChar (hs.symm.slab D').vertex (y'.bichrome p.1 p.2) + L₀.bi p.1 p.2 - L₁.bi p.1 p.2) / 2 =
      eulerChar (hs.slab D).vertex (y.bichrome p.1 p.2)
    omega
  unfold Colouring.openWeight
  rw [div_mul_div_comm, ← zpow_add₀ hne]
  refine congrArg₂ (· / ·) ?_ hden
  have hm : ∀ i : Fin N,
      (eulerChar (hs.slab D).vertex (y.monochrome i) + L₁.mono i - L₀.mono i) / 2 +
        (eulerChar (hs.symm.slab D').vertex (y'.monochrome i) + L₀.mono i - L₁.mono i) / 2 =
      eulerChar (hs.slab D).vertex (y.monochrome i) := fun i => by
    obtain ⟨u, hu⟩ := ev.mono i
    have hu' : eulerChar (hs.slab D).vertex (y.monochrome i) + L₁.mono i - L₀.mono i = u + u := hu
    have e₃ := hs.eulerChar_monochrome_symm D D' y y' hb' ht' i
    omega
  have hsum : (∑ i : Fin N, ((i : ℕ) + 1 : ℤ) *
        ((eulerChar (hs.slab D).vertex (y.monochrome i) + L₁.mono i - L₀.mono i) / 2)) +
      ∑ i : Fin N, ((i : ℕ) + 1 : ℤ) *
        ((eulerChar (hs.symm.slab D').vertex (y'.monochrome i) + L₀.mono i - L₁.mono i) / 2) =
      ∑ i : Fin N, ((i : ℕ) + 1 : ℤ) * eulerChar (hs.slab D).vertex (y.monochrome i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_add, hm i]
  have hpair : (∑ p ∈ pigmentPairs N,
        ((y.openCircleCount p.1 p.2 (L₀.refs p.1 p.2) (L₁.refs p.1 p.2) +
          (L₀.refs p.1 p.2).card : ℕ) : ℤ)) +
      ∑ p ∈ pigmentPairs N, ((y'.openCircleCount p.1 p.2 (L₁.refs p.1 p.2) (L₀.refs p.1 p.2) +
          (L₁.refs p.1 p.2).card : ℕ) : ℤ) =
      (∑ p ∈ pigmentPairs N, (((L₀.refs p.1 p.2).card : ℤ) + (L₁.refs p.1 p.2).card)) +
        2 * ∑ p ∈ pigmentPairs N,
          (y.openCircleCount p.1 p.2 (L₀.refs p.1 p.2) (L₁.refs p.1 p.2) : ℤ) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← hoc p hp]
    push_cast
    ring
  have h₁' : y.openSign L₀ L₁ + y'.openSign L₁ L₀ =
      ((∑ i : Fin N, ((i : ℕ) + 1 : ℤ) * eulerChar (hs.slab D).vertex (y.monochrome i)) +
          ∑ p ∈ pigmentPairs N, (((L₀.refs p.1 p.2).card : ℤ) + (L₁.refs p.1 p.2).card)) +
        2 * ∑ p ∈ pigmentPairs N,
          (y.openCircleCount p.1 p.2 (L₀.refs p.1 p.2) (L₁.refs p.1 p.2) : ℤ) := by
    have s₁ : y.openSign L₀ L₁ = (∑ i : Fin N, ((i : ℕ) + 1 : ℤ) *
        ((eulerChar (hs.slab D).vertex (y.monochrome i) + L₁.mono i - L₀.mono i) / 2)) +
      ∑ p ∈ pigmentPairs N, ((y.openCircleCount p.1 p.2 (L₀.refs p.1 p.2) (L₁.refs p.1 p.2) +
        (L₀.refs p.1 p.2).card : ℕ) : ℤ) := rfl
    have s₂ : y'.openSign L₁ L₀ = (∑ i : Fin N, ((i : ℕ) + 1 : ℤ) *
        ((eulerChar (hs.symm.slab D').vertex (y'.monochrome i) + L₀.mono i - L₁.mono i) / 2)) +
      ∑ p ∈ pigmentPairs N, ((y'.openCircleCount p.1 p.2 (L₁.refs p.1 p.2) (L₀.refs p.1 p.2) +
        (L₁.refs p.1 p.2).card : ℕ) : ℤ) := rfl
    omega
  refine (congrArg (fun x : ℤ => (-1 : FractionRing (MvPolynomial (Fin N) ℤ)) ^ x) h₁').trans ?_
  rw [zpow_add₀ hne, zpow_mul, show (-1 : FractionRing (MvPolynomial (Fin N) ℤ)) ^ (2 : ℤ) = 1
    from Even.neg_one_zpow ⟨1, rfl⟩, one_zpow, mul_one]

end IsCycleStep

end GlFoam
