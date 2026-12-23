/-
Exchanging the halves of coloured stacks of slab foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamColouring
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackExchange

/-!
# The exchange rule for slab foams

The sign and the denominator of a colouring of a closed stack count circles and Euler
characteristics, and neither needs the foams to lie in space.  So two coloured closed stacks of
slab foams that colour the middle web alike have the product of weights of the exchanged ones.

* `GlFoam.SlabFoam.colourWeight_exchange`: the exchange rule.
* `GlFoam.FoamBetween.circleSide_lowerSide`, `GlFoam.FoamBetween.circleSide_upperSide`: circle
  sides in a stack of foams between webs.
-/

namespace GlFoam

open Triangulation

namespace SlabFoam

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb} {N : ℕ}

section Restrict

variable (F : SlabFoam Γ₀ Γ₁) (G : SlabFoam Γ₁ Γ₂) (c : Colouring N (F.stack G).toFoam)
  {c₁ : Colouring N F.toFoam} {c₂ : Colouring N G.toFoam} (h₁ : F.lowerColouring G c = c₁)
  (h₂ : F.upperColouring G c = c₂) (i j : Fin N)

/-- Circle sides and their senses in the lower foam. -/
theorem circleSide_lowerSide (u : Fin F.numTriangles × Fin 3) :
    (c.IsCircleSide i j (F.lowerSide G u) ↔ (F.lowerColouring G c).IsCircleSide i j u) ∧
      (c.IsPositiveSide i j (F.lowerSide G u) ↔
        (F.lowerColouring G c).IsPositiveSide i j u) := by
  constructor
  · unfold Colouring.IsCircleSide
    refine and_congr (F.isThick_lowerSide G u) ?_
    simp only [show (F.stack G).prev = F.stackNext G from rfl, stackNext_lowerSide,
      pigments_castAdd]
  · unfold Colouring.IsPositiveSide
    simp only [show (F.stack G).prev = F.stackNext G from rfl, stackNext_lowerSide,
      pigments_castAdd]

/-- Circle sides and their senses in the upper foam. -/
theorem circleSide_upperSide (u : Fin G.numTriangles × Fin 3) :
    (c.IsCircleSide i j (F.upperSide G u) ↔ (F.upperColouring G c).IsCircleSide i j u) ∧
      (c.IsPositiveSide i j (F.upperSide G u) ↔
        (F.upperColouring G c).IsPositiveSide i j u) := by
  constructor
  · unfold Colouring.IsCircleSide
    refine and_congr (F.isThick_upperSide G u) ?_
    simp only [show (F.stack G).prev = F.stackNext G from rfl, stackNext_upperSide,
      pigments_natAdd]
  · unfold Colouring.IsPositiveSide
    simp only [show (F.stack G).prev = F.stackNext G from rfl, stackNext_upperSide,
      pigments_natAdd]

include h₁ h₂ in
/-- The positive circle sides of a stack are those of the two foams. -/
theorem exists_positiveSidesEquiv :
    ∃ e : c₁.PositiveSides i j ⊕ c₂.PositiveSides i j ≃ c.PositiveSides i j,
      ∀ x, (e x).1 = Sum.elim (fun u => F.lowerSide G u.1) (fun u => F.upperSide G u.1) x := by
  subst h₁ h₂
  let f : (F.lowerColouring G c).PositiveSides i j ⊕ (F.upperColouring G c).PositiveSides i j →
      c.PositiveSides i j :=
    Sum.elim
      (fun u => ⟨F.lowerSide G u.1, (F.circleSide_lowerSide G c i j u.1).1.2 u.2.1,
        (F.circleSide_lowerSide G c i j u.1).2.2 u.2.2⟩)
      (fun u => ⟨F.upperSide G u.1, (F.circleSide_upperSide G c i j u.1).1.2 u.2.1,
        (F.circleSide_upperSide G c i j u.1).2.2 u.2.2⟩)
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, fun x => ?_⟩
  · rintro (u | u) (v | v) huv <;> simp only [f, Sum.elim_inl, Sum.elim_inr] at huv
    · exact congrArg Sum.inl (Subtype.ext (F.lowerSide_injective G (congrArg Subtype.val huv)))
    · exact absurd (congrArg Subtype.val huv) (F.lowerSide_ne_upperSide G _ _)
    · exact absurd (congrArg Subtype.val huv).symm (F.lowerSide_ne_upperSide G _ _)
    · exact congrArg Sum.inr (Subtype.ext (F.upperSide_injective G (congrArg Subtype.val huv)))
  · rintro ⟨s, hs, hp⟩
    rcases F.stackSide_cases G s with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact ⟨Sum.inl ⟨u, (F.circleSide_lowerSide G c i j u).1.1 hs,
        (F.circleSide_lowerSide G c i j u).2.1 hp⟩, rfl⟩
    · exact ⟨Sum.inr ⟨u, (F.circleSide_upperSide G c i j u).1.1 hs,
        (F.circleSide_upperSide G c i j u).2.1 hp⟩, rfl⟩
  · rcases x with u | u <;> rfl

end Restrict

section Exchange

variable {F F' : SlabFoam Γ₀ Γ₁} {G G' : SlabFoam Γ₁ Γ₂}
  (hFG : (F.stack G).toFoam.IsClosed) (hFG' : (F.stack G').toFoam.IsClosed)
  (hF'G : (F'.stack G).toFoam.IsClosed) (hF'G' : (F'.stack G').toFoam.IsClosed)
  {c : Colouring N (F.stack G).toFoam} {c' : Colouring N (F'.stack G').toFoam}
  {d : Colouring N (F.stack G').toFoam} {d' : Colouring N (F'.stack G).toFoam}
  (h₁ : F.lowerColouring G' d = F.lowerColouring G c)
  (h₂ : F.upperColouring G' d = F'.upperColouring G' c')
  (h₁' : F'.lowerColouring G d' = F'.lowerColouring G' c')
  (h₂' : F'.upperColouring G d' = F.upperColouring G c)

include hFG hFG' hF'G hF'G' h₁ h₂ h₁' h₂' in
/-- **Parity.**  The positive circles of four exchanged stacks are even in number. -/
theorem even_positiveCircleCount_exchange (i j : Fin N) :
    Even (c.positiveCircleCount i j + c'.positiveCircleCount i j +
      d.positiveCircleCount i j + d'.positiveCircleCount i j) := by
  classical
  obtain ⟨e, he⟩ := F.exists_positiveSidesEquiv G c rfl rfl i j
  obtain ⟨e', he'⟩ := F'.exists_positiveSidesEquiv G' c' rfl rfl i j
  obtain ⟨f, hf⟩ := F.exists_positiveSidesEquiv G' d h₁ h₂ i j
  obtain ⟨f', hf'⟩ := F'.exists_positiveSidesEquiv G d' h₁' h₂' i j
  have hc := c.circlesLocal hFG i j
  have hc' := c'.circlesLocal hF'G' i j
  have hd := d.circlesLocal hFG' i j
  have hd' := d'.circlesLocal hF'G i j
  obtain ⟨σ, hσ⟩ := c.exists_circleSucc _ hc.tail_inj hc.step (hc.positive)
  obtain ⟨σ', hσ'⟩ := c'.exists_circleSucc _ hc'.tail_inj hc'.step (hc'.positive)
  obtain ⟨τ, hτ⟩ := d.exists_circleSucc _ hd.tail_inj hd.step (hd.positive)
  obtain ⟨τ', hτ'⟩ := d'.exists_circleSucc _ hd'.tail_inj hd'.step (hd'.positive)
  rw [c.positiveCircleCount_eq_card_cycles hc.head_inj hc.tail_inj σ hσ,
    c'.positiveCircleCount_eq_card_cycles hc'.head_inj hc'.tail_inj σ' hσ',
    d.positiveCircleCount_eq_card_cycles hd.head_inj hd.tail_inj τ hτ,
    d'.positiveCircleCount_eq_card_cycles hd'.head_inj hd'.tail_inj τ' hτ']
  let swapParts : ((F.lowerColouring G c).PositiveSides i j ⊕
        (F.upperColouring G c).PositiveSides i j) ⊕
      ((F'.lowerColouring G' c').PositiveSides i j ⊕
        (F'.upperColouring G' c').PositiveSides i j) ≃
      ((F.lowerColouring G c).PositiveSides i j ⊕
        (F'.upperColouring G' c').PositiveSides i j) ⊕
      ((F'.lowerColouring G' c').PositiveSides i j ⊕
        (F.upperColouring G c).PositiveSides i j) :=
    { toFun := Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inr))
        (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.inl ∘ Sum.inr))
      invFun := Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.inr ∘ Sum.inr))
        (Sum.elim (Sum.inr ∘ Sum.inl) (Sum.inl ∘ Sum.inr))
      left_inv := by rintro ((x | x) | (x | x)) <;> rfl
      right_inv := by rintro ((x | x) | (x | x)) <;> rfl }
  refine even_card_cycles_of_sum_equiv σ σ' τ τ'
    (fun x => tail (F.stack G).vertex x.1) (fun x => head (F.stack G).vertex x.1)
    (fun x => tail (F'.stack G').vertex x.1) (fun x => head (F'.stack G').vertex x.1)
    (fun x => tail (F.stack G').vertex x.1) (fun x => head (F.stack G').vertex x.1)
    (fun x => tail (F'.stack G).vertex x.1) (fun x => head (F'.stack G).vertex x.1)
    (fun x y hxy => Subtype.ext (hc.tail_inj _ _ x.2.1 y.2.1 hxy))
    (fun x y hxy => Subtype.ext (hc'.tail_inj _ _ x.2.1 y.2.1 hxy))
    (fun x y hxy => Subtype.ext (hd.tail_inj _ _ x.2.1 y.2.1 hxy))
    (fun x y hxy => Subtype.ext (hd'.tail_inj _ _ x.2.1 y.2.1 hxy)) hσ hσ' hτ hτ'
    (((e.symm.sumCongr e'.symm).trans swapParts).trans (f.sumCongr f')) ?_ ?_
  all_goals
    intro x
    obtain ⟨x, rfl⟩ := (e.sumCongr e').surjective x
    rcases x with (x | x) | (x | x) <;> simp [swapParts, he, he', hf, hf'] <;>
      first
        | exact (tail_lowerSide _ _ _).trans (tail_lowerSide _ _ _).symm
        | exact (head_lowerSide _ _ _).trans (head_lowerSide _ _ _).symm
        | exact (tail_upperSide _ _ _).trans (tail_upperSide _ _ _).symm
        | exact (head_upperSide _ _ _).trans (head_upperSide _ _ _).symm

include hFG hFG' hF'G hF'G' h₁ h₂ h₁' h₂' in
/-- The signs of four exchanged stacks multiply to one. -/
theorem even_sign_exchange :
    Even (c.sign + c'.sign + d.sign + d'.sign) := by
  classical
  unfold Colouring.sign
  have hpair : ∀ i : Fin N, Even (((i : ℕ) + 1 : ℤ) * (eulerChar (F.stack G).vertex
      (c.monochrome i) / 2) + ((i : ℕ) + 1 : ℤ) * (eulerChar (F'.stack G').vertex
      (c'.monochrome i) / 2) + ((i : ℕ) + 1 : ℤ) * (eulerChar (F.stack G').vertex
      (d.monochrome i) / 2) + ((i : ℕ) + 1 : ℤ) * (eulerChar (F'.stack G).vertex
      (d'.monochrome i) / 2)) := by
    intro i
    rw [← mul_add, ← mul_add, ← mul_add]
    refine Even.mul_left ?_ _
    obtain ⟨a, ha⟩ := c.even_eulerChar_monochrome hFG i
    obtain ⟨a', ha'⟩ := c'.even_eulerChar_monochrome hF'G' i
    obtain ⟨b, hb⟩ := d.even_eulerChar_monochrome hFG' i
    obtain ⟨b', hb'⟩ := d'.even_eulerChar_monochrome hF'G i
    have top : F.topPigments (F.lowerColouring G c) =
        F'.topPigments (F'.lowerColouring G' c') := by
      rw [← h₁, F.topPigments_lowerColouring G' d, h₂, ← F'.topPigments_lowerColouring G' c']
    rw [eulerChar_monochrome_stack] at ha ha' hb hb'
    rw [eulerChar_monochrome_stack, eulerChar_monochrome_stack, eulerChar_monochrome_stack,
      eulerChar_monochrome_stack]
    rw [h₁, h₂] at hb ⊢
    rw [h₁', h₂'] at hb' ⊢
    rw [← top] at ha' hb' ⊢
    exact ⟨(a + a' + b + b') / 2, by omega⟩
  have hcirc : ∀ p : Fin N × Fin N, Even ((c.positiveCircleCount p.1 p.2 : ℤ) +
      c'.positiveCircleCount p.1 p.2 + d.positiveCircleCount p.1 p.2 +
      d'.positiveCircleCount p.1 p.2) := fun p => by
    exact_mod_cast even_positiveCircleCount_exchange hFG hFG' hF'G hF'G' h₁ h₂ h₁' h₂' p.1 p.2
  have hsum : ∀ {ι : Type} (s : Finset ι) (a b a' b' : ι → ℤ),
      (∀ x, Even (a x + b x + a' x + b' x)) →
        Even (∑ x ∈ s, a x + ∑ x ∈ s, b x + ∑ x ∈ s, a' x + ∑ x ∈ s, b' x) := by
    intro ι s a b a' b' hh
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.even_sum _ fun x _ => hh x
  refine (congrArg Even ?_).mpr ((hsum Finset.univ _ _ _ _ hpair).add
    (hsum (Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2) _ _ _ _ hcirc))
  abel

include hFG hFG' hF'G hF'G' h₁ h₂ h₁' h₂' in
/-- **Exchange.**  The weights of two coloured stacks multiply to those of the exchanged two. -/
theorem colourWeight_exchange :
    c.colourWeight * c'.colourWeight = d.colourWeight * d'.colourWeight := by
  have hne : ((-1 : FractionRing (MvPolynomial (Fin N) ℤ))) ≠ 0 := neg_ne_zero.2 one_ne_zero
  unfold Colouring.colourWeight
  rw [div_mul_div_comm, div_mul_div_comm, ← zpow_add₀ hne, ← zpow_add₀ hne]
  have hs : (-1 : FractionRing (MvPolynomial (Fin N) ℤ)) ^ (c.sign + c'.sign) =
      (-1) ^ (d.sign + d'.sign) := by
    obtain ⟨m, hm⟩ := even_sign_exchange hFG hFG' hF'G hF'G' h₁ h₂ h₁' h₂'
    rw [show c.sign + c'.sign = -(d.sign + d'.sign) + (m + m) by omega, zpow_add₀ hne,
      zpow_neg, ← inv_zpow, inv_neg_one, Even.neg_one_zpow ⟨m, rfl⟩, mul_one]
  rw [hs]
  congr 1
  unfold Colouring.denominator
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hx := algebraMap_X_sub_X_ne_zero (Finset.mem_filter.1 hp).2.ne
  rw [← zpow_add₀ hx, ← zpow_add₀ hx]
  congr 1
  obtain ⟨a, ha⟩ := c.even_eulerChar_bichrome hFG p.1 p.2
  obtain ⟨a', ha'⟩ := c'.even_eulerChar_bichrome hF'G' p.1 p.2
  obtain ⟨b, hb⟩ := d.even_eulerChar_bichrome hFG' p.1 p.2
  obtain ⟨b', hb'⟩ := d'.even_eulerChar_bichrome hF'G p.1 p.2
  have top : F.topPigments (F.lowerColouring G c) =
      F'.topPigments (F'.lowerColouring G' c') := by
    rw [← h₁, F.topPigments_lowerColouring G' d, h₂, ← F'.topPigments_lowerColouring G' c']
  rw [eulerChar_bichrome_stack] at ha ha' hb hb'
  rw [eulerChar_bichrome_stack, eulerChar_bichrome_stack, eulerChar_bichrome_stack,
    eulerChar_bichrome_stack]
  rw [h₁, h₂] at hb ⊢
  rw [h₁', h₂'] at hb' ⊢
  rw [← top] at ha' hb' ⊢
  omega

end Exchange

end SlabFoam

namespace FoamBetween

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb} {N : ℕ} (F : FoamBetween Γ₀ Γ₁) (G : FoamBetween Γ₁ Γ₂)
  (c : Colouring N (F.stack G).toFoam) (i j : Fin N)

/-- Circle sides and their senses in the lower foam of a stack of foams between webs. -/
theorem circleSide_lowerSide (u : Fin F.numTriangles × Fin 3) :
    (c.IsCircleSide i j (F.lowerSide G u) ↔ (F.lowerColouring G c).IsCircleSide i j u) ∧
      (c.IsPositiveSide i j (F.lowerSide G u) ↔
        (F.lowerColouring G c).IsPositiveSide i j u) :=
  SlabFoam.circleSide_lowerSide F.toSlab G.toSlab c i j u

/-- Circle sides and their senses in the upper foam of a stack of foams between webs. -/
theorem circleSide_upperSide (u : Fin G.numTriangles × Fin 3) :
    (c.IsCircleSide i j (F.upperSide G u) ↔ (F.upperColouring G c).IsCircleSide i j u) ∧
      (c.IsPositiveSide i j (F.upperSide G u) ↔
        (F.upperColouring G c).IsPositiveSide i j u) :=
  SlabFoam.circleSide_upperSide F.toSlab G.toSlab c i j u

end FoamBetween

end GlFoam
