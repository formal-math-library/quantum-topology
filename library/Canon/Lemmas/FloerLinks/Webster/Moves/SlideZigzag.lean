/-
Slides and zigzags from statements about the bimodules of cups, caps and crossings.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.ArcLabels
import Canon.Lemmas.FloerLinks.Webster.Moves.BraidingProductIso
import Canon.Lemmas.FloerLinks.Webster.Moves.CastBlocks
import Canon.Lemmas.FloerLinks.Webster.Moves.CrossingBraid
import Canon.Lemmas.FloerLinks.Webster.Moves.ShiftPast
import Canon.Lemmas.FloerLinks.Webster.ShiftCompose
import Canon.Lemmas.FoamCategories.Webster.ZeroObjects

/-!
# Slides and zigzags from the bimodules

Two crossings compose to the functor of the product of their transpositions.  A slide over a cup
or a cap then follows when the higher `Tor` of the bimodules of the arc and of that permutation
vanish and their tensor product is the bimodule of the moved arc.  A zigzag follows when the
derived tensor products with the bimodules of a cup and a neighbouring cap compose to the shift
opposite to that of the cup.

## Main definitions

* `FloerLinks.Webster.IsSlidingCup`, `FloerLinks.Webster.IsSlidingCap`: the statements about
  bimodules behind the slides.
* `FloerLinks.Webster.IsStraightZigzag`: the statement behind the zigzag.
* `FloerLinks.Webster.HasSlidingArcs`, `FloerLinks.Webster.HasStraightZigzags`: all of them
  for the arcs of the moves.

## Main results

* `FloerLinks.Webster.functorsAgree_slideCup`, `FloerLinks.Webster.functorsAgree_slideCap`:
  the slides over cups, and over a cap from its right.
* `FloerLinks.Webster.functorsAgree_zigzag`: the zigzag at the left end of a row with its cup
  left of the cap, for arcs of either orientation.
-/

universe u v

open CategoryTheory Limits

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup KLR.WStendhalDiagram

variable {I : Type u} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)] (w : List I) (D : ℕ)
  [NeZero D] {l : ℕ}

/-- The bimodules behind a slide over a cup: behind the cup at `j` of `λ` the permutation `τ` has
no higher `Tor`, and the product is the cup at `j'` of the permuted row. -/
def IsSlidingCup (lam : Fin (l + 2) → I → ℕ) (j j' : Fin (l + 1))
    (τ : Equiv.Perm (Fin (l + 2))) : Prop :=
  ∀ (e : lam ∘ gapSkip j = (lam ∘ ⇑τ⁻¹) ∘ gapSkip j')
    (hμ : lam j.castSucc = (lam ∘ ⇑τ⁻¹) j'.castSucc) (ν : Multiset I),
    IsTorAcyclic (TensorProductAlgebra Q lam (ν + capContent C w lam j))
        (cupBimodule C Q D w lam j ν).carrier
        (braidingGradedBimodule C D Q lam τ (ν + capContent C w lam j)).carrier ∧
      Nonempty (prodBimodule (cupBimodule C Q D w lam j ν)
          (braidingGradedBimodule C D Q lam τ (ν + capContent C w lam j)) ≅
        castBimodule e.symm rfl rfl (congrArg (fun μ => ν + content C w μ) hμ.symm)
          (cupBimodule C Q D w (lam ∘ ⇑τ⁻¹) j' ν))

/-- The bimodules behind a slide over a cap: the permutation `τ` has no higher `Tor` with the cap
at `j'` of the permuted row, and the product is the cap at `j` of `λ`. -/
def IsSlidingCap (lam : Fin (l + 2) → I → ℕ) (j j' : Fin (l + 1))
    (τ : Equiv.Perm (Fin (l + 2))) : Prop :=
  ∀ (e : lam ∘ gapSkip j = (lam ∘ ⇑τ⁻¹) ∘ gapSkip j')
    (hμ : lam j.castSucc = (lam ∘ ⇑τ⁻¹) j'.castSucc) (ν : Multiset I),
    let H := castBimodule rfl (congrArg (fun μ => ν + content C w μ) hμ.symm) e.symm rfl
      (capBimodule C Q D w (lam ∘ ⇑τ⁻¹) j' ν)
    IsTorAcyclic (TensorProductAlgebra Q (lam ∘ ⇑τ⁻¹) (ν + capContent C w lam j))
        (braidingGradedBimodule C D Q lam τ (ν + capContent C w lam j)).carrier H.carrier ∧
      Nonempty (prodBimodule (braidingGradedBimodule C D Q lam τ (ν + capContent C w lam j)) H ≅
        capBimodule C Q D w lam j ν)

/-- The statement behind a zigzag: derived tensoring with the cup at `j` and then with the cap at
`j'` is the shift opposite to that of the cup. -/
def IsStraightZigzag (lam : Fin (l + 2) → I → ℕ) (j j' : Fin (l + 1)) : Prop :=
  ∀ (e : lam ∘ gapSkip j = lam ∘ gapSkip j')
    (hμ : content C w (lam j.castSucc) = content C w (lam j'.castSucc)) (ν : Multiset I)
    (KG : ScaledDerivedCategory C Q D (lam ∘ gapSkip j) ν ⥤
      ScaledDerivedCategory C Q D lam (ν + capContent C w lam j))
    (KH : ScaledDerivedCategory C Q D lam (ν + capContent C w lam j) ⥤
      ScaledDerivedCategory C Q D (lam ∘ gapSkip j) ν),
    IsDerivedTensor (cupBimodule C Q D w lam j ν) KG →
    IsDerivedTensor (castBimodule rfl (congrArg (ν + ·) hμ.symm) e.symm rfl
      (capBimodule C Q D w lam j' ν)) KH →
    Nonempty (KG ⋙ KH ≅ shift C Q D (lam ∘ gapSkip j) ν
      (-(D * twoRho C w (lam j.castSucc) : ℤ)) (twoRhoCheck C w (lam j.castSucc)))

/-- Cups slide past a neighbouring strand on either side, and caps past one on their right; caps
then slide past one on their left by zigzags. -/
def HasSlidingArcs : Prop :=
  ∀ {l : ℕ} (lam : Fin (l + 2) → I → ℕ) (j j' : Fin (l + 1)) (i₁ i₂ : Fin (l + 2 - 1)),
    ((i₁ : ℕ) = j + 1 ∧ (i₂ : ℕ) = j ∧ (j' : ℕ) = j + 1 ∨
      (i₁ : ℕ) + 1 = j ∧ (i₂ : ℕ) = j ∧ (j' : ℕ) + 1 = j) →
    lam j.succ = dualWeight C w (lam j.castSucc) →
    IsSlidingCup C Q w D lam j j' (crossingPerm i₂ * crossingPerm i₁) ∧
      ((j' : ℕ) = j + 1 → IsSlidingCap C Q w D lam j j' (crossingPerm i₂ * crossingPerm i₁))

/-- The zigzags at the left end of a row with the cup left of the cap are straight. -/
def HasStraightZigzags : Prop :=
  ∀ {l : ℕ} (lam : Fin (l + 2) → I → ℕ) (j j' : Fin (l + 1)),
    (j : ℕ) = 0 → (j' : ℕ) = 1 → lam j.succ = dualWeight C w (lam j.castSucc) →
    lam j'.succ = dualWeight C w (lam j'.castSucc) → IsStraightZigzag C Q w D lam j j'

variable {C Q w D}

section Blocks

variable {lam : Fin (l + 2) → I → ℕ} {j j' : Fin (l + 1)} {τ : Equiv.Perm (Fin (l + 2))}

/-- **Slide over a cup, as functors.** -/
theorem nonempty_iso_cup_braiding
    (hres : ∀ {m : ℕ} (ls : Fin m → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν)
    (hS : IsSlidingCup C Q w D lam j j' τ) (e : lam ∘ gapSkip j = (lam ∘ ⇑τ⁻¹) ∘ gapSkip j')
    (hμ : lam j.castSucc = (lam ∘ ⇑τ⁻¹) j'.castSucc)
    {Φ : Cat C Q D (lam ∘ gapSkip j) ⥤ Cat C Q D lam} (hΦ : IsCup C D Q w lam j Φ)
    {Ψ : Cat C Q D lam ⥤ Cat C Q D (lam ∘ ⇑τ⁻¹)} (hΨ : IsBraidingFunctor C D Q lam τ Ψ)
    {Φ' : Cat C Q D ((lam ∘ ⇑τ⁻¹) ∘ gapSkip j') ⥤ Cat C Q D (lam ∘ ⇑τ⁻¹)}
    (hΦ' : IsCup C D Q w (lam ∘ ⇑τ⁻¹) j' Φ') :
    Nonempty (Φ ⋙ Ψ ≅ castFunctor (C := C) (Q := Q) (D := D) e ⋙ Φ') := by
  have hg : capContent C w (lam ∘ ⇑τ⁻¹) j' = capContent C w lam j :=
    congrArg (content C w) hμ.symm
  refine nonempty_iso_of_glue (fun ν => ν + capContent C w lam j) (fun ν => ?_)
    (fun μ hμ' X => ?_) fun μ hμ' X => ?_
  · obtain ⟨Kc, hKc, ⟨ec⟩⟩ := hΦ.1 ν
    obtain ⟨Kb, hKb, ⟨eb⟩⟩ := hΨ (ν + capContent C w lam j)
    obtain ⟨Kc', hKc', ⟨ec'⟩⟩ := hΦ'.1 ν
    obtain ⟨hTor, ⟨ep⟩⟩ := hS e hμ ν
    obtain ⟨K₁, hK₁, ⟨e₁⟩⟩ := isDerivedTensor_castBimodule e.symm rfl rfl
      (congrArg (fun μ => ν + content C w μ) hμ.symm) hKc'
    obtain ⟨c⟩ := nonempty_derivedTensor_comp_iso (hres _ _) (hres _ _) hTor ep hKc hKb hK₁
    obtain ⟨σ⟩ := nonempty_shift_comp_derivedTensor_iso (hres _ _) hKb
      (D * KLR.CupCap.twoRho C w (lam j.castSucc)) (-(twoRhoCheck C w (lam j.castSucc) : ℤ))
    let cast' := castBlock C Q D (rfl : lam ∘ ⇑τ⁻¹ = lam ∘ ⇑τ⁻¹) (congrArg (ν + ·) hg)
    let S := shift C Q D (lam ∘ ⇑τ⁻¹) (ν + capContent C w lam j)
      (D * KLR.CupCap.twoRho C w (lam j.castSucc)) (-(twoRhoCheck C w (lam j.castSucc) : ℤ))
    let S' := shift C Q D (lam ∘ ⇑τ⁻¹) (ν + capContent C w (lam ∘ ⇑τ⁻¹) j')
      (D * KLR.CupCap.twoRho C w ((lam ∘ ⇑τ⁻¹) j'.castSucc))
      (-(twoRhoCheck C w ((lam ∘ ⇑τ⁻¹) j'.castSucc) : ℤ))
    have hS' : S' ⋙ cast' ≅ cast' ⋙ S :=
      shiftCastIso rfl _ _ _ ≪≫ eqToIso (congrArg (cast' ⋙ ·) (by simp only [S, hμ]))
    have hK₁' : K₁ ≅ castBlock C Q D e rfl ⋙ Kc' ⋙ cast' :=
      K₁.leftUnitor.symm ≪≫ Functor.isoWhiskerRight
          (castBlockReflIso (e.trans e.symm) rfl).symm K₁ ≪≫
        Functor.isoWhiskerRight (castBlockComp e rfl e.symm rfl).symm K₁ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e₁
    have hl : (Φ ⋙ Ψ) ⋙ Pi.eval _ (ν + capContent C w lam j) ≅
        Pi.eval _ ν ⋙ K₁ ⋙ S :=
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Φ eb ≪≫
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight ec Kb ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft Kc σ ≪≫ (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight c _)
    have hr : (castFunctor (C := C) (Q := Q) (D := D) e ⋙ Φ') ⋙
        Pi.eval _ (ν + capContent C w lam j) ≅
        Pi.eval _ ν ⋙ (castBlock C Q D e rfl ⋙ Kc' ⋙ cast') ⋙ S :=
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
        (Functor.isoWhiskerLeft Φ' (evalEqIso (congrArg (ν + ·) hg)).symm ≪≫
          (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight ec' cast' ≪≫
          Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
            (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Kc' hS' ≪≫
              (Functor.associator _ _ _).symm)) ≪≫
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (evalCastIso e ν) _ ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (Functor.associator _ _ _).symm
    exact ⟨hl ≪≫ Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight hK₁' S) ≪≫ hr.symm⟩
  · obtain ⟨Kb, hKb, ⟨eb⟩⟩ := hΨ μ
    exact (isZero_of_isDerivedTensor hKb (hΦ.2 μ (forall_add_capContent_ne.1 hμ') X)).of_iso
      (eb.app (Φ.obj X))
  · exact hΦ'.2 μ (hg ▸ forall_add_capContent_ne.1 hμ') _

/-- **Slide over a cap, as functors.** -/
theorem nonempty_iso_braiding_cap
    (hres : ∀ {m : ℕ} (ls : Fin m → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν)
    (hS : IsSlidingCap C Q w D lam j j' τ) (e : lam ∘ gapSkip j = (lam ∘ ⇑τ⁻¹) ∘ gapSkip j')
    (hμ : lam j.castSucc = (lam ∘ ⇑τ⁻¹) j'.castSucc)
    {Ψ : Cat C Q D lam ⥤ Cat C Q D (lam ∘ ⇑τ⁻¹)} (hΨ : IsBraidingFunctor C D Q lam τ Ψ)
    {Φ' : Cat C Q D (lam ∘ ⇑τ⁻¹) ⥤ Cat C Q D ((lam ∘ ⇑τ⁻¹) ∘ gapSkip j')}
    (hΦ' : IsCap C D Q w (lam ∘ ⇑τ⁻¹) j' Φ')
    {Φ : Cat C Q D lam ⥤ Cat C Q D (lam ∘ gapSkip j)} (hΦ : IsCap C D Q w lam j Φ) :
    Nonempty (Ψ ⋙ Φ' ⋙ castFunctor (C := C) (Q := Q) (D := D) e.symm ≅ Φ) := by
  have hg : capContent C w (lam ∘ ⇑τ⁻¹) j' = capContent C w lam j :=
    congrArg (content C w) hμ.symm
  refine ⟨NatIso.pi' fun ν => Nonempty.some ?_⟩
  obtain ⟨Kb, hKb, ⟨eb⟩⟩ := hΨ (ν + capContent C w lam j)
  obtain ⟨Kh, hKh, ⟨eh⟩⟩ := hΦ' ν
  obtain ⟨Kh₀, hKh₀, ⟨eh₀⟩⟩ := hΦ ν
  obtain ⟨hTor, ⟨ep⟩⟩ := hS e hμ ν
  obtain ⟨K₁, hK₁, ⟨e₁⟩⟩ := isDerivedTensor_castBimodule rfl
    (congrArg (fun μ => ν + content C w μ) hμ.symm) e.symm rfl hKh
  obtain ⟨c⟩ := nonempty_derivedTensor_comp_iso (hres _ _) (hres _ _) hTor ep hKb hK₁ hKh₀
  exact ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Ψ
      (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Φ' (evalCastIso e.symm ν) ≪≫
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight eh _ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e₁.symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (evalEqIso (congrArg (ν + ·) hg)) K₁) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight eb K₁ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ c ≪≫ eh₀.symm⟩

omit [Fintype I] [NeZero D] in
/-- **Zigzag, as functors.** -/
theorem nonempty_iso_zigzag
    (hres : ∀ {m : ℕ} (ls : Fin m → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν)
    (hZ : IsStraightZigzag C Q w D lam j j') (e : lam ∘ gapSkip j = lam ∘ gapSkip j')
    (hμ : content C w (lam j.castSucc) = content C w (lam j'.castSucc))
    {Φ : Cat C Q D (lam ∘ gapSkip j) ⥤ Cat C Q D lam} (hΦ : IsCup C D Q w lam j Φ)
    {Ψ : Cat C Q D lam ⥤ Cat C Q D (lam ∘ gapSkip j')} (hΨ : IsCap C D Q w lam j' Ψ) :
    Nonempty (Φ ⋙ Ψ ⋙ castFunctor (C := C) (Q := Q) (D := D) e.symm ≅ 𝟭 _) := by
  refine ⟨NatIso.pi' fun ν => Nonempty.some ?_⟩
  obtain ⟨Kc, hKc, ⟨ec⟩⟩ := hΦ.1 ν
  obtain ⟨Kh, hKh, ⟨eh⟩⟩ := hΨ ν
  obtain ⟨K₁, hK₁, ⟨e₁⟩⟩ := isDerivedTensor_castBimodule rfl (congrArg (ν + ·) hμ.symm) e.symm rfl
    hKh
  obtain ⟨z⟩ := hZ e hμ ν Kc K₁ hKc hK₁
  obtain ⟨σ⟩ := nonempty_shift_comp_derivedTensor_iso (hres _ _) hK₁
    (D * KLR.CupCap.twoRho C w (lam j.castSucc)) (-(twoRhoCheck C w (lam j.castSucc) : ℤ))
  have hA : shift C Q D (lam ∘ gapSkip j) ν (D * KLR.CupCap.twoRho C w (lam j.castSucc))
        (-(twoRhoCheck C w (lam j.castSucc) : ℤ)) =
      shift C Q D (lam ∘ gapSkip j) ν (- -(D * KLR.CupCap.twoRho C w (lam j.castSucc) : ℤ))
        (-(twoRhoCheck C w (lam j.castSucc) : ℤ)) := by
    rw [neg_neg]
  exact ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Φ
      (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Ψ (evalCastIso e.symm ν) ≪≫
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight eh _ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e₁.symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (evalEqIso (congrArg (ν + ·) hμ.symm)) K₁) ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight ec K₁ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft Kc σ ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight z _ ≪≫ eqToIso (congrArg (_ ⋙ ·) hA) ≪≫
      derivedShiftAdd C Q D _ _ _ _ _ _ ≪≫ eqToIso (by rw [add_neg_cancel, add_neg_cancel]) ≪≫
      derivedShiftZero C Q D _ _) ≪≫
    Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm⟩

end Blocks

section Fields

variable {n : ℕ}

omit [Fintype I] [DecidableEq I] in
/-- The left end of a slid arc. -/
theorem slid_left {r : Fin (n + 2) → (I → ℕ) × Bool} {j j' : Fin (n + 1)}
    {i₁ i₂ : Fin (n + 2 - 1)}
    (h : (i₁ : ℕ) = j + 1 ∧ (i₂ : ℕ) = j ∧ (j' : ℕ) = j + 1 ∨
      (i₁ : ℕ) + 1 = j ∧ (i₂ : ℕ) = j ∧ (j' : ℕ) + 1 = j) :
    r j.castSucc = ((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) j'.castSucc := by
  simp only [Function.comp_apply, Equiv.swap_inv, Equiv.swap_apply_def, Fin.ext_iff,
    KLRAlgebra.lo_val, KLRAlgebra.hi_val, Fin.val_castSucc]
  congr 1
  split_ifs <;> simp [Fin.ext_iff, KLRAlgebra.lo_val, KLRAlgebra.hi_val] at * <;> omega

variable (hres : ∀ {m : ℕ} (ls : Fin m → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν)
  (hw : C.IsLongestWord w) (r : Fin (n + 2) → (I → ℕ) × Bool) (j j' : Fin (n + 1))

include hres hw

/-- A slide over a cup, from either side. -/
theorem functorsAgree_slideCup (hprod : HasReducedProducts k Q) (hS : HasSlidingArcs C Q w D)
    (i₁ i₂ : Fin (n + 2 - 1))
    (hij : (i₁ : ℕ) = j + 1 ∧ (i₂ : ℕ) = j ∧ (j' : ℕ) = j + 1 ∨
      (i₁ : ℕ) + 1 = j ∧ (i₂ : ℕ) = j ∧ (j' : ℕ) + 1 = j) (h h') :
    FunctorsAgree C Q w D (.cup r j h (.positive r i₁ (.positive _ i₂ (.nil _))))
      (.cup ((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) j' h' (.nil _)) := by
  intro hr hs Φ Φ' hΦ hΦ'
  obtain ⟨Φ₁, Φ₂, h₁, h₂, ⟨e⟩⟩ := splitsFirst hΦ
  obtain ⟨Φ₃, Φ₄, h₃, h₄, ⟨e'⟩⟩ := splitsFirst hΦ'
  obtain ⟨e''⟩ := splitsFirst h₄
  obtain ⟨Ψ, hΨ, ⟨eΨ⟩⟩ := isBraidingFunctor_of_two_crossings hprod hres r i₁ i₂
    (inversions_crossingPerm_mul_adjacent (by omega)) h₂
  obtain ⟨c⟩ := nonempty_iso_cup_braiding hres
    (hS (labels C w r) j j' i₁ i₂ hij (labels_arc hw h)).1 (congrArg (labels C w) hr)
    (congrArg (fun x => if x.2 then x.1 else dualWeight C w x.1) (slid_left hij)) h₁ hΨ h₃
  exact ⟨Functor.rightUnitor _ ≪≫ e ≪≫ Functor.isoWhiskerLeft Φ₁ eΨ ≪≫ c ≪≫
    Functor.isoWhiskerLeft _ (Φ₃.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft Φ₃ e''.symm ≪≫
      e'.symm)⟩

/-- A slide over a cap from its right. -/
theorem functorsAgree_slideCap (hprod : HasReducedProducts k Q) (hS : HasSlidingArcs C Q w D)
    (i₁ i₂ : Fin (n + 2 - 1)) (hi₁ : (i₁ : ℕ) = j + 1) (hi₂ : (i₂ : ℕ) = j)
    (hj : (j' : ℕ) = j + 1) (h h') :
    FunctorsAgree C Q w D
      (.positive r i₁ (.positive _ i₂
        (.cap ((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) j' h' (.nil _))))
      (.cap r j h (.nil _)) := by
  intro hr hs Φ Φ' hΦ hΦ'
  obtain ⟨Φ₁, Φ₂, h₁, h₂, ⟨e⟩⟩ := splitsFirst hΦ
  obtain ⟨Φ₃, Φ₄, h₃, h₄, ⟨e₂⟩⟩ := splitsFirst h₂
  obtain ⟨Φ₅, Φ₆, h₅, h₆, ⟨e₄⟩⟩ := splitsFirst h₄
  obtain ⟨e₆⟩ := splitsFirst h₆
  obtain ⟨Φ₇, Φ₈, h₇, h₈, ⟨e'⟩⟩ := splitsFirst hΦ'
  obtain ⟨e₈⟩ := splitsFirst h₈
  obtain ⟨c⟩ := nonempty_iso_braiding_cap hres
    ((hS (labels C w r) j j' i₁ i₂ (.inl ⟨hi₁, hi₂, hj⟩) (labels_arc hw h)).2 hj)
    (congrArg (labels C w) hs).symm
    (congrArg (fun x => if x.2 then x.1 else dualWeight C w x.1)
      (slid_left (.inl ⟨hi₁, hi₂, hj⟩)))
    (IsBraidingFunctor.comp (inversions_crossingPerm_mul_adjacent (by omega)) hprod
      (fun ν => hres _ ν)
      (fun ν => hres _ ν) (isBraidingFunctor_of_isPositiveCrossing h₁)
      (isBraidingFunctor_of_isPositiveCrossing h₃)) h₅ h₇
  exact ⟨Functor.isoWhiskerRight (e ≪≫ Functor.isoWhiskerLeft Φ₁ (e₂ ≪≫
      Functor.isoWhiskerLeft Φ₃ (e₄ ≪≫ Functor.isoWhiskerLeft Φ₅ e₆ ≪≫ Φ₅.rightUnitor)) ≪≫
      (Functor.associator _ _ _).symm) _ ≪≫
    Functor.associator _ _ _ ≪≫ c ≪≫ Φ₇.rightUnitor.symm ≪≫
      Functor.isoWhiskerLeft Φ₇ e₈.symm ≪≫ e'.symm ≪≫ (Functor.leftUnitor _).symm⟩

/-- The zigzag at the left end of a row with the cup left of the cap. -/
theorem functorsAgree_zigzag (hZ : HasStraightZigzags C Q w D)
    (hj : (j : ℕ) = 0) (hj' : (j' : ℕ) = 1) (h h') :
    FunctorsAgree C Q w D (.cup r j h (.cap r j' h' (.nil _))) (.nil (r ∘ gapSkip j)) := by
  intro hr hs Φ Φ' hΦ hΦ'
  obtain ⟨Φ₁, Φ₂, h₁, h₂, ⟨e⟩⟩ := splitsFirst hΦ
  obtain ⟨Φ₃, Φ₄, h₃, h₄, ⟨e₂⟩⟩ := splitsFirst h₂
  obtain ⟨e₄⟩ := splitsFirst h₄
  obtain ⟨e'⟩ := splitsFirst hΦ'
  have hμ : content C w (labels C w r j.castSucc) = content C w (labels C w r j'.castSucc) := by
    rw [show j'.castSucc = j.succ from Fin.ext (by simp; omega), labels_arc hw h,
      content_dualWeight hw]
  obtain ⟨c⟩ := nonempty_iso_zigzag hres
    (hZ (labels C w r) j j' hj hj' (labels_arc hw h) (labels_arc hw h'))
    (congrArg (labels C w) hs).symm
    hμ h₁ h₃
  exact ⟨Functor.isoWhiskerRight (e ≪≫ Functor.isoWhiskerLeft Φ₁
      (e₂ ≪≫ Functor.isoWhiskerLeft Φ₃ e₄ ≪≫ Φ₃.rightUnitor)) _ ≪≫
    Functor.associator _ _ _ ≪≫ c ≪≫ e'.symm ≪≫ (Functor.leftUnitor _).symm⟩

end Fields

end FloerLinks.Webster

end
