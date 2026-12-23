/-
A change of the box of a cap passes the relations of the cap.
-/
import Canon.FoamCategories.Webster.Proofs.CapHomogeneous
import Canon.FoamCategories.Webster.Proofs.CapModules
import Canon.Lemmas.KhovanovStudies.WebsterCupWord.Congruence

/-!
# Changing the box of a cap

A diagram `a` of the box, placed below the maximum of the cap at every place, is an element of
`T^λ ⊗ T^{λ⁺}`. Multiplying by it from the right commutes with the dots and crossings outside the
cap, since these diagrams are apart, and inserts `a` above the diagrams in the box. So it takes
the relations of one box into the left ideal of those of another box as soon as it does so on
what is killed in the boxes.

## Main definitions

* `KhovanovStudies.WebsterCupWord.placed`: a diagram of the box below a maximum.
* `KhovanovStudies.WebsterCupWord.changeElt`: a diagram of the box below the maxima at all places.

## Main results

* `KhovanovStudies.WebsterCupWord.capTensor_mul_changeElt`: multiplying by it below a cap.
* `KhovanovStudies.WebsterCupWord.mul_changeElt_mem`: it takes relations to relations.
-/

noncomputable section

universe u v

open scoped TensorProduct

namespace KhovanovStudies.WebsterCupWord

open FoamCat.Webster KLR KLR.CupCap QuantumGroup FloerLinks.Webster
open KLR.StendhalTriple
open KLRAlgebra (lo hi)
open FloerLinks.Webster.Stendhal (frame insertBox mul_hom_eq idem_frame swap_insertBox_left
  swap_insertBox_right)

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {w : List I} {l : ℕ}
  {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {ν : Multiset I} {μ g : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν) (hg : Finsupp.toMultiset g = capContent C w lamPlus j)
  (hQ : IsParameterPolynomials C Q)

variable (C Q w lamPlus j) in
/-- The sum of the arrangements between the red ends, as a diagram of the box. -/
def middle : StendhalAlgebra Q (capPair lamPlus j) (capContent C w lamPlus j) :=
  ∑ᶠ s : {s : StendhalTriple (capPair lamPlus j) (capContent C w lamPlus j) //
      (s.kappa 0 : ℕ) = 0 ∧ (s.kappa 1 : ℕ) = Multiset.card (capContent C w lamPlus j)},
    StendhalAlgebra.idem Q _ s.1

variable (C Q w) in
/-- A diagram of the box placed below the maximum at `x`. -/
def placed (x : CapPlace lamPlus j ν) :
    StendhalAlgebra Q (capPair lamPlus j) (capContent C w lamPlus j) →ₗ[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j) where
  toFun a := toBelow C Q w lamPlus j hν hg hQ ((frame lamPlus g (isGap_pos_add hν x)).hom hQ.toOther
    (StendhalAlgebra.toOther hQ _ hg a))
  map_add' a b := by simp only [map_add]
  map_smul' c a := by simp only [map_smul, RingHom.id_apply]

/-- Products in the box are products below the maximum. -/
theorem placed_mul (x : CapPlace lamPlus j ν)
    (a b : StendhalAlgebra Q (capPair lamPlus j) (capContent C w lamPlus j)) :
    placed C Q w hν hg hQ x (a * b) =
      placed C Q w hν hg hQ x a * placed C Q w hν hg hQ x b := by
  simp only [placed, LinearMap.coe_mk, AddHom.coe_mk, map_mul]

/-- The arrangements between the red ends are those below the maximum. -/
theorem placed_middle (x : CapPlace lamPlus j ν) :
    placed C Q w hν hg hQ x (middle C Q w lamPlus j) = capIdem C Q w x := by
  classical
  rw [middle, capIdem, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  show toBelow C Q w lamPlus j hν hg hQ _ = _
  rw [StendhalAlgebra.toOther_idem, Canon.Stendhal.Placement.hom_e]
  exact toBelow_idem hν hg hQ x s.1

/-- A diagram between the middle arrangements is between them below the maximum. -/
theorem capIdem_mul_placed {a : StendhalAlgebra Q (capPair lamPlus j) (capContent C w lamPlus j)}
    (h : middle C Q w lamPlus j * a = a) (x : CapPlace lamPlus j ν) :
    capIdem C Q w x * placed C Q w hν hg hQ x a = placed C Q w hν hg hQ x a := by
  rw [← placed_middle hν hg hQ x, ← placed_mul, h]

/-- A diagram from the middle arrangements starts at them below the maximum. -/
theorem placed_mul_capIdem {a : StendhalAlgebra Q (capPair lamPlus j) (capContent C w lamPlus j)}
    (h : a * middle C Q w lamPlus j = a) (x : CapPlace lamPlus j ν) :
    placed C Q w hν hg hQ x a * capIdem C Q w x = placed C Q w hν hg hQ x a := by
  rw [← placed_middle hν hg hQ x, ← placed_mul, h]

/-- Dots away from the box commute with what is placed in it. -/
theorem dotPos_mul_placed (x : CapPlace lamPlus j ν) (p : ℕ)
    (a : StendhalAlgebra Q (capPair lamPlus j) (capContent C w lamPlus j)) :
    dotPos Q lamPlus (boxShiftPos (x.pos + j) (Multiset.card (capContent C w lamPlus j)) p) *
        placed C Q w hν hg hQ x a =
      placed C Q w hν hg hQ x a *
        dotPos Q lamPlus (boxShiftPos (x.pos + j)
          (Multiset.card (capContent C w lamPlus j)) p) := by
  rw [card_capContent_eq_size hg]
  set p' := boxShiftPos (x.pos + j) (Canon.KLR.size g) p with hp'
  have hout : p' < x.pos + j ∨ x.pos + j + (Canon.KLR.size g + 2) ≤ p' := by
    simp only [hp', boxShiftPos]; split_ifs <;> omega
  have e : dotPos Q lamPlus p' = toBelow C Q w lamPlus j hν hg hQ
      (Canon.StendhalAlgebra.x hQ.toOther lamPlus (μ + g) p') := by
    rw [toBelow_apply, StendhalAlgebra.ofOther_x]; rfl
  rw [e]
  show toBelow C Q w lamPlus j hν hg hQ _ * toBelow C Q w lamPlus j hν hg hQ _ =
    toBelow C Q w lamPlus j hν hg hQ _ * toBelow C Q w lamPlus j hν hg hQ _
  rw [← map_mul, ← map_mul]
  refine congrArg _ (mul_hom_eq (π := frame lamPlus g (isGap_pos_add hν x))
    (π' := frame lamPlus g (isGap_pos_add hν x)) (fun z => ?_) (fun b _ => ?_) (fun b hb => ?_) _)
  · rw [idem_frame, Canon.StendhalAlgebra.x_mul_e]
  · exact Canon.StendhalAlgebra.x_mul_x hQ.toOther lamPlus p' _
  · show _ * Canon.StendhalAlgebra.tau hQ.toOther lamPlus (μ + g) (x.pos + j + b) =
      Canon.StendhalAlgebra.tau hQ.toOther lamPlus (μ + g) (x.pos + j + b) * _
    exact (Canon.StendhalAlgebra.tau_mul_x hQ.toOther lamPlus (a := x.pos + j + b) (b := p')
      (by omega) (by omega)).symm

/-- Crossings away from the box carry what is placed in it along. -/
theorem crossPos_mul_placed {x y : CapPlace lamPlus j ν} {p : ℕ}
    (hy : y.triple.toTriple hν = (x.triple.toTriple hν).swap p) (hpos : y.pos = x.pos)
    (hp : p + 1 ≠ x.pos + j)
    (a : StendhalAlgebra Q (capPair lamPlus j) (capContent C w lamPlus j)) :
    crossPos Q lamPlus (boxShiftPos (x.pos + j) (Multiset.card (capContent C w lamPlus j)) p) *
        placed C Q w hν hg hQ x a =
      placed C Q w hν hg hQ y a *
        crossPos Q lamPlus (boxShiftPos (x.pos + j)
          (Multiset.card (capContent C w lamPlus j)) p) := by
  rw [card_capContent_eq_size hg]
  set p' := boxShiftPos (x.pos + j) (Canon.KLR.size g) p with hp'
  have hout : p' + 1 < x.pos + j ∨ x.pos + j + (Canon.KLR.size g + 2) ≤ p' := by
    simp only [hp', boxShiftPos]; split_ifs <;> omega
  have e : crossPos Q lamPlus p' = toBelow C Q w lamPlus j hν hg hQ
      (Canon.StendhalAlgebra.tau hQ.toOther lamPlus (μ + g) p') := by
    rw [toBelow_apply, StendhalAlgebra.ofOther_tau]; rfl
  rw [e]
  show toBelow C Q w lamPlus j hν hg hQ _ * toBelow C Q w lamPlus j hν hg hQ _ =
    toBelow C Q w lamPlus j hν hg hQ _ * toBelow C Q w lamPlus j hν hg hQ _
  rw [← map_mul, ← map_mul]
  refine congrArg _ (mul_hom_eq (π := frame lamPlus g (isGap_pos_add hν x))
    (π' := frame lamPlus g (isGap_pos_add hν y)) (fun z => ?_) (fun b hb => ?_) (fun b hb => ?_) _)
  · rw [idem_frame, idem_frame, Canon.StendhalAlgebra.tau_mul_e]
    refine congrArg (Canon.StendhalAlgebra.e hQ.toOther lamPlus · * _) ?_
    have hle : x.pos + j ≤ Canon.KLR.size μ + l := (isGap_pos_add hν x).1
    rw [hy, hpos, hp', boxShiftPos]
    split_ifs with h
    · exact swap_insertBox_left _ z (by omega) hle
    · exact swap_insertBox_right _ z (by omega)
  · show Canon.StendhalAlgebra.tau hQ.toOther lamPlus (μ + g) p' *
        Canon.StendhalAlgebra.x hQ.toOther lamPlus (μ + g) (x.pos + j + b) =
      Canon.StendhalAlgebra.x hQ.toOther lamPlus (μ + g) (y.pos + j + b) * _
    rw [hpos]
    exact Canon.StendhalAlgebra.tau_mul_x hQ.toOther lamPlus (a := p') (b := x.pos + j + b)
      (by omega) (by omega)
  · show Canon.StendhalAlgebra.tau hQ.toOther lamPlus (μ + g) p' *
        Canon.StendhalAlgebra.tau hQ.toOther lamPlus (μ + g) (x.pos + j + b) =
      Canon.StendhalAlgebra.tau hQ.toOther lamPlus (μ + g) (y.pos + j + b) * _
    rw [hpos]
    rcases hout with h | h
    · exact Canon.StendhalAlgebra.tau_mul_tau hQ.toOther lamPlus (a := p') (b := x.pos + j + b)
        (by omega)
    · exact (Canon.StendhalAlgebra.tau_mul_tau hQ.toOther lamPlus (a := x.pos + j + b) (b := p')
        (by omega)).symm

variable (C Q w lamPlus j ν) in
/-- A diagram of the box placed below the maxima at all places of the generator. -/
def changeElt (a : StendhalAlgebra Q (capPair lamPlus j) (capContent C w lamPlus j)) :
    TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j) :=
  ∑ᶠ x : CapPlace lamPlus j ν, capTensor C Q w 1 x (placed C Q w hν hg hQ x a)

/-- **Below a cap, multiplying by the change puts the diagram above.** -/
theorem capTensor_mul_changeElt
    {a : StendhalAlgebra Q (capPair lamPlus j) (capContent C w lamPlus j)}
    (ha : a * middle C Q w lamPlus j = a) (b : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν)
    (x : CapPlace lamPlus j ν)
    (z : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :
    capTensor C Q w b x z * changeElt C Q w lamPlus j ν hν hg hQ a =
      capTensor C Q w b x (placed C Q w hν hg hQ x a * z) := by
  classical
  let _ : Fintype (CapPlace lamPlus j ν) := by unfold CapPlace; infer_instance
  rw [changeElt, finsum_eq_sum_of_fintype]
  refine (Finset.mul_sum _ _ _).trans ?_
  refine (Finset.sum_eq_single x (fun y _ hy => ?_) (by simp)).trans ?_
  · refine (tmul_mul_tmul_eq _ _ _ _).trans ?_
    rw [one_mul, ← TensorProductAlgebra.flip_mul, mul_assoc b]
    rcases eq_or_ne x.triple y.triple with h | h
    swap
    · rw [TensorProductAlgebra.idem_mul_idem_of_ne Q _ h, mul_zero, TensorProduct.zero_tmul]
    rw [show capIdem C Q w y * placed C Q w hν hg hQ y a * (capIdem C Q w x * z) = 0 by
        rw [← placed_mul_capIdem hν hg hQ ha y, mul_assoc, mul_assoc _ (capIdem C Q w y),
          ← mul_assoc (capIdem C Q w y) (capIdem C Q w x),
          capIdem_mul_capIdem_of_ne h.symm hy, zero_mul, mul_zero, mul_zero],
      map_zero, TensorProduct.tmul_zero]
  · refine (tmul_mul_tmul_eq _ _ _ _).trans ?_
    rw [one_mul, ← TensorProductAlgebra.flip_mul, mul_assoc b,
      TensorProductAlgebra.idem_mul_idem, mul_assoc (capIdem C Q w x),
      ← mul_assoc (placed C Q w hν hg hQ x a) (capIdem C Q w x),
      placed_mul_capIdem hν hg hQ ha x]
    rfl

section Relations

variable [Fintype I] [DecidableEq I] [Fact (IsParameterPolynomials C Q)] {D : ℕ}
  {a : StendhalAlgebra Q (capPair lamPlus j) (capContent C w lamPlus j)}
  (hl : middle C Q w lamPlus j * a = a) (hr : a * middle C Q w lamPlus j = a)
  {e e' : TensorProductAlgebra Q (capPair lamPlus j) (capContent C w lamPlus j)}

variable (lamPlus j) in
/-- The set of relations for an idempotent of the box. -/
abbrev boxRelationSet (D : ℕ)
    (e : TensorProductAlgebra Q (capPair lamPlus j) (capContent C w lamPlus j)) (ν : Multiset I) :
    Set (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) :=
  relationSet C Q D lamPlus j ⟨capContent C w lamPlus j, e⟩ ν

include hν hg hQ hl hr in
omit [Fintype I] [Fact (IsParameterPolynomials C Q)] in
/-- **The change takes the relations of one box into the left ideal of those of the other.** -/
theorem mul_changeElt_mem
    (hK : ∀ z, z ∈ killedBy C Q D (lamPlus j.castSucc) (lamPlus j.succ) _ e →
      z * TensorProductAlgebra.flip Q (capPair lamPlus j) (TensorProductAlgebra.mk Q _ a) ∈
        killedBy C Q D (lamPlus j.castSucc) (lamPlus j.succ) _ e')
    {z : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
      TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)}
    (hz : z ∈ boxRelationSet lamPlus j D e ν) :
    z * changeElt C Q w lamPlus j ν hν hg hQ a ∈
      Submodule.span (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
        TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
        (boxRelationSet lamPlus j D e' ν) := by
  classical
  obtain ⟨av, hav⟩ := StendhalAlgebra.mk_surjective Q (capPair lamPlus j) a
  have hins : ∀ (b : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν) (x : CapPlace lamPlus j ν)
      (v : FreeAlgebra k (StendhalAlgebra.Gen (capPair lamPlus j) (capContent C w lamPlus j))) z,
      capTensor C Q w b x (insertDiagram x (av * v) * z) =
        capTensor C Q w b x (placed C Q w hν hg hQ x a * (insertDiagram x v * z)) := by
    intro b x v z
    obtain ⟨h1, h2⟩ := insertDiagram_mul_toBelow_unit hν hg hQ x v
    rw [capTensor_insertDiagram_mul hν hg hQ, map_mul, hav, map_mul, map_mul, map_mul, ← h1]
    show _ = capTensor C Q w b x (placed C Q w hν hg hQ x a * _)
    rw [h2.eq, ← mul_assoc (toBelow C Q w lamPlus j hν hg hQ _) (toBelow C Q w lamPlus j hν hg hQ
      _), ← map_mul, show ∀ r, (frame lamPlus g (isGap_pos_add hν x)).hom hQ.toOther r *
        (frame lamPlus g (isGap_pos_add hν x)).unit hQ.toOther =
          (frame lamPlus g (isGap_pos_add hν x)).hom hQ.toOther r from fun r => by
      rw [← Canon.Stendhal.Placement.hom_one, ← map_mul, mul_one], mul_assoc]
    rfl
  -- below a cap only the product with the middle arrangements is seen
  have hcut : ∀ (y : CapPlace lamPlus j ν) {z z'},
      capIdem C Q w y * z = capIdem C Q w y * z' →
        capTensor C Q w 1 y z = capTensor C Q w 1 y z' := fun y _ _ h => by
    rw [capTensor, capTensor, h]
  have hmove : ∀ (c : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν) (x y : CapPlace lamPlus j ν)
      (Z X : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)),
      (capTensor C Q w c x 1 - capTensor C Q w 1 y (Z * capIdem C Q w x) ∈
        boxRelationSet lamPlus j D e' ν) →
      capIdem C Q w y * (Z * capIdem C Q w x) = capIdem C Q w y * (X * capIdem C Q w x) →
      X * placed C Q w hν hg hQ x a = placed C Q w hν hg hQ y a * X →
      (capTensor C Q w c x 1 - capTensor C Q w 1 y (Z * capIdem C Q w x)) *
          changeElt C Q w lamPlus j ν hν hg hQ a ∈
        Submodule.span (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν ⊗[k]
          TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j))
          (boxRelationSet lamPlus j D e' ν) := by
    intro c x y Z X hrel hZX hcomm
    have h := Submodule.smul_mem _ ((1 : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν) ⊗ₜ[k]
      TensorProductAlgebra.flip Q lamPlus (placed C Q w hν hg hQ x a))
      (Submodule.subset_span hrel)
    have e₁ : capTensor C Q w 1 y (Z * capIdem C Q w x * placed C Q w hν hg hQ x a) =
        capTensor C Q w 1 y (placed C Q w hν hg hQ y a * (Z * capIdem C Q w x)) := by
      refine hcut y ?_
      calc capIdem C Q w y * (Z * capIdem C Q w x * placed C Q w hν hg hQ x a)
          = capIdem C Q w y * (X * capIdem C Q w x) * placed C Q w hν hg hQ x a := by
            rw [← mul_assoc, hZX]
        _ = capIdem C Q w y * (placed C Q w hν hg hQ y a * X) := by
            rw [mul_assoc, mul_assoc X, capIdem_mul_placed hν hg hQ hl, hcomm]
        _ = placed C Q w hν hg hQ y a * X := by
            rw [← mul_assoc, capIdem_mul_placed hν hg hQ hl]
        _ = placed C Q w hν hg hQ y a * (X * capIdem C Q w x) := by
            rw [← mul_assoc, ← hcomm, mul_assoc, placed_mul_capIdem hν hg hQ hr]
        _ = placed C Q w hν hg hQ y a * (capIdem C Q w y * (Z * capIdem C Q w x)) := by
            rw [hZX, ← mul_assoc _ (capIdem C Q w y), placed_mul_capIdem hν hg hQ hr]
        _ = capIdem C Q w y * (placed C Q w hν hg hQ y a * (Z * capIdem C Q w x)) := by
            rw [← mul_assoc (placed C Q w hν hg hQ y a), placed_mul_capIdem hν hg hQ hr,
              ← mul_assoc (capIdem C Q w y), capIdem_mul_placed hν hg hQ hl]
    rw [smul_eq_mul, mul_sub, one_tmul_mul_capTensor, one_tmul_mul_capTensor, one_mul, e₁] at h
    rwa [sub_mul, capTensor_mul_changeElt hν hg hQ hr, capTensor_mul_changeElt hν hg hQ hr,
      mul_one]
  rcases hz with (((((((rfl | ⟨x, v, hv, rfl⟩) | ⟨x, b, rfl⟩) | ⟨x, y, b, h, hy, hpos, hb, rfl⟩) |
      ⟨x, y, m, h, hpos, rfl⟩) | ⟨x, y, m, h, hpos, rfl⟩) | ⟨x, y, b, v, hy, hp, rfl⟩) |
      ⟨x, y, b, v, hy, hp, rfl⟩)
  · let _ : Fintype (CapPlace lamPlus j ν) := by unfold CapPlace; infer_instance
    show (1 - ∑ᶠ x, capTensor C Q w 1 x 1) * _ ∈ _
    rw [sub_mul, one_mul, finsum_eq_sum_of_fintype, Finset.sum_mul]
    simp only [capTensor_mul_changeElt hν hg hQ hr, mul_one]
    rw [changeElt, finsum_eq_sum_of_fintype, sub_self]
    exact zero_mem _
  · show capTensor C Q w 1 x (insertDiagram x v) * _ ∈ _
    rw [capTensor_mul_changeElt hν hg hQ hr]
    have h := hins 1 x v 1
    rw [mul_one, mul_one] at h
    rw [← h]
    refine Submodule.subset_span
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, av * v, ?_, rfl⟩)))))))
    rw [map_mul, map_mul, hav, TensorProductAlgebra.flip_mul]
    exact hK _ hv
  · show (capTensor C Q w _ x 1 - capTensor C Q w 1 x (dotAt Q lamPlus
      (outerPlace x (capContent C w lamPlus j) b) * capIdem C Q w x)) * _ ∈ _
    exact hmove _ x x _ _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, b, rfl⟩))))))
      (congrArg _ (dotAt_outerPlace_mul_capIdem x b)) (dotPos_mul_placed hν hg hQ x _ a)
  · show (capTensor C Q w _ x 1 - capTensor C Q w 1 y (crossAt Q lamPlus
      (outerPlace x (capContent C w lamPlus j) b) * capIdem C Q w x)) * _ ∈ _
    have hp : blackPos x.triple.kappa (lo b) + 1 ≠ x.pos + j := fun e => by
      have hne : (b : ℕ) + 1 ≠ x.pos := hb
      have h1 := (blackPos_lt_gap_iff x (lo b)).1 (by omega)
      have h2 := mt (blackPos_lt_gap_iff x (hi b)).2 (by rw [h.blackPos_hi]; omega)
      simp only [KLRAlgebra.lo_val, KLRAlgebra.hi_val] at h1 h2
      omega
    exact hmove _ x y _ _
      (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, y, b, h, hy, hpos, hb, rfl⟩)))))
      (congrArg _ (crossAt_outerPlace_mul_capIdem x h hb))
      (crossPos_mul_placed hν hg hQ (by rw [hy, toTriple_swap hν h]) hpos hp a)
  · show (capTensor C Q w _ x 1 - capTensor C Q w 1 y
      (redAt Q lamPlus (gapSkip j m) * capIdem C Q w x)) * _ ∈ _
    exact hmove _ x y _ _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, y, m, h, hpos, rfl⟩))))
      (capIdem_mul_redAt_mul_capIdem h hpos).1
      (crossPos_mul_placed hν hg hQ (toTriple_step hν h) hpos (redPos_add_one_ne h hpos) a)
  · show (capTensor C Q w _ y 1 - capTensor C Q w 1 x
      (redAt Q lamPlus (gapSkip j m) * capIdem C Q w y)) * _ ∈ _
    refine hmove _ y x _ _ (Or.inl (Or.inl (Or.inr ⟨x, y, m, h, hpos, rfl⟩)))
      (capIdem_mul_redAt_mul_capIdem h hpos).2 ?_
    have := crossPos_mul_placed hν hg hQ (toTriple_step' hν h) hpos.symm
      (hpos ▸ redPos_add_one_ne h hpos) a
    rwa [hpos] at this
  · show (capTensor C Q w 1 x (insertDiagram x v * _) -
      _ • capTensor C Q w 1 y (insertDiagram y v)) * _ ∈ _
    rw [sub_mul, smul_mul_assoc, capTensor_mul_changeElt hν hg hQ hr,
      capTensor_mul_changeElt hν hg hQ hr, ← hins]
    have h' := hins 1 y v 1
    rw [mul_one, mul_one] at h'
    rw [← h']
    exact Submodule.subset_span (Or.inl (Or.inr ⟨x, y, b, av * v, hy, hp, rfl⟩))
  · show (capTensor C Q w 1 x (insertDiagram x v * _) -
      capTensor C Q w 1 y (insertDiagram y v)) * _ ∈ _
    rw [sub_mul, capTensor_mul_changeElt hν hg hQ hr,
      capTensor_mul_changeElt hν hg hQ hr, ← hins]
    have h' := hins 1 y v 1
    rw [mul_one, mul_one] at h'
    rw [← h']
    exact Submodule.subset_span (Or.inr ⟨x, y, b, av * v, hy, hp, rfl⟩)

end Relations

end KhovanovStudies.WebsterCupWord

end
