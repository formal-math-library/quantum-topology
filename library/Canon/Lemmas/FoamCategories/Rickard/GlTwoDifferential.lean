/-
The cup of categorified gl_2 at the weight (1, 1) is not zero.
-/
import Canon.FoamCategories.BlockCups
import Canon.FoamCategories.CategorifiedGl
import Canon.FoamCategories.RickardComplex
import Canon.Lemmas.FoamCategories.Invariance.MirrorTranslate
import Canon.Lemmas.FoamCategories.Rickard.EmptyBlocks
import Canon.Lemmas.FoamCategories.Rickard.SlTwoModel

/-!
# The cup of categorified `gl_2` at the weight `(1, 1)`

The weights of `gl_2` with coordinate sum `2` go to the weights of `sl₂` by the difference of
their coordinates, and their bubble parameters are `1`.  Moving the regions along this map sends
relations to relations, so the cup at `(1, 1)` is not zero, as that of `sl₂` is not.

* `FoamCat.GlTwo.gen_unit_notMem`: the cup is not zero.
* `FoamCat.GlTwo.blocksCup_ne_zero`: nor is it between blocks.
* `FoamCat.GlTwo.rickardComplex_d_ne_zero`: nor is the first differential of the Rickard complex.
-/

open KacMoody CategoryTheory Bicategory PresentedBicategory

noncomputable section

namespace FoamCat.GlTwo

/-- The simple root of `gl_2`. -/
abbrev root : Fin (2 - 1) → Fin 2 → ℤ := (QuantumGroup.ReductiveDatum.gl 2).root

/-- The simple coroot of `gl_2`. -/
abbrev coroot : Fin (2 - 1) → (Fin 2 → ℤ) →+ ℤ := (QuantumGroup.ReductiveDatum.gl 2).coroot

/-- A weight of coordinate sum `2` and the difference of its coordinates. -/
def Corresponds (b : Fin 2 → ℤ) (y : ℤ) : Prop :=
  b 0 + b 1 = 2 ∧ y = b 0 - b 1

/-- The letters keep the correspondence. -/
theorem Corresponds.act {b : Fin 2 → ℤ} {y : ℤ} (h : Corresponds b y)
    (l : Letter (Fin (2 - 1))) :
    Corresponds (KacMoody.act root l b) (KacMoody.act SlTwoModel.root l y) := by
  obtain ⟨ε, i⟩ := l
  fin_cases i
  obtain ⟨h1, rfl⟩ := h
  constructor <;>
    simp [KacMoody.act, root, SlTwoModel.root, QuantumGroup.ReductiveDatum.gl] <;> omega

/-- The diagram of the cup of `gl_2` at the weight `(1, 1)` is no relation. -/
theorem gen_unit_notMem :
    gen ℚ root ![1, 1] [] (Gen.unit 0) [] ∉
      idealU root coroot (glQ ℚ 2) (glBubble ℚ 2) ![1, 1] [] [(-1, 0), (1, 0)] := by
  intro h0
  refine SlTwoModel.unit_ne_zero 1 0 ?_
  rw [U.unit_eq_cell]
  refine cell_eq_zero_iff.2 ?_
  have h1 := lift_regionGen_mem_idealU_of (α' := SlTwoModel.root) (h' := SlTwoModel.coroot)
    (c₂ := fun _ _ => (1 : ℚˣ)) (P := Corresponds) (fun l b b' hb => hb.act l)
    (fun b b' hb i => by fin_cases i; simp [coroot, QuantumGroup.ReductiveDatum.gl, hb.2])
    (fun b b' hb i => by fin_cases i; simp [glBubble, Finset.sum_filter, Fin.sum_univ_two, hb.1])
    (a' := (0 : ℤ)) ⟨show (1 : ℤ) + 1 = 2 from rfl, show (0 : ℤ) = 1 - 1 from rfl⟩ h0
  have hQ : glQ ℚ 2 = SlTwoModel.zeroQ := by
    funext i j
    fin_cases i; fin_cases j
    simp [glQ]
  rw [lift_regionGen_unit] at h1
  exact (congrArg (fun Q => gen ℚ SlTwoModel.root (0 : ℤ) [] (Gen.unit 0) [] ∈
    idealU SlTwoModel.root SlTwoModel.coroot Q (fun _ _ => (1 : ℚˣ)) 0 []
      [(-1, 0), (1, 0)]) hQ).mp h1

/-- The cup between empty blocks and blocks of one strand of `gl_2` at the weight `(1, 1)` is not
zero. -/
theorem blocksCup_ne_zero
    (hl : ((-1 : ℤˣ) : ℤ) * coroot 0 ![1, 1] = ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) :
    blocksCup ℚ root coroot (glQ ℚ 2) (glBubble ℚ 2) (-1) 0 ![1, 1] 0 0 hl ≠ 0 := by
  intro h0
  refine gen_unit_notMem ?_
  have h2 := cell_eq_zero_iff.1 h0
  simpa [idealU, seqIdem, twoBlock, plainWord, blockIdem_of_le_one, cupDiagram, cupGen,
    cupScale, divHom, U.obj, U.word] using h2

/-- The first differential of the Rickard complex of `gl_2` at the weight `(1, 1)` is not
zero. -/
theorem rickardComplex_d_ne_zero :
    letI := U.grading ℚ root coroot (glQ ℚ 2) (glBubble ℚ 2) (QuantumGroup.glCartan 2)
      (fun i j => (QuantumGroup.ReductiveDatum.gl 2).coroot_root i j) (fun i => by simp [glQ])
      (glQ_isWeightedHomogeneous ℚ)
    (rickardComplex ℚ root coroot (glQ ℚ 2) (glBubble ℚ 2) (QuantumGroup.glCartan 2)
      (fun i j => (QuantumGroup.ReductiveDatum.gl 2).coroot_root i j) (fun i => by simp [glQ])
      (glQ_isWeightedHomogeneous ℚ) 0 ![1, 1]).d (Int.ofNat 0) (Int.ofNat 1) ≠ 0 := by
  intro h0
  refine blocksCup_ne_zero (by simp [coroot, QuantumGroup.ReductiveDatum.gl]) ?_
  let _ := U.grading ℚ root coroot (glQ ℚ 2) (glBubble ℚ 2) (QuantumGroup.glCartan 2)
    (fun i j => (QuantumGroup.ReductiveDatum.gl 2).coroot_root i j) (fun i => by simp [glQ])
    (glQ_isWeightedHomogeneous ℚ)
  rw [show (rickardComplex ℚ root coroot (glQ ℚ 2) (glBubble ℚ 2) (QuantumGroup.glCartan 2)
      (fun i j => (QuantumGroup.ReductiveDatum.gl 2).coroot_root i j) (fun i => by simp [glQ])
      (glQ_isWeightedHomogeneous ℚ) 0 ![1, 1]).d (Int.ofNat 0) (Int.ofNat 1) =
    rickardDiff ℚ root coroot (glQ ℚ 2) (glBubble ℚ 2) (QuantumGroup.glCartan 2)
      (fun i j => (QuantumGroup.ReductiveDatum.gl 2).coroot_root i j) (fun i => by simp [glQ])
      (glQ_isWeightedHomogeneous ℚ) 0 ![1, 1] (Int.ofNat 0)
      from CochainComplex.of_d _ _ (Int.ofNat 0)] at h0
  exact congrArg (fun g => (g.f PUnit.unit PUnit.unit).1) h0

end FoamCat.GlTwo

end
