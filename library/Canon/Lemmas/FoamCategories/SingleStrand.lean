/-
Foams on a single strand of label one.
-/
import Canon.Lemmas.FoamCategories.Foam.TwoCategory
import Canon.Lemmas.FoamCategories.FoamCalculus.Decorations
import Canon.Lemmas.FoamCategories.GradedCharacter
import Canon.Lemmas.FoamCategories.SymModel.NonDegenerate

/-!
# Foams on a strand of label `1`

A single strand of label `1` neither splits nor merges, so the only web on it that is not zero is
the identity. Its foams are the polynomials in the dot, without relations, and the constant term is
a character of the category of webs.

* `FoamCat.SingleStrand.exists_facetDecor`: every foam is a decoration of the strand.
* `FoamCat.SingleStrand.character`: the constant term of a 2-morphism, as a graded character.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

noncomputable section

namespace FoamCat.SingleStrand

variable {n : ℕ}

/-- A vertex does not fit a strand of label `1`. -/
theorem apply_one (e : WebStep) : e.apply n [1] = none := by
  rcases e with p | ⟨p, a⟩
  · rcases p with _ | _ | p <;> rfl
  · rcases p with _ | _ | p
    · exact if_neg (by omega)
    · rfl
    · rfl

/-- The only word that does not lead from a strand of label `1` to the zero object is empty. -/
theorem word_eq_nil {w : List WebStep} (h : wordAct (webAct n) w (some [1]) ≠ none) : w = [] := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    rw [wordAct_cons] at h
    have hw : w = [] := ih fun e' => h (by rw [e']; rfl)
    subst hw
    exact absurd (apply_one e) h

variable {k : Type u}

section Ring

variable [CommRing k]

/-- A generating foam between empty words on a strand of label `1` is the dot. -/
theorem eq_dot {g : FoamGen} (h : g.reg = some [1]) (hd : g.dom = []) (hc : g.cod = []) :
    g = ⟨[], .dot 1 0, []⟩ := by
  obtain ⟨L, π, R⟩ := g
  rw [FoamGen.dom, List.map_eq_nil_iff] at hd
  rw [FoamGen.cod, List.map_eq_nil_iff] at hc
  cases π <;> simp only [FoamPiece.bottom, FoamPiece.top, reduceCtorEq] at hd hc
  rename_i a j
  have h' : L ++ [a] ++ R = [1] := Option.some_injective _ h
  obtain ⟨rfl, rfl⟩ : L = [] ∧ R = [] := by
    have := congrArg List.length h'
    simp only [List.length_append, List.length_singleton] at this
    exact ⟨List.length_eq_zero_iff.1 (by omega), List.length_eq_zero_iff.1 (by omega)⟩
  obtain rfl : a = 1 := by simpa using h'
  rw [Subsingleton.elim j 0]

/-- A diagram between empty words on a strand of label `1` is a power of the dot. -/
theorem prod_eq_pow {d : List (Layer WebStep FoamGen)}
    (h : IsDiag (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some [1]) [] [] d) :
    (d.map (FreeAlgebra.ι k)).prod = pieceCell k [] (.dot 1 0) [] ^ d.length := by
  induction d with
  | nil => rfl
  | cons l d ih =>
    obtain ⟨u, g, v⟩ := l
    obtain ⟨h1, h2, h3, h4⟩ := isDiag_cons_iff.1 h
    obtain ⟨h3, rfl⟩ := List.append_eq_nil_iff.1 h3.symm
    obtain ⟨rfl, hd⟩ := List.append_eq_nil_iff.1 h3
    have hc : g.cod = [] := word_eq_nil (n := n) fun e => by
      rw [h1, hd] at h2
      exact Option.some_ne_none _ (h2.trans e)
    obtain rfl := eq_dot (g := g) h1 hd hc
    rw [List.map_cons, List.prod_cons, ih h4, List.length_cons, pow_succ']
    exact congrArg (· * _) (if_neg (by simp [FoamPiece.labels])).symm

/-- Every combination of foams between empty words on a strand of label `1` is a decoration. -/
theorem exists_facetDecor {ρ : FoamCell k}
    (h : ρ ∈ cells k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some [1]) [] []) :
    ∃ P, ρ = facetDecor k [] 1 [] P := by
  induction h using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    exact ⟨MvPolynomial.monomial (Finsupp.single 0 d.length) 1, by
      rw [prod_eq_pow hd, facetDecor_one_strand_monomial, one_smul, Finsupp.single_eq_same]⟩
  | zero => exact ⟨0, by simp [facetDecor]⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := hy
    exact ⟨P + Q, (facetDecor_add ..).symm⟩
  | smul c x _ hx =>
    obtain ⟨P, rfl⟩ := hx
    refine ⟨MvPolynomial.C c * P, ?_⟩
    rw [facetDecor_one_strand_mul, ← MvPolynomial.monomial_zero', facetDecor_one_strand_monomial]
    simp

/-- The constant term of a combination of foams. -/
def constantTerm : FoamCell k →ₐ[k] k := FreeAlgebra.lift k fun _ => 0

/-- A combination of foams of a degree other than zero has no constant term. -/
theorem constantTerm_of_homogeneous {ρ : FoamCell k} {d : ℤ}
    (h : ρ ∈ PreCell.homogeneousPart k FoamGen.degree d) (hd : d ≠ 0) : constantTerm ρ = 0 := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    cases w with
    | nil => exact absurd hw.symm hd
    | cons l w => simp [constantTerm]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

/-- The only web on a strand of label `1` that is not zero. -/
theorem word_web {a b : NFoamDiagrams k n} (ha : eraseObject (FoamTwoCategory.label a) = some [1])
    {f : a ⟶ b} (hf : ¬Limits.IsZero f) : FoamTwoCategory.word f = [] :=
  word_eq_nil (n := n) fun h => hf (FoamTwoCategory.isZero_of_wordAct (by rwa [ha]))

end Ring

variable [Field k] [Infinite k] {a b : NFoamDiagrams k n}
  (ha : eraseObject (FoamTwoCategory.label a) = some [1])

section Constant

variable {f g : a ⟶ b} (hf : ¬Limits.IsZero f) (hg : ¬Limits.IsZero g)

include ha hf hg

/-- There are no relations between the foams on a strand of label `1`. -/
theorem foam_injective {ρ σ : FoamCell k} (hρ : ρ ∈ FoamTwoCategory.cellsBetween f g)
    (hσ : σ ∈ FoamTwoCategory.cellsBetween f g)
    (h : FoamTwoCategory.foam f g ρ = FoamTwoCategory.foam f g σ) : ρ = σ := by
  have hm := (FoamTwoCategory.foam_eq_foam_iff hρ hσ).1 h
  have hd := sub_mem hρ hσ
  rw [word_web ha hf, word_web ha hg, ha] at hm
  unfold FoamTwoCategory.cellsBetween at hd
  rw [word_web ha hf, word_web ha hg, ha] at hd
  obtain ⟨P, hP⟩ := exists_facetDecor hd
  have hd' : ρ - σ ∈ FoamTwoCategory.cellsBetween (𝟙 a) (𝟙 a) := by
    unfold FoamTwoCategory.cellsBetween
    rwa [FoamTwoCategory.word_id, ha]
  have h0 : FoamTwoCategory.foam (𝟙 a) (𝟙 a) (ρ - σ) = 0 := by
    rw [← FoamTwoCategory.foam_zero, FoamTwoCategory.foam_eq_foam_iff hd' (zero_mem _), sub_zero,
      FoamTwoCategory.word_id, ha]
    exact hm
  rcases eq_or_ne P 0 with rfl | hP0
  · exact sub_eq_zero.1 (hP.trans (by simp [facetDecor]))
  · refine absurd (hP ▸ h0) (NFoamDiagrams.foam_facetDecor_ne_zero hP0 (fun i hi => ?_) ha)
    exact NFoamDiagrams.le_of_mem_eraseObject ha hi

omit ha hf hg in
/-- The constant term of a 2-morphism. -/
def constant (η : f ⟶ g) : k :=
  constantTerm (FoamTwoCategory.exists_foam η).choose

/-- The constant term of a 2-morphism is that of any combination of foams for it. -/
theorem constant_foam {ρ : FoamCell k} (hρ : ρ ∈ FoamTwoCategory.cellsBetween f g) :
    constant (FoamTwoCategory.foam f g ρ) = constantTerm ρ := by
  have h := (FoamTwoCategory.exists_foam (FoamTwoCategory.foam f g ρ)).choose_spec
  exact congrArg _ (foam_injective ha hf hg hρ h.1 h.2).symm

end Constant

include ha

/-- The constant term, as a graded character with values in a `k`-algebra. -/
def character (R : Type*) [CommRing R] [Algebra k R] : GradedCharacter a b R :=
  .extend
    (fun f g hf hg => AddMonoidHom.mk' (fun η => algebraMap k R (constant η)) fun η θ => by
      obtain ⟨ρ, hρ, rfl⟩ := FoamTwoCategory.exists_foam η
      obtain ⟨σ, hσ, rfl⟩ := FoamTwoCategory.exists_foam θ
      rw [← FoamTwoCategory.foam_add hρ hσ, constant_foam ha hf hg hρ, constant_foam ha hf hg hσ,
        constant_foam ha hf hg (add_mem hρ hσ), map_add, map_add])
    (fun {f g h} hf hg hh η θ => by
      obtain ⟨ρ, hρ, rfl⟩ := FoamTwoCategory.exists_foam η
      obtain ⟨σ, hσ, rfl⟩ := FoamTwoCategory.exists_foam θ
      show algebraMap k R (constant _) = algebraMap k R (constant _) * algebraMap k R (constant _)
      rw [FoamTwoCategory.foam_comp hρ hσ, constant_foam ha hf hg hρ, constant_foam ha hg hh hσ,
        constant_foam ha hf hh (mul_mem_cells hρ hσ), map_mul, map_mul])
    (fun f hf => by
      show algebraMap k R (constant _) = 1
      rw [← FoamTwoCategory.foam_one, constant_foam ha hf hf (one_mem_cells _ _), map_one, map_one])
    fun {f g} hf hg {d η} h hd => by
      show algebraMap k R (constant _) = 0
      obtain ⟨ρ, hρ, hh, e⟩ := Hom₂.mem_degree_iff.1 h
      have e' : η = FoamTwoCategory.foam f g ρ := e.symm.trans (FoamTwoCategory.foam_eq_mk hρ).symm
      rw [e', constant_foam ha hf hg hρ, constantTerm_of_homogeneous hh hd, map_zero]

end FoamCat.SingleStrand
