/-
State spaces of webs for two pigments, where the variables are zero.
-/
import Canon.Lemmas.FloerLinks.ClassCyclic.Resolution
import Canon.Lemmas.FloerLinks.Window.OutsideLinear
import Canon.Lemmas.FoamCategories.KhRTwo.Circles
import Canon.Lemmas.FoamCategories.KhRTwo.Newton
import Canon.Lemmas.FoamCategories.KhRTwo.SquareZero

/-!
# State spaces for two pigments

The colour vectors of a web for two pigments form a lattice which one vector generates over the
polynomials in the variables of its segments.  So every vector has a Newton expansion in the
circles of the web.  At zero the state space therefore has the products of different circles as a
basis, and a dot multiplies by its circle, up to a sign.

## Main definitions

* `FoamCat.KhRTwo.pigmentSign`: the sign of a segment in a colouring.
* `FoamCat.KhRTwo.IsExpansion`: the Newton expansions of colour vectors.

## Main results

* `FoamCat.KhRTwo.exists_reduction`: the state space at zero.
-/

open GlFoam GlFoam.FoamBetween LinkPoly.FoamEvaluation FloerLinks.ClassCyclic MvPolynomial

noncomputable section

namespace FoamCat.KhRTwo

variable {Γ : PlaneWeb} {C : Type*} [DecidableEq C]
  {c : {e : Fin Γ.numEdges // Γ.thickness e = 1} → C} {γ₀ : Fin Γ.numEdges → Finset (Fin 2)}

/-- The difference of the two variables. -/
def varStep : MvPolynomial (Fin 2) ℤ := X 1 - X 0

/-- The variables are different. -/
theorem varStep_ne_zero : varStep ≠ 0 := by
  rw [varStep, sub_ne_zero]
  exact fun h => by simpa using X_injective h

/-- The pigment of a segment of thickness one. -/
def pigment (γ₀ : Fin Γ.numEdges → Finset (Fin 2)) (e : Fin Γ.numEdges) : Fin 2 :=
  if 0 ∈ γ₀ e then 0 else 1

/-- The sign of a segment: positive for the first pigment. -/
def pigmentSign (γ₀ : Fin Γ.numEdges → Finset (Fin 2)) (e : Fin Γ.numEdges) : ℤ :=
  if 0 ∈ γ₀ e then 1 else -1

/-- The variable of an exchanged segment. -/
theorem sum_exchange (hγ₀ : Γ.IsColouring γ₀) (e : {e : Fin Γ.numEdges // Γ.thickness e = 1})
    (T : Finset C) : ∑ i ∈ exchange c γ₀ T e, (X i : MvPolynomial (Fin 2) ℤ) =
      X (pigment γ₀ e) + pigmentSign γ₀ e • if c e ∈ T then varStep else 0 := by
  have main : ∀ s : Finset (Fin 2), s.card = 1 → s = {0} ∨ s = {1} := by decide
  have h₁ : ({0}ᶜ : Finset (Fin 2)) = {1} := by decide
  have h₂ : ({1}ᶜ : Finset (Fin 2)) = {0} := by decide
  unfold exchange pigment pigmentSign varStep
  rw [dif_pos e.2]
  rcases main _ ((hγ₀.1 e).trans e.2) with h | h <;> rw [h] <;> split_ifs <;> simp_all

/-- The Newton expansion times the variable of a segment. -/
def dotExpansion (γ₀ : Fin Γ.numEdges → Finset (Fin 2))
    (c : {e : Fin Γ.numEdges // Γ.thickness e = 1} → C)
    (e : {e : Fin Γ.numEdges // Γ.thickness e = 1})
    (p : Finset C → MvPolynomial (Fin 2) ℤ) : Finset C → MvPolynomial (Fin 2) ℤ :=
  (X (pigment γ₀ e) : MvPolynomial (Fin 2) ℤ) • p +
    (pigmentSign γ₀ e : MvPolynomial (Fin 2) ℤ) • newtonMul varStep (c e) p

/-- **The variable of a segment multiplies expansions.** -/
theorem newton_dotExpansion (hγ₀ : Γ.IsColouring γ₀)
    (e : {e : Fin Γ.numEdges // Γ.thickness e = 1}) (p : Finset C → MvPolynomial (Fin 2) ℤ)
    (T : Finset C) : newton varStep (dotExpansion γ₀ c e p) T =
      (∑ i ∈ exchange c γ₀ T e, X i) * newton varStep p T := by
  rw [dotExpansion, newton_add, newton_smul, newton_smul, newton_newtonMul, sum_exchange hγ₀,
    zsmul_eq_mul]
  split_ifs <;> ring

/-- The exchanged colourings are the class of the first. -/
theorem exchange_mem_classOf (hc : IsCircleMap c) (hγ₀ : Γ.IsColouring γ₀) (T : Finset C) :
    exchange c γ₀ T ∈ classOf (Γ := Γ) 0 1 γ₀ :=
  ⟨hc.isColouring_exchange hγ₀ T, fun _ x h₀ h₁ => by
    exfalso
    revert x
    decide⟩

/-- **The algebra of the coordinates multiplies expansions.** -/
theorem exists_newton_of_mem_classAlgebra (hc : IsCircleMap c) (hγ₀ : Γ.IsColouring γ₀)
    {f : classOf (Γ := Γ) 0 1 γ₀ → RatFunInt 2}
    (hf : f ∈ classAlgebra ⊥ 0 1 (classOf (Γ := Γ) 0 1 γ₀))
    (p : Finset C → MvPolynomial (Fin 2) ℤ) :
    ∃ q, ∀ T, f ⟨exchange c γ₀ T, exchange_mem_classOf hc hγ₀ T⟩ *
      algebraMap _ (RatFunInt 2) (newton varStep p T) =
        algebraMap _ (RatFunInt 2) (newton varStep q T) := by
  induction hf using Algebra.adjoin_induction generalizing p with
  | mem f hf =>
    obtain ⟨e, rfl⟩ := hf
    by_cases he : Γ.thickness e = 1
    · refine ⟨dotExpansion γ₀ c ⟨e, he⟩ p + (-X 1 : MvPolynomial (Fin 2) ℤ) • p, fun T => ?_⟩
      have h : swapCoordinate 0 1 (classOf (Γ := Γ) 0 1 γ₀) e
          ⟨exchange c γ₀ T, exchange_mem_classOf hc hγ₀ T⟩ =
          algebraMap (MvPolynomial (Fin 2) ℤ) (RatFunInt 2)
            (∑ i ∈ exchange c γ₀ T e, X i - X 1) := by
        have main : ∀ s : Finset (Fin 2), s.card = 1 → s = {0} ∨ s = {1} := by decide
        have h1 : (exchange c γ₀ T e).card = 1 := ((hc.isColouring_exchange hγ₀ T).1 e).trans he
        unfold swapCoordinate diagonal
        rcases main _ h1 with h | h <;> simp [h]
      rw [h, ← map_mul, newton_add, newton_dotExpansion hγ₀, newton_smul, sub_eq_add_neg, add_mul]
    · refine ⟨(if 0 ∈ γ₀ e then X 0 - X 1 else 0 : MvPolynomial (Fin 2) ℤ) • p, fun T => ?_⟩
      rw [newton_smul, map_mul]
      congr 1
      unfold swapCoordinate diagonal exchange
      simp only [dif_neg he]
      split_ifs <;> simp
  | algebraMap a =>
    obtain ⟨a, b, rfl⟩ := a
    exact ⟨b • p, fun T => by rw [newton_smul, map_mul]; rfl⟩
  | add f g _ _ hf hg =>
    obtain ⟨q, hq⟩ := hf p
    obtain ⟨q', hq'⟩ := hg p
    exact ⟨q + q', fun T => by rw [Pi.add_apply, add_mul, hq, hq', newton_add, map_add]⟩
  | mul f g _ _ hf hg =>
    obtain ⟨q, hq⟩ := hg p
    obtain ⟨q', hq'⟩ := hf q
    exact ⟨q', fun T => by rw [Pi.mul_apply, mul_assoc, hq, hq']⟩

/-- The vector is the product of `ω` and the Newton expansion with quotients `p`. -/
def IsExpansion (c : {e : Fin Γ.numEdges // Γ.thickness e = 1} → C)
    (γ₀ : Fin Γ.numEdges → Finset (Fin 2)) (ω v : ColourFunction 2 Γ)
    (p : Finset C → MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ T, v (exchange c γ₀ T) =
    ω (exchange c γ₀ T) * algebraMap _ (RatFunInt 2) (newton varStep p T)

namespace IsExpansion

variable {ω v w : ColourFunction 2 Γ} {p q : Finset C → MvPolynomial (Fin 2) ℤ}

/-- Expansions add. -/
theorem add (hv : IsExpansion c γ₀ ω v p) (hw : IsExpansion c γ₀ ω w q) :
    IsExpansion c γ₀ ω (v + w) (p + q) := fun T => by
  rw [Pi.add_apply, hv, hw, newton_add, map_add, mul_add]

/-- Expansions add up. -/
theorem sum {ι : Type*} (s : Finset ι) {v : ι → ColourFunction 2 Γ}
    {p : ι → Finset C → MvPolynomial (Fin 2) ℤ} (h : ∀ i, IsExpansion c γ₀ ω (v i) (p i)) :
    IsExpansion c γ₀ ω (∑ i ∈ s, v i) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction with
  | empty => exact fun T => by simp [newton]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact (h i).add ih

/-- Polynomials multiply expansions. -/
theorem smul (a : MvPolynomial (Fin 2) ℤ) (hv : IsExpansion c γ₀ ω v p) :
    IsExpansion c γ₀ ω (algebraMap _ (RatFunInt 2) a • v) (a • p) := fun T => by
  rw [Pi.smul_apply, hv, newton_smul, map_mul, smul_eq_mul, mul_left_comm]

/-- A dot acts on expansions. -/
theorem dot (hγ₀ : Γ.IsColouring γ₀) (e : {e : Fin Γ.numEdges // Γ.thickness e = 1})
    (hv : IsExpansion c γ₀ ω v p) :
    IsExpansion c γ₀ ω (Matrix.vecMul v (FloerLinks.Window.dotDiagonal 2 e.1))
      (dotExpansion γ₀ c e p) := fun T => by
  rw [FloerLinks.Window.dotDiagonal, Matrix.vecMul_diagonal, hv, newton_dotExpansion hγ₀,
    map_mul]
  ring

/-- The expansion is unique. -/
theorem unique (hc : IsCircleMap c) (hγ₀ : Γ.IsColouring γ₀)
    (hω : ∀ γ ∈ classOf (Γ := Γ) 0 1 γ₀, ω γ ≠ 0) (hv : IsExpansion c γ₀ ω v p)
    (hv' : IsExpansion c γ₀ ω v q) : p = q :=
  newton_injective _ varStep_ne_zero <| funext fun T =>
    IsFractionRing.injective (MvPolynomial (Fin 2) ℤ) (RatFunInt 2) <|
      mul_left_cancel₀ (hω _ (exchange_mem_classOf hc hγ₀ T)) ((hv T).symm.trans (hv' T))

end IsExpansion

/-- **Every vector of the lattice has an expansion.** -/
theorem exists_isExpansion (hc : IsCircleMap c) (hγ₀ : Γ.IsColouring γ₀)
    {ω v : ColourFunction 2 Γ} (hω : ∀ γ ∈ classOf (Γ := Γ) 0 1 γ₀, ω γ ≠ 0)
    (hv : (fun γ : classOf (Γ := Γ) 0 1 γ₀ => v γ / ω γ) ∈
      classAlgebra ⊥ 0 1 (classOf (Γ := Γ) 0 1 γ₀)) :
    ∃ p, IsExpansion c γ₀ ω v p := by
  obtain ⟨p, hp⟩ := exists_newton_of_mem_classAlgebra hc hγ₀ hv (Pi.single ∅ 1)
  refine ⟨p, fun T => ?_⟩
  have h := hp T
  rw [newton_single_empty, map_one, mul_one] at h
  rw [← h, mul_div_cancel₀ _ (hω _ (exchange_mem_classOf hc hγ₀ T))]

/-- The product of `ω` and the coordinates of some circles lies in the lattice. -/
theorem exists_mem_isExpansion_single (hc : IsCircleMap c) (hγ₀ : Γ.IsColouring γ₀)
    {ω : ColourFunction 2 Γ} (hω : ω ∈ colourSpan ⊥ Γ) (S : Finset C) :
    ∃ v ∈ colourSpan ⊥ Γ, IsExpansion c γ₀ ω v (Pi.single S 1) := by
  induction S using Finset.induction with
  | empty => exact ⟨ω, hω, fun T => by rw [newton_single_empty, map_one, mul_one]⟩
  | insert a S ha ih =>
    obtain ⟨v, hv, hvS⟩ := ih
    obtain ⟨e, rfl⟩ := hc.surjective a
    refine ⟨pigmentSign γ₀ e • Matrix.vecMul v _, zsmul_mem
      ((carriesSpan_diagonal_sub e.1 (X (pigment γ₀ e))).vecMul_mem hv) _, fun T => ?_⟩
    have hs : pigmentSign γ₀ e * pigmentSign γ₀ e = 1 := by
      unfold pigmentSign; split_ifs <;> rfl
    rw [Pi.smul_apply, Matrix.vecMul_diagonal, hvS, ← newtonMul_single varStep ha,
      newton_newtonMul, sum_exchange hγ₀, add_sub_cancel_left, map_zsmul, mul_smul_comm, smul_smul,
      hs, one_smul, mul_assoc, ← map_mul]
    split_ifs <;> ring_nf

/-- **Every expansion is one of a vector of the lattice.** -/
theorem exists_mem_isExpansion [Fintype C] (hc : IsCircleMap c) (hγ₀ : Γ.IsColouring γ₀)
    {ω : ColourFunction 2 Γ} (hω : ω ∈ colourSpan ⊥ Γ) (p : Finset C → MvPolynomial (Fin 2) ℤ) :
    ∃ v ∈ colourSpan ⊥ Γ, IsExpansion c γ₀ ω v p := by
  rw [pi_eq_sum_univ' p]
  refine Finset.sum_induction _ (fun p => ∃ v ∈ colourSpan ⊥ Γ, IsExpansion c γ₀ ω v p)
    (fun p q ⟨v, hv, hp⟩ ⟨w, hw, hq⟩ => ⟨v + w, add_mem hv hw, hp.add hq⟩)
    ⟨0, zero_mem _, fun T => by simp [newton]⟩ fun S _ => ?_
  obtain ⟨v, hv, hp⟩ := exists_mem_isExpansion_single hc hγ₀ hω S
  exact ⟨_, Submodule.smul_mem _ (⟨algebraMap _ _ (p S), (⊥ : FunctionRing 2).algebraMap_mem _⟩ :
    (⊥ : FunctionRing 2)) hv, hp.smul (p S)⟩

/-- Vectors of the lattice over all polynomials pair with foams to polynomials. -/
theorem exists_algebraMap_eq_dotProduct {N : ℕ} {x : ColourFunction N Γ}
    (hx : x ∈ colourSpan ⊥ Γ) (G : FoamBetween Γ PlaneWeb.empty) :
    ∃ a : MvPolynomial (Fin N) ℤ, algebraMap _ (RatFunInt N) a = x ⬝ᵥ colourCovector N G := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨F, rfl⟩ := hx
    exact ⟨_, algebraMap_polynomialValue_int F G⟩
  | zero => exact ⟨0, by rw [map_zero, zero_dotProduct]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb, add_dotProduct]⟩
  | smul b x _ hx =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨_, b, rfl⟩ := b
    exact ⟨b * a, by rw [map_mul, ha, Subalgebra.smul_def, smul_dotProduct, smul_eq_mul]; rfl⟩

/-- **A vector whose pairings lie in an ideal is a combination with coefficients in the ideal.** -/
theorem mem_smul_colourLattice {N : ℕ} (h : HasIntegralSplitting N Γ) (I : Ideal (SymPoly N ℤ))
    {x : ColourFunction N Γ} (hoff : ∀ γ, ¬ Γ.IsColouring γ → x γ = 0)
    (hint : ∀ G : FoamBetween Γ PlaneWeb.empty,
      ∃ r ∈ I, algebraMap (SymPoly N ℤ) (RatFunInt N) r = x ⬝ᵥ colourCovector N G) :
    x ∈ I • colourLattice N Γ := by
  classical
  obtain ⟨n, d, C, X, hC, hX, hCX⟩ := h
  choose r hrI hr using fun a => (Submodule.mem_map.1 (dotProduct_mem_of_mem_columnPart hoff
    (Submodule.map (Algebra.linearMap (SymPoly N ℤ) (RatFunInt N)) I)
    (fun G => Submodule.mem_map.2 (hint G)) (hC a)))
  choose z hz hzX using fun a => exists_mem_colourLattice_of_mem_rowPart (hX a)
  suffices e : x = ∑ a, r a • z a from
    e ▸ Submodule.sum_mem _ fun a _ => Submodule.smul_mem_smul (hrI a) (hz a)
  funext γ
  rw [Finset.sum_apply]
  by_cases hγ : Γ.IsColouring γ
  · let g : {γ // γ ∈ Γ.colourings N} := ⟨γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩⟩
    refine Eq.trans (b := Matrix.vecMul (fun γ : {γ // γ ∈ Γ.colourings N} => x γ.1) (C * X) g)
      (by rw [hCX, Matrix.vecMul_one]) ?_
    rw [← Matrix.vecMul_vecMul]
    show ∑ a, Matrix.vecMul (fun γ : {γ // γ ∈ Γ.colourings N} => x γ.1) C a * X a g = _
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Pi.smul_apply, Algebra.smul_def]
    exact congrArg₂ (· * ·) (hr a).symm (congrFun (hzX a) g).symm
  · rw [hoff γ hγ]
    exact (Finset.sum_eq_zero fun a _ => by
      rw [Pi.smul_apply, eq_zero_of_mem_colourLattice (hz a) hγ, smul_zero]).symm

/-- Vectors of the lattice with one expansion are equal. -/
theorem IsExpansion.eq_of_mem [Fintype C] (hc : IsCircleMap c) (hγ₀ : Γ.IsColouring γ₀)
    {ω v w : ColourFunction 2 Γ} {p : Finset C → MvPolynomial (Fin 2) ℤ}
    (hv : v ∈ colourSpan ⊥ Γ) (hw : w ∈ colourSpan ⊥ Γ) (hvp : IsExpansion c γ₀ ω v p)
    (hwp : IsExpansion c γ₀ ω w p) : v = w := by
  funext γ
  by_cases hγ : Γ.IsColouring γ
  · obtain ⟨T, rfl⟩ := hc.exists_exchange hγ₀ hγ
    exact (hvp T).trans (hwp T).symm
  · rw [eq_zero_of_mem hv hγ, eq_zero_of_mem hw hγ]

/-- **The state space where the variables are zero**: it has the products of different circles as
a basis, and a dot is its circle up to sign. -/
theorem exists_reduction [Fintype C] (hs : HasIntegralSplitting 2 Γ)
    (hg : HasGeneratorOn ⊥ 0 1 (classOf (Γ := Γ) 0 1 γ₀)) (hc : IsCircleMap c)
    (hγ₀ : Γ.IsColouring γ₀) :
    ∃ κ : StateSpace 2 ℤ Γ →+ (Finset C → ℤ), Function.Surjective κ ∧
      (∀ x, κ x = 0 ↔ x ∈ DrawnDiagram.augmentationIdeal 2 ℤ •
        (⊤ : Submodule (SymPoly 2 ℤ) (StateSpace 2 ℤ Γ))) ∧
      ∀ e x, κ (FloerLinks.Window.dotMap hs.covectorsSeparate e.1 x) =
        pigmentSign γ₀ e.1 • raise {c e} (κ x) := by
  classical
  obtain ⟨ω, hω, hω₀, hωv⟩ := hg
  set E := hs.covectorsSeparate.equiv with hE
  have hex : ∀ v ∈ colourSpan ⊥ Γ, ∃ p, IsExpansion c γ₀ ω v p := fun v hv =>
    exists_isExpansion hc hγ₀ hω₀ (hωv v hv)
  have hmem : ∀ x, (E.symm x).1 ∈ colourSpan ⊥ Γ := fun x =>
    mem_colourSpan_of_mem_colourLattice (E.symm x).2
  choose p hp using fun x : StateSpace 2 ℤ Γ => hex (E.symm x).1 (hmem x)
  have huni : ∀ x q, IsExpansion c γ₀ ω (E.symm x).1 q → p x = q := fun x q hq =>
    (hp x).unique hc hγ₀ hω₀ hq
  have hadd : ∀ x y, p (x + y) = p x + p y := fun x y => huni _ _ <| by
    rw [map_add]
    exact (hp x).add (hp y)
  have hsmul : ∀ (a : SymPoly 2 ℤ) x, p (a • x) = a.1 • p x := fun a x => huni _ _ <| by
    rw [map_smul]
    convert (hp x).smul a.1 using 1
    exact funext fun γ => Algebra.smul_def a _
  let κ : StateSpace 2 ℤ Γ →+ (Finset C → ℤ) :=
    AddMonoidHom.mk' (fun x S => constantCoeff (p x S)) fun x y => funext fun S => by
      rw [hadd, Pi.add_apply, map_add, Pi.add_apply]
  have hκ : ∀ x S, κ x S = constantCoeff (p x S) := fun _ _ => rfl
  refine ⟨κ, fun u => ?_, fun x => ⟨fun hx => ?_, fun hx => ?_⟩, fun e x => ?_⟩
  · obtain ⟨v, hv, hvu⟩ := exists_mem_isExpansion hc hγ₀ hω fun S => MvPolynomial.C (u S)
    suffices h : ∀ v ∈ colourSpan ⊥ Γ, ∀ q, IsExpansion c γ₀ ω v q →
        ∃ x, ∀ S, κ x S = constantCoeff (q S) by
      obtain ⟨x, hx⟩ := h v hv _ hvu
      exact ⟨x, funext fun S => (hx S).trans (constantCoeff_C _ _)⟩
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨F, rfl⟩ := hv
      refine fun q hq => ⟨StateSpace.foamClass 2 ℤ F, fun S => ?_⟩
      rw [hκ, huni _ q]
      rwa [(LinearEquiv.symm_apply_eq E).2 (classOfVector_colourVector F).symm]
    | zero =>
      refine fun q hq => ⟨0, fun S => ?_⟩
      rw [map_zero, hq.unique hc hγ₀ hω₀ (q := 0) fun T => by simp [newton], Pi.zero_apply,
        Pi.zero_apply, map_zero]
    | add v w hv hw ihv ihw =>
      intro q hq
      obtain ⟨q₁, h₁⟩ := hex v hv
      obtain ⟨q₂, h₂⟩ := hex w hw
      obtain ⟨x, hx⟩ := ihv q₁ h₁
      obtain ⟨y, hy⟩ := ihw q₂ h₂
      refine ⟨x + y, fun S => ?_⟩
      rw [map_add, Pi.add_apply, hx, hy, hq.unique hc hγ₀ hω₀ (h₁.add h₂), Pi.add_apply, map_add]
    | smul a v hv ih =>
      intro q hq
      obtain ⟨_, b, rfl⟩ := a
      obtain ⟨q₁, h₁⟩ := hex v hv
      obtain ⟨x, hx⟩ := ih q₁ h₁
      refine ⟨constantCoeff b • x, fun S => ?_⟩
      rw [map_zsmul, Pi.smul_apply, hx, hq.unique hc hγ₀ hω₀ (h₁.smul b), Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, map_mul]
  · choose w hw hwS using fun S => exists_mem_isExpansion_single hc hγ₀ hω S
    have hv : (E.symm x).1 = ∑ S, algebraMap _ (RatFunInt 2) (p x S) • w S := by
      refine IsExpansion.eq_of_mem hc hγ₀ (hmem x) (sum_mem fun S _ => Submodule.smul_mem _
        (⟨_, (⊥ : FunctionRing 2).algebraMap_mem (p x S)⟩ : (⊥ : FunctionRing 2)) (hw S)) (hp x) ?_
      conv_rhs => rw [pi_eq_sum_univ' (p x)]
      exact IsExpansion.sum _ fun S => (hwS S).smul (p x S)
    have hI : (E.symm x).1 ∈ DrawnDiagram.augmentationIdeal 2 ℤ • colourLattice 2 Γ := by
      refine mem_smul_colourLattice hs _ (fun γ hγ => eq_zero_of_mem (hmem x) hγ) fun G => ?_
      choose b hb using fun S => exists_algebraMap_eq_dotProduct (hw S) G
      have h := pairingWith_classOfVector (E.symm x) G
      refine ⟨_, ?_, h⟩
      have h' : (StateSpace.pairingWith 2 ℤ G (classOfVector 2 Γ (E.symm x))).1 =
          ∑ S, p x S * b S := by
        refine IsFractionRing.injective (MvPolynomial (Fin 2) ℤ) (RatFunInt 2) (h.trans ?_)
        rw [hv, sum_dotProduct, map_sum]
        exact Finset.sum_congr rfl fun S _ => by rw [smul_dotProduct, smul_eq_mul, map_mul, hb]
      show constantCoeff (StateSpace.pairingWith 2 ℤ G (classOfVector 2 Γ (E.symm x))).1 = 0
      rw [h', map_sum]
      exact Finset.sum_eq_zero fun S _ => by
        rw [map_mul, ← hκ, hx, Pi.zero_apply, zero_mul]
    have hle : DrawnDiagram.augmentationIdeal 2 ℤ • colourLattice 2 Γ =
        (DrawnDiagram.augmentationIdeal 2 ℤ • ⊤ : Submodule _ (colourLattice 2 Γ)).map
          (colourLattice 2 Γ).subtype := by
      rw [Submodule.map_smul'', Submodule.map_subtype_top]
    rw [hle] at hI
    obtain ⟨y, hy, hyx⟩ := hI
    rw [← E.apply_symm_apply x, ← Subtype.ext hyx]
    have h := Submodule.mem_map_of_mem (f := E.toLinearMap) hy
    rw [Submodule.map_smul''] at h
    exact Submodule.smul_mono le_rfl le_top h
  · refine Submodule.smul_induction_on (p := fun x => κ x = 0) hx (fun a ha y _ => ?_)
      fun y z hy hz => by rw [map_add, hy, hz, add_zero]
    funext S
    rw [hκ, hsmul, Pi.smul_apply, smul_eq_mul, map_mul, show constantCoeff a.1 = 0 from ha,
      zero_mul, Pi.zero_apply]
  · funext S
    rw [hκ, huni _ (dotExpansion γ₀ c e (p x))]
    · simp only [raise_apply, Finset.singleton_subset_iff, Finset.sdiff_singleton_eq_erase, hκ,
        dotExpansion, newtonMul, varStep, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        map_add, map_mul, constantCoeff_X, zero_mul, zero_add, map_intCast, Int.cast_id]
      split_ifs <;> simp
    · have h : FloerLinks.Window.dotMap hs.covectorsSeparate e.1 x =
          E ⟨_, (FloerLinks.Window.carriesLattice_dotDiagonal e.1).vecMul_mem (E.symm x).2⟩ := by
        conv_lhs => rw [← E.apply_symm_apply x]
        exact StateSpace.matrixMap_classOfVector _ _ _
      rw [h, E.symm_apply_apply]
      exact (hp x).dot hγ₀ e

end FoamCat.KhRTwo

end
