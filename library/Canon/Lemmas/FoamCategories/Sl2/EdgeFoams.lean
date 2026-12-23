/-
The saddle foams on the state spaces of closed webs are Khovanov's edge maps up to sign.
-/
import Canon.Lemmas.FoamCategories.Sl2.CheckerCube
import Canon.Lemmas.FoamCategories.Sl2.EdgeModuleMap

/-!
# Edge maps of foams

A labelling of the circles of a closed web, `true` for `x` and `false` for `1`, gives a dotted
cup; this identifies the chains of a resolution with the foams from the empty web with vanishing
parameter, the variable of a circle with its dot. If foams both ways between two closed webs have
degree `1`, commute with the variables at the points of an edge of a cube and compose to the sum of
the two variables at the crossing up to sign, then they induce the edge maps up to signs.
The saddles at two uprights labelled `1` are such foams for the signed dots.

## Main definitions

* `FoamCat.Sl2.stateCell`: the foam of a chain of a resolution.

## Main results

* `FoamCat.Sl2.exists_signs_edgeFoam`: foams that act as the two edge maps up to signs.
* `FoamCat.Sl2.saddle_mem_cellsDeg`: the saddles have degree `1`.
* `FoamCat.Sl2.create_mul_annihilate_signedDot`: the saddles compose to the sum of signed dots.
* `FoamCat.Sl2.signedDot_mul_foamCell_above`, `FoamCat.Sl2.signedDot_mul_foamCell_below`: signed
  dots commute with foams elsewhere.
-/

noncomputable section

open PresentedBicategory Finset

namespace FoamCat.Sl2

variable {m n n₀ n₁ : ℕ} {ℓ : Labels m} {w w₀ w₁ : List (Rung m)}

/-- The circles labelled `x`. -/
def labelSetEquiv (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun L := univ.filter fun i => L i = true
  invFun T i := decide (i ∈ T)
  left_inv L := by
    funext i
    simp
  right_inv T := by
    ext i
    simp

/-- Membership in the set of circles labelled `x`. -/
theorem mem_labelSetEquiv {L : Fin n → Bool} {i : Fin n} :
    i ∈ labelSetEquiv n L ↔ L i = true := by
  simp [labelSetEquiv]

/-- The size of the set of circles labelled `x`. -/
theorem card_labelSetEquiv (L : Fin n → Bool) : (labelSetEquiv n L).card = xCount L :=
  rfl

/-- The combination of dotted cups of a chain of labellings. -/
def stateCell (q : Finset (Fin n) → Cell m) : ((Fin n → Bool) → ℤ) →ₗ[ℤ] Cell m :=
  Fintype.linearCombination ℤ fun L => q (labelSetEquiv n L)

/-- The foam of a chain, summed over sets of circles. -/
theorem stateCell_eq (q : Finset (Fin n) → Cell m) (F : (Fin n → Bool) → ℤ) :
    stateCell q F = ∑ T, F ((labelSetEquiv n).symm T) • q T := by
  rw [stateCell, Fintype.linearCombination_apply,
    ← Equiv.sum_comp (labelSetEquiv n) fun T => F ((labelSetEquiv n).symm T) • q T]
  simp only [Equiv.symm_apply_apply]

/-- The foam of a labelling is its dotted cup. -/
theorem stateCell_single (q : Finset (Fin n) → Cell m) (L : Fin n → Bool) :
    stateCell q (Pi.single L 1) = q (labelSetEquiv n L) := by
  rw [stateCell, Fintype.linearCombination_apply_single, one_smul]

section Model

variable {K : Type*} [Field K] {x : Bool → K}
  {φ : LadderColourings ℓ w ≃ (Fin n → Bool)} {q p : Finset (Fin n) → Cell m}

/-- The foam of a chain goes from the empty web to the web. -/
theorem IsDottedCups.stateCell_mem (h : IsDottedCups x φ q p) (F : (Fin n → Bool) → ℤ) :
    stateCell q F ∈ foamCells (some ℓ) [] w := by
  rw [stateCell_eq]
  exact Submodule.sum_mem _ fun T _ => Submodule.smul_mem _ _ (h.cup_mem T).1

/-- A chain whose foam vanishes with the parameter is zero. -/
theorem IsDottedCups.stateCell_eq_zero (h : IsDottedCups x φ q p)
    (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) {F : (Fin n → Bool) → ℤ}
    (hF : stateCell q F ∈ zeroIdeal (some ℓ) [] w) : F = 0 := by
  rw [stateCell_eq] at hF
  funext L
  simpa using congrFun (h.eq_zero_of_mem h02 hF) (labelSetEquiv n L)

/-- Chains with congruent foams are equal. -/
theorem IsDottedCups.stateCell_inj (h : IsDottedCups x φ q p)
    (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) {F G : (Fin n → Bool) → ℤ}
    (hFG : stateCell q F - stateCell q G ∈ zeroIdeal (some ℓ) [] w) : F = G :=
  sub_eq_zero.1 (h.stateCell_eq_zero h02 (by rwa [map_sub]))

/-- Every foam from the empty web is that of a chain. -/
theorem IsDottedCups.exists_stateCell (h : IsDottedCups x φ q p)
    (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) {c : Cell m} (hc : c ∈ foamCells (some ℓ) [] w) :
    ∃ F, c - stateCell q F ∈ zeroIdeal (some ℓ) [] w := by
  obtain ⟨k, hk⟩ := h.exists_coeff h02 hc
  refine ⟨fun L => k (labelSetEquiv n L), ?_⟩
  simpa [stateCell_eq] using hk

/-- A foam of one degree involves only the labellings of that degree. -/
theorem IsDottedCups.stateCell_degree (h : IsDottedCups x φ q p)
    (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) {c : Cell m} {d : ℤ} (hd : c ∈ degreePart d)
    {F : (Fin n → Bool) → ℤ} (hF : c - stateCell q F ∈ zeroIdeal (some ℓ) [] w)
    {L : Fin n → Bool} (hL : F L ≠ 0) : 2 * (xCount L : ℤ) - n = d := by
  by_contra hne
  rw [stateCell_eq] at hF
  refine hL ?_
  simpa using h.coeff_eq_zero h02 hd hF (S := labelSetEquiv n L) (by rwa [card_labelSetEquiv])

/-- The variable of a circle acts on the chains as its variable. -/
theorem IsDottedCups.stateCell_labelVar (h : IsDottedCups x φ q p) {d : Cell m} {i : Fin n}
    (hd : IsCircleVar x φ d i) (F : (Fin n → Bool) → ℤ) :
    stateCell q (labelVar i F) - stateCell q F * d ∈ zeroIdeal (some ℓ) [] w := by
  have key : ∀ L, stateCell q (labelVar i (Pi.single L 1)) - q (labelSetEquiv n L) * d ∈
      zeroIdeal (some ℓ) [] w := by
    intro L
    have hT := foamIdeal_le_zeroIdeal (h.cup_mul hd (labelSetEquiv n L))
    by_cases hi : L i = true
    · rw [labelVar_single_of_true hi, map_zero, zero_sub]
      refine neg_mem ?_
      rw [if_pos (mem_labelSetEquiv.2 hi)] at hT
      have h2 := add_mem hT (mul_mem_ideal_of_mem_cells param_mem_zeroIdeal
        (h.cup_mem ((labelSetEquiv n L).erase i)).1)
      rwa [sub_add_cancel] at h2
    · rw [if_neg fun e => hi (mem_labelSetEquiv.1 e)] at hT
      have hins : labelSetEquiv n (Function.update L i true) = insert i (labelSetEquiv n L) := by
        ext j
        by_cases hj : j = i <;> simp [mem_labelSetEquiv, hj]
      rw [labelVar_single (Bool.eq_false_iff.2 hi), stateCell_single, hins, ← neg_sub]
      exact neg_mem hT
  have hF : F = ∑ L, F L • Pi.single L (1 : ℤ) := by
    funext L
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hF]
  simp only [map_sum, map_smul, stateCell_single, Finset.sum_mul, smul_mul_assoc,
    ← Finset.sum_sub_distrib, ← smul_sub]
  exact Submodule.sum_mem _ fun L _ => Submodule.smul_mem _ _ (key L)

variable {φ₀ : LadderColourings ℓ w₀ ≃ (Fin n₀ → Bool)} {q₀ p₀ : Finset (Fin n₀) → Cell m}
  {φ₁ : LadderColourings ℓ w₁ ≃ (Fin n₁ → Bool)} {q₁ p₁ : Finset (Fin n₁) → Cell m}

/-- The map of chains of a foam. -/
theorem exists_chainMap (h₀ : IsDottedCups x φ₀ q₀ p₀) (h₁ : IsDottedCups x φ₁ q₁ p₁)
    (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) {c : Cell m} (hc : c ∈ foamCells (some ℓ) w₀ w₁) :
    ∃ Φ : ((Fin n₀ → Bool) → ℤ) →ₗ[ℤ] ((Fin n₁ → Bool) → ℤ), ∀ F,
      stateCell q₁ (Φ F) - stateCell q₀ F * c ∈ zeroIdeal (some ℓ) [] w₁ := by
  choose Q hQ using fun L : Fin n₀ → Bool =>
    h₁.exists_stateCell h02 (mul_mem_cells (h₀.cup_mem (labelSetEquiv n₀ L)).1 hc)
  refine ⟨Fintype.linearCombination ℤ Q, fun F => ?_⟩
  simp only [stateCell, Fintype.linearCombination_apply, map_sum, map_smul, Finset.sum_mul,
    smul_mul_assoc, ← Finset.sum_sub_distrib, ← smul_sub]
  refine Submodule.sum_mem _ fun L _ => Submodule.smul_mem _ _ ?_
  have h := neg_mem (hQ L)
  rw [neg_sub] at h
  simpa [stateCell, Fintype.linearCombination_apply] using h

/-- The map of chains of a foam commutes with the variables when the foam does. -/
theorem chainMap_labelVar (h₀ : IsDottedCups x φ₀ q₀ p₀) (h₁ : IsDottedCups x φ₁ q₁ p₁)
    (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) {c : Cell m} (hc : c ∈ foamCells (some ℓ) w₀ w₁)
    {Φ : ((Fin n₀ → Bool) → ℤ) →ₗ[ℤ] ((Fin n₁ → Bool) → ℤ)}
    (hΦ : ∀ F, stateCell q₁ (Φ F) - stateCell q₀ F * c ∈ zeroIdeal (some ℓ) [] w₁)
    {d d' : Cell m} {i : Fin n₀} {i' : Fin n₁} (hd : IsCircleVar x φ₀ d i)
    (hd' : IsCircleVar x φ₁ d' i') (hcomm : d * c - c * d' ∈ zeroIdeal (some ℓ) w₀ w₁)
    (F : (Fin n₀ → Bool) → ℤ) : Φ (labelVar i F) = labelVar i' (Φ F) := by
  refine h₁.stateCell_inj h02 ?_
  have e : stateCell q₁ (Φ (labelVar i F)) - stateCell q₁ (labelVar i' (Φ F)) =
      (stateCell q₁ (Φ (labelVar i F)) - stateCell q₀ (labelVar i F) * c) +
      (stateCell q₀ (labelVar i F) - stateCell q₀ F * d) * c +
      stateCell q₀ F * (d * c - c * d') +
      (stateCell q₀ F * c - stateCell q₁ (Φ F)) * d' +
      (stateCell q₁ (Φ F) * d' - stateCell q₁ (labelVar i' (Φ F))) := by
    noncomm_ring
  rw [e]
  have hneg : ∀ {a b : Cell m}, a - b ∈ zeroIdeal (some ℓ) [] w₁ →
      b - a ∈ zeroIdeal (some ℓ) [] w₁ := fun {a b} h => by
    rw [← neg_sub]
    exact neg_mem h
  exact add_mem (add_mem (add_mem (add_mem (hΦ _)
    (mul_mem_ideal_of_mem_cells (h₀.stateCell_labelVar hd F) hc))
    (mul_mem_ideal_of_mem_cells' (h₀.stateCell_mem F) hcomm))
    (mul_mem_ideal_of_mem_cells (hneg (hΦ F)) hd'.1))
    (hneg (h₁.stateCell_labelVar hd' _))

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
/-- The map of chains of a foam of degree `1` shifts the labels as a saddle. -/
theorem chainMap_unit_support (h₀ : IsDottedCups x φ₀ q₀ p₀) (h₁ : IsDottedCups x φ₁ q₁ p₁)
    (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) {c : Cell m} (hd : c ∈ degreePart 1)
    {Φ : ((Fin n₀ → Bool) → ℤ) →ₗ[ℤ] ((Fin n₁ → Bool) → ℤ)}
    (hΦ : ∀ F, stateCell q₁ (Φ F) - stateCell q₀ F * c ∈ zeroIdeal (some ℓ) [] w₁)
    {f : X → Fin n₀} {g : X → Fin n₁} {P Q : X}
    (h : KhovanovB.CubeCommutes.MergeOrSplit f g P Q) (hf : Function.Surjective f)
    (hg : Function.Surjective g) (L : Fin n₁ → Bool) (hL : Φ (unit (Fin n₀)) L ≠ 0) :
    xCount L = edgeShift f P Q := by
  have hF := neg_mem (hΦ (unit (Fin n₀)))
  rw [neg_sub, unit, stateCell_single] at hF
  have hcount : (labelSetEquiv n₀ fun _ => false).card = 0 := by simp [labelSetEquiv]
  have := h₁.stateCell_degree h02
    (mul_mem_homogeneousPart (h₀.cup_mem (labelSetEquiv n₀ fun _ => false)).2 hd) hF hL
  rw [hcount] at this
  have := edgeShift_eq h hf hg
  simp only [Fintype.card_fin] at this
  omega

/-- **Edge maps of foams.** -/
theorem exists_signs_edgeFoam (h₀ : IsDottedCups x φ₀ q₀ p₀) (h₁ : IsDottedCups x φ₁ q₁ p₁)
    (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) {c c' : Cell m} (hc : c ∈ cellsDeg (some ℓ) w₀ w₁ 1)
    (hc' : c' ∈ cellsDeg (some ℓ) w₁ w₀ 1) {f : X → Fin n₀} {g : X → Fin n₁} {P Q : X}
    (h : KhovanovB.CubeCommutes.MergeOrSplit f g P Q) (hf : Function.Surjective f)
    (hg : Function.Surjective g) {d d' : X → Cell m} (hd : ∀ e, IsCircleVar x φ₀ (d e) (f e))
    (hd' : ∀ e, IsCircleVar x φ₁ (d' e) (g e))
    (hcomm : ∀ e, d e * c - c * d' e ∈ zeroIdeal (some ℓ) w₀ w₁)
    (hcomm' : ∀ e, d' e * c' - c' * d e ∈ zeroIdeal (some ℓ) w₁ w₀) (ε : ℤˣ)
    (hcomp : c * c' - (ε : ℤ) • (d P + d Q) ∈ zeroIdeal (some ℓ) w₀ w₀) :
    ∃ σ σ' : ℤˣ,
      (∀ F, stateCell q₁ ((σ : ℤ) • edgeLin f g P Q F) - stateCell q₀ F * c ∈
        zeroIdeal (some ℓ) [] w₁) ∧
      ∀ F, stateCell q₀ ((σ' : ℤ) • edgeLin g f P Q F) - stateCell q₁ F * c' ∈
        zeroIdeal (some ℓ) [] w₀ := by
  obtain ⟨Φ, hΦ⟩ := exists_chainMap h₀ h₁ h02 hc.1
  obtain ⟨Ψ, hΨ⟩ := exists_chainMap h₁ h₀ h02 hc'.1
  obtain ⟨σ, σ', hσ, hσ'⟩ := exists_signs_eq_edgeLin h hf hg Φ Ψ
    (fun e F => chainMap_labelVar h₀ h₁ h02 hc.1 hΦ (hd e) (hd' e) (hcomm e) F)
    (fun e F => chainMap_labelVar h₁ h₀ h02 hc'.1 hΨ (hd' e) (hd e) (hcomm' e) F)
    (chainMap_unit_support h₀ h₁ h02 hc.2 hΦ h hf hg)
    (chainMap_unit_support h₁ h₀ h02 hc'.2 hΨ h.symm hg hf) ε (by
      refine h₀.stateCell_inj h02 ?_
      set u := unit (Fin n₀)
      have e : stateCell q₀ (Ψ (Φ u)) -
          stateCell q₀ ((ε : ℤ) • (labelVar (f P) u + labelVar (f Q) u)) =
          (stateCell q₀ (Ψ (Φ u)) - stateCell q₁ (Φ u) * c') +
          (stateCell q₁ (Φ u) - stateCell q₀ u * c) * c' +
          stateCell q₀ u * (c * c' - (ε : ℤ) • (d P + d Q)) -
          (ε : ℤ) • ((stateCell q₀ (labelVar (f P) u) - stateCell q₀ u * d P) +
            (stateCell q₀ (labelVar (f Q) u) - stateCell q₀ u * d Q)) := by
        simp only [map_smul, map_add, sub_mul, mul_sub, mul_smul_comm, smul_add, mul_add,
          smul_sub, mul_assoc]
        abel
      rw [e]
      exact sub_mem (add_mem (add_mem (hΨ _) (mul_mem_ideal_of_mem_cells (hΦ u) hc'.1))
        (mul_mem_ideal_of_mem_cells' (h₀.stateCell_mem u) hcomp))
        (Submodule.smul_mem _ _ (add_mem (h₀.stateCell_labelVar (hd P) u)
          (h₀.stateCell_labelVar (hd Q) u))))
  refine ⟨σ, σ', fun F => ?_, fun F => ?_⟩
  · simpa [hσ] using hΦ F
  · simpa [hσ'] using hΨ F

end Model

variable {x : Option (Labels m)}

/-- Elementary foams at separate places commute. -/
theorem foamCell_mul_foamCell_comm {lo hi lo' hi' : List (Rung m)} (π : Piece m lo hi)
    (π' : Piece m lo' hi') (A B C : List (Rung m))
    (h : wordAct Rung.act π'.dom (wordAct Rung.act C x) =
      wordAct Rung.act π'.cod (wordAct Rung.act C x)) :
    foamCell x A π (B ++ π'.dom ++ C) * foamCell x (A ++ π.cod ++ B) π' C -
        foamCell x (A ++ π.dom ++ B) π' C * foamCell x A π (B ++ π'.cod ++ C) ∈
      foamIdeal x (A ++ π.dom ++ B ++ π'.dom ++ C) (A ++ π.cod ++ B ++ π'.cod ++ C) := by
  have hn : foamCell (wordAct Rung.act (π'.dom ++ C) x) A π B ∈
      foamCells (wordAct Rung.act (π'.dom ++ C) x) (A ++ π.dom ++ B) (A ++ π.cod ++ B) :=
    foamCell_mem_of_eq rfl rfl
  have hm : foamCell x [] π' C ∈ foamCells x (π'.dom ++ C) (π'.cod ++ C) :=
    foamCell_mem_of_eq (by simp) (by simp)
  have e := exchange_mem_ideal (R := relations) hm hn
  have e₁ := whisk_foamCell (x := x) [] (π'.dom ++ C) A π B
  have e₂ : whisk ℤ [] (π'.cod ++ C) (foamCell (wordAct Rung.act (π'.dom ++ C) x) A π B) =
      foamCell x A π (B ++ (π'.cod ++ C)) := by
    rw [wordAct_append, h, ← wordAct_append]
    simpa using whisk_foamCell (x := x) [] (π'.cod ++ C) A π B
  have e₃ (P : List (Rung m)) : whisk ℤ P [] (foamCell x [] π' C) = foamCell x P π' C := by
    simpa using whisk_foamCell (x := x) P [] [] π' C
  rw [e₁, e₂, e₃, e₃] at e
  simp only [List.nil_append, List.append_assoc] at e ⊢
  exact e

/-- A signed dot above an elementary foam commutes with it. -/
theorem signedDot_mul_foamCell_above {a r V : List (Rung m)} {lo hi : List (Rung m)}
    {π : Piece m lo hi} {ν : Labels m}
    {j : Fin m} (h : wordAct Rung.act π.dom (wordAct Rung.act V (some ℓ)) =
      wordAct Rung.act π.cod (wordAct Rung.act V (some ℓ))) :
    signedDot ℓ a (r ++ π.dom ++ V) ν j * foamCell (some ℓ) (a ++ r) π V -
        foamCell (some ℓ) (a ++ r) π V * signedDot ℓ a (r ++ π.cod ++ V) ν j ∈
      foamIdeal (some ℓ) (a ++ r ++ π.dom ++ V) (a ++ r ++ π.cod ++ V) := by
  have e := foamCell_mul_foamCell_comm (x := some ℓ) (.dot j) π a r V h
  simp only [Piece.dom, Piece.cod, List.append_nil] at e
  simp only [signedDot, smul_mul_assoc, mul_smul_comm, ← smul_sub]
  exact Submodule.smul_mem _ _ e

/-- A signed dot below an elementary foam commutes with it. -/
theorem signedDot_mul_foamCell_below {U a q : List (Rung m)} {lo hi : List (Rung m)}
    {π : Piece m lo hi} {ν : Labels m}
    {j : Fin m} :
    signedDot ℓ (U ++ π.dom ++ a) q ν j * foamCell (some ℓ) U π (a ++ q) -
        foamCell (some ℓ) U π (a ++ q) * signedDot ℓ (U ++ π.cod ++ a) q ν j ∈
      foamIdeal (some ℓ) (U ++ π.dom ++ a ++ q) (U ++ π.cod ++ a ++ q) := by
  have e := foamCell_mul_foamCell_comm (x := some ℓ) π (.dot j) U a q rfl
  simp only [Piece.dom, Piece.cod, List.append_nil] at e
  simp only [signedDot, smul_mul_assoc, mul_smul_comm, ← smul_sub]
  rw [← neg_sub] at e
  exact Submodule.smul_mem _ _ (neg_mem_iff.1 e)

/-- The saddles between two uprights labelled `1` compose to the sum of the signed dots there, up
to a sign. -/
theorem create_mul_annihilate_signedDot {U V : List (Rung m)} {μ : Labels m} {a : Step m}
    (hV : wordAct Rung.act V (some ℓ) = some μ) (hs : μ a.source = 1) (ht : μ a.target = 1) :
    ∃ ε : ℤˣ, foamCell (some ℓ) U (.create a) V * foamCell (some ℓ) U (.annihilate a) V -
        (ε : ℤ) • (signedDot ℓ U V μ a.left + signedDot ℓ U V μ a.right) ∈
      foamIdeal (some ℓ) (U ++ V) (U ++ V) := by
  have hl : μ a.left = 1 := by
    rcases Int.units_eq_one_or a.1 with e | e <;>
      simp [Step.source, Step.target, e, show (-1 : ℤˣ) ≠ 1 by decide] at hs ht <;> assumption
  have hrel : foamCell (some μ) [] (.create a) [] * foamCell (some μ) [] (.annihilate a) [] -
      (foamCell (some μ) [] (.dot a.right) [] - foamCell (some μ) [] (.dot a.left) []) ∈
      foamIdeal (some μ) ([] : List (Rung m)) [] :=
    mem_foamIdeal (Or.inr (Or.inl (.saddle a μ rfl hs ht)))
      (sub_mem (mul_mem_cells (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
        (sub_mem (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl)))
  rw [← hV] at hrel
  have e := whisk_mem_ideal U V hrel
  simp only [map_sub, map_mul, whisk_foamCell, List.append_nil, List.nil_append] at e
  have hr : checker μ a.right = !checker μ a.left := by simp [checker_right, hl]
  set dl := foamCell (some ℓ) U (Piece.dot a.left) V with hdl
  set dr := foamCell (some ℓ) U (Piece.dot a.right) V with hdr
  have hsum : ∀ ε : ℤˣ, (ε : ℤ) • (signedDot ℓ U V μ a.left + signedDot ℓ U V μ a.right) =
      dr - dl → foamCell (some ℓ) U (.create a) V * foamCell (some ℓ) U (.annihilate a) V -
        (ε : ℤ) • (signedDot ℓ U V μ a.left + signedDot ℓ U V μ a.right) ∈
      foamIdeal (some ℓ) (U ++ V) (U ++ V) := fun ε hε => by
    rw [hε]
    exact e
  by_cases hc : checker μ a.left = true
  · refine ⟨1, hsum 1 ?_⟩
    simp [signedDot, hr, hc, ← hdl, ← hdr]
    abel
  · refine ⟨-1, hsum (-1) ?_⟩
    simp [signedDot, hr, Bool.eq_false_iff.2 hc, ← hdl, ← hdr]
    abel

/-- The two saddles between uprights labelled `1` have degree `1`. -/
theorem saddle_mem_cellsDeg {U V : List (Rung m)} {μ : Labels m} {a : Step m}
    (hV : wordAct Rung.act V (some ℓ) = some μ) (hs : μ a.source = 1) (ht : μ a.target = 1) :
    foamCell (some ℓ) U (.create a) V ∈
        cellsDeg (some ℓ) (U ++ V) (U ++ [.single a, .single a.reverse] ++ V) 1 ∧
      foamCell (some ℓ) U (.annihilate a) V ∈
        cellsDeg (some ℓ) (U ++ [.single a, .single a.reverse] ++ V) (U ++ V) 1 := by
  have hd : ∀ ν, wordAct Rung.act V (some ℓ) = some ν →
      1 - (a.1 : ℤ) * a.gap ν = 1 := fun ν hν => by
    obtain rfl := Option.some.inj (hV.symm.trans hν)
    rw [a.gap_signed μ, hs, ht, sub_self, sub_zero]
  exact ⟨foamCell_mem_cellsDeg (by simp [Piece.dom]) rfl hd,
    foamCell_mem_cellsDeg rfl (by simp [Piece.cod]) hd⟩

end FoamCat.Sl2
