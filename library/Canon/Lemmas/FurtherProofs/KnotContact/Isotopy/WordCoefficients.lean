/-
Coefficients of words under chain maps.
-/
import Canon.Lemmas.NgDGA.Graded
import Canon.Lemmas.NgDGA.Transport
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Commuting
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Kinds
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.OfficialCount
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.WordCount
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.WordTotal

/-!
# Coefficients of words under chain maps

Let a chain map send each generator to a multiple of its counterpart and to other words.  If these
words and those of the two differentials lead from a generator to a word only directly, then the
coefficients of this word in the two differentials of the generator agree up to the factors of the
chain map.

## Main definition

* `KnotContact.wordCoeff w`: the coefficient of a word.

## Main result

* `KnotContact.wordCoeff_mul_eq_of_direct`
-/

open NgDGA

noncomputable section

namespace KnotContact

/-- The coefficient of the word `w`. -/
def wordCoeff {X : Type*} (w : List X) : FreeAlgebra Coefficient X →ₗ[Coefficient] Coefficient :=
  Finsupp.lapply (FreeMonoid.ofList w) ∘ₗ (FreeAlgebra.basisFreeMonoid Coefficient X).repr

/-- The integers of a word are those of its coefficient. -/
theorem wordCount_eq {X : Type*} (w : List X) (a : Fin 3 → ℤ) (p : FreeAlgebra Coefficient X) :
    wordCount w a p = (wordCoeff w p).coeff (Finsupp.equivFunOnFinite.symm a) :=
  rfl

/-- The number of a word is the total of its coefficient. -/
theorem wordTotal_eq_total {X : Type*} (w : List X) (p : FreeAlgebra Coefficient X) :
    wordTotal w p = total (wordCoeff w p) :=
  rfl

section Words

variable {X : Type*}

private theorem basis_eq (w : List X) :
    FreeAlgebra.basisFreeMonoid Coefficient X (FreeMonoid.ofList w) =
      (w.map (FreeAlgebra.ι Coefficient)).prod := by
  rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_apply, FreeMonoid.toList_ofList]

open Classical in
theorem wordCoeff_prod (w v : List X) :
    wordCoeff w (v.map (FreeAlgebra.ι Coefficient)).prod = if v = w then 1 else 0 := by
  rw [← basis_eq, wordCoeff, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self,
    Finsupp.lapply_apply, Finsupp.single_apply]
  simp

/-- Renamed words have the same coefficients. -/
theorem wordCoeff_rename {Y : Type*} {f : X → Y} (hf : f.Injective) (w : List X)
    (p : FreeAlgebra Coefficient X) :
    wordCoeff (w.map f) (rename Coefficient f p) = wordCoeff w p := by
  classical
  have h : wordCoeff (w.map f) ∘ₗ (rename Coefficient f).toLinearMap = wordCoeff w :=
    (FreeAlgebra.basisFreeMonoid Coefficient X).ext fun v => by
      have h1 := wordCoeff_prod (w.map f) (v.toList.map f)
      rw [← FreeMonoid.ofList_toList v, basis_eq, wordCoeff_prod, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, map_list_prod, List.map_map]
      simpa [Function.comp_def, hf.list_map.eq_iff] using h1
  exact LinearMap.congr_fun h p

/-- Linear forms that vanish on all words of an element but one. -/
theorem apply_eq_wordCoeff_mul (L : FreeAlgebra Coefficient X →ₗ[Coefficient] Coefficient)
    (p : FreeAlgebra Coefficient X) (w : List X)
    (h : ∀ v, wordCoeff v p ≠ 0 → L (v.map (FreeAlgebra.ι Coefficient)).prod ≠ 0 → v = w) :
    L p = wordCoeff w p * L (w.map (FreeAlgebra.ι Coefficient)).prod := by
  let b := FreeAlgebra.basisFreeMonoid Coefficient X
  conv_lhs => rw [← b.linearCombination_repr p, Finsupp.linearCombination_apply, Finsupp.sum,
    map_sum]
  have h1 (v : FreeMonoid X) : L ((b.repr p) v • b v) =
      wordCoeff v.toList p * L (v.toList.map (FreeAlgebra.ι Coefficient)).prod := by
    rw [map_smul, smul_eq_mul, ← basis_eq]
    rfl
  simp only [h1]
  refine Finset.sum_eq_single (FreeMonoid.ofList w) (fun v _ hv => ?_) fun hw => ?_
  · by_contra h2
    exact hv (congrArg FreeMonoid.ofList (h _ (left_ne_zero_of_mul h2) (right_ne_zero_of_mul h2)))
  · rw [show wordCoeff (FreeMonoid.ofList w).toList p = 0 from Finsupp.notMem_support_iff.1 hw,
      zero_mul]

/-- **If the square of a differential vanishes**, the two letters of the differential of a generator
cancel. -/
theorem wordCoeff_mul_add_eq_zero {deg : X → ℕ} {d : X → FreeAlgebra Coefficient X} {a b c : X}
    (hbc : b ≠ c) (h : ∀ w, wordCoeff w (d a) ≠ 0 → w = [b] ∨ w = [c])
    (h0 : signedDer deg d (d a) = 0) (w : List X) :
    wordCoeff [b] (d a) * wordCoeff w (d b) + wordCoeff [c] (d a) * wordCoeff w (d c) = 0 := by
  classical
  have h1 (v : List X) (x : X) :
      wordCoeff v (FreeAlgebra.ι Coefficient x) = if [x] = v then 1 else 0 := by
    simpa using wordCoeff_prod v [x]
  have h2 := apply_eq_wordCoeff_mul (wordCoeff w ∘ₗ signedDer deg d)
    (d a - wordCoeff [b] (d a) • FreeAlgebra.ι Coefficient b) [c] fun v hv _ => by
      rw [map_sub, map_smul, h1, smul_eq_mul] at hv
      split_ifs at hv with h3
      · rw [← h3, mul_one, sub_self] at hv
        exact absurd rfl hv
      · exact (h v (by simpa using hv)).resolve_left (Ne.symm h3)
  have h3 : [b] ≠ [c] := by simpa using hbc
  simp only [LinearMap.comp_apply, map_sub, map_smul, h0, map_zero, signedDer_ι, h1, h3, if_false,
    List.map_singleton, List.prod_singleton, smul_eq_mul] at h2
  linear_combination -h2

/-- The words of a product. -/
theorem exists_of_wordCoeff_mul_ne_zero {p q : FreeAlgebra Coefficient X} {w : List X}
    (h : wordCoeff w (p * q) ≠ 0) :
    ∃ u v, u ++ v = w ∧ wordCoeff u p ≠ 0 ∧ wordCoeff v q ≠ 0 := by
  replace h : (FreeAlgebra.basisFreeMonoid Coefficient X).repr (p * q) (.ofList w) ≠ 0 := h
  rw [FreeAlgebra.repr_mul] at h
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨w.take i, w.drop i, w.take_append_drop i, left_ne_zero_of_mul hi, right_ne_zero_of_mul hi⟩

end Words

/-- **The coefficient of a word in the value of a count** is a sum over the discs with this word. -/
theorem DiscKind.Count.wordCoeff_value {X Y : Type} {𝒟 : DiscKind X Y} (C : 𝒟.Count) {a : X}
    (w : List Y) [DecidableEq (List Y)] :
    wordCoeff w (wordFree fibreScalar torusScalar (C.toDiscCount.value a)) =
      ∑ i : C.toDiscCount.disc a, if List.ofFn (𝒟.chord (C.disc i)) = w then
        fibreScalar ((C.sign i : ℤ) • LaurentPolynomial.T (C.fibre i)) *
          ∏ j, torusScalar (C.arc i j) else 0 := by
  rw [DiscCount.value, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := wordFree_alternatingWord fibreScalar torusScalar
    ((C.sign i : ℤ) • LaurentPolynomial.T (C.fibre i)) (C.arc i) (𝒟.chord (C.disc i))
  refine (congrArg (wordCoeff w) h).trans ?_
  have h1 := wordCoeff_prod w (List.ofFn (𝒟.chord (C.disc i)))
  rw [List.map_ofFn] at h1
  rw [map_smul]
  refine (congrArg (_ • ·) h1).trans ?_
  split_ifs <;> simp

variable {A B : Type*}

/-- The words of the image of a word. -/
private theorem exists_of_wordCoeff_map_ne_zero
    (F : FreeAlgebra Coefficient A →ₐ[Coefficient] FreeAlgebra Coefficient B) {v : List A}
    {w : List B} (h : wordCoeff w (F (v.map (FreeAlgebra.ι Coefficient)).prod) ≠ 0) :
    ∃ u, List.Forall₂ (fun a u => wordCoeff u (F (FreeAlgebra.ι Coefficient a)) ≠ 0) v u ∧
      u.flatten = w := by
  induction v generalizing w with
  | nil =>
    have h1 := wordCoeff_prod w ([] : List B)
    rw [List.map_nil, List.prod_nil, map_one] at h
    rw [List.map_nil, List.prod_nil] at h1
    rw [h1] at h
    exact ⟨[], .nil, by simpa using h⟩
  | cons a v ih =>
    rw [List.map_cons, List.prod_cons, map_mul] at h
    obtain ⟨u, w', rfl, hu, hw⟩ := exists_of_wordCoeff_mul_ne_zero h
    obtain ⟨U, hU, rfl⟩ := ih hw
    exact ⟨u :: U, .cons hu hU, rfl⟩

/-- The words of the derivative of a word. -/
private theorem exists_of_wordCoeff_signedDer_ne_zero {deg : B → ℕ}
    {d : B → FreeAlgebra Coefficient B} {v w : List B}
    (h : wordCoeff w (signedDer deg d (v.map (FreeAlgebra.ι Coefficient)).prod) ≠ 0) :
    ∃ v₁ b v₂ u, v = v₁ ++ b :: v₂ ∧ w = v₁ ++ (u ++ v₂) ∧ wordCoeff u (d b) ≠ 0 := by
  induction v generalizing w with
  | nil =>
    refine absurd ?_ h
    rw [List.map_nil, List.prod_nil, ← map_one (algebraMap Coefficient _), signedDer_algebraMap,
      map_zero]
  | cons b v ih =>
    rw [List.map_cons, List.prod_cons, signedDer_mul, parity_ι, signedDer_ι, map_add] at h
    obtain h | h : wordCoeff w ((-1 : Coefficient) ^ deg b • FreeAlgebra.ι Coefficient b *
        signedDer deg d (v.map (FreeAlgebra.ι Coefficient)).prod) ≠ 0 ∨
        wordCoeff w (d b * (v.map (FreeAlgebra.ι Coefficient)).prod) ≠ 0 := by
      by_contra! h1
      exact h (by rw [h1.1, h1.2, add_zero])
    · obtain ⟨u, w', rfl, hu, hw⟩ := exists_of_wordCoeff_mul_ne_zero h
      obtain ⟨v₁, b', v₂, u', rfl, rfl, hu'⟩ := ih hw
      obtain rfl : [b] = u := by
        have h1 := wordCoeff_prod u [b]
        rw [List.map_singleton, List.prod_singleton] at h1
        rw [map_smul, smul_eq_mul, h1] at hu
        simpa using hu
      exact ⟨b :: v₁, b', v₂, u', rfl, rfl, hu'⟩
    · obtain ⟨u, w', rfl, hu, hw⟩ := exists_of_wordCoeff_mul_ne_zero h
      rw [wordCoeff_prod] at hw
      obtain rfl : v = w' := by simpa using hw
      exact ⟨[], b, v, u, rfl, rfl, hu⟩

/-- **Direct words.**  The words of the differentials `d`, `d'` and of the chain map `F` are related
by `H` to their generators, which have the names `f` and `g`.  If `H` leads from the generator `a`
to the word `w` only through one of the two, then the coefficients of `w` in the differentials agree
up to the factors of the chain map. -/
theorem wordCoeff_mul_eq_of_direct {Z : Type*} {H : Z → List Z → Prop} (hH : ∀ z, H z [z])
    {deg : B → ℕ} {d : A → FreeAlgebra Coefficient A} {d' : B → FreeAlgebra Coefficient B}
    {F : FreeAlgebra Coefficient A →ₐ[Coefficient] FreeAlgebra Coefficient B} {f : A → Z}
    {g : B → Z} (hf : f.Injective) (hg : g.Injective)
    (hd : ∀ a v, wordCoeff v (d a) ≠ 0 → H (f a) (v.map f) ∧ v ≠ [a])
    (hd' : ∀ b v, wordCoeff v (d' b) ≠ 0 → H (g b) (v.map g) ∧ (v.map deg).sum < deg b)
    (hF : ∀ a v, wordCoeff v (F (FreeAlgebra.ι Coefficient a)) ≠ 0 → H (f a) (v.map g)) {a : A}
    {b : B} (hab : f a = g b)
    (h : F (d a) = signedDer deg d' (F (FreeAlgebra.ι Coefficient a))) {w : List A} {w' : List B}
    (hw : w.map f = w'.map g)
    (hdir : ∀ v u, H (f a) v → List.Forall₂ H v u → u.flatten = w.map f →
      v = [f a] ∨ v = w.map f) :
    wordCoeff w (d a) * wordCoeff w' (F (w.map (FreeAlgebra.ι Coefficient)).prod) =
      wordCoeff [b] (F (FreeAlgebra.ι Coefficient a)) * wordCoeff w' (d' b) := by
  have h1 := apply_eq_wordCoeff_mul (wordCoeff w' ∘ₗ F.toLinearMap) (d a) w fun v hv hv' => by
    obtain ⟨u, hu, hu'⟩ := exists_of_wordCoeff_map_ne_zero F hv'
    have h2 : List.Forall₂ H (v.map f) (u.map (List.map g)) :=
      List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (hu.imp hF))
    obtain h3 | h3 := hdir _ _ (hd a v hv).1 h2 (by rw [← List.map_flatten, hu', hw])
    · exact absurd (List.map_injective_iff.2 hf h3) (hd a v hv).2
    · exact List.map_injective_iff.2 hf h3
  have h2 := apply_eq_wordCoeff_mul (wordCoeff w' ∘ₗ signedDer deg d')
    (F (FreeAlgebra.ι Coefficient a)) [b] fun v hv hv' => by
    obtain ⟨v₁, c, v₂, u, rfl, rfl, hu⟩ := exists_of_wordCoeff_signedDer_ne_zero hv'
    have h3 (v : List B) : List.Forall₂ H (v.map g) (v.map fun b => [g b]) :=
      List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun b _ =>
        hH _))
    have h0 (v : List B) : (v.map fun b => [g b]).flatten = v.map g := by
      rw [← List.flatMap_def, List.map_eq_flatMap]
    have h4 : List.Forall₂ H ((v₁ ++ c :: v₂).map g)
        (v₁.map (fun b => [g b]) ++ u.map g :: v₂.map fun b => [g b]) := by
      rw [List.map_append, List.map_cons]
      exact List.rel_append (h3 v₁) (.cons (hd' c u hu).1 (h3 v₂))
    obtain h5 | h5 := hdir _ _ (hF a _ hv) h4 (by simp [hw, h0])
    · exact List.map_injective_iff.2 hg (h5.trans (by rw [hab]; rfl))
    · rw [hw] at h5
      have h6 := congrArg (fun l => (l.map deg).sum) (List.map_injective_iff.2 hg h5)
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h6
      have := (hd' c u hu).2
      omega
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, List.map_singleton,
    List.prod_singleton, signedDer_ι] at h1 h2
  rw [← h1, h, h2]

end KnotContact

end
