/-
Multiplicities of the shifted identities in products of divided powers at a top weight.
-/
import Canon.Lemmas.FoamCategories.Comparison.BulletScalars
import Canon.Lemmas.FoamCategories.Comparison.DiagramForms
import Canon.Lemmas.FoamCategories.Comparison.ScalarComparison
import Canon.Lemmas.FurtherTheory.FoamComparison.Shift

/-!
# The polynomials of products of divided powers

At a top weight every product of divided powers is, after the weights outside the range are killed,
a sum of shifts of the identity.  The numbers of these shifts are the coefficients of a Laurent
polynomial, and the foams to a shift of the identity count them.

* `FurtherTheory.FoamComparison.finrank_foamsTo`: **the foams count the shifts**.
* `FurtherTheory.FoamComparison.exists_wordPolynomial`: **the polynomials of the products**, which
  do not see exponents that are zero.
-/

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody FoamCat LaurentPolynomial
  QuantumGroup

noncomputable section

universe u v w u'

namespace FurtherTheory.FoamComparison

/-- A contravariant functor that is a line at one member of a family and zero at the others counts
how often an object contains this member. -/
theorem finrank_obj_of_hasMultiplicity {C : Type u'} [Category.{v} C] [Preadditive C] {k : Type u}
    [Field k] (F : Cᵒᵖ ⥤ ModuleCat.{w} k) [F.Additive] {Y : ℤ → C} {t₀ : ℤ}
    (h₁ : Nonempty (k ≃ₗ[k] F.obj (Opposite.op (Y t₀))))
    (h₀ : ∀ t, t ≠ t₀ → Subsingleton (F.obj (Opposite.op (Y t)))) {X : C}
    {P : LaurentPolynomial ℤ} (hX : HasMultiplicity Y X P) :
    FiniteDimensional k (F.obj (Opposite.op X)) ∧
      (Module.finrank k (F.obj (Opposite.op X)) : ℤ) = P.coeff t₀ := by
  classical
  obtain ⟨M, _, _, d, ⟨D⟩, rfl⟩ := hX
  have hl : ∀ y, ∑ a, F.map (D.proj a).op (F.map (D.incl a).op y) = y := fun y => by
    have h := congrArg (fun f => F.map f.op y) D.sum_proj_incl
    simpa [op_sum, F.map_sum] using h
  have hr : ∀ a b (y : F.obj (Opposite.op (Y (d b)))),
      F.map (D.incl a).op (F.map (D.proj b).op y) = F.map (D.incl a ≫ D.proj b).op y :=
    fun a b y => by simp
  let e : F.obj (Opposite.op X) ≃ₗ[k] ∀ a, F.obj (Opposite.op (Y (d a))) :=
    LinearEquiv.ofLinearMap (LinearMap.pi fun a => (F.map (D.incl a).op).hom)
      (∑ a, (F.map (D.proj a).op).hom ∘ₗ LinearMap.proj a)
      (LinearMap.ext fun f => funext fun a => by
        have h : ∀ b, F.map (D.incl a).op (F.map (D.proj b).op (f b)) =
            if b = a then f a else 0 := fun b => by
          rw [hr]
          split_ifs with hb
          · subst hb
            rw [D.incl_proj_self b (Finset.mem_univ _), op_id, F.map_id]
            rfl
          · rw [D.incl_proj_of_ne a (Finset.mem_univ _) b (Finset.mem_univ _) (Ne.symm hb),
              Limits.op_zero, F.map_zero]
            rfl
        have hs : ∑ b, F.map (D.incl a).op (F.map (D.proj b).op (f b)) = f a := by
          rw [Finset.sum_congr rfl fun b _ => h b, Finset.sum_ite_eq' Finset.univ a,
            if_pos (Finset.mem_univ a)]
        simpa using hs)
      (LinearMap.ext fun y => by simpa using hl y)
  have hd : ∀ a, FiniteDimensional k (F.obj (Opposite.op (Y (d a)))) ∧
      Module.finrank k (F.obj (Opposite.op (Y (d a)))) = if d a = t₀ then 1 else 0 := fun a => by
    split_ifs with h
    · rw [h]
      exact ⟨h₁.some.finiteDimensional, h₁.some.finrank_eq.symm.trans (Module.finrank_self k)⟩
    · have := h₀ _ h
      exact ⟨inferInstance, Module.finrank_zero_of_subsingleton⟩
  have := fun a => (hd a).1
  refine ⟨e.symm.finiteDimensional, ?_⟩
  rw [e.finrank_eq, Module.finrank_pi_fintype, sum_T_apply,
    Finset.sum_congr rfl fun a _ => (hd a).2, Finset.card_filter]

variable {k : Type u} [Field k] {n m : ℕ} {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}

/-- The foams from the image of an object to `q^j 1` count the shifts by `-j` in it. -/
theorem finrank_foamsTo (h : IsFoamation n Φ) {lam : Fin m → ℤ} (hb : IsBounded n lam)
    (hs : HasScalarEnd k n (eraseZeros (labels lam))) (j : ℤ)
    {X : killedWeight (k := k) n lam ⟶ killedWeight n lam} {P : LaurentPolynomial ℤ}
    (hX : HasMultiplicity (fun t => killedWord (k := k) n [] lam lam rfl t) X P) :
    FiniteDimensional k ((h.foamsTo lam j).obj (Opposite.op X)) ∧
      (Module.finrank k ((h.foamsTo lam j).obj (Opposite.op X)) : ℤ) = P.coeff (-j) :=
  finrank_obj_of_hasMultiplicity (h.foamsTo lam j) (h.nonempty_foamsTo_unit hb hs j)
    (fun t ht => h.subsingleton_foamsTo_unit hb hs j t ht) hX

/-- Divided powers of exponent zero are the identity. -/
theorem nonempty_toKilled_zero_powers (e : List (ℤˣ × Fin (m - 1) × ℕ)) (he : ∀ x ∈ e, x.2.2 = 0)
    (lam : Fin m → ℤ) (h : lam + Udot.wtDiv (glRoot m) e = lam) :
    Nonempty ((toKilled (k := k) n lam lam).obj (glDivPowObj e lam lam h 0) ≅
      killedWord (k := k) n [] lam lam rfl 0) := by
  let _ := U.grading k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
    (glCartan m) (fun i j => (ReductiveDatum.gl m).coroot_root i j) (fun i => glQ_self k i)
    (glQ_isWeightedHomogeneous k)
  exact nonempty_killed_iso_of_wordMultiplicity (k := k)
    (h := (ReductiveDatum.gl m).coroot) (Q := glQ k m) (c := glBubble k m) (C := glCartan m)
    (hα := fun i j => (ReductiveDatum.gl m).coroot_root i j) (hQ0 := fun i => glQ_self k i)
    (hQ := glQ_isWeightedHomogeneous k) {nu | ¬ IsBounded n nu} (glQ_eq_rename_swap k)
    (isUnit_coeff_glQ k) e h (fun _ => by
      have h1 : plainWord e = [] := List.flatMap_eq_nil_iff.2 fun x hx => by
        rw [he x hx, List.replicate_zero]
      have h2 : (e.map fun l =>
          QuantumGroup.qFactorial (colourVar (glCartan m) l.2.1) l.2.2).prod = 1 :=
        List.prod_eq_one fun y hy => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
          simp [he x hx, QuantumGroup.qFactorial]
      rw [h1, h2]
      exact WordMultiplicity.nil (glKilledUnit k n lam))

/-- Divided powers of exponent zero can be left out of a product. -/
theorem nonempty_toKilled_divPow_insert (u e v : List (ℤˣ × Fin (m - 1) × ℕ))
    (he : ∀ x ∈ e, x.2.2 = 0) (lam mu : Fin m → ℤ)
    (h : lam + Udot.wtDiv (glRoot m) (u ++ (e ++ v)) = mu)
    (h' : lam + Udot.wtDiv (glRoot m) (u ++ v) = mu) :
    Nonempty ((toKilled (k := k) n lam mu).obj (glDivPowObj (u ++ (e ++ v)) lam mu h 0) ≅
      (toKilled (k := k) n lam mu).obj (glDivPowObj (u ++ v) lam mu h' 0)) := by
  have he0 : Udot.wtDiv (glRoot m) e = 0 := by
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    simp [he x hx]
  obtain ⟨nu, hv⟩ : ∃ nu, lam + Udot.wtDiv (glRoot m) v = nu := ⟨_, rfl⟩
  have hnu : nu + Udot.wtDiv (glRoot m) e = nu := by rw [he0, add_zero]
  have hnil : nu + Udot.wtDiv (glRoot m) [] = nu := by simp [Udot.wtDiv]
  have hu : nu + Udot.wtDiv (glRoot m) u = mu := by
    rw [← hv, ← h']
    simp [Udot.wtDiv]
    abel
  obtain ⟨f⟩ := nonempty_toKilled_zero_powers (k := k) (n := n) e he nu hnu
  obtain ⟨g⟩ := nonempty_toKilled_zero_powers (k := k) (n := n) [] (by simp) nu hnil
  have key : ∀ (z : List (ℤˣ × Fin (m - 1) × ℕ)) (hz : nu + Udot.wtDiv (glRoot m) z = nu)
      (hzv : lam + Udot.wtDiv (glRoot m) (u ++ (z ++ v)) = mu), Nonempty
      (((toKilled (k := k) n lam nu).obj (glDivPowObj v lam nu hv 0) ≫
        (toKilled n nu nu).obj (glDivPowObj z nu nu hz 0)) ≫
          (toKilled n nu mu).obj (glDivPowObj u nu mu hu 0) ≅
        (toKilled (k := k) n lam mu).obj (glDivPowObj (u ++ (z ++ v)) lam mu hzv 0)) := by
    intro z hz hzv
    obtain ⟨e₁⟩ := nonempty_toKilled_divPow_comp (k := k) (n := n) v z lam nu nu hv hz
      (by rw [← hz, ← hv]; simp [Udot.wtDiv]; abel) 0 0
    obtain ⟨e₂⟩ := nonempty_toKilled_divPow_comp (k := k) (n := n) (z ++ v) u lam nu mu
      (by rw [← hz, ← hv]; simp [Udot.wtDiv]; abel) hu hzv 0 0
    exact ⟨whiskerRightIso e₁ _ ≪≫ e₂⟩
  obtain ⟨e₁⟩ := key e hnu h
  obtain ⟨e₂⟩ := key [] hnil h'
  exact ⟨e₁.symm ≪≫ whiskerRightIso (whiskerLeftIso _ (f ≪≫ g.symm)) _ ≪≫ e₂⟩

/-- At a top weight the products of divided powers have multiplicities in the shifts of the
identity, which do not see exponents that are zero. -/
theorem exists_wordPolynomial {lam : Fin m → ℤ} (h0 : UnitSurvives k n lam)
    (htop : ∀ i : Fin (m - 1), ¬ IsBounded n (act (glRoot m) (1, i) lam)) :
    ∃ M : List (ℤˣ × ℕ × ℕ) → LaurentPolynomial ℤ,
      (∀ w (hw : lam + Udot.wtDiv (glRoot m) (nodeWord m w) = lam) (t : ℤ),
        HasMultiplicity (fun t => killedWord (k := k) n [] lam lam rfl t)
          ((toKilled (k := k) n lam lam).obj (glDivPowObj (nodeWord m w) lam lam hw t))
          (T t * M w)) ∧
      ∀ u e v, (∀ x ∈ e, x.2.2 = 0) → M (u ++ (e ++ v)) = M (u ++ v) := by
  classical
  have hP := fun w (hw : lam + Udot.wtDiv (glRoot m) (nodeWord m w) = lam) =>
    exists_hasMultiplicity_of_top h0 htop (glDivPowObj (nodeWord m w) lam lam hw 0)
  let M : List (ℤˣ × ℕ × ℕ) → LaurentPolynomial ℤ := fun w =>
    if hw : lam + Udot.wtDiv (glRoot m) (nodeWord m w) = lam then (hP w hw).choose else 0
  have hM : ∀ w (hw : lam + Udot.wtDiv (glRoot m) (nodeWord m w) = lam),
      HasMultiplicity (fun t => killedWord (k := k) n [] lam lam rfl t)
        ((toKilled (k := k) n lam lam).obj (glDivPowObj (nodeWord m w) lam lam hw 0)) (M w) :=
    fun w hw => by
      simp only [M, dif_pos hw]
      exact (hP w hw).choose_spec
  refine ⟨M, fun w hw t => ?_, fun u e v he => ?_⟩
  · obtain ⟨f⟩ := nonempty_killedShift_divPow (k := k) (n := n) (nodeWord m w) lam lam hw 0 t
    have g := (hM w hw).map (killedShiftFunctor n lam lam t) (a := t)
      (Y' := fun t => killedWord (k := k) n [] lam lam rfl t)
      fun b => (nonempty_killedShiftFunctor_unit lam b t).some ≪≫ eqToIso (by rw [add_comm])
    rw [add_zero] at f
    exact g.of_iso f.symm
  · have he' : ∀ x ∈ nodeWord m e, x.2.2 = 0 := fun x hx => by
      obtain ⟨y, hy, hx⟩ := List.mem_filterMap.1 hx
      split_ifs at hx
      · obtain rfl := Option.some_injective _ hx
        exact he y hy
    have h1 : nodeWord m (u ++ (e ++ v)) = nodeWord m u ++ (nodeWord m e ++ nodeWord m v) := by
      rw [nodeWord_append, nodeWord_append]
    have h2 : nodeWord m (u ++ v) = nodeWord m u ++ nodeWord m v := nodeWord_append m u v
    have hwt : Udot.wtDiv (glRoot m) (nodeWord m (u ++ (e ++ v))) =
        Udot.wtDiv (glRoot m) (nodeWord m (u ++ v)) := by
      have he0 : Udot.wtDiv (glRoot m) (nodeWord m e) = 0 := by
        refine List.sum_eq_zero fun y hy => ?_
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        simp [he' x hx]
      rw [h1, h2]
      simp only [Udot.wtDiv, List.map_append, List.sum_append] at he0 ⊢
      rw [he0, zero_add]
    by_cases hw : lam + Udot.wtDiv (glRoot m) (nodeWord m (u ++ v)) = lam
    · have hw' := (congrArg (lam + ·) hwt).trans hw
      refine HasMultiplicity.unique (isTriangular_killedUnit lam) h0 (hM _ hw') ?_
      have g := hM _ hw
      revert hw' g
      generalize M (u ++ v) = P
      rw [h1]
      revert hw
      rw [h2]
      intro hw hw' g
      obtain ⟨f⟩ := nonempty_toKilled_divPow_insert (k := k) (n := n) _ _ _ he' lam lam hw' hw
      exact g.of_iso f
    · simp only [M, dif_neg hw, dif_neg fun h => hw ((congrArg (lam + ·) hwt).symm.trans h)]

end FurtherTheory.FoamComparison
