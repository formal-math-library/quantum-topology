/-
Signs of finite families of operators.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Border

/-!
# Signs of families

A finite family of operators is an operator between the products of the spaces, and its sign is the
product of the signs.  The same holds for operators with conditions and further unknowns, which are
given by such families on spaces isomorphic to the products.

## Main results

* `FurtherProofs.PropertyP.piMap_mem_approximable`: limits of operators of finite rank.
* `FurtherProofs.PropertyP.complexSign_piMap`: the sign of a family.
* `FurtherProofs.PropertyP.border_eq_sigma`,
  `FurtherProofs.PropertyP.complexSign_border_sigma`: the same with conditions and unknowns.
-/

open ContinuousLinearMap (piMap)

namespace FurtherProofs.PropertyP

variable {α : Type*} [Fintype α] {E F : α → Type*} [∀ a, NormedAddCommGroup (E a)]
  [∀ a, NormedSpace ℝ (E a)] [∀ a, NormedAddCommGroup (F a)] [∀ a, NormedSpace ℝ (F a)]
  {J : ∀ a, E a →L[ℝ] E a} {J' : ∀ a, F a →L[ℝ] F a} {S T P : ∀ a, E a →L[ℝ] F a}

omit [Fintype α] in
theorem isInvertible_piMap (h : ∀ a, (T a).IsInvertible) : (piMap T).IsInvertible := by
  choose e he using h
  exact ⟨.piCongrRight e, by ext x a; simp [← he]⟩

/-- Families of limits of operators of finite rank. -/
theorem piMap_mem_approximable (h : ∀ a, T a ∈ approximable (E a) (F a)) :
    piMap T ∈ approximable (∀ a, E a) (∀ a, F a) := by
  classical
  have h1 : piMap T = ∑ a, .single ℝ F a ∘L T a ∘L .proj a := by
    ext x a
    simp
  rw [h1]
  exact sum_mem fun a _ => comp_mem_approximable _ (mem_approximable_comp (h a) _)

private theorem signOneAdd_piMap {K : ∀ a, E a →L[ℝ] E a} (hK : ∀ a, K a ∈ approximable (E a) (E a))
    (hK' : ∀ a, (.id ℝ (E a) + K a : E a →L[ℝ] E a).IsInvertible) :
    signOneAdd (piMap K) = ∏ a, signOneAdd (K a) := by
  classical
  let L : Finset α → ∀ a, E a →L[ℝ] E a := fun s a => if a ∈ s then K a else 0
  have h1 : ∀ s, piMap (L s) ∈ approximable (∀ a, E a) (∀ a, E a) := fun s =>
    piMap_mem_approximable fun a => by
      by_cases ha : a ∈ s <;> simp [L, ha, hK a]
  have h2 : ∀ s, (.id ℝ (∀ a, E a) + piMap (L s) : (∀ a, E a) →L[ℝ] ∀ a, E a).IsInvertible :=
    fun s => isInvertible_piMap (T := fun a => .id ℝ (E a) + L s a) fun a => by
      by_cases ha : a ∈ s
      · simp [L, ha, hK' a]
      · simp only [L, if_neg ha, add_zero]
        exact ⟨.refl ℝ (E a), rfl⟩
  have h3 : ∀ a, signOneAdd (piMap (L {a})) = signOneAdd (K a) := fun a => by
    have h4 : piMap (L {a}) = (.single ℝ E a ∘L K a) ∘L .proj a := by
      ext x b
      rcases eq_or_ne b a with rfl | hb
      · simp [L]
      · simp [L, hb]
    have h5 : K a = .proj a ∘L .single ℝ E a ∘L K a := by
      ext x
      simp
    have h6 := h2 {a}
    rw [h4] at h6 ⊢
    rw [signOneAdd_comp_comm (comp_mem_approximable _ (hK a)) h6 (h5 ▸ hK' a), ← h5]
  have h4 : ∀ s, signOneAdd (piMap (L s)) = ∏ a ∈ s, signOneAdd (K a) := fun s => by
    refine s.induction_on ?_ fun a s ha hs => ?_
    · have h5 : piMap (L ∅) = 0 := by
        ext x b
        simp [L]
      rw [h5, signOneAdd_zero, Finset.prod_empty]
    · have h5 : piMap (L (insert a s)) =
          piMap (L {a}) + piMap (L s) + piMap (L {a}) ∘L piMap (L s) := by
        ext x b
        rcases eq_or_ne b a with rfl | hb
        · simp [L, ha]
        · simp [L, hb]
      rw [h5, signOneAdd_mul (h1 _) (h2 _) (h1 _) (h2 _), h3, hs, Finset.prod_insert ha]
  rw [← h4]
  congr 2
  funext a
  simp [L]

theorem relSign_piMap (hS : ∀ a, (S a).IsInvertible) (hT : ∀ a, (T a).IsInvertible)
    (h : ∀ a, T a - S a ∈ approximable (E a) (F a)) :
    relSign (piMap S) (piMap T) = ∏ a, relSign (S a) (T a) := by
  have h1 : (piMap S).inverse ∘L (piMap T - piMap S) =
      piMap fun a => (S a).inverse ∘L (T a - S a) := by
    ext x a
    refine congrFun ((isInvertible_piMap hS).injective (a₂ := fun a => (S a).inverse
      (T a (x a) - S a (x a))) ?_) a
    simp only [ContinuousLinearMap.comp_apply, (isInvertible_piMap hS).self_apply_inverse]
    funext b
    simp [(hS b).self_apply_inverse]
  rw [relSign, h1, signOneAdd_piMap (fun a => comp_mem_approximable _ (h a)) fun a =>
    isInvertible_id_add (hS a) (hT a)]
  rfl

theorem IsComplexIso.piMap (h : ∀ a, IsComplexIso (J a) (J' a) (P a)) :
    IsComplexIso (piMap J) (piMap J') (piMap P) where
  isInvertible := isInvertible_piMap fun a => (h a).isInvertible
  comm := by
    ext x a
    exact DFunLike.congr_fun (h a).comm (x a)

theorem IsAlmostComplex.piMap (h : ∀ a, IsAlmostComplex (J a) (J' a) (T a)) :
    IsAlmostComplex (piMap J) (piMap J') (piMap T) :=
  piMap_mem_approximable h

omit [Fintype α] in
theorem piMap_comp_self (hJ : ∀ a, J a ∘L J a = -.id ℝ (E a)) :
    piMap J ∘L piMap J = -.id ℝ (∀ a, E a) := by
  ext x a
  exact DFunLike.congr_fun (hJ a) (x a)

/-- **The sign of a family** is the product of the signs. -/
theorem complexSign_piMap [∀ a, CompleteSpace (E a)] (hJ : ∀ a, J a ∘L J a = -.id ℝ (E a))
    (hJ' : ∀ a, J' a ∘L J' a = -.id ℝ (F a)) (hT : ∀ a, (T a).IsInvertible)
    (h : ∀ a, IsAlmostComplex (J a) (J' a) (T a)) :
    complexSign (piMap J) (piMap J') (piMap T) = ∏ a, complexSign (J a) (J' a) (T a) := by
  choose P hP hPT using fun a => (h a).exists_isComplexIso (hJ a) (hJ' a) (hT a)
  have h1 : piMap T - piMap P ∈ approximable (∀ a, E a) (∀ a, F a) := piMap_mem_approximable hPT
  rw [complexSign_eq_relSign (piMap_comp_self hJ) (.piMap hP) (isInvertible_piMap hT) h1,
    relSign_piMap (fun a => (hP a).isInvertible) hT hPT]
  exact Finset.prod_congr rfl fun a _ =>
    (complexSign_eq_relSign (hJ a) (hP a) (hT a) (hPT a)).symm

section Border

variable {X Y V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {ι : α → Type*} {ι' : Type*}

omit [Fintype α] in
/-- A product of spaces with further unknowns is a space with further unknowns. -/
def sigmaProd (T : X ≃L[ℝ] ∀ a, E a) (f : (Σ a, ι a) ≃ ι') (W : Type*) [NormedAddCommGroup W]
    [NormedSpace ℝ W] : (X × (ι' → W)) ≃L[ℝ] ∀ a, E a × (ι a → W) :=
  .equivOfInverse (.pi fun a => (.proj a ∘L T.toContinuousLinearMap ∘L .fst ℝ X (ι' → W)).prod
      (.pi fun i => .proj (f ⟨a, i⟩) ∘L .snd ℝ X (ι' → W)))
    ((T.symm.toContinuousLinearMap ∘L .pi fun a => .fst ℝ (E a) (ι a → W) ∘L .proj a).prod
      (.pi fun i => .proj (f.symm i).2 ∘L .snd ℝ (E (f.symm i).1) (ι (f.symm i).1 → W) ∘L
        .proj (f.symm i).1))
    (fun z => Prod.ext (T.symm_apply_apply z.1)
      (funext fun i => congrArg z.2 (f.apply_symm_apply i)))
    fun z => funext fun a => Prod.ext (congrFun (T.apply_symm_apply fun a => (z a).1) a)
      (funext fun i => congrArg (fun p : Σ a, ι a => (z p.1).2 p.2) (f.symm_apply_apply ⟨a, i⟩))

variable [∀ a, Fintype (ι a)] [Fintype ι'] {T : X ≃L[ℝ] ∀ a, E a} {S : Y ≃L[ℝ] ∀ a, F a}
  {f : (Σ a, ι a) ≃ ι'} {D : X →L[ℝ] Y} {l : X →L[ℝ] ι' → V} {m : (ι' → W) →L[ℝ] ι' → V}
  {D' : ∀ a, E a →L[ℝ] F a} {l' : ∀ a, E a →L[ℝ] ι a → V} {m' : ∀ a, (ι a → W) →L[ℝ] ι a → V}
  (hD : ∀ x a, S (D x) a = D' a (T x a)) (hl : ∀ x a i, l x (f ⟨a, i⟩) = l' a (T x a) i)
  (hm : ∀ w a i, m w (f ⟨a, i⟩) = m' a (fun i => w (f ⟨a, i⟩)) i)

include hD hl hm

omit [Fintype α] in
/-- A family of operators with conditions as one operator. -/
theorem border_eq_sigma :
    border D l m = (sigmaProd S f V).symm.toContinuousLinearMap ∘L
      piMap (fun a => border (D' a) (l' a) (m' a)) ∘L (sigmaProd T f W).toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun z => (sigmaProd S f V).injective (Eq.trans ?_
    ((sigmaProd S f V).apply_symm_apply _).symm)
  exact funext fun a => Prod.ext (hD z.1 a) (funext fun i => congrArg₂ (· + ·) (hl z.1 a i)
    (hm z.2 a i))

omit [Fintype α] in
/-- A family of operators with conditions is an isomorphism if they are. -/
theorem isInvertible_border_sigma (h : ∀ a, (border (D' a) (l' a) (m' a)).IsInvertible) :
    (border D l m).IsInvertible := by
  rw [border_eq_sigma hD hl hm]
  exact .comp ⟨_, rfl⟩ ((isInvertible_piMap h).comp ⟨_, rfl⟩)

variable {K : X →L[ℝ] X} {K' : Y →L[ℝ] Y} {k : W →L[ℝ] W} {k' : V →L[ℝ] V}

omit hl hm [Fintype α] [∀ a, Fintype (ι a)] [Fintype ι'] in
/-- The parts of an operator which is complex linear up to a limit of operators of finite rank. -/
private theorem isAlmostComplex_of_sigma (hK : ∀ x a, T (K x) a = J a (T x a))
    (hK' : ∀ y a, S (K' y) a = J' a (S y a)) (h : IsAlmostComplex K K' D) (a : α) :
    IsAlmostComplex (J a) (J' a) (D' a) := by
  classical
  have h1 : D' a ∘L J a - J' a ∘L D' a = (.proj a ∘L S.toContinuousLinearMap) ∘L
      ((D ∘L K - K' ∘L D) ∘L T.symm.toContinuousLinearMap ∘L .single ℝ E a) := by
    ext x
    simp [hD, hK, hK']
  rw [IsAlmostComplex, h1]
  exact comp_mem_approximable _ (mem_approximable_comp h _)

/-- **The sign of a family of operators with conditions** is the product of the signs. -/
theorem complexSign_border_sigma [∀ a, CompleteSpace (E a)] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ W] (hJ : ∀ a, J a ∘L J a = -.id ℝ (E a))
    (hJ' : ∀ a, J' a ∘L J' a = -.id ℝ (F a)) (hk : k ∘L k = -.id ℝ W) (hk' : k' ∘L k' = -.id ℝ V)
    (hK : ∀ x a, T (K x) a = J a (T x a)) (hK' : ∀ y a, S (K' y) a = J' a (S y a))
    (hD' : IsAlmostComplex K K' D) (h : ∀ a, (border (D' a) (l' a) (m' a)).IsInvertible) :
    complexSign (K.prodMap (piMap fun _ => k)) (K'.prodMap (piMap fun _ => k')) (border D l m) =
      ∏ a, complexSign ((J a).prodMap (piMap fun _ => k)) ((J' a).prodMap (piMap fun _ => k'))
        (border (D' a) (l' a) (m' a)) := by
  have := FiniteDimensional.complete ℝ W
  have hC : IsComplexIso (K.prodMap (piMap fun _ => k))
      (piMap fun a => (J a).prodMap (piMap fun _ => k)) (sigmaProd T f W).toContinuousLinearMap :=
    ⟨⟨_, rfl⟩, ContinuousLinearMap.ext fun z => funext fun a => Prod.ext (hK z.1 a) rfl⟩
  have hC' : IsComplexIso (K'.prodMap (piMap fun _ => k'))
      (piMap fun a => (J' a).prodMap (piMap fun _ => k')) (sigmaProd S f V).toContinuousLinearMap :=
    ⟨⟨_, rfl⟩, ContinuousLinearMap.ext fun z => funext fun a => Prod.ext (hK' z.1 a) rfl⟩
  have h1 : ∀ a, ((J a).prodMap (piMap fun _ : ι a => k)) ∘L
      ((J a).prodMap (piMap fun _ => k)) = -.id ℝ _ := fun a =>
    prodMap_comp_self (hJ a) (piMap_comp_self fun _ => hk)
  have h2 : ∀ a, ((J' a).prodMap (piMap fun _ : ι a => k')) ∘L
      ((J' a).prodMap (piMap fun _ => k')) = -.id ℝ _ := fun a =>
    prodMap_comp_self (hJ' a) (piMap_comp_self fun _ => hk')
  have h3 := fun a => (isAlmostComplex_of_sigma hD hK hK' hD' a).border (piMap fun _ => k)
    (piMap fun _ => k') (l' a) (m' a)
  have h4 := hC'.inverse
  rw [ContinuousLinearMap.inverse_equiv] at h4
  rw [border_eq_sigma hD hl hm, complexSign_comp (piMap_comp_self h1) (piMap_comp_self h2) h4 hC
    (isInvertible_piMap h) (.piMap h3), complexSign_piMap h1 h2 h h3]

end Border

end FurtherProofs.PropertyP
