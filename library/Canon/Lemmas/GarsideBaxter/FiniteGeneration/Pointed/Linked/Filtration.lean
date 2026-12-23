import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Linked.Basis
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Degree
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.CharZero.Defs
import Mathlib.LinearAlgebra.FreeAlgebra

/-!
# The filtration of the linked algebra by the length of words

Different components commute up to a scalar and shorter words, since a linking relation has no
term of degree one or more.  In characteristic zero an eigenvector of all scalings is homogeneous
in the length, and so the span of the shorter words is that of the basis elements of smaller
height.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Pointed.Linking.lower`: the span of the shorter words.
* `GarsideBaxter.FiniteGeneration.Pointed.Linking.ComponentBases.height`: the height of an
  exponent.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.Linking.swap_mem_lower`: components commute in the
  graded algebra.
* `GarsideBaxter.FiniteGeneration.Pointed.Linking.ComponentBases.lower_le_span`: the filtration in
  the basis.
-/

noncomputable section

open FreeAlgebra Submodule

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {k ι : Type*} [Field k]

/-- An eigenvector of the scaling by two is homogeneous. -/
theorem mem_freeLength_of_scaleHom [CharZero k] {u : FreeAlgebra k ι} {h : ℕ}
    (hu : scaleHom (fun _ => (2 : k)) u = (2 : k) ^ h • u) : u ∈ freeLength k h := by
  have hb : ∀ w, FreeAlgebra.basisFreeMonoid k ι w = wordProd (FreeMonoid.toList w) := fun w => by
    simp [FreeAlgebra.basisFreeMonoid, wordProd, equivMonoidAlgebraFreeMonoid,
      FreeMonoid.lift_apply]
  set b := FreeAlgebra.basisFreeMonoid k ι
  have hc : ∀ v w, b.repr (scaleHom (fun _ => (2 : k)) v) w =
      (2 : k) ^ (FreeMonoid.toList w).length * b.repr v w := by
    intro v w
    suffices e : (b.coord w).comp (scaleHom fun _ => (2 : k)).toLinearMap =
        (2 : k) ^ (FreeMonoid.toList w).length • b.coord w from LinearMap.congr_fun e v
    refine b.ext fun w' => ?_
    have e' : scaleHom (fun _ => (2 : k)) (b w') =
        (2 : k) ^ (FreeMonoid.toList w').length • b w' := by
      rw [hb, scaleHom_wordProd]
      simp
    rcases eq_or_ne w' w with rfl | hne
    · simp [e']
    · simp [e', hne]
  have hmem : ∀ w, b.repr u w ≠ 0 → (FreeMonoid.toList w).length = h := fun w hw => by
    have e := hc u w
    rw [hu, map_smul, Finsupp.smul_apply, smul_eq_mul] at e
    have e' : ((2 ^ (FreeMonoid.toList w).length : ℕ) : k) = ((2 ^ h : ℕ) : k) := by
      push_cast
      exact (mul_right_cancel₀ hw e).symm
    exact Nat.pow_right_injective le_rfl (Nat.cast_injective e')
  rw [← b.linearCombination_repr u, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun w hw => smul_mem _ _ ?_
  rw [hb]
  exact subset_span ⟨_, hmem w (Finsupp.mem_support_iff.1 hw), rfl⟩

namespace Linking

variable {Γ : Type*} [CommGroup Γ] [DecidableEq ι] {D : Datum k Γ ι} (S : Linking D) (n : ℕ)

/-- The group moves past a word by its scaling. -/
theorem group_mul_lift (μ : Γ) (u : FreeAlgebra k ι) : S.group n μ * lift k (S.gen n) u =
    lift k (S.gen n) (scaleHom (fun i => (D.χ i μ : k)) u) * S.group n μ := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp only [AlgHom.commutes, Algebra.commutes]
  | grade1 j =>
    rw [lift_ι_apply, scaleHom_ι, map_smul, lift_ι_apply, (S.isRealisation n).K_mul, smul_mul_assoc]
  | mul a b ha hb => simp only [map_mul, ← mul_assoc, ha]; simp only [mul_assoc, hb]
  | add a b ha hb => simp only [map_add, mul_add, add_mul, ha, hb]

/-- The span of the words of length below `h`, times the group. -/
def lower (h : ℕ) : Submodule k (S.LinkedAlgebra n) :=
  span k ((fun p : List ι × Γ => lift k (S.gen n) (wordProd p.1) * S.group n p.2) ''
    {p | p.1.length < h})

/-- A shorter word times a group element. -/
theorem wordProd_mul_group_mem_lower {h : ℕ} {w : List ι} (μ : Γ) (hw : w.length < h) :
    lift k (S.gen n) (wordProd w) * S.group n μ ∈ S.lower n h :=
  subset_span ⟨(w, μ), hw, rfl⟩

variable {S n}

/-- The filtration is multiplicative. -/
theorem mul_mem_lower {h h' h'' : ℕ} {a b : S.LinkedAlgebra n} (ha : a ∈ S.lower n h)
    (hb : b ∈ S.lower n h') (hh : h + h' ≤ h'' + 1) : a * b ∈ S.lower n h'' := by
  have hab := Submodule.mul_mem_mul ha hb
  rw [lower, lower, span_mul_span] at hab
  refine (span_le.2 ?_) hab
  rintro _ ⟨_, ⟨⟨w, μ⟩, hw, rfl⟩, _, ⟨⟨w', μ'⟩, hw', rfl⟩, rfl⟩
  have hlen : (w ++ w').length < h'' := by
    simp only [Set.mem_ofPred_eq, List.length_append] at hw hw' ⊢
    omega
  change lift k (S.gen n) (wordProd w) * S.group n μ *
    (lift k (S.gen n) (wordProd w') * S.group n μ') ∈ S.lower n h''
  rw [mul_assoc, ← mul_assoc (S.group n μ), group_mul_lift, scaleHom_wordProd, map_smul,
    smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_assoc, ← map_mul (S.group n), ← mul_assoc,
    ← map_mul, ← wordProd_append]
  exact smul_mem _ _ (S.wordProd_mul_group_mem_lower n _ hlen)

/-- A homogeneous element is in the next step of the filtration. -/
theorem lift_mem_lower {h h' : ℕ} {u : FreeAlgebra k ι} (hu : u ∈ freeLength k h) (hh : h < h') :
    lift k (S.gen n) u ∈ S.lower n h' := by
  refine (span_le (p := (S.lower n h').comap (lift k (S.gen n)).toLinearMap)).2 ?_ hu
  rintro _ ⟨w, hw, rfl⟩
  change lift k (S.gen n) (wordProd w) ∈ S.lower n h'
  simpa using S.wordProd_mul_group_mem_lower n 1 (show w.length < h' from hw ▸ hh)

/-- A word is in the next step of the filtration. -/
theorem lift_wordProd_mem_lower {h : ℕ} {w : List ι} (hw : w.length < h) :
    lift k (S.gen n) (wordProd w) ∈ S.lower n h := by
  simpa using S.wordProd_mul_group_mem_lower n 1 hw

/-- A generator is in the second step of the filtration. -/
theorem gen_mem_lower (i : ι) : S.gen n i ∈ S.lower n 2 := by
  simpa [wordProd] using lift_wordProd_mem_lower (S := S) (n := n) (w := [i]) one_lt_two

/-- Different components commute up to scalars and constants. -/
theorem gen_mul_gen_mem_lower {i j : ι} (hij : S.comp i ≠ S.comp j) :
    S.gen n i * S.gen n j - D.braiding i j • (S.gen n j * S.gen n i) ∈ S.lower n 2 := by
  by_cases hi : n ≤ S.comp i
  · simp [(S.isRealisation n).eq_zero i hi]
  by_cases hj : n ≤ S.comp j
  · simp [(S.isRealisation n).eq_zero j hj]
  have hone : ∀ μ, S.group n μ ∈ S.lower n 2 := fun μ => by
    simpa using S.wordProd_mul_group_mem_lower n μ (w := []) (h := 2) two_pos
  have hlow : ∀ (r : k) μ, r • (1 - S.group n μ) ∈ S.lower n 2 := fun r μ =>
    smul_mem _ r (sub_mem (by simpa using hone 1) (hone μ))
  rcases lt_or_gt_of_ne hij with h | h
  · rw [(S.isRealisation n).link i j h (not_le.1 hj)]
    exact hlow _ _
  · have he := (S.isRealisation n).link j i h (not_le.1 hi)
    have e : S.gen n i * S.gen n j - D.braiding i j • (S.gen n j * S.gen n i) =
        (-D.braiding i j) • (S.gen n j * S.gen n i - D.braiding j i • (S.gen n i * S.gen n j)) := by
      rw [neg_smul, smul_sub, smul_smul, S.edge i j hij, one_smul]
      abel
    rw [e, he]
    exact smul_mem _ _ (hlow _ _)

/-- A generator moves past a word of other components in the graded algebra. -/
theorem gen_mul_wordProd_mem_lower (i : ι) (w : List ι) (hw : ∀ j ∈ w, S.comp i ≠ S.comp j) :
    S.gen n i * lift k (S.gen n) (wordProd w) -
      lift k (S.gen n) (scaleHom (D.braiding i) (wordProd w)) * S.gen n i ∈
        S.lower n (w.length + 1) := by
  induction w with
  | nil => simp
  | cons j w ih =>
    have h1 := mul_mem_lower (gen_mul_gen_mem_lower (n := n) (hw j List.mem_cons_self))
      (lift_wordProd_mem_lower (S := S) (n := n) (Nat.lt_succ_self w.length))
      (h'' := (j :: w).length + 1) (by simp only [List.length_cons]; omega)
    have h2 := mul_mem_lower (smul_mem _ (D.braiding i j) (gen_mem_lower (n := n) j))
      (ih fun l hl => hw l (List.mem_cons_of_mem _ hl))
      (h'' := (j :: w).length + 1) (by simp only [List.length_cons]; omega)
    have h3 := add_mem h1 h2
    convert h3 using 1
    simp only [wordProd_cons, map_mul, lift_ι_apply, scaleHom_ι, map_smul, sub_mul, mul_sub,
      smul_mul_assoc, mul_assoc]
    abel

/-- An eigenvector of all scalings of a given degree. -/
def IsEigen (u : FreeAlgebra k ι) (v : ι → ℕ) [Fintype ι] : Prop :=
  ∀ c : ι → k, scaleHom c u = (∏ i, c i ^ v i) • u

variable [Fintype ι]

omit [DecidableEq ι] in
/-- A generator is an eigenvector. -/
theorem isEigen_ι [DecidableEq ι] (i : ι) :
    IsEigen (FreeAlgebra.ι k i) (Pi.single i 1 : ι → ℕ) := fun c => by
  rw [scaleHom_ι, Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

variable [CharZero k]

omit [DecidableEq ι] in
/-- An eigenvector is homogeneous of the total degree. -/
theorem IsEigen.mem_freeLength {u : FreeAlgebra k ι} {v : ι → ℕ} (hu : IsEigen u v) :
    u ∈ freeLength k (∑ i, v i) :=
  mem_freeLength_of_scaleHom (by rw [hu, Finset.prod_pow_eq_pow_sum])

/-- **Eigenvectors of different components commute up to a scalar in the graded algebra.** -/
theorem swap_mem_lower {u u' : FreeAlgebra k ι} {v v' : ι → ℕ} (hu : IsEigen u v)
    (hu' : IsEigen u' v') (hv : ∀ i j, v i ≠ 0 → v' j ≠ 0 → S.comp i ≠ S.comp j) :
    lift k (S.gen n) u * lift k (S.gen n) u' -
      (∏ i, (∏ j, D.braiding i j ^ v' j) ^ v i) • (lift k (S.gen n) u' * lift k (S.gen n) u) ∈
        S.lower n (∑ i, v i + ∑ i, v' i) := by
  classical
  set Φ := lift k (S.gen n)
  set ρ : ι → k := fun i => ∏ j, D.braiding i j ^ v' j
  set e : ι → k := fun i => if v i ≠ 0 then 1 else 0
  set H' := ∑ i, v' i
  have hfix : scaleHom e u = u := by
    rw [hu, Finset.prod_eq_one (fun i _ => ?_), one_smul]
    by_cases hi : v i = 0 <;> simp [e, hi]
  have hswap : ∀ i, v i ≠ 0 →
      S.gen n i * Φ u' - ρ i • (Φ u' * S.gen n i) ∈ S.lower n (H' + 1) := by
    intro i hi
    set d : ι → k := fun j => if S.comp i ≠ S.comp j then 1 else 0
    have hd : scaleHom d u' = u' := by
      rw [hu', Finset.prod_eq_one (fun j _ => ?_), one_smul]
      by_cases hj : v' j = 0
      · rw [hj, pow_zero]
      · simp [d, hv i j hi hj]
    let f : FreeAlgebra k ι →ₗ[k] S.LinkedAlgebra n :=
      LinearMap.mulLeft k (S.gen n i) ∘ₗ Φ.toLinearMap ∘ₗ (scaleHom d).toLinearMap -
        LinearMap.mulRight k (S.gen n i) ∘ₗ Φ.toLinearMap ∘ₗ (scaleHom (D.braiding i)).toLinearMap
          ∘ₗ (scaleHom d).toLinearMap
    have hf : freeLength k H' ≤ (S.lower n (H' + 1)).comap f := span_le.2 fun _ ⟨w, hw, hx⟩ => by
      subst hx
      simp only [SetLike.mem_coe, mem_comap, f, LinearMap.sub_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
        scaleHom_wordProd, map_smul]
      by_cases hw' : ∀ j ∈ w, S.comp i ≠ S.comp j
      · rw [List.prod_eq_one (fun x hx => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
          simp [d, hw' j hj]), one_smul, one_smul]
        have h := gen_mul_wordProd_mem_lower (n := n) i w hw'
        rw [scaleHom_wordProd, map_smul, smul_mul_assoc] at h
        exact hw ▸ h
      · rw [List.prod_eq_zero (List.mem_map.2 ?_)]
        · simp
        · obtain ⟨j, hj⟩ := not_forall.1 hw'
          obtain ⟨hj, hj'⟩ := Classical.not_imp.1 hj
          exact ⟨j, hj, if_neg hj'⟩
    have h := hf hu'.mem_freeLength
    simpa [f, hd, hu' (D.braiding i), smul_mul_assoc] using h
  let g : FreeAlgebra k ι →ₗ[k] S.LinkedAlgebra n :=
    LinearMap.mulRight k (Φ u') ∘ₗ Φ.toLinearMap ∘ₗ (scaleHom e).toLinearMap -
      LinearMap.mulLeft k (Φ u') ∘ₗ Φ.toLinearMap ∘ₗ (scaleHom ρ).toLinearMap ∘ₗ
        (scaleHom e).toLinearMap
  have hword : ∀ w : List ι, (∀ i ∈ w, v i ≠ 0) →
      Φ (wordProd w) * Φ u' - Φ u' * Φ (scaleHom ρ (wordProd w)) ∈
        S.lower n (w.length + H') := by
    intro w hw
    induction w with
    | nil => simp
    | cons i w ih =>
      have h1 := mul_mem_lower (gen_mem_lower (n := n) i)
        (ih fun l hl => hw l (List.mem_cons_of_mem _ hl))
        (h'' := (i :: w).length + H') (by simp only [List.length_cons]; omega)
      have h2 := mul_mem_lower (hswap i (hw i List.mem_cons_self))
        (smul_mem _ ((w.map ρ).prod)
          (lift_wordProd_mem_lower (S := S) (n := n) (Nat.lt_succ_self w.length)))
        (h'' := (i :: w).length + H') (by simp only [List.length_cons]; omega)
      have h3 := add_mem h1 h2
      convert h3 using 1
      simp only [Φ, wordProd_cons, map_mul, lift_ι_apply, scaleHom_ι, scaleHom_wordProd, map_smul,
        sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_sub]
      abel
  have hg : freeLength k (∑ i, v i) ≤ (S.lower n (∑ i, v i + H')).comap g :=
    span_le.2 fun _ ⟨w, hw, hx⟩ => by
      subst hx
      simp only [SetLike.mem_coe, mem_comap, g, LinearMap.sub_apply, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
        scaleHom_wordProd e, map_smul, ← smul_sub]
      by_cases hw' : ∀ i ∈ w, v i ≠ 0
      · exact smul_mem _ _ (hw ▸ hword w hw')
      · rw [List.prod_eq_zero (List.mem_map.2 ?_), zero_smul]
        · exact zero_mem _
        · obtain ⟨i, hi⟩ := not_forall.1 hw'
          obtain ⟨hi, hi'⟩ := Classical.not_imp.1 hi
          exact ⟨i, hi, if_neg hi'⟩
  have h := hg hu.mem_freeLength
  simpa [g, hfix, hu ρ] using h

namespace ComponentBases

variable {σ : Type*} [Fintype σ] (P : ComponentBases S σ)

/-- The height of an exponent. -/
def height : (σ → ℕ) →+ ℕ where
  toFun α := ∑ i, P.weight α i
  map_zero' := by simp
  map_add' α β := by simp [Finset.sum_add_distrib]

omit [CharZero k] in
/-- The height of an exponent as the sum of its degree. -/
theorem height_apply (α : σ → ℕ) : P.height α = ∑ i, P.weight α i := rfl

omit [CharZero k] in
/-- A monomial is an eigenvector. -/
theorem isEigen_mono (α : σ → ℕ) : IsEigen (P.mono α) (P.weight α) := fun c => P.scale_mono c α

omit [CharZero k] in
/-- A product of monomials is an eigenvector. -/
theorem isEigen_word (m : ℕ) (α : σ → ℕ) : IsEigen (P.word m α) (P.weight (P.below m α)) :=
  fun c => P.scaleHom_word c m α

/-- A monomial in the filtration. -/
theorem lift_mono_mem_lower {α : σ → ℕ} {h : ℕ} (hh : P.height α < h) :
    lift k (S.gen n) (P.mono α) ∈ S.lower n h :=
  lift_mem_lower (P.isEigen_mono α).mem_freeLength hh

/-- A product of monomials in the filtration. -/
theorem lift_word_mem_lower {m : ℕ} {α : σ → ℕ} {h : ℕ} (hh : P.height (P.below m α) < h) :
    lift k (S.gen n) (P.word m α) ∈ S.lower n h :=
  lift_mem_lower (P.isEigen_word m α).mem_freeLength hh

/-- In a component, an eigenvector of the scaling by two lies in one height. -/
theorem componentMk_mem_span_height (m : ℕ) {u : FreeAlgebra k ι} {h : ℕ}
    (hu : scaleHom (fun _ => (2 : k)) u = (2 : k) ^ h • u) :
    S.componentMk m u ∈ span k
      ((fun α : P.ExpAt m => S.componentMk m (P.mono α)) '' {α | P.height α = h}) := by
  let b := Module.Basis.mk (P.linearIndependent m) (P.span_eq_top m).ge
  have hb : ∀ α, b α = S.componentMk m (P.mono α) := fun α => Module.Basis.mk_apply _ _ α
  have hc : ∀ y α, b.repr (S.scale m (fun _ => (2 : k)) y) α =
      (2 : k) ^ P.height α * b.repr y α := by
    intro y α
    suffices e : (b.coord α).comp (S.scale m fun _ => (2 : k)).toLinearMap =
        (2 : k) ^ P.height α • b.coord α from LinearMap.congr_fun e y
    refine b.ext fun α' => ?_
    have e' : S.scale m (fun _ => (2 : k)) (b α') = (2 : k) ^ P.height α' • b α' := by
      rw [hb, scale_mk, P.isEigen_mono α', map_smul, Finset.prod_pow_eq_pow_sum, height_apply]
    rcases eq_or_ne α' α with rfl | hne
    · simp [e']
    · simp [e', hne]
  have hu' : S.scale m (fun _ => (2 : k)) (S.componentMk m u) =
      (2 : k) ^ h • S.componentMk m u := by
    rw [scale_mk, hu, map_smul]
  rw [← b.linearCombination_repr (S.componentMk m u), Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun α hα => smul_mem _ _ ?_
  have e := hc (S.componentMk m u) α
  rw [hu', map_smul, Finsupp.smul_apply, smul_eq_mul] at e
  have e' : ((2 ^ P.height α : ℕ) : k) = ((2 ^ h : ℕ) : k) := by
    push_cast
    exact (mul_right_cancel₀ (Finsupp.mem_support_iff.1 hα) e).symm
  exact subset_span ⟨α, Nat.pow_right_injective le_rfl (Nat.cast_injective e'), (hb α).symm⟩

omit [CharZero k] in
/-- The component mapped into a realisation at any level. -/
theorem mem_span_lift_mono (m : ℕ) {u : FreeAlgebra k ι}
    (hu : scaleHom (fun i => if S.comp i = m then (1 : k) else 0) u = u)
    {T : Set (P.ExpAt m)}
    (h : S.componentMk m u ∈ span k ((fun α : P.ExpAt m => S.componentMk m (P.mono α)) '' T)) :
    lift k (S.gen n) u ∈
      span k ((fun α : P.ExpAt m => lift k (S.gen n) (P.mono α)) '' T) := by
  let f : S.ComponentAlgebra m →ₐ[k] S.LinkedAlgebra n :=
    componentLift (lift k fun i => (if S.comp i = m then (1 : k) else 0) • S.gen n i)
      (fun _ hu => S.lift_smul_rel (S.isRealisation n).rel _ hu) fun i hi => by simp [hi]
  have hf : ∀ v, f (S.componentMk m v) =
      lift k (S.gen n) (scaleHom (fun i => if S.comp i = m then (1 : k) else 0) v) :=
    fun v => (componentLift_mk _ _ _ v).trans (lift_scaleHom _ _ v).symm
  have h' := apply_mem_span_image_of_mem_span f.toLinearMap h
  rw [AlgHom.toLinearMap_apply, hf, hu, Set.image_image] at h'
  have he : (fun α : P.ExpAt m => f.toLinearMap (S.componentMk m (P.mono α))) =
      fun α : P.ExpAt m => lift k (S.gen n) (P.mono α) := funext fun α => by
    rw [AlgHom.toLinearMap_apply, hf, lift_scaleHom, P.lift_mono_congr]
  rwa [he] at h'

variable (S n) in
/-- The span of the products below a level of one height. -/
def top (m h : ℕ) : Submodule k (S.LinkedAlgebra n) :=
  span k ((fun α => lift k (S.gen n) (P.word m α)) '' {α | P.below m α = α ∧ P.height α = h})

omit [CharZero k] in
/-- A monomial times a product below its component. -/
theorem mono_mul_word {m : ℕ} (e : P.ExpAt m) (α : σ → ℕ) :
    P.mono e * P.word m α = P.word (m + 1) (e.1 + P.below m α) := by
  have h1 : P.partOf m (e.1 + P.below m α) = e.1 := funext fun r => by
    by_cases h : P.part r = m <;> simp [partOf, below, h, e.2 r]
  have h2 : P.below m (e.1 + P.below m α) = P.below m α := funext fun r => by
    by_cases h : P.part r < m <;> simp [below, h, e.2 r, Nat.ne_of_lt]
  rw [word, h1, P.word_congr h2]

omit [CharZero k] in
/-- The joined exponent lies below the next level. -/
theorem below_join {m : ℕ} (e : P.ExpAt m) (α : σ → ℕ) :
    P.below (m + 1) (e.1 + P.below m α) = e.1 + P.below m α := funext fun r => by
  rcases lt_trichotomy (P.part r) m with h | h | h
  · simp [below, h, h.le]
  · simp [below, h]
  · simp [below, h.not_gt, e.2 r h.ne', Nat.not_le.2 h]

/-- A generator times a product below a level. -/
theorem gen_mul_word_mem (m : ℕ) {i : ι} (hi : S.comp i < m) (α : σ → ℕ) :
    S.gen n i * lift k (S.gen n) (P.word m α) ∈
      P.top S n m (P.height (P.below m α) + 1) ⊔ S.lower n (P.height (P.below m α) + 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    set e : P.ExpAt m := ⟨P.partOf m α, fun r hr => if_neg hr⟩
    have hsum : P.height (P.below (m + 1) α) = P.height e.1 + P.height (P.below m α) := by
      rw [below_succ, map_add]
    rw [word, map_mul, ← mul_assoc, hsum]
    by_cases him : S.comp i = m
    · set u := FreeAlgebra.ι k i * P.mono e.1
      have h2 : scaleHom (fun _ => (2 : k)) u = (2 : k) ^ (P.height e.1 + 1) • u := by
        rw [map_mul, scaleHom_ι, P.isEigen_mono, Finset.prod_pow_eq_pow_sum, smul_mul_smul_comm,
          ← pow_succ', height_apply]
      have hfix : scaleHom (fun l => if S.comp l = m then (1 : k) else 0) u = u := by
        rw [map_mul, scaleHom_ι, if_pos him, one_smul, P.isEigen_mono,
          Finset.prod_eq_one fun l _ => ?_, one_smul]
        by_cases hl : S.comp l = m
        · rw [if_pos hl, one_pow]
        · rw [P.weight_eq_zero_of_ne fun r hr => e.2 r (hr ▸ hl), pow_zero]
      have hmem := P.mem_span_lift_mono (n := n) m hfix (P.componentMk_mem_span_height m h2)
      refine le_sup_left (a := P.top S n (m + 1) _) ?_
      have h := apply_mem_span_image_of_mem_span
        (LinearMap.mulRight k (lift k (S.gen n) (P.word m α))) hmem
      rw [Set.image_image] at h
      simp only [LinearMap.mulRight_apply, ← map_mul, mono_mul_word] at h
      rw [show lift k (S.gen n) (u * P.word m α) =
        S.gen n i * lift k (S.gen n) (P.mono e.1) * lift k (S.gen n) (P.word m α) by simp [u]] at h
      refine span_mono ?_ h
      rintro _ ⟨f, hf, rfl⟩
      exact ⟨_, ⟨P.below_join f α, by rw [map_add, hf]; omega⟩, rfl⟩
    · have hlt : S.comp i < m := by omega
      have hsw := swap_mem_lower (S := S) (n := n) (isEigen_ι i) (P.isEigen_mono e.1)
        fun a b ha hb => by
        rcases eq_or_ne a i with rfl | hne
        · intro hab
          have h0 : P.weight e.1 b = 0 := P.weight_eq_zero_of_ne fun r hr => e.2 r (by omega)
          exact hb h0
        · simp [hne] at ha
      rw [lift_ι_apply, ← height_apply,
        show ∑ a, (Pi.single i 1 : ι → ℕ) a = 1 by simp] at hsw
      set c := ∏ a, (∏ j, D.braiding a j ^ P.weight e.1 j) ^ (Pi.single i 1 : ι → ℕ) a
      have hlow := mul_mem_lower hsw
        (P.lift_word_mem_lower (n := n) (m := m) (α := α) (Nat.lt_succ_self _))
        (h'' := P.height e.1 + P.height (P.below m α) + 1) (by omega)
      have hle : P.top S n m (P.height (P.below m α) + 1) ⊔
          S.lower n (P.height (P.below m α) + 1) ≤
            (P.top S n (m + 1) (P.height e.1 + P.height (P.below m α) + 1) ⊔
              S.lower n (P.height e.1 + P.height (P.below m α) + 1)).comap
                (c • LinearMap.mulLeft k (lift k (S.gen n) (P.mono e.1))) := by
        refine sup_le (span_le.2 ?_) fun a ha => ?_
        · rintro _ ⟨β, ⟨hβ, hh⟩, rfl⟩
          refine smul_mem _ c (le_sup_left (a := P.top S n (m + 1) _)
            (subset_span ⟨e.1 + P.below m β, ⟨P.below_join e β, ?_⟩, ?_⟩))
          · rw [map_add, hβ, hh]
            omega
          · simp only [LinearMap.mulLeft_apply, ← map_mul, mono_mul_word]
        · exact smul_mem _ c (le_sup_right (a := P.top S n (m + 1) _) (mul_mem_lower
            (P.lift_mono_mem_lower (Nat.lt_succ_self _)) ha (by omega)))
      have htop := hle (ih hlt)
      rw [mem_comap, LinearMap.smul_apply, LinearMap.mulLeft_apply] at htop
      have := add_mem (le_sup_right (a := P.top S n (m + 1) _) hlow) htop
      rwa [sub_mul, smul_mul_assoc, mul_assoc (lift k (S.gen n) (P.mono e.1)), sub_add_cancel]
        at this

/-- A word is a combination of products of its height and shorter words. -/
theorem lift_wordProd_mem (w : List ι) :
    lift k (S.gen n) (wordProd w) ∈ P.top S n n w.length ⊔ S.lower n w.length := by
  induction w with
  | nil =>
    refine le_sup_left (a := P.top S n n 0) (subset_span ⟨0, ⟨map_zero _, map_zero _⟩, ?_⟩)
    suffices h : ∀ m, P.word m 0 = 1 by simp [h]
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [word, ih, map_zero, P.mono_zero, one_mul]
  | cons i w ih =>
    rw [wordProd_cons, map_mul, lift_ι_apply]
    by_cases hi : n ≤ S.comp i
    · rw [(S.isRealisation n).eq_zero i hi, zero_mul]
      exact zero_mem _
    refine (?_ : P.top S n n w.length ⊔ S.lower n w.length ≤
      (P.top S n n (w.length + 1) ⊔ S.lower n (w.length + 1)).comap
        (LinearMap.mulLeft k (S.gen n i))) ih
    refine sup_le (span_le.2 ?_) fun a ha => ?_
    · rintro _ ⟨β, ⟨hβ, hh⟩, rfl⟩
      have := P.gen_mul_word_mem (n := n) n (not_le.1 hi) β
      rwa [hβ, hh] at this
    · exact le_sup_right (a := P.top S n n _) (mul_mem_lower (gen_mem_lower i) ha (by omega))

/-- **The shorter words are combinations of the basis elements of smaller height.** -/
theorem lower_le_span (h : ℕ) : S.lower n h ≤
    span k (P.linkedBasis n '' {p | P.height p.1.1 < h}) := by
  induction h with
  | zero => exact span_le.2 fun _ ⟨p, hp, _⟩ => absurd hp (Nat.not_lt_zero _)
  | succ h ih =>
    refine span_le.2 ?_
    rintro _ ⟨⟨w, μ⟩, hw, rfl⟩
    have hK : span k (P.linkedBasis n '' {p | P.height p.1.1 < h + 1}) ≤
        (span k (P.linkedBasis n '' {p | P.height p.1.1 < h + 1})).comap
          (LinearMap.mulRight k (S.group n μ)) := by
      refine span_le.2 ?_
      rintro _ ⟨⟨α, ν⟩, hp, rfl⟩
      refine subset_span ⟨(α, ν * μ), hp, ?_⟩
      simp [mul_assoc, ← map_mul]
    refine hK ?_
    rcases Nat.lt_succ_iff_lt_or_eq.1 (show w.length < h + 1 from hw) with hlt | heq
    · exact span_mono (Set.image_mono fun p hp => Nat.lt_succ_of_lt hp)
        (ih (lift_wordProd_mem_lower hlt))
    refine (sup_le (span_le.2 ?_) (ih.trans (span_mono (Set.image_mono fun p hp =>
      Nat.lt_succ_of_lt hp))) : P.top S n n h ⊔ S.lower n h ≤ _) (heq ▸ P.lift_wordProd_mem w)
    rintro _ ⟨β, ⟨hβ, hh⟩, rfl⟩
    refine subset_span ⟨(⟨β, fun r hr => by rw [← hβ]; exact if_neg (not_lt.2 hr)⟩, 1),
      show P.height β < h + 1 by omega, ?_⟩
    simp

end ComponentBases

end Linking

end GarsideBaxter.FiniteGeneration.Pointed
