/-
The inverse Rickard complex is the left adjoint of the Rickard complex.
-/
import Canon.FoamCategories.RickardComplex
import Canon.Lemmas.Bicategory.GradedCompletion
import Canon.Lemmas.Bicategory.ShiftedFormalSums
import Canon.Lemmas.FoamCategories.Rickard.BlocksAdjunction
import Canon.Lemmas.KacMoody.DividedPowerIdempotent

/-!
# The left adjoint of a Rickard complex

The inverse of a Rickard complex is its left adjoint, term by term: the terms of
`FoamCat.rickardComplexInv` at `s_i λ` are left adjoint to those of `FoamCat.rickardComplex` at `λ`,
and the caps of the one are conjugate to the cups of the other.

* `FoamCat.reflectAdjunction`: the adjunction between two products of divided powers.
* `FoamCat.conjugateEquiv_blocksCap`: under these adjunctions `FoamCat.blocksCap` is the conjugate
  of `FoamCat.blocksCup`.
* `FoamCat.exists_adjunction_rickardComplexInv`: the statement for the complexes.

The 1-morphisms of `FoamCat.rickardComplexInv` at `s_i λ` end at `s_i s_i λ`, which is `λ`
(`FoamCat.reflect_reflect`); `FoamCat.reflectBack` gives them the target `λ`.
-/

universe u v w w₁ v₁ u₁

open CategoryTheory CategoryTheory.Bicategory KacMoody

noncomputable section

namespace FoamCat

section General

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {a b c : B}

/-- An isomorphism of left adjoints does not change the conjugates on the right adjoints. -/
theorem conjugateEquiv_ofIsoLeft {l₁ l₁' l₂ l₂' : a ⟶ b} {r₁ r₂ : b ⟶ a} (adj₁ : l₁ ⊣ r₁)
    (adj₂ : l₂ ⊣ r₂) (e₁ : l₁ ≅ l₁') (e₂ : l₂ ≅ l₂') {y : l₂ ⟶ l₁} {y' : l₂' ⟶ l₁'}
    (h : e₂.hom ≫ y' = y ≫ e₁.hom) :
    conjugateEquiv (adj₁.ofIsoLeft e₁) (adj₂.ofIsoLeft e₂) y' = conjugateEquiv adj₁ adj₂ y := by
  refine conjugateEquiv_eq_of_counit _ _ ?_
  have h₁ := Adjunction.conjugateEquiv_counit adj₁ adj₂ y
  have h₂ : y' ≫ e₁.inv = e₂.inv ≫ y := by
    rw [Iso.comp_inv_eq, Category.assoc, ← h, Iso.inv_hom_id_assoc]
  simp only [Adjunction.ofIsoLeft]
  rw [← whisker_exchange_assoc, h₁, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, h₂]

variable [∀ a b : B, Preadditive (a ⟶ b)] [LocallyPreadditive B]

omit [LocallyPreadditive B] in
/-- Zero 1-morphisms in opposite directions are adjoint. -/
def adjunctionOfIsZero {l : a ⟶ b} {r : b ⟶ a} (hl : Limits.IsZero l) (hr : Limits.IsZero r) :
    l ⊣ r where
  unit := 0
  counit := 0
  left_triangle := (hl.of_iso (λ_ l)).eq_of_src _ _
  right_triangle := (hr.of_iso (ρ_ r)).eq_of_src _ _

/-- Composition with a 1-morphism preserves zero. -/
theorem preservesZeroMorphisms_postcomp (a : B) (f : b ⟶ c) :
    (Bicategory.postcomp a f).PreservesZeroMorphisms where
  map_zero g g' := by
    have h := LocallyPreadditive.add_whiskerRight (0 : g ⟶ g') 0 f
    rw [add_zero] at h
    exact left_eq_add.1 h

/-- The conjugate of zero is zero. -/
theorem conjugateEquiv_zero {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) :
    conjugateEquiv adj₁ adj₂ 0 = 0 := by
  have h := conjugateEquiv_add adj₁ adj₂ 0 0
  rw [add_zero] at h
  exact left_eq_add.1 h

/-- Let the terms of a complex `T` in degrees `s ≥ 0` have the terms of `T'` in degrees `-s` for
left adjoints, with conjugate differentials, and let all other terms be zero.  Then the same holds
in all degrees. -/
theorem exists_adjunction_complex {D : Type*} [Category D] [Preadditive D] (F : D ⥤ (a ⟶ b))
    [F.PreservesZeroMorphisms] (T : CochainComplex (b ⟶ a) ℤ) {d : ∀ p, T.X p ⟶ T.X (p + 1)}
    (hd : ∀ p, T.d p (p + 1) = d p) (T' : CochainComplex D ℤ) {d' : ∀ p, T'.X p ⟶ T'.X (p + 1)}
    (hd' : ∀ p, T'.d p (p + 1) = d' p) (hT : ∀ s : ℕ, Limits.IsZero (T.X (.negSucc s)))
    (hT' : ∀ s : ℕ, Limits.IsZero (T'.X (.ofNat (s + 1)))) (A₀ : F.obj (T'.X 0) ⊣ T.X 0)
    (A : ∀ s : ℕ, F.obj (T'.X (.negSucc s)) ⊣ T.X (.ofNat (s + 1)))
    (hA₀ : conjugateEquiv A₀ (A 0) (F.map (d' (.negSucc 0))) = d 0)
    (hA : ∀ s : ℕ, conjugateEquiv (A s) (A (s + 1)) (F.map (d' (.negSucc (s + 1)))) =
      d (.ofNat (s + 1))) :
    ∃ A' : ∀ p : ℤ, F.obj (T'.X (-p)) ⊣ T.X p,
      ∀ p q, conjugateEquiv (A' p) (A' q) (F.map (T'.d (-q) (-p))) = T.d p q := by
  refine ⟨fun p => match p with
    | .ofNat 0 => A₀
    | .ofNat (s + 1) => A s
    | .negSucc s => adjunctionOfIsZero (F.map_isZero (hT' s)) (hT s), fun p q => ?_⟩
  by_cases hpq : p + 1 = q
  · subst hpq
    match p with
    | .ofNat 0 =>
      exact (congrArg (fun z => conjugateEquiv A₀ (A 0) (F.map z)) (hd' (.negSucc 0))).trans
        (hA₀.trans (hd 0).symm)
    | .ofNat (s + 1) =>
      exact (congrArg (fun z => conjugateEquiv (A s) (A (s + 1)) (F.map z))
        (hd' (.negSucc (s + 1)))).trans ((hA s).trans (hd (.ofNat (s + 1))).symm)
    | .negSucc s => exact (hT s).eq_of_src _ _
  · rw [T'.shape _ _ fun h => hpq (by simp at h; omega), T.shape _ _ hpq, F.map_zero,
      conjugateEquiv_zero]

end General

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  [Fact (IsBubbleCompatible α h Q c)]

/-- A weight as an object of the completed 2-category of `KacMoody.U`. -/
abbrev completedWeight (lam : X) : LocalIdempotentCompletion (FormalSums (Shifted (U k α h Q c))) :=
  (Shifted.mk (U.obj k α h Q c lam) : Shifted (U k α h Q c))

variable (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

section Reflection

variable {α h} {C}

include hα

/-- The reflection of a weight has the opposite value on the coroot. -/
theorem coroot_reflect (i : I) (lam : X) : h i (lam - h i lam • α i) = -h i lam := by
  rw [map_sub, map_zsmul, hα, C.cartan_diag, smul_eq_mul]
  ring

/-- The reflection of the reflection of a weight is the weight. -/
theorem reflect_reflect (i : I) (lam : X) :
    lam - h i lam • α i - h i (lam - h i lam • α i) • α i = lam := by
  rw [coroot_reflect hα, neg_smul, sub_neg_eq_add, sub_add_cancel]

end Reflection

/-- The 1-morphisms from `s_i λ` to `s_i s_i λ` as 1-morphisms from `s_i λ` to `λ`. -/
def reflectBack (i : I) (lam : X) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ReflectHom k α h Q c C hα hQ0 hQ i (lam - h i lam • α i) ⥤
      (completedWeight k α h Q c (lam - h i lam • α i) ⟶ completedWeight k α h Q c lam) :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  Bicategory.postcomp (completedWeight k α h Q c (lam - h i lam • α i))
    (eqToHom (congrArg (completedWeight k α h Q c) (reflect_reflect hα i lam)))

section Target

variable {nu lam mu : X} (hnu : nu = lam) {ε : ℤˣ} {i : I} {a b : ℕ}
  (hP : lam + QuantumGroup.Udot.wtDiv α (twoBlock ε i a b) = mu)
  (hL : mu + QuantumGroup.Udot.wtDiv α (twoBlock ε i b a) = nu)
  (hab : (ε : ℤ) * h i lam = (b : ℤ) - a)

/-- The adjunction between products of two divided powers, when the target of the left adjoint has
another name. -/
def blocksAdjunctionTo {t t' : ℤ} (ht : t + t' = 0) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    let L : completedWeight k α h Q c mu ⟶ completedWeight k α h Q c nu :=
      U.divPowObj k α h Q c C hα hQ0 hQ (twoBlock ε i b a) mu nu hL t
    Bicategory.Adjunction (a := completedWeight k α h Q c mu) (b := completedWeight k α h Q c lam)
      (L ≫ eqToHom (congrArg (completedWeight k α h Q c) hnu))
      (U.divPowObj k α h Q c C hα hQ0 hQ (twoBlock ε i a b) lam mu hP t') := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  intro L
  subst hnu
  exact (blocksAdjunction (c := c) hα hQ0 hQ hP hL hab ht).ofIsoLeft (ρ_ L).symm

variable (hP' : lam + QuantumGroup.Udot.wtDiv α (twoBlock ε i (a + 1) (b + 1)) = mu)
  (hL' : mu + QuantumGroup.Udot.wtDiv α (twoBlock ε i (b + 1) (a + 1)) = nu)
  (hba : (ε : ℤ) * h i mu = (a : ℤ) - b)

/-- Under these adjunctions the cap between two blocks is conjugate to the cup. -/
theorem conjugateEquiv_blocksAdjunctionTo {t₁ t₂ t₁' t₂' : ℤ} (ht₁ : t₁ + t₁' = 0)
    (ht₂ : t₂ + t₂' = 0) (ht : t₂ - t₁ = (C.d i : ℤ)) (ht' : t₁' - t₂' = (C.d i : ℤ)) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    let L : completedWeight k α h Q c mu ⟶ completedWeight k α h Q c nu :=
      U.divPowObj k α h Q c C hα hQ0 hQ (twoBlock ε i b a) mu nu hL t₁
    let L' : completedWeight k α h Q c mu ⟶ completedWeight k α h Q c nu :=
      U.divPowObj k α h Q c C hα hQ0 hQ (twoBlock ε i (b + 1) (a + 1)) mu nu hL' t₂
    let y : L' ⟶ L := capHomTo (c := c) hα hQ0 hQ hL hL' hba t₂ t₁ ht
    Bicategory.conjugateEquiv (blocksAdjunctionTo k α h Q c C hα hQ0 hQ hnu hP hL hab ht₁)
        (blocksAdjunctionTo k α h Q c C hα hQ0 hQ hnu hP' hL' (succ_sub_succ h hab) ht₂)
        (y ▷ eqToHom (congrArg (completedWeight k α h Q c) hnu)) =
      cupHomTo hα hQ0 hQ hP hP' hab t₁' t₂' ht' := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  intro L L' y
  subst hnu
  exact (conjugateEquiv_ofIsoLeft _ _ (ρ_ L).symm (ρ_ L').symm
    (rightUnitor_inv_naturality y).symm).trans
      (conjugateEquiv_capHomTo (c := c) hα hQ0 hQ hP hL hab hba ht₁ ht₂ ht ht')

end Target

variable {ε : ℤˣ} {i : I} {lam : X} {a b : ℕ}

include hα in
omit [Fact (IsBubbleCompatible α h Q c)] in
/-- The exponents of the left adjoint of two blocks. -/
theorem mul_coroot_reflect (hab : (ε : ℤ) * h i lam = (b : ℤ) - a) :
    (ε : ℤ) * h i (lam - h i lam • α i) = (a : ℤ) - b := by
  rw [coroot_reflect hα, mul_neg, hab, neg_sub]

/-- The product of divided powers with exponents `b` and `a` from `s_i λ` to `λ` is left adjoint
to the one with exponents `a` and `b` from `λ` to `s_i λ`. -/
def reflectAdjunction (hab : (ε : ℤ) * h i lam = (b : ℤ) - a) {t t' : ℤ} (ht : t + t' = 0) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    Bicategory.Adjunction (a := completedWeight k α h Q c (lam - h i lam • α i))
      (b := completedWeight k α h Q c lam)
      ((reflectBack k α h Q c C hα hQ0 hQ i lam).obj
        (blocksObj k α h Q c C hα hQ0 hQ ε i (lam - h i lam • α i) b a
          (mul_coroot_reflect α h C hα hab) t))
      (blocksObj k α h Q c C hα hQ0 hQ ε i lam a b hab t') :=
  letI := U.grading k α h Q c C hα hQ0 hQ
  blocksAdjunctionTo k α h Q c C hα hQ0 hQ (reflect_reflect hα i lam) (add_wtDiv_twoBlock α h hab)
    (add_wtDiv_twoBlock α h (mul_coroot_reflect α h C hα hab)) hab ht

/-- Under the adjunctions between two products of divided powers, the cap of a Rickard complex is
conjugate to the cup. -/
theorem conjugateEquiv_capHom (hab : (ε : ℤ) * h i lam = (b : ℤ) - a) {t₁ t₂ t₁' t₂' : ℤ}
    (ht₁ : t₁ + t₁' = 0) (ht₂ : t₂ + t₂' = 0) (ht : t₂ - t₁ = (C.d i : ℤ))
    (ht' : t₁' - t₂' = (C.d i : ℤ)) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    Bicategory.conjugateEquiv (reflectAdjunction k α h Q c C hα hQ0 hQ hab ht₁)
        (reflectAdjunction k α h Q c C hα hQ0 hQ (succ_sub_succ h hab) ht₂)
        ((reflectBack k α h Q c C hα hQ0 hQ i lam).map (capHom k α h Q c C hα hQ0 hQ
          (mul_coroot_reflect α h C hα hab) t₂ t₁ ht)) =
      cupHom k α h Q c C hα hQ0 hQ hab t₁' t₂' ht' := by
  rw [capHom_eq]
  exact conjugateEquiv_blocksAdjunctionTo k α h Q c C hα hQ0 hQ (reflect_reflect hα i lam) _ _ hab
    _ _ _ ht₁ ht₂ ht ht'

/-- **The cap of a Rickard complex is the mate of the cup.**  Let `x` be the morphism between the
products of divided powers from `λ` to `s_i λ` that `blocksCup` gives, and `y` the morphism between
their left adjoints that `blocksCap` gives.  Then `y` is conjugate to `x`. -/
theorem conjugateEquiv_blocksCap (hab : (ε : ℤ) * h i lam = (b : ℤ) - a) {t₁ t₂ t₁' t₂' : ℤ}
    (ht₁ : t₁ + t₁' = 0) (ht₂ : t₂ + t₂' = 0) (ht : t₂ - t₁ = (C.d i : ℤ))
    {x : blocksObj k α h Q c C hα hQ0 hQ ε i lam a b hab t₁' ⟶
      blocksObj k α h Q c C hα hQ0 hQ ε i lam (a + 1) (b + 1) (succ_sub_succ h hab) t₂'}
    (hx : (x.f PUnit.unit PUnit.unit).1 = blocksCup k α h Q c ε i lam a b hab)
    {y : blocksObj k α h Q c C hα hQ0 hQ ε i (lam - h i lam • α i) (b + 1) (a + 1)
        (mul_coroot_reflect α h C hα (succ_sub_succ h hab)) t₂ ⟶
      blocksObj k α h Q c C hα hQ0 hQ ε i (lam - h i lam • α i) b a
        (mul_coroot_reflect α h C hα hab) t₁}
    (hy : (y.f PUnit.unit PUnit.unit).1 =
      blocksCap k α h Q c ε i (lam - h i lam • α i) b a (mul_coroot_reflect α h C hα hab)) :
    @Bicategory.conjugateEquiv _ (_) _ _ _ _ _ _ (reflectAdjunction k α h Q c C hα hQ0 hQ hab ht₁)
        (reflectAdjunction k α h Q c C hα hQ0 hQ (succ_sub_succ h hab) ht₂)
        ((reflectBack k α h Q c C hα hQ0 hQ i lam).map y) = x := by
  obtain rfl : y = capHom k α h Q c C hα hQ0 hQ (mul_coroot_reflect α h C hα hab) t₂ t₁ ht :=
    Idempotents.Karoubi.Hom.ext (funext fun ⟨⟩ => funext fun ⟨⟩ => Subtype.ext hy)
  obtain rfl : x = cupHom k α h Q c C hα hQ0 hQ hab t₁' t₂' (by linarith) :=
    Idempotents.Karoubi.Hom.ext (funext fun ⟨⟩ => funext fun ⟨⟩ => Subtype.ext hx)
  exact conjugateEquiv_capHom k α h Q c C hα hQ0 hQ hab ht₁ ht₂ ht _

/-- The terms of a Rickard complex in degrees `s ≥ 0` and their left adjoints. -/
theorem exists_adjunction_blocksObj {ε' : ℤˣ} {m m' : ℕ} (hε : ε' = ε) (hm : m' = m)
    (hP : ∀ s : ℕ, (ε : ℤ) * h i lam = (s : ℤ) - ((m + s : ℕ) : ℤ))
    (hL : ∀ s : ℕ, (ε' : ℤ) * h i (lam - h i lam • α i) = ((m' + s : ℕ) : ℤ) - (s : ℤ))
    {t t' : ℕ → ℤ} (ht : ∀ s, t s + t' s = 0) (hd : ∀ s, t (s + 1) - t s = (C.d i : ℤ))
    (hd' : ∀ s, t' s - t' (s + 1) = (C.d i : ℤ)) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ∃ A : ∀ s : ℕ, Bicategory.Adjunction (a := completedWeight k α h Q c (lam - h i lam • α i))
        (b := completedWeight k α h Q c lam)
        ((reflectBack k α h Q c C hα hQ0 hQ i lam).obj
          (blocksObj k α h Q c C hα hQ0 hQ ε' i _ s (m' + s) (hL s) (t s)))
        (blocksObj k α h Q c C hα hQ0 hQ ε i lam (m + s) s (hP s) (t' s)),
      ∀ s, Bicategory.conjugateEquiv (A s) (A (s + 1))
          ((reflectBack k α h Q c C hα hQ0 hQ i lam).map
            (capHom k α h Q c C hα hQ0 hQ (hL s) _ _ (hd s))) =
        cupHom k α h Q c C hα hQ0 hQ (hP s) _ _ (hd' s) := by
  subst hε hm
  exact ⟨fun s => reflectAdjunction k α h Q c C hα hQ0 hQ (hP s) (ht s), fun s =>
    conjugateEquiv_capHom k α h Q c C hα hQ0 hQ (hP s) (ht s) (ht (s + 1)) (hd s) (hd' s)⟩

/-- **The complex `T_i^{-1}` is the left adjoint of the Rickard complex `T_i`.**  The term of
`T_i^{-1}` in degree `-p` is left adjoint to the term of `T_i 1_λ` in degree `p`, and the
differentials of the two complexes are conjugate. -/
theorem exists_adjunction_rickardComplexInv (i : I) (lam : X) :
    ∃ A : ∀ p : ℤ, @Bicategory.Adjunction _ (_) _ _ ((reflectBack k α h Q c C hα hQ0 hQ i lam).obj
        ((rickardComplexInv k α h Q c C hα hQ0 hQ i (lam - h i lam • α i)).X (-p)))
        ((rickardComplex k α h Q c C hα hQ0 hQ i lam).X p),
      ∀ p q, @Bicategory.conjugateEquiv _ (_) _ _ _ _ _ _ (A p) (A q)
          ((reflectBack k α h Q c C hα hQ0 hQ i lam).map
            ((rickardComplexInv k α h Q c C hα hQ0 hQ i (lam - h i lam • α i)).d (-q) (-p))) =
        (rickardComplex k α h Q c C hα hQ0 hQ i lam).d p q := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  let F := reflectBack k α h Q c C hα hQ0 hQ i lam
  have hmu := coroot_reflect (α := α) hα i lam
  have hε : rickardInvSign (h i (lam - h i lam • α i)) = rickardSign (h i lam) := by
    rw [hmu]
    unfold rickardInvSign rickardSign
    split_ifs <;> first | rfl | omega
  obtain ⟨A, hA⟩ := exists_adjunction_blocksObj k α h Q c C hα hQ0 hQ hε
    (congrArg Int.natAbs hmu |>.trans (Int.natAbs_neg _)) (rickardSign_mul (h i lam))
    (rickardInvSign_mul _)
    (t := fun s => match s with
      | 0 => 0
      | s + 1 => (C.d i : ℤ) * (s + 1 : ℕ)) (t' := fun s => -((C.d i : ℤ) * s))
    (fun s => by cases s <;> simp) (fun s => by cases s <;> simp; ring)
    (fun s => by push_cast; ring)
  have hF : F.PreservesZeroMorphisms := preservesZeroMorphisms_postcomp _ _
  exact exists_adjunction_complex F _ (CochainComplex.of_d _ _) _ (CochainComplex.of_d _ _)
    (fun s => isZero_reflectZero k α h Q c C hα hQ0 hQ i lam)
    (fun s => isZero_reflectZero k α h Q c C hα hQ0 hQ i (lam - h i lam • α i)) (A 0)
    (fun s => A (s + 1)) (hA 0) (fun s => hA (s + 1))

end FoamCat

end
