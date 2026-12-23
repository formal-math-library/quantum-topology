/-
The 2-category of categorified gl_m without the weights that are not n-bounded.
-/
import Canon.FoamCategories.LadderComplex
import Canon.Lemmas.FoamCategories.Invariance.CompletedComposition
import Canon.Lemmas.FoamCategories.Invariance.KilledWeights
import Canon.Lemmas.FoamCategories.Invariance.LocalQuotient

/-!
# `gl_m` without unbounded weights

The completed categorified quantum group of `gl_m` modulo the words through weights that are not
`n`-bounded is a bicategory, and in it the Rickard complexes are bounded.  The moves of the foam
complexes are proved there, where a weight has only scalar endomorphisms of degree zero, and
carried along a foamation afterwards.

## Main results

* `FoamCat.KilledGl`: the bicategory, `FoamCat.killedWeight`: its objects at the weights.
* `FoamCat.toKilled`: the functors from the completed hom categories.
* `FoamCat.killedRickard`: the Rickard complexes as bounded complexes.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody Idempotents

noncomputable section

namespace FoamCat

variable (k : Type u) [CommRing k] (n m : ℕ)

/-- The completed categorified quantum group of `gl_m`, before killing weights. -/
abbrev GlCompleted := LocalIdempotentCompletion (CategorifiedGl k m)

variable {k m}

/-- The weight that an object of the completed categorified quantum group is. -/
def weightOf (a : GlCompleted k m) : Fin m → ℤ :=
  PresentedBicategory.as (Shifted.as (FormalSums.as (LocalIdempotentCompletion.as a)))

variable (k m)

/-- The products of words through weights that are not `n`-bounded. -/
def unboundedObjects (a b : GlCompleted k m) : ObjectProperty (a ⟶ b) :=
  killedObjects (k := k) (α := glRoot m) (h := (QuantumGroup.ReductiveDatum.gl m).coroot)
    (Q := glQ k m) (c := glBubble k m) {nu | ¬ IsBounded n nu} (weightOf a) (weightOf b)

/-- They stay killed in composites. -/
theorem isCompositionIdeal_unbounded : IsCompositionIdeal (unboundedObjects k n m) where
  left {a b c} f z hz := by
    obtain ⟨⟨la⟩⟩ := a
    obtain ⟨⟨lb⟩⟩ := b
    obtain ⟨⟨lc⟩⟩ := c
    have e : f ≫ z = (karComp (B := Shifted (CategorifiedGl.Diagrams k m)) f z :
        _ ⟶ _) :=
      Karoubi.ext rfl ((Category.comp_id _).trans ((hcomp₂_eq_matCompMap (k := k) _ _).trans
        (Category.id_comp _).symm))
    rw [e]
    have h := id_killed_karComp_left (bad := {nu | ¬ IsBounded n nu}) (a := la)
      (b := lb) (d := lc) f hz
    exact h
  right {a b c z} g hz := by
    obtain ⟨⟨la⟩⟩ := a
    obtain ⟨⟨lb⟩⟩ := b
    obtain ⟨⟨lc⟩⟩ := c
    have e : z ≫ g = (karComp (B := Shifted (CategorifiedGl.Diagrams k m)) z g :
        _ ⟶ _) :=
      Karoubi.ext rfl ((Category.comp_id _).trans ((hcomp₂_eq_matCompMap (k := k) _ _).trans
        (Category.id_comp _).symm))
    rw [e]
    have h := id_killed_karComp_right (bad := {nu | ¬ IsBounded n nu}) (a := la)
      (b := lb) (d := lc) g hz
    exact h

/-- The completed categorified quantum group of `gl_m` without the weights that are not
`n`-bounded. -/
abbrev KilledGl := LocalQuotient (isCompositionIdeal_unbounded k n m)

variable {k m}

/-- The object of a weight. -/
abbrev killedWeight (lam : Fin m → ℤ) : KilledGl k n m :=
  ⟨LocalIdempotentCompletion.of (glWeight k lam)⟩

/-- The functor from a completed hom category. -/
abbrev toKilled (lam mu : Fin m → ℤ) :
    GlCompletedHom (k := k) lam mu ⥤ (killedWeight n lam ⟶ killedWeight (k := k) n mu) :=
  LocalQuotient.functor (isCompositionIdeal_unbounded k n m) (killedWeight n lam)
    (killedWeight n mu)

/-- The functors from the completed hom categories are additive. -/
instance toKilled_additive (lam mu : Fin m → ℤ) : (toKilled (k := k) n lam mu).Additive :=
  CategoryTheory.Quotient.functor_additive _ (throughRel_add _)

variable {n}

section General

variable {I : Type*} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ} [Fact (IsBubbleCompatible α h Q c)]

section

variable [Grading (U k α h Q c)]

/-- The image of an idempotent on a word through a killed weight is killed. -/
theorem id_killedFunctor_idemObj_eq_zero {bad : Set X} {a b : X}
    {f : U.obj k α h Q c a ⟶ U.obj k α h Q c b} (hf : PassesThrough bad f) (t : ℤ) (e : f ⟶ f)
    (he : e ≫ e = e) (hd : e ∈ Grading.deg f f 0) :
    𝟙 ((killedFunctor bad a b).obj (Shifted.idemObj f t e he hd)) = 0 := by
  have h0 : 𝟙 ((killedFunctor bad a b).obj (Shifted.shiftObj f t)) = 0 :=
    id_objectQuotient_eq_zero ⟨f, t, hf, rfl⟩
  let e' : (Shifted.Hom.mk f t : (Shifted.mk (U.obj k α h Q c a) : Shifted (U k α h Q c)) ⟶
      Shifted.mk (U.obj k α h Q c b)) ⟶ Shifted.Hom.mk f t :=
    ⟨e, Grading.mem_of_eq (sub_self t).symm hd⟩
  refine id_map_eq_zero_of_isSumRetract (killedFunctor bad a b) (ι := PUnit.{1})
    (Y := fun _ => Shifted.shiftObj f t) ?_ fun _ => h0
  refine isSumRetract_karOfIdem (B := Shifted (U k α h Q c)) (κ := PUnit.{1}) _
    (fun _ => Shifted.Hom.mk f t) (fun _ => 𝟙 _) (fun _ => Category.id_comp _) (fun _ => e')
    (fun _ => e') ?_ fun _ => IsSumRetract.of_mem (fun _ : PUnit.{1} => Shifted.shiftObj f t) ⟨⟩
  rw [Fintype.sum_unique, Category.id_comp]
  exact Subtype.ext he

end

variable {C : QuantumGroup.CartanDatum I} {hα : ∀ i j, h i (α j) = C.cartan i j}
  {hQ0 : ∀ i, Q i i = 0}
  {hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j))}

/-- Two blocks of letters are killed if the right one passes through a killed weight. -/
theorem id_killedFunctor_blocksObj_eq_zero {bad : Set X} {ε : ℤˣ} {i : I} {lam : X} {a b r : ℕ}
    (hab : (ε : ℤ) * h i lam = (b : ℤ) - a) (t : ℤ) (hr : r ≤ b)
    (hbad : wordAct (act α) (List.replicate r (-ε, i)) lam ∈ bad) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    𝟙 ((killedFunctor bad lam (lam - h i lam • α i)).obj
      (blocksObj k α h Q c C hα hQ0 hQ ε i lam a b hab t)) = 0 := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  refine id_killedFunctor_idemObj_eq_zero ⟨List.replicate a (ε, i) ++
    List.replicate (b - r) (-ε, i), List.replicate r (-ε, i), ?_, hbad⟩ _ _
    (U.divIdem_comp_self k α h Q c hQ0 (twoBlock ε i a b) lam _ (add_wtDiv_twoBlock α h hab))
    (U.divIdem_mem_deg k α h Q c C hα hQ0 hQ (twoBlock ε i a b) lam _ (add_wtDiv_twoBlock α h hab))
  show plainWord (twoBlock ε i a b) = _
  rw [plainWord_twoBlock, List.append_assoc, List.replicate_append_replicate,
    Nat.sub_add_cancel hr]

/-- The empty sums are killed. -/
theorem id_killedFunctor_reflectZero_eq_zero {bad : Set X} (i : I) (lam : X) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    𝟙 ((killedFunctor bad lam (lam - h i lam • α i)).obj
      (reflectZero k α h Q c C hα hQ0 hQ i lam)) = 0 := by
  let _ := U.grading k α h Q c C hα hQ0 hQ
  exact (Limits.IsZero.iff_id_eq_zero _).1 (Functor.map_isZero
    (killedFunctor bad lam (lam - h i lam • α i)) (isZero_reflectZero k α h Q c C hα hQ0 hQ i lam))

end General

/-- A word that ends in more than `n` equal letters passes through an unbounded weight. -/
theorem exists_not_bounded_replicate (σ : ℤˣ) (i : Fin (m - 1)) (lam : Fin m → ℤ) {b : ℕ}
    (hb : n < b) : ∃ c ≤ b,
      ¬ IsBounded n (wordAct (act (glRoot m)) (List.replicate c (σ, i)) lam) := by
  by_cases hlam : IsBounded n lam
  · refine ⟨b, le_rfl, fun h => ?_⟩
    have hwt : wordAct (act (glRoot m)) (List.replicate b (σ, i)) lam =
        lam + (b : ℤ) • ((σ : ℤ) • glRoot m i) := by
      clear h hb
      induction b with
      | zero => simp
      | succ b ih =>
        rw [List.replicate_succ, wordAct_cons, ih, act]
        push_cast
        simp [add_smul]
        abel
    rw [hwt] at h
    have h₁ := h ⟨i, by omega⟩
    have h₂ := hlam ⟨i, by omega⟩
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      simp [glRoot, QuantumGroup.ReductiveDatum.gl, Fin.ext_iff] at h₁ <;>
      omega
  · exact ⟨0, Nat.zero_le b, by simpa using hlam⟩

variable (n) in
/-- The Rickard complexes are bounded without the unbounded weights. -/
theorem isBounded_killedRickard (i : Fin (m - 1)) (lam : Fin m → ℤ) (inverse : Bool) :
    (((toKilled (k := k) n lam (glReflect i lam)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (glRickard i lam inverse)).IsBounded := by
  refine (Set.finite_Icc (-(n : ℤ) - 1) (n + 1)).subset fun p hp => ?_
  by_contra hc
  rw [Set.mem_Icc, not_and_or] at hc
  refine hp ((Limits.IsZero.iff_id_eq_zero _).2 ?_)
  rcases inverse with - | - <;> rcases p with s | s
  · obtain ⟨r, hr, hb⟩ := exists_not_bounded_replicate (n := n) (b := s)
      (-rickardSign ((QuantumGroup.ReductiveDatum.gl m).coroot i lam)) i lam (by simp at hc; omega)
    exact id_killedFunctor_blocksObj_eq_zero (rickardSign_mul _ s) _ hr hb
  · exact id_killedFunctor_reflectZero_eq_zero i lam
  · obtain ⟨s, rfl⟩ : ∃ c, s = c + 1 := ⟨s - 1, by simp at hc; omega⟩
    exact id_killedFunctor_reflectZero_eq_zero i lam
  · obtain ⟨r, hr, hb⟩ := exists_not_bounded_replicate (n := n)
      (b := ((QuantumGroup.ReductiveDatum.gl m).coroot i lam).natAbs + (s + 1))
      (-rickardInvSign ((QuantumGroup.ReductiveDatum.gl m).coroot i lam)) i lam
      (by simp at hc; omega)
    exact id_killedFunctor_blocksObj_eq_zero (rickardInvSign_mul _ (s + 1)) _ hr hb

variable (n) in
/-- The Rickard complex `T_i 1_λ`, or `T_i^{-1} 1_λ` when `inverse` is true, without the unbounded
weights, to a weight `μ` equal to the reflected one. -/
def killedRickard (i : Fin (m - 1)) (lam mu : Fin m → ℤ) (h : glReflect i lam = mu)
    (inverse : Bool) : BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n mu) :=
  h ▸ ⟨((toKilled (k := k) n lam (glReflect i lam)).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj (glRickard i lam inverse), isBounded_killedRickard n i lam inverse⟩

end FoamCat

end
