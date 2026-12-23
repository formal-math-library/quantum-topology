/-
Words of extremal transpositions in the categorified quantum group of gl_m without unbounded
weights.
-/
import Canon.FoamCategories.LadderComplex
import Canon.Lemmas.FoamCategories.Invariance.CompletedComposition
import Canon.Lemmas.FoamCategories.Invariance.FoamationKilled
import Canon.Lemmas.FoamCategories.Invariance.KilledExtremal
import Canon.Lemmas.FoamCategories.Link.StageWeight

/-!
# Words of extremal transpositions

A letter that exchanges two labels one of which is `0` or `n` is undone by the opposite letter
once the weights that are not `n`-bounded are killed.  In terms of multiplicities: inserting such
a pair of letters multiplies the multiplicity of a word by the squares of the factorials of the
exponents, and letters of opposite signs at different nodes commute.

* `FoamCat.glQ_eq_rename_swap`, `FoamCat.isUnit_coeff_glQ`: the scalars of `gl_m`.
* `FoamCat.glDivPowObj`: shifted products of divided powers.
* `FoamCat.HasFactorialMultiplicity`: a word is a multiple of `1_λ` by the factorials of its
  exponents.
* `FoamCat.HasFactorialMultiplicity.insertTranspose`: inserting a pair of transpositions.
* `FoamCat.HasFactorialMultiplicity.commute`: letters of opposite signs at different nodes.
* `FoamCat.nonempty_completedFunctor_iso_unit`: such a word goes to an identity under a
  foamation.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup

noncomputable section

namespace FoamCat

section Scalars

variable (k : Type u) [CommRing k] {m : ℕ}

/-- The diagonal scalars of `gl_m` vanish. -/
theorem glQ_self (i : Fin (m - 1)) : glQ k m i i = 0 := by simp [glQ]

variable {k} in
/-- The shifted product of divided powers of a word in the categorified quantum group of `gl_m`. -/
abbrev glDivPowObj (w : List (ℤˣ × Fin (m - 1) × ℕ)) (lam mu : Fin m → ℤ)
    (hw : lam + Udot.wtDiv (glRoot m) w = mu) (s : ℤ) :
    GlCompletedHom (k := k) lam mu :=
  U.divPowObj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
    (glCartan m) (fun i j => (ReductiveDatum.gl m).coroot_root i j)
    (fun i => glQ_self k i) (glQ_isWeightedHomogeneous k) w lam mu hw s

variable {k} in
/-- A product of divided powers is its shifted product without shift. -/
theorem glDividedPower_eq_glDivPowObj (w : List (ℤˣ × Fin (m - 1) × ℕ)) (lam mu : Fin m → ℤ)
    (hw : lam + Udot.wtDiv (glRoot m) w = mu) :
    glDividedPower (k := k) w lam mu hw = glDivPowObj (k := k) w lam mu hw 0 :=
  U.dividedPower_eq_divPowObj (glCartan m) (fun i j => (ReductiveDatum.gl m).coroot_root i j)
    (fun i => glQ_self k i) (glQ_isWeightedHomogeneous k) w lam mu hw

/-- Exchanging the nodes exchanges the variables of the scalars of `gl_m`. -/
theorem glQ_eq_rename_swap (i j : Fin (m - 1)) :
    glQ k m i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (glQ k m j i) := by
  rcases eq_or_ne i j with rfl | hij
  · simp [glQ]
  by_cases h : (i : ℕ) = j + 1 ∨ (j : ℕ) = i + 1
  · simp [glQ, hij, Ne.symm hij, h, h.symm, add_comm]
  · obtain ⟨h₁, h₂⟩ := not_or.1 h
    simp [glQ, glScalar, hij, Ne.symm hij, h₁, h₂]

/-- The extreme coefficient of the scalars of two nodes is a unit. -/
theorem isUnit_coeff_glQ (i j : Fin (m - 1)) (hij : i ≠ j) :
    IsUnit ((glQ k m i j).coeff
      (Finsupp.single 0 (-(QuantumGroup.glCartan m).cartan i j).toNat)) := by
  rw [coeff_glQ k hij]
  exact Units.isUnit _

end Scalars

variable {k : Type u} [Field k] {m : ℕ}

/-- The functor to the completed category of endomorphisms of a weight of `gl_m` without the
weights that are not `n`-bounded, on shifted 1-morphisms. -/
abbrev glKilledUnit (k : Type u) [Field k] (n : ℕ) (lam : Fin m → ℤ) :
    letI := U.grading k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
      (glCartan m) (fun i j => (ReductiveDatum.gl m).coroot_root i j) (fun i => glQ_self k i)
      (glQ_isWeightedHomogeneous k)
    ((Shifted.mk (U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) lam) :
        Shifted (U k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m))) ⟶
            Shifted.mk (U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m)
                (glBubble k m) lam)) ⥤
      KilledHom (k := k) (α := glRoot m) (h := (ReductiveDatum.gl m).coroot) (Q := glQ k m)
        (c := glBubble k m) {nu | ¬ IsBounded n nu} lam lam :=
  letI := U.grading k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) (glCartan m)
    (fun i j => (ReductiveDatum.gl m).coroot_root i j) (fun i => glQ_self k i)
    (glQ_isWeightedHomogeneous k)
  idKaroubi (Shifted.mk (U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
      lam) : Shifted (U k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)))
          (Shifted.mk (U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m)
              (glBubble k m) lam)) ⋙
    killedFunctor {nu | ¬ IsBounded n nu} lam lam

/-- Without the weights that are not `n`-bounded, the plain sequence of a word at a weight has
the multiplicity `∏ [r]!` over the exponents `r` of its letters in shifts of the identity. -/
abbrev HasFactorialMultiplicity (k : Type u) [Field k] (n : ℕ) (lam : Fin m → ℤ)
    (w : List (ℤˣ × ℕ × ℕ)) : Prop :=
  letI := U.grading k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) (glCartan m)
    (fun i j => (ReductiveDatum.gl m).coroot_root i j) (fun i => glQ_self k i)
    (glQ_isWeightedHomogeneous k)
  WordMultiplicity (glKilledUnit k n lam) (plainWord (nodeWord m w))
    ((nodeWord m w).map fun l => qFactorial (colourVar (glCartan m) l.2.1) l.2.2).prod

/-- The identity of the weight is not killed. -/
abbrev UnitSurvives (k : Type u) [Field k] (n : ℕ) (lam : Fin m → ℤ) : Prop :=
  letI := U.grading k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) (glCartan m)
    (fun i j => (ReductiveDatum.gl m).coroot_root i j) (fun i => glQ_self k i)
    (glQ_isWeightedHomogeneous k)
  ∀ t, 𝟙 (unitImage (glKilledUnit k n lam) t) ≠ 0

/-- Words of letters are read at the nodes letter by letter. -/
theorem nodeWord_append (m : ℕ) (v w : List (ℤˣ × ℕ × ℕ)) :
    nodeWord m (v ++ w) = nodeWord m v ++ nodeWord m w :=
  List.filterMap_append

/-- A letter at a node of `gl_m`. -/
theorem nodeWord_cons {m : ℕ} (e : ℤˣ) {i : ℕ} (hi : i < m - 1) (r : ℕ)
    (w : List (ℤˣ × ℕ × ℕ)) :
    nodeWord m ((e, i, r) :: w) = (e, ⟨i, hi⟩, r) :: nodeWord m w := by
  simp [nodeWord, hi]

/-- The empty word. -/
theorem hasFactorialMultiplicity_nil (n : ℕ) (lam : Fin m → ℤ) :
    HasFactorialMultiplicity k n lam [] := by
  simpa [HasFactorialMultiplicity, nodeWord, plainWord] using
    WordMultiplicity.nil (glKilledUnit k n lam)

variable {n : ℕ} {lam : Fin m → ℤ}

/-- The weight `μ` after the word `v`, read from the labels. -/
theorem wordAct_plainWord_nodeWord (v : List (ℤˣ × ℕ × ℕ)) {l l' : List ℕ} (hl : l.length = m)
    (hlam : lam = fun i : Fin m => ((l.getD i 0 : ℕ) : ℤ)) (h : wordLabels n v l = some l') :
    wordAct (act (glRoot m)) (plainWord (nodeWord m v)) lam =
      fun i : Fin m => ((l'.getD i 0 : ℕ) : ℤ) := by
  rw [wordAct_plainWord, hlam]
  exact (weight_of_wordLabels hl h).1.symm

/-- **Inserting a pair of transpositions.**  Where the labels at the uprights `i`, `i + 1` after
`v` are `c`, `d` and one of them is `0` or `n`, the pair of letters that exchanges them and back
may be inserted. -/
theorem HasFactorialMultiplicity.insertTranspose (h0 : UnitSurvives k n lam)
    (p v : List (ℤˣ × ℕ × ℕ)) {i c d : ℕ} (hi : i < m - 1) (hd : d ≤ n)
    (hext : c = 0 ∨ c = n ∨ d = 0 ∨ d = n)
    (hμc : wordAct (act (glRoot m)) (plainWord (nodeWord m v)) lam (⟨i, by omega⟩ : Fin m) = c)
    (hμd : wordAct (act (glRoot m)) (plainWord (nodeWord m v)) lam (⟨i + 1, by omega⟩ : Fin m) = d)
    (h : HasFactorialMultiplicity k n lam (p ++ v)) :
    HasFactorialMultiplicity k n lam
      (p ++ transposeLetter i d c :: transposeLetter i c d :: v) := by
  let _ := U.grading k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
    (glCartan m) (fun i j => (ReductiveDatum.gl m).coroot_root i j) (fun i => glQ_self k i)
    (glQ_isWeightedHomogeneous k)
  let _ := completedLinear (k := k) (h := (ReductiveDatum.gl m).coroot) (Q := glQ k m)
    (c := glBubble k m) (C := glCartan m) (hα := fun i j => (ReductiveDatum.gl m).coroot_root i j)
    (hQ0 := fun i => glQ_self k i) (hQ := glQ_isWeightedHomogeneous k) lam lam
  have tri := isTriangular_killed (k := k) (h := (ReductiveDatum.gl m).coroot) (Q := glQ k m)
    (c := glBubble k m) (C := glCartan m) (hα := fun i j => (ReductiveDatum.gl m).coroot_root i j)
    (hQ0 := fun i => glQ_self k i) (hQ := glQ_isWeightedHomogeneous k) (lam := lam)
    {nu | ¬ IsBounded n nu} (glQ_eq_rename_swap k) (isUnit_coeff_glQ k)
  set N : Fin (m - 1) := ⟨i, hi⟩
  set V := plainWord (nodeWord m v)
  set μ := wordAct (act (glRoot m)) V lam
  have main : ∀ (e : ℤˣ) (r : ℕ), ((e : ℤ) * ((c : ℤ) - d) = r) →
      ((c : ℤ) + e < 0 ∨ (n : ℤ) < (c : ℤ) + e ∨ (d : ℤ) - e < 0 ∨ (n : ℤ) < (d : ℤ) - e) →
      HasFactorialMultiplicity k n lam (p ++ (e, i, r) :: (-e, i, r) :: v) := by
    intro e r hr hout
    have hkill : ∀ u : List (Letter (Fin (m - 1))),
        WordMultiplicity (glKilledUnit k n lam) (u ++ (e, N) :: V) 0 := by
      intro u hu s
      rw [mul_zero]
      refine HasMultiplicity.of_id_eq_zero (id_objectQuotient_eq_zero
        ⟨_, s, ⟨u, (e, N) :: V, rfl, ?_⟩, rfl⟩)
      intro hb
      rw [wordAct_cons] at hb
      have e₁ : act (glRoot m) (e, N) μ (⟨i, by omega⟩ : Fin m) = c + (e : ℤ) := by
        rw [← hμc]
        simp [act, glRoot, ReductiveDatum.gl, N, μ, Fin.ext_iff]
      have e₂ : act (glRoot m) (e, N) μ (⟨i + 1, by omega⟩ : Fin m) = d - (e : ℤ) := by
        rw [← hμd]
        simp [act, glRoot, ReductiveDatum.gl, N, μ, Fin.ext_iff, sub_eq_add_neg]
      have h₁ := hb (⟨i, by omega⟩ : Fin m)
      have h₂ := hb (⟨i + 1, by omega⟩ : Fin m)
      erw [e₁] at h₁
      erw [e₂] at h₂
      omega
    have hcoroot : (ReductiveDatum.gl m).coroot N μ = (c : ℤ) - d := by
      rw [← hμc, ← hμd]
      simp [ReductiveDatum.gl, N]
    have hR : WordMultiplicity (glKilledUnit k n lam) (plainWord (nodeWord m p) ++ V)
        ((nodeWord m (p ++ v)).map fun l => qFactorial (colourVar (glCartan m) l.2.1)
            l.2.2).prod := by
      simpa [HasFactorialMultiplicity, nodeWord_append, plainWord, V] using h
    have := wordMultiplicity_block (glKilledUnit k n lam) tri h0 e N V hkill _ hR r
    rw [hcoroot, hr, prod_qInt_mul_qInt_sub] at this
    have hw : plainWord (nodeWord m (p ++ (e, i, r) :: (-e, i, r) :: v)) =
        plainWord (nodeWord m p) ++ (List.replicate r (e, N) ++
            (List.replicate r (-e, N) ++ V)) := by
      simp [nodeWord_append, nodeWord_cons _ hi, plainWord, V, N]
    have hP : ((nodeWord m (p ++ (e, i, r) :: (-e, i, r) :: v)).map fun l =>
          qFactorial (colourVar (glCartan m) l.2.1) l.2.2).prod =
        qFactorial (colourVar (glCartan m) N) r * qFactorial (colourVar (glCartan m) N) r *
          ((nodeWord m (p ++ v)).map fun l =>
            qFactorial (colourVar (glCartan m) l.2.1) l.2.2).prod := by
      simp [nodeWord_append, nodeWord_cons _ hi, N]
      ring
    show WordMultiplicity _ _ _
    rw [hw, hP]
    exact this
  rcases lt_trichotomy c d with hcd | rfl | hcd
  · have := main (-1) (d - c) (by simp; omega) (by simp; omega)
    simpa [transposeLetter, hcd.le, hcd.not_ge] using this
  · simpa [transposeLetter, HasFactorialMultiplicity, nodeWord_append, nodeWord_cons _ hi,
      plainWord] using h
  · have := main 1 (c - d) (by simp; omega) (by simp; omega)
    simpa [transposeLetter, hcd.le, hcd.not_ge] using this

/-- **Commutation.**  Neighbouring letters of opposite signs at different nodes may be exchanged. -/
theorem HasFactorialMultiplicity.commute (p v : List (ℤˣ × ℕ × ℕ)) {x y : ℤˣ × ℕ × ℕ}
    (hxy : x.2.1 ≠ y.2.1) (hs : x.1 = -y.1 ∨ x.2.2 = 0 ∨ y.2.2 = 0)
    (h : HasFactorialMultiplicity k n lam (p ++ x :: y :: v)) :
    HasFactorialMultiplicity k n lam (p ++ y :: x :: v) := by
  let _ := U.grading k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
    (glCartan m) (fun i j => (ReductiveDatum.gl m).coroot_root i j) (fun i => glQ_self k i)
    (glQ_isWeightedHomogeneous k)
  obtain ⟨e', j, b⟩ := x
  obtain ⟨e, i, a⟩ := y
  simp only at hxy hs
  by_cases hi : i < m - 1
  swap
  · simpa [HasFactorialMultiplicity, nodeWord_append, nodeWord, List.filterMap_cons, hi] using h
  by_cases hj : j < m - 1
  swap
  · simpa [HasFactorialMultiplicity, nodeWord_append, nodeWord, List.filterMap_cons, hi, hj] using h
  have hP : ((nodeWord m (p ++ (e, i, a) :: (e', j, b) :: v)).map fun l =>
        qFactorial (colourVar (glCartan m) l.2.1) l.2.2).prod =
      ((nodeWord m (p ++ (e', j, b) :: (e, i, a) :: v)).map fun l =>
        qFactorial (colourVar (glCartan m) l.2.1) l.2.2).prod := by
    simp only [nodeWord_append, nodeWord_cons _ hi, nodeWord_cons _ hj, List.map_append,
      List.map_cons, List.prod_append, List.prod_cons]
    ring
  show WordMultiplicity _ _ _
  rw [hP]
  rcases hs with rfl | rfl | rfl
  · have := WordMultiplicity.commute_blocks (glKilledUnit k n lam)
      (i := (⟨i, hi⟩ : Fin (m - 1))) (j := ⟨j, hj⟩) (by simpa [Fin.ext_iff] using Ne.symm hxy)
      e a b (plainWord (nodeWord m p)) (plainWord (nodeWord m v))
      (P := ((nodeWord m (p ++ (-e, j, b) :: (e, i, a) :: v)).map fun l =>
        qFactorial (colourVar (glCartan m) l.2.1) l.2.2).prod)
      (by simpa [HasFactorialMultiplicity, nodeWord_append, nodeWord_cons _ hi,
        nodeWord_cons _ hj, plainWord] using h)
    simpa [nodeWord_append, nodeWord_cons _ hi, nodeWord_cons _ hj, plainWord] using this
  all_goals simpa [HasFactorialMultiplicity, nodeWord_append, nodeWord_cons _ hi,
    nodeWord_cons _ hj, plainWord] using h

/-- A word with the factorial multiplicity goes to the identity under a foamation. -/
theorem nonempty_completedFunctor_iso_unit
    {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)} (hΦ : IsFoamation n Φ)
    (w : List (ℤˣ × ℕ × ℕ))
    (hw : lam + Udot.wtDiv (glRoot m) (nodeWord m w) = lam)
    (h : UnitSurvives k n lam → HasFactorialMultiplicity k n lam w) :
    Nonempty ((completedFunctor Φ lam lam).obj (glDividedPower (nodeWord m w) lam lam hw) ≅
      𝟙 (completedObj Φ lam)) := by
  let _ := U.grading k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m)
    (glCartan m) (fun i j => (ReductiveDatum.gl m).coroot_root i j) (fun i => glQ_self k i)
    (glQ_isWeightedHomogeneous k)
  have e₂ := hΦ.nonempty_iso_of_killed (P := glDividedPower (nodeWord m w) lam lam hw)
    (P' := (Idempotents.toKaroubi _).obj (𝟙 (glWeight k lam))) (by
      obtain ⟨e⟩ := nonempty_killed_iso_of_wordMultiplicity (k := k)
        (h := (ReductiveDatum.gl m).coroot) (Q := glQ k m) (c := glBubble k m) (C := glCartan m)
        (hα := fun i j => (ReductiveDatum.gl m).coroot_root i j) (hQ0 := fun i => glQ_self k i)
        (hQ := glQ_isWeightedHomogeneous k) {nu | ¬ IsBounded n nu} (glQ_eq_rename_swap k)
        (isUnit_coeff_glQ k) (nodeWord m w) hw h
      rw [glDividedPower_eq_glDivPowObj]
      refine ⟨e ≪≫ eqToIso (congrArg _ (Idempotents.Karoubi.ext rfl ?_))⟩
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      funext a b
      exact (matOne_id_apply (B := Shifted (U k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m)
        (glBubble k m))) (Shifted.mk (U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m)
        (glBubble k m) lam)) a b).symm)
  obtain ⟨e⟩ := e₂
  refine ⟨e ≪≫ ?_⟩
  exact
    { hom := ⟨(Φ.mapId (glWeight k lam)).hom, by
        change Φ.map₂ (𝟙 _) ≫ _ ≫ 𝟙 _ = _
        rw [Φ.map₂_id]
        exact (Category.id_comp _).trans (Category.comp_id _)⟩
      inv := ⟨(Φ.mapId (glWeight k lam)).inv, by
        change 𝟙 _ ≫ _ ≫ Φ.map₂ (𝟙 _) = _
        rw [Φ.map₂_id]
        exact (Category.id_comp _).trans (Category.comp_id _)⟩
      hom_inv_id := Idempotents.Karoubi.hom_ext _ _ (by
        change (Φ.mapId _).hom ≫ (Φ.mapId _).inv = Φ.map₂ (𝟙 _)
        simp)
      inv_hom_id := Idempotents.Karoubi.hom_ext _ _ (by
        change (Φ.mapId _).inv ≫ (Φ.mapId _).hom = 𝟙 _
        simp) }

end FoamCat

end
