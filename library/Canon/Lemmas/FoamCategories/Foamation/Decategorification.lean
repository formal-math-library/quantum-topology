/-
A foamation recovers quantum skew Howe duality on split Grothendieck groups.
-/
import Canon.Lemmas.FoamCategories.Foamation.WebClasses
import Canon.Lemmas.FoamCategories.SkewHowe.HighestStates
import Canon.Lemmas.LinearAlgebra.FunctionalRelation

/-!
# Decategorification of a foamation

The classes of the images of words in `E_i` and `F_i` form, out of each weight, a module with
bounded weights, so they depend only on the combination of ladders in the spider.

* `FoamCat.IsFoamation.exists_webClass`: the classes of webs.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup

noncomputable section

namespace FoamCat

attribute [local instance] shiftAlgebra

variable {k : Type u} [CommRing k] {n m : ℕ}
  {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}

variable (Φ) in
/-- The classes out of the image of a weight. -/
abbrev ClassesFrom (lam nu : Fin m → ℤ) :=
  FoamK0Rat k (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k nu))

variable (Φ) in
/-- The map of a letter on classes out of the image of a weight. -/
def letterClass (lam : Fin m → ℤ) (e : ℤˣ) (i : Fin (m - 1)) (ν μ : Fin m → ℤ)
    (h : ν + signedRoot e i = μ) : ClassesFrom Φ lam ν →ₗ[RatFunc ℚ] ClassesFrom Φ lam μ :=
  postClass (wordClass Φ [(e, i)] ν μ h)

/-- A letter at a weight that is not bounded kills all classes. -/
theorem IsFoamation.letterClass_eq_zero (hΦ : IsFoamation n Φ) (lam : Fin m → ℤ) (e : ℤˣ)
    (i : Fin (m - 1)) (ν μ : Fin m → ℤ) (h : ν + signedRoot e i = μ)
    (hb : ¬ (IsBounded n ν ∧ IsBounded n μ)) : letterClass Φ lam e i ν μ h = 0 := by
  rw [letterClass, hΦ.wordClass_letter_eq_zero (e, i) ν μ h hb, postClass_zero]

/-- Two letters on classes are the class of the word of both. -/
theorem IsFoamation.letterClass_letterClass (hΦ : IsFoamation n Φ) (lam : Fin m → ℤ)
    (e e' : ℤˣ) (i j : Fin (m - 1)) (ν μ ξ : Fin m → ℤ) (h : ν + signedRoot e' j = μ)
    (h' : μ + signedRoot e i = ξ) (hw : wordAct (act (glRoot m)) [(e, i), (e', j)] ν = ξ)
    (x : ClassesFrom Φ lam ν) :
    letterClass Φ lam e i μ ξ h' (letterClass Φ lam e' j ν μ h x) =
      postClass (wordClass Φ [(e, i), (e', j)] ν ξ hw) x := by
  rw [letterClass, letterClass]
  have h1 := hΦ.wordClass_append [(e', j)] [(e, i)] ν μ ξ h h' hw
  simp only [List.singleton_append] at h1
  rw [h1, postClass_comp]
  rfl

/-- The classes out of the image of a weight form a module with bounded weights. -/
theorem IsFoamation.isBoundedModule_classes (hΦ : IsFoamation n Φ) (lam : Fin m → ℤ) :
    IsBoundedModule n Udot.indeterminate (familyOp n (letterClass Φ lam) 1)
      (familyOp n (letterClass Φ lam) (-1))
      (familyTorus (RatFunc ℚ) n (fun ν => ClassesFrom Φ lam ν) Udot.indeterminate)
      (familyWeight (RatFunc ℚ) n fun ν => ClassesFrom Φ lam ν) := by
  refine isBoundedModule_family (hΦ.letterClass_eq_zero lam) indeterminate_pow_ne_one
    (fun i ν μ μ' h₁ h₁' h₂ h₂' x _ => ?_) fun i j hij ν μ μ' ξ h₁ h₁' h₂ h₂' x _ => ?_
  · have w1 : wordAct (act (glRoot m)) [(1, i), (-1, i)] ν = ν := by
      subst h₁; exact h₁'
    have w2 : wordAct (act (glRoot m)) [(-1, i), (1, i)] ν = ν := by
      subst h₂; exact h₂'
    rw [hΦ.letterClass_letterClass lam _ _ i i ν μ ν h₁ h₁' w1,
      hΦ.letterClass_letterClass lam _ _ i i ν μ' ν h₂ h₂' w2, ← LinearMap.sub_apply,
      ← postClass_sub, hΦ.wordClass_EF_sub_FE i ν w1 w2, postClass_smul,
      show (glCartan m).d i = 1 from rfl, algebraMap_qInt_T]
    exact congrArg (fun f : ClassesFrom Φ lam ν →ₗ[RatFunc ℚ] ClassesFrom Φ lam ν =>
      qInt Udot.indeterminate ((ReductiveDatum.gl m).coroot i ν) • f x)
      ((congrArg postClass (wordClass_nil ν)).trans postClass_id)
  · have w1 : wordAct (act (glRoot m)) [(1, i), (-1, j)] ν = ξ := by
      subst h₁; exact h₁'
    have w2 : wordAct (act (glRoot m)) [(-1, j), (1, i)] ν = ξ := by
      subst h₂; exact h₂'
    rw [hΦ.letterClass_letterClass lam _ _ i j ν μ ξ h₁ h₁' w1,
      hΦ.letterClass_letterClass lam _ _ j i ν μ' ξ h₂ h₂' w2,
      hΦ.wordClass_EF_eq_FE i j hij ν ξ w1 w2]

variable (Φ) in
/-- The class of the image of a word. -/
def imageOfWord (w : List (Letter (Fin (m - 1)))) (lam mu : Fin m → ℤ)
    (hw : wordAct (act (glRoot m)) w lam = mu) : ClassesFrom Φ lam mu :=
  foamClass (Φ.map (glWord k w lam mu hw 0))

/-- The image of a word with a letter in front. -/
theorem IsFoamation.imageOfWord_cons (hΦ : IsFoamation n Φ) (l : Letter (Fin (m - 1)))
    (w : List (Letter (Fin (m - 1)))) (lam mu nu : Fin m → ℤ)
    (hw : wordAct (act (glRoot m)) w lam = mu) (hl : wordAct (act (glRoot m)) [l] mu = nu)
    (hlw : wordAct (act (glRoot m)) (l :: w) lam = nu) :
    imageOfWord Φ (l :: w) lam nu hlw =
      letterClass Φ lam l.1 l.2 mu nu hl (imageOfWord Φ w lam mu hw) := by
  refine Eq.trans ?_ (postClass_foamClass _ _).symm
  refine congrArg (TensorProduct.tmul _ _) ?_
  exact ((hΦ.wordClass_append w [l] lam mu nu hw hl hlw).trans (sumClass_comp _ _).symm)

/-- The image of a word that ends at a weight that is not bounded is zero. -/
theorem IsFoamation.imageOfWord_eq_zero (hΦ : IsFoamation n Φ) :
    ∀ (w : List (Letter (Fin (m - 1)))) (lam mu : Fin m → ℤ)
      (hw : wordAct (act (glRoot m)) w lam = mu), ¬ IsBounded n mu → imageOfWord Φ w lam mu hw = 0
  | [], lam, mu, hw, hb => by
    obtain rfl : lam = mu := hw
    refine (congrArg (TensorProduct.tmul (LaurentPolynomial ℤ) (1 : RatFunc ℚ)) ?_).trans
      (TensorProduct.tmul_zero _ _)
    exact hΦ.wordClass_nil_eq_zero lam hb
  | l :: w, lam, mu, hw, hb => by
    rw [hΦ.imageOfWord_cons l w lam _ mu rfl hw hw]
    exact LinearMap.congr_fun (hΦ.letterClass_eq_zero lam _ _ _ _ hw fun h => hb h.2) _

/-- The image of a word as a word applied to the identity in the module of classes. -/
theorem IsFoamation.letterEval_word (hΦ : IsFoamation n Φ) :
    ∀ (w : List (Letter (Fin (m - 1)))) (lam mu : Fin m → ℤ)
      (hw : wordAct (act (glRoot m)) w lam = mu),
      letterEval (familyOp n (letterClass Φ lam) 1) (familyOp n (letterClass Φ lam) (-1))
          (UdotOver.word (RatFunc ℚ) w)
          (familyAt (RatFunc ℚ) n (fun ν => ClassesFrom Φ lam ν) lam
            (imageOfWord Φ [] lam lam rfl)) =
        familyAt (RatFunc ℚ) n (fun ν => ClassesFrom Φ lam ν) mu (imageOfWord Φ w lam mu hw)
  | [], lam, mu, hw => by
    obtain rfl : lam = mu := hw
    simp only [UdotOver.word, List.map_nil, List.prod_nil, map_one]
    rfl
  | l :: w, lam, mu, hw => by
    rw [hΦ.imageOfWord_cons l w lam _ mu rfl hw hw]
    have ih := hΦ.letterEval_word w lam _ rfl
    simp only [UdotOver.word, List.map_cons, List.prod_cons, map_mul,
      Module.End.mul_apply] at ih ⊢
    rw [ih]
    exact letterEval_ι_familyAt (hΦ.letterClass_eq_zero lam) l hw _

/-- The ladders of a word as a family. -/
theorem ladderRep_word_mem (lam : Fin m → ℤ) :
    ∀ w : List (Letter (Fin (m - 1))),
      ladderRep n lam (UdotOver.word (RatFunc ℚ) w) (idFamily n lam) ∈
        supportedAt n lam (wordAct (act (glRoot m)) w lam)
  | [] => by simpa [UdotOver.word] using idFamily_mem n lam
  | l :: w => by
    simp only [UdotOver.word, List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply]
    exact ladderRep_ι_mem n lam l _ _ (ladderRep_word_mem lam w)

/-- The element of a word with a letter in front. -/
theorem glUdotWord_cons (l : Letter (Fin (m - 1))) (w : List (Letter (Fin (m - 1))))
    (lam mu nu : Fin m → ℤ) (hw : wordAct (act (glRoot m)) w lam = mu)
    (hl : wordAct (act (glRoot m)) [l] mu = nu)
    (hlw : wordAct (act (glRoot m)) (l :: w) lam = nu) :
    UdotOver.comp (glCartan m) (ReductiveDatum.gl m).root (ReductiveDatum.gl m).coroot
        (RatFunc ℚ) Udot.indeterminate lam mu nu (glGen l.1 l.2 mu nu hl)
        (glUdotWord w lam mu hw) =
      glUdotWord (l :: w) lam nu hlw := by
  unfold glGen glPower glUdotWord
  rw [UdotOver.comp_divWord]
  rfl

/-- A skew Howe functor sends a word to its ladders. -/
theorem SkewHoweFunctor.map_glUdotWord (S : SkewHoweFunctor n m) (lam : Fin m → ℤ) :
    ∀ (w : List (Letter (Fin (m - 1)))) (mu : Fin m → ℤ)
      (hw : wordAct (act (glRoot m)) w lam = mu),
      S.map lam mu (glUdotWord w lam mu hw) =
        ladderRep n lam (UdotOver.word (RatFunc ℚ) w) (idFamily n lam) mu
  | [], mu, hw => by
    obtain rfl : lam = mu := hw
    have h1 : glUdotWord [] lam lam rfl = UdotOver.one (glCartan m)
        (ReductiveDatum.gl m).root (ReductiveDatum.gl m).coroot (RatFunc ℚ)
        Udot.indeterminate lam := UdotOver.divWord_nil _ _ _ _ _ _ _
    refine (congrArg (S.map lam lam) h1).trans ?_
    rw [show UdotOver.word (RatFunc ℚ) ([] : List (Letter (Fin (m - 1)))) = 1 from rfl,
      _root_.map_one, Module.End.one_apply, idFamily]
    by_cases hl : IsBounded n lam
    · rw [if_pos hl, famAt_same]
      exact S.map_one lam hl
    · rw [if_neg hl]
      exact LinearMap.congr_fun (S.map_of_not_bounded lam lam fun h => hl h.1) _
  | l :: w, mu, hw => by
    have ih := S.map_glUdotWord lam w _ rfl
    simp only [UdotOver.word, List.map_cons, List.prod_cons, map_mul,
      Module.End.mul_apply] at ih ⊢
    rw [ladderRep_ι_apply n lam l _ (nu := wordAct (act (glRoot m)) w lam) hw, ← ih]
    refine Eq.trans ?_ (congrArg (S.map lam (wordAct (act (glRoot m)) w lam)
      (glUdotWord w lam _ rfl) ≫ ·) (S.map_gen l.1 l.2 (wordAct (act (glRoot m)) w lam) mu hw))
    refine Eq.trans ?_ (S.map_comp lam (wordAct (act (glRoot m)) w lam) mu
      (glGen l.1 l.2 _ mu hw) (glUdotWord w lam _ rfl))
    exact congrArg (S.map lam mu) (glUdotWord_cons l w lam _ mu rfl hw hw).symm

/-- The ladders of the combinations of words between two weights. -/
def wordLadders (lam mu : Fin m → ℤ) :
    ({w : List (Letter (Fin (m - 1))) // wordAct (act (glRoot m)) w lam = mu} →₀ RatFunc ℚ)
      →ₗ[RatFunc ℚ] (weightObj n lam ⟶ weightObj n mu) :=
  Finsupp.linearCombination _ fun w =>
    ladderRep n lam (UdotOver.word (RatFunc ℚ) w.1) (idFamily n lam) mu

variable (Φ) in
/-- The classes of the images of the combinations of words between two weights. -/
def wordImages (lam mu : Fin m → ℤ) :
    ({w : List (Letter (Fin (m - 1))) // wordAct (act (glRoot m)) w lam = mu} →₀ RatFunc ℚ)
      →ₗ[RatFunc ℚ] ClassesFrom Φ lam mu :=
  Finsupp.linearCombination _ fun w => imageOfWord Φ w.1 lam mu w.2

/-- The classes of images depend only on the ladders. -/
theorem IsFoamation.ker_wordLadders_le (hΦ : IsFoamation n Φ) (lam mu : Fin m → ℤ) :
    LinearMap.ker (wordLadders (n := n) lam mu) ≤ LinearMap.ker (wordImages Φ lam mu) := by
  intro a ha
  rw [LinearMap.mem_ker] at ha ⊢
  by_cases hb : IsBounded n mu
  swap
  · simp [wordImages, Finsupp.linearCombination_apply, hΦ.imageOfWord_eq_zero _ _ _ _ hb]
  set A := Finsupp.linearCombination (RatFunc ℚ)
    (fun w : {w : List (Letter (Fin (m - 1))) // wordAct (act (glRoot m)) w lam = mu} =>
      UdotOver.word (RatFunc ℚ) w.1) a with hA
  have hfam : ∀ w : {w : List (Letter (Fin (m - 1))) // wordAct (act (glRoot m)) w lam = mu},
      ladderRep n lam (UdotOver.word (RatFunc ℚ) w.1) (idFamily n lam) =
        famAt n lam mu (ladderRep n lam (UdotOver.word (RatFunc ℚ) w.1) (idFamily n lam) mu) := by
    intro w
    have h1 := ladderRep_word_mem (n := n) lam w.1
    rw [w.2] at h1
    rcases eq_famAt_of_mem n lam h1 with ⟨-, e⟩ | e
    · exact e
    · rw [e, Pi.zero_apply, map_zero]
  have hS : ladderRep n lam A (idFamily n lam) =
      famAt n lam mu (wordLadders (n := n) lam mu a) := by
    simp only [hA, wordLadders, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply]
    exact Finset.sum_congr rfl fun w _ => congrArg _ (hfam w)
  rw [ha, map_zero] at hS
  have key := letterEval_eq_zero_of_ladderRep (hΦ.isBoundedModule_classes lam) hS
    (z := familyAt (RatFunc ℚ) n (fun ν => ClassesFrom Φ lam ν) lam
      (imageOfWord Φ [] lam lam rfl)) ⟨_, rfl⟩
  have hG : letterEval (familyOp n (letterClass Φ lam) 1) (familyOp n (letterClass Φ lam) (-1)) A
      (familyAt (RatFunc ℚ) n (fun ν => ClassesFrom Φ lam ν) lam
        (imageOfWord Φ [] lam lam rfl)) =
      familyAt (RatFunc ℚ) n (fun ν => ClassesFrom Φ lam ν) mu (wordImages Φ lam mu a) := by
    simp only [hA, wordImages, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply]
    exact Finset.sum_congr rfl fun w _ => congrArg _ (hΦ.letterEval_word w.1 lam mu w.2)
  rw [key] at hG
  have h2 := congrFun hG.symm ⟨mu, hb⟩
  rwa [familyAt_same hb] at h2

/-- A foamation gives maps from webs to classes that, after any functor of quantum skew Howe duality,
send each word to the class of its image. -/
theorem IsFoamation.exists_webClass (hΦ : IsFoamation n Φ) (S : SkewHoweFunctor n m) :
    ∃ ψ : ∀ lam mu : Fin m → ℤ, (weightObj n lam ⟶ weightObj n mu) →ₗ[RatFunc ℚ]
        FoamK0Rat k (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)),
      ∀ w lam mu (hw : wordAct (act (glRoot m)) w lam = mu),
        ψ lam mu (S.map lam mu (glUdotWord w lam mu hw)) = imageOfWord Φ w lam mu hw := by
  choose ψ hψ using fun lam mu =>
    LinearMap.exists_comp_eq_of_ker_le _ _ (hΦ.ker_wordLadders_le lam mu)
  refine ⟨ψ, fun w lam mu hw => ?_⟩
  rw [S.map_glUdotWord lam w mu hw]
  have h1 := LinearMap.congr_fun (hψ lam mu) (Finsupp.single ⟨w, hw⟩ 1)
  simpa [wordLadders, wordImages] using h1

end FoamCat
