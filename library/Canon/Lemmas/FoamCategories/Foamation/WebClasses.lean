/-
Classes of sums of webs and the maps that a foamation induces on them.
-/
import Canon.FoamCategories.Foamation
import Canon.Lemmas.Bicategory.GradedDecategorification
import Canon.Lemmas.KTheory.SplitK0
import Canon.Lemmas.KacMoody.DividedPowerClasses
import Mathlib.CategoryTheory.Idempotents.FunctorExtension

/-!
# Classes of images of a foamation

The class of a formal sum of shifted 1-morphisms, the maps on split Grothendieck groups induced
by a foamation and the relations among the classes of the images of words in `E_i` and `F_i`.

* `FoamCat.sumClass`: the class of a formal sum.
* `FoamCat.postClass`: composition with a class, over `ℚ(q)`.
* `FoamCat.IsFoamation.imageClass`: the map on classes induced by a foamation.
* `FoamCat.IsFoamation.wordClass_EF_sub_FE`, `FoamCat.IsFoamation.wordClass_EF_eq_FE`: the
  commutator relations of the images.
-/

universe w v u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody KTheory

noncomputable section

namespace FoamCat

section Sums

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- The classes between two objects of formal sums of shifted 1-morphisms. -/
abbrev SumClasses (a b : FormalSums (Shifted B)) :=
  (SplitGrothendieck.mk a.as : SplitGrothendieck (Shifted B)) ⟶ SplitGrothendieck.mk b.as

variable {a b c : FormalSums (Shifted B)}

/-- The class of a formal sum of shifted 1-morphisms. -/
def sumClass (F : a ⟶ b) : SumClasses a b :=
  SplitK0.of ((Idempotents.toKaroubi _).obj F)

/-- Isomorphic sums have one class. -/
theorem sumClass_congr {F G : a ⟶ b} (e : F ≅ G) : sumClass F = sumClass G :=
  SplitK0.of_iso ((Idempotents.toKaroubi _).mapIso e)

/-- The class of a zero sum is zero. -/
theorem sumClass_of_isEmpty (F : a ⟶ b) [IsEmpty F.ι] : sumClass F = 0 := by
  refine SplitK0.of_isZero (Functor.map_isZero _ ?_)
  rw [Limits.IsZero.iff_id_eq_zero]
  funext p
  exact isEmptyElim p

/-- The class of a composite is the composite of the classes. -/
theorem sumClass_comp (F : a ⟶ b) (G : b ⟶ c) :
    sumClass (F ≫ G) = sumClass F ≫ sumClass G := by
  refine Eq.trans ?_ (SplitGrothendieck.of_comp_of (B := Shifted B) _ _).symm
  refine SplitK0.of_iso (eqToIso ?_)
  exact Idempotents.Karoubi.ext rfl
    ((Category.comp_id _).trans ((matCompMap_id F G).symm.trans (Category.id_comp _).symm))

/-- The class of the identity is the identity. -/
theorem sumClass_id (a : FormalSums (Shifted B)) : sumClass (𝟙 a) = 𝟙 _ :=
  rfl

/-- The class of a sum with one summand is the class of the summand. -/
theorem sumClass_oneSum (f : a.as ⟶ b.as) :
    sumClass (Shifted.oneSum f : a ⟶ b) = SplitGrothendieck.classOf f := by
  refine SplitK0.of_iso (eqToIso ?_)
  exact Idempotents.Karoubi.ext rfl (by simp)

/-- The variable shifts a sum with one summand. -/
theorem sumClass_oneSum_shift (f : a.as.as ⟶ b.as.as) (t : ℤ) :
    sumClass (Shifted.oneSum (Shifted.Hom.mk f t) : a ⟶ b) =
      (LaurentPolynomial.T t : LaurentPolynomial ℤ) •
        sumClass (Shifted.oneSum (Shifted.Hom.mk f 0) : a ⟶ b) := by
  rw [sumClass_oneSum, sumClass_oneSum]
  refine Eq.trans ?_ (SplitGrothendieck.T_smul_classOfShiftedIdem f 0 t (𝟙 f)
    (Category.id_comp _) (Grading.id_mem f)).symm
  exact (SplitGrothendieck.classOfShiftedIdem_congr _ (zero_add t) rfl _ _
    (Category.id_comp _) (Grading.id_mem f)).symm

end Sums

section Scalars

variable {k : Type u} [CommRing k] {n : ℕ} {a b c d : FormalSums (Shifted (NFoamDiagrams k n))}

attribute [local instance] shiftAlgebra

/-- Composition with a class, over `ℚ(q)`. -/
def postClass (g : SumClasses b c) : FoamK0Rat k a b →ₗ[RatFunc ℚ] FoamK0Rat k a c :=
  LinearMap.baseChange (RatFunc ℚ)
    (Linear.rightComp (LaurentPolynomial ℤ) (SplitGrothendieck.mk a.as) g)

/-- Composition of the class of a sum with a class. -/
theorem postClass_foamClass (F : a ⟶ b) (G : b ⟶ c) :
    postClass (sumClass G) (foamClass F) = foamClass (F ≫ G) :=
  congrArg (TensorProduct.tmul (LaurentPolynomial ℤ) (1 : RatFunc ℚ)) (sumClass_comp F G).symm

/-- Composition with a composite. -/
theorem postClass_comp (g : SumClasses b c) (g' : SumClasses c d) :
    postClass (a := a) (g ≫ g') = (postClass g').comp (postClass g) :=
  (congrArg (LinearMap.baseChange (RatFunc ℚ))
    (LinearMap.ext fun x => (Category.assoc x g g').symm :
      Linear.rightComp (LaurentPolynomial ℤ) (SplitGrothendieck.mk a.as) (g ≫ g') =
        (Linear.rightComp (LaurentPolynomial ℤ) _ g').comp
          (Linear.rightComp (LaurentPolynomial ℤ) _ g))).trans (LinearMap.baseChange_comp _ _)

/-- Composition with a difference. -/
theorem postClass_sub (g g' : SumClasses b c) :
    postClass (a := a) (g - g') = postClass g - postClass g' :=
  (congrArg (LinearMap.baseChange (RatFunc ℚ))
    (LinearMap.ext fun x => Preadditive.comp_sub x g g' :
      Linear.rightComp (LaurentPolynomial ℤ) (SplitGrothendieck.mk a.as) (g - g') =
        Linear.rightComp (LaurentPolynomial ℤ) _ g -
          Linear.rightComp (LaurentPolynomial ℤ) _ g')).trans (LinearMap.baseChange_sub _ _)

/-- Composition with a multiple of a class. -/
theorem postClass_smul (P : LaurentPolynomial ℤ) (g : SumClasses b c) :
    postClass (a := a) (P • g) =
      algebraMap (LaurentPolynomial ℤ) (RatFunc ℚ) P • postClass g :=
  ((congrArg (LinearMap.baseChange (RatFunc ℚ))
    (LinearMap.ext fun x => Linear.comp_smul _ _ _ x P g :
      Linear.rightComp (LaurentPolynomial ℤ) (SplitGrothendieck.mk a.as) (P • g) =
        P • Linear.rightComp (LaurentPolynomial ℤ) _ g)).trans
    (LinearMap.baseChange_smul _ _)).trans (algebraMap_smul (RatFunc ℚ) P _).symm

/-- Composition with the identity. -/
theorem postClass_id : postClass (a := a) (𝟙 (SplitGrothendieck.mk b.as)) = LinearMap.id :=
  (congrArg (LinearMap.baseChange (RatFunc ℚ))
    (LinearMap.ext fun x => Category.comp_id x :
      Linear.rightComp (LaurentPolynomial ℤ) (SplitGrothendieck.mk a.as) (𝟙 _) =
        LinearMap.id)).trans LinearMap.baseChange_id

/-- Composition with zero. -/
theorem postClass_zero : postClass (a := a) (0 : SumClasses b c) = 0 :=
  (congrArg (LinearMap.baseChange (RatFunc ℚ))
    (LinearMap.ext fun x => (Limits.comp_zero : x ≫ (0 : SumClasses b c) = 0) :
      Linear.rightComp (LaurentPolynomial ℤ) (SplitGrothendieck.mk a.as)
          (0 : SumClasses b c) = 0)).trans LinearMap.baseChange_zero

/-- Over `ℚ(q)` the quantum integers at the variable are those at `q`. -/
theorem algebraMap_qInt_T (c : ℤ) :
    algebraMap (LaurentPolynomial ℤ) (RatFunc ℚ)
        (QuantumGroup.qInt ((LaurentPolynomial.isUnit_T 1).unit ^ 1 : (LaurentPolynomial ℤ)ˣ) c) =
      QuantumGroup.qInt QuantumGroup.Udot.indeterminate c := by
  rw [QuantumGroup.map_qInt, ← QuantumGroup.qInt_inv QuantumGroup.Udot.indeterminate]
  congr 1
  refine Units.ext ?_
  simp [RingHom.algebraMap_toAlgebra, QuantumGroup.UdotOver.laurentEval]

end Scalars

section Images

variable {k : Type u} [CommRing k] {n m : ℕ}
  {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}

/-- The map on classes induced by a foamation. -/
def IsFoamation.imageClass (hΦ : IsFoamation n Φ) (a b : CategorifiedGl k m) :
    SumClasses a b →+ SumClasses (Φ.obj a) (Φ.obj b) :=
  haveI := hΦ.additive a b
  haveI : ((Idempotents.functorExtension₂ (a ⟶ b) (Φ.obj a ⟶ Φ.obj b)).obj
      (Φ.mapFunctor a b)).Additive :=
    ⟨fun {_ _ η θ} => Idempotents.Karoubi.Hom.ext
      ((Φ.mapFunctor a b).map_add (f := η.f) (g := θ.f))⟩
  SplitK0.map (C := Idempotents.Karoubi (a ⟶ b))
    (D := Idempotents.Karoubi (Φ.obj a ⟶ Φ.obj b))
    ((Idempotents.functorExtension₂ (a ⟶ b) (Φ.obj a ⟶ Φ.obj b)).obj (Φ.mapFunctor a b))

/-- The induced map sends the class of a sum to that of its image. -/
theorem IsFoamation.imageClass_sumClass (hΦ : IsFoamation n Φ) {a b : CategorifiedGl k m}
    (F : a ⟶ b) : hΦ.imageClass a b (sumClass F) = sumClass (Φ.map F) := by
  have := hΦ.additive a b
  have : ((Idempotents.functorExtension₂ (a ⟶ b) (Φ.obj a ⟶ Φ.obj b)).obj
      (Φ.mapFunctor a b)).Additive :=
    ⟨fun {_ _ η θ} => Idempotents.Karoubi.Hom.ext
      ((Φ.mapFunctor a b).map_add (f := η.f) (g := θ.f))⟩
  refine (SplitK0.map_of _ _).trans (SplitK0.of_iso (eqToIso ?_))
  exact Idempotents.Karoubi.ext rfl ((Category.comp_id _).trans
    ((Φ.map₂_id F).trans (Category.id_comp _).symm))

/-- The class of the image of a word. -/
abbrev wordClass (Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n))
    (w : List (Letter (Fin (m - 1)))) (lam mu : Fin m → ℤ)
    (hw : wordAct (act (glRoot m)) w lam = mu) :
    SumClasses (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) :=
  sumClass (Φ.map (glWord k w lam mu hw 0))

/-- A word with a shift has the class of a shifted word. -/
theorem sumClass_glWord (w : List (Letter (Fin (m - 1)))) (lam mu : Fin m → ℤ)
    (hw : wordAct (act (glRoot m)) w lam = mu) (t : ℤ) :
    sumClass (glWord k w lam mu hw t) =
      (LaurentPolynomial.T t : LaurentPolynomial ℤ) • sumClass (glWord k w lam mu hw 0) :=
  sumClass_oneSum_shift _ t

/-- Concatenated words have the class of the composite. -/
theorem sumClass_glWord_append (w v : List (Letter (Fin (m - 1)))) (lam mu nu : Fin m → ℤ)
    (hw : wordAct (act (glRoot m)) w lam = mu) (hv : wordAct (act (glRoot m)) v mu = nu)
    (hvw : wordAct (act (glRoot m)) (v ++ w) lam = nu) :
    sumClass (glWord k (v ++ w) lam nu hvw 0) =
      sumClass (glWord k w lam mu hw 0 ≫ glWord k v mu nu hv 0) := by
  rw [sumClass_comp]
  simp only [glWord, sumClass_oneSum]
  refine Eq.trans ?_ (SplitGrothendieck.classOf_comp
    (B := Shifted (CategorifiedGl.Diagrams k m)) _ _).symm
  congr 1

/-- The class of the image of a concatenation. -/
theorem IsFoamation.wordClass_append (hΦ : IsFoamation n Φ)
    (w v : List (Letter (Fin (m - 1)))) (lam mu nu : Fin m → ℤ)
    (hw : wordAct (act (glRoot m)) w lam = mu) (hv : wordAct (act (glRoot m)) v mu = nu)
    (hvw : wordAct (act (glRoot m)) (v ++ w) lam = nu) :
    wordClass Φ (v ++ w) lam nu hvw = wordClass Φ w lam mu hw ≫ wordClass Φ v mu nu hv := by
  rw [wordClass, ← hΦ.imageClass_sumClass, sumClass_glWord_append w v lam mu nu hw hv hvw,
    hΦ.imageClass_sumClass, sumClass_congr (Φ.mapComp _ _), sumClass_comp]

/-- The class of the image of the empty word is the identity. -/
theorem wordClass_nil (lam : Fin m → ℤ) : wordClass Φ [] lam lam rfl = 𝟙 _ :=
  (sumClass_congr (Φ.mapId (glWeight k lam))).trans (sumClass_id _)

/-- A sum of a web into an impossible place has no summands. -/
theorem sumClass_webSum_eq_zero {a b : NFoam k n} {w : List WebStep} (t : ℤ)
    (h : ¬ (wordAct (webAct n) w (eraseObject (FoamTwoCategory.label (underObj a))) =
        eraseObject (FoamTwoCategory.label (underObj b)) ∧
      eraseObject (FoamTwoCategory.label (underObj b)) ≠ none)) :
    sumClass (webSum a b w t) = 0 := by
  rw [webSum, dif_neg h]
  have : IsEmpty ((⟨PEmpty, PEmpty.elim⟩ : a ⟶ b).ι) := inferInstanceAs (IsEmpty PEmpty)
  exact sumClass_of_isEmpty _

/-- A letter at a weight that is not bounded has class zero. -/
theorem IsFoamation.wordClass_letter_eq_zero (hΦ : IsFoamation n Φ) (l : Letter (Fin (m - 1)))
    (lam mu : Fin m → ℤ) (hw : wordAct (act (glRoot m)) [l] lam = mu)
    (hb : ¬ (IsBounded n lam ∧ IsBounded n mu)) : wordClass Φ [l] lam mu hw = 0 := by
  obtain ⟨ι, -⟩ := hΦ.images
  rw [wordClass, sumClass_congr (ι [l] lam mu hw 0)]
  refine sumClass_webSum_eq_zero 0 fun h => ?_
  subst hw
  rw [rungWord, rungLetter, wordAct_nil, if_neg (by simpa [wordAct] using hb)] at h
  exact h.2 (h.1.symm.trans (by
    rcases eraseObject (FoamTwoCategory.label (underObj (Φ.obj (glWeight k lam)))) with
      _ | _ | _ <;>
      simp [rungWord, killStep, wordAct, webAct, WebStep.apply, WebStep.splitLabels]))

/-- The identity at a weight that is not bounded has class zero. -/
theorem IsFoamation.wordClass_nil_eq_zero (hΦ : IsFoamation n Φ) (lam : Fin m → ℤ)
    (hb : ¬ IsBounded n lam) : wordClass Φ [] lam lam rfl = 0 := by
  obtain ⟨ι, -⟩ := hΦ.images
  refine (sumClass_congr (ι [] lam lam rfl 0)).trans ?_
  refine sumClass_webSum_eq_zero 0 fun h => h.2 ?_
  rw [hΦ.obj_weight]
  show eraseObject (if h : IsBounded n lam then _ else none) = none
  rw [dif_neg hb]
  rfl

/-- The induced map commutes with shifts on the identity of a weight. -/
theorem IsFoamation.imageClass_smul_nil (hΦ : IsFoamation n Φ) (lam : Fin m → ℤ)
    (P : LaurentPolynomial ℤ) :
    hΦ.imageClass _ _ (P • sumClass (glWord k [] lam lam rfl 0)) =
      P • wordClass Φ [] lam lam rfl := by
  induction P using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_smul, add_smul, map_add, hp, hq]
  | C_mul_T t a =>
    rw [eq_intCast LaurentPolynomial.C a, mul_smul, mul_smul, Int.cast_smul_eq_zsmul,
      Int.cast_smul_eq_zsmul, map_zsmul]
    refine congrArg (a • ·) (((congrArg (hΦ.imageClass _ _)
      (sumClass_glWord [] lam lam rfl t).symm).trans (hΦ.imageClass_sumClass _)).trans ?_)
    obtain ⟨ι, -⟩ := hΦ.images
    refine ((sumClass_congr (ι [] lam lam rfl t)).trans ?_).trans
      (congrArg _ (sumClass_congr (ι [] lam lam rfl 0)).symm)
    unfold webSum
    split_ifs
    · exact sumClass_oneSum_shift _ t
    · have : IsEmpty ((⟨PEmpty, PEmpty.elim⟩ :
          Φ.obj (glWeight k lam) ⟶ Φ.obj (glWeight k lam)).ι) :=
        inferInstanceAs (IsEmpty PEmpty)
      rw [sumClass_of_isEmpty, smul_zero]

/-- In the additive 2-category of `gl_m` the classes of `E_i F_i` and `F_i E_i` differ by the
quantum integer. -/
theorem sumClass_glWord_EF_sub_FE (i : Fin (m - 1)) (lam : Fin m → ℤ)
    (h1 : wordAct (act (glRoot m)) [(1, i), (-1, i)] lam = lam)
    (h2 : wordAct (act (glRoot m)) [(-1, i), (1, i)] lam = lam) :
    sumClass (glWord k [(1, i), (-1, i)] lam lam h1 0) -
        sumClass (glWord k [(-1, i), (1, i)] lam lam h2 0) =
      QuantumGroup.qInt
          ((LaurentPolynomial.isUnit_T 1).unit ^ (QuantumGroup.glCartan m).d i :
            (LaurentPolynomial ℤ)ˣ)
          ((QuantumGroup.ReductiveDatum.gl m).coroot i lam) •
        sumClass (glWord k [] lam lam rfl 0) := by
  have cl := KacMoody.U.divClass_eq_classOf k (glRoot m)
    (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) (QuantumGroup.glCartan m)
    (fun a b => (QuantumGroup.ReductiveDatum.gl m).coroot_root a b) (fun a => by simp [glQ])
    (glQ_isWeightedHomogeneous k)
  have e1 : lam + QuantumGroup.Udot.wtDiv (glRoot m) [(1, i, 1), (-1, i, 1)] = lam := by
    simp [QuantumGroup.Udot.wtDiv]
  have e2 : lam + QuantumGroup.Udot.wtDiv (glRoot m) [(-1, i, 1), (1, i, 1)] = lam := by
    simp [QuantumGroup.Udot.wtDiv]
  have e0 : lam + QuantumGroup.Udot.wtDiv (glRoot m) [] = lam := by
    simp [QuantumGroup.Udot.wtDiv]
  exact Eq.trans (congrArg₂ (· - ·) ((sumClass_oneSum _).trans (cl _ (by simp) lam lam e1).symm)
    ((sumClass_oneSum _).trans (cl _ (by simp) lam lam e2).symm))
    ((KacMoody.U.divClass_E_F_sub_F_E k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot
      (glQ k m) (glBubble k m) (QuantumGroup.glCartan m)
      (fun a b => (QuantumGroup.ReductiveDatum.gl m).coroot_root a b) (fun a => by simp [glQ])
      (glQ_isWeightedHomogeneous k) i lam e1 e2 e0).trans
      (congrArg _ ((cl [] (by simp) lam lam e0).trans (sumClass_oneSum _).symm)))

/-- The classes of the images of `E_i F_i` and `F_i E_i` differ by the quantum integer. -/
theorem IsFoamation.wordClass_EF_sub_FE (hΦ : IsFoamation n Φ) (i : Fin (m - 1))
    (lam : Fin m → ℤ)
    (h1 : wordAct (act (glRoot m)) [(1, i), (-1, i)] lam = lam)
    (h2 : wordAct (act (glRoot m)) [(-1, i), (1, i)] lam = lam) :
    wordClass Φ [(1, i), (-1, i)] lam lam h1 - wordClass Φ [(-1, i), (1, i)] lam lam h2 =
      QuantumGroup.qInt
          ((LaurentPolynomial.isUnit_T 1).unit ^ (QuantumGroup.glCartan m).d i :
            (LaurentPolynomial ℤ)ˣ)
          ((QuantumGroup.ReductiveDatum.gl m).coroot i lam) •
        wordClass Φ [] lam lam rfl := by
  rw [wordClass, wordClass, ← hΦ.imageClass_sumClass, ← hΦ.imageClass_sumClass,
    ← map_sub, ← hΦ.imageClass_smul_nil]
  exact congrArg _ (sumClass_glWord_EF_sub_FE i lam h1 h2)

/-- The classes of the images of `E_i F_j` and `F_j E_i` agree for `i ≠ j`. -/
theorem IsFoamation.wordClass_EF_eq_FE (hΦ : IsFoamation n Φ) (i j : Fin (m - 1)) (hij : i ≠ j)
    (lam nu : Fin m → ℤ)
    (h1 : wordAct (act (glRoot m)) [(1, i), (-1, j)] lam = nu)
    (h2 : wordAct (act (glRoot m)) [(-1, j), (1, i)] lam = nu) :
    wordClass Φ [(1, i), (-1, j)] lam nu h1 = wordClass Φ [(-1, j), (1, i)] lam nu h2 := by
  rw [wordClass, wordClass, ← hΦ.imageClass_sumClass, ← hΦ.imageClass_sumClass]
  congr 1
  have e1 : lam + QuantumGroup.Udot.wtDiv (glRoot m) [(1, i, 1), (-1, j, 1)] = nu := by
    rw [← h1]; simp [QuantumGroup.Udot.wtDiv, wordAct, act]; abel
  have e2 : lam + QuantumGroup.Udot.wtDiv (glRoot m) [(-1, j, 1), (1, i, 1)] = nu := by
    rw [← h2]; simp [QuantumGroup.Udot.wtDiv, wordAct, act]; abel
  have cl := KacMoody.U.divClass_eq_classOf k (glRoot m)
    (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) (QuantumGroup.glCartan m)
    (fun a b => (QuantumGroup.ReductiveDatum.gl m).coroot_root a b) (fun a => by simp [glQ])
    (glQ_isWeightedHomogeneous k)
  exact Eq.trans ((sumClass_oneSum _).trans (cl _ (by simp) lam nu e1).symm)
    ((KacMoody.U.divClass_E_F_eq_F_E_of_ne k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot
      (glQ k m) (glBubble k m) (QuantumGroup.glCartan m)
      (fun a b => (QuantumGroup.ReductiveDatum.gl m).coroot_root a b) (fun a => by simp [glQ])
      (glQ_isWeightedHomogeneous k) i j hij lam nu e1 e2).trans
      ((cl _ (by simp) lam nu e2).trans (sumClass_oneSum _).symm))

end Images

end FoamCat
