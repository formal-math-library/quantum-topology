/-
The decategorification of a 2-functor out of the categorified quantum group of gl_m.
-/
import Canon.Lemmas.FurtherTheory.Foamation.ClassMap
import Canon.Lemmas.FurtherTheory.Foamation.KhovanovLauda

/-!
# Decategorification

A 2-functor out of the categorified quantum group of `gl_m` that is additive and keeps the shifts of
identities has one decategorification: the homomorphism of Khovanov and Lauda followed by its map on
split Grothendieck groups. It is determined by its values on words in `E_i` and `F_i`.

* `FurtherTheory.Foamation.linearMap_ext_word`: words span `U̇_q(gl_m)`.
* `FoamCat.IsDecategorification.map_word_shift`, `FoamCat.IsDecategorification.map_word`: the values
  on words.
* `FurtherTheory.Foamation.exists_isDecategorification`: existence.
* `FurtherTheory.Foamation.isDecategorification_of_word`: linear maps with these values on words are
  the decategorification.
-/

universe w v u u'

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup FoamCat
open Idempotents (functorExtension₂)

noncomputable section

namespace FurtherTheory.Foamation

attribute [local instance] shiftAlgebra Shifted.formalSumsHomShift

section Classes

variable {B : Type u'} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  {a b c : FormalSums (Shifted B)}

/-- The composition of classes over `ℚ(q)` extends that of the split Grothendieck category. -/
theorem comp_ofIntegral (x : SumClasses a b) (y : SumClasses b c) :
    K0Rat.comp a b c (K0Rat.ofIntegral x) (K0Rat.ofIntegral y) = K0Rat.ofIntegral (x ≫ y) := by
  unfold K0Rat.comp K0Rat.ofIntegral
  erw [LinearMap.liftBaseChange_tmul, one_smul]
  rfl

/-- A Laurent polynomial in `q⁻¹` moves onto a class as the same polynomial in the shift. -/
theorem laurentEval_inv_smul_ofIntegral (p : LaurentPolynomial ℤ) (x : SumClasses a b) :
    UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate⁻¹ p • K0Rat.ofIntegral x =
      K0Rat.ofIntegral (p • x) :=
  ((TensorProduct.tmul_smul _ _ _).trans (algebraMap_smul (RatFunc ℚ) _ _).symm).symm

/-- A Laurent polynomial in `q` moves onto a class as the same polynomial in the inverse of the
shift. -/
theorem laurentEval_smul_ofIntegral (p : LaurentPolynomial ℤ) (x : SumClasses a b) :
    UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate p • K0Rat.ofIntegral x =
      K0Rat.ofIntegral (LaurentPolynomial.invert p • x) := by
  rw [← laurentEval_inv_smul_ofIntegral]
  refine congrArg (· • _) ?_
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n a => simp [UdotOver.laurentEval_T]

end Classes

variable {k : Type u} [CommRing k] {m : ℕ}

/-- A word leads from a weight to its sum with the weight of the word. -/
theorem wordAct_eq_add_wt (w : List (Letter (Fin (m - 1)))) (lam : Fin m → ℤ) :
    wordAct (act (glRoot m)) w lam = lam + UdotOver.wt (glRoot m) w := by
  induction w with
  | nil => simp [UdotOver.wt]
  | cons l w ih =>
    rw [wordAct_cons, ih]
    simp [act, UdotOver.wt]
    abel

/-- Linear maps on a weight space of `U̇_q(gl_m)` that agree on words are equal. -/
theorem linearMap_ext_word {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
    {lam mu : Fin m → ℤ} {f g : GlUdotHom lam mu →ₗ[RatFunc ℚ] M}
    (h : ∀ w (hw : wordAct (act (glRoot m)) w lam = mu),
      f (glUdotWord w lam mu hw) = g (glUdotWord w lam mu hw)) : f = g := by
  refine LinearMap.ext_on (Submodule.span_setOfPred_mem_eq_top (R := RatFunc ℚ)) ?_
  rintro ⟨_, _⟩ ⟨w, hw, rfl⟩
  have hw' := (wordAct_eq_add_wt w lam).trans hw
  have e : glUdotWord w lam mu hw' =
      ⟨UdotOver.mkFrom _ _ _ _ _ lam (UdotOver.word _ w), Submodule.subset_span ⟨w, hw, rfl⟩⟩ :=
    Subtype.ext (congrArg (UdotOver.mkFrom _ _ _ _ _ lam) (by
      simp [UdotOver.word, UdotOver.divWordFree, dividedPowerB, qFactorial, qInt_one,
        List.map_map, Function.comp_def]))
  exact ((congrArg f e).symm.trans (h w hw')).trans (congrArg g e)

variable {B : Type u'} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  {Φ : Pseudofunctor (CategorifiedGl k m) (FormalSums (Shifted B))}

/-- **Existence of the decategorification** of a 2-functor that is additive and keeps the shifts of
identities. -/
theorem exists_isDecategorification (hadd : ∀ a b, (Φ.mapFunctor a b).Additive)
    (hshift : ∀ (a : CategorifiedGl k m) (t : ℤ),
      Nonempty (Φ.map ((𝟙 a : a ⟶ a)⟦t⟧) ≅ (𝟙 (Φ.obj a) : Φ.obj a ⟶ Φ.obj a)⟦t⟧)) :
    ∃ γ, IsDecategorification Φ γ := by
  obtain ⟨γ, hγ⟩ := exists_classMap k (m := m)
  let L (lam mu : Fin m → ℤ) : (weightClass k lam ⟶ weightClass k mu) →ₗ[LaurentPolynomial ℤ]
      SumClasses (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) :=
    { classMap Φ hadd (glWeight k lam) (glWeight k mu) with
      map_smul' := classMap_smul hadd hshift }
  let δ (lam mu : Fin m → ℤ) : GlUdotHom lam mu →ₗ[RatFunc ℚ]
      K0Rat (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu)) :=
    ((L lam mu).baseChange (RatFunc ℚ)).comp (γ lam mu)
  have hδ (s lam mu) (hs : lam + Udot.wtDiv (glRoot m) s = mu) :
      δ lam mu (AUdot.divWord _ _ _ s lam mu hs : GlIntegralHom lam mu).1 =
        K0Rat.ofIntegral (L lam mu (glDivClass k s lam mu hs)) :=
    congrArg ((L lam mu).baseChange (RatFunc ℚ)) (hγ s lam mu hs)
  have hδ_smul (lam mu) (p : LaurentPolynomial ℤ) (x : GlIntegralHom lam mu) :
      δ lam mu (p • x : GlIntegralHom lam mu).1 =
        UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate p • δ lam mu x.1 :=
    map_smul (δ lam mu) (UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate p) x.1
  have hδ_add (lam mu) (x y : GlIntegralHom lam mu) :
      δ lam mu (x + y : GlIntegralHom lam mu).1 = δ lam mu x.1 + δ lam mu y.1 :=
    map_add (δ lam mu) x.1 y.1
  have hδ_zero (lam mu) : δ lam mu (0 : GlIntegralHom lam mu).1 = 0 := map_zero (δ lam mu)
  refine ⟨δ, fun lam => ?_, fun lam mu nu x y => ?_, fun lam mu x => ?_,
    fun s lam mu hs t => ?_⟩
  · have h0 : lam + Udot.wtDiv (glRoot m) ([] : List (ℤˣ × Fin (m - 1) × ℕ)) = lam := by
      simp [Udot.wtDiv]
    refine (congrArg (fun x : GlIntegralHom lam lam => δ lam lam x.1)
      (AUdotOver.divWord_nil _ _ _ _ _ lam h0).symm).trans ((hδ [] lam lam h0).trans ?_)
    refine congrArg K0Rat.ofIntegral (Eq.trans ?_ (classMap_id hadd (glWeight k lam)))
    exact congrArg (L lam lam) (U.divClass_nil k _ _ _ _ _ _ _ _ lam h0)
  · induction x using AUdot.induction_on with
    | divWord u hu =>
      induction y using AUdot.induction_on with
      | divWord v hv =>
        have huv : lam + Udot.wtDiv (glRoot m) (u ++ v) = nu := by
          rw [UdotOver.wtDiv_append, ← hu, ← hv]
          abel
        have e : AUdot.comp _ _ _ lam mu nu (AUdot.divWord _ _ _ u mu nu hu)
            (AUdot.divWord _ _ _ v lam mu hv) = (AUdot.divWord _ _ _ (u ++ v) lam nu huv :
              GlIntegralHom lam nu) := AUdotOver.comp_divWord' _ _ _ _ _ lam mu nu u v hu hv huv
        rw [e, hδ, hδ, hδ, comp_ofIntegral]
        have hL : L lam nu (glDivClass k v lam mu hv ≫ glDivClass k u mu nu hu) =
            L lam mu (glDivClass k v lam mu hv) ≫ L mu nu (glDivClass k u mu nu hu) :=
          (classMap_comp hadd (a := glWeight k lam) (b := glWeight k mu) (c := glWeight k nu)
            (glDivClass k v lam mu hv) (glDivClass k u mu nu hu) :)
        exact congrArg K0Rat.ofIntegral ((congrArg (L lam nu)
          (U.divClass_append k _ _ _ _ _ _ _ _ u v lam mu nu hv hu huv)).trans hL)
      | zero => rw [map_zero, hδ_zero, hδ_zero, map_zero, LinearMap.zero_apply]
      | add y z hy hz => rw [map_add, hδ_add, hδ_add, map_add, LinearMap.add_apply, hy, hz]
      | smul p y hy => rw [map_smul, hδ_smul, hδ_smul, map_smul, LinearMap.smul_apply, hy]
    | zero => rw [map_zero, LinearMap.zero_apply, hδ_zero, hδ_zero, map_zero]
    | add x z hx hz => rw [map_add, LinearMap.add_apply, hδ_add, hδ_add, map_add, hx, hz]
    | smul p x hx => rw [map_smul, LinearMap.smul_apply, hδ_smul, hδ_smul, map_smul, hx]
  · induction x using AUdot.induction_on with
    | divWord s hs => exact ⟨_, (hδ s lam mu hs).symm⟩
    | zero => exact ⟨0, (TensorProduct.tmul_zero _ _).trans (hδ_zero lam mu).symm⟩
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, (TensorProduct.tmul_add _ _ _).trans
        ((congrArg₂ (· + ·) ha hb).trans (hδ_add lam mu x y).symm)⟩
    | smul p x hx =>
      obtain ⟨a, ha⟩ := hx
      rw [hδ_smul, ← ha, laurentEval_smul_ofIntegral]
      exact ⟨_, rfl⟩
  · rw [hδ_smul, hδ, laurentEval_smul_ofIntegral, LaurentPolynomial.invert_T, neg_neg, ← map_smul,
      ← of_glDivWord]
    have := functorExtension_additive Φ hadd (glWeight k lam) (glWeight k mu)
    exact congrArg K0Rat.ofIntegral (KTheory.SplitK0.map_of _ _)

/-- The power `T⁻ᵗ` acts on the integral form as `q⁻ᵗ`. -/
theorem val_T_neg_smul (t : ℤ) {lam mu : Fin m → ℤ} (x : GlIntegralHom lam mu) :
    ((LaurentPolynomial.T (-t) : LaurentPolynomial ℤ) • x).1 =
      ((Udot.indeterminate⁻¹ ^ t : (RatFunc ℚ)ˣ) : RatFunc ℚ) • x.1 := by
  refine congrArg (fun r : RatFunc ℚ => r • x.1) ((UdotOver.laurentEval_T _ _ _).trans ?_)
  rw [inv_zpow, zpow_neg]

/-- A decategorification takes `q⁻ᵗ` times a word in `E_i` and `F_i` to the class of the image of
the word with shift `t`. -/
theorem _root_.FoamCat.IsDecategorification.map_word_shift
    {γ : ∀ lam mu : Fin m → ℤ, GlUdotHom lam mu →ₗ[RatFunc ℚ]
      K0Rat (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu))} (h : IsDecategorification Φ γ)
    (w lam mu) (hw : wordAct (act (glRoot m)) w lam = mu) (t : ℤ) :
    γ lam mu (((Udot.indeterminate⁻¹ ^ t : (RatFunc ℚ)ˣ) : RatFunc ℚ) • glUdotWord w lam mu hw) =
      K0Rat.of (Φ.map (glWord k w lam mu hw t)) := by
  have hs := wtDiv_word w lam mu hw
  refine (congrArg (γ lam mu) (val_T_neg_smul t (AUdot.divWord _ _ _ _ lam mu hs)).symm).trans
    ((h.map_divWord _ lam mu hs t).trans (congrArg K0Rat.ofIntegral ?_))
  rw [glDivWord_word k w lam mu hw hs t]
  exact KTheory.SplitK0.of_iso (((Idempotents.functorExtension₂CompWhiskeringLeftToKaroubiIso _ _).app
    (Φ.mapFunctor _ _)).app _)

/-- A decategorification takes a word in `E_i` and `F_i` to the class of its image. -/
theorem _root_.FoamCat.IsDecategorification.map_word
    {γ : ∀ lam mu : Fin m → ℤ, GlUdotHom lam mu →ₗ[RatFunc ℚ]
      K0Rat (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu))} (h : IsDecategorification Φ γ)
    (w lam mu) (hw : wordAct (act (glRoot m)) w lam = mu) :
    γ lam mu (glUdotWord w lam mu hw) = K0Rat.of (Φ.map (glWord k w lam mu hw 0)) := by
  have e := h.map_word_shift w lam mu hw 0
  rwa [zpow_zero, Units.val_one, one_smul] at e

/-- For a 2-functor that is additive and keeps the shifts of identities, linear maps that take each
word in `E_i` and `F_i` to the class of its image are the decategorification. -/
theorem isDecategorification_of_word (hadd : ∀ a b, (Φ.mapFunctor a b).Additive)
    (hshift : ∀ (a : CategorifiedGl k m) (t : ℤ),
      Nonempty (Φ.map ((𝟙 a : a ⟶ a)⟦t⟧) ≅ (𝟙 (Φ.obj a) : Φ.obj a ⟶ Φ.obj a)⟦t⟧))
    {γ : ∀ lam mu : Fin m → ℤ, GlUdotHom lam mu →ₗ[RatFunc ℚ]
      K0Rat (Φ.obj (glWeight k lam)) (Φ.obj (glWeight k mu))}
    (h : ∀ w lam mu (hw : wordAct (act (glRoot m)) w lam = mu),
      γ lam mu (glUdotWord w lam mu hw) = K0Rat.of (Φ.map (glWord k w lam mu hw 0))) :
    IsDecategorification Φ γ := by
  obtain ⟨δ, hδ⟩ := exists_isDecategorification hadd hshift
  have e : γ = δ := funext fun lam => funext fun mu => linearMap_ext_word fun w hw =>
    (h w lam mu hw).trans (hδ.map_word w lam mu hw).symm
  exact e ▸ hδ

end FurtherTheory.Foamation
