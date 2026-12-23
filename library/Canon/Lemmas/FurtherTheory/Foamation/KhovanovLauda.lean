/-
The homomorphism of Khovanov and Lauda from the idempotented quantum group of gl_m over ℚ(q) to
the split Grothendieck groups of its categorification.
-/
import Canon.FoamCategories.Foamation
import Canon.Lemmas.KacMoody.DividedPowerClasses
import Canon.Lemmas.KacMoody.DividedPowerObject
import Canon.Lemmas.KacMoody.SerreMate
import Canon.Lemmas.QuantumGroup.IdempotentedBarIntegral
import Canon.Lemmas.QuantumGroup.IdempotentedLift

/-!
# The homomorphism `γ` of Khovanov and Lauda for `gl_m` over `ℚ(q)`

* `FurtherTheory.Foamation.exists_linearMap_of_divClass`: maps out of the idempotented quantum group
  over `ℚ(q)` from classes that satisfy its relations; no freeness is needed over the field.
* `FurtherTheory.Foamation.exists_classMap`: the maps that send each product of divided powers to
  the class of its 1-morphism in the categorified quantum group of `gl_m`.
* `FurtherTheory.Foamation.of_glDivWord`, `FurtherTheory.Foamation.glDivWord_word`: the shift acts on
  classes as the variable, and with exponents one the product is the 1-morphism of a word.

Khovanov and Lauda let `q` act as the shift that the library writes `{1}`, Queffelec and Rose as its
inverse; the bar involution of the quantum group exchanges the two.
-/

universe u

open CategoryTheory TensorProduct

noncomputable section

namespace FurtherTheory.Foamation

open QuantumGroup

section Udot

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

attribute [local instance] AUdot.ratFuncAlgebra

/-- **Maps out of the idempotented quantum group over `ℚ(q)`.** Let `K` be a category that is linear
over `ℤ[T, T⁻¹]`, with objects `o lam` for the weights, and let `D w` be morphisms for the signed
sequences with divided powers `w` that multiply by concatenation and satisfy the relations of the
idempotented quantum group. Then there are `ℚ(q)`-linear maps from its weight spaces to the base
changes of the morphism groups that send the product of divided powers of `w` to `D w`. -/
theorem exists_linearMap_of_divClass (hα : ∀ i j, h i (α j) = C.cartan i j)
    {K : Type*} [Category K] [Preadditive K] [Linear (LaurentPolynomial ℤ) K] (o : X → K)
    (D : ∀ (w : List (ℤˣ × I × ℕ)) (lam mu : X), lam + Udot.wtDiv α w = mu → (o lam ⟶ o mu))
    (hnil : ∀ (lam : X) (hw : lam + Udot.wtDiv α ([] : List (ℤˣ × I × ℕ)) = lam),
      D [] lam lam hw = 𝟙 (o lam))
    (happ : ∀ (u v : List (ℤˣ × I × ℕ)) (lam mu nu : X) (hv : lam + Udot.wtDiv α v = mu)
      (hu : mu + Udot.wtDiv α u = nu) (huv : lam + Udot.wtDiv α (u ++ v) = nu),
      D (u ++ v) lam nu huv = D v lam mu hv ≫ D u mu nu hu)
    (hdiv : ∀ (e : ℤˣ) (i : I) (a : ℕ) (lam mu : X)
      (hw : lam + Udot.wtDiv α [(e, i, a)] = mu)
      (hw' : lam + Udot.wtDiv α (List.replicate a (e, i, 1)) = mu),
      qFactorial ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i) a •
        D [(e, i, a)] lam mu hw = D (List.replicate a (e, i, 1)) lam mu hw')
    (hEF : ∀ (i : I) (lam : X)
      (hw : lam + Udot.wtDiv α [((1 : ℤˣ), i, 1), ((-1 : ℤˣ), i, 1)] = lam)
      (hw' : lam + Udot.wtDiv α [((-1 : ℤˣ), i, 1), ((1 : ℤˣ), i, 1)] = lam),
      D [(1, i, 1), (-1, i, 1)] lam lam hw - D [(-1, i, 1), (1, i, 1)] lam lam hw' =
        qInt ((LaurentPolynomial.isUnit_T (R := ℤ) 1).unit ^ C.d i) (h i lam) • 𝟙 (o lam))
    (hEF' : ∀ (i j : I), i ≠ j → ∀ (lam mu : X)
      (hw : lam + Udot.wtDiv α [((1 : ℤˣ), i, 1), ((-1 : ℤˣ), j, 1)] = mu)
      (hw' : lam + Udot.wtDiv α [((-1 : ℤˣ), j, 1), ((1 : ℤˣ), i, 1)] = mu),
      D [(1, i, 1), (-1, j, 1)] lam mu hw = D [(-1, j, 1), (1, i, 1)] lam mu hw')
    (hSerre : ∀ (e : ℤˣ) (i j : I), i ≠ j → ∀ (lam mu : X)
      (hw : ∀ l : Fin (C.serreExp i j + 1),
        lam + Udot.wtDiv α [(e, i, C.serreExp i j - l), (e, j, 1), (e, i, (l : ℕ))] = mu),
      ∑ l : Fin (C.serreExp i j + 1), (-1 : ℤ) ^ (l : ℕ) •
        D [(e, i, C.serreExp i j - l), (e, j, 1), (e, i, (l : ℕ))] lam mu (hw l) = 0) :
    ∃ γ : ∀ lam mu : X, Udot.Hom C α h lam mu →ₗ[RatFunc ℚ]
        RatFunc ℚ ⊗[LaurentPolynomial ℤ] (o lam ⟶ o mu),
      ∀ (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + Udot.wtDiv α w = mu),
        γ lam mu (UdotOver.divWord C α h (RatFunc ℚ) Udot.indeterminate w lam mu hw) =
          1 ⊗ₜ D w lam mu hw := by
  classical
  have hrel : ∀ (lam : X) (a : FreeAlgebra (RatFunc ℚ) (ℤˣ × I)),
      a ∈ UdotOver.relIdeal C α h (RatFunc ℚ) Udot.indeterminate lam →
        AUdot.Lift.rep α o D lam a (AUdot.Lift.single o lam lam (1 ⊗ₜ 𝟙 (o lam))) = 0 :=
    fun lam a ha =>
      AUdot.Lift.rep_apply_eq_zero_of_mem_relIdeal C α h o D lam hnil happ hdiv hEF hEF' hSerre hα
        ⟨_, rfl⟩ ha
  let T : ∀ lam mu : X, UdotOver.Hom C α h (RatFunc ℚ) Udot.indeterminate lam mu →ₗ[RatFunc ℚ]
      RatFunc ℚ ⊗[LaurentPolynomial ℤ] (o lam ⟶ o mu) := fun lam mu => (LinearMap.proj mu).comp
    ((UdotOver.evalFrom (AUdot.Lift.rep α o D lam) lam _ (hrel lam)).comp
      (UdotOver.valₗ C α h (RatFunc ℚ) Udot.indeterminate lam mu))
  refine ⟨T, fun w lam mu hw => ?_⟩
  change (UdotOver.evalFrom (AUdot.Lift.rep α o D lam) lam _ (hrel lam)
    (UdotOver.mkFrom C α h (RatFunc ℚ) Udot.indeterminate lam
      (UdotOver.divWordFree C (RatFunc ℚ) Udot.indeterminate w))) mu = _
  rw [UdotOver.evalFrom_mkFrom,
    AUdot.Lift.rep_divWordFree_single C α o D lam hnil happ hdiv w lam mu hw,
    AUdot.Lift.single_apply_same, AUdot.Lift.postComp_tmul, Category.id_comp]

/-- The bar involution fixes the products of divided powers. -/
theorem bar_divWord (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + Udot.wtDiv α w = mu) :
    Udot.bar C α h lam mu (UdotOver.divWord C α h (RatFunc ℚ) Udot.indeterminate w lam mu hw) =
      UdotOver.divWord C α h (RatFunc ℚ) Udot.indeterminate w lam mu hw :=
  Subtype.ext ((Udot.barFrom_mkFrom C α h lam _).trans (congrArg _ (Udot.bar_divWordFree C w)))

end Udot

open CategoryTheory.Bicategory FoamCat PresentedBicategory KacMoody

/-! ### The scalars of `gl_m` -/

variable (k : Type u) [CommRing k] {m : ℕ}

private theorem glQ_swap (i j : Fin (m - 1)) :
    glQ k m j i = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (glQ k m i j) := by
  rcases eq_or_ne i j with rfl | hij
  · simp [glQ]
  by_cases h : (i : ℕ) = j + 1 ∨ (j : ℕ) = i + 1
  · simp [glQ, hij, Ne.symm hij, h, h.symm, add_comm]
  · obtain ⟨h₁, h₂⟩ := not_or.1 h
    simp [glQ, glScalar, hij, Ne.symm hij, h₁, h₂]

private theorem glQ_support (i j : Fin (m - 1)) (hij : i ≠ j) :
    ∀ mon ∈ (glQ k m i j).support,
      mon = Finsupp.single 0 (-(glCartan m).cartan i j).toNat ∨
        mon 0 < (-(glCartan m).cartan i j).toNat := by
  classical
  intro mon hm
  rw [MvPolynomial.mem_support_iff] at hm
  by_cases h : (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1
  · have hc : (-(glCartan m).cartan i j).toNat = 1 := by
      rcases h with h | h <;>
        simp [glCartan, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A, hij, h]
    rw [hc]
    simp only [glQ, if_neg hij, if_pos h, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X] at hm
    by_cases h0 : Finsupp.single 0 1 = mon
    · exact Or.inl h0.symm
    · by_cases h1 : Finsupp.single 1 1 = mon
      · right
        simp [← h1]
      · simp [h0, h1] at hm
  · have hc : (-(glCartan m).cartan i j).toNat = 0 := by
      obtain ⟨h₁, h₂⟩ := not_or.1 h
      simp [glCartan, CartanDatum.typeA, CartanDatum.ofSymm, CartanMatrix.A, Fin.ext_iff]
      omega
    rw [hc]
    simp only [glQ, if_neg hij, if_neg h, MvPolynomial.coeff_C] at hm
    left
    by_contra hne
    exact hm (if_neg fun h => hne (by rw [← h, Finsupp.single_zero]))

/-! ### The variable `q` and its inverse -/

/-- A homomorphism of algebras acts on the first factor of a base change, semilinearly. -/
theorem exists_semilinear_tmul {R K K' : Type*} [CommRing R] [CommRing K] [CommRing K']
    [Algebra R K] [Algebra R K'] (φ : K →+* K') (hφ : ∀ p, φ (algebraMap R K p) = algebraMap R K' p)
    (N : Type*) [AddCommGroup N] [Module R N] :
    ∃ σ : K ⊗[R] N →ₛₗ[φ] K' ⊗[R] N, ∀ a x, σ (a ⊗ₜ x) = φ a ⊗ₜ x := by
  let f : K →ₐ[R] K' := { φ with commutes' := hφ }
  refine ⟨{ toFun := LinearMap.rTensor N f.toLinearMap, map_add' := map_add _, map_smul' := ?_ },
    fun a x => LinearMap.rTensor_tmul _ _ _ _⟩
  intro c z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    change φ (c * a) ⊗ₜ[R] x = (φ c * φ a) ⊗ₜ[R] x
    rw [map_mul]
  | add y z hy hz => rw [smul_add, map_add, map_add, smul_add, hy, hz]

/-- Substituting `q⁻¹` for `q` exchanges the values of a Laurent polynomial at `q` and `q⁻¹`. -/
theorem ratFuncBar_laurentEval_inv (p : LaurentPolynomial ℤ) :
    ratFuncBar (UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate p) =
      UdotOver.laurentEval (RatFunc ℚ) Udot.indeterminate⁻¹ p := by
  rw [AUdot.ratFuncBar_laurentEval]
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n a => simp [UdotOver.laurentEval_T]

/-! ### Classes of words -/

/-- A weight as an object of the split Grothendieck category of the categorified quantum group. -/
abbrev weightClass (lam : Fin m → ℤ) : SplitGrothendieck (Shifted (CategorifiedGl.Diagrams k m)) :=
  SplitGrothendieck.mk (Shifted.mk (U.obj k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m)
    (glBubble k m) lam))

/-- A word leads from a weight to the same weight when its letters are read as divided powers with
exponent one. -/
theorem wtDiv_word (w : List (Letter (Fin (m - 1)))) (lam mu : Fin m → ℤ)
    (hw : wordAct (act (glRoot m)) w lam = mu) :
    lam + Udot.wtDiv (glRoot m) (w.map fun l => (l.1, l.2, 1)) = mu := by
  subst hw
  induction w with
  | nil => simp [Udot.wtDiv]
  | cons l w ih =>
    simp only [List.map_cons, wordAct_cons, act, ← ih]
    simp [Udot.wtDiv]
    abel

private theorem gl_coroot_root (i j : Fin (m - 1)) :
    (ReductiveDatum.gl m).coroot i (glRoot m j) = (glCartan m).cartan i j :=
  (ReductiveDatum.gl m).coroot_root i j

private theorem glQ_self (i : Fin (m - 1)) : glQ k m i i = 0 :=
  if_pos rfl

/-- The class of the 1-morphism `E_s 1_λ`. -/
abbrev glDivClass (s : List (ℤˣ × Fin (m - 1) × ℕ)) (lam mu : Fin m → ℤ)
    (hs : lam + Udot.wtDiv (glRoot m) s = mu) : weightClass k lam ⟶ weightClass k mu :=
  U.divClass k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) (glCartan m)
    gl_coroot_root (glQ_self k) (glQ_isWeightedHomogeneous k) s lam mu hs

/-- The class of `E_s 1_λ{t}` is that of `E_s 1_λ` times the `t`-th power of the shift. -/
theorem of_glDivWord (s : List (ℤˣ × Fin (m - 1) × ℕ)) (lam mu : Fin m → ℤ)
    (hs : lam + Udot.wtDiv (glRoot m) s = mu) (t : ℤ) :
    (KTheory.SplitK0.of (glDivWord k s lam mu hs t) : weightClass k lam ⟶ weightClass k mu) =
      (LaurentPolynomial.T t : LaurentPolynomial ℤ) • glDivClass k s lam mu hs := by
  refine (congrArg KTheory.SplitK0.of (U.translate_dividedPower (glCartan m) gl_coroot_root
    (glQ_self k) (glQ_isWeightedHomogeneous k) s lam mu hs t)).trans ?_
  exact (SplitGrothendieck.T_smul_classOfShiftedIdem _ _ t _ _ _).symm

/-- The image of the identity of `f{t}` is `f{t}`. -/
theorem idemObj_id {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B] {a b : B}
    (f : a ⟶ b) (t : ℤ) {e : f ⟶ f} (he : e ≫ e = e) (hd : e ∈ Grading.deg f f 0) (h : e = 𝟙 f) :
    Shifted.idemObj f t e he hd = (Idempotents.toKaroubi _).obj
      (Shifted.oneSum (Shifted.Hom.mk f t) :
        FormalSums.of (Shifted.mk a) ⟶ FormalSums.of (Shifted.mk b)) := by
  subst h
  refine Idempotents.Karoubi.ext rfl ?_
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  exact (Mat_.embedding ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b)).map_id (Shifted.Hom.mk f t)

/-- With all exponents one `E_s 1_λ{t}` is the 1-morphism of the word. -/
theorem glDivWord_word (w : List (Letter (Fin (m - 1)))) (lam mu : Fin m → ℤ)
    (hw : wordAct (act (glRoot m)) w lam = mu)
    (hs : lam + Udot.wtDiv (glRoot m) (w.map fun l => (l.1, l.2, 1)) = mu) (t : ℤ) :
    glDivWord k (w.map fun l => (l.1, l.2, 1)) lam mu hs t =
      (Idempotents.toKaroubi _).obj (glWord k w lam mu hw t) := by
  have h1 : ∀ s ∈ w.map fun l : Letter (Fin (m - 1)) => (l.1, l.2, 1), s.2.2 ≤ 1 := fun s hs => by
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hs
    exact le_rfl
  have hid : U.divIdem k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) _ lam mu
      hs = 𝟙 _ := divIdem_eq_id_of_le_one _ h1 lam mu hs
  have hp : plainWord (w.map fun l : Letter (Fin (m - 1)) => (l.1, l.2, 1)) = w := by
    simp [plainWord, List.flatMap_map]
  have key : ∀ v (_ : v = w) (h : wordAct (act (glRoot m)) v lam = mu) r (_ : r = t),
      glWord k v lam mu h r = glWord k w lam mu hw t := by
    rintro _ rfl h _ rfl
    rfl
  refine (U.translate_dividedPower (glCartan m) gl_coroot_root (glQ_self k)
    (glQ_isWeightedHomogeneous k) _ lam mu hs t).trans ?_
  refine (idemObj_id (B := CategorifiedGl.Diagrams k m) _ _ (by rw [hid, Category.comp_id])
    (by rw [hid]; exact Grading.id_mem _) hid).trans (congrArg (Idempotents.toKaroubi _).obj ?_)
  exact key _ hp _ _ ((congrArg (· + t) (divShift_eq_zero_of_le_one _ _ h1)).trans (zero_add t))

/-- **The homomorphism of Khovanov and Lauda** for `gl_m` over `ℚ(q)`: the weight spaces of the
idempotented quantum group map linearly to the split Grothendieck groups of its categorification,
and each product of divided powers goes to the class of its 1-morphism. -/
theorem exists_classMap :
    ∃ γ : ∀ lam mu : Fin m → ℤ, GlUdotHom lam mu →ₗ[RatFunc ℚ]
        K0Rat (glWeight k lam) (glWeight k mu),
      ∀ s lam mu (hs : lam + Udot.wtDiv (glRoot m) s = mu),
        γ lam mu (UdotOver.divWord (glCartan m) (glRoot m) (ReductiveDatum.gl m).coroot (RatFunc ℚ)
          Udot.indeterminate s lam mu hs) = K0Rat.ofIntegral (glDivClass k s lam mu hs) := by
  have hu : ∀ s t, s ≠ t →
      IsUnit ((glQ k m s t).coeff (Finsupp.single 0 (-(glCartan m).cartan s t).toNat)) :=
    fun s t hst => by rw [coeff_glQ k hst]; exact Units.isUnit _
  obtain ⟨T, hT⟩ := exists_linearMap_of_divClass (glCartan m) (glRoot m)
    (ReductiveDatum.gl m).coroot gl_coroot_root (weightClass k) (glDivClass k)
    (fun lam hw => U.divClass_nil k _ _ _ _ _ gl_coroot_root (glQ_self k) _ lam hw)
    (fun u v lam mu nu hv hu huv =>
      U.divClass_append k _ _ _ _ _ gl_coroot_root (glQ_self k) _ u v lam mu nu hv hu huv)
    (fun e i a lam mu hw hw' =>
      (U.divClass_replicate k _ _ _ _ _ gl_coroot_root (glQ_self k) _ e i a lam mu hw' hw).symm)
    (fun i lam hw hw' => by
      have h0 : lam + Udot.wtDiv (glRoot m) ([] : List (ℤˣ × Fin (m - 1) × ℕ)) = lam := by
        simp [Udot.wtDiv]
      refine (U.divClass_E_F_sub_F_E k _ _ _ _ _ gl_coroot_root (glQ_self k) _ i lam hw hw'
        h0).trans ?_
      exact congrArg _ (U.divClass_nil k _ _ _ _ _ gl_coroot_root (glQ_self k) _ lam h0))
    (fun i j hij lam mu hw hw' =>
      U.divClass_E_F_eq_F_E_of_ne k _ _ _ _ _ gl_coroot_root (glQ_self k) _ i j hij lam mu hw hw')
    (fun e i j hij lam mu hw => U.sum_neg_one_pow_smul_divClass k _ _ _ _ _ gl_coroot_root
      (glQ_self k) _ (fun s t => glQ_swap k s t) hu (glQ_support k) e i j hij lam mu hw)
  choose σ hσ using fun lam mu : Fin m → ℤ =>
    @exists_semilinear_tmul (LaurentPolynomial ℤ) (RatFunc ℚ) (RatFunc ℚ) _ _ _
      AUdot.ratFuncAlgebra shiftAlgebra ratFuncBar ratFuncBar_laurentEval_inv
      (weightClass k lam ⟶ weightClass k mu) _ _
  refine ⟨fun lam mu =>
    { toFun := fun x => σ lam mu (T lam mu (Udot.bar (glCartan m) (glRoot m)
        (ReductiveDatum.gl m).coroot lam mu x))
      map_add' := fun x y => by rw [map_add, map_add, map_add]; rfl
      map_smul' := fun c x => by
        rw [map_smulₛₗ, map_smul, map_smulₛₗ, ratFuncBar_ratFuncBar]
        rfl }, fun s lam mu hs => ?_⟩
  refine ((congrArg (σ lam mu) ((congrArg (T lam mu) (bar_divWord (glCartan m) (glRoot m)
    (ReductiveDatum.gl m).coroot s lam mu hs)).trans (hT s lam mu hs))).trans
      (hσ lam mu _ _)).trans ?_
  rw [map_one]
  rfl

end FurtherTheory.Foamation

end
