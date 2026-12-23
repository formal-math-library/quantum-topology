/-
The tensor structure of the fibre functor on Drinfeld–Yetter modules is natural.
-/
import Canon.Lemmas.Links.LieBialgebra.CasimirHom
import Canon.Published.LieBialgebra.FibreFunctor

/-!
# Naturality of the tensor structure of the fibre functor

The constraints of the Drinfeld category of Drinfeld–Yetter modules are natural for morphisms of
modules, and so is the tensor structure of the fibre functor.

## Main results

* `Published.LieBialgebra.DrinfeldYetterModule.map_assocHom`, `map_assocInv`, `map_braidInv`,
  `map_interchange`: the constraints are natural.
* `Published.LieBialgebra.DrinfeldYetterModule.map_fibreTensor`: the tensor structure of the fibre
  functor is natural.
-/

noncomputable section

open FormalHom TensorProduct

namespace Published.LieBialgebra.DrinfeldYetterModule

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] envelopingLieRingModule envelopingLieModule

/-! ### Series of linear maps that are carried to each other -/

section Series

variable {R V W X V' W' X' : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup W]
  [Module R W] [AddCommGroup X] [Module R X] [AddCommGroup V'] [Module R V'] [AddCommGroup W']
  [Module R W'] [AddCommGroup X'] [Module R X']

/-- The linear maps `s` and `t` carry the terms of the series `f` to those of the series `f'`. -/
def Carries (s : V →ₗ[R] V') (t : W →ₗ[R] W') (f : ℕ → (V →ₗ[R] W)) (f' : ℕ → (V' →ₗ[R] W')) :
    Prop :=
  ∀ n, t ∘ₗ f n = f' n ∘ₗ s

theorem Carries.comp {s : V →ₗ[R] V'} {t : W →ₗ[R] W'} {u : X →ₗ[R] X'} {f : ℕ → (V →ₗ[R] W)}
    {f' : ℕ → (V' →ₗ[R] W')} {g : ℕ → (W →ₗ[R] X)} {g' : ℕ → (W' →ₗ[R] X')}
    (hg : Carries t u g g') (hf : Carries s t f f') :
    Carries s u (FormalHom.comp g f) (FormalHom.comp g' f') := fun n => by
  rw [comp_apply, comp_apply, comp_sum, sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← LinearMap.comp_assoc, hg, LinearMap.comp_assoc, hf, LinearMap.comp_assoc]

theorem carries_const {s : V →ₗ[R] V'} {t : W →ₗ[R] W'} {f : V →ₗ[R] W} {f' : V' →ₗ[R] W'}
    (h : t ∘ₗ f = f' ∘ₗ s) : Carries s t (const f) (const f') := fun n => by
  rcases n with _ | n
  · exact h
  · simp

theorem Carries.lTensor {s : V →ₗ[R] V'} {t : W →ₗ[R] W'} {f : ℕ → (V →ₗ[R] W)}
    {f' : ℕ → (V' →ₗ[R] W')} (h : Carries s t f f') (u : X →ₗ[R] X') :
    Carries (TensorProduct.map u s) (TensorProduct.map u t) (FormalHom.lTensor X f)
      (FormalHom.lTensor X' f') := fun n =>
  TensorProduct.ext' fun x v => congrArg (u x ⊗ₜ[R] ·) (LinearMap.congr_fun (h n) v)

theorem Carries.rTensor {s : V →ₗ[R] V'} {t : W →ₗ[R] W'} {f : ℕ → (V →ₗ[R] W)}
    {f' : ℕ → (V' →ₗ[R] W')} (h : Carries s t f f') (u : X →ₗ[R] X') :
    Carries (TensorProduct.map s u) (TensorProduct.map t u) (FormalHom.rTensor X f)
      (FormalHom.rTensor X' f') := fun n =>
  TensorProduct.ext' fun v x => congrArg (· ⊗ₜ[R] u x) (LinearMap.congr_fun (h n) v)

/-- The values of a series in two variables at operators that are carried to each other. -/
theorem carries_eval {s : V →ₗ[R] V'} {a b : Module.End R V} {a' b' : Module.End R V'}
    (ha : s ∘ₗ a = a' ∘ₗ s) (hb : s ∘ₗ b = b' ∘ₗ s)
    (Φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2))) :
    Carries s s (ofSeries (Associator.eval Φ a b)) (ofSeries (Associator.eval Φ a' b')) := fun n => by
  rw [ofSeries_apply, ofSeries_apply, Associator.coeff_eval, Associator.coeff_eval]
  induction GradedCompletion.component (FreeAlgebra.gradedPart R (Fin 2)) n Φ using
    FreeAlgebra.induction with
  | grade0 c =>
    rw [AlgHom.commutes, AlgHom.commutes]
    exact LinearMap.ext fun v => s.map_smul c v
  | grade1 i =>
    rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    fin_cases i
    · exact ha
    · exact hb
  | mul x y hx hy =>
    rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
      hx, LinearMap.comp_assoc, hy, LinearMap.comp_assoc]
  | add x y hx hy => rw [map_add, map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]

end Series

variable {R L U V W X U' V' W' X' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup U] [Module R U] [LieRingModule L U] [LieModule R L U]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]
  [AddCommGroup W] [Module R W] [LieRingModule L W] [LieModule R L W]
  [AddCommGroup X] [Module R X] [LieRingModule L X] [LieModule R L X]
  [AddCommGroup U'] [Module R U'] [LieRingModule L U'] [LieModule R L U']
  [AddCommGroup V'] [Module R V'] [LieRingModule L V'] [LieModule R L V']
  [AddCommGroup W'] [Module R W'] [LieRingModule L W'] [LieModule R L W']
  [AddCommGroup X'] [Module R X'] [LieRingModule L X'] [LieModule R L X'] {B : LieBialgebra R L}
  {K : DrinfeldYetterModule B U} {M : DrinfeldYetterModule B V} {N : DrinfeldYetterModule B W}
  {P : DrinfeldYetterModule B X} {K' : DrinfeldYetterModule B U'} {M' : DrinfeldYetterModule B V'}
  {N' : DrinfeldYetterModule B W'} {P' : DrinfeldYetterModule B X'} {e : U →ₗ[R] U'}
  {f : V →ₗ[R] V'} {g : W →ₗ[R] W'} {h : X →ₗ[R] X'}

/-- The operator `Ω` is natural. -/
theorem map_casimir (hf : IsHom LieHom.id M M' f) (hg : IsHom LieHom.id N N' g) :
    TensorProduct.map f g ∘ₗ M.casimir N = M'.casimir N' ∘ₗ TensorProduct.map f g := by
  refine TensorProduct.ext' fun v w => ?_
  have hf₁ (x : L) (v : V) : f ⁅x, v⁆ = ⁅x, f v⁆ := hf.map_lie x v
  have hg₁ (x : L) (w : W) : g ⁅x, w⁆ = ⁅x, g w⁆ := hg.map_lie x w
  have hf₂ : f.lTensor L (M.coaction v) = M'.coaction (f v) := LinearMap.congr_fun hf.map_coaction v
  have hg₂ : g.lTensor L (N.coaction w) = N'.coaction (g w) := LinearMap.congr_fun hg.map_coaction w
  have h₁ (t : L ⊗[R] V) : TensorProduct.map f g (actSecond V w t) =
      actSecond V' (g w) (f.lTensor L t) := by
    induction t with
    | zero => simp
    | tmul a b => simp [actSecond_tmul, hg₁]
    | add a b ha hb => simp only [map_add, ha, hb]
  have h₂ (t : L ⊗[R] W) : TensorProduct.map f g (actFirst W v t) =
      actFirst W' (f v) (g.lTensor L t) := by
    induction t with
    | zero => simp
    | tmul a b => simp [actFirst_tmul, hf₁]
    | add a b ha hb => simp only [map_add, ha, hb]
  rw [LinearMap.comp_apply, casimir_tmul, map_add, h₁, h₂, hf₂, hg₂, LinearMap.comp_apply,
    TensorProduct.map_tmul, casimir_tmul]

omit [LieRingModule L U] [LieModule R L U] [LieRingModule L U'] [LieModule R L U'] in
theorem map_casimirTwoThree (e : U →ₗ[R] U') (hf : IsHom LieHom.id M M' f)
    (hg : IsHom LieHom.id N N' g) : TensorProduct.map e (TensorProduct.map f g) ∘ₗ
      casimirTwoThree M N U = casimirTwoThree M' N' U' ∘ₗ TensorProduct.map e (TensorProduct.map f g) :=
  TensorProduct.ext' fun u t => congrArg (e u ⊗ₜ[R] ·) (LinearMap.congr_fun (map_casimir hf hg) t)

/-- The reassociation of tensors is natural. -/
theorem map_assoc (e : U →ₗ[R] U') (f : V →ₗ[R] V') (g : W →ₗ[R] W') :
    TensorProduct.map e (TensorProduct.map f g) ∘ₗ (TensorProduct.assoc R U V W).toLinearMap =
      (TensorProduct.assoc R U' V' W').toLinearMap ∘ₗ
        TensorProduct.map (TensorProduct.map e f) g :=
  TensorProduct.ext_threefold fun _ _ _ => rfl

/-- The inverse of the reassociation of tensors is natural. -/
theorem map_assoc_symm (e : U →ₗ[R] U') (f : V →ₗ[R] V') (g : W →ₗ[R] W') :
    TensorProduct.map (TensorProduct.map e f) g ∘ₗ (TensorProduct.assoc R U V W).symm.toLinearMap =
      (TensorProduct.assoc R U' V' W').symm.toLinearMap ∘ₗ
        TensorProduct.map e (TensorProduct.map f g) := by
  refine LinearMap.ext fun t => ?_
  obtain ⟨t, rfl⟩ := (TensorProduct.assoc R U V W).surjective t
  have := LinearMap.congr_fun (map_assoc e f g) t
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at this ⊢
  rw [this, LinearEquiv.symm_apply_apply]

omit [LieRingModule L W] [LieModule R L W] [LieRingModule L W'] [LieModule R L W'] in
theorem map_casimirOneTwo (he : IsHom LieHom.id K K' e) (hf : IsHom LieHom.id M M' f)
    (g : W →ₗ[R] W') : TensorProduct.map e (TensorProduct.map f g) ∘ₗ casimirOneTwo K M W =
      casimirOneTwo K' M' W' ∘ₗ TensorProduct.map e (TensorProduct.map f g) := by
  have h₁ : TensorProduct.map (TensorProduct.map e f) g ∘ₗ (K.casimir M).rTensor W =
      (K'.casimir M').rTensor W' ∘ₗ TensorProduct.map (TensorProduct.map e f) g :=
    TensorProduct.ext' fun t w => congrArg (· ⊗ₜ[R] g w) (LinearMap.congr_fun (map_casimir he hf) t)
  change _ ∘ₗ (TensorProduct.assoc R U V W).toLinearMap ∘ₗ (K.casimir M).rTensor W ∘ₗ
    (TensorProduct.assoc R U V W).symm.toLinearMap = ((TensorProduct.assoc R U' V' W').toLinearMap ∘ₗ
      (K'.casimir M').rTensor W' ∘ₗ (TensorProduct.assoc R U' V' W').symm.toLinearMap) ∘ₗ _
  rw [← LinearMap.comp_assoc, map_assoc, LinearMap.comp_assoc, ← LinearMap.comp_assoc _ _ (TensorProduct.map _ _),
    h₁, LinearMap.comp_assoc, map_assoc_symm, LinearMap.comp_assoc, LinearMap.comp_assoc]

/-- The associativity constraint of the Drinfeld category is natural. -/
theorem map_assocHom (Φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2)))
    (he : IsHom LieHom.id K K' e) (hf : IsHom LieHom.id M M' f) (hg : IsHom LieHom.id N N' g) :
    Carries (TensorProduct.map (TensorProduct.map e f) g) (TensorProduct.map e (TensorProduct.map f g))
      (assocHom Φ K M N) (assocHom Φ K' M' N') :=
  (carries_eval (map_casimirOneTwo he hf g) (map_casimirTwoThree e hf hg) Φ).comp
    (carries_const (map_assoc e f g))

/-- The inverse of the associativity constraint of the Drinfeld category is natural. -/
theorem map_assocInv (Φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2)))
    (he : IsHom LieHom.id K K' e) (hf : IsHom LieHom.id M M' f) (hg : IsHom LieHom.id N N' g) :
    Carries (TensorProduct.map e (TensorProduct.map f g)) (TensorProduct.map (TensorProduct.map e f) g)
      (assocInv Φ K M N) (assocInv Φ K' M' N') :=
  (carries_const (map_assoc_symm e f g)).comp
    (carries_eval (map_casimirTwoThree e hf hg) (map_casimirOneTwo he hf g) Φ)

variable [Algebra ℚ R]

/-- The inverse of the braiding of the Drinfeld category is natural. -/
theorem map_braidInv (hf : IsHom LieHom.id M M' f) (hg : IsHom LieHom.id N N' g) :
    Carries (TensorProduct.map g f) (TensorProduct.map f g) (braidInv M N) (braidInv M' N') := by
  refine Carries.comp (t := TensorProduct.map f g) (fun n => ?_)
    (carries_const (TensorProduct.ext' fun _ _ => rfl))
  have h₁ : TensorProduct.map f g ∘ₗ (-M.casimir N) = (-M'.casimir N') ∘ₗ TensorProduct.map f g := by
    rw [LinearMap.comp_neg, LinearMap.neg_comp, map_casimir hf hg]
  have h₂ (n : ℕ) : TensorProduct.map f g ∘ₗ ((-M.casimir N : Module.End R (V ⊗[R] W)) ^ n) =
      ((-M'.casimir N' : Module.End R (V' ⊗[R] W')) ^ n) ∘ₗ TensorProduct.map f g := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc, h₁, LinearMap.comp_assoc]
  rw [ofSeries_apply, ofSeries_apply, PowerSeries.coeff_halfExp, PowerSeries.coeff_halfExp,
    LinearMap.comp_smul, LinearMap.smul_comp, h₂]

/-- The exchange of the middle factors is natural. -/
theorem map_interchange (Φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2)))
    (he : IsHom LieHom.id K K' e) (hf : IsHom LieHom.id M M' f) (hg : IsHom LieHom.id N N' g)
    (hh : IsHom LieHom.id P P' h) :
    Carries (TensorProduct.map (TensorProduct.map e f) (TensorProduct.map g h))
      (TensorProduct.map (TensorProduct.map e g) (TensorProduct.map f h))
      (interchange Φ K M N P) (interchange Φ K' M' N' P') :=
  (map_assocInv Φ he hg (isHom_map hf hh)).comp
    ((((map_assocHom Φ hg hf hh).comp (((map_braidInv hg hf).rTensor h).comp
      (map_assocInv Φ hf hg hh))).lTensor e).comp (map_assocHom Φ he hf (isHom_map hg hh)))

omit [Algebra ℚ R] in
/-- The identification of the coinvariants with the module is natural. -/
theorem map_coinvariantMap (hf : ∀ (x : L) v, f ⁅x, v⁆ = ⁅x, f v⁆) :
    f ∘ₗ coinvariantMap R L V = coinvariantMap R L V' ∘ₗ
      TensorProduct.map LinearMap.id f := by
  have h₁ (u : UniversalEnvelopingAlgebra R L) (v : V) :
      f (UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R L V) u v) =
        UniversalEnvelopingAlgebra.lift R (LieModule.toEnd R L V') u (f v) := by
    induction u using UniversalEnvelopingAlgebra.induction_left with
    | one => rw [map_one, map_one, Module.End.one_apply, Module.End.one_apply]
    | add a b ha hb => rw [map_add, map_add, LinearMap.add_apply, map_add, ha, hb,
        LinearMap.add_apply]
    | smul c a ha => rw [map_smul, map_smul, LinearMap.smul_apply, map_smul, ha,
        LinearMap.smul_apply]
    | ι_mul x a ha =>
      rw [map_mul, map_mul, UniversalEnvelopingAlgebra.lift_ι_apply,
        UniversalEnvelopingAlgebra.lift_ι_apply, Module.End.mul_apply, Module.End.mul_apply, ← ha]
      exact hf x _
  exact TensorProduct.ext' fun u v => h₁ _ v

/-- **The tensor structure of the fibre functor is natural.** -/
theorem map_fibreTensor (Φ : GradedCompletion (FreeAlgebra.gradedPart R (Fin 2)))
    (hf : IsHom LieHom.id M M' f) (hg : IsHom LieHom.id N N' g) (n : ℕ) (t : V ⊗[R] W) :
    TensorProduct.map f g (fibreTensor Φ M N n t) =
      fibreTensor Φ M' N' n (TensorProduct.map f g t) := by
  have hid : IsHom LieHom.id (envelopingModule B) (envelopingModule B) LinearMap.id :=
    ⟨fun _ _ => rfl, LinearMap.ext fun u =>
      LinearMap.congr_fun TensorProduct.map_id ((envelopingModule B).coaction u)⟩
  have h₁ : Carries (TensorProduct.map f g) (TensorProduct.map f g) (fibreTensor Φ M N)
      (fibreTensor Φ M' N') := by
    refine Carries.comp (t := TensorProduct.map (TensorProduct.map LinearMap.id f)
      (TensorProduct.map LinearMap.id g)) (carries_const ?_) ((map_interchange Φ hid hid hf hg).comp
        (carries_const (TensorProduct.ext' fun _ _ => rfl)))
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, map_coinvariantMap hf.map_lie,
      map_coinvariantMap hg.map_lie]
  exact LinearMap.congr_fun (h₁ n) t

end Published.LieBialgebra.DrinfeldYetterModule
