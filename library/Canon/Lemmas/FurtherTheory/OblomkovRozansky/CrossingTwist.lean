/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.FunctionMap
import Canon.Lemmas.OblomkovRozansky.HyperTensorIso
import Canon.OblomkovRozansky.ClosureFunctor
import Mathlib.LinearAlgebra.ExteriorPower.Pairing

/-!
# The two crossings of two strands differ by the determinant of the dual tautological bundle

The positive crossing of two strands is the negative one with the characters `χ₁` and `χ₂⁻¹` of the
two Borel subgroups.  On the closure they give the character `b₁₁ / b₂₂`, and on the stable triples
the last coordinate of the vector has no zeros; its square times this character is that of the
volume form of the tautological bundle.  So the complexes of the closures differ by the determinant
of the dual bundle `ℬ`, in the same degrees.

## Main results

* `FurtherTheory.CrossingTwist.stableQuasiIsos_of_function`: a map with an inverse up to a function
  without zeros on the stable locus.
* `FurtherTheory.CrossingTwist.nonempty_tensorRep_of_iso`,
  `FurtherTheory.CrossingTwist.nonempty_hypercohomology_iso`: products with a bundle and
  hypercohomology in the derived category.
* `FurtherTheory.CrossingTwist.nonempty_line_iso`: the product with a line bundle whose character is
  that of such a function.
* `FurtherTheory.CrossingTwist.nonempty_closureComplex_twist`: the closures of the two crossings.
-/

noncomputable section

open CategoryTheory MatrixFactorization OblomkovRozansky
open OblomkovRozansky.FreeTriple (functions evalAt vecEntry matrixPart)
open scoped TensorProduct

namespace FurtherTheory.CrossingTwist

variable {n : ℕ}

/-- A map with a map back that composes with it to the multiplication with an element of `S`
becomes bijective after inverting `S`. -/
theorem bijective_map_of_smul {A M N : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (S : Submonoid A) (c : S) (F : M →ₗ[A] N) (G : N →ₗ[A] M)
    (hFG : ∀ y, F (G y) = (c : A) • y) (hGF : ∀ y, G (F y) = (c : A) • y) :
    Function.Bijective (LocalizedModule.map S F) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun y => ?_⟩
  · induction y using LocalizedModule.induction_on with
    | h m s =>
      rw [LocalizedModule.map_mk] at hy
      obtain ⟨d, hd⟩ := LocalizedModule.mk_eq.1 (hy.trans (LocalizedModule.zero_mk s).symm)
      refine (LocalizedModule.mk_eq.2 ⟨d * c, ?_⟩).trans (LocalizedModule.zero_mk s)
      have h := congrArg G hd
      simp only [Submonoid.smul_def, map_smul, map_zero, smul_zero, hGF] at h
      simp only [Submonoid.smul_def, smul_zero, mul_smul, smul_comm (c : A)]
      simpa only [smul_comm (c : A)] using h
  · induction y using LocalizedModule.induction_on with
    | h m s =>
      refine ⟨LocalizedModule.mk (G m) (c * s), ?_⟩
      rw [LocalizedModule.map_mk, hFG]
      exact LocalizedModule.mk_cancel_common_left c s m

/-- A map of complexes is a quasi-isomorphism on the stable locus if a map back composes with it to
the multiplication with a function that has no zero there. -/
theorem stableQuasiIsos_of_function {P Q : PeriodicComplex n} (f : P ⟶ Q) {c : functions n}
    (hc : ∀ p ∈ stableLocus n, evalAt p c ≠ 0) (g : Q.carrier →ₗ[functions n] P.carrier)
    (hg : ∀ m, g (Q.differential m) = P.differential (g m))
    (hfg : ∀ m, f.linear (g m) = c • m) (hgf : ∀ m, g (f.linear m) = c • m) :
    stableQuasiIsos n f := fun p hp => by
  refine bijective_map_of_smul (nonvanishing p) ⟨c, isUnit_iff_ne_zero.2 (hc p hp)⟩
    (PeriodicComplex.homologyMap f) (endomorphismHomologyMap g hg) (fun y => ?_) fun y => ?_ <;>
  induction y using Submodule.Quotient.induction_on with
  | H m => first
    | exact congrArg Submodule.Quotient.mk (Subtype.ext (hfg m.1))
    | exact congrArg Submodule.Quotient.mk (Subtype.ext (hgf m.1))

/-! ### Products with bundles -/

/-- The product with a bundle of finite rank on the derived category. -/
theorem nonempty_tensorRep_of_iso {P Q : PeriodicComplex n} {U : Type} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] (ρ : Representation ℂ (EquivGroup Unit n 1) U)
    (hρ : IsRationalRep unitFunctions ρ)
    (e : (stableQuasiIsos n).Q.obj P ≅ (stableQuasiIsos n).Q.obj Q) :
    Nonempty ((stableQuasiIsos n).Q.obj (P.tensorRep ρ hρ) ≅
      (stableQuasiIsos n).Q.obj (Q.tensorRep ρ hρ)) := by
  let F : PeriodicComplex n ⥤ PeriodicComplex n :=
    { obj := fun P => P.tensorRep ρ hρ
      map := fun f => PeriodicComplex.tensorRepMap ρ hρ f
      map_id := fun _ => PeriodicComplex.tensorRepMap_id ρ hρ
      map_comp := fun f g => PeriodicComplex.tensorRepMap_comp ρ hρ f g }
  have hF : (stableQuasiIsos n).IsInvertedBy (F ⋙ (stableQuasiIsos n).Q) := fun _ _ _ hf =>
    (stableQuasiIsos n).Q_inverts _ (PeriodicComplex.stableQuasiIsos_tensorRepMap ρ hρ hf)
  exact ⟨(Localization.Construction.lift _ hF).mapIso e⟩

/-- Isomorphic objects of the derived category have the same hypercohomology. -/
theorem nonempty_hypercohomology_iso {P Q : PeriodicComplex n}
    (e : (stableQuasiIsos n).Q.obj P ≅ (stableQuasiIsos n).Q.obj Q) (q t : ℤ) (ε : ZMod 2) :
    Nonempty (P.Hypercohomology q t ε ≃ₗ[ℂ] Q.Hypercohomology q t ε) := by
  let F : PeriodicComplex n ⥤ ModuleCat.{0} ℂ :=
    { obj := fun P => ModuleCat.of ℂ (P.Hypercohomology q t ε)
      map := fun f => ModuleCat.ofHom (PeriodicComplex.hypercohomologyMap f q t ε)
      map_id := fun P => by rw [PeriodicComplex.hypercohomologyMap_id]; rfl
      map_comp := fun f g => by rw [PeriodicComplex.hypercohomologyMap_comp]; rfl }
  have hF : (stableQuasiIsos n).IsInvertedBy F := fun _ _ _ hf => (LinearEquiv.ofBijective _
    (PeriodicComplex.bijective_hypercohomologyMap hf q t ε)).toModuleIso.isIso_hom
  exact ⟨((Localization.Construction.lift F hF).mapIso e).toLinearEquiv⟩

section Line

variable {P Q : PeriodicComplex n} {U : Type} [AddCommGroup U] [Module ℂ U]
  (ρ : Representation ℂ (EquivGroup Unit n 1) U) (hρ : IsRationalRep unitFunctions ρ)

/-- A map from the product with a line bundle, given by a coordinate `t` of its fibre and a map `s`
that is equivariant up to the character of that coordinate. -/
def lineMap (t : U →ₗ[ℂ] ℂ) (s : P.carrier →ₗ[functions n] Q.carrier) (κ : EquivGroup Unit n 1 → ℂ)
    (ht : ∀ h u, t (ρ h u) = κ h * t u) (hs : ∀ h m, Q.rep h (s m) = κ h • s (P.rep h m))
    (hsign : ∀ m, s (P.sign m) = Q.sign (s m))
    (hd : ∀ m, s (P.differential m) = Q.differential (s m)) : P.tensorRep ρ hρ ⟶ Q where
  linear := (TensorProduct.AlgebraTensorModule.rid ℂ (functions n) Q.carrier).toLinearMap ∘ₗ
    TensorProduct.AlgebraTensorModule.map s t
  map_rep h := LinearMap.congr_fun
    (f := ((TensorProduct.AlgebraTensorModule.rid ℂ (functions n) Q.carrier).toLinearMap ∘ₗ
      TensorProduct.AlgebraTensorModule.map s t).restrictScalars ℂ ∘ₗ P.rep.tprod ρ h)
    (g := Q.rep h ∘ₗ ((TensorProduct.AlgebraTensorModule.rid ℂ (functions n)
      Q.carrier).toLinearMap ∘ₗ TensorProduct.AlgebraTensorModule.map s t).restrictScalars ℂ)
    (TensorProduct.ext' fun m u => by simp [ht, hs, smul_smul, mul_comm])
  map_sign := LinearMap.congr_fun
    (f := ((TensorProduct.AlgebraTensorModule.rid ℂ (functions n) Q.carrier).toLinearMap ∘ₗ
      TensorProduct.AlgebraTensorModule.map s t) ∘ₗ
        TensorProduct.AlgebraTensorModule.map P.sign LinearMap.id)
    (g := Q.sign ∘ₗ (TensorProduct.AlgebraTensorModule.rid ℂ (functions n)
      Q.carrier).toLinearMap ∘ₗ TensorProduct.AlgebraTensorModule.map s t)
    (TensorProduct.AlgebraTensorModule.ext fun m u => by
      simp [hsign, LinearMap.map_smul_of_tower])
  map_differential := LinearMap.congr_fun
    (f := ((TensorProduct.AlgebraTensorModule.rid ℂ (functions n) Q.carrier).toLinearMap ∘ₗ
      TensorProduct.AlgebraTensorModule.map s t) ∘ₗ
        TensorProduct.AlgebraTensorModule.map P.differential LinearMap.id)
    (g := Q.differential ∘ₗ (TensorProduct.AlgebraTensorModule.rid ℂ (functions n)
      Q.carrier).toLinearMap ∘ₗ TensorProduct.AlgebraTensorModule.map s t)
    (TensorProduct.AlgebraTensorModule.ext fun m u => by
      simp [hd, LinearMap.map_smul_of_tower])

/-- A map `s` that is equivariant up to the character of a line bundle, with a map back `s'` up to a
function `c` without zeros on the stable locus, makes the product with the line bundle isomorphic to
its target. -/
theorem nonempty_line_iso (t : U →ₗ[ℂ] ℂ) {u₀ : U} (h₁ : t u₀ = 1) (h₀ : ∀ u, t u • u₀ = u)
    (s : P.carrier →ₗ[functions n] Q.carrier) (κ : EquivGroup Unit n 1 → ℂ)
    (ht : ∀ h u, t (ρ h u) = κ h * t u) (hs : ∀ h m, Q.rep h (s m) = κ h • s (P.rep h m))
    (hsign : ∀ m, s (P.sign m) = Q.sign (s m))
    (hd : ∀ m, s (P.differential m) = Q.differential (s m)) {c : functions n}
    (hc : ∀ p ∈ stableLocus n, evalAt p c ≠ 0) (s' : Q.carrier →ₗ[functions n] P.carrier)
    (hd' : ∀ m, s' (Q.differential m) = P.differential (s' m)) (hs₁ : ∀ m, s (s' m) = c • m)
    (hs₂ : ∀ m, s' (s m) = c • m) :
    Nonempty ((stableQuasiIsos n).Q.obj (P.tensorRep ρ hρ) ≅ (stableQuasiIsos n).Q.obj Q) := by
  let i : P.carrier →ₗ[functions n] P.carrier ⊗[ℂ] U :=
    { toFun := fun m => m ⊗ₜ[ℂ] u₀
      map_add' := fun m m' => TensorProduct.add_tmul m m' u₀
      map_smul' := fun a m => (TensorProduct.smul_tmul' a m u₀).symm }
  have hi : ∀ m, i m = m ⊗ₜ[ℂ] u₀ := fun _ => rfl
  have hback : ∀ m, (i ∘ₗ s') ((lineMap ρ hρ t s κ ht hs hsign hd).linear m) = c • m :=
    LinearMap.congr_fun
      (f := (i ∘ₗ s') ∘ₗ (TensorProduct.AlgebraTensorModule.rid ℂ (functions n)
        Q.carrier).toLinearMap ∘ₗ TensorProduct.AlgebraTensorModule.map s t)
      (g := c • (LinearMap.id : P.carrier ⊗[ℂ] U →ₗ[functions n] P.carrier ⊗[ℂ] U))
      (TensorProduct.AlgebraTensorModule.ext fun m u => by
        have e : (t u • (c • m)) ⊗ₜ[ℂ] u₀ = c • (m ⊗ₜ[ℂ] u) := by
          rw [TensorProduct.smul_tmul, h₀, TensorProduct.smul_tmul']
        simpa [hi, LinearMap.map_smul_of_tower, hs₂] using e)
  have h := stableQuasiIsos_of_function (lineMap ρ hρ t s κ ht hs hsign hd) hc (i ∘ₗ s')
    (fun m => by
      show i (s' (Q.differential m)) =
        TensorProduct.AlgebraTensorModule.map P.differential LinearMap.id (i (s' m))
      simp [hi, hd'])
    (fun m => by
      show (TensorProduct.AlgebraTensorModule.rid ℂ (functions n) Q.carrier)
        (TensorProduct.AlgebraTensorModule.map s t (i (s' m))) = c • m
      simp [hi, h₁, hs₁]) hback
  have := (stableQuasiIsos n).Q_inverts _ h
  exact ⟨asIso ((stableQuasiIsos n).Q.map (lineMap ρ hρ t s κ ht hs hsign hd))⟩

end Line

/-! ### Scaling the invariants of a twisted factorization -/

section Scale

variable {P Q : MixedFactorization (restrictedSpace n) fun _ => 0}

/-- A pointwise map that is equivariant up to a character which is trivial on the root subgroups. -/
structure IsTwistMap (L : (elementPullback P).carrier →ₗ[ℂ] (elementPullback Q).carrier)
    (ψ : EquivGroup Unit n 1 → ℂ) : Prop where
  rep : ∀ h w, (elementPullback Q).rep h (L w) = ψ h • L ((elementPullback P).rep h w)
  root : ∀ a t, ψ (rootSubgroup a t) = 1
  sign : ∀ w, (elementPullback Q).sign (L w) = L ((elementPullback P).sign w)
  diff : ∀ T z w, (elementPullback Q).diff T z (L w) = L ((elementPullback P).diff T z w)

/-- A regular function on the points of the closure that has the inverse of the character. -/
structure IsTwistFunction (ψ : EquivGroup Unit n 1 → ℂ) (c : (closureSpace n).Point → ℂ) :
    Prop where
  regular : c ∈ closureRing n
  root : ∀ a t (z : (closureSpace n).Point),
    c ((rootSubgroup a t : EquivGroup Unit n 1) • z) = c z
  torus : ∀ t (z : (closureSpace n).Point), ψ (strongIncl Unit n 1 ((), t, 1)) *
    c ((strongIncl Unit n 1 ((), t, 1))⁻¹ • z) = c z

variable {L : (elementPullback P).carrier →ₗ[ℂ] (elementPullback Q).carrier}
  {ψ : EquivGroup Unit n 1 → ℂ} {c : (closureSpace n).Point → ℂ}

/-- The scaled map takes invariant cochains to invariant cochains. -/
theorem scale_mem (hL : IsTwistMap L ψ) (hc : IsTwistFunction ψ c)
    {m : Finset (Root n 1) → (closureSpace n).Point → (elementPullback P).carrier}
    (hm : m ∈ invariantSections P) :
    (fun T z => c z • L (m T z)) ∈ invariantSections Q := by
  refine ⟨fun T => smul_mem_regularMaps hc.regular (linearMap_comp_mem_regularMaps L (hm.1 T)),
    fun t => funext fun T => funext fun z => ?_⟩
  have h : L ((monomialWeight Unit T ((), t, 1) : ℂ) • (elementPullback P).rep
      (strongIncl Unit n 1 ((), t, 1)) (m T ((strongIncl Unit n 1 ((), t, 1))⁻¹ • z))) =
      L (m T z) := congrArg L (congrFun (congrFun (hm.2 t) T) z)
  show (monomialWeight Unit T ((), t, 1) : ℂ) • (elementPullback Q).rep
    (strongIncl Unit n 1 ((), t, 1)) (c ((strongIncl Unit n 1 ((), t, 1))⁻¹ • z) •
      L (m T ((strongIncl Unit n 1 ((), t, 1))⁻¹ • z))) = _
  rw [map_smul] at h
  rw [map_smul, hL.rep, ← hc.torus t z, ← h]
  simp only [smul_smul]
  congr 1
  ring

/-- The scaled map commutes with the total operators. -/
theorem total_scale (hL : IsTwistMap L ψ) (hc : IsTwistFunction ψ c)
    {m : Finset (Root n 1) → (closureSpace n).Point → (elementPullback P).carrier}
    (hm : m ∈ (closureSpace n).cochains (elementPullback P).carrier) :
    (elementPullback Q).total (fun T z => c z • L (m T z)) =
      fun T z => c z • L ((elementPullback P).total m T z) := by
  have hce := BorelSpace.ceOn_pointwise (L := fun z => c z • L) (elementPullback P).rational
    (elementPullback Q).rational
    (fun w => smul_mem_regularMaps hc.regular (const_mem_regularMaps (L w)))
    (fun a t z w => by
      simp only [LinearMap.smul_apply, map_smul, hL.rep, hL.root, one_smul, hc.root]) Finset.univ hm
  funext T z
  refine (congrArg₂ (· + ·) (congrFun (congrFun hce T) z) ?_).trans
    ((congrArg (c z • ·) (map_add L _ _)).trans (smul_add _ _ _)).symm
  simp only [BorelSpace.act, Forms.mul, LinearMap.id_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [BorelSpace.conjParity_pow_of_parity (elementPullback Q).sign_sign
    (elementPullback Q).homogeneous.parity, BorelSpace.conjParity_pow_of_parity
    (elementPullback P).sign_sign (elementPullback P).homogeneous.parity]
  simp only [LinearMap.smul_apply, map_smul, hL.diff, smul_comm (c z)]

/-- The multiplication with a function, from the invariants of a factorization to those of a
twist. -/
def scaleSections (hL : IsTwistMap L ψ) (hc : IsTwistFunction ψ c) :
    invariantSections P →ₗ[functions n] invariantSections Q where
  toFun m := ⟨fun T z => c z • L (m.1 T z), scale_mem hL hc m.2⟩
  map_add' m m' := Subtype.ext (funext fun T => funext fun z =>
    (congrArg (c z • ·) (map_add L _ _)).trans (smul_add _ _ _))
  map_smul' f m := Subtype.ext (funext fun T => funext fun z => by
    show c z • L ((f : FreeTriple n → ℂ) (moved z) • m.1 T z) =
      (f : FreeTriple n → ℂ) (moved z) • c z • L (m.1 T z)
    rw [map_smul, smul_comm])

/-- The scaled map commutes with the differentials of the complexes of invariants. -/
theorem scaleSections_differential (hL : IsTwistMap L ψ) (hc : IsTwistFunction ψ c)
    (m : invariantSections P) : scaleSections hL hc ((invariantComplex P).differential m) =
      (invariantComplex Q).differential (scaleSections hL hc m) :=
  Subtype.ext (total_scale hL hc m.2.1).symm

/-- The scaled map preserves the parity. -/
theorem scaleSections_sign (hL : IsTwistMap L ψ) (hc : IsTwistFunction ψ c)
    (m : invariantSections P) : scaleSections hL hc ((invariantComplex P).sign m) =
      (invariantComplex Q).sign (scaleSections hL hc m) :=
  Subtype.ext (funext fun T => funext fun z => by
    show c z • L ((-1 : ℂ) ^ T.card • (elementPullback P).sign (m.1 T z)) =
      (-1 : ℂ) ^ T.card • (elementPullback Q).sign (c z • L (m.1 T z))
    rw [map_smul, map_smul, hL.sign, smul_comm])

/-- The action of `B × T_sc` on the products. -/
theorem scaleSections_rep (hL : IsTwistMap L ψ) (hc : IsTwistFunction ψ c)
    {κ : ℂ} (h : EquivGroup Unit n 1) (hκ : ∀ z, ψ (scalingPart n h) *
      c (OblomkovRozansky.leftTranslate (h.2.1 0)⁻¹ ((scalingPart n h)⁻¹ • z)) = κ * c z)
    (m : invariantSections P) : (invariantComplex Q).rep h (scaleSections hL hc m) =
      κ • scaleSections hL hc ((invariantComplex P).rep h m) :=
  Subtype.ext (funext fun T => funext fun z => by
    show (monomialWeight Unit T (scalingStrong n h) : ℂ) • (elementPullback Q).rep (scalingPart n h)
        (c (OblomkovRozansky.leftTranslate (h.2.1 0)⁻¹ ((scalingPart n h)⁻¹ • z)) •
          L (m.1 T (OblomkovRozansky.leftTranslate (h.2.1 0)⁻¹ ((scalingPart n h)⁻¹ • z)))) =
      κ • c z • L ((monomialWeight Unit T (scalingStrong n h) : ℂ) •
        (elementPullback P).rep (scalingPart n h)
          (m.1 T (OblomkovRozansky.leftTranslate (h.2.1 0)⁻¹ ((scalingPart n h)⁻¹ • z))))
    rw [map_smul, hL.rep, map_smul, smul_smul κ, ← hκ z]
    simp only [smul_smul]
    congr 1
    ring)

end Scale

/-! ### The determinant of the dual of the tautological bundle -/

/-- The value of a form of top degree on the standard basis. -/
def topValue (n : ℕ) : ⋀[ℂ]^n (Module.Dual ℂ (Fin n → ℂ)) →ₗ[ℂ] ℂ :=
  (exteriorPower.pairingDual ℂ (Fin n → ℂ) n).flip
    (exteriorPower.ιMulti ℂ n fun i => Pi.single i 1)

/-- The value of a product of `n` linear forms is the determinant of their coordinates. -/
theorem topValue_ιMulti (f : Fin n → Module.Dual ℂ (Fin n → ℂ)) :
    topValue n (exteriorPower.ιMulti ℂ n f) =
      Matrix.det (Matrix.of fun i j => f j (Pi.single i 1)) :=
  exteriorPower.pairingDual_ιMulti_ιMulti f _

/-- The volume form. -/
def volumeForm (n : ℕ) : ⋀[ℂ]^n (Module.Dual ℂ (Fin n → ℂ)) :=
  exteriorPower.ιMulti ℂ n fun i => LinearMap.proj i

/-- The value of the volume form is one. -/
theorem topValue_volumeForm : topValue n (volumeForm n) = 1 := by
  rw [volumeForm, topValue_ιMulti, ← Matrix.det_one (n := Fin n) (R := ℂ)]
  congr 1
  ext i j
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]

/-- A form of top degree is its value times the volume form. -/
theorem topValue_smul_volumeForm (u : ⋀[ℂ]^n (Module.Dual ℂ (Fin n → ℂ))) :
    topValue n u • volumeForm n = u := by
  have h1 : Module.finrank ℂ (⋀[ℂ]^n (Module.Dual ℂ (Fin n → ℂ))) = 1 := by
    rw [exteriorPower.finrank_eq, Subspace.dual_finrank_eq, Module.finrank_fin_fun, Nat.choose_self]
  have h0 : volumeForm n ≠ 0 := fun h => by
    have := topValue_volumeForm (n := n)
    rw [h, map_zero] at this
    exact zero_ne_one this
  obtain ⟨a, rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ h0).1 h1 u
  rw [map_smul, topValue_volumeForm, smul_eq_mul, mul_one]

/-- `B × T_sc` acts on the volume form by the inverse of the determinant. -/
theorem topValue_exteriorDualRep (h : EquivGroup Unit n 1)
    (u : ⋀[ℂ]^n (Module.Dual ℂ (Fin n → ℂ))) : topValue n (exteriorDualRep n n h u) =
      ((h.2.2.1 : ℂ) ^ n * (matrixPart h).val.det)⁻¹ * topValue n u := by
  conv_lhs => rw [← topValue_smul_volumeForm u, map_smul, map_smul, smul_eq_mul, mul_comm]
  congr 1
  have e : exteriorDualRep n n h (volumeForm n) = exteriorPower.ιMulti ℂ n fun i =>
      (tautologicalRep n).dual h (LinearMap.proj i) :=
    exteriorPower.map_apply_ιMulti _ _
  rw [e, topValue_ιMulti]
  have hM : (Matrix.of fun i j => (tautologicalRep n).dual h (LinearMap.proj j)
      (Pi.single i (1 : ℂ))) = ((h.2.2.1 : ℂ)⁻¹ • (matrixPart h)⁻¹.val).transpose := by
    ext i j
    show (((h⁻¹).2.2.1 : ℂˣ) : ℂ) * ((matrixPart h⁻¹).val.mulVec (Pi.single i 1)) j =
      (h.2.2.1 : ℂ)⁻¹ * (matrixPart h)⁻¹.val j i
    rw [Matrix.mulVec_single_one]
    simp [-Matrix.coe_units_inv]
    rfl
  rw [hM, Matrix.det_transpose, Matrix.det_smul, Fintype.card_fin, mul_inv, inv_pow]
  congr 1
  have := congrArg Matrix.det (Units.mul_inv (matrixPart h))
  rw [Matrix.det_mul, Matrix.det_one] at this
  exact (eq_inv_of_mul_eq_one_right this)

/-! ### Two strands -/

/-- The character `b₀₀ / b₁₁`. -/
def ratioCharacter : EquivGroup Unit 2 1 →* ℂˣ :=
  copyEntry Unit 0 0 * (copyEntry Unit 0 1)⁻¹

/-- The character `b₀₀ / b₁₁` is trivial on the root subgroups. -/
theorem ratioCharacter_rootSubgroup (a : Root 2 1) (t : ℂ) :
    ratioCharacter (rootSubgroup a t) = 1 := by
  simp [ratioCharacter, copyEntry_rootSubgroup]

/-- The function `b₁₁ / b₀₀` on the points `(b, ((X, Y, v), Y'))`. -/
def ratioFunction (z : (closureSpace 2).Point) : ℂ :=
  (MatrixFactorization.borelEntry 1 z.b * (MatrixFactorization.borelEntry 0 z.b)⁻¹ : ℂˣ)

/-- The function `b₀₀ b₁₁ v₁²`. -/
def volumeFunction (z : (closureSpace 2).Point) : ℂ :=
  (MatrixFactorization.borelEntry 0 z.b * MatrixFactorization.borelEntry 1 z.b : ℂˣ) *
    z.point.triple.v 1 ^ 2

/-- The group multiplies the function `b₁₁ / b₀₀` by the character `b₀₀ / b₁₁`. -/
theorem ratioFunction_smul (h : EquivGroup Unit 2 1) (z : (closureSpace 2).Point) :
    ratioFunction (h • z) = (ratioCharacter h : ℂ) * ratioFunction z := by
  show ((MatrixFactorization.borelEntry 1 (z.b * (h.2.1 0)⁻¹) *
      (MatrixFactorization.borelEntry 0 (z.b * (h.2.1 0)⁻¹))⁻¹ : ℂˣ) : ℂ) =
    ((MatrixFactorization.borelEntry 0 (h.2.1 0) *
      (MatrixFactorization.borelEntry 1 (h.2.1 0))⁻¹ : ℂˣ) : ℂ) *
      ((MatrixFactorization.borelEntry 1 z.b * (MatrixFactorization.borelEntry 0 z.b)⁻¹ : ℂˣ) : ℂ)
  simp only [map_mul, map_inv, mul_inv, inv_inv, Units.val_mul, Units.val_inv_eq_inv_val]
  ring

/-- The group multiplies the last coordinate of the vector by `λ b₁₁`. -/
theorem v_smul_last (h : EquivGroup Unit 2 1) (p : FreeTriple 2) :
    (h • p).v 1 = (h.2.2.1 * MatrixFactorization.borelEntry 1 (h.2.1 0) : ℂˣ) * p.v 1 := by
  have h0 : (matrixPart h).val 1 0 = 0 := FreeTriple.blockTriangular_matrixPart h (by decide)
  simp [FreeTriple.v_smul, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, mul_assoc]

/-- The group multiplies the function `b₀₀ b₁₁ v₁²` by `λ² b₁₁ / b₀₀`. -/
theorem volumeFunction_smul (h : EquivGroup Unit 2 1) (z : (closureSpace 2).Point) :
    volumeFunction (h • z) =
      ((h.2.2.1 ^ 2 * (ratioCharacter h)⁻¹ : ℂˣ) : ℂ) * volumeFunction z := by
  show ((MatrixFactorization.borelEntry 0 (z.b * (h.2.1 0)⁻¹) *
      MatrixFactorization.borelEntry 1 (z.b * (h.2.1 0)⁻¹) : ℂˣ) : ℂ) *
        (h • z.point.triple).v 1 ^ 2 =
    ((h.2.2.1 ^ 2 * (MatrixFactorization.borelEntry 0 (h.2.1 0) *
      (MatrixFactorization.borelEntry 1 (h.2.1 0))⁻¹)⁻¹ : ℂˣ) : ℂ) *
        (((MatrixFactorization.borelEntry 0 z.b * MatrixFactorization.borelEntry 1 z.b : ℂˣ) : ℂ) *
          z.point.triple.v 1 ^ 2)
  rw [v_smul_last]
  simp only [map_mul, map_inv, mul_inv, inv_inv, Units.val_mul, Units.val_inv_eq_inv_val,
    Units.val_pow_eq_pow_val]
  field_simp

/-- The function `b₁₁ / b₀₀` belongs to the twist by `b₀₀ / b₁₁`. -/
theorem isTwistFunction_ratioFunction :
    IsTwistFunction (fun h => (ratioCharacter h : ℂ)) ratioFunction where
  regular := by
    convert Subalgebra.mul_mem _ (b_mem_closureRing (n := 2) 1 1) (bInv_mem_closureRing 0) using 1
    funext z
    simp [ratioFunction]
  root a t z := by rw [ratioFunction_smul, ratioCharacter_rootSubgroup, Units.val_one, one_mul]
  torus t z := by
    rw [ratioFunction_smul, map_inv, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_mul]

/-- The function `b₀₀ b₁₁ v₁²` belongs to the twist back. -/
theorem isTwistFunction_volumeFunction :
    IsTwistFunction (fun h => ((ratioCharacter h)⁻¹ : ℂˣ)) volumeFunction where
  regular := by
    convert Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (b_mem_closureRing (n := 2) 0 0)
      (b_mem_closureRing 1 1)) (Subalgebra.pow_mem _ (point_mem_closureRing
        (triple_mem_restrictedRing (vecEntry (1 : Fin 2)).2)) 2) using 1
    rfl
  root a t z := by
    rw [volumeFunction_smul, ratioCharacter_rootSubgroup]
    simp [rootSubgroup]
  torus t z := by
    rw [volumeFunction_smul, map_inv, inv_inv, ← mul_assoc, ← Units.val_mul]
    simp [strongIncl]

variable (X : MixedFactorization (configurationSpace 2 2) (potential 2))

/-- On the closure the character of the positive crossing is `b₀₀ / b₁₁`. -/
theorem rep_restrict_twist (h : EquivGroup Unit 2 1) (w : X.carrier) :
    (elementPullback (restrictToClosureObj (X.twist (positiveCharacter (n := 2) 0)))).rep h w =
      (ratioCharacter h : ℂ) • (elementPullback (restrictToClosureObj X)).rep h w := by
  show (closureCharacter 2 h : ℂ) • (ratioCharacter h : ℂ) • X.rep (closureHom 2 h) w =
    (ratioCharacter h : ℂ) • (closureCharacter 2 h : ℂ) • X.rep (closureHom 2 h) w
  rw [smul_comm]

/-- The identity is a map from the closure of `X` to that of its twist. -/
theorem isTwistMap_twist : IsTwistMap (P := restrictToClosureObj X)
    (Q := restrictToClosureObj (X.twist (positiveCharacter (n := 2) 0))) LinearMap.id
      fun h => (ratioCharacter h : ℂ) where
  rep := rep_restrict_twist X
  root a t := by rw [ratioCharacter_rootSubgroup, Units.val_one]
  sign _ := rfl
  diff _ _ _ := rfl

/-- The identity is a map back, for the inverse character. -/
theorem isTwistMap_untwist :
    IsTwistMap (P := restrictToClosureObj (X.twist (positiveCharacter (n := 2) 0)))
      (Q := restrictToClosureObj X) LinearMap.id fun h => ((ratioCharacter h)⁻¹ : ℂˣ) where
  rep h w := by
    refine Eq.trans ?_ (congrArg _ (rep_restrict_twist X h w)).symm
    show _ = (((ratioCharacter h)⁻¹ : ℂˣ) : ℂ) • (ratioCharacter h : ℂ) • _
    rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    rfl
  root a t := by rw [ratioCharacter_rootSubgroup, inv_one, Units.val_one]
  sign _ := rfl
  diff _ _ _ := rfl

/-- The product of the two functions is the square of the last coordinate of the moved vector. -/
theorem ratioFunction_mul_volumeFunction (z : (closureSpace 2).Point) :
    ratioFunction z * volumeFunction z = (moved z).v 1 ^ 2 := by
  rw [moved, v_smul_last]
  have h := Units.ne_zero (MatrixFactorization.borelEntry 0 z.b)
  simp only [ratioFunction, volumeFunction, pointElement, Units.val_mul, Units.val_inv_eq_inv_val,
    Prod.fst_one, one_mul]
  field_simp

/-- A translation by `c` from the left multiplies the function `b₀₀ b₁₁ v₁²` by `c₀₀ c₁₁`. -/
theorem volumeFunction_leftTranslate (c : borelSubgroup 2) (z : (closureSpace 2).Point) :
    volumeFunction (OblomkovRozansky.leftTranslate c z) =
      (MatrixFactorization.borelEntry 0 c * MatrixFactorization.borelEntry 1 c : ℂˣ) *
        volumeFunction z := by
  show ((MatrixFactorization.borelEntry 0 (c * z.b) * MatrixFactorization.borelEntry 1 (c * z.b) :
    ℂˣ) : ℂ) * z.point.triple.v 1 ^ 2 = _
  rw [volumeFunction, map_mul, map_mul, mul_mul_mul_comm, Units.val_mul, mul_assoc]

/-- The character of `B × T_sc` on the volume function. -/
theorem volumeFunction_actPoint (h : EquivGroup Unit 2 1) (z : (closureSpace 2).Point) :
    (((ratioCharacter (scalingPart 2 h))⁻¹ : ℂˣ) : ℂ) *
        volumeFunction (OblomkovRozansky.leftTranslate (h.2.1 0)⁻¹ ((scalingPart 2 h)⁻¹ • z)) =
      ((h.2.2.1 : ℂ) ^ 2 * (matrixPart h).val.det)⁻¹ * volumeFunction z := by
  have h1 : ratioCharacter (scalingPart 2 h) = 1 := by
    simp [ratioCharacter, copyEntry, scalingPart]
  have h2 : ratioCharacter (scalingPart 2 h)⁻¹ = 1 := by rw [map_inv, h1, inv_one]
  have hdet : (matrixPart h).val.det = (MatrixFactorization.borelEntry 0 (h.2.1 0) *
      MatrixFactorization.borelEntry 1 (h.2.1 0) : ℂˣ) := by
    have h0 : (matrixPart h).val 1 0 = 0 := FreeTriple.blockTriangular_matrixPart h (by decide)
    rw [Matrix.det_fin_two, h0, mul_zero, sub_zero]
    rfl
  rw [volumeFunction_leftTranslate, volumeFunction_smul, h1, h2, hdet, ← mul_assoc, ← mul_assoc,
    ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul,
    ← Units.val_inv_eq_inv_val]
  congr 2
  simp [scalingPart, mul_comm]

/-- The last coordinate of a stable vector is not zero. -/
theorem v_last_ne_zero {p : FreeTriple 2} (hp : p ∈ stableLocus 2) : p.v 1 ≠ 0 := fun h => by
  obtain ⟨M, hM, hv⟩ := (mem_stableLocus_iff_adjoin p).1 hp fun _ => 1
  have h0 : M 1 0 = 0 := by
    clear hv
    induction hM using Algebra.adjoin_induction with
    | mem A hA =>
      rcases hA with rfl | rfl
      · exact p.upper (by decide)
      · exact p.strictlyUpper (by decide)
    | algebraMap c => simp [Matrix.algebraMap_matrix_apply]
    | add A B _ _ hA hB => simp [hA, hB]
    | mul A B _ _ hA hB => simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hB]
  have h1 := congrFun hv 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, h] at h1

/-- **The two crossings of two strands.** Twisting the action by the characters of the positive
crossing divides the complex of the closure by the determinant of the dual `ℬ` of the tautological
bundle. -/
theorem nonempty_closureComplex_twist : Nonempty
    ((stableQuasiIsos 2).Q.obj ((closureComplex (X.twist (positiveCharacter (n := 2)
      0))).tensorExteriorDual 2) ≅ (stableQuasiIsos 2).Q.obj (closureComplex X)) :=
  nonempty_line_iso (exteriorDualRep 2 2) (isRationalRep_exteriorDualRep 2) (topValue 2)
    topValue_volumeForm topValue_smul_volumeForm
    (scaleSections (isTwistMap_untwist X) isTwistFunction_volumeFunction)
    (fun h => ((h.2.2.1 : ℂ) ^ 2 * (matrixPart h).val.det)⁻¹) topValue_exteriorDualRep
    (fun h m => scaleSections_rep (isTwistMap_untwist X) isTwistFunction_volumeFunction h
      (volumeFunction_actPoint h) m)
    (scaleSections_sign _ _) (scaleSections_differential _ _) (c := vecEntry 1 ^ 2)
    (fun p hp => by
      rw [map_pow]
      exact pow_ne_zero 2 (v_last_ne_zero hp))
    (scaleSections (isTwistMap_twist X) isTwistFunction_ratioFunction)
    (scaleSections_differential _ _)
    (fun m => Subtype.ext (funext fun T => funext fun z => by
      show volumeFunction z • ratioFunction z • m.1 T z = (moved z).v 1 ^ 2 • m.1 T z
      rw [smul_smul, mul_comm, ratioFunction_mul_volumeFunction]))
    fun m => Subtype.ext (funext fun T => funext fun z => by
      show ratioFunction z • volumeFunction z • m.1 T z = (moved z).v 1 ^ 2 • m.1 T z
      rw [smul_smul, ratioFunction_mul_volumeFunction])

end FurtherTheory.CrossingTwist
