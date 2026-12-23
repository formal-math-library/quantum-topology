/-
Reduction modulo the formal parameter as extension of scalars.
-/
import Canon.FieldTheory.BV.QuantumObservables
import Canon.Lemmas.FieldTheory.BV.Quantum.Assembly.Operations
import Canon.Lemmas.FieldTheory.FiniteProducts
import Canon.Lemmas.FurtherNotions.QuantumObservables.ScalarExtensionIso
import Canon.StatementNotions.ClassicalObservablesAlgebra

/-!
# Quantum observables modulo `ħ`

Classical observables are quantum observables modulo `ħ`: `Obs ⊗ ℝ` over `ℝ[[ħ]]` is isomorphic to
the prefactorization algebra of classical observables.  The reductions modulo `ħ` of this library
are the maps `a ↦ 1 ⊗ a` followed by such an isomorphism.

## Main results

* `BVTheory.Quantisation.isReductionModHbar_iff_exists_iso`: this equivalence.
* `BVTheory.Quantisation.isFlatDeformation_iff_exists_iso`: the same for flat deformations.
-/

open scoped Manifold ContDiff
open TopologicalSpace TensorProduct ModuleCat FurtherNotions.PrefactorizationAlgebra
open scoped ChangeOfRings

noncomputable section

universe u v w s

namespace FurtherNotions.PrefactorizationAlgebra

variable {R : Type u} [CommRing R] {X : Type w} [TopologicalSpace X]
  {F G : PrefactorizationAlgebra.{v} R X}

theorem prod_two (F : PrefactorizationAlgebra.{v} R X) {U : Fin 2 → Opens X} {W : Opens X}
    (hU : ∀ i, U i ≤ W) (h : Pairwise fun i j => Disjoint (U i) (U j)) {p : Fin 2 → ℤ} {r : ℤ}
    (hr : ∑ i, p i = r) (a : ∀ i, (F.obj (U i)).X (p i)) :
    F.prod U hU h hr a = F.mul (hU 0) (hU 1) (h zero_ne_one)
      ((Fin.sum_univ_two p).symm.trans hr) (a 0) (a 1) :=
  have h' := PrefactorizationAlgebra.isFamily_pair (hU 0) (hU 1) (h zero_ne_one)
    ((Fin.sum_univ_two p).symm.trans hr) (a 0) (a 1)
  (F.finiteProducts_prod hU h hr a h').symm.trans
    (PrefactorizationAlgebra.listProd_pair _ _ _ _ h')

/-- An isomorphism takes the product of two elements to the product of their images. -/
theorem Iso.app_mul (φ : Iso F G) {U V W : Opens X} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V)
    {p q r : ℤ} (hr : p + q = r) (a : (F.obj U).X p) (b : (F.obj V).X q) :
    (φ.app W).hom.f r (F.mul hU hV h hr a b) =
      G.mul hU hV h hr ((φ.app U).hom.f p a) ((φ.app V).hom.f q b) := by
  let K : Fin 2 → Opens X := Fin.cases U fun _ => V
  let n : Fin 2 → ℤ := Fin.cases p fun _ => q
  let x : ∀ i, (F.obj (K i)).X (n i) := Fin.cases a fun _ => b
  have hK : ∀ i, K i ≤ W := Fin.cases hU fun _ => hV
  have hd : Pairwise fun i j => Disjoint (K i) (K j) :=
    Fin.cases (Fin.cases (fun h => (h rfl).elim) fun _ _ => h) fun i =>
      Fin.cases (fun _ => h.symm) fun j hij => (hij (congrArg _ (Subsingleton.elim i j))).elim
  have hn : ∑ i, n i = r := (Fin.sum_univ_two n).trans hr
  exact (congrArg _ (prod_two F hK hd hn x)).symm.trans
    ((φ.app_prod K hK hd hn x).trans (prod_two G hK hd hn _))

/-- An isomorphism takes the unit to the unit. -/
theorem Iso.app_one (φ : Iso F G) : (φ.app ⊥).hom.f 0 F.one = G.one := by
  have h := φ.app_prod (k := 0) Fin.elim0 (W := ⊥) (fun i => i.elim0) (fun i => i.elim0)
    (p := Fin.elim0) (r := 0) (by simp) fun i => i.elim0
  simpa [PrefactorizationAlgebra.prod, F.extend_refl, G.extend_refl] using h

/-- An isomorphism commutes with the extension maps. -/
theorem Iso.app_extend (φ : Iso F G) {U W : Opens X} (h : U ≤ W) {p : ℤ} (a : (F.obj U).X p) :
    (φ.app W).hom.f p ((F.extend h).f p a) = (G.extend h).f p ((φ.app U).hom.f p a) := by
  rw [← F.one_mul h, φ.app_mul, φ.app_one, G.one_mul]

/-- The canonical map to an extension of scalars is linear over the ring homomorphism. -/
theorem toScalarExtension_smul {S : Type s} [CommRing S] (φ : R →+* S) {U : Opens X} {p : ℤ}
    (c : R) (a : (F.obj U).X p) :
    toScalarExtension φ F U p (c • a) = φ c • toScalarExtension φ F U p a := by
  let := φ.toAlgebra
  show (1 : S) ⊗ₜ[R] (c • a) = (φ c • (1 : S)) ⊗ₜ[R] a
  rw [tmul_smul, smul_tmul', Algebra.smul_def]
  rfl

/-- The canonical map to an extension of scalars commutes with products. -/
theorem toScalarExtension_mul {S : Type s} [CommRing S] (φ : R →+* S) {U V W : Opens X}
    (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V) {p q r : ℤ} (hr : p + q = r) (a : (F.obj U).X p)
    (b : (F.obj V).X q) : (scalarExtension φ F).mul hU hV h hr (toScalarExtension φ F U p a)
      (toScalarExtension φ F V q b) = toScalarExtension φ F W r (F.mul hU hV h hr a b) :=
  (extendBilinear_tmul (F.mul hU hV h hr) 1 1 a b).trans
    (congrArg (· ⊗ₜ[R,φ] F.mul hU hV h hr a b) (mul_one (1 : S)))

/-- Modulo `ħ` the multiples of `ħ` vanish, and nothing else. -/
theorem toScalarExtension_constantCoeff_eq_zero_iff
    {F : PrefactorizationAlgebra.{max u v} (PowerSeries R) X} {U : Opens X} {p : ℤ}
    {a : (F.obj U).X p} :
    toScalarExtension PowerSeries.constantCoeff F U p a = 0 ↔
      ∃ b, a = (PowerSeries.X : PowerSeries R) • b := by
  constructor
  · intro h
    let N := (F.obj U).X p ⧸
      LinearMap.range (LinearMap.lsmul (PowerSeries R) ((F.obj U).X p) PowerSeries.X)
    let : Module R N := Module.compHom N (PowerSeries.C (R := R))
    let g : (F.obj U).X p →ₛₗ[PowerSeries.constantCoeff (R := R)] ModuleCat.of R N :=
      { toFun := Submodule.Quotient.mk
        map_add' := fun _ _ => rfl
        map_smul' := fun c a => by
          obtain ⟨d, hd⟩ := PowerSeries.X_dvd_iff.2
            (show PowerSeries.constantCoeff (c - PowerSeries.C (PowerSeries.constantCoeff c)) = 0
              by rw [map_sub, PowerSeries.constantCoeff_C, sub_self])
          refine (Submodule.Quotient.eq (x := c • a)
            (y := PowerSeries.C (PowerSeries.constantCoeff c) • a) _).2
            (LinearMap.mem_range.2 ⟨d • a, ?_⟩)
          exact (smul_smul _ _ _).trans ((congrArg (· • a) hd.symm).trans (sub_smul _ _ _)) }
    have hg : g a = 0 := (one_smul R (g a)).symm.trans
      ((congrArg (FurtherNotions.QuantumObservables.liftScalars g) h).trans (map_zero _))
    obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero _).1 hg
    exact ⟨b, hb.symm⟩
  · rintro ⟨b, rfl⟩
    rw [toScalarExtension_smul, PowerSeries.constantCoeff_X, zero_smul]

end FurtherNotions.PrefactorizationAlgebra

namespace BVTheory.Quantisation

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [MeasurableSpace M] {T : ClassicalTheory n M}
  {G : GaugeFixing T} {I : Quantisation G}
  {F : PrefactorizationAlgebra.{u} (PowerSeries ℝ) M}
  {e : ∀ U p, (F.obj U).X p →ₗ[PowerSeries ℝ] QuantumSeries G}
  {π : ∀ U p, (F.obj U).X p →+ Jet T.bundle} {Fcl : PrefactorizationAlgebra.{u} ℝ M}
  {ecl : ∀ U p, (Fcl.obj U).X p →ₗ[ℝ] Jet T.bundle} {dcl : Jet T.bundle → Jet T.bundle}

/-- **Classical observables are quantum observables modulo `ħ`**: `π` is a reduction modulo `ħ` if
and only if it is `a ↦ 1 ⊗ a`, followed by an isomorphism of `F ⊗ ℝ` over `ℝ[[ħ]]` with the
prefactorization algebra of classical observables, and takes classical limits, and the bounded sets
of classical observables are the images of those of quantum observables. -/
theorem isReductionModHbar_iff_exists_iso
    (hcl : StatementNotions.IsClassicalObservablesAlgebra T Fcl ecl dcl) :
    I.IsReductionModHbar F e π ↔
      (∃ φ : Iso (scalarExtension PowerSeries.constantCoeff F) Fcl,
        ∀ U p a, ecl U p ((φ.app U).hom.f p (toScalarExtension _ F U p a)) = π U p a) ∧
      (∀ U p a, I.IsClassicalLimit (e U p a).family (π U p a)) ∧
      ∀ (U : Opens M) p,
        (∀ A, IsBoundedObservables (U : Set M) (e U p '' A) →
          IsScalarlyBounded (observableValue (U : Set M)) (π U p '' A)) ∧
        ∀ B ⊆ {O | IsClassicalObservable (U : Set M) p O},
          IsScalarlyBounded (observableValue (U : Set M)) B →
            ∃ A, IsBoundedObservables (U : Set M) (e U p '' A) ∧ π U p '' A = B := by
  constructor
  · intro h
    have hd : ∀ U p a, π U (p + 1) ((F.obj U).d p (p + 1) a) = dcl (π U p a) := fun U p a => by
      have ha : ∀ q b, IsClassicalObservable (U : Set M) q (π U q b) := fun q b =>
        (h.range_eq U q).le ⟨b, rfl⟩
      obtain ⟨b, hb⟩ := (hcl.range_eq U p).ge (ha p a)
      refine (T.differentialOf_eq (ha (p + 1) _) (h.map_d U p a)).symm.trans
        (T.differentialOf_eq (U := (U : Set M)) (p := p + 1) ?_
          (hcl.isObservableDifferential U p _ (ha p a)))
      rw [← hb, ← hcl.map_d]
      exact (hcl.range_eq U (p + 1)).le ⟨_, rfl⟩
    exact ⟨FurtherNotions.QuantumObservables.exists_iso
      (fun r => ⟨.C r, PowerSeries.constantCoeff_C r⟩) hcl.toIsAlgebraOfElements h.range_eq
      h.map_smul (fun U p a ha => let ⟨b, hb⟩ := (h.eq_zero_iff U p a).1 ha
        ⟨.X, b, PowerSeries.constantCoeff_X, hb⟩) hd h.map_mul h.map_one, h.isClassicalLimit,
      fun U p => ⟨h.isScalarlyBounded_image U p, fun B hB =>
        h.exists_bounded_lift U p B (hB.trans (h.range_eq U p).ge)⟩⟩
  · rintro ⟨⟨φ, hφ⟩, hlim, hb⟩
    have hbij : ∀ U p, Function.Bijective ((φ.app U).hom.f p) := fun U p =>
      ⟨Function.LeftInverse.injective (g := (φ.app U).inv.f p) fun x =>
        congrArg (fun f => f.f p x) (φ.app U).hom_inv_id,
      Function.RightInverse.surjective (g := (φ.app U).inv.f p) fun x =>
        congrArg (fun f => f.f p x) (φ.app U).inv_hom_id⟩
    have hrange : ∀ U p, Set.range (π U p) = {O | IsClassicalObservable (U : Set M) p O} :=
      fun U p => by
        rw [← hcl.range_eq U p]
        ext O
        constructor
        · rintro ⟨a, rfl⟩
          exact ⟨_, hφ U p a⟩
        · rintro ⟨x, rfl⟩
          obtain ⟨y, rfl⟩ := hbij U p |>.2 x
          obtain ⟨a, rfl⟩ := FurtherNotions.QuantumObservables.exists_tmul_eq
            (fun r => ⟨.C r, PowerSeries.constantCoeff_C r⟩) y
          exact ⟨a, (hφ U p a).symm⟩
    have hsmul : ∀ U p (c : PowerSeries ℝ) a,
        π U p (c • a) = PowerSeries.constantCoeff c • π U p a := fun U p c a => by
      rw [← hφ, ← hφ, ← map_smul, ← map_smul]
      exact congrArg (fun x => ecl U p ((φ.app U).hom.f p x)) (toScalarExtension_smul _ c a)
    have hmul : ∀ {U V W : Opens M} (hU : U ≤ W) (hV : V ≤ W) (h : Disjoint U V) {p q r : ℤ}
        (hr : p + q = r) a b,
        π W r (F.mul hU hV h hr a b) = observableMul (π U p a) (π V q b) := by
      intro U V W hU hV h p q r hr a b
      rw [← hφ, ← hφ, ← hφ, ← hcl.map_mul hU hV h hr, ← φ.app_mul]
      exact congrArg (fun x => ecl W r ((φ.app W).hom.f r x))
        (toScalarExtension_mul _ hU hV h hr a b).symm
    have hext : ∀ {U W : Opens M} (h : U ≤ W) p a, π W p ((F.extend h).f p a) = π U p a := by
      intro U W h p a
      rw [← hφ, ← hφ, ← hcl.map_extend h, ← φ.app_extend]
      rfl
    exact {
      isClassicalLimit := hlim
      range_eq := hrange
      map_smul := hsmul
      eq_zero_iff := fun U p a => by
        rw [← toScalarExtension_constantCoeff_eq_zero_iff, ← hφ,
          (hcl.injective U p).eq_iff' (map_zero _), (hbij U p).1.eq_iff' (map_zero _)]
      map_d := fun U p a => by
        have h := hcl.isObservableDifferential U p (π U p a) ((hrange U p).le ⟨a, rfl⟩)
        have hd : (Fcl.obj U).d p (p + 1) ((φ.app U).hom.f p (toScalarExtension _ F U p a)) =
            (φ.app U).hom.f (p + 1) (toScalarExtension _ F U (p + 1) ((F.obj U).d p (p + 1) a)) :=
          congrArg (fun f => f (toScalarExtension _ F U p a)) ((φ.app U).hom.comm p (p + 1))
        rwa [← hφ U p a, ← hcl.map_d, hd, hφ, hφ] at h
      map_extend := hext
      map_mul := hmul
      map_one := (hφ ⊥ 0 F.one).symm.trans ((congrArg (ecl ⊥ 0) φ.app_one).trans hcl.map_one)
      isScalarlyBounded_image := fun U p => (hb U p).1
      exists_bounded_lift := fun U p B hB => (hb U p).2 B (hB.trans (hrange U p).le) }

/-- **Flat deformations of the classical observables** are the flat and `ħ`-adically complete
algebras `F` over `ℝ[[ħ]]` whose reduction `F ⊗ ℝ` is isomorphic to the prefactorization algebra of
classical observables, where `π` is `a ↦ 1 ⊗ a` followed by the isomorphism and takes classical
limits, and the bounded sets of classical observables are the images of those of quantum
observables. -/
theorem isFlatDeformation_iff_exists_iso [SecondCountableTopology M]
    (hcl : StatementNotions.IsClassicalObservablesAlgebra T Fcl ecl dcl) :
    I.IsFlatDeformation F e π ↔
      (∀ U p, Module.Flat (PowerSeries ℝ) ((F.obj U).X p)) ∧
      (∀ U p, IsAdicComplete (Ideal.span {(PowerSeries.X : PowerSeries ℝ)}) ((F.obj U).X p)) ∧
      (∃ φ : Iso (scalarExtension PowerSeries.constantCoeff F) Fcl,
        ∀ U p a, ecl U p ((φ.app U).hom.f p (toScalarExtension _ F U p a)) = π U p a) ∧
      (∀ U p a, I.IsClassicalLimit (e U p a).family (π U p a)) ∧
      ∀ (U : Opens M) p,
        (∀ A, IsBoundedObservables (U : Set M) (e U p '' A) →
          IsScalarlyBounded (observableValue (U : Set M)) (π U p '' A)) ∧
        ∀ B ⊆ {O | IsClassicalObservable (U : Set M) p O},
          IsScalarlyBounded (observableValue (U : Set M)) B →
            ∃ A, IsBoundedObservables (U : Set M) (e U p '' A) ∧ π U p '' A = B :=
  ⟨fun h => ⟨h.flat, h.isAdicComplete,
    (isReductionModHbar_iff_exists_iso hcl).1 h.isReductionModHbar⟩,
    fun h => ⟨h.1, h.2.1, (isReductionModHbar_iff_exists_iso hcl).2 h.2.2⟩⟩

end BVTheory.Quantisation
