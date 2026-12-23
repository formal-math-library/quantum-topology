import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.StalkBasis

/-!
# Extensions of scalars of sheaves whose stalks have a basis of global classes

Let `O` be a finite free algebra over `A` with a Frobenius form. If the stalks of a sheaf of
`A`-modules on the charts of a quotient stack have a basis of global classes, then so do those of
its extension of scalars to `O`.

## Main results

* `FurtherNotions.WebsterWilliamson.IsStalkBasis.scalarExtension`
-/

open CategoryTheory ModuleCat Opposite WebsterWilliamson QuotientStack
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {A O : Type} [CommRing A] [CommRing O] [Algebra A O]

section Module

variable (t : O →ₗ[A] A) (M : ModuleCat.{0} A)

/-- An element of an extension of scalars as a linear map. -/
def scalarValue : (coextendScalars.{0, 0, 0} (algebraMap A O)).obj M →+ O →ₗ[A] M where
  toFun φ := CoextendScalars.equiv _ M φ ∘ₗ (scalarModuleEquiv A O).symm.toLinearMap
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A linear form on `O` gives a map to an extension of scalars. -/
def scalarMap : M →+ (coextendScalars.{0, 0, 0} (algebraMap A O)).obj M :=
  (coextendMap t M).hom.toAddMonoidHom

variable {t M}

theorem scalarMap_smul (a : A) (m : M) :
    scalarMap t M (a • m) = algebraMap A O a • scalarMap t M m :=
  (coextendMap t M).hom.map_smul a m

theorem scalarValue_smul_scalarMap (b : O) (m : M) (y : O) :
    scalarValue M (b • scalarMap t M m) y = t (b * y) • m :=
  congrArg (t · • m) (mul_comm y b)

theorem scalarValue_sum {ι : Type*} (N : Finset ι) (a : ι → O) (s : ι → M) (y : O) :
    scalarValue M (∑ i ∈ N, a i • scalarMap t M (s i)) y = ∑ i ∈ N, t (a i * y) • s i := by
  rw [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ scalarValue_smul_scalarMap _ _ _

variable {J : Type} [Fintype J] {x b : J → O} (hb : ∀ y, ∑ j, t (b j * y) • x j = y)

include hb

/-- An element of an extension of scalars is a combination of its values on a basis. -/
theorem sum_smul_scalarMap (φ : (coextendScalars.{0, 0, 0} (algebraMap A O)).obj M) :
    ∑ j, b j • scalarMap t M (scalarValue M φ (x j)) = φ := by
  have h : scalarValue M (∑ j, b j • scalarMap t M (scalarValue M φ (x j))) = scalarValue M φ := by
    ext y
    conv_rhs => rw [← hb y, map_sum]
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦
      (scalarValue_smul_scalarMap _ _ _).trans (map_smul ..).symm
  exact CoextendScalars.ext (LinearMap.ext fun y : O ↦ LinearMap.congr_fun h y)

theorem sum_smul_scalarMap_sub {ι : Type*} (N : Finset ι)
    (φ : (coextendScalars.{0, 0, 0} (algebraMap A O)).obj M) (a : J → ι → A) (s : ι → M) :
    ∑ j, b j • scalarMap t M (scalarValue M φ (x j) - ∑ i ∈ N, a j i • s i) =
      φ - ∑ i ∈ N, (∑ j, b j * algebraMap A O (a j i)) • scalarMap t M (s i) := by
  simp only [map_sub, map_sum, scalarMap_smul, smul_sub, Finset.sum_sub_distrib,
    sum_smul_scalarMap hb, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]

end Module

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {G : Charts.WeilSheaf S F A}

section

variable {p : Chart S F} {T : PrimeSpectrum p.ring}

/-- If an element of an extension of scalars vanishes near a point, then so do its values. -/
theorem vanishesAt_scalarValue {φ : ((scalarExtension S F A O).obj G).obj.obj (op p)}
    (h : VanishesAt ((scalarExtension S F A O).obj G) φ T) (y : O) :
    VanishesAt G (scalarValue (G.obj.obj (op p)) φ y) T := by
  obtain ⟨q, f, hf, hT, h⟩ := h
  exact ⟨q, f, hf, hT, LinearMap.congr_fun (congrArg (scalarValue (G.obj.obj (op q))) h) y⟩

/-- If a section vanishes near a point, then so does its image in an extension of scalars. -/
theorem vanishesAt_scalarMap (t : O →ₗ[A] A) {m : G.obj.obj (op p)} (h : VanishesAt G m T) :
    VanishesAt ((scalarExtension S F A O).obj G) (scalarMap t (G.obj.obj (op p)) m) T := by
  obtain ⟨q, f, hf, hT, h⟩ := h
  refine ⟨q, f, hf, hT, CoextendScalars.ext (LinearMap.ext fun y : O ↦ ?_)⟩
  exact (map_smul (G.obj.map f.op).hom (t y) m).trans ((congrArg (t y • ·) h).trans (smul_zero _))

end

variable [Module.Finite A O] [Module.Free A O] {t : O →ₗ[A] A}
  (ht : Function.Bijective fun x ↦ t ∘ₗ LinearMap.mulLeft A x)

include ht

/-- A basis and the dual basis for a Frobenius form. -/
theorem exists_sum_smul_eq : ∃ (J : Type) (_ : Fintype J) (x b : J → O),
    ∀ y, ∑ j, t (b j * y) • x j = y := by
  let B := Module.Free.chooseBasis A O
  choose b hb using fun j ↦ ht.2 (B.coord j)
  exact ⟨_, inferInstance, B, b, fun y ↦ (Finset.sum_congr rfl fun j _ ↦
    congrArg (· • B j) (DFunLike.congr_fun (hb j) y)).trans (B.sum_repr y)⟩

/-- If the stalks of a sheaf have a basis of global classes, then so do those of its extension of
scalars. -/
theorem IsStalkBasis.scalarExtension {ℓ : ℕ} {ι : Type*} {u : ι → Aˣ}
    {s : ι → ∀ p : Chart S F, G.obj.obj (op p)}
    {N : ∀ {p : Chart S F}, PrimeSpectrum p.ring → Finset ι} (h : IsStalkBasis ℓ G u s N) :
    IsStalkBasis ℓ ((QuotientStack.scalarExtension S F A O).obj G)
      (fun i ↦ Units.map (algebraMap A O).toMonoidHom (u i)) (fun i p ↦ scalarMap t _ (s i p))
      N where
  map_eq {p q} f i := by
    refine (CoextendScalars.ext (LinearMap.ext fun y : O ↦
      map_smul (G.obj.map f.op).hom (t y) (s i q))).trans
        ((congrArg (scalarMap t (G.obj.obj (op p))) (h.map_eq f i)).trans
          ((scalarMap_smul _ _).trans ?_))
    rw [← map_zpow]
    rfl
  comap_eq := h.comap_eq
  exists_isOpen := h.exists_isOpen
  exists_vanishesAt {p} φ T := by
    obtain ⟨J, _, x, b, hb⟩ := exists_sum_smul_eq ht
    choose a ha using fun j ↦ h.exists_vanishesAt (scalarValue (G.obj.obj (op p)) φ (x j)) T
    exact ⟨fun i ↦ ∑ j, b j * algebraMap A O (a j i),
      (congrArg (· ∈ vanishing _ T) (sum_smul_scalarMap_sub hb (N T) φ a (s · p))).mp
        ((vanishing ((QuotientStack.scalarExtension S F A O).obj G) T).sum_mem
          fun j _ ↦ Submodule.smul_mem _ (b j) (vanishesAt_scalarMap t (ha j)))⟩
  vanishesAt_iff {p} a T := by
    obtain ⟨J, _, x, b, hb⟩ := exists_sum_smul_eq ht
    refine ⟨fun h' i hi ↦ ?_, fun h' ↦ ?_⟩
    · have h₁ (y : O) : ∀ i ∈ N T, (ℓ : A) ^ p.level ∣ t (a i * y) := by
        refine (h.vanishesAt_iff (fun i ↦ t (a i * y)) T).1 ?_
        exact (congrArg (VanishesAt G · T) (scalarValue_sum (N T) a (s · p) y)).mp
          (vanishesAt_scalarValue h' y)
      rw [← hb (a i)]
      refine Finset.dvd_sum fun j _ ↦ ?_
      rw [Algebra.smul_def, ← map_natCast (algebraMap A O), ← map_pow, mul_comm (b j)]
      exact (map_dvd _ (h₁ (b j) i hi)).mul_right _
    · refine (vanishing _ T).sum_mem fun i hi ↦ ?_
      obtain ⟨c, hc⟩ := h' i hi
      refine (congrArg (· ∈ vanishing _ T) ?_).mp ((vanishing _ T).smul_mem c
        (vanishesAt_scalarMap (O := O) t (h.vanishesAt_smul (s i p) T)))
      refine (congrArg (c • ·) (scalarMap_smul _ _)).trans ((smul_smul ..).trans ?_)
      rw [hc, mul_comm, map_pow, map_natCast]
      rfl

end FurtherNotions.WebsterWilliamson
