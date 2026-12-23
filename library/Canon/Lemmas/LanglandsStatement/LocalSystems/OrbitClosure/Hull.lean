/-
The functions on a torsor with connection that come from another one over a larger ring.
-/
import Canon.Lemmas.InvariantTheory.Comodule.Residual
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.Fibre
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.LocallyFinite
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.Shear

/-!
# Hulls of torsors with connection

Let `T` and `U` be torsors with connection along the curve over `R`-algebras `Q` and `S`, with maps
to the same torsor `V` over `J`, where `S → J` is injective. The functions on `T` that come from `U`
are a torsor along the curve over the functions on `Spec Q` that come from `S`.

* `LanglandsStatement.OrbitClosure.surjective_shear_hull`: the group acts freely.
* `LanglandsStatement.OrbitClosure.exists_hullTorsor`: the torsor.
-/

noncomputable section

open Coalgebra TensorProduct
open HopfAlgebra (AffineTorsor)
open LanglandsStatement.ProjectiveLine (baseDerivation)

universe u

namespace LanglandsStatement.OrbitClosure

variable {k H R A Q S J : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R]
  [Algebra k R] [CommRing A] [Algebra k A] [CommRing Q] [Algebra k Q] [Algebra R Q]
  [IsScalarTower k R Q] [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S] [CommRing J]
  [Algebra k J] [Algebra R J] [IsScalarTower k R J] {q : Q →ₐ[R] J} {s : S →ₐ[R] J}
  {T : AffineTorsor k H (Q ⊗[k] A)} {U : AffineTorsor k H (S ⊗[k] A)}
  {V : AffineTorsor k H (J ⊗[k] A)} (a : AffineTorsor.Hom (baseMap A q) T V)
  (b : AffineTorsor.Hom (baseMap A s) U V)

/-- The functions on the first torsor that come from the second. -/
def hull : Subalgebra k T.A :=
  b.toAlgHom.range.comap a.toAlgHom

variable {a b}

theorem mem_hull {x : T.A} : x ∈ hull a b ↔ ∃ u, b.toAlgHom u = a.toAlgHom x :=
  Iff.rfl

/-- The group acts on the functions that come from the second torsor. -/
theorem isStable_hull : T.coaction.IsStable (Subalgebra.toSubmodule (hull a b)) := by
  rintro x ⟨u, hu⟩
  let N := LinearMap.range b.toAlgHom.toLinearMap
  let f : T.A →ₗ[k] V.A ⧸ N := N.mkQ ∘ₗ a.toAlgHom.toLinearMap
  have hf : Function.Exact (Subalgebra.toSubmodule (hull a b)).subtype f := fun x ↦ by
    refine (Submodule.Quotient.mk_eq_zero N).trans ⟨fun h ↦ ⟨⟨x, h⟩, rfl⟩, ?_⟩
    rintro ⟨y, rfl⟩
    exact y.2
  refine (Module.Flat.rTensor_exact H hf _).1 ?_
  rw [LinearMap.rTensor_comp_apply, a.isEquivariant.apply,
    show a.toAlgHom.toLinearMap x = b.toAlgHom.toLinearMap u from hu.symm, ← b.isEquivariant.apply,
    ← LinearMap.rTensor_comp_apply, LinearMap.range_mkQ_comp, LinearMap.rTensor_zero]
  rfl

/-- The functions that come from the second torsor contain those of the curve over `R`. -/
theorem algebraMap_mem_hull (x : R ⊗[k] A) :
    letI := curveAlgebra R T
    algebraMap (R ⊗[k] A) T.A x ∈ hull a b :=
  letI := curveAlgebra R T
  letI := curveAlgebra R U
  letI := curveAlgebra R V
  ⟨algebraMap _ U.A x, ((curveMap b).commutes x).trans ((curveMap a).commutes x).symm⟩

variable {D : Derivation k A A} {δT : Derivation k T.A T.A} {δU : Derivation k U.A U.A}
  {δV : Derivation k V.A V.A}

/-- The functions that come from the second torsor are stable under the connection. -/
theorem deriv_mem_hull (ha : a.IsRestriction 1 δT δV) (hb : b.IsRestriction 1 δU δV) {x : T.A}
    (hx : x ∈ hull a b) : δT x ∈ hull a b := by
  obtain ⟨u, hu⟩ := hx
  refine ⟨δU u, ?_⟩
  have h₁ := ha x
  have h₂ := hb u
  rw [map_one, one_mul] at h₁ h₂
  exact h₂.symm.trans ((congrArg δV hu).trans h₁)

variable {w : A →ₐ[k] k} {τ : A}

/-- Functions that vanish at a point of the curve are multiples of its functions over `R`. -/
theorem mem_smul_top_of_mem_smul_top {x : T.A}
    (hx : x ∈ RingHom.ker (valueAt Q w) • (⊤ : Submodule (Q ⊗[k] A) T.A)) :
    letI := curveAlgebra R T
    x ∈ RingHom.ker (valueAt R w) • (⊤ : Submodule (R ⊗[k] A) T.A) := by
  let _ := curveAlgebra R T
  refine Submodule.smul_induction_on hx (fun c hc t _ ↦ ?_) fun y z hy hz ↦ add_mem hy hz
  rw [ker_valueAt] at hc
  induction hc using Submodule.span_induction generalizing t with
  | mem c hc =>
    obtain ⟨c, hc, rfl⟩ := hc
    have : (1 ⊗ₜ c : R ⊗[k] A) • t = (1 ⊗ₜ c : Q ⊗[k] A) • t := by
      rw [tmul_smul_curveAlgebra, map_one]
    refine this ▸ Submodule.smul_mem_smul ?_ Submodule.mem_top
    rw [RingHom.mem_ker, valueAt_tmul, (hc : w c = 0), zero_smul]
  | zero => simp
  | add c d _ _ hc hd => exact add_smul c d t ▸ add_mem (hc t trivial) (hd t trivial)
  | smul z c _ hc => rw [smul_eq_mul, mul_comm, mul_smul]; exact hc _ trivial

/-- The values on the orbit of a point vanish for functions that vanish at the point of the
curve. -/
theorem orbitMap_eq_zero {φ : T.A →ₐ[k] Q} (hφ : ∀ x, φ (algebraMap _ T.A x) = valueAt Q w x)
    {x : T.A} (hx : letI := curveAlgebra R T
      x ∈ RingHom.ker (valueAt R w) • (⊤ : Submodule (R ⊗[k] A) T.A)) :
    φ.toLinearMap.rTensor H (T.coaction.coact x) = 0 := by
  let _ := curveAlgebra R T
  refine Submodule.smul_induction_on hx (fun c hc t _ ↦ ?_) fun y z hy hz ↦ by
    rw [map_add, map_add, hy, hz, add_zero]
  let c' := Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R Q) (AlgHom.id k A) c
  have h₁ : valueAt Q w c' = algebraMap R Q (valueAt R w c) := by
    clear hc
    induction c with
    | zero => simp [c']
    | add x y hx hy => simp only [c', map_add] at hx hy ⊢; rw [hx, hy]
    | tmul r a => simp [c', Algebra.smul_def, ← IsScalarTower.algebraMap_apply]
  have h₂ : φ.toLinearMap.rTensor H ((algebraMap _ T.A c' ⊗ₜ 1) * T.coaction.coact t) =
      (φ (algebraMap _ T.A c') ⊗ₜ 1) * φ.toLinearMap.rTensor H (T.coaction.coact t) :=
    map_mul (Algebra.TensorProduct.map φ (AlgHom.id k H)) _ _
  rw [show c • t = algebraMap _ T.A c' * t from Algebra.smul_def c t,
    T.isAlgebraCoaction.coact_mul, RightComodule.mem_invariants.1 (T.isTorsor.isInvariantOver _),
    h₂, hφ, h₁, (hc : valueAt R w c = 0), map_zero, zero_tmul, zero_mul]

/-- The connection of a torsor is one of modules over the curve over `R`. -/
theorem deriv_smul (hδ : T.IsConnectionOver (baseDerivation Q D) δT) (c : R ⊗[k] A) (x : T.A) :
    letI := curveAlgebra R T
    δT (c • x) = baseDerivation R D c • x + c • δT x := by
  let _ := curveAlgebra R T
  rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, δT.leibniz, add_comm, smul_eq_mul,
    smul_eq_mul, mul_comm x, deriv_algebraMap hδ]

section

variable {φT : T.A →ₐ[k] Q} {φU : U.A →ₐ[k] S} {φV : V.A →ₐ[k] J}

/-- **Functions on the group are values on the orbit of functions that come from the second
torsor.** -/
theorem exists_mem_hull [CharZero k] [IsNoetherianRing (R ⊗[k] A)] {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) (hδV : V.IsConnectionOver (baseDerivation J D) δV)
    (ha : a.IsRestriction 1 δT δV) (hb : b.IsRestriction 1 δU δV)
    (hw : D.IsEulerAt (RingHom.ker w) τ)
    (hfin : letI := curveAlgebra R T
      IsLocallyFinite (R ⊗[k] A) ((δT : T.A →ₗ[k] T.A) : T.A →+ T.A))
    (hφT : ∀ x, φT (algebraMap _ T.A x) = valueAt Q w x)
    (hφU : ∀ x, φU (algebraMap _ U.A x) = valueAt S w x)
    (hφV : ∀ x, φV (algebraMap _ V.A x) = valueAt J w x)
    (hφa : ∀ x, φV (a.toAlgHom x) = q (φT x)) (hφb : ∀ x, φV (b.toAlgHom x) = s (φU x)) (h : H) :
    ∃ x ∈ hull a b, φT.toLinearMap.rTensor H (T.coaction.coact x) = 1 ⊗ₜ h := by
  let _ := curveAlgebra R T
  let _ := curveAlgebra R U
  let _ := curveAlgebra R V
  let _ : Algebra ℚ (R ⊗[k] A) := ((algebraMap k (R ⊗[k] A)).comp (algebraMap ℚ k)).toAlgebra
  obtain ⟨x, hx⟩ := T.surjective_orbitMap (v := (valueAt Q w).restrictScalars k)
    (σ := Algebra.TensorProduct.includeLeft) (by simp) hφT (1 ⊗ₜ h)
  obtain ⟨u, hu⟩ := U.surjective_orbitMap (v := (valueAt S w).restrictScalars k)
    (σ := Algebra.TensorProduct.includeLeft) (by simp) hφU (1 ⊗ₜ h)
  let N := LinearMap.range (curveMap b).toLinearMap
  have hN : ∀ v ∈ N, δV v ∈ N := by
    rintro _ ⟨u, rfl⟩
    exact ⟨δU u, (((hb u).trans (by rw [map_one, one_mul])).symm :)⟩
  let δW : V.A ⧸ N →+ V.A ⧸ N := QuotientAddGroup.map N.toAddSubgroup N.toAddSubgroup
    ((δV : V.A →ₗ[k] V.A) : V.A →+ V.A) hN
  have hV : a.toAlgHom x - b.toAlgHom u ∈
      RingHom.ker (valueAt R w) • (⊤ : Submodule (R ⊗[k] A) V.A) := by
    refine mem_smul_top_of_mem_smul_top (V.mem_ker_smul_top_of_coact
      (v := (valueAt J w).restrictScalars k) (σ := Algebra.TensorProduct.includeLeft) (by simp)
      hφV ?_)
    rw [map_sub, map_sub, a.rTensor_coact, b.rTensor_coact,
      show φV.toLinearMap ∘ₗ a.toAlgHom.toLinearMap =
        (q.restrictScalars k).toLinearMap ∘ₗ φT.toLinearMap from LinearMap.ext hφa,
      show φV.toLinearMap ∘ₗ b.toAlgHom.toLinearMap =
        (s.restrictScalars k).toLinearMap ∘ₗ φU.toLinearMap from LinearMap.ext hφb,
      LinearMap.rTensor_comp_apply, LinearMap.rTensor_comp_apply, hx, hu]
    simp
  let f : T.A →ₗ[R ⊗[k] A] V.A ⧸ N := N.mkQ ∘ₗ (curveMap a).toLinearMap
  have hf : f x ∈ RingHom.ker (valueAt R w) • (⊤ : Submodule (R ⊗[k] A) (V.A ⧸ N)) := by
    have h₁ : f x = N.mkQ (a.toAlgHom x - b.toAlgHom u) := by
      rw [map_sub, show N.mkQ (b.toAlgHom u) = 0 from (Submodule.Quotient.mk_eq_zero N).2 ⟨u, rfl⟩,
        sub_zero]
      rfl
    have := Submodule.mem_map_of_mem (f := N.mkQ) hV
    rw [Submodule.map_smul'', ← h₁] at this
    exact Submodule.smul_mono le_rfl le_top this
  have hδW (c : R ⊗[k] A) (v : V.A ⧸ N) : δW (c • v) = baseDerivation R D c • v + c • δW v := by
    obtain ⟨v, rfl⟩ := N.mkQ_surjective v
    exact congrArg N.mkQ (deriv_smul hδV c v)
  have hf' (t : T.A) : δW (f t) = f (δT t) := by
    refine congrArg N.mkQ ((ha t).trans ?_)
    rw [map_one, one_mul]
    rfl
  obtain ⟨y, hy, hy'⟩ := (hasArtinRees_quotient hμ b).exists_map_eq hδW
    (isEulerAt_baseDerivation hw) hfin f hf' hf
  refine ⟨x - y, ?_, by rw [map_sub, map_sub, hx, orbitMap_eq_zero hφT hy, sub_zero]⟩
  have : f (x - y) = 0 := by rw [map_sub, hy', sub_self]
  exact (Submodule.Quotient.mk_eq_zero N).1 this

/-- **The action on the functions that come from the second torsor is free.** -/
theorem surjective_shear_hull [CharZero k] [IsNoetherianRing (R ⊗[k] A)] {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) (hδT : T.IsConnectionOver (baseDerivation Q D) δT)
    (hδV : V.IsConnectionOver (baseDerivation J D) δV) (ha : a.IsRestriction 1 δT δV)
    (hb : b.IsRestriction 1 δU δV) (hD : D.IsSimple) (hw : D.IsEulerAt (RingHom.ker w) τ)
    (hfin : letI := curveAlgebra R T
      IsLocallyFinite (R ⊗[k] A) ((δT : T.A →ₗ[k] T.A) : T.A →+ T.A))
    (hφT : ∀ x, φT (algebraMap _ T.A x) = valueAt Q w x)
    (hφU : ∀ x, φU (algebraMap _ U.A x) = valueAt S w x)
    (hφV : ∀ x, φV (algebraMap _ V.A x) = valueAt J w x)
    (hφa : ∀ x, φV (a.toAlgHom x) = q (φT x)) (hφb : ∀ x, φV (b.toAlgHom x) = s (φU x)) :
    Function.Surjective (T.isAlgebraCoaction.isAlgebraCoaction_restrict (hull a b)
      isStable_hull).shear := by
  let _ := curveAlgebra R T
  have := isScalarTower_curveAlgebra (R := R) T
  let _ : Algebra ℚ (R ⊗[k] A) := ((algebraMap k (R ⊗[k] A)).comp (algebraMap ℚ k)).toAlgebra
  let _ : Algebra (R ⊗[k] A) (hull a b) :=
    ((algebraMap (R ⊗[k] A) T.A).codRestrict (hull a b) algebraMap_mem_hull).toAlgebra
  have : IsScalarTower k (R ⊗[k] A) (hull a b) := .of_algebraMap_eq fun c ↦
    Subtype.ext (IsScalarTower.algebraMap_apply k (R ⊗[k] A) T.A c)
  let δ₀ : hull a b →ₗ[k] hull a b :=
    (δT : T.A →ₗ[k] T.A).restrict (p := Subalgebra.toSubmodule (hull a b))
      (q := Subalgebra.toSubmodule (hull a b)) fun x hx ↦ deriv_mem_hull ha hb hx
  let δ : Derivation k (hull a b) (hull a b) := Derivation.mk' δ₀ fun x y ↦
    Subtype.ext (δT.leibniz x y)
  let i : hull a b →ₗ[R ⊗[k] A] T.A :=
    { (hull a b).val.toLinearMap with
      map_smul' := fun c x ↦ by
        simp only [Algebra.smul_def]
        rfl }
  have hi : Function.Injective i := Subtype.val_injective
  have hval := T.isAlgebraCoaction.isEquivariant_val (hull a b) isStable_hull
  have hφ (x : hull a b) : (φT.comp (hull a b).val).toLinearMap.rTensor H
      ((T.isAlgebraCoaction.restrict (hull a b) isStable_hull).coact x) =
        φT.toLinearMap.rTensor H (T.coaction.coact x) := by
    rw [AlgHom.comp_toLinearMap, LinearMap.rTensor_comp_apply, hval.apply]
    rfl
  refine surjective_shear (R := R) (D := D) (δ := δ) _ (LinearMap.ext fun x ↦ ?_) (fun c ↦ ?_)
    (hfin.of_injective i hi fun _ ↦ rfl) hD hw (φT.comp (hull a b).val) (fun x hx ↦ ?_) fun h ↦ ?_
  · refine Module.Flat.rTensor_preserves_injective_linearMap (M := H) (hull a b).val.toLinearMap
      Subtype.val_injective ?_
    simp only [LinearMap.comp_apply]
    rw [hval.apply, ← LinearMap.rTensor_comp_apply,
      show (hull a b).val.toLinearMap ∘ₗ (δ : hull a b →ₗ[k] hull a b) =
        (δT : T.A →ₗ[k] T.A) ∘ₗ (hull a b).val.toLinearMap from rfl,
      LinearMap.rTensor_comp_apply, hval.apply]
    exact hδT.isEquivariant.apply (x : T.A)
  · have := deriv_smul (R := R) hδT c 1
    rw [δT.map_one_eq_zero, smul_zero, add_zero, ← Algebra.algebraMap_eq_smul_one,
      ← Algebra.algebraMap_eq_smul_one] at this
    exact Subtype.ext this
  · rw [hφ] at hx
    have h₁ : i x ∈ RingHom.ker (valueAt R w) • (⊤ : Submodule (R ⊗[k] A) T.A) :=
      mem_smul_top_of_mem_smul_top (T.mem_ker_smul_top_of_coact
        (v := (valueAt Q w).restrictScalars k) (σ := Algebra.TensorProduct.includeLeft) (by simp)
        hφT hx)
    have h₂ := (hasArtinRees_torsor hμ T).inf_smul_top_le (deriv_smul hδT)
      (isEulerAt_baseDerivation hw) hfin (N := LinearMap.range i) (by
        rintro _ ⟨y, rfl⟩
        exact ⟨δ y, rfl⟩) ⟨⟨x, rfl⟩, h₁⟩
    rw [LinearMap.range_eq_map, ← Submodule.map_smul''] at h₂
    obtain ⟨y, hy, e⟩ := h₂
    exact hi e ▸ hy
  · obtain ⟨x, hx, hx'⟩ := exists_mem_hull hμ hδV ha hb hw hfin hφT hφU hφV hφa hφb h
    exact ⟨⟨x, hx⟩, (hφ _).trans hx'⟩

end

variable (q s) in
/-- The functions on the first base that come from the second. -/
abbrev baseHull : Subalgebra R Q :=
  s.range.comap q

/-- Functions on the curve over the first base that come from the second. -/
theorem mem_range_baseMap_val {z : Q ⊗[k] A} (hz : baseMap A q z ∈ Set.range (baseMap A s)) :
    z ∈ Set.range (baseMap A (baseHull q s).val) := by
  let g : J →ₗ[k] J ⧸ LinearMap.range s.toLinearMap :=
    (LinearMap.range s.toLinearMap).mkQ.restrictScalars k
  let i : baseHull q s →ₗ[k] Q := (baseHull q s).val.toLinearMap.restrictScalars k
  have h : Function.Exact i (g ∘ₗ q.toLinearMap.restrictScalars k) := fun x ↦ by
    refine (Submodule.Quotient.mk_eq_zero (LinearMap.range s.toLinearMap)).trans ⟨fun h ↦ ?_, ?_⟩
    · exact ⟨⟨x, h⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact y.2
  refine (Module.Flat.rTensor_exact A h z).1 ?_
  rw [LinearMap.rTensor_comp_apply]
  exact rTensor_mkQ_range_eq_zero_iff.2 hz

/-- The functions that come from the second torsor contain those of the curve over the hull of the
base. -/
theorem algebraMap_baseMap_mem_hull (z : baseHull q s ⊗[k] A) :
    algebraMap _ T.A (baseMap A (baseHull q s).val z) ∈ hull a b := by
  induction z with
  | zero => simp only [map_zero, zero_mem]
  | add x y hx hy => simpa only [map_add] using add_mem hx hy
  | tmul x c =>
    obtain ⟨y, hy⟩ := x.2
    refine ⟨algebraMap (S ⊗[k] A) U.A (y ⊗ₜ c), ?_⟩
    have hy' : s y = q x := hy
    refine (b.map_algebraMap _).trans (.trans ?_ (a.map_algebraMap _).symm)
    simp [hy']

/-- Invariant functions that come from the second torsor are functions on the hull of the base. -/
theorem exists_algebraMap_eq (hs : Function.Injective s) {x : T.A} (hx : x ∈ hull a b)
    (hx' : x ∈ T.coaction.invariants) :
    ∃ z : baseHull q s ⊗[k] A, algebraMap _ T.A (baseMap A (baseHull q s).val z) = x := by
  obtain ⟨u, hu⟩ := hx
  obtain ⟨z, rfl⟩ := T.isTorsor.mem_range_algebraMap hx'
  have hs' : Function.Injective (baseMap A s) :=
    Module.Flat.rTensor_preserves_injective_linearMap (s.toLinearMap.restrictScalars k) hs
  have hb := b.injective hs'
  have hu' : u ∈ U.coaction.invariants := by
    refine RightComodule.mem_invariants.2
      (Module.Flat.rTensor_preserves_injective_linearMap (M := H) b.toAlgHom.toLinearMap hb ?_)
    rw [b.isEquivariant.apply, LinearMap.rTensor_tmul,
      show b.toAlgHom.toLinearMap u = algebraMap _ V.A (baseMap A q z) from
        hu.trans (a.map_algebraMap z)]
    exact RightComodule.mem_invariants.1 (V.isTorsor.isInvariantOver _)
  obtain ⟨c, rfl⟩ := U.isTorsor.mem_range_algebraMap hu'
  have := V.isTorsor.faithfullyFlat
  have e : baseMap A s c = baseMap A q z := FaithfulSMul.algebraMap_injective (J ⊗[k] A) V.A (by
    rw [← b.map_algebraMap, ← a.map_algebraMap]
    exact hu)
  obtain ⟨y, rfl⟩ := mem_range_baseMap_val ⟨c, e⟩
  exact ⟨y, rfl⟩

/-- **The functions that come from the second torsor are a torsor** over the hull of the base, if
the action on them is free. -/
theorem exists_hullTorsor (hs : Function.Injective s) {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ)
    (hfree : Function.Surjective (T.isAlgebraCoaction.isAlgebraCoaction_restrict (hull a b)
      isStable_hull).shear) :
    ∃ (P : AffineTorsor k H (baseHull q s ⊗[k] A))
      (i : AffineTorsor.Hom (baseMap A (baseHull q s).val) P T),
      Function.Injective i.toAlgHom ∧ ∀ x, x ∈ Set.range i.toAlgHom ↔ x ∈ hull a b := by
  have hP := T.isAlgebraCoaction.isAlgebraCoaction_restrict (hull a b) isStable_hull
  have hval := T.isAlgebraCoaction.isEquivariant_val (hull a b) isStable_hull
  let ι : baseHull q s ⊗[k] A →+* hull a b :=
    ((algebraMap (Q ⊗[k] A) T.A).comp (baseMap A (baseHull q s).val).toRingHom).codRestrict
      (hull a b) algebraMap_baseMap_mem_hull
  let _ : Algebra (baseHull q s ⊗[k] A) (hull a b) := ι.toAlgebra
  have hk (c : k) : algebraMap k (hull a b) c = ι (algebraMap k _ c) := Subtype.ext (by
    refine (IsScalarTower.algebraMap_apply k (Q ⊗[k] A) T.A c).trans ?_
    exact congrArg (algebraMap (Q ⊗[k] A) T.A) ((baseMap A (baseHull q s).val).commutes c).symm)
  have : IsScalarTower k (baseHull q s ⊗[k] A) (hull a b) := .of_algebraMap_eq hk
  have := T.isTorsor.faithfullyFlat
  have hι : Function.Injective ι := fun x y h ↦
    Module.Flat.rTensor_preserves_injective_linearMap (M := A)
      ((baseHull q s).val.toLinearMap.restrictScalars k) Subtype.val_injective
      (FaithfulSMul.algebraMap_injective (Q ⊗[k] A) T.A (congrArg Subtype.val h))
  have hinv (z) : ι z ∈ hP.invariantSubalgebra := by
    refine (?_ : ι z ∈ (T.isAlgebraCoaction.restrict (hull a b) isStable_hull).invariants)
    refine RightComodule.mem_invariants.2 (Module.Flat.rTensor_preserves_injective_linearMap
      (M := H) (hull a b).val.toLinearMap Subtype.val_injective ?_)
    rw [hval.apply]
    exact RightComodule.mem_invariants.1 (T.isTorsor.isInvariantOver _)
  let e : baseHull q s ⊗[k] A ≃+* hP.invariantSubalgebra :=
    RingEquiv.ofBijective (ι.codRestrict hP.invariantSubalgebra hinv)
      ⟨fun x y h ↦ hι (congrArg Subtype.val h), fun x ↦ by
        obtain ⟨z, hz⟩ := exists_algebraMap_eq hs x.1.2 (hval.map_mem_invariants x.2)
        exact ⟨z, Subtype.ext (Subtype.ext hz)⟩⟩
  have htor := (hP.isTorsor_invariantSubalgebra_of_isTotalIntegral (hP.isTotalIntegral hμ)
    hfree).of_base_equiv e fun _ ↦ rfl
  exact ⟨⟨hull a b, _, hP, htor⟩, ⟨(hull a b).val, hval, fun _ ↦ rfl⟩, Subtype.val_injective,
    fun x ↦ ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩⟩

end LanglandsStatement.OrbitClosure
