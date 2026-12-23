import Canon.Lemmas.LanglandsSpectral.LS.Nilp.AlongRestriction
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.FamilyReduction
import Canon.Lemmas.LanglandsStatement.LocalSystems.GenusOne.InducedConnection
import Canon.Lemmas.LanglandsStatement.LocalSystems.OrbitClosure.Lift

/-!
# Families of bundles with connection induced along families of homomorphisms

A family of torsors on a curve and a family of homomorphisms of groups with the same parameters
induce a family of torsors of the other group. A connection on the first family induces one on the
second, and the members of the second are induced along the homomorphisms of the family.

## Main definitions

* `ClassicalLanglands.BunG.TwoChartTorsor.FamilyOver`: induced families.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_familyOver`: induced families exist.
* `ClassicalLanglands.BunG.TwoChartTorsor.FamilyOver.exists_carries`: **induced connections**.
* `ClassicalLanglands.BunG.TwoChartTorsor.FamilyOver.exists_hom`: the members.
-/

noncomputable section

open TensorProduct WithConv
open HopfAlgebra HopfAlgebra.AffineTorsor
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open LanglandsSpectral (FamilyAlong HomAlong)

universe u

section Along

variable {k H M B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing M] [HopfAlgebra k M]
  [CommRing B] [Algebra k B] {π : H →ₐc[k] M} {ψ : B →ₐ[k] B} {P : AffineTorsor k H B}
  {Q : AffineTorsor k M B}

/-- A map along a map of groups is one along the constant family. -/
def LanglandsSpectral.HomAlong.homOver (r : HomAlong π ψ P Q) :
    HomOver (HomFamily.const π B) ψ P Q :=
  ⟨r.toAlgHom, fun _ _ ↦ LanglandsSpectral.act_comp_along _ _ _, r.map_algebraMap⟩

/-- A map along the constant family is one along the map of groups. -/
def HopfAlgebra.AffineTorsor.HomOver.homAlong (r : HomOver (HomFamily.const π B) ψ P Q) :
    HomAlong π ψ P Q where
  toAlgHom := r.toAlgHom
  coact_apply := by
    have h := r.act_comp (Algebra.TensorProduct.includeLeft : Q.A →ₐ[k] Q.A ⊗[k] M)
      (Points.ofAlgHom k M (Algebra.TensorProduct.includeRight : M →ₐ[k] Q.A ⊗[k] M))
    exact LanglandsSpectral.coact_apply_of_act r.toAlgHom h
  map_algebraMap := r.map_algebraMap

end Along

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H A S : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [HopfAlgebra k A]
  [CommRing S] [Algebra k S] {C : TwoChartCurve k} {E : C.CoordinateFields}

/-- A family of torsors induced along a family of homomorphisms. -/
structure FamilyOver (χ : HomFamily k A H S) (T : TwoChartTorsor H C S)
    (U : TwoChartTorsor A C S) where
  /-- The map over the first chart. -/
  hom₀ : HomOver (χ.restrict Algebra.TensorProduct.includeLeft) (AlgHom.id k _) T.P₀ U.P₀
  /-- The map over the second chart. -/
  hom₁ : HomOver (χ.restrict Algebra.TensorProduct.includeLeft) (AlgHom.id k _) T.P₁ U.P₁
  /-- The map over the overlap. -/
  hom : HomOver (χ.restrict Algebra.TensorProduct.includeLeft) (AlgHom.id k _) T.P U.P
  comm₀ : hom.toAlgHom.comp T.ι₀.toAlgHom = U.ι₀.toAlgHom.comp hom₀.toAlgHom
  comm₁ : hom.toAlgHom.comp T.ι₁.toAlgHom = U.ι₁.toAlgHom.comp hom₁.toAlgHom

/-- **Families are induced along families of homomorphisms.** -/
theorem exists_familyOver (χ : HomFamily k A H S) (U : TwoChartTorsor A C S) :
    ∃ T : TwoChartTorsor H C S, Nonempty (FamilyOver χ T U) := by
  obtain ⟨P₀, ⟨r₀⟩⟩ := exists_homOver (χ.restrict Algebra.TensorProduct.includeLeft) U.P₀
  obtain ⟨P₁, ⟨r₁⟩⟩ := exists_homOver (χ.restrict Algebra.TensorProduct.includeLeft) U.P₁
  obtain ⟨P, ⟨r⟩⟩ := exists_homOver (χ.restrict Algebra.TensorProduct.includeLeft) U.P
  obtain ⟨j₀, h₀, -⟩ := r.existsUnique_lift (fun _ ↦ rfl) (r₀.homComp U.ι₀
    (χ' := χ.restrict Algebra.TensorProduct.includeLeft) (fun δ g ↦ by
      refine congrFun (congrArg (fun z ↦ ⇑(χ.hom z)) (AlgHom.ext fun s ↦ ?_)) g
      simp) fun _ ↦ rfl)
  obtain ⟨j₁, h₁, -⟩ := r.existsUnique_lift (fun _ ↦ rfl) (r₁.homComp U.ι₁
    (χ' := χ.restrict Algebra.TensorProduct.includeLeft) (fun δ g ↦ by
      refine congrFun (congrArg (fun z ↦ ⇑(χ.hom z)) (AlgHom.ext fun s ↦ ?_)) g
      simp) fun _ ↦ rfl)
  exact ⟨⟨P₀, P₁, P, j₀, j₁⟩, ⟨⟨r₀, r₁, r, h₀, h₁⟩⟩⟩

namespace FamilyOver

variable {χ : HomFamily k A H S} {T : TwoChartTorsor H C S} {U : TwoChartTorsor A C S}
  (r : FamilyOver χ T U)

/-- The induced family carries a connection to the given one. -/
structure Carries (D : T.Connection E) (D' : U.Connection E) : Prop where
  apply₀ : ∀ a, r.hom₀.toAlgHom (D.conn₀ a) = D'.conn₀ (r.hom₀.toAlgHom a)
  apply₁ : ∀ a, r.hom₁.toAlgHom (D.conn₁ a) = D'.conn₁ (r.hom₁.toAlgHom a)

/-- **Connections extend to families induced along families of homomorphisms.** -/
theorem exists_carries (D : U.Connection E) : ∃ D' : T.Connection E, r.Carries D' D := by
  have hd {A' : Type u} [CommRing A'] [Algebra k A'] (d : Derivation k A' A') (s : S) :
      baseDerivation S d ((Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] A') s) = 0 := by
    simp [LanglandsStatement.ProjectiveLine.baseDerivation_tmul]
  obtain ⟨δ₀, h₀, e₀⟩ := r.hom₀.exists_isConnectionOver (hd _) D.isConnection₀
  obtain ⟨δ₁, h₁, e₁⟩ := r.hom₁.exists_isConnectionOver (hd _) D.isConnection₁
  obtain ⟨δ, h, e⟩ := r.hom.exists_isConnectionOver (hd _) D.isConnection
  have key {A' : Type u} [CommRing A'] [Algebra k A'] {ψ : A' →ₐ[k] S ⊗[k] C.A}
      {χ' : HomFamily k A H A'} {P : AffineTorsor k H A'} {Q : AffineTorsor k A A'}
      {ι : AffineTorsor.Hom ψ P T.P} {κ : AffineTorsor.Hom ψ Q U.P}
      {s : HomOver χ' (AlgHom.id k A') P Q}
      (hs : r.hom.toAlgHom.comp ι.toAlgHom = κ.toAlgHom.comp s.toAlgHom) {d : Derivation k A' A'}
      {g : S ⊗[k] C.A} (hd : ∀ a, baseDerivation S E.D (ψ a) = g * ψ (d a))
      {δ' : Derivation k P.A P.A} {D' : Derivation k Q.A Q.A} (h' : P.IsConnectionOver d δ')
      (he : ∀ a, s.toAlgHom (δ' a) = D' (s.toAlgHom a)) (hD : κ.IsRestriction g D' D.conn) :
      ι.IsRestriction g δ' δ := by
    obtain ⟨δ'', e₁, e₂, e₃⟩ := ι.exists_derivation δ' h'.isEquivariant h'.apply_algebraMap
      (baseDerivation S E.D) hd
    have hs a : r.hom.toAlgHom (ι.toAlgHom a) = κ.toAlgHom (s.toAlgHom a) := DFunLike.congr_fun hs a
    have h₂ (a : T.P.A) : r.hom.toAlgHom (δ'' a) = D.conn (r.hom.toAlgHom a) := by
      induction a using ι.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | mul b a =>
        simp only [Derivation.leibniz, smul_eq_mul, map_mul, map_add, e₂, r.hom.map_algebraMap, e₃,
          hs, he, AlgHom.id_apply, D.isConnection.apply_algebraMap, hD (s.toAlgHom a)]
    have : δ''.toLinearMap = δ.toLinearMap := r.hom.eq_of_isEquivariant (fun _ ↦ rfl) e₁
      h.isEquivariant fun a ↦ (h₂ a).trans (e a).symm
    exact fun a ↦ (LinearMap.congr_fun this _).symm.trans (e₃ a)
  exact ⟨⟨δ₀, δ₁, δ, h₀, h₁, h, key r.comm₀ (E.baseDerivation_res₀ S) h₀ e₀ D.isRestriction₀,
    key r.comm₁ (E.baseDerivation_res₁ S) h₁ e₁ D.isRestriction₁⟩, e₀, e₁⟩

end FamilyOver

variable {R : Type u} [CommRing R] [Algebra k R] {x : S →ₐ[k] R} {ρ : H →ₐc[k] A}
  {T' : TwoChartTorsor H C R} {U' : TwoChartTorsor A C R}

/-- A reduction of a family is one along the constant family of homomorphisms. -/
def _root_.LanglandsSpectral.FamilyAlong.familyOver (r : FamilyAlong ρ T' U') :
    FamilyOver (HomFamily.const ρ R) T' U' :=
  ⟨r.hom₀.homOver, r.hom₁.homOver, r.hom.homOver, r.comm₀, r.comm₁⟩

/-- A reduction of a family carries a connection on the family to one on the reduction. -/
abbrev _root_.LanglandsSpectral.FamilyAlong.Carries (r : FamilyAlong ρ T' U')
    (D : T'.Connection E) (D' : U'.Connection E) : Prop :=
  r.familyOver.Carries D D'

namespace FamilyOver

variable {χ : HomFamily k A H S} {T : TwoChartTorsor H C S} {U : TwoChartTorsor A C S}
  (r : FamilyOver χ T U)

/-- **The members of an induced family** are induced along the homomorphisms of the family. -/
theorem exists_hom (hx : ∀ {Z : Type u} [CommRing Z] [Algebra k Z] (δ : R →ₐ[k] Z) g,
      χ.hom (δ.comp x) g = pointsComap ρ Z g) (j : Hom x U U') (s : FamilyAlong ρ T' U') :
    ∃ h : Hom x T T', s.hom₀.toAlgHom.comp h.map₀ = j.map₀.comp r.hom₀.toAlgHom ∧
      s.hom₁.toAlgHom.comp h.map₁ = j.map₁.comp r.hom₁.toAlgHom := by
  have hχ {A' Z : Type u} [CommRing A'] [Algebra k A'] [CommRing Z] [Algebra k Z]
      (δ : R ⊗[k] A' →ₐ[k] Z) (g : Points k A Z) : pointsComap ρ Z g =
      (χ.restrict (Algebra.TensorProduct.includeLeft : S →ₐ[k] S ⊗[k] A')).hom
        (δ.comp (Algebra.TensorProduct.map x (AlgHom.id k A'))) g := by
    refine (hx (δ.comp Algebra.TensorProduct.includeLeft) g).symm.trans
      (congrFun (congrArg (fun z ↦ ⇑(χ.hom z)) (AlgHom.ext fun s ↦ ?_)) g)
    simp
  obtain ⟨h₀, e₀, -⟩ := s.hom₀.homOver.existsUnique_lift (fun _ ↦ rfl)
    (r.hom₀.homComp j.hom₀ (χ' := HomFamily.const ρ _) (fun δ g ↦ hχ δ g) fun _ ↦ rfl)
  obtain ⟨h₁, e₁, -⟩ := s.hom₁.homOver.existsUnique_lift (fun _ ↦ rfl)
    (r.hom₁.homComp j.hom₁ (χ' := HomFamily.const ρ _) (fun δ g ↦ hχ δ g) fun _ ↦ rfl)
  obtain ⟨h, e, -⟩ := s.hom.homOver.existsUnique_lift (fun _ ↦ rfl)
    (r.hom.homComp j.homOverlap (χ' := HomFamily.const ρ _) (fun δ g ↦ hχ δ g) fun _ ↦ rfl)
  replace e₀ : s.hom₀.toAlgHom.comp h₀.toAlgHom = j.map₀.comp r.hom₀.toAlgHom := e₀
  replace e₁ : s.hom₁.toAlgHom.comp h₁.toAlgHom = j.map₁.comp r.hom₁.toAlgHom := e₁
  replace e : s.hom.toAlgHom.comp h.toAlgHom = j.map.comp r.hom.toAlgHom := e
  refine ⟨⟨h₀.toAlgHom, h₁.toAlgHom, h.toAlgHom, h₀.map_algebraMap, h₁.map_algebraMap,
    h.map_algebraMap, h₀.isEquivariant, h₁.isEquivariant, h.isEquivariant, ?_, ?_⟩, e₀, e₁⟩
  · refine s.hom.homOver.algHom_ext (fun _ ↦ rfl) (P := T.P₀.coaction) ?_ ?_ ?_
    · rw [AlgHom.comp_toLinearMap]
      exact h.isEquivariant.comp T.ι₀.isEquivariant
    · rw [AlgHom.comp_toLinearMap]
      exact T'.ι₀.isEquivariant.comp h₀.isEquivariant
    · change s.hom.toAlgHom.comp _ = s.hom.toAlgHom.comp _
      rw [← AlgHom.comp_assoc, e, AlgHom.comp_assoc, r.comm₀, ← AlgHom.comp_assoc, j.comm₀,
        ← AlgHom.comp_assoc, s.comm₀, AlgHom.comp_assoc, AlgHom.comp_assoc, e₀]
  · refine s.hom.homOver.algHom_ext (fun _ ↦ rfl) (P := T.P₁.coaction) ?_ ?_ ?_
    · rw [AlgHom.comp_toLinearMap]
      exact h.isEquivariant.comp T.ι₁.isEquivariant
    · rw [AlgHom.comp_toLinearMap]
      exact T'.ι₁.isEquivariant.comp h₁.isEquivariant
    · change s.hom.toAlgHom.comp _ = s.hom.toAlgHom.comp _
      rw [← AlgHom.comp_assoc, e, AlgHom.comp_assoc, r.comm₁, ← AlgHom.comp_assoc, j.comm₁,
        ← AlgHom.comp_assoc, s.comm₁, AlgHom.comp_assoc, AlgHom.comp_assoc, e₁]

/-- The members of an induced family with connection are induced with their connections. -/
theorem Carries.carries {r : FamilyOver χ T U} {D : T.Connection E} {DU : U.Connection E}
    (hr : r.Carries D DU) {j : Hom x U U'} {DU' : U'.Connection E} (hj : j.Carries DU DU')
    {s : FamilyAlong ρ T' U'} {D' : T'.Connection E} (hs : s.Carries D' DU') {h : Hom x T T'}
    (h₀ : s.hom₀.toAlgHom.comp h.map₀ = j.map₀.comp r.hom₀.toAlgHom)
    (h₁ : s.hom₁.toAlgHom.comp h.map₁ = j.map₁.comp r.hom₁.toAlgHom) : h.Carries D D' := by
  have e₀ a : s.hom₀.toAlgHom (h.map₀ a) = j.map₀ (r.hom₀.toAlgHom a) := DFunLike.congr_fun h₀ a
  have e₁ a : s.hom₁.toAlgHom (h.map₁ a) = j.map₁ (r.hom₁.toAlgHom a) := DFunLike.congr_fun h₁ a
  constructor
  · refine AffineTorsor.Hom.isRestriction_one.2 (LinearMap.congr_fun
      (s.hom₀.homOver.eq_of_isEquivariant (fun _ ↦ rfl)
        (f := D'.conn₀.toLinearMap ∘ₗ h.map₀.toLinearMap)
        (f' := h.map₀.toLinearMap ∘ₗ D.conn₀.toLinearMap)
        (D'.isConnection₀.isEquivariant.comp h.isEquivariant₀)
        (h.isEquivariant₀.comp D.isConnection₀.isEquivariant) fun a ↦ ?_))
    exact (hs.apply₀ _).trans ((congrArg DU'.conn₀ (e₀ a)).trans
      ((AffineTorsor.Hom.isRestriction_one.1 hj.isRestriction₀ _).trans
        ((congrArg j.map₀ (hr.apply₀ a).symm).trans (e₀ _).symm)))
  · refine AffineTorsor.Hom.isRestriction_one.2 (LinearMap.congr_fun
      (s.hom₁.homOver.eq_of_isEquivariant (fun _ ↦ rfl)
        (f := D'.conn₁.toLinearMap ∘ₗ h.map₁.toLinearMap)
        (f' := h.map₁.toLinearMap ∘ₗ D.conn₁.toLinearMap)
        (D'.isConnection₁.isEquivariant.comp h.isEquivariant₁)
        (h.isEquivariant₁.comp D.isConnection₁.isEquivariant) fun a ↦ ?_))
    exact (hs.apply₁ _).trans ((congrArg DU'.conn₁ (e₁ a)).trans
      ((AffineTorsor.Hom.isRestriction_one.1 hj.isRestriction₁ _).trans
        ((congrArg j.map₁ (hr.apply₁ a).symm).trans (e₁ _).symm)))

end FamilyOver

end ClassicalLanglands.BunG.TwoChartTorsor
