import Canon.Lemmas.LanglandsSpectral.ICN.Dictionary.DualDerivations

/-!
# Connections with poles are compatible connections on the charts

A connection with poles of a family of torsors on two charts is a pair of connections on the
charts over the fields `D₀` and `D₁` that restrict, the first with the factor `g`, to one
connection on the overlap; a map of families carries one to another exactly when it carries these
connections.

## Main definitions

* `LanglandsSpectral.PoleChart.IsPoleDerivation`: the connections on the charts.

## Main results

* `LanglandsSpectral.PoleChart.exists_poleDerivations`,
  `LanglandsSpectral.PoleChart.exists_poleConnection`: the correspondence.
* `LanglandsSpectral.PoleChart.isPushforward_iff_isRestriction`: images.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry HopfAlgebra
open ClassicalLanglands.BunG
open LanglandsSpectral.LocallyTrivialTorsor (Displacement pushHom)
open LanglandsSpectral.DualDisplacement (IsConnectionOf)
open LanglandsStatement.ProjectiveLine (baseDerivation)
open scoped TensorProduct

namespace LanglandsSpectral.PoleChart

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {X : Over (Spec (CommRingCat.of k))} {P : PoleChart X} {a b : ChartFamily H P.C}

/-- The connection of the first chart is carried along a map of families as the displacement. -/
theorem isCarriedAt_dual₀ (φ : a ⟶ b) {m : P.VertexDisplacement a .dual₀}
    {m' : P.VertexDisplacement b .dual₀} {δ : Derivation k a.family.P₀.A a.family.P₀.A}
    {δ' : Derivation k b.family.P₀.A b.family.P₀.A}
    (hm : IsConnectionOf (D := P.F.D₀) m δ) (hm' : IsConnectionOf (D := P.F.D₀) m' δ') :
    IsCarriedAt φ (𝟙 PoleVertex.dual₀) rfl m m' ↔ φ.map.hom₀.IsRestriction 1 δ δ' := by
  have e : (vertexTorsors H P).map ((φ, 𝟙 PoleVertex.dual₀) : (a, .dual₀) ⟶ (b, .dual₀)) =
      chartMap₀ φ := DerivedGeometry.LocallyTrivialTorsor.Hom.ext
    (CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun _ _ ↦ rfl)) rfl
  have h := (P.vertexValue_naturality φ (𝟙 PoleVertex.dual₀) rfl).trans (congrArg (·.base ≫ _) e)
  exact Iff.trans ⟨fun i ↦ i.of_eq e rfl (h' := h), fun i ↦ i.of_eq e.symm rfl⟩
    (DualDisplacement.isCarried_iff (c := 1) (chartMap₀ φ) _ h
      ((P.vertexTwist_naturality φ (𝟙 PoleVertex.dual₀) fun h ↦ h.elim).trans
        (congrArg (·.base ≫ _) e))
      (by
        rw [map_one, one_mul]
        exact congrArg (· ⊗ₜ[k] _) (map_one φ.base.hom)) hm hm')

/-- The connection of the second chart is carried along a map of families as the displacement. -/
theorem isCarriedAt_dual₁ (φ : a ⟶ b) {m : P.VertexDisplacement a .dual₁}
    {m' : P.VertexDisplacement b .dual₁} {δ : Derivation k a.family.P₁.A a.family.P₁.A}
    {δ' : Derivation k b.family.P₁.A b.family.P₁.A}
    (hm : IsConnectionOf (D := P.F.D₁) m δ) (hm' : IsConnectionOf (D := P.F.D₁) m' δ') :
    IsCarriedAt φ (𝟙 PoleVertex.dual₁) rfl m m' ↔ φ.map.hom₁.IsRestriction 1 δ δ' := by
  have e : (vertexTorsors H P).map ((φ, 𝟙 PoleVertex.dual₁) : (a, .dual₁) ⟶ (b, .dual₁)) =
      chartMap₁ φ := DerivedGeometry.LocallyTrivialTorsor.Hom.ext
    (CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun _ _ ↦ rfl)) rfl
  have h := (P.vertexValue_naturality φ (𝟙 PoleVertex.dual₁) rfl).trans (congrArg (·.base ≫ _) e)
  exact Iff.trans ⟨fun i ↦ i.of_eq e rfl (h' := h), fun i ↦ i.of_eq e.symm rfl⟩
    (DualDisplacement.isCarried_iff (c := 1) (chartMap₁ φ) _ h
      ((P.vertexTwist_naturality φ (𝟙 PoleVertex.dual₁) fun h ↦ h.elim).trans
        (congrArg (·.base ≫ _) e))
      (by
        rw [map_one, one_mul]
        exact congrArg (· ⊗ₜ[k] _) (map_one φ.base.hom)) hm hm')

/-- Restriction from the first chart to the overlap scales the connection by `g`. -/
theorem isCarriedAt_dual₀_dual {m : P.VertexDisplacement a .dual₀}
    {m' : P.VertexDisplacement a .dual} {δ : Derivation k a.family.P₀.A a.family.P₀.A}
    {δ' : Derivation k a.family.P.A a.family.P.A}
    (hm : IsConnectionOf (D := P.F.D₀) m δ) (hm' : IsConnectionOf (D := P.F.D) m' δ') :
    IsCarriedAt (𝟙 a) (PoleArrow.dual₀_dual : PoleVertex.dual₀ ⟶ PoleVertex.dual) rfl m m' ↔
      a.family.ι₀.IsRestriction ((1 : a.base) ⊗ₜ[k] (P.F.g : P.C.A)) δ δ' := by
  let f : PoleVertex.dual₀ ⟶ PoleVertex.dual := PoleArrow.dual₀_dual
  have e : (vertexTorsors H P).map ((𝟙 a, f) : (a, .dual₀) ⟶ (a, .dual)) = restriction₀ a :=
    DerivedGeometry.LocallyTrivialTorsor.Hom.ext
      (CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun _ _ ↦ rfl)) rfl
  have h := (P.vertexValue_naturality (𝟙 a) f rfl).trans (congrArg (·.base ≫ _) e)
  exact Iff.trans ⟨fun i ↦ i.of_eq e rfl (h' := h), fun i ↦ i.of_eq e.symm rfl⟩
    (DualDisplacement.isCarried_iff (c := (1 : a.base) ⊗ₜ[k] (P.F.g : P.C.A)) (restriction₀ a) _ h
      ((P.vertexTwist_naturality (𝟙 a) f fun h ↦ h.elim).trans (congrArg (·.base ≫ _) e))
      (by
        simp only [dualEps, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul]
        change (1 : a.base) ⊗ₜ[k] scaledHom P.C.i₀ (P.F.g : P.C.A) _ = _
        rw [show AlgHom.id k a.base (1 : a.base) * (1 : a.base) = 1 from one_mul 1]
        refine congrArg ((1 : a.base) ⊗ₜ[k] ·) (TrivSqZeroExt.ext ?_ ?_) <;> simp [scaledHom])
      hm hm')

/-- Restriction from the second chart to the overlap keeps the connection. -/
theorem isCarriedAt_dual₁_dual {m : P.VertexDisplacement a .dual₁}
    {m' : P.VertexDisplacement a .dual} {δ : Derivation k a.family.P₁.A a.family.P₁.A}
    {δ' : Derivation k a.family.P.A a.family.P.A}
    (hm : IsConnectionOf (D := P.F.D₁) m δ) (hm' : IsConnectionOf (D := P.F.D) m' δ') :
    IsCarriedAt (𝟙 a) (PoleArrow.dual₁_dual : PoleVertex.dual₁ ⟶ PoleVertex.dual) rfl m m' ↔
      a.family.ι₁.IsRestriction 1 δ δ' := by
  let f : PoleVertex.dual₁ ⟶ PoleVertex.dual := PoleArrow.dual₁_dual
  have e : (vertexTorsors H P).map ((𝟙 a, f) : (a, .dual₁) ⟶ (a, .dual)) = restriction₁ a :=
    DerivedGeometry.LocallyTrivialTorsor.Hom.ext
      (CommAlgCat.hom_ext (Algebra.TensorProduct.ext' fun _ _ ↦ rfl)) rfl
  have h := (P.vertexValue_naturality (𝟙 a) f rfl).trans (congrArg (·.base ≫ _) e)
  exact Iff.trans ⟨fun i ↦ i.of_eq e rfl (h' := h), fun i ↦ i.of_eq e.symm rfl⟩
    (DualDisplacement.isCarried_iff (c := 1) (restriction₁ a) _ h
      ((P.vertexTwist_naturality (𝟙 a) f fun h ↦ h.elim).trans (congrArg (·.base ≫ _) e))
      (by
        rw [map_one, one_mul]
        change (1 : a.base) ⊗ₜ[k] scaledHom P.C.i₁ (1 : P.C.A) _ = _
        refine congrArg ((1 : a.base) ⊗ₜ[k] ·) (TrivSqZeroExt.ext ?_ ?_) <;> simp [scaledHom])
      hm hm')

/-- Images at the target of an arrow are images of images at its source. -/
theorem IsCarriedAt.of_arrow {φ : a ⟶ b} {v w : PoleVertex.{u}} {f : v ⟶ w}
    (hv : ¬ IsChartVertex v) {m : P.VertexDisplacement a v} {m' : P.VertexDisplacement b v}
    {n : P.VertexDisplacement a w} {n' : P.VertexDisplacement b w}
    (h : IsCarriedAt φ (𝟙 v) (isPrimed_eq_false hv) m m')
    (hn : IsCarriedAt (𝟙 a) f (isPrimed_eq_false hv) m n)
    (hn' : IsCarriedAt (𝟙 b) f (isPrimed_eq_false hv) m' n') :
    IsCarriedAt φ (𝟙 w) (isPrimed_eq_false (not_isChartVertex_of_arrow f hv)) n n' := by
  obtain ⟨p, hp, -⟩ := existsUnique_isCarriedAt φ (𝟙 w)
    (isPrimed_eq_false (not_isChartVertex_of_arrow f hv)) (fun _ ↦ rfl) n
  have l := hn.comp hp
  have r := h.comp hn'
  simp only [Category.id_comp, Category.comp_id] at l r
  rwa [(existsUnique_isCarriedAt φ f (isPrimed_eq_false hv) (fun e ↦ (hv e).elim) m).unique r l]

/-- The connections on the two charts of a connection with poles. -/
def IsPoleDerivation (A : P.Connection (𝟭 PoleVertex.{u}) a)
    (δ₀ : Derivation k a.family.P₀.A a.family.P₀.A)
    (δ₁ : Derivation k a.family.P₁.A a.family.P₁.A) : Prop :=
  IsConnectionOf (D := P.F.D₀) (A.disp .dual₀) δ₀ ∧
    IsConnectionOf (D := P.F.D₁) (A.disp .dual₁) δ₁

/-- **A connection with poles gives connections on the charts with one restriction.** -/
theorem exists_poleDerivations (A : P.Connection (𝟭 PoleVertex.{u}) a) :
    ∃ (δ₀ : Derivation k a.family.P₀.A a.family.P₀.A)
      (δ₁ : Derivation k a.family.P₁.A a.family.P₁.A)
      (δ : Derivation k a.family.P.A a.family.P.A),
      IsPoleDerivation A δ₀ δ₁ ∧
      a.family.P₀.IsConnectionOver (baseDerivation a.base P.F.D₀) δ₀ ∧
      a.family.P₁.IsConnectionOver (baseDerivation a.base P.F.D₁) δ₁ ∧
      a.family.P.IsConnectionOver (baseDerivation a.base P.F.D) δ ∧
      a.family.ι₀.IsRestriction ((1 : a.base) ⊗ₜ[k] (P.F.g : P.C.A)) δ₀ δ ∧
      a.family.ι₁.IsRestriction 1 δ₁ δ := by
  obtain ⟨δ₀, c₀, h₀⟩ := DualDisplacement.exists_connection (T := a.family.P₀) (D := P.F.D₀)
    (A.disp .dual₀)
  obtain ⟨δ₁, c₁, h₁⟩ := DualDisplacement.exists_connection (T := a.family.P₁) (D := P.F.D₁)
    (A.disp .dual₁)
  obtain ⟨δ, c, h⟩ := DualDisplacement.exists_connection (T := a.family.P) (D := P.F.D)
    (A.disp .dual)
  exact ⟨δ₀, δ₁, δ, ⟨h₀, h₁⟩, c₀, c₁, c,
    (isCarriedAt_dual₀_dual h₀ h).1
      (A.comm (show PoleVertex.dual₀ ⟶ PoleVertex.dual from PoleArrow.dual₀_dual) id),
    (isCarriedAt_dual₁_dual h₁ h).1
      (A.comm (show PoleVertex.dual₁ ⟶ PoleVertex.dual from PoleArrow.dual₁_dual) id)⟩

/-- **Connections on the charts with one restriction give a connection with poles.** -/
theorem exists_poleConnection {δ₀ : Derivation k a.family.P₀.A a.family.P₀.A}
    {δ₁ : Derivation k a.family.P₁.A a.family.P₁.A} {δ : Derivation k a.family.P.A a.family.P.A}
    (c₀ : a.family.P₀.IsConnectionOver (baseDerivation a.base P.F.D₀) δ₀)
    (c₁ : a.family.P₁.IsConnectionOver (baseDerivation a.base P.F.D₁) δ₁)
    (c : a.family.P.IsConnectionOver (baseDerivation a.base P.F.D) δ)
    (r₀ : a.family.ι₀.IsRestriction ((1 : a.base) ⊗ₜ[k] (P.F.g : P.C.A)) δ₀ δ)
    (r₁ : a.family.ι₁.IsRestriction 1 δ₁ δ) :
    ∃ A : P.Connection (𝟭 PoleVertex.{u}) a, IsPoleDerivation A δ₀ δ₁ := by
  obtain ⟨m₀, h₀⟩ := DualDisplacement.exists_displacement c₀
  obtain ⟨m₁, h₁⟩ := DualDisplacement.exists_displacement c₁
  obtain ⟨m, h⟩ := DualDisplacement.exists_displacement c
  obtain ⟨q, hq, -⟩ := existsUnique_isCarriedAt (𝟙 a)
    (show PoleVertex.dual₀ ⟶ PoleVertex.polar from PoleArrow.dual₀_polar) rfl
    (fun e ↦ e.elim) (m₀ : P.VertexDisplacement a .dual₀)
  let d : ∀ v : PoleVertex.{u}, P.VertexDisplacement a v := fun v ↦ match v with
    | .chart₀ => ⟨pushHom _ _, rfl, LocallyTrivialTorsor.pushHom_retraction _ _⟩
    | .chart₀' => ⟨pushHom _ _, rfl, LocallyTrivialTorsor.pushHom_retraction _ _⟩
    | .chart₁ => ⟨pushHom _ _, rfl, LocallyTrivialTorsor.pushHom_retraction _ _⟩
    | .chart₁' => ⟨pushHom _ _, rfl, LocallyTrivialTorsor.pushHom_retraction _ _⟩
    | .overlap => ⟨pushHom _ _, rfl, LocallyTrivialTorsor.pushHom_retraction _ _⟩
    | .overlap' => ⟨pushHom _ _, rfl, LocallyTrivialTorsor.pushHom_retraction _ _⟩
    | .dual₀ => m₀
    | .dual₁ => m₁
    | .dual => m
    | .polar => q
  refine ⟨⟨d, fun {v w} f hv ↦ ?_⟩, h₀, h₁⟩
  change PoleArrow v w at f
  cases f <;> first
    | exact absurd trivial hv
    | exact isCarriedAt_id rfl _
    | exact (isCarriedAt_dual₀_dual h₀ h).2 r₀
    | exact (isCarriedAt_dual₁_dual h₁ h).2 r₁
    | exact hq

/-- **Images of connections with poles** are images of the connections on the charts. -/
theorem isPushforward_iff_isRestriction {φ : a ⟶ b} {A : P.Connection (𝟭 PoleVertex.{u}) a}
    {A' : P.Connection (𝟭 PoleVertex.{u}) b} {δ₀ : Derivation k a.family.P₀.A a.family.P₀.A}
    {δ₁ : Derivation k a.family.P₁.A a.family.P₁.A}
    {δ₀' : Derivation k b.family.P₀.A b.family.P₀.A}
    {δ₁' : Derivation k b.family.P₁.A b.family.P₁.A} (hA : IsPoleDerivation A δ₀ δ₁)
    (hA' : IsPoleDerivation A' δ₀' δ₁') :
    Connection.IsPushforward φ A A' ↔
      φ.map.hom₀.IsRestriction 1 δ₀ δ₀' ∧ φ.map.hom₁.IsRestriction 1 δ₁ δ₁' := by
  refine ⟨fun h ↦ ⟨(isCarriedAt_dual₀ φ hA.1 hA'.1).1 (h .dual₀ id),
    (isCarriedAt_dual₁ φ hA.2 hA'.2).1 (h .dual₁ id)⟩, fun ⟨h₀, h₁⟩ ↦ ?_⟩
  have i₀ := (isCarriedAt_dual₀ φ hA.1 hA'.1).2 h₀
  have i₁ := (isCarriedAt_dual₁ φ hA.2 hA'.2).2 h₁
  let f : PoleVertex.dual₀ ⟶ PoleVertex.dual := PoleArrow.dual₀_dual
  let f' : PoleVertex.dual₀ ⟶ PoleVertex.polar := PoleArrow.dual₀_polar
  have j := IsCarriedAt.of_arrow (f := f) id i₀ (A.comm f id) (A'.comm f id)
  have j' := IsCarriedAt.of_arrow (f := f') id i₀ (A.comm f' id) (A'.comm f' id)
  intro v hv
  change PoleVertex at v
  cases v
  case dual₀ => exact i₀
  case dual₁ => exact i₁
  case dual => exact j
  case polar => exact j'
  all_goals exact absurd trivial hv

end LanglandsSpectral.PoleChart

end
