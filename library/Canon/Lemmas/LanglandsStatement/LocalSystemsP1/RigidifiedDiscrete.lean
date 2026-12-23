/-
Rigidified torsors with connection on the projective line over discrete algebras.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.RigidifiedDiscrete.Horizontal
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.RigidifiedDiscrete.Restriction

/-!
# Rigidified torsors with connection on the projective line are trivial

Over a `ℚ`-algebra `R` any two rigidified glued torsors with connection have exactly one map
between them, and there is one: each is the base change of its torsor of horizontal functions, which the
trivialisation at one identifies with the group.  This is the step over discrete algebras of the
comparison of the stack of local systems on the projective line with the classifying stack.

## Main results

* `LanglandsStatement.ProjectiveLine.RigidifiedConnection.existsUnique_hom`
* `LanglandsStatement.ProjectiveLine.RigidifiedConnection.isIso`
-/

noncomputable section

open CategoryTheory DerivedGeometry DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
open scoped TensorProduct

universe u

namespace LanglandsStatement.ProjectiveLine

open HopfAlgebra

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]
  {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- A map of torsors with connection over the identity commutes with the connections once it does
on the image of a torsor over the parameters on which they vanish. -/
theorem ChartConnection.map_deriv_of_horizontal {E : ObjectProperty (LinePoint k)} {τ : LinePoint k}
    (hτ : IsChartPoint E τ) {P Q : ChartConnection H R τ}
    (α : AffineTorsor.Hom (AlgHom.id k (R ⊗[k] τ.alg)) P.torsor Q.torsor)
    {V : AffineTorsor k H R}
    (i : AffineTorsor.Hom (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] τ.alg) V P.torsor)
    (hi : ∀ v, P.deriv (i.toAlgHom v) = 0) (hαi : ∀ v, Q.deriv (α.toAlgHom (i.toAlgHom v)) = 0)
    (x : P.torsor.A) : α.toAlgHom (P.deriv x) = Q.deriv (α.toAlgHom x) := by
  obtain ⟨D, hD⟩ := hτ.exists_derivation
  induction x using i.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul b v =>
    rw [Derivation.leibniz, map_mul, Derivation.leibniz, hi, hαi, smul_zero, smul_zero, zero_add,
      zero_add, P.deriv_algebraMap hτ hD, α.map_algebraMap, smul_eq_mul, smul_eq_mul, map_mul,
      α.map_algebraMap, AlgHom.id_apply, AlgHom.id_apply, Q.deriv_algebraMap hτ hD]

namespace RigidifiedConnection

variable [Algebra ℚ R] (X Y : RigidifiedConnection k R H)

/-- The horizontal torsor of a rigidified glued torsor with connection is mapped isomorphically
to the group by the trivialisation. -/
theorem exists_horizontal_point :
    ∃ (V : AffineTorsor k H R)
      (i₀ : AffineTorsor.Hom (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] (taut k).alg)
        V X.zero.torsor)
      (i₁ : AffineTorsor.Hom (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] (taut k).alg)
        V X.infinity.torsor)
      (i : AffineTorsor.Hom
        (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] (puncturedTaut k).alg)
        V X.overlap.torsor)
      (ν : AffineTorsor.Hom (AlgHom.id k R) V (AffineTorsor.trivial k H R)),
      (∀ v, X.zeroMap.toAlgHom (i₀.toAlgHom v) = i.toAlgHom v) ∧
      (∀ v, X.inftyMap.toAlgHom (i₁.toAlgHom v) = i.toAlgHom v) ∧
      (∀ v, X.overlap.deriv (i.toAlgHom v) = 0) ∧
      (∀ a b, X.zeroMap.toAlgHom a = X.inftyMap.toAlgHom b →
        ∃ v, i.toAlgHom v = X.zeroMap.toAlgHom a) ∧
      ∀ v, X.point.toAlgHom (i.toAlgHom v) = ν.toAlgHom v := by
  obtain ⟨V, i₀, i₁, i, h₀, h₁, hd, hV⟩ := X.toGluedConnection.exists_horizontal
  exact ⟨V, i₀, i₁, i, X.point.comp i (χ := AlgHom.id k R) (fun r ↦ (valuesAtOne_includeLeft R r).symm),
    h₀, h₁, hd, hV, fun _ ↦ rfl⟩

/-- There is a map between any two rigidified glued torsors with connection. -/
theorem nonempty_hom : Nonempty (X ⟶ Y) := by
  obtain ⟨VX, iX₀, iX₁, iX, νX, hX₀, hX₁, hXd, -, hXν⟩ := X.exists_horizontal_point
  obtain ⟨VY, iY₀, iY₁, iY, νY, hY₀, hY₁, hYd, -, hYν⟩ := Y.exists_horizontal_point
  have hid : ∀ r : R, AlgHom.id k R r = r := fun _ ↦ rfl
  let φ : AffineTorsor.Hom (AlgHom.id k R) VX VY := (νY.inv hid).comp νX fun _ ↦ rfl
  have hφ : ∀ v, νY.toAlgHom (φ.toAlgHom v) = νX.toAlgHom v := fun v ↦
    νY.apply_inv_apply hid _
  obtain ⟨α, hα, -⟩ := iX.existsUnique_extend (χ := AlgHom.id k _) (fun _ ↦ rfl)
    (iY.comp φ (χ := Algebra.TensorProduct.includeLeft) fun _ ↦ rfl)
  obtain ⟨α₀, hα₀, -⟩ := iX₀.existsUnique_extend (χ := AlgHom.id k _) (fun _ ↦ rfl)
    (iY₀.comp φ (χ := Algebra.TensorProduct.includeLeft) fun _ ↦ rfl)
  obtain ⟨α₁, hα₁, -⟩ := iX₁.existsUnique_extend (χ := AlgHom.id k _) (fun _ ↦ rfl)
    (iY₁.comp φ (χ := Algebra.TensorProduct.includeLeft) fun _ ↦ rfl)
  have hαi : ∀ v, α.toAlgHom (iX.toAlgHom v) = iY.toAlgHom (φ.toAlgHom v) :=
    fun v ↦ DFunLike.congr_fun hα v
  have hc₀ : α.toAlgHom.comp X.zeroMap.toAlgHom = Y.zeroMap.toAlgHom.comp α₀.toAlgHom :=
    congrArg AffineTorsor.Hom.toAlgHom <| iX₀.extend_unique
      (e := α.comp X.zeroMap (χ := valuesMap R (tautToPunctured k)) fun _ ↦ rfl)
      (e' := Y.zeroMap.comp α₀ fun _ ↦ rfl) <| AlgHom.ext fun v ↦
        (congrArg α.toAlgHom (hX₀ v)).trans ((hαi v).trans ((hY₀ _).symm.trans
          (congrArg Y.zeroMap.toAlgHom (DFunLike.congr_fun hα₀ v).symm)))
  have hc₁ : α.toAlgHom.comp X.inftyMap.toAlgHom = Y.inftyMap.toAlgHom.comp α₁.toAlgHom :=
    congrArg AffineTorsor.Hom.toAlgHom <| iX₁.extend_unique
      (e := α.comp X.inftyMap (χ := inftyValues R) fun _ ↦ rfl)
      (e' := Y.inftyMap.comp α₁ fun _ ↦ rfl) <| AlgHom.ext fun v ↦
        (congrArg α.toAlgHom (hX₁ v)).trans ((hαi v).trans ((hY₁ _).symm.trans
          (congrArg Y.inftyMap.toAlgHom (DFunLike.congr_fun hα₁ v).symm)))
  have hαd : ∀ x, α.toAlgHom (X.overlap.deriv x) = Y.overlap.deriv (α.toAlgHom x) :=
    ChartConnection.map_deriv_of_horizontal isChartPoint_puncturedTaut α iX hXd
      fun v ↦ by rw [hαi, hYd]
  have hcoord : α.toAlgHom X.overlap.coordinate = Y.overlap.coordinate :=
    α.map_algebraMap _
  have hd₀ : ∀ a, α₀.toAlgHom (X.zero.deriv a) = Y.zero.deriv (α₀.toAlgHom a) := fun a ↦
    Y.zeroMap.injective (injective_valuesMap_tautToPunctured R) <| by
      have h1 := DFunLike.congr_fun hc₀ (X.zero.deriv a)
      have h2 := DFunLike.congr_fun hc₀ a
      rw [AlgHom.comp_apply, AlgHom.comp_apply] at h1 h2
      rw [← h1, X.zeroMap_deriv, hαd, h2, Y.zeroMap_deriv]
  have hd₁ : ∀ a, α₁.toAlgHom (X.infinity.deriv a) = Y.infinity.deriv (α₁.toAlgHom a) := fun a ↦
    Y.inftyMap.injective (injective_inftyValues R) <| by
      have h1 := DFunLike.congr_fun hc₁ (X.infinity.deriv a)
      have h2 := DFunLike.congr_fun hc₁ a
      rw [AlgHom.comp_apply, AlgHom.comp_apply] at h1 h2
      rw [← h1, X.inftyMap_deriv, map_neg, map_mul, map_mul, hcoord, hαd, h2, Y.inftyMap_deriv]
  refine ⟨⟨⟨⟨α₀, hd₀⟩, ⟨α₁, hd₁⟩, ⟨α, hαd⟩, hc₀, hc₁⟩, ?_⟩⟩
  exact congrArg AffineTorsor.Hom.toAlgHom <| iX.extend_unique
    (e := Y.point.comp α (χ := valuesAtOne R) fun _ ↦ rfl) (e' := X.point) <|
      AlgHom.ext fun v ↦ (congrArg Y.point.toAlgHom (hαi v)).trans
        ((hYν _).trans ((hφ v).trans (hXν v).symm))

/-- There is at most one map between two rigidified glued torsors with connection. -/
theorem subsingleton_hom : Subsingleton (X ⟶ Y) := by
  obtain ⟨VX, iX₀, iX₁, iX, νX, hX₀, hX₁, -, -, hXν⟩ := X.exists_horizontal_point
  obtain ⟨VY, -, -, iY, νY, -, -, -, hYV, hYν⟩ := Y.exists_horizontal_point
  refine ⟨fun β γ ↦ ?_⟩
  have key : ∀ (β : X ⟶ Y) v, ∃ w, β.overlap.map.toAlgHom (iX.toAlgHom v) = iY.toAlgHom w ∧
      νY.toAlgHom w = νX.toAlgHom v := fun β v ↦ by
    have e₀ : β.overlap.map.toAlgHom (iX.toAlgHom v) =
        Y.zeroMap.toAlgHom (β.zero.map.toAlgHom (iX₀.toAlgHom v)) :=
      (congrArg β.overlap.map.toAlgHom (hX₀ v).symm).trans (DFunLike.congr_fun β.zero_comm _)
    have e₁ : β.overlap.map.toAlgHom (iX.toAlgHom v) =
        Y.inftyMap.toAlgHom (β.infinity.map.toAlgHom (iX₁.toAlgHom v)) :=
      (congrArg β.overlap.map.toAlgHom (hX₁ v).symm).trans (DFunLike.congr_fun β.infinity_comm _)
    obtain ⟨w, hw⟩ := hYV _ _ (e₀.symm.trans e₁)
    refine ⟨w, e₀.trans hw.symm, ?_⟩
    rw [← hYν, hw, ← e₀]
    exact (DFunLike.congr_fun β.point_comm _).trans (hXν v)
  have hov : β.overlap.map = γ.overlap.map := iX.extend_unique <| AlgHom.ext fun v ↦ by
    obtain ⟨w, hw, hwν⟩ := key β v
    obtain ⟨w', hw', hwν'⟩ := key γ v
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hw, hw',
      (νY.bijective fun _ ↦ rfl).1 (hwν.trans hwν'.symm)]
  have hov' := congrArg AffineTorsor.Hom.toAlgHom hov
  refine RigidifiedConnection.Hom.ext ?_ ?_ (ChartConnection.Hom.ext hov)
  · refine ChartConnection.Hom.ext (AffineTorsor.Hom.ext (AlgHom.ext fun a ↦
      Y.zeroMap.injective (injective_valuesMap_tautToPunctured R) ?_))
    refine (DFunLike.congr_fun β.zero_comm a).symm.trans
      (Eq.trans ?_ (DFunLike.congr_fun γ.zero_comm a))
    rw [hov']
  · refine ChartConnection.Hom.ext (AffineTorsor.Hom.ext (AlgHom.ext fun a ↦
      Y.inftyMap.injective (injective_inftyValues R) ?_))
    refine (DFunLike.congr_fun β.infinity_comm a).symm.trans
      (Eq.trans ?_ (DFunLike.congr_fun γ.infinity_comm a))
    rw [hov']

/-- **Rigidified torsors with connection on the projective line are trivial.** Between any two
there is exactly one map. -/
theorem existsUnique_hom : ∃! _α : X ⟶ Y, True := by
  obtain ⟨α⟩ := X.nonempty_hom Y
  exact ⟨α, trivial, fun β _ ↦ (X.subsingleton_hom Y).elim β α⟩

variable {X Y} in
/-- Every map is an isomorphism. -/
theorem isIso (α : X ⟶ Y) : IsIso α :=
  ⟨(Y.nonempty_hom X).some, (X.subsingleton_hom X).elim _ _, (Y.subsingleton_hom Y).elim _ _⟩

variable (k R H) in
/-- The category of rigidified glued torsors with connection is equivalent to a point: it has an
object and exactly one map between any two. -/
theorem nonempty_and_existsUnique_hom :
    Nonempty (RigidifiedConnection k R H) ∧
      ∀ X Y : RigidifiedConnection k R H, ∃! _α : X ⟶ Y, True :=
  ⟨RigidifiedConnection.nonempty, fun X Y ↦ X.existsUnique_hom Y⟩

end RigidifiedConnection

end LanglandsStatement.ProjectiveLine

end
