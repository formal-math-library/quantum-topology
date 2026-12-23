/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.BaseChart
import Canon.Lemmas.FurtherProofs.PushForward.ConnectionFrames
import Canon.Lemmas.FurtherProofs.PushForward.TorusDirections

/-!
# The connections of a surface in a torus, by coordinates on the circle

The coordinates of a maximal torus are defined up to integers, so that they are coordinates on the
circle. The connections of a surface in the torus are then a product of circles, and those near the
trivial one are given by directions of the torus.

## Main definitions

* `LieStrata.IsCompactFrame.circleHom`: the torus elements with given coordinates on the circle.
* `KTheory.ConjugationTwisting.anglesConnection`: the connections.

## Main results

* `KTheory.ConjugationTwisting.anglesConnection_torusPoint`: these are all connections in the torus.
* `KTheory.ConjugationTwisting.exists_unitChart`: the connections near the trivial one.
-/

noncomputable section

open Topology KTheory
open scoped Matrix.Norms.L2Operator

/-- The coordinates of a product of circles, of period one, are an open quotient map. -/
theorem Circle.isOpenQuotientMap_exp (κ : Type*) [Finite κ] :
    IsOpenQuotientMap fun (y : κ → ℝ) i => Circle.exp (2 * Real.pi * y i) := by
  have h : IsOpenQuotientMap fun y : ℝ => Circle.exp (2 * Real.pi * y) := by
    refine ⟨fun z => ⟨Complex.arg z / (2 * Real.pi), ?_⟩, by fun_prop, ?_⟩
    · simp only [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
    · exact isLocalHomeomorph_circleExp.isOpenMap.comp
        (Homeomorph.mulLeft₀ _ Real.two_pi_pos.ne').isOpenMap
  exact .piMap fun _ => h

/-- Continuous coordinates on a product of tori that tell its points apart are a chart. -/
theorem KTheory.exists_isOpenEmbedding_torusPoint (K : Type) {κ : Type} [Group K]
    [TopologicalSpace K] [Fintype κ] {R : (κ → ℝ) → κ → ℝ} (hR : Continuous R)
    (hR' : Function.Injective fun v i => Circle.exp (2 * Real.pi * R v i)) :
    ∃ c : EquivariantMap K (TorusPlane K κ) (TorusPair K κ), IsOpenEmbedding c.1 ∧
      ∀ v, c.1 v = torusPoint K κ (R v.out.1) (R v.out.2) := by
  have h : IsOpenEmbedding fun v i => Circle.exp (2 * Real.pi * R v i) :=
    .of_continuous_injective_isOpenMap ((Circle.isOpenQuotientMap_exp κ).continuous.comp hR) hR'
      ((Circle.isOpenQuotientMap_exp κ).isOpenMap.comp fun U hU =>
        Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hU hR.continuousOn
          (hR'.of_comp (f := fun (y : κ → ℝ) i => Circle.exp (2 * Real.pi * y i))).injOn)
  exact ⟨⟨⟨fun v => torusPoint K κ (R v.out.1) (R v.out.2), (h.prodMap h).continuous⟩,
    fun _ _ => rfl⟩, h.prodMap h, fun _ => rfl⟩

namespace LieStrata.IsCompactFrame

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H} {θ : L →ₛₗ[starRingEnd ℂ] L}
  (hF : IsCompactFrame (matrixSubmonoid G) φ b θ)

/-- A torus element is given by the coordinates on the circle. -/
theorem torusElement_arg (y : ι → ℝ) : hF.torusElement (fun i =>
    Complex.arg (Circle.exp (2 * Real.pi * y i)) / (2 * Real.pi)) = hF.torusElement y := by
  refine hF.torusElement_eq_iff.2 fun i => ?_
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * Real.pi * y i)))
  exact ⟨m, by rw [hm]; field_simp; ring⟩

/-- **The torus elements with given coordinates on the circle.** -/
def circleHom : (ι → Circle) →* G where
  toFun z := hF.torusElement fun i => Complex.arg (z i) / (2 * Real.pi)
  map_one' := by
    simp [show (fun _ : ι => (0 : ℝ)) = 0 from rfl, hF.torusElement_zero]
  map_mul' z w := by
    obtain ⟨x, rfl⟩ := (Circle.isOpenQuotientMap_exp ι).surjective z
    obtain ⟨y, rfl⟩ := (Circle.isOpenQuotientMap_exp ι).surjective w
    have h := hF.torusElement_arg (x + y)
    simp only [Pi.add_apply, mul_add, Circle.exp_add] at h
    rw [hF.torusElement_arg, hF.torusElement_arg, ← hF.torusElement_add, ← h]
    rfl

/-- Its values on coordinates. -/
theorem circleHom_exp (y : ι → ℝ) :
    hF.circleHom (fun i => Circle.exp (2 * Real.pi * y i)) = hF.torusElement y :=
  hF.torusElement_arg y

/-- It is continuous. -/
theorem continuous_circleHom : Continuous hF.circleHom :=
  (Circle.isOpenQuotientMap_exp ι).isQuotientMap.continuous_iff.2
    (hF.continuous_torusElement.congr fun y => (hF.circleHom_exp y).symm)

/-- It is injective. -/
theorem injective_circleHom : Function.Injective hF.circleHom := fun z w h => by
  funext i
  obtain ⟨m, hm⟩ := hF.torusElement_eq_iff.1 h i
  rw [← Circle.exp_arg (z i), ← Circle.exp_arg (w i), Circle.exp_eq_exp]
  refine ⟨m, ?_⟩
  rw [← hm]
  field_simp
  ring

end LieStrata.IsCompactFrame

namespace KTheory.ConjugationTwisting

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {g p m d : ℕ} {ι L : Type} [Fintype ι] [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {b : LieAlgebra.Basis ι H} {θ : L →ₛₗ[starRingEnd ℂ] L}

/-- The connection with transports in the torus that have given coordinates on the circle. -/
def anglesConnection (hF : LieStrata.IsCompactFrame (matrixSubmonoid G) φ b θ)
    (x : TorusPair hF.torusGroup ((Fin g ⊕ Fin m) × ι)) : SurfaceConnection G g 0 m :=
  torusConnection hF.torusElement (fun i => Complex.arg (x.out.1 i) / (2 * Real.pi))
    fun i => Complex.arg (x.out.2 i) / (2 * Real.pi)

omit [CompactSpace G] in
/-- **The coordinates of the torus on the circle** are coordinates of its connections. -/
theorem anglesConnection_torusPoint (hF : LieStrata.IsCompactFrame (matrixSubmonoid G) φ b θ) :
    Continuous (anglesConnection (g := g) (m := m) hF) ∧
    Function.Injective (anglesConnection (g := g) (m := m) hF) ∧
    ∀ x y, anglesConnection (g := g) (m := m) hF (torusPoint _ _ x y) =
      torusConnection hF.torusElement x y := by
  refine ⟨?_, fun x y h => ?_, fun x y => ?_⟩
  · have h1 : ∀ e, Continuous fun x : TorusPair hF.torusGroup ((Fin g ⊕ Fin m) × ι) =>
        hF.circleHom fun q => x.out.1 (e, q) := fun e => hF.continuous_circleHom.comp
      (continuous_pi fun q => (continuous_apply _).comp continuous_fst)
    have h2 : ∀ e, Continuous fun x : TorusPair hF.torusGroup ((Fin g ⊕ Fin m) × ι) =>
        hF.circleHom fun q => x.out.2 (e, q) := fun e => hF.continuous_circleHom.comp
      (continuous_pi fun q => (continuous_apply _).comp continuous_snd)
    refine (continuous_pi fun s => ?_).prodMk (continuous_pi fun k => h2 _)
    rcases s with (i | i) | i | k
    exacts [h1 _, h2 _, i.elim0, h1 _]
  · have h1 : ∀ e q, x.out.1 (e, q) = y.out.1 (e, q) := fun e => congrFun <|
      hF.injective_circleHom <| by
        rcases e with i | k
        exacts [congrFun (congrArg Prod.fst h) (.inl (.inl i)),
          congrFun (congrArg Prod.fst h) (.inr (.inr k))]
    have h2 : ∀ e q, x.out.2 (e, q) = y.out.2 (e, q) := fun e => congrFun <|
      hF.injective_circleHom <| by
        rcases e with i | k
        exacts [congrFun (congrArg Prod.fst h) (.inl (.inr i)), congrFun (congrArg Prod.snd h) k]
    exact Prod.ext (funext fun q => h1 _ _) (funext fun q => h2 _ _)
  · refine Prod.ext (funext fun s => ?_) (funext fun k => hF.circleHom_exp _)
    rcases s with (i | i) | i | k
    exacts [hF.circleHom_exp _, hF.circleHom_exp _, i.elim0, hF.circleHom_exp _]

/-- **The connections in the torus near the trivial one** are given by its directions. -/
theorem exists_unitChart [DecidableEq ι] (hF : LieStrata.IsCompactFrame (matrixSubmonoid G) φ b θ)
    {ε : ℝ} (hε : IsOpenEmbedding (circlesTube G d ε 1).1) :
    ∃ c : EquivariantMap hF.torusGroup (TorusPlane hF.torusGroup ((Fin g ⊕ Fin m) × ι))
        (TorusPair hF.torusGroup ((Fin g ⊕ Fin m) × ι)), IsOpenEmbedding c.1 ∧
      ∀ v, anglesConnection (g := g) (m := m) hF (c.1 v) =
        ((baseChart ε).1 (hF.torusDirections (Fin g ⊕ Fin m) v)).out := by
  have h1 : ∀ {x y : ι → ℝ}, hF.torusElement (hF.torusRadial ε x) =
      hF.torusElement (hF.torusRadial ε y) → x = y := fun {x y} h => by
    rw [← hF.expGroup_torusLie, ← hF.expGroup_torusLie, hF.torusLie_torusRadial,
      hF.torusLie_torusRadial] at h
    exact hF.injective_torusLie (congrArg (fun v : Fin 1 → ThomSpace G d => liePoint (v 0).1)
      (hε.injective (a₁ := fun _ => (adjointPoint (hF.torusLie x), WithTrivialAction.mk 0))
        (a₂ := fun _ => (adjointPoint (hF.torusLie y), WithTrivialAction.mk 0))
          (funext fun _ => Prod.ext (congrArg Conjugation.mk h) rfl)))
  obtain ⟨c, hc, hcv⟩ := exists_isOpenEmbedding_torusPoint hF.torusGroup
    (R := fun v (e : (Fin g ⊕ Fin m) × ι) => hF.torusRadial ε (fun q => v (e.1, q)) e.2)
    (continuous_pi fun e => (continuous_apply e.2).comp
      ((hF.continuous_torusRadial ε).comp (continuous_pi fun q => continuous_apply _)))
    fun v w h => funext fun e => by
      refine congrFun (h1 (x := fun q => v (e.1, q)) (y := fun q => w (e.1, q)) ?_) e.2
      rw [← hF.circleHom_exp, ← hF.circleHom_exp]
      exact congrArg _ (funext fun q => congrFun h (e.1, q))
  have h2 : ∀ y : ι → ℝ, hF.torusElement (hF.torusRadial ε y) =
      expGroup (squeeze ε (liePoint (adjointPoint (hF.torusLie y)))) := fun y => by
    rw [← hF.expGroup_torusLie, hF.torusLie_torusRadial]
    rfl
  refine ⟨c, hc, fun v => ?_⟩
  rw [hcv, (anglesConnection_torusPoint hF).2.2]
  refine Prod.ext (funext fun s => ?_) (funext fun k => h2 fun q => v.out.2 (.inr k, q))
  rcases s with (i | i) | i | k
  exacts [h2 fun q => v.out.1 (.inl i, q), h2 fun q => v.out.2 (.inl i, q), i.elim0,
    h2 fun q => v.out.1 (.inr k, q)]

end KTheory.ConjugationTwisting
