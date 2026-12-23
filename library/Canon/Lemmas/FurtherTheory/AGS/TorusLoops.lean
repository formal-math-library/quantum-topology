import Canon.Lemmas.Bordism.FlatTorusCircleProduct
import Canon.Lemmas.DefectTQFT.AGS.TorusGraphWinding
import Canon.Lemmas.DefectTQFT.AGS.TorusShear
import Canon.Lemmas.FurtherTheory.FatGraph.PuncturedTorusLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.FundamentalGroup.TorusFreeLoop
import Canon.Lemmas.Surface.FlatTorusClass
import Canon.Lemmas.Surface.SimpleLoopTorus

/-!
# The loops of a graph of the torus generate its fundamental group

An open embedding of the surface of the standard pattern of genus one into the torus takes the two
loops to a basis of the fundamental group.  The second loop is simple, so its class is primitive;
and a map to the circle turns once along the first and not along the second.

## Main results

* `DefectTQFT.AGS.isCoprime_turns`: simple loops of the torus are primitive.
* `DefectTQFT.AGS.isUnit_cross_turns`: the two loops are a basis.
-/

open Manifold (FlatTorus)
open FundamentalGroup Topology unitInterval
open scoped Manifold

noncomputable section

namespace DefectTQFT.AGS

/-- The linear diffeomorphism of a matrix in coordinates. -/
theorem flatSL_apply (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) (q : FlatTorus 2) (i : Fin 2) :
    (Surface.flatSL A : FlatTorus 2 ≃ₜ FlatTorus 2) q i = A.1 i 0 • q 0 + A.1 i 1 • q 1 := by
  obtain ⟨x, rfl⟩ := Manifold.FlatTorus.proj_surjective q
  rw [Surface.flatSL_proj]
  have h : ∀ a b : ℤ, ((a * x 0 + b * x 1 : ℝ) : AddCircle (1 : ℝ)) =
      a • (x 0 : AddCircle (1 : ℝ)) + b • (x 1 : AddCircle (1 : ℝ)) := fun a b => by
    rw [AddCircle.coe_add, ← zsmul_eq_mul, ← zsmul_eq_mul, AddCircle.coe_zsmul,
      AddCircle.coe_zsmul]
  fin_cases i
  · exact h _ _
  · exact h _ _

/-- The degree of a self-map of the circle from a lift of its values to the real line. -/
theorem degree_eq_of_lift_unitInterval (f : C(Circle, Circle)) (Γ : C(I, ℝ))
    (hΓ : ∀ t : I, Circle.exp (2 * Real.pi * Γ t) = f (Circle.exp (2 * Real.pi * t))) {k : ℤ}
    (hk : Γ 1 = Γ 0 + k) : Circle.degree f = k := by
  have h := (Circle.fundamentalGroupEquiv_apply_eq_iff (circleLoop f)
    ⟨fun t => 2 * Real.pi * Γ t, by fun_prop⟩ hΓ k).2 (by
      show 2 * Real.pi * Γ 1 = 2 * Real.pi * Γ 0 + k * (2 * Real.pi)
      rw [hk]
      ring)
  exact Multiplicative.ofAdd.injective ((Circle.fundamentalGroupEquiv_circleClass f).symm.trans h)

/-- The class of a simple loop of the torus is trivial or primitive. -/
theorem isCoprime_turns {x : FlatTorus 2} (p : Path x x) (hp : Set.InjOn p (Set.Ico 0 1))
    (h : Concat.mk p ≠ 1) : IsCoprime (turnsHom x 0 (Concat.mk p)).toAdd
      (turnsHom x 1 (Concat.mk p)).toAdd := by
  obtain ⟨c, hc⟩ := exists_circleMap p
  let Ψ := FlatTorus.circleProd.toHomeomorph
  let c' : C(Circle, Circle × Circle) := (Ψ : C(FlatTorus 2, Circle × Circle)).comp c
  choose Γ hΓ hΓ1 using fun i => exists_lift_turnsHom i p
  have hc' : ∀ t : I, c' (Circle.exp (2 * Real.pi * t)) =
      (Circle.exp (2 * Real.pi * Γ 0 t), Circle.exp (2 * Real.pi * Γ 1 t)) := fun t => by
    have e : p t = FlatTorus.proj !₂[Γ 0 t, Γ 1 t] := funext fun i => by
      rw [← hΓ]
      fin_cases i <;> rfl
    show FlatTorus.circleProd (c _) = _
    rw [hc, e, FlatTorus.circleProd_proj]
    rfl
  have h0 : Torus.loopClass c' 0 = (turnsHom x 0 (Concat.mk p)).toAdd :=
    degree_eq_of_lift_unitInterval _ (Γ 0) (fun t => (congrArg Prod.fst (hc' t)).symm) (hΓ1 0)
  have h1 : Torus.loopClass c' 1 = (turnsHom x 1 (Concat.mk p)).toAdd :=
    degree_eq_of_lift_unitInterval _ (Γ 1) (fun t => (congrArg Prod.snd (hc' t)).symm) (hΓ1 1)
  rw [← h0, ← h1]
  refine Surface.SimpleLoop.isCoprime_loopClass_of_injective c' (Ψ.injective.comp ?_) fun hz => ?_
  · have hex : ∀ z : Circle, ∃ t : I, t ∈ Set.Ico 0 1 ∧ Circle.exp (2 * Real.pi * t) = z := by
      intro z
      obtain ⟨t, ht⟩ := exists_unitInterval_exp_eq z
      rcases eq_or_ne t 1 with rfl | h1
      · exact ⟨0, ⟨le_rfl, zero_lt_one⟩, by rw [← ht]; simp⟩
      · exact ⟨t, ⟨t.2.1, lt_of_le_of_ne t.2.2 h1⟩, ht⟩
    intro a b hab
    obtain ⟨s, hs, rfl⟩ := hex a
    obtain ⟨t, ht, rfl⟩ := hex b
    rw [hp hs ht ((hc s).symm.trans (hab.trans (hc t)))]
  · refine h (injective_turnsHom x (funext fun i => Multiplicative.toAdd.injective ?_))
    dsimp only
    rw [map_one, toAdd_one]
    fin_cases i
    · exact h0.symm.trans (congrFun hz 0)
    · exact h1.symm.trans (congrFun hz 1)

/-- The loop that turns once in one direction. -/
theorem exists_turnsHom_eq (x : FlatTorus 2) (i : Fin 2) : ∃ c : Concat (FlatTorus 2) x, ∀ j,
    turnsHom x j c = Multiplicative.ofAdd (if j = i then 1 else 0) := by
  let p : Path x x :=
    { toFun := fun t j => x j + ((if j = i then (t : ℝ) else 0 : ℝ) : AddCircle (1 : ℝ))
      continuous_toFun := continuous_pi fun j => continuous_const.add
        ((AddCircle.continuous_mk' (1 : ℝ)).comp (by split_ifs <;> fun_prop))
      source' := funext fun j => by simp
      target' := funext fun j => by
        show x j + ((if j = i then (1 : ℝ) else 0 : ℝ) : AddCircle (1 : ℝ)) = x j
        split_ifs <;> simp }
  refine ⟨Concat.mk p, fun j => ?_⟩
  obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (x j)
  refine (turnsHom_mk_eq_iff j p ⟨fun t => r + if j = i then (t : ℝ) else 0, by
    split_ifs <;> fun_prop⟩ (fun t => ?_) _).2 ?_
  · show ((r + if j = i then (t : ℝ) else 0 : ℝ) : AddCircle (1 : ℝ)) = x j + _
    rw [AddCircle.coe_add, ← hr]
  · show r + (if j = i then ((1 : I) : ℝ) else 0) = r + (if j = i then ((0 : I) : ℝ) else 0) + _
    split_ifs <;> simp

/-- A homomorphism from the fundamental group of the torus to the integers is linear in the
turns. -/
theorem exists_linear_turns {x : FlatTorus 2} (ψ : Concat (FlatTorus 2) x →* Multiplicative ℤ) :
    ∃ a b : ℤ, ∀ c, (ψ c).toAdd = a * (turnsHom x 0 c).toAdd + b * (turnsHom x 1 c).toAdd := by
  choose l hl using exists_turnsHom_eq x
  refine ⟨(ψ (l 0)).toAdd, (ψ (l 1)).toAdd, fun c => ?_⟩
  have hc : c = l 0 ^ (turnsHom x 0 c).toAdd * l 1 ^ (turnsHom x 1 c).toAdd :=
    injective_turnsHom x (funext fun i => Multiplicative.toAdd.injective (by
      dsimp only
      rw [map_mul, map_zpow, map_zpow, hl, hl, toAdd_mul, toAdd_zpow, toAdd_zpow]
      fin_cases i <;> simp))
  conv_lhs => rw [hc, map_mul, map_zpow, map_zpow, toAdd_mul, toAdd_zpow, toAdd_zpow]
  simp only [smul_eq_mul, mul_comm]

/-- A map to the circle turns along a loop of the graph as often as a lift of its values on the
loop to the real line. -/
theorem turns_handleClass_eq_iff {S : Type*} [TopologicalSpace S] {g : ℕ}
    {e : C(GluingPattern.Carrier.{0} (standardPattern g), S)} (v : C(S, Circle)) (i : Fin (2 * g))
    (Γ : C(I, ℝ)) (hΓ : ∀ t, Circle.exp (Γ t) = v (e (handleLoop (standardPattern g) i t)))
    (k : ℤ) : Circle.fundamentalGroupEquiv _ (Concat.map v rfl (Concat.map e rfl
      (graphClassHom (standardPattern g) (FreeGroup.of i)))).unop = Multiplicative.ofAdd k ↔
        Γ 1 = Γ 0 + k * (2 * Real.pi) := by
  rw [← Circle.fundamentalGroupEquiv_apply_eq_iff
    (((handleLoop (standardPattern g) i).map e.continuous).map v.continuous) Γ hΓ k,
    graphClassHom, FreeGroup.lift_apply_of, map_concat_mk, map_concat_mk]
  rfl

/-- **The two loops are a basis** of the fundamental group of the torus. -/
theorem isUnit_cross_turns {e : C(GluingPattern.Carrier.{0} (standardPattern 1), FlatTorus 2)}
    (he : IsOpenEmbedding e) (T : Fin (2 * 1) → Fin 2 → ℤ)
    (hT : ∀ i j, (turnsHom _ j (Concat.map e rfl
      (graphClassHom (standardPattern 1) (FreeGroup.of i)))).toAdd = T i j) :
    IsUnit (T 0 0 * T 1 1 - T 0 1 * T 1 0) := by
  obtain ⟨v, hv⟩ := exists_extend_crossingFun he
  let x := e (basePoint (standardPattern 1))
  let ψ : Concat (FlatTorus 2) x →* Multiplicative ℤ :=
    { toFun := fun c => Circle.fundamentalGroupEquiv (v x) (Concat.map v rfl c).unop
      map_one' := by rw [map_one, MulOpposite.unop_one, map_one]
      map_mul' := fun a b => by rw [map_mul, MulOpposite.unop_mul, map_mul, mul_comm] }
  obtain ⟨a, b, hψ⟩ := exists_linear_turns ψ
  -- the map turns once along the first loop
  have h0 : a * T 0 0 + b * T 0 1 = 1 := by
    rw [← hT, ← hT, ← hψ]
    refine congrArg Multiplicative.toAdd ((turns_handleClass_eq_iff v 0 ⟨fun t => 2 * Real.pi *
      max 0 (min 1 (max (min (20 * (t : ℝ) - 19 / 2) (1 / 2)) (25 / 2 * (t : ℝ) - 33 / 4))),
      by fun_prop⟩ (fun t => ((hv _).trans (crossingFun_handleLoop t)).symm) 1).2 ?_)
    norm_num
  -- and not along the second
  have h1 : a * T 1 0 + b * T 1 1 = 0 := by
    rw [← hT, ← hT, ← hψ]
    refine congrArg Multiplicative.toAdd ((turns_handleClass_eq_iff v 1 ⟨fun t => 2 * Real.pi *
      squareTurn ((planeLoop (standardPattern 1) 1).extend t), ?_⟩ (fun t => ?_) 0).2 ?_)
    · exact continuous_const.mul (continuous_squareTurn.comp
        ((planeLoop _ _).continuous_extend.comp continuous_subtype_val))
    · rw [hv, crossingFun, if_neg]
      · exact congrArg (fun r => Circle.exp (2 * Real.pi * squareTurn r)) (Path.extend_apply _ t.2)
      rintro ⟨hz, hy⟩
      change ((((1 : Fin (2 * 1)) : ℕ) : ℝ) + 1) * min (planeLoop (standardPattern 1) 1 t 1) 0 =
        planeLoop (standardPattern 1) 1 t 1 at hz
      change planeLoop (standardPattern 1) 1 t 1 < 0 at hy
      rw [min_eq_left hy.le] at hz
      norm_num at hz
      linarith
    · simp
  -- the second loop is simple, so primitive
  obtain ⟨r, s, hrs⟩ : IsCoprime (T 1 0) (T 1 1) := by
    obtain ⟨γ, hmk, hγ, -⟩ := FurtherTheory.FatGraph.isSimpleLoopWord_loop (standardPattern 1) 1
    obtain ⟨-, w, -, -, hw⟩ := exists_crossing_maps he
    have h := isCoprime_turns (γ.map e.continuous) (he.injective.comp_injOn hγ) fun h => hw (by
      rw [← hmk, map_concat_mk, h, map_one])
    rwa [← map_concat_mk, hmk, hT, hT] at h
  refine IsUnit.of_mul_eq_one (s * a - r * b) ?_
  linear_combination h0 + (a * T 0 0 + b * T 0 1) * hrs - (T 0 0 * r + T 0 1 * s) * h1

end DefectTQFT.AGS
