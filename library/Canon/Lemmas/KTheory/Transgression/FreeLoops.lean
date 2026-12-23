/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ComplementaryLemmas.SingularTheory.WeakEquivalence
import Canon.Lemmas.KTheory.Transgression.UniversalTorsor
import Canon.Lemmas.Topology.CubeLifts
import Canon.Lemmas.Topology.WeakHomotopyEquivContractible

/-!
# The free loops of a classifying space

The homotopy orbit space `EG ×_G G` of the conjugation action is weakly equivalent to the free loop
space of `BG`: the class `[e, g]` goes to the loop made by a path in `EG` from `e` to `g e`.  Both
spaces are images of the orbit space of the paths in `EG` that end at a translate of their start,
and maps of cubes lift along the two projections, with given lifts on the boundary.

## Main results

* `Supplements.isWeakHomotopyEquiv_loop`: the map is a weak homotopy equivalence.
* `Supplements.exists_weakEquivalence_transgression`: the transgression to the conjugation action
  is integration over the circle, carried along a weak homotopy equivalence `EG ×_G G → LBG`.
-/

open CategoryTheory MonoidalCategory Topology TopGSpace AlgebraicTopology DeltaGeneratedQuillen
open scoped unitInterval

noncomputable section

namespace Supplements

universe u

section Torsor

variable {F : Type*} [Group F] [TopologicalSpace F] {E B : Type*} [TopologicalSpace E]
  [TopologicalSpace B] [MulAction F E] {p : C(E, B)}

/-- **Cubes lift** where simplices do, as a cube is a retract of a simplex. -/
theorem IsSimplexTorsor.exists_lift_cube (hp : IsSimplexTorsor F p) (n : ℕ)
    (s : C(I^(Fin n), B)) : ∃ τ : C(I^(Fin n), E), ∀ x, p (τ x) = s x := by
  have hi : ∀ x : I^(Fin n), (Fin.cons (1 - ∑ k, (x k : ℝ) / n) fun k => (x k : ℝ) / n :
      Fin (n + 1) → ℝ) ∈ stdSimplex ℝ (Fin (n + 1)) := fun x => by
    refine ⟨fun j => ?_, ?_⟩
    · refine Fin.cases ?_ (fun k => ?_) j
      · have : ∑ k : Fin n, (x k : ℝ) / n ≤ ∑ _k : Fin n, (1 : ℝ) / n :=
          Finset.sum_le_sum fun k _ => by gcongr; exact (x k).2.2
        have h1 : ∑ _k : Fin n, (1 : ℝ) / n ≤ 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
          exact div_self_le_one _
        exact sub_nonneg.2 (this.trans h1)
      · exact div_nonneg (x k).2.1 (Nat.cast_nonneg n)
    · rw [Fin.sum_univ_succ]
      simp
  let i : C(I^(Fin n), stdSimplex ℝ (Fin (n + 1))) := ⟨fun x => ⟨_, hi x⟩,
    (continuous_pi fun j => Fin.cases (by simp only [Fin.cons_zero]; fun_prop)
      (fun k => by simp only [Fin.cons_succ]; fun_prop) j).subtype_mk _⟩
  let r : C(stdSimplex ℝ (Fin (n + 1)), I^(Fin n)) :=
    ⟨fun y k => Set.projIcc 0 1 zero_le_one (n * y.1 k.succ), continuous_pi fun k =>
      continuous_projIcc.comp (continuous_const.mul ((continuous_apply k.succ).comp
        continuous_subtype_val))⟩
  obtain ⟨τ, hτ⟩ := hp.exists_lift n (s.comp r)
  refine ⟨τ.comp i, fun x => (congrArg (fun f => f (i x)) hτ).trans (congrArg s ?_)⟩
  ext k
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos k).ne'
  change ((Set.projIcc (0 : ℝ) 1 zero_le_one (n * ((x k : ℝ) / n)) : I) : ℝ) = x k
  rw [mul_div_cancel₀ _ hn, Set.projIcc_val]

/-- A map along which simplices lift, with a group acting simply transitively along its fibres, is
a **Serre fibration**. -/
theorem IsSimplexTorsor.isSerreFibration [ContinuousSMul F E] (hp : IsSimplexTorsor F p) :
    IsSerreFibration p := fun n g H h₀ => by
  obtain ⟨d, hd⟩ := hp.exists_difference
  obtain ⟨W, hW⟩ := hp.exists_lift_cube (n + 1) (H.comp ⟨fun x => (cubeTail x, x 0),
    (continuous_cubeTail n).prodMk (continuous_apply 0)⟩)
  let V : C((I^(Fin n)) × I, E) := ⟨fun z => W (cubeCons z.2 z.1),
    W.continuous.comp ((continuous_cubeCons n).comp (continuous_snd.prodMk continuous_fst))⟩
  have hV : ∀ z, p (V z) = H z := fun z => hW _
  have e : ∀ c, p (V (c, 0)) = p (g c) := fun c => (hV _).trans (h₀ c)
  exact ⟨⟨fun z => d ⟨(V (z.1, 0), g z.1), e z.1⟩ • V z, by fun_prop⟩, fun c => hd ⟨_, e c⟩,
    ContinuousMap.ext fun z => (hp.proj_smul _ _).trans (hV z)⟩

end Torsor

attribute [local instance] pointAction continuousSMul_point

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {EG : TopGSpace G}

/-- The paths in `EG` from a point to its translate by an element of `G`, with this element. -/
def TranslatePath (EG : TopGSpace G) : Type u :=
  {q : C(I, EG.obj.V) × G // q.1 1 = q.2 • q.1 0}

namespace TranslatePath

instance : TopologicalSpace (TranslatePath EG) := instTopologicalSpaceSubtype

/-- The group translates the paths and conjugates the elements. -/
instance : MulAction G (TranslatePath EG) where
  smul k q := ⟨(⟨fun t => k • q.1.1 t, by fun_prop⟩, k * q.1.2 * k⁻¹), by
    change k • q.1.1 1 = (k * q.1.2 * k⁻¹) • k • q.1.1 0
    rw [q.2, smul_smul, smul_smul, inv_mul_cancel_right]⟩
  one_smul q := Subtype.ext (Prod.ext (ContinuousMap.ext fun t => one_smul G (q.1.1 t)) (by
    change 1 * q.1.2 * 1⁻¹ = q.1.2
    group))
  mul_smul k l q := Subtype.ext (Prod.ext
    (ContinuousMap.ext fun t => mul_smul k l (q.1.1 t)) (by
    change k * l * q.1.2 * (k * l)⁻¹ = k * (l * q.1.2 * l⁻¹) * k⁻¹
    group))

instance : ContinuousSMul G (TranslatePath EG) := ⟨by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    exact (continuous_fst.comp continuous_fst).smul
      ((continuous_fst.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).eval
        continuous_snd)
  · have : Continuous fun z : G × TranslatePath EG => z.2.1.2 :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
    exact (continuous_fst.mul this).mul continuous_fst.inv⟩

/-- The start of a path. -/
def start (EG : TopGSpace G) : C(TranslatePath EG, EG.obj.V) :=
  ⟨fun q => q.1.1 0, (continuous_fst.comp continuous_subtype_val).eval continuous_const⟩

variable (EG) in
/-- The projection to the orbits. -/
def orbitMap : C(TranslatePath EG, MulAction.orbitRel.Quotient G (TranslatePath EG)) :=
  ⟨Quotient.mk'', continuous_quotient_mk'⟩

theorem isOpenQuotientMap_orbitMap : IsOpenQuotientMap (orbitMap EG) :=
  MulAction.isOpenQuotientMap_quotientMk

omit [IsTopologicalGroup G] in
theorem orbitMap_eq_iff (q q' : TranslatePath EG) :
    orbitMap EG q = orbitMap EG q' ↔ ∃ g : G, g • q = q' := by
  refine eq_comm.trans (Quotient.eq''.trans ?_)
  exact (MulAction.orbitRel_apply).trans Iff.rfl

/-- The start of a path and the element that translates it. -/
def toProd (EG : TopGSpace G) : C(TranslatePath EG, EG.obj.V × (conjugation G).obj.V) :=
  ⟨fun q => (q.1.1 0, q.1.2), (start EG).continuous.prodMk
    (continuous_snd.comp continuous_subtype_val)⟩

theorem toProd_smul (k : G) (q : TranslatePath EG) : toProd EG (k • q) = k • toProd EG q :=
  rfl

variable (EG) in
/-- The class `[e, g]` of a path from `e` to `g e`. -/
def ends : C(MulAction.orbitRel.Quotient G (TranslatePath EG),
    (borelConstruction EG).obj (conjugation G)) :=
  ⟨Quotient.lift (fun q => borelBase EG (conjugation G) (toProd EG q)) fun q q' h => by
      obtain ⟨g, rfl⟩ := (orbitMap_eq_iff q q').1 (Quotient.sound h)
      exact (borelBase_eq_iff EG (conjugation G)).2 ⟨g, (toProd_smul g q).symm⟩,
    continuous_quot_lift _ ((borelBase EG (conjugation G)).comp (toProd EG)).continuous⟩

variable (EG) in
/-- The image of a path in `BG`, a loop. -/
def loopOf : C(TranslatePath EG, C(Circle, Action.orbitSpace.obj EG.obj)) :=
  loopsOfPaths ⟨fun z => orbitProj EG (z.2.1.1 z.1), (orbitProj EG).continuous.comp
    ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).eval continuous_fst)⟩
    fun q => ((orbitProj_eq_iff EG).2 ⟨q.1.2, q.2.symm⟩).symm

omit [IsTopologicalGroup G] in
theorem loopOf_exp (q : TranslatePath EG) (t : I) :
    loopOf EG q (Circle.exp (2 * Real.pi * t)) = orbitProj EG (q.1.1 t) :=
  loopsOfPaths_circleExp _ _ q t

omit [IsTopologicalGroup G] in
/-- Maps of the circle with equal values at the points `exp (2 π i t)` are equal. -/
theorem ext_circle {B : Type*} [TopologicalSpace B] {a b : C(Circle, B)}
    (h : ∀ t : I, a (Circle.exp (2 * Real.pi * t)) = b (Circle.exp (2 * Real.pi * t))) : a = b :=
  ContinuousMap.ext fun z => by
    obtain ⟨⟨t, _⟩, ht⟩ := (isQuotientMap_circleSweep PUnit.{1}).surjective (z, PUnit.unit)
    obtain rfl : Circle.exp (2 * Real.pi * t) = z := congrArg Prod.fst ht
    exact h t

variable (EG) in
/-- The loop of an orbit of paths. -/
def loops : C(MulAction.orbitRel.Quotient G (TranslatePath EG),
    C(Circle, Action.orbitSpace.obj EG.obj)) :=
  ⟨Quotient.lift (loopOf EG) fun q q' h => by
      obtain ⟨g, rfl⟩ := (orbitMap_eq_iff q q').1 (Quotient.sound h)
      refine ext_circle fun t => ?_
      rw [loopOf_exp, loopOf_exp]
      exact (orbitProj_eq_iff EG).2 ⟨g, rfl⟩,
    continuous_quot_lift _ (loopOf EG).continuous⟩

/-- Cubes of classes `[e, g]` lift to paths, with given lifts on the boundary. -/
theorem hasCubeLifts_ends (hEG : IsUniversalFree G EG) : HasCubeLifts (ends EG) := by
  intro n f F hF
  have hT := isSimplexTorsor_borelBase hEG (conjugation G)
  obtain ⟨P, hP⟩ := hT.exists_lift_cube n F
  obtain ⟨l, hl, hl'⟩ := hT.exists_lift_of_equivariantMap isOpenQuotientMap_orbitMap orbitMap_eq_iff
    (toProd EG) toProd_smul f (P.comp ⟨Subtype.val, continuous_subtype_val⟩) fun b q hq => by
      change ends EG (orbitMap EG q) = borelBase EG (conjugation G) (P b)
      rw [hq, hP, hF]
  have := hEG.2
  have hE : HasCubeLifts (ContinuousMap.const EG.obj.V PUnit.unit.{u + 1}) :=
    have hw := ContinuousMap.isWeakHomotopyEquiv_of_contractibleSpace
      (ContinuousMap.const EG.obj.V PUnit.unit.{u + 1})
    hasCubeLifts_of_bijective (fun n g H _ => ⟨g.comp ContinuousMap.fst, fun _ => rfl, rfl⟩) hw.1.2
      hw.2
  let e : C(I^(Fin n), EG.obj.V) := ⟨fun c => (P c).1, by fun_prop⟩
  let γ : C(I^(Fin n), G) := ⟨fun c => (P c).2, continuous_snd.comp P.continuous⟩
  have hc : Continuous fun z : I × Cube.boundary (Fin n) => (l z.2).1.1 z.1 :=
    (continuous_fst.comp (continuous_subtype_val.comp (l.continuous.comp continuous_snd))).eval
      continuous_fst
  obtain ⟨W, h₀, h₁, hb, -⟩ := hE.exists_lift_homotopy n e ⟨fun c => γ c • e c, by fun_prop⟩ ⟨_, hc⟩
    (fun b => congrArg Prod.fst (hl' b)) (fun b => (l b).2.trans (congrArg₂ (fun (k : G) x => k • x)
      (congrArg Prod.snd (hl' b)) (congrArg Prod.fst (hl' b)))) (ContinuousMap.const _ PUnit.unit)
    (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  let V : C(I^(Fin n), C(I, EG.obj.V)) := (W.comp ContinuousMap.prodSwap).curry
  have hV : ∀ c, V c 1 = γ c • V c 0 := fun c => (h₁ c).trans (congrArg (γ c • ·) (h₀ c).symm)
  refine ⟨(orbitMap EG).comp ⟨fun c => ⟨(V c, γ c), hV c⟩,
    (V.continuous.prodMk γ.continuous).subtype_mk _⟩, fun b => ?_, ContinuousMap.ext fun c => ?_⟩
  · refine Eq.trans (congrArg (orbitMap EG) (Subtype.ext (Prod.ext ?_ ?_))) (hl b)
    · exact ContinuousMap.ext fun t => hb t b
    · exact (congrArg Prod.snd (hl' b)).symm
  · refine Eq.trans (congrArg (borelBase EG (conjugation G)) ?_) (hP c)
    exact Prod.ext (h₀ c) rfl

/-- Cubes of loops lift to paths, with given lifts on the boundary. -/
theorem hasCubeLifts_loops (hEG : IsUniversalFree G EG) : HasCubeLifts (loops EG) := by
  intro n f F hF
  have hT := isSimplexTorsor_orbitProjection hEG
  obtain ⟨d, hd⟩ := hT.exists_difference
  obtain ⟨g, hg⟩ := hT.exists_lift_cube n ⟨fun c => F c 1, by fun_prop⟩
  have hz : ∀ c, F c (Circle.exp (2 * Real.pi * (0 : I))) = F c 1 := fun c => by simp
  obtain ⟨l, hl, hl'⟩ := hT.exists_lift_of_equivariantMap isOpenQuotientMap_orbitMap orbitMap_eq_iff
    (start EG) (fun _ _ => rfl) f (g.comp ⟨Subtype.val, continuous_subtype_val⟩) fun b q hq => by
      change orbitProj EG (q.1.1 0) = orbitProj EG (g b)
      rw [hg, ← loopOf_exp]
      change loops EG (orbitMap EG q) _ = F b 1
      rw [hq, ← hF, hz]
  have hc : Continuous fun z : Cube.boundary (Fin n) × I => (l z.1).1.1 z.2 :=
    (continuous_fst.comp (continuous_subtype_val.comp (l.continuous.comp continuous_fst))).eval
      continuous_snd
  obtain ⟨W, -, hb, hW⟩ := exists_lift_rel hT.isSerreFibration n g ⟨_, hc⟩
    ⟨fun z => F z.1 (Circle.exp (2 * Real.pi * z.2)), by fun_prop⟩ hl'
    (fun c => (hz c).trans (hg c).symm) fun b t => by
      change F b _ = orbitProj EG ((l b).1.1 t)
      rw [hF, ← hl, ← loopOf_exp]
      rfl
  have hp : ∀ c t, orbitProj EG (W (c, t)) = F c (Circle.exp (2 * Real.pi * t)) := fun c t =>
    congrArg (fun k => k (c, t)) hW
  have h₁ : ∀ c, orbitProj EG (W (c, 0)) = orbitProj EG (W (c, 1)) := fun c => by
    rw [hp, hp]
    simp
  let γ : C(I^(Fin n), G) := ⟨fun c => d ⟨(W (c, 0), W (c, 1)), h₁ c⟩, by fun_prop⟩
  have hγ : ∀ c, W.curry c 1 = γ c • W.curry c 0 := fun c => (hd ⟨(W (c, 0), W (c, 1)), h₁ c⟩).symm
  refine ⟨(orbitMap EG).comp ⟨fun c => ⟨(W.curry c, γ c), hγ c⟩,
    (W.curry.continuous.prodMk γ.continuous).subtype_mk _⟩, fun b => ?_,
    ContinuousMap.ext fun c => ?_⟩
  · refine Eq.trans (congrArg (orbitMap EG) (Subtype.ext (Prod.ext ?_ ?_))) (hl b)
    · exact ContinuousMap.ext fun t => hb b t
    · have h : (l b).1.2 • W (b.1, 0) = γ b • W (b.1, 0) := by
        refine Eq.trans ?_ (hγ b)
        rw [hb b 0]
        exact (l b).2.symm.trans (hb b 1).symm
      exact inv_mul_eq_one.1 (hT.free ((γ b)⁻¹ * (l b).1.2) _ (by
        rw [mul_smul, h, inv_smul_smul]))
  · refine ext_circle fun t => Eq.trans ?_ (hp c t)
    exact loopOf_exp _ t

end TranslatePath

open TranslatePath in
/-- The map `EG ×_G G → LBG` that sends `[e, g]` to the loop of the chosen path from `e` to `g e` is
a **weak homotopy equivalence**. -/
theorem isWeakHomotopyEquiv_loop (hEG : IsUniversalFree G EG) (R : PathToTranslate EG) :
    R.loop.IsWeakHomotopyEquiv := by
  let s : C(EG.obj.V × G, TranslatePath EG) :=
    ⟨fun p => ⟨((R.path.comp ContinuousMap.prodSwap).curry p, p.2),
      (R.path_one p.1 p.2).trans (congrArg (p.2 • ·) (R.path_zero p.1 p.2).symm)⟩,
      ((R.path.comp ContinuousMap.prodSwap).curry.continuous.prodMk continuous_snd).subtype_mk _⟩
  let r : C((borelConstruction EG).obj (conjugation G),
      MulAction.orbitRel.Quotient G (TranslatePath EG)) :=
    ⟨Quot.lift (fun p : EG.obj.V × G => orbitMap EG (s p)) fun (p q : EG.obj.V × G) ⟨k, hk⟩ => by
      obtain rfl : (k • p.1, k * p.2 * k⁻¹) = q := hk
      refine (orbitMap_eq_iff _ _).2 ⟨k, Subtype.ext (Prod.ext (ContinuousMap.ext fun t => ?_) rfl)⟩
      exact (R.path_smul k t p.1 p.2).symm,
      continuous_quot_lift _ ((orbitMap EG).comp s).continuous⟩
  have h₁ : (ends EG).comp r = .id _ := ContinuousMap.ext fun x => Quot.inductionOn x fun p =>
    congrArg (fun e => borelBase EG (conjugation G) (e, p.2)) (R.path_zero p.1 p.2)
  have h₂ : (loops EG).comp r = R.loop := ContinuousMap.ext fun x => ext_circle fun t =>
    Quot.inductionOn x fun p => (loopOf_exp (s p) t).trans
      (loopsOfPaths_circleExp R.orbitPath R.orbitPath_one (Quot.mk _ p) t).symm
  rw [← h₂]
  refine isPiBijective_comp (isPiBijective_of_postcomp (isPiBijective_of_hasCubeLifts
    (hasCubeLifts_ends hEG)) ?_) (isPiBijective_of_hasCubeLifts (hasCubeLifts_loops hEG))
  rw [h₁]
  exact (Homeomorph.refl _).isWeakHomotopyEquiv

/-- **The standard equivalence in the transgression.**  The transgression to the conjugation action
is integration over the circle for the free loops of `BG`, carried along a weak homotopy equivalence
`EG ×_G G → LBG`, which identifies the cohomology groups.  It sends `[e, g]` to the image of a path
from `e` to `g e`. -/
theorem exists_weakEquivalence_transgression [LocallyCompactSpace G] (EG : TopGSpace G)
    (hEG : IsUniversalFree G EG) :
    ∃ f : C((borelConstruction EG).obj (conjugation G), C(Circle, Action.orbitSpace.obj EG.obj)),
      f.IsWeakHomotopyEquiv ∧ (∀ n, Function.Bijective (singularCohomologyB.map ℤ ℤ n f)) ∧
      (∀ (e : EG.obj.V) (g : G), ∃ γ : Path e ((EG.obj.ρ g).hom e), ∀ t : I,
        f (Quot.mk _ (e, g)) (Circle.exp (2 * Real.pi * t)) =
          Action.orbitProjection EG.obj (γ t)) ∧
      ∀ n, transgression EG hEG n = (singularCohomologyB.map ℤ ℤ n f).comp
        (freeLoopTransgression (Action.orbitSpace.obj EG.obj) n) := by
  obtain ⟨R⟩ := nonempty_pathToTranslate EG hEG
  have hR := isWeakHomotopyEquiv_loop hEG R
  exact ⟨R.loop, hR, ComplementaryLemmas.SingularTheory.bijective_map_of_isWeakHomotopyEquiv ℤ ℤ hR,
    fun e g => ⟨⟨⟨fun t => R.path (t, e, g), by fun_prop⟩, R.path_zero e g, R.path_one e g⟩,
      fun t => loopsOfPaths_circleExp _ _ _ t⟩, fun n => transgression_eq EG hEG n R⟩

end Supplements
