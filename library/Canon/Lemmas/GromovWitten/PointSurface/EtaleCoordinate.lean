/-
Étale coordinates of a curve are coordinates of the surface of its points.
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Sections
import Canon.Lemmas.GromovWitten.FixedMaps.LineAction
import Canon.Lemmas.GromovWitten.PointSurface.AffineComponent
import Canon.Lemmas.GromovWitten.PointSurface.Interpolation
import Canon.Lemmas.GromovWitten.PointSurface.RegularFunctions
import Canon.Lemmas.StatementNotions.ChernForm.RegularFunctions
import Canon.Lemmas.StableMappingClass.Moduli.Covers.ChartOrder
import Mathlib.RingTheory.RingHom.Etale

/-!
# Étale coordinates and the surface of the points

A regular function `T` on an affine part `V` of a curve is an étale coordinate if the functions on
`V` are étale over the polynomials in `T`.  The points of `V` are then no nodes, and `T` is a local
coordinate of the surface of the points at each of them.

## Main results

* `GromovWitten.IsPointSurface.deriv_evalOrZero_ne_zero`: the derivative of `T` is not zero.
* `GromovWitten.IsPointSurface.notMem_branches_of_etale`: the points are no nodes.
-/

open CategoryTheory AlgebraicGeometry Set Filter StableMappingClass.Moduli
open AlgebraicGeometry.Scheme.ValuedPoints (evalOrZero)
open FurtherNotions.StableMap (HasAxesChart)
open StatementNotions (evalOrZero_of_mem)
open StatementNotions.SchemePoints
open scoped Manifold Topology

namespace GromovWitten

/-- A derivation of a ring that is unramified over another one is zero if it is zero on the other
ring. -/
theorem eq_zero_of_formallyUnramified {R S K : Type*} [CommRing R] [CommRing S] [CommRing K]
    {φ : R →+* S} (hφ : φ.FormallyUnramified) (e : S →+* K) {D : S →+ K}
    (hD : ∀ a b, D (a * b) = e a * D b + e b * D a) (h : ∀ r, D (φ r) = 0) (s : S) : D s = 0 := by
  let := φ.toAlgebra
  let := e.toAlgebra
  let := (e.comp φ).toAlgebra
  have : IsScalarTower R S K := .of_algebraMap_eq' rfl
  have : Algebra.FormallyUnramified R S := hφ
  let D' : Derivation R S K := .mk' { D with
    map_smul' r s := by
      change D (φ r * s) = e (φ r) * D s
      rw [hD, h, mul_zero, add_zero] } hD
  have h' : D' = 0 := (KaehlerDifferential.linearMapEquivDerivation R S).symm.injective
    (Subsingleton.elim _ _)
  exact DFunLike.congr_fun h' s

variable {n : ℕ} {N : NodalCurve n} {X : Over (Spec (CommRingCat.of ℂ))}
  {q : N.carrier → analyticPoints X} {V : X.left.Opens}

/-- A derivation over the constants that is zero on an étale coordinate is zero. -/
theorem eq_zero_of_etale {T : Γ(X.left, V)}
    (hT : (Polynomial.eval₂RingHom (Scheme.Modules.baseToSections X.hom V).hom T).Etale)
    (e : Γ(X.left, V) →+* ℂ) {D : Γ(X.left, V) →+ ℂ} (hD : ∀ a b, D (a * b) = e a * D b + e b * D a)
    (hc : ∀ c, D (constHom V c) = 0) (h : D T = 0) (s : Γ(X.left, V)) : D s = 0 := by
  refine eq_zero_of_formallyUnramified hT.formallyUnramified e hD (fun p => ?_) s
  induction p using Polynomial.induction_on' with
  | add p p' hp hp' => rw [map_add, map_add, hp, hp', add_zero]
  | monomial k c =>
    have hk (k : ℕ) : D (T ^ k) = 0 := by
      induction k with
      | zero => simpa using hc 1
      | succ k hk => rw [pow_succ, hD, hk, h, mul_zero, mul_zero, add_zero]
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, hD, hk]
    exact (congrArg₂ (· + ·) (mul_zero _) (congrArg _ (hc c))).trans (by rw [mul_zero, add_zero])

namespace IsPointSurface

/-- The derivative of the regular functions at a point of the surface. -/
theorem exists_hasDerivAt [IsProper X.hom] (hX : ∀ x, HasAxesChart X.hom x)
    (h : IsPointSurface N q) {x : N.carrier} (hx : q x ∈ pointsIn V) :
    ∃ D : Γ(X.left, V) →+ ℂ,
      (∀ s, HasDerivAt ((evalOrZero s ∘ q) ∘ (chartAt ℂ x).symm) (D s) (chartAt ℂ x x)) ∧
      (∀ s t, D (s * t) = evalHom (q x) hx s * D t + evalHom (q x) hx t * D s) ∧
      ∀ c, D (constHom V c) = 0 := by
  have hV : ∀ᶠ z in 𝓝 (chartAt ℂ x x), q ((chartAt ℂ x).symm z) ∈ pointsIn V :=
    ((chartAt ℂ x).tendsto_symm (mem_chart_source ℂ x)).eventually
      ((h.isOpen_preimage_and_finite hX V).1.mem_nhds hx)
  have hd (s : Γ(X.left, V)) :
      HasDerivAt ((evalOrZero s ∘ q) ∘ (chartAt ℂ x).symm)
        (deriv ((evalOrZero s ∘ q) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)) (chartAt ℂ x x) := by
    obtain ⟨F, -, hF⟩ := h.exists_function s
    have h1 : DifferentiableAt ℂ (F ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
      RiemannSurface.differentiableAt_comp_symm (hF x hx).1 ⟨_, chart_mem_atlas ℂ x⟩
        (mem_chart_source ℂ x)
    exact (h1.congr_of_eventuallyEq (hV.mono fun z hz => (hF _ hz).2.symm)).hasDerivAt
  have hv (s : Γ(X.left, V)) {z : ℂ} (hz : q ((chartAt ℂ x).symm z) ∈ pointsIn V) :
      ((evalOrZero s ∘ q) ∘ (chartAt ℂ x).symm) z = evalHom _ hz s := evalOrZero_of_mem s hz
  have he (s : Γ(X.left, V)) :
      ((evalOrZero s ∘ q) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) = evalHom _ hx s :=
    (congrArg (evalOrZero s ∘ q) ((chartAt ℂ x).left_inv (mem_chart_source ℂ x))).trans
      (evalOrZero_of_mem s hx)
  refine ⟨{ toFun s := deriv ((evalOrZero s ∘ q) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x)
            map_zero' := ?_
            map_add' s t := ?_ }, hd, fun s t => ?_, fun c => ?_⟩
  · refine (EventuallyEq.deriv_eq (f := fun _ => 0) (hV.mono fun z hz => ?_)).trans
      (deriv_const _ _)
    rw [hv _ hz, map_zero]
  · refine (((hd s).add (hd t)).congr_of_eventuallyEq (hV.mono fun z hz => ?_)).deriv
    rw [Pi.add_apply, hv _ hz, hv _ hz, hv _ hz, map_add]
  · refine (((hd s).mul (hd t)).congr_of_eventuallyEq (hV.mono fun z hz => ?_)).deriv.trans ?_
    · rw [Pi.mul_apply, hv _ hz, hv _ hz, hv _ hz, map_mul]
    · rw [he, he, add_comm, mul_comm (deriv _ _)]
      rfl
  · refine (EventuallyEq.deriv_eq (f := fun _ => c) (hV.mono fun z hz => ?_)).trans
      (deriv_const _ _)
    rw [hv _ hz]
    exact DFunLike.congr_fun (evalHom_comp_constHom _ hz) c

/-- A regular function with a simple zero at a point of the surface and double zeros at the other
branches of the nodes. -/
theorem exists_order_eq_one (h : IsPointSurface N q) (hV : IsAffineOpen V) {x : N.carrier}
    (hx : q x ∈ pointsIn V) : ∃ (F : N.carrier → ℂ) (s : Γ(X.left, V)),
      (∀ y, q y ∈ pointsIn V → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F y ∧ F y = evalOrZero s (q y)) ∧
      RiemannSurface.order F x = 1 ∧
      ∀ y ∈ N.branchSet, q y ∈ pointsIn V → y ≠ x → 2 ≤ RiemannSurface.order F y := by
  obtain ⟨p, hp, hpV⟩ := h.exists_notMem_pointsIn hV x
  have hne {y} (hy : q y ∈ pointsIn V) : y ≠ p := by
    rintro rfl
    exact hpV hy
  let T := {y ∈ N.branchSet | q y ∈ pointsIn V ∧ y ≠ x}
  have hT : T.Finite := (N.finite_specialSet.subset subset_union_left).subset fun y hy => hy.1
  obtain ⟨F, h1, h2, h3, -, h4, h5⟩ := exists_meromorphicOn_order_eq_of_pole hT
    (fun h => h.2.2 rfl) hp (hne hx).symm (fun h => hpV h.2.1) 1 2
  have hd (y) (hy : q y ∈ pointsIn V) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F y := h4 y <| by
    rcases eq_or_ne y x with rfl | hyx
    · exact h2.ge.trans' (by decide)
    · exact h5 y (hne hy) hyx
  have h0 (y) (hy : q y ∈ pointsIn V) (hb : y ∈ N.branchSet) : F y = 0 := by
    refine apply_eq_zero_of_order_pos (hd y hy) ?_
    rcases eq_or_ne y x with rfl | hyx
    · exact h2.ge.trans_lt' (by decide)
    · exact (h3 y ⟨hb, hy, hyx⟩).trans_lt' (by decide)
  obtain ⟨s, hs⟩ := h.exists_section h1 hd fun y z hy hyz => by
    obtain rfl | hn := h.apply_eq_iff.1 hyz
    · rfl
    · obtain ⟨hb, hb'⟩ := mem_branchSet_of_mem_nodePairs hn
      exact (h0 y hy hb).trans (h0 z (hyz ▸ hy) hb').symm
  exact ⟨F, s, fun y hy => ⟨hd y hy, hs y hy⟩, h2, fun y hb hy hyx => h3 y ⟨hb, hy, hyx⟩⟩

/-- The functions with simple and double zeros have the derivatives that belong to them. -/
theorem exists_deriv_ne_zero [IsProper X.hom] (hX : ∀ x, HasAxesChart X.hom x)
    (h : IsPointSurface N q) (hV : IsAffineOpen V) {x : N.carrier} (hx : q x ∈ pointsIn V) :
    ∃ s : Γ(X.left, V),
      deriv ((evalOrZero s ∘ q) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 ∧
      ∀ y ∈ N.branchSet, q y ∈ pointsIn V → y ≠ x →
        deriv ((evalOrZero s ∘ q) ∘ (chartAt ℂ y).symm) (chartAt ℂ y y) = 0 := by
  obtain ⟨F, s, h1, h2, h3⟩ := h.exists_order_eq_one hV hx
  have hV' := (h.isOpen_preimage_and_finite hX V).1
  have ha {y} (hy : q y ∈ pointsIn V) :
      AnalyticAt ℂ (F ∘ (chartAt ℂ y).symm) (chartAt ℂ y y) :=
    analyticAt_chart (mem_chart_source ℂ y)
      (eventually_of_mem (hV'.mem_nhds hy) fun z hz => (h1 z hz).1)
  have hd {y} (hy : q y ∈ pointsIn V) :
      deriv ((evalOrZero s ∘ q) ∘ (chartAt ℂ y).symm) (chartAt ℂ y y) =
        deriv (F ∘ (chartAt ℂ y).symm) (chartAt ℂ y y) :=
    EventuallyEq.deriv_eq ((((chartAt ℂ y).tendsto_symm (mem_chart_source ℂ y)).eventually
      (hV'.mem_nhds hy)).mono fun z hz => (h1 _ hz).2.symm)
  have h0 {y} (hy : q y ∈ pointsIn V) (h : 0 < RiemannSurface.order F y) :
      (fun z => F z - F y) = F := by
    simp [apply_eq_zero_of_order_pos (h1 y hy).1 h]
  refine ⟨s, ?_, fun y hb hy hyx => ?_⟩
  · rw [hd hx]
    refine deriv_comp_symm_ne_zero (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source ℂ x)
      (ha hx) ?_
    rw [h0 hx (h2.ge.trans_lt' (by decide)), h2]
    rfl
  · rw [hd hy]
    by_contra hne
    have h4 := order_sub_eq_one (mem_chart_source ℂ y) (ha hy) hne
    rw [h0 hy ((h3 y hb hy hyx).trans_lt' (by decide))] at h4
    exact absurd (h4 ▸ h3 y hb hy hyx) (by decide)

/-- **An étale coordinate has a derivative that is not zero** at every point of the surface. -/
theorem deriv_evalOrZero_ne_zero [IsProper X.hom] (hX : ∀ x, HasAxesChart X.hom x)
    (h : IsPointSurface N q) (hV : IsAffineOpen V) {T : Γ(X.left, V)}
    (hT : (Polynomial.eval₂RingHom (Scheme.Modules.baseToSections X.hom V).hom T).Etale)
    {x : N.carrier} (hx : q x ∈ pointsIn V) :
    deriv ((evalOrZero T ∘ q) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 := fun h0 => by
  obtain ⟨D, h1, h2, h3⟩ := h.exists_hasDerivAt hX hx
  obtain ⟨s, hs, -⟩ := h.exists_deriv_ne_zero hX hV hx
  exact hs ((h1 s).deriv.trans (eq_zero_of_etale hT _ h2 h3 ((h1 T).deriv.symm.trans h0) s))

/-- **The nodes have no étale coordinate.** -/
theorem notMem_branches_of_etale [IsProper X.hom] (hX : ∀ x, HasAxesChart X.hom x)
    (h : IsPointSurface N q) (hV : IsAffineOpen V) {T : Γ(X.left, V)}
    (hT : (Polynomial.eval₂RingHom (Scheme.Modules.baseToSections X.hom V).hom T).Etale)
    {x : N.carrier} (hx : q x ∈ pointsIn V) : x ∉ RiemannSurface.branches N.node := by
  suffices key : ∀ k, q (N.node k).1 ∉ pointsIn V by
    have hk (k) : q (N.node k).1 = q (N.node k).2 := h.apply_eq_iff.2 (.inr ⟨k, rfl⟩)
    rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
    exacts [key k hx, key k (hk k ▸ hx)]
  intro k hx
  set x := (N.node k).1
  set y := (N.node k).2
  have hyx : q y = q x := (h.apply_eq_iff.2 (.inr ⟨k, rfl⟩)).symm
  have hy : q y ∈ pointsIn V := hyx ▸ hx
  have he (s : Γ(X.left, V)) : evalHom (q y) hy s = evalHom (q x) hx s := by
    rw [← evalOrZero_of_mem, ← evalOrZero_of_mem, hyx]
  obtain ⟨D, h1, h2, h3⟩ := h.exists_hasDerivAt hX hx
  obtain ⟨D', h1', h2', h3'⟩ := h.exists_hasDerivAt hX hy
  obtain ⟨s, hs, hs'⟩ := h.exists_deriv_ne_zero hX hV hx
  have h4 := eq_zero_of_etale hT (evalHom (q x) hx) (D := (AddMonoidHom.mulLeft (D' T)).comp D -
    (AddMonoidHom.mulLeft (D T)).comp D') (fun a b => ?_) (fun c => ?_) ?_ s
  · have h5 : D' s = 0 := (h1' s).deriv.symm.trans
      (hs' y ⟨(k, true), rfl⟩ hy (N.node_fst_ne_snd k).symm)
    have h6 : D' T * D s - D T * D' s = 0 := h4
    rw [h5, mul_zero, sub_zero, mul_eq_zero] at h6
    exact h6.elim (fun h6 => h.deriv_evalOrZero_ne_zero hX hV hT hy ((h1' T).deriv.trans h6))
      fun h6 => hs ((h1 s).deriv.trans h6)
  · change D' T * D (a * b) - D T * D' (a * b) = _ * (D' T * D b - D T * D' b) +
      _ * (D' T * D a - D T * D' a)
    rw [h2, h2', he, he]
    ring
  · change D' T * D _ - D T * D' _ = 0
    rw [h3, h3', mul_zero, mul_zero, sub_zero]
  · change D' T * D T - D T * D' T = 0
    ring

end IsPointSurface

end GromovWitten
