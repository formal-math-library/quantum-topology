/-
Discs across a flat set of codimension two.
-/
import Canon.Bridge.Proofs.TopManifold.LefschetzModTwo
import Canon.Lemmas.Covering.DeckLifts
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Discs across a flat set of codimension two

A subset `P` of a space is flat in a chart `j` with values in the product of a vector space with the
complex plane if it is given there by the zeros of the second coordinate.  A linear form on chains
of degree two modulo two which vanishes on boundaries and on chains that miss `P`, but not on all
chains in the chart whose boundary misses `P`, takes the value `1` on every disc across `P`.

## Main definitions

* `HandleCalculus.Gompf.turn`: a circle about the zeros of the second coordinate.
* `HandleCalculus.Gompf.IsLinkForm`: forms on the chains modulo boundaries and chains off `P`.

## Main results

* `HandleCalculus.Gompf.exists_potential_of_turn`: cocycles off the zeros which vanish on a circle.
* `HandleCalculus.Gompf.IsLinkForm.disc_eq_one`: the values on discs.
* `HandleCalculus.Gompf.IsLinkForm.disc_eq_one_of_common`: the values on the discs of two charts
  with a common point.
-/

open Finsupp Set Filter Topology
open Canon (SingularSimplex TwistedChains EdgeTwist chainBoundary twistedWithin simplexVertex
  ClosedSimplex coneSimplex pushTwisted)

noncomputable section

namespace HandleCalculus.Gompf

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

/-- The circle through a point about the zeros of the second coordinate. -/
def turn (p : E × ℂ) : SingularSimplex (E × ℂ) 1 where
  toFun t := (p.1, p.2 * Circle.exp (2 * Real.pi * t 1))
  continuous_toFun := continuous_const.prodMk (continuous_const.mul
    (continuous_subtype_val.comp (Circle.exp.continuous.comp
      (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)))))

/-- The cone with apex `0` on a singular simplex of a vector space. -/
def cone (σ : SingularSimplex E k) : SingularSimplex E (k + 1) :=
  coneSimplex convex_univ (Homeomorph.Set.univ E).symm 0 σ

/-- The first face of a cone is its base. -/
theorem face_zero_cone (σ : SingularSimplex E k) : (cone σ).face 0 = σ :=
  Canon.coneSimplex_face_zero _ _ _ _

/-- The other faces of a cone are the cones on the faces of the base. -/
theorem face_succ_cone (σ : SingularSimplex E (k + 1)) (i : Fin (k + 2)) :
    (cone σ).face i.succ = cone (σ.face i) :=
  Canon.coneSimplex_face_succ _ _ _ _ _

/-- The cone is as large as its base. -/
theorem norm_cone_le {σ : SingularSimplex E k} {r : ℝ} (h : ∀ t, ‖σ t‖ ≤ r)
    (t : ClosedSimplex (k + 1)) : ‖cone σ t‖ ≤ r := by
  have h1 : cone σ t = t 0 • (0 : E) + (1 - t 0) • σ (Canon.tailPoint t) :=
    Canon.coe_coneSimplex convex_univ (Homeomorph.Set.univ E).symm 0 σ t
  have h2 := stdSimplex.zero_le t 0
  have h3 := stdSimplex.le_one t 0
  have h4 := h (Canon.tailPoint t)
  rw [h1, smul_zero, zero_add, norm_smul, Real.norm_of_nonneg (by linarith)]
  nlinarith [norm_nonneg (σ (Canon.tailPoint t))]

/-- The segment between two points as a singular simplex. -/
def seg (x y : E) : SingularSimplex E 1 where
  toFun t := t 0 • x + t 1 • y
  continuous_toFun := (((continuous_apply 0).comp continuous_subtype_val).smul
    continuous_const).add (((continuous_apply 1).comp continuous_subtype_val).smul continuous_const)

/-- The segment begins at the first point. -/
theorem seg_vertex_zero (x y : E) : seg x y (simplexVertex 0) = x := by
  show (simplexVertex 0 : ClosedSimplex 1) 0 • x + (simplexVertex 0 : ClosedSimplex 1) 1 • y = x
  simp [simplexVertex]

/-- The segment ends at the second point. -/
theorem seg_vertex_one (x y : E) : seg x y (simplexVertex 1) = y := by
  show (simplexVertex 1 : ClosedSimplex 1) 0 • x + (simplexVertex 1 : ClosedSimplex 1) 1 • y = y
  simp [simplexVertex]

/-- The exponential map in the second coordinate. -/
def expSnd : C(E × ℂ, E × ℂ) :=
  ⟨fun p => (p.1, Complex.exp p.2), by fun_prop⟩

variable {f : SingularSimplex (E × ℂ) 1 → ZMod 2}
  (hf : ∀ σ : SingularSimplex (E × ℂ) 2, (∀ t, (σ t).2 ≠ 0) →
    f (σ.face 0) - f (σ.face 1) + f (σ.face 2) = 0)

include hf

/-- A cocycle off the zeros of the second coordinate pulled back by the exponential map is a
coboundary, and its value on a circle is a difference of the potential. -/
theorem exists_potential_expSnd : ∃ G : E × ℂ → ZMod 2,
    (∀ τ : SingularSimplex (E × ℂ) 1,
      f (expSnd.comp τ) = G (τ (simplexVertex 1)) - G (τ (simplexVertex 0))) ∧
    (∀ x, f (turn (expSnd x)) = G (x + (0, 2 * Real.pi * Complex.I)) - G x) ∧
    ∀ x y, G (x + (0, 2 * Real.pi * Complex.I)) - G x =
      G (y + (0, 2 * Real.pi * Complex.I)) - G y := by
  let G : E × ℂ → ZMod 2 := fun x => f (expSnd.comp (cone (ContinuousMap.const _ x)))
  have hG : ∀ τ : SingularSimplex (E × ℂ) 1, f (expSnd.comp τ) =
      G (τ (simplexVertex 1)) - G (τ (simplexVertex 0)) := by
    intro τ
    let ρ : SingularSimplex (E × ℂ) 2 := expSnd.comp (cone τ)
    have h2 := hf ρ fun t => Complex.exp_ne_zero _
    have h0 : ρ.face 0 = expSnd.comp τ := congrArg expSnd.comp (face_zero_cone τ)
    have h1 : ∀ i : Fin 2, ρ.face i.succ =
        expSnd.comp (cone (ContinuousMap.const _ (τ (simplexVertex (i.succAbove 0))))) :=
      fun i => by
        rw [← Canon.face_eq_const]
        exact congrArg expSnd.comp (face_succ_cone τ i)
    rw [h0, show (1 : Fin 3) = (0 : Fin 2).succ from rfl,
      show (2 : Fin 3) = (1 : Fin 2).succ from rfl, h1, h1] at h2
    change f (expSnd.comp τ) - G (τ (simplexVertex 1)) + G (τ (simplexVertex 0)) = 0 at h2
    linear_combination h2
  refine ⟨G, hG, fun x => ?_, fun x y => ?_⟩
  · have h1 : expSnd.comp (seg x (x + (0, 2 * Real.pi * Complex.I))) = turn (expSnd x) := by
      refine ContinuousMap.ext fun t => ?_
      have ht : t 0 = 1 - t 1 := by
        rw [← stdSimplex.add_eq_one t]; ring
      refine Prod.ext ?_ ?_
      · show t 0 • x.1 + t 1 • (x.1 + 0) = x.1
        rw [ht, add_zero, ← add_smul]; simp
      · show Complex.exp (t 0 • x.2 + t 1 • (x.2 + 2 * Real.pi * Complex.I)) =
          Complex.exp x.2 * Circle.exp (2 * Real.pi * t 1)
        rw [Circle.coe_exp, ← Complex.exp_add, ht]
        congr 1
        simp only [Complex.real_smul]
        push_cast
        ring
    rw [← h1, hG, seg_vertex_zero, seg_vertex_one]
  · let v : E × ℂ := (0, 2 * Real.pi * Complex.I)
    have h1 := hG (seg x y)
    have h2 := hG (seg (x + v) (y + v))
    rw [seg_vertex_zero, seg_vertex_one] at h1 h2
    have h3 : expSnd.comp (seg (x + v) (y + v)) = expSnd.comp (seg x y) := by
      refine ContinuousMap.ext fun t => ?_
      have h4 : seg (x + v) (y + v) t = seg x y t + v := by
        show t 0 • (x + v) + t 1 • (y + v) = t 0 • x + t 1 • y + v
        rw [smul_add, smul_add, add_add_add_comm, ← add_smul, stdSimplex.add_eq_one t, one_smul]
      rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, h4]
      exact Prod.ext (add_zero _) (Complex.exp_periodic _)
    rw [h3, h1] at h2
    linear_combination h2

/-- **Cocycles about a flat set.**  A cocycle modulo two off the zeros of the second coordinate
which vanishes on one circle about them is a coboundary. -/
theorem exists_potential_of_turn {p : E × ℂ} (hp : p.2 ≠ 0) (h : f (turn p) = 0) :
    ∃ b : E × ℂ → ZMod 2, ∀ σ : SingularSimplex (E × ℂ) 1, (∀ t, (σ t).2 ≠ 0) →
      f σ = b (σ (simplexVertex 1)) - b (σ (simplexVertex 0)) := by
  obtain ⟨G, hG, hturn, hconst⟩ := exists_potential_expSnd hf
  let v : E × ℂ := (0, 2 * Real.pi * Complex.I)
  have hper : ∀ x, G (x + v) = G x := by
    intro x
    rw [← sub_eq_zero, hconst x (p.1, Complex.log p.2), ← hturn,
      show expSnd (p.1, Complex.log p.2) = p from Prod.ext rfl (Complex.exp_log hp), h]
  have hint : ∀ (n : ℤ) x, G (x + n • v) = G x := by
    intro n
    induction n using Int.induction_on with
    | zero => intro x; rw [zero_smul, add_zero]
    | succ n ih => intro x; rw [add_smul, one_smul, ← add_assoc, hper, ih]
    | pred n ih => intro x; rw [← hper, sub_smul, one_smul, ← ih x]; congr 1; abel
  refine ⟨fun y => G (y.1, Complex.log y.2), fun σ hσ => ?_⟩
  obtain ⟨τ, hτ, hτ'⟩ := Complex.isCoveringMap_exp.exists_lift_simplex
    ⟨fun t => (⟨(σ t).2, hσ t⟩ : {z : ℂ // z ≠ 0}), by fun_prop⟩ (simplexVertex 0)
    (e := Complex.log (σ (simplexVertex 0)).2) (Subtype.ext (Complex.exp_log (hσ _)))
  let τ' : SingularSimplex (E × ℂ) 1 := ⟨fun t => ((σ t).1, τ t), by fun_prop⟩
  have h1 : expSnd.comp τ' = σ := ContinuousMap.ext fun t =>
    Prod.ext rfl (congrArg Subtype.val (hτ' t))
  have h2 : ∀ t, G (τ' t) = G ((σ t).1, Complex.log (σ t).2) := by
    intro t
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
      ((congrArg Subtype.val (hτ' t)).trans (Complex.exp_log (hσ t)).symm)
    rw [← hint n ((σ t).1, Complex.log (σ t).2)]
    congr 1
    refine Prod.ext ?_ ?_
    · simp [τ', v]
    · show τ t = _ + n • (2 * Real.pi * Complex.I)
      rw [hn, zsmul_eq_mul]
  rw [← h1, hG, h2, h2, h1]

omit hf

/-- The cone contraction of the chains of a vector space. -/
def coneChain (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    TwistedChains E (ZMod 2) k →ₗ[ZMod 2] TwistedChains E (ZMod 2) (k + 1) :=
  lmapDomain _ _ cone

/-- The boundary of a singular simplex. -/
theorem chainBoundary_single {X R : Type} [TopologicalSpace X] [CommRing R] (k : ℕ)
    (σ : SingularSimplex X (k + 1)) (u : R) : chainBoundary X R k (single σ u) =
      ∑ i : Fin (k + 2), single (σ.face i) ((-1 : R) ^ (i : ℕ) * u) := by
  simp only [chainBoundary, EdgeTwist.boundary, linearCombination_single, Canon.trivial_height,
    Units.val_one, mul_one, Finset.smul_sum, smul_single, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]

/-- The contraction joins the identity to zero. -/
theorem chainBoundary_coneChain (c : TwistedChains E (ZMod 2) (k + 1)) :
    chainBoundary E (ZMod 2) (k + 1) (coneChain E (k + 1) c) =
      c - coneChain E k (chainBoundary E (ZMod 2) k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | single σ u =>
    have h : ∀ (m : ℕ) (ρ : SingularSimplex E m) (a : ZMod 2),
        coneChain E m (single ρ a) = single (cone ρ) a := fun m ρ a => mapDomain_single
    rw [h, chainBoundary_single, Fin.sum_univ_succ, face_zero_cone, chainBoundary_single, map_sum,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun i _ => ?_)
    rw [face_succ_cone, h, Fin.val_succ, pow_succ, mul_neg_one, neg_mul, single_neg]

variable {X : Type} [TopologicalSpace X] {P : Set X}

/-- A linear form on the chains of degree two modulo two which vanishes on boundaries and on the
chains that miss `P`. -/
structure IsLinkForm (P : Set X) (u : TwistedChains X (ZMod 2) 2 →ₗ[ZMod 2] ZMod 2) : Prop where
  boundary_eq_zero : ∀ w, u (chainBoundary X (ZMod 2) 2 w) = 0
  eq_zero_of_mem : ∀ c ∈ twistedWithin (ZMod 2) Pᶜ 2, u c = 0

/-- The disc in a chart on the circle through a point. -/
def disc (j : C(E × ℂ, X)) (p : E × ℂ) : SingularSimplex X 2 :=
  j.comp (cone (turn p))

omit [NormedSpace ℝ E] in
/-- The circle is closed. -/
theorem turn_vertex (p : E × ℂ) (i : Fin 2) : turn p (simplexVertex i) = p := by
  refine Prod.ext rfl ?_
  show p.2 * Circle.exp (2 * Real.pi * (simplexVertex i : ClosedSimplex 1) 1) = p.2
  fin_cases i <;> simp [simplexVertex]

/-- Two faces of a disc agree. -/
theorem face_succ_disc (j : C(E × ℂ, X)) (p : E × ℂ) (i : Fin 2) :
    (disc j p).face i.succ = j.comp (cone (ContinuousMap.const _ p)) := by
  refine (congrArg j.comp (face_succ_cone _ i)).trans ?_
  rw [Canon.face_eq_const, turn_vertex]

/-- The boundary of a disc is the circle. -/
theorem chainBoundary_disc (j : C(E × ℂ, X)) (p : E × ℂ) :
    chainBoundary X (ZMod 2) 1 (single (disc j p) 1) = single (j.comp (turn p)) 1 := by
  have h0 : (disc j p).face 0 = j.comp (turn p) := congrArg j.comp (face_zero_cone _)
  rw [chainBoundary_single, Fin.sum_univ_succ, Fin.sum_univ_two, h0, face_succ_disc, face_succ_disc]
  simp [← single_add, CharTwo.add_self_eq_zero]

/-- The boundary of a disc misses the flat set. -/
theorem chainBoundary_disc_mem {j : C(E × ℂ, X)} (hP : ∀ p, j p ∈ P ↔ p.2 = 0) {p : E × ℂ}
    (hp : p.2 ≠ 0) :
    chainBoundary X (ZMod 2) 1 (single (disc j p) 1) ∈ twistedWithin (ZMod 2) Pᶜ 1 := by
  rw [chainBoundary_disc]
  refine single_mem_supported _ _ ?_
  rintro _ ⟨t, rfl⟩ h
  exact mul_ne_zero hp (Circle.coe_ne_zero _) ((hP _).1 h)

namespace IsLinkForm

variable {u : TwistedChains X (ZMod 2) 2 →ₗ[ZMod 2] ZMod 2} (hu : IsLinkForm P u)
  {j : C(E × ℂ, X)} (hP : ∀ p, j p ∈ P ↔ p.2 = 0)

include hu

/-- The value of a form on a chain in a chart is that on the cone on the boundary. -/
theorem apply_pushTwisted (x : TwistedChains (E × ℂ) (ZMod 2) 2) :
    u (pushTwisted (ZMod 2) j 2 x) =
      u (pushTwisted (ZMod 2) j 2 (coneChain _ 1 (chainBoundary _ (ZMod 2) 1 x))) := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ← chainBoundary_coneChain,
    Canon.chainBoundary_pushTwisted, hu.boundary_eq_zero]

include hP

/-- The values of a form on the cones on the paths off the flat set form a cocycle. -/
theorem disc_isCocycle (σ : SingularSimplex (E × ℂ) 2) (hσ : ∀ t, (σ t).2 ≠ 0) :
    u (single (j.comp (cone (σ.face 0))) 1) - u (single (j.comp (cone (σ.face 1))) 1) +
      u (single (j.comp (cone (σ.face 2))) 1) = 0 := by
  have h1 := hu.apply_pushTwisted (j := j) (single σ 1)
  have h2 : ∀ ρ (a : ZMod 2), pushTwisted (ZMod 2) j 2 (coneChain _ 1 (single ρ a)) =
      a • single (j.comp (cone ρ)) 1 := fun ρ a => by
    rw [coneChain, lmapDomain_apply, mapDomain_single, Canon.pushTwisted_single, smul_single_one]
  rw [Canon.pushTwisted_single, hu.eq_zero_of_mem _ (single_mem_supported _ _ ?_),
    chainBoundary_single, Fin.sum_univ_three] at h1
  · simp only [map_add, h2, map_smul] at h1
    simpa [sub_eq_add_neg] using h1.symm
  · rintro _ ⟨t, rfl⟩ h
    exact hσ t ((hP _).1 h)

/-- **The values on discs.**  A form which does not vanish on some chain in a chart whose boundary
misses the flat set has the value `1` on each disc of the chart. -/
theorem disc_eq_one (hj : IsEmbedding j) {x : TwistedChains X (ZMod 2) 2}
    (hx : x ∈ twistedWithin (ZMod 2) (range j) 2)
    (hdx : chainBoundary X (ZMod 2) 1 x ∈ twistedWithin (ZMod 2) Pᶜ 1) (h : u x ≠ 0) {p : E × ℂ}
    (hp : p.2 ≠ 0) : u (single (disc j p) 1) = 1 := by
  refine Fin.eq_one_of_ne_zero _ fun h0 => h ?_
  obtain ⟨b, hb⟩ := exists_potential_of_turn (f := fun σ => u (single (j.comp (cone σ)) 1))
    (hu.disc_isCocycle hP) hp h0
  obtain ⟨x, rfl⟩ := Canon.exists_pushTwisted_eq_of_range hj hx
  rw [hu.apply_pushTwisted]
  set y := chainBoundary _ (ZMod 2) 1 x with hy
  have hinj : Function.Injective fun σ : SingularSimplex (E × ℂ) 1 =>
      (j.comp σ : SingularSimplex X 1) := fun σ τ h => ContinuousMap.ext fun t =>
    hj.injective (DFunLike.congr_fun h t)
  have hyP : ∀ σ ∈ y.support, ∀ t, (σ t).2 ≠ 0 := fun σ hσ t h0 => by
    rw [← Canon.chainBoundary_pushTwisted] at hdx
    have h1 : (j.comp σ : SingularSimplex X 1) ∈ (pushTwisted (ZMod 2) j 1 y).support := by
      classical
      rw [pushTwisted, lmapDomain_apply, mapDomain_support_of_injective hinj]
      exact Finset.mem_image_of_mem _ hσ
    exact hdx h1 ⟨t, rfl⟩ ((hP _).2 h0)
  have h1 : linearCombination (ZMod 2)
      (fun ρ : SingularSimplex (E × ℂ) 0 => b (ρ (simplexVertex 0)))
      (chainBoundary _ (ZMod 2) 0 y) = 0 := by
    rw [hy, EdgeTwist.boundary_boundary, map_zero]
  rw [← h1, ← sum_single y, Finsupp.sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [coneChain, lmapDomain_apply, mapDomain_single, Canon.pushTwisted_single, chainBoundary_single,
    Fin.sum_univ_two, ← smul_single_one _ (y σ), map_smul, hb σ (hyP σ hσ)]
  simp only [map_add, linearCombination_single]
  simp only [Canon.face_eq_const, ContinuousMap.const_apply]
  simp [mul_add, sub_eq_add_neg]

/-- **The discs of two charts with a common point.**  If a form has the value `1` on a disc of one
of them then it has this value on every disc of the other. -/
theorem disc_eq_one_of_common {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {j' : C(E' × ℂ, X)} (hP' : ∀ p, j' p ∈ P ↔ p.2 = 0) (hj : IsOpenEmbedding j)
    (hj' : IsEmbedding j') {q : E × ℂ} {q' : E' × ℂ} (hq : j q = j' q') (hq0 : q.2 = 0)
    {p' : E' × ℂ} (hp' : p'.2 ≠ 0) (h : u (single (disc j' p') 1) = 1) {p : E × ℂ}
    (hp : p.2 ≠ 0) : u (single (disc j p) 1) = 1 := by
  have hq0' : q'.2 = 0 := (hP' q').1 (hq ▸ (hP q).2 hq0)
  let a : E' × ℂ ≃ₜ E' × ℂ := Homeomorph.addRight q'
  let i : C(E' × ℂ, X) := j'.comp a
  have hi : ∀ p, i p ∈ P ↔ p.2 = 0 := fun p => by
    rw [show i p ∈ P ↔ (p + q').2 = 0 from hP' _, Prod.snd_add, hq0', add_zero]
  have hi0 : i 0 = j q := by
    rw [hq]
    exact congrArg j' (zero_add q')
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.1 (i.continuous.continuousAt.preimage_mem_nhds
    (hi0 ▸ hj.isOpen_range.mem_nhds ⟨q, rfl⟩ : range j ∈ 𝓝 (i 0)))
  have hr2 : ((0, ((r / 2 : ℝ) : ℂ)) : E' × ℂ).2 ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  refine hu.disc_eq_one hP hj.isEmbedding (x := single (disc i (0, ((r / 2 : ℝ) : ℂ))) 1)
    (single_mem_supported _ _ ?_) (chainBoundary_disc_mem hi hr2) (ne_of_eq_of_ne
      (hu.disc_eq_one hi (hj'.comp a.isEmbedding) (x := single (disc j' p') 1)
        (single_mem_supported _ _ ?_) (chainBoundary_disc_mem hP' hp')
        (ne_of_eq_of_ne h one_ne_zero) hr2) one_ne_zero) hp
  · rintro _ ⟨t, rfl⟩
    refine hr' (mem_ball_zero_iff.2 ((norm_cone_le (r := r / 2) (fun s => ?_) t).trans_lt
      (half_lt_self hr)))
    refine max_le (norm_zero.trans_le (by positivity)) ?_
    show ‖((r / 2 : ℝ) : ℂ) * Circle.exp (2 * Real.pi * s 1)‖ ≤ r / 2
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  · rintro _ ⟨t, rfl⟩
    exact ⟨a.symm (cone (turn p') t), congrArg j' (a.apply_symm_apply _)⟩

end IsLinkForm

end HandleCalculus.Gompf
