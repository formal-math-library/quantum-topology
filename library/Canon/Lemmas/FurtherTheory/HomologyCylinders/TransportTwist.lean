/-
Changing a path transport inside disjoint closed sets.
-/
import Canon.Lemmas.Covering.Transport
import Canon.Lemmas.Covering.TransportPotential
import Canon.Lemmas.StatementNotions.NullType.Twist
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Subgroup.Center

/-!
# Twisting a path transport inside disjoint sets

Let `Φ` be a circle-valued function which is `1` off a closed set `K`, and let the path transport
`τ` have a potential near `K`.  Then `τ` can be changed inside `K` so that it takes up the element
`a` whenever `Φ` winds once.  Off `K` nothing changes, and in the abelianization the transport of a
path is multiplied by the power of `a` whose exponent is the winding of `Φ` along the path.

## Main results

* `PathTransport.winding`: the winding of a circle-valued function along the paths.
* `PathTransport.exists_twist`: the change inside one closed set.
* `PathTransport.exists_twists`: the change inside finitely many disjoint closed sets.
-/

open Set FundamentalGroup StatementNotions.NullType
open scoped IsMulCommutative

noncomputable section

namespace PathTransport

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]

/-- The winding of a circle-valued function along the paths of a space. -/
def winding (Φ : C(X, Circle)) : PathTransport X (Multiplicative ℤ) where
  toFun p := exists_circleTransport.choose.toFun (p.map Φ.continuous)
  map_trans p q := by rw [Path.map_trans, PathTransport.map_trans]
  map_homotopic h := PathTransport.map_homotopic _ (h.map Φ)

/-- The winding along a loop is the degree. -/
theorem winding_circleLoop (Φ : C(X, Circle)) (ℓ : C(Circle, X)) :
    (winding Φ).toFun (circleLoop ℓ) = Multiplicative.ofAdd (Circle.degree (Φ.comp ℓ)) :=
  (toFun_congr _ _ _ fun _ => rfl).trans (exists_circleTransport.choose_spec (Φ.comp ℓ))

/-- A function does not wind along a path on which it is `1`. -/
theorem winding_eq_one (Φ : C(X, Circle)) {x y : X} (p : Path x y) (h : ∀ t, Φ (p t) = 1) :
    (winding Φ).toFun p = 1 :=
  (toFun_congr exists_circleTransport.choose _ (Path.refl 1) h).trans (map_refl _ _)

/-- The winding depends only on the values of the function along the path. -/
theorem winding_congr {Y : Type*} [TopologicalSpace Y] (Φ : C(X, Circle)) (Φ' : C(Y, Circle))
    {x y : X} {x' y' : Y} (p : Path x y) (p' : Path x' y') (h : ∀ t, Φ (p t) = Φ' (p' t)) :
    (winding Φ).toFun p = (winding Φ').toFun p' :=
  toFun_congr exists_circleTransport.choose (p.map Φ.continuous) (p'.map Φ'.continuous) h

/-- The winding along a path between two points at which the function is `1`, from a lift. -/
theorem winding_of_lift (Φ : C(X, Circle)) {x y : X} (p : Path x y) {c : unitInterval → ℝ}
    (hc : Continuous c) (h : ∀ t, Φ (p t) = Circle.exp (2 * Real.pi * c t)) {m n : ℤ}
    (h0 : c 0 = m) (h1 : c 1 = n) :
    (winding Φ).toFun p = Multiplicative.ofAdd (n - m) := by
  let q : Path (m : ℝ) n := ⟨⟨c, hc⟩, h0, h1⟩
  let q' : Path (m : ℝ) n := ⟨⟨fun t => m + (n - m) * t, by fun_prop⟩, by simp, by simp⟩
  let e : C(ℝ, Circle) := ⟨fun t => Circle.exp (2 * Real.pi * t), by fun_prop⟩
  have h2 := exists_circleTransport.choose_spec ⟨fun z : Circle => z ^ (n - m), continuous_zpow _⟩
  rw [Circle.degree_zpow] at h2
  refine (toFun_congr _ (p.map Φ.continuous) (q.map e.continuous) h).trans
    ((map_homotopic _ ((SimplyConnectedSpace.paths_homotopic q q').map e)).trans
      ((toFun_congr _ _ _ fun t => ?_).trans h2))
  show Circle.exp (2 * Real.pi * (m + (n - m) * t)) = Circle.exp (2 * Real.pi * t) ^ (n - m)
  rw [← Circle.exp_intCast_mul, mul_add, Circle.exp_add, mul_comm (2 * Real.pi) (m : ℝ),
    Circle.exp_int_mul_two_pi, one_mul]
  congr 1
  push_cast
  ring

/-- **Twisting a path transport inside a closed set** near which it has a potential. -/
theorem exists_twist {K W : Set X} (hK : IsClosed K) (hW : IsOpen W) (hKW : K ⊆ W)
    (τ : PathTransport X G) {u : X → G} (hu : τ.IsPotentialOn W u) (Φ : C(X, Circle))
    (hΦ : ∀ x ∉ K, Φ x = 1) (a : G) :
    ∃ ρ : PathTransport X G,
      (∀ {x y : X} (p : Path x y), (∀ t, p t ∉ K) → ρ.toFun p = τ.toFun p) ∧
      (∀ {x y : X} (p : Path x y), (∀ t, p t ∈ W) →
        ρ.toFun p = (u x)⁻¹ * a ^ ((winding Φ).toFun p).toAdd * u y) ∧
      ∀ {x y : X} (p : Path x y), Abelianization.of (ρ.toFun p) = Abelianization.of (τ.toFun p) *
        Abelianization.of a ^ ((winding Φ).toFun p).toAdd := by
  let σ : PathTransport W G :=
    { toFun := fun {x y} p => (u x)⁻¹ *
        a ^ ((winding Φ).toFun (p.map continuous_subtype_val)).toAdd * u y
      map_trans := fun p q => by
        rw [Path.map_trans, map_trans, toAdd_mul, zpow_add]
        group
      map_homotopic := fun h => by rw [map_homotopic _ (h.map ⟨_, continuous_subtype_val⟩)] }
  obtain ⟨ρ, ⟨h1, h2⟩, -⟩ := existsUnique_of_isOpen_union hW hK.isOpen_compl
    (eq_univ_of_forall fun x => (em (x ∈ K)).imp (@hKW x) id) σ
    (τ.comap ⟨Subtype.val, continuous_subtype_val⟩) fun {x y} p hp hp' => by
      show (u x)⁻¹ * a ^ ((winding Φ).toFun ((p.subtypeMk hp).map continuous_subtype_val)).toAdd *
        u y = τ.toFun ((p.subtypeMk hp').map continuous_subtype_val)
      rw [winding_eq_one Φ ((p.subtypeMk hp).map continuous_subtype_val) fun t => hΦ _ (hp' t),
        toAdd_one, zpow_zero, mul_one]
      exact (hu p hp).symm.trans (τ.toFun_congr _ _ fun _ => rfl)
  have hρK : ∀ {x y : X} (p : Path x y), (∀ t, p t ∉ K) → ρ.toFun p = τ.toFun p := fun p hp => by
    have h := congrArg (fun θ : PathTransport ↥Kᶜ G => θ.toFun (p.subtypeMk hp)) h2
    exact (ρ.toFun_congr _ _ fun _ => rfl).trans (h.trans (τ.toFun_congr _ _ fun _ => rfl))
  have hρW : ∀ {x y : X} (p : Path x y), (∀ t, p t ∈ W) →
      ρ.toFun p = (u x)⁻¹ * a ^ ((winding Φ).toFun p).toAdd * u y := fun {x y} p hp => by
    have h := congrArg (fun θ : PathTransport W G => θ.toFun (p.subtypeMk hp)) h1
    refine (ρ.toFun_congr _ _ fun _ => rfl).trans (h.trans ?_)
    show (u x)⁻¹ * a ^ ((winding Φ).toFun ((p.subtypeMk hp).map continuous_subtype_val)).toAdd *
      u y = _
    rw [toFun_congr (winding Φ) ((p.subtypeMk hp).map continuous_subtype_val) p fun _ => rfl]
  refine ⟨ρ, hρK, hρW, fun p => ?_⟩
  let θ : PathTransport X (Abelianization G) :=
    { toFun := fun p => Abelianization.of (τ.toFun p) *
        Abelianization.of a ^ ((winding Φ).toFun p).toAdd
      map_trans := fun p q => by
        rw [map_trans, map_trans, map_mul, toAdd_mul, zpow_add, mul_mul_mul_comm]
      map_homotopic := fun h => by rw [map_homotopic _ h, map_homotopic _ h] }
  refine eq_of_forall_nhds (ρ.map Abelianization.of) θ (fun x => ?_) p
  by_cases hx : x ∈ K
  · refine ⟨W, hW.mem_nhds (hKW hx), fun y z q hq => ?_⟩
    show Abelianization.of (ρ.toFun q) = Abelianization.of (τ.toFun q) * _
    rw [hρW q hq, hu q hq]
    simp only [map_mul, map_inv, map_zpow]
    exact mul_right_comm _ _ _
  · refine ⟨Kᶜ, hK.isOpen_compl.mem_nhds hx, fun y z q hq => ?_⟩
    show Abelianization.of (ρ.toFun q) = Abelianization.of (τ.toFun q) * _
    rw [hρK q hq, winding_eq_one Φ q fun t => hΦ _ (hq t), toAdd_one, zpow_zero, mul_one]

/-- **Twisting a path transport inside finitely many disjoint closed sets.** -/
theorem exists_twists {ι : Type*} [Fintype ι] {K W : ι → Set X} (hK : ∀ i, IsClosed (K i))
    (hKK : Pairwise fun i j => Disjoint (K i) (K j)) (hW : ∀ i, IsOpen (W i))
    (hKW : ∀ i, K i ⊆ W i) (τ : PathTransport X G) {u : ι → X → G}
    (hu : ∀ i, τ.IsPotentialOn (W i) (u i)) (Φ : ι → C(X, Circle))
    (hΦ : ∀ i, ∀ x ∉ K i, Φ i x = 1) (a : ι → G) :
    ∃ ρ : PathTransport X G,
      (∀ {x y : X} (p : Path x y), (∀ i t, p t ∉ K i) → ρ.toFun p = τ.toFun p) ∧
      (∀ i {x y : X} (p : Path x y), (∀ t, p t ∈ W i) → (∀ j, j ≠ i → ∀ t, p t ∉ K j) →
        ρ.toFun p = (u i x)⁻¹ * a i ^ ((winding (Φ i)).toFun p).toAdd * u i y) ∧
      ∀ {x y : X} (p : Path x y), Abelianization.of (ρ.toFun p) = Abelianization.of (τ.toFun p) *
        (windingTransport (fun i => Abelianization.of (a i)) Φ).toFun p := by
  classical
  suffices h : ∀ s : Finset ι, ∃ ρ : PathTransport X G,
      (∀ {x y : X} (p : Path x y), (∀ i ∈ s, ∀ t, p t ∉ K i) → ρ.toFun p = τ.toFun p) ∧
      (∀ i ∈ s, ∀ {x y : X} (p : Path x y), (∀ t, p t ∈ W i) →
        (∀ j ∈ s, j ≠ i → ∀ t, p t ∉ K j) →
          ρ.toFun p = (u i x)⁻¹ * a i ^ ((winding (Φ i)).toFun p).toAdd * u i y) ∧
      ∀ {x y : X} (p : Path x y), Abelianization.of (ρ.toFun p) = Abelianization.of (τ.toFun p) *
        ∏ i ∈ s, Abelianization.of (a i) ^ ((winding (Φ i)).toFun p).toAdd by
    obtain ⟨ρ, h1, h3, h2⟩ := h Finset.univ
    exact ⟨ρ, fun p hp => h1 p fun i _ => hp i,
      fun i _ _ p hp hp' => h3 i (Finset.mem_univ i) p hp fun j _ => hp' j, h2⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨τ, fun _ _ => rfl, by simp, fun p => by simp⟩
  | insert i s hi ih =>
    obtain ⟨ρ, h1, h5, h2⟩ := ih
    have hC : IsClosed (⋃ j ∈ s, K j) := isClosed_biUnion_finset fun j _ => hK j
    obtain ⟨ρ', h3, h6, h4⟩ := exists_twist (W := W i \ ⋃ j ∈ s, K j) (hK i) ((hW i).sdiff hC)
      (fun x hx => ⟨hKW i hx, fun h => by
        obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (hKK (i := i) (j := j) fun e => hi (e ▸ hj)) hx hxj⟩) ρ (u := u i)
      (fun x y p hp => (h1 p fun j hj t ht => (hp t).2 (mem_iUnion₂.2 ⟨j, hj, ht⟩)).trans
        (hu i p fun t => (hp t).1)) (Φ i) (hΦ i) (a i)
    refine ⟨ρ', fun p hp => ?_, fun j hj x y p hp hp' => ?_, fun p => ?_⟩
    · rw [h3 p (hp i (Finset.mem_insert_self i s)),
        h1 p fun j hj => hp j (Finset.mem_insert_of_mem hj)]
    · rcases Finset.mem_insert.1 hj with rfl | hj
      · refine h6 p fun t => ⟨hp t, fun h => ?_⟩
        obtain ⟨l, hl, ht⟩ := mem_iUnion₂.1 h
        exact hp' l (Finset.mem_insert_of_mem hl) (fun e => hi (e ▸ hl)) t ht
      · rw [h3 p (hp' i (Finset.mem_insert_self i s) fun e => hi (e ▸ hj))]
        exact h5 j hj p hp fun l hl => hp' l (Finset.mem_insert_of_mem hl)
    · rw [h4, h2, Finset.prod_insert hi, mul_assoc, mul_comm (∏ j ∈ s, _)]

/-- **Multiplying a path transport by central elements**, with the windings of circle-valued
functions as exponents. -/
theorem exists_central {ι : Type*} [Fintype ι] (τ : PathTransport X G) (Φ : ι → C(X, Circle))
    (z : ι → Subgroup.center G) : ∃ ρ : PathTransport X G, ∀ {x y : X} (p : Path x y),
      ρ.toFun p = τ.toFun p * (windingTransport z Φ).toFun p := by
  refine ⟨{
    toFun := fun p => τ.toFun p * (windingTransport z Φ).toFun p
    map_trans := fun p q => ?_
    map_homotopic := fun h => by rw [map_homotopic _ h, map_homotopic _ h] }, fun p => rfl⟩
  have h := Subgroup.mem_center_iff.1 ((windingTransport z Φ).toFun p).2 (τ.toFun q)
  rw [map_trans, map_trans, Subgroup.coe_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (τ.toFun q), h, mul_assoc]

end PathTransport

end
