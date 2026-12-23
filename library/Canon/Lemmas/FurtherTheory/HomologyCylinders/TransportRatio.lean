/-
The ratio of two path transports which differ by twists.
-/
import Canon.Lemmas.FurtherTheory.HomologyCylinders.TransportTwist

/-!
# The ratio of twisted path transports

Two path transports that differ by twists inside disjoint closed sets are compared under a
homomorphism which makes the ratios of the twisting elements central.  Ratios with values in an
abelian normal subgroup may be multiplied.  If the circle-valued function of a twist is moved by a
homotopy, the transport changes by a gauge transformation.

## Main results

* `PathTransport.map_eq_mul_windingTransport`: the images of two twisted transports.
* `PathTransport.exists_prod_ratio`: the product with several ratios.
* `PathTransport.exists_twist_map`: a twist under a homomorphism.
* `PathTransport.exists_gauge_of_homotopy`: a twist along a function that is moved.
-/

open Set FundamentalGroup StatementNotions.NullType
open scoped IsMulCommutative

noncomputable section

universe v

namespace PathTransport

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]

/-- **The images of two twisted transports.**  If under a homomorphism two path transports differ
near each of finitely many disjoint closed sets by the powers of a central element whose exponents
are the windings of a function, and agree elsewhere, then they differ everywhere by the product of
these powers. -/
theorem map_eq_mul_windingTransport {ι : Type*} [Fintype ι] {G' : Type*} [Group G'] (f : G →* G')
    {K W : ι → Set X} (hK : ∀ i, IsClosed (K i)) (hKK : Pairwise fun i j => Disjoint (K i) (K j))
    (hW : ∀ i, IsOpen (W i)) (hKW : ∀ i, K i ⊆ W i) (Φ : ι → C(X, Circle))
    (hΦ : ∀ i, ∀ x ∉ K i, Φ i x = 1) (z : ι → Subgroup.center G') {ρ σ : PathTransport X G}
    (h1 : ∀ {x y : X} (p : Path x y), (∀ i t, p t ∉ K i) → f (σ.toFun p) = f (ρ.toFun p))
    (h2 : ∀ i {x y : X} (p : Path x y), (∀ t, p t ∈ W i) → (∀ j, j ≠ i → ∀ t, p t ∉ K j) →
      f (σ.toFun p) = f (ρ.toFun p) * (z i : G') ^ ((winding (Φ i)).toFun p).toAdd)
    {x y : X} (p : Path x y) : f (σ.toFun p) = f (ρ.toFun p) * (windingTransport z Φ).toFun p := by
  classical
  obtain ⟨θ, hθ⟩ := exists_central (ρ.map f) Φ z
  refine (eq_of_forall_nhds (σ.map f) θ (fun x => ?_) p).trans (hθ p)
  by_cases hx : ∃ i, x ∈ K i
  · obtain ⟨i, hi⟩ := hx
    refine ⟨W i ∩ ⋂ j ∈ Finset.univ.erase i, (K j)ᶜ, Filter.inter_mem ((hW i).mem_nhds (hKW i hi))
      ((Filter.biInter_finset_mem _).2 fun j hj => (hK j).isOpen_compl.mem_nhds
        (disjoint_left.1 (hKK (Finset.ne_of_mem_erase hj).symm) hi)), fun a b q hq => ?_⟩
    have hq' : ∀ j, j ≠ i → ∀ t, q t ∉ K j := fun j hj t =>
      mem_iInter₂.1 (hq t).2 j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
    refine (h2 i q (fun t => (hq t).1) hq').trans (Eq.trans ?_ (hθ q).symm)
    have e : (windingTransport z Φ).toFun q = z i ^ ((winding (Φ i)).toFun q).toAdd :=
      Finset.prod_eq_single i (fun j _ hj => by
        have h3 := winding_eq_one (Φ j) q fun t => hΦ j _ (hq' j hj t)
        exact (congrArg (fun n : Multiplicative ℤ => z j ^ n.toAdd) h3).trans (zpow_zero _))
        (by simp)
    rw [e]
    rfl
  · refine ⟨⋂ i ∈ Finset.univ, (K i)ᶜ, (Filter.biInter_finset_mem _).2 fun i _ =>
      (hK i).isOpen_compl.mem_nhds fun h => hx ⟨i, h⟩, fun a b q hq => ?_⟩
    have hq' : ∀ i t, q t ∉ K i := fun i t => mem_iInter₂.1 (hq t) i (Finset.mem_univ i)
    refine (h1 q hq').trans (Eq.trans ?_ (hθ q).symm)
    rw [windingTransport_eq_one z Φ q fun i t => hΦ i _ (hq' i t), Subgroup.coe_one, mul_one]
    rfl

/-- **The product with a ratio**: if `ρ` and `σ` differ from `τ` by elements of an abelian normal
subgroup, then `ρ * τ⁻¹ * σ` is a path transport. -/
theorem exists_mul_ratio {A : Subgroup G} [A.Normal] (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    {τ ρ σ : PathTransport X G}
    (hρ : ∀ {x y : X} (p : Path x y), (τ.toFun p)⁻¹ * ρ.toFun p ∈ A)
    (hσ : ∀ {x y : X} (p : Path x y), (τ.toFun p)⁻¹ * σ.toFun p ∈ A) :
    ∃ ρ' : PathTransport X G, ∀ {x y : X} (p : Path x y),
      ρ'.toFun p = ρ.toFun p * ((τ.toFun p)⁻¹ * σ.toFun p) := by
  refine ⟨{
    toFun := fun p => ρ.toFun p * ((τ.toFun p)⁻¹ * σ.toFun p)
    map_trans := fun p q => ?_
    map_homotopic := fun h => by
      rw [map_homotopic _ h, map_homotopic _ h, map_homotopic _ h] }, fun p => rfl⟩
  have h1 : ρ.toFun q * (τ.toFun q)⁻¹ ∈ A := by
    have h := Subgroup.Normal.conj_mem inferInstance _ (hρ q) (τ.toFun q)
    rwa [mul_inv_cancel_left] at h
  have h2 := hA _ h1 _ (hσ p)
  rw [map_trans, map_trans, map_trans, mul_inv_rev]
  calc ρ.toFun p * ρ.toFun q * ((τ.toFun q)⁻¹ * (τ.toFun p)⁻¹ * (σ.toFun p * σ.toFun q))
      = ρ.toFun p * (ρ.toFun q * (τ.toFun q)⁻¹ * ((τ.toFun p)⁻¹ * σ.toFun p)) * σ.toFun q := by
        group
    _ = _ := by
        rw [h2]
        group

/-- **Products of ratios**: if finitely many path transports `σ i` differ from `τ` by elements of an
abelian normal subgroup, then all these ratios can be multiplied to `τ` at once. -/
theorem exists_prod_ratio {G : Type v} [Group G] {ι : Type*} [Fintype ι] {A : Subgroup G} [A.Normal]
    (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) (τ : PathTransport X G) (σ : ι → PathTransport X G)
    (hσ : ∀ i {x y : X} (p : Path x y), (τ.toFun p)⁻¹ * (σ i).toFun p ∈ A) :
    ∃ ρ : PathTransport X G, ∀ {G' : Type v} [Group G'] (f : G →* G') (z : ι → Subgroup.center G')
      {x y : X} (p : Path x y), (∀ i, f ((σ i).toFun p) = f (τ.toFun p) * z i) →
        f (ρ.toFun p) = f (τ.toFun p) * (∏ i, z i : Subgroup.center G') := by
  classical
  suffices h : ∀ s : Finset ι, ∃ ρ : PathTransport X G,
      (∀ {x y : X} (p : Path x y), (τ.toFun p)⁻¹ * ρ.toFun p ∈ A) ∧
      ∀ {G' : Type v} [Group G'] (f : G →* G') (z : ι → Subgroup.center G') {x y : X}
        (p : Path x y), (∀ i, f ((σ i).toFun p) = f (τ.toFun p) * z i) →
          f (ρ.toFun p) = f (τ.toFun p) * (∏ i ∈ s, z i : Subgroup.center G') by
    obtain ⟨ρ, -, h⟩ := h Finset.univ
    exact ⟨ρ, h⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨τ, fun p => by simp, fun f z x y p _ => by simp⟩
  | insert i s hi ih =>
    obtain ⟨ρ, h1, h2⟩ := ih
    obtain ⟨ρ', hρ'⟩ := exists_mul_ratio hA h1 (hσ i)
    refine ⟨ρ', fun p => ?_, fun f z x y p hp => ?_⟩
    · rw [hρ', ← mul_assoc]
      exact mul_mem (h1 p) (hσ i p)
    · rw [hρ', map_mul, map_mul, map_inv, h2 f z p hp, hp i, inv_mul_cancel_left,
        Finset.prod_insert hi, mul_comm (z i), Subgroup.coe_mul, mul_assoc]

/-- **A twist under a homomorphism** which makes the twisting element central. -/
theorem exists_twist_map {K W : Set X} (hK : IsClosed K) (hW : IsOpen W) (hKW : K ⊆ W)
    (τ : PathTransport X G) {u : X → G} (hu : τ.IsPotentialOn W u) (Φ : C(X, Circle))
    (hΦ : ∀ x ∉ K, Φ x = 1) (a : G) : ∃ σ : PathTransport X G,
      (∀ {x y : X} (p : Path x y), (∀ t, p t ∉ K) → σ.toFun p = τ.toFun p) ∧
      ∀ {G' : Type*} [Group G'] (f : G →* G'), f a ∈ Subgroup.center G' → ∀ {x y : X}
        (p : Path x y), f (σ.toFun p) = f (τ.toFun p) * f a ^ ((winding Φ).toFun p).toAdd := by
  obtain ⟨σ, h1, h2, -⟩ := exists_twist hK hW hKW τ hu Φ hΦ a
  refine ⟨σ, h1, fun f hf x y p => ?_⟩
  refine (map_eq_mul_windingTransport f (ι := Unit) (fun _ => hK) (fun _ _ h => absurd rfl h)
    (fun _ => hW) (fun _ => hKW) (fun _ => Φ) (fun _ => hΦ) (fun _ => ⟨f a, hf⟩)
    (fun q hq => congrArg f (h1 q (hq ()))) (fun _ x y q hq _ => ?_) p).trans ?_
  · rw [h2 q hq, hu q hq]
    simp only [map_mul, map_inv, map_zpow]
    rw [mul_assoc, mul_assoc, Subgroup.mem_center_iff.1 (zpow_mem hf _)]
  · congr 1
    exact (congrArg Subtype.val (Finset.prod_singleton _ _)).trans rfl

/-- **Moving the function of a twist.**  Let `ρ` be the twist of `τ` inside `D` along the function
`Φ`, outside a set `K`.  If `Φ` is moved to `Φ'` by a homotopy which is `1` off `D`, then a gauge
transform of `ρ` agrees with `τ` where `Φ'` is `1`. -/
theorem exists_gauge_of_homotopy {X : Type} [TopologicalSpace X] {D B K : Set X} (hD : IsClosed D)
    (hB : IsOpen B) (hDB : D ⊆ B) {τ ρ : PathTransport X G} {u : X → G}
    (hu : τ.IsPotentialOn B u) {Φ Φ' : C(X, Circle)}
    (F : Φ'.Homotopy Φ) (hF : ∀ s, ∀ x ∉ D, F (s, x) = 1) {a : G}
    (h1 : ∀ {x y : X} (p : Path x y), (∀ t, p t ∉ D) → (∀ t, p t ∉ K) → ρ.toFun p = τ.toFun p)
    (h2 : ∀ {x y : X} (p : Path x y), (∀ t, p t ∈ B) → (∀ t, p t ∉ K) →
      ρ.toFun p = (u x)⁻¹ * a ^ ((winding Φ).toFun p).toAdd * u y) :
    ∃ k : X → G, ∀ {x y : X} (p : Path x y), (∀ t, p t ∉ K) → (∀ t, Φ' (p t) = 1) →
      (ρ.gauge k).toFun p = τ.toFun p := by
  classical
  let m : X → ℤ := fun x => (exists_circleTransport.choose.toFun (F.evalAt x)).toAdd
  have hm : ∀ x ∉ D, m x = 0 := fun x hx => by
    have h3 : exists_circleTransport.choose.toFun (F.evalAt x) = 1 :=
      (toFun_congr _ _ (Path.refl 1) fun s => hF s x hx).trans (map_refl _ _)
    exact congrArg Multiplicative.toAdd h3
  have hw : ∀ {x y : X} (p : Path x y), (∀ t, Φ' (p t) = 1) →
      ((winding Φ).toFun p).toAdd = -m x + m y := fun {x y} p hp => by
    have h3 := congrArg (fun θ : PathTransport X (Multiplicative ℤ) => θ.toFun p)
      (comap_eq_gauge_of_homotopy exists_circleTransport.choose F)
    have h4 : (winding Φ).toFun p = (exists_circleTransport.choose.toFun (F.evalAt x))⁻¹ *
      (winding Φ').toFun p * exists_circleTransport.choose.toFun (F.evalAt y) := h3
    rw [h4, winding_eq_one Φ' p hp, mul_one]
    rfl
  let k : X → G := fun x => if x ∈ B then (u x)⁻¹ * a ^ (-m x) * u x else 1
  have hk : ∀ x ∉ D, k x = 1 := fun x hx => by
    by_cases h : x ∈ B
    · simp [k, h, hm x hx]
    · simp [k, h]
  refine ⟨k, fun {x y} p hp hp' => ?_⟩
  let X' : Set X := {x | x ∉ K ∧ Φ' x = 1}
  let val : C(X', X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hval : ∀ b, val b = b := fun _ => rfl
  have key := eq_of_forall_nhds ((ρ.gauge k).comap val) (τ.comap val) (fun x => ?_)
    (p.subtypeMk (s := X') fun t => ⟨hp t, hp' t⟩)
  · exact ((ρ.gauge k).toFun_congr _ _ fun _ => rfl).trans
      (key.trans (τ.toFun_congr _ _ fun _ => rfl))
  by_cases hx : (x : X) ∈ D
  · refine ⟨val ⁻¹' B, (hB.preimage val.continuous).mem_nhds (hDB hx), fun b c q hq => ?_⟩
    show (k b)⁻¹ * ρ.toFun (q.map val.continuous) * k c = τ.toFun (q.map val.continuous)
    rw [h2 (q.map val.continuous) hq fun t => (q t).2.1, hu (q.map val.continuous) hq,
      hw (q.map val.continuous) fun t => (q t).2.2]
    have hb : (b : X) ∈ B := by
      have h := hq 0
      rwa [q.source] at h
    have hc : (c : X) ∈ B := by
      have h := hq 1
      rwa [q.target] at h
    simp only [hval, k, if_pos hb, if_pos hc]
    group
  · refine ⟨val ⁻¹' Dᶜ, (hD.isOpen_compl.preimage val.continuous).mem_nhds hx, fun b c q hq => ?_⟩
    show (k b)⁻¹ * ρ.toFun (q.map val.continuous) * k c = τ.toFun (q.map val.continuous)
    have hb : (b : X) ∉ D := by
      have h := hq 0
      rwa [q.source] at h
    have hc : (c : X) ∉ D := by
      have h := hq 1
      rwa [q.target] at h
    rw [hk _ hb, hk _ hc, inv_one, one_mul, mul_one]
    exact h1 _ hq fun t => (q t).2.1

end PathTransport

end
