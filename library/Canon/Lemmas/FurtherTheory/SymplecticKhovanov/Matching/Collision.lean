import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.Carried
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.SphereBundle
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Fibres
import Canon.Lemmas.FurtherProofs.SeidelSmith.Vanishing.CollisionFold
import Canon.Lemmas.FurtherProofs.SeidelSmith.Vanishing.Cycles

/-!
# Vanishing cycles of collisions of two eigenvalues

When two eigenvalues collide along a straight line, the vanishing cycle of a compact exact
Lagrangian submanifold of the singular locus is a bundle of spheres over it.  It moves through exact
Lagrangian submanifolds of the fibres as the eigenvalues and the submanifold move.

## Main results

* `FurtherTheory.SymplecticKhovanov.IsCollisionFamily.exists_isExactPath`
* `FurtherTheory.SymplecticKhovanov.IsCollisionFamily.isSpherePower`
-/

open Set Function EmbeddedKahler SymplecticKhovanov FurtherProofs.SeidelSmith Metric
open SeidelSmith.Transport Polynomial
open scoped ContDiff

namespace FurtherTheory.SymplecticKhovanov

variable {n : ℕ}

/-- The data `p` of a collision of two eigenvalues are those of a configuration with sum zero whose
points are distinct at the times in `[e, 1)` and in which only these two have collided at the
time `1`. -/
structure IsCollision (e : ℝ) (p : ℂ × ℂ × (Fin (2 * n) → ℂ)) : Prop where
  lt_one : e < 1
  sum_eq_zero : 2 * p.1 + ∑ k, p.2.2 k = 0
  ne : ∀ k, p.1 ≠ p.2.2 k
  injective : ∀ s ∈ Ico e 1, Injective (collisionPoints p s)

namespace IsCollision

variable {e : ℝ} {p : ℂ × ℂ × (Fin (2 * n) → ℂ)} (h : IsCollision e p)
include h

theorem outerValue_ne_zero : outerValue p ≠ 0 :=
  FurtherProofs.SeidelSmith.outerValue_ne_zero h.ne

theorem injective_others : Injective p.2.2 := fun i j hij => by
  have h1 := h.injective e ⟨le_rfl, h.lt_one⟩ (a₁ := Fin.succ (n := 2 * n + 1) i.succ)
    (a₂ := Fin.succ (n := 2 * n + 1) j.succ) hij
  exact Fin.succ_injective _ (Fin.succ_injective (2 * n + 1) h1)

theorem radius_ne_zero : p.2.1 ≠ 0 := fun h0 => by
  have h1 := h.injective e ⟨le_rfl, h.lt_one⟩ (a₁ := 0) (a₂ := Fin.succ (n := 2 * n + 1) 0) (by
    change p.1 - _ = p.1 + _
    rw [h0, mul_zero, sub_zero, add_zero])
  exact absurd (congrArg Fin.val h1) (by simp)

/-- The tangent spaces of the fibres over a collision, by its equations. -/
theorem mem_tangent {s : ℝ} (hs : s ∈ Ico e 1) {y : Slice (n + 1)}
    (hy : y ∈ fibre (n + 1) (collisionPoints p s)) {v : Slice (n + 1)}
    (h1 : fderiv ℂ (collisionEquation p) y v = 0)
    (h2 : collisionForm p (y - collisionCentre p) v = 0) :
    v ∈ tangent (fibre (n + 1) (collisionPoints p s)) y := by
  have hi := h.injective s hs
  have h0 := h.outerValue_ne_zero
  rw [← level_fibreEquation (by omega)] at hy ⊢
  rw [(isTameFamily_fibreEquation (by omega)).mem_tangent_iff hi hy]
  have h3 : mixedDet (blockPolynomial y) (tail v) = 0 := by
    have h4 := (collisionFunctional_eq_zero_iff (p := p)
      (q := mixedDet (blockPolynomial y) (tail v)) ?_).1 fun k => ?_
    · rw [collisionForm, valueForm_sub_apply h.sum_eq_zero, neg_eq_zero, mul_eq_zero, or_iff_right
        (div_ne_zero (mul_ne_zero (pow_ne_zero 2 (collisionFactor_ne_zero h.radius_ne_zero h0)) h0)
          two_ne_zero)] at h2
      rw [h2, C_0, zero_mul] at h4
      exact (mul_eq_zero.1 h4).resolve_left (C_ne_zero.2 h0)
    · exact natDegree_le_iff_coeff_eq_zero.2 fun N hN => (degree_lt_iff_coeff_zero _ _).1
        (degree_mixedDet_tail_lt (by omega) y v) N (by omega)
    · have h5 := congrFun h1 k
      rw [fderiv_collisionEquation_apply] at h5
      exact neg_eq_zero.1 h5
  have h4 : (fun y => fibreEquation (n + 1) (collisionPoints p s, y)) = fun y =>
      adjointQuotient (n + 1) y - fun k : Fin (2 * (n + 1) - 1) =>
        (∏ j, (X - C (centred (collisionPoints p s) j))).coeff k := rfl
  rw [SeidelSmith.Transport.slope, h4, fderiv_sub_const]
  funext k
  rw [fderiv_adjointQuotient_apply, h3]
  simp

end IsCollision

/-- **The vanishing cycles at a late time** are sphere bundles. -/
theorem exists_sphereBundle_collision {e : ℝ} (he : e < 1)
    {K : Set ((ℂ × ℂ × (Fin (2 * n) → ℂ)) × Slice (n + 1))} (hK : IsCompact K)
    (hK' : ∀ z ∈ K, IsCollision e z.1 ∧ z.2 ∈ doubleLocus n z.1.1 z.1.2.2) :
    ∃ s₁ ∈ Ico e 1,
      ∃ (Ξ : ((ℂ × ℂ × (Fin (2 * n) → ℂ)) × Slice (n + 1)) × EuclideanSpace ℝ (Fin 3) →
          Slice (n + 1))
        (m : ((ℂ × ℂ × (Fin (2 * n) → ℂ)) × Slice (n + 1)) × EuclideanSpace ℝ (Fin 3) → ℝ),
      ContDiff ℝ ∞ Ξ ∧ ContDiff ℝ ∞ m ∧
      ∀ p, IsCollision e p → ∀ A, (∀ k ∈ A, (p, k) ∈ K) →
        vanishingSet (fun s => fibre (n + 1) (collisionPoints p s)) A s₁ =
          (fun x : Slice (n + 1) × EuclideanSpace ℝ (Fin 3) => Ξ ((p, x.1), x.2)) ''
            (A ×ˢ sphere 0 1) ∧
        InjOn (fun x : Slice (n + 1) × EuclideanSpace ℝ (Fin 3) => Ξ ((p, x.1), x.2))
          (A ×ˢ sphere 0 1) ∧
        ∀ k ∈ A, ∀ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ k' ∈ tangent A k, ∀ v',
          inner ℝ v v' = 0 →
            (fderiv ℝ Ξ ((p, k), v) ((0, k'), v') = 0 → k' = 0 ∧ v' = 0) ∧
            liouvilleForm (Ξ ((p, k), v)) (fderiv ℝ Ξ ((p, k), v) ((0, k'), v')) =
              liouvilleForm k k' + fderiv ℝ m ((p, k), v) ((0, k'), v') := by
  have h1 : ∀ {p : ℂ × ℂ × (Fin (2 * n) → ℂ)}, IsCollision e p → ∀ s, _ := fun hp s =>
    foldFibre_collision hp.sum_eq_zero hp.outerValue_ne_zero hp.radius_ne_zero s
  obtain ⟨s₁, hs₁, Ξ, m, hΞ, hm, h⟩ := (isFold_collision hK fun z hz =>
    ⟨(hK' z hz).1.sum_eq_zero, (hK' z hz).1.radius_ne_zero, (hK' z hz).1.injective_others,
      (hK' z hz).1.ne, (hK' z hz).2⟩).exists_vanishingCycles (e := e)
    (fun z hz s hs y hy v hv hv' => by
      rw [h1 (hK' z hz).1] at hy ⊢
      exact (hK' z hz).1.mem_tangent hs hy hv hv') he
  refine ⟨s₁, hs₁, Ξ, m, hΞ, hm, fun p hp A hA => ?_⟩
  have h2 := h p A hA
  rwa [funext (h1 hp)] at h2

/-- The configurations `b (r, s)`, at the times `s` of collisions that depend smoothly on `r`.  From
the time `e` on the fibres are those of the collision along a straight line with the data `p r`. -/
structure IsCollisionFamily (e : ℝ) (b : ℝ × ℝ → Fin (2 * (n + 1)) → ℂ)
    (p : ℝ → ℂ × ℂ × (Fin (2 * n) → ℂ)) : Prop where
  contDiff : ContDiff ℝ ∞ b
  contDiff_data : ContDiff ℝ ∞ p
  nonneg : 0 ≤ e
  injective : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ico (0 : ℝ) 1, Injective (b (r, s))
  isCollision : ∀ r ∈ Icc (0 : ℝ) 1, IsCollision e (p r)
  fibre_eq : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ico e 1,
    fibre (n + 1) (b (r, s)) = fibre (n + 1) (collisionPoints (p r) s)

namespace IsCollisionFamily

variable {e : ℝ} {b : ℝ × ℝ → Fin (2 * (n + 1)) → ℂ} {p : ℝ → ℂ × ℂ × (Fin (2 * n) → ℂ)}
  (h : IsCollisionFamily e b p)
include h

/-- The vanishing cycles at late times are those of the collision along a straight line. -/
theorem vanishingSet_eq {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : e ≤ s)
    (A : Set (Slice (n + 1))) : vanishingSet (fun s => fibre (n + 1) (b (r, s))) A s =
      vanishingSet (fun s => fibre (n + 1) (collisionPoints (p r) s)) A s := by
  have h1 : ∀ u, IsTransportLine (fun s => fibre (n + 1) (b (r, s))) 0 u (Ico s 1) ↔
      IsTransportLine (fun s => fibre (n + 1) (collisionPoints (p r) s)) 0 u (Ico s 1) := fun u =>
    forall₂_congr fun t ht => by
      dsimp only
      rw [h.fibre_eq r hr t ⟨hs.trans ht.1, ht.2⟩]
  simp only [vanishingSet, h1]

/-- Naive transport carries the vanishing cycles at a late time to those at the beginning. -/
theorem exists_isEvolution {s₁ : ℝ} (hs₁ : s₁ ∈ Ico e 1) :
    ∃ φ, IsEvolution (fibreEquation (n + 1)) b (fun _ => 0) (Icc 0 1) (Icc 0 s₁) φ ∧
      ∀ r ∈ Icc (0 : ℝ) 1, ∀ A, φ r s₁ 0 '' vanishingSet (fun s =>
        fibre (n + 1) (collisionPoints (p r) s)) A s₁ =
          vanishingSet (fun s => fibre (n + 1) (b (r, s))) A 0 := by
  have htame := isTameFamily_fibreEquation (n := n + 1) (by omega)
  obtain ⟨φ, hφ⟩ := htame.exists_isEvolution
    ((isCompact_Icc.prod (isCompact_Icc (a := 0) (b := s₁))).image h.contDiff.continuous)
    (image_subset_iff.2 fun q hq => h.injective q.1 hq.1 q.2 ⟨hq.2.1, hq.2.2.trans_lt hs₁.2⟩)
    h.contDiff (σ := fun _ => 0) contDiff_const (S := Icc 0 1) ordConnected_Icc
    fun r hr s hs => mem_image_of_mem _ ⟨hr, hs⟩
  refine ⟨φ, hφ, fun r hr A => ?_⟩
  have h1 := hφ.image_vanishingSet htame hr rfl (h.contDiff.comp (contDiff_prodMk_right r))
    (h.nonneg.trans hs₁.1) hs₁.2 Subset.rfl (h.injective r hr) A
  simp only [level_fibreEquation (n := n + 1) (by omega)] at h1
  rw [← h.vanishingSet_eq hr hs₁.1, ← h1, image_image]
  simp only [hφ.comp, hφ.self, image_id']

/-- **The vanishing cycles of a path of exact Lagrangians** in the double loci are such a path in
the fibres. -/
theorem exists_isExactPath {K : Set (Slice (n + 1))} {f : ℝ → Slice (n + 1) → Slice (n + 1)}
    (hf : IsExactPath (2 * n) (fun r => doubleLocus n (p r).1 (p r).2.2) K f) :
    ∃ g, IsExactPath (2 * (n + 1)) (fun r => fibre (n + 1) (b (r, 0)))
        (vanishingSet (fun s => fibre (n + 1) (b (0, s))) K 0) g ∧
      ∀ r ∈ Icc (0 : ℝ) 1, g r '' vanishingSet (fun s => fibre (n + 1) (b (0, s))) K 0 =
        vanishingSet (fun s => fibre (n + 1) (b (r, s))) (f r '' K) 0 := by
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  -- the sphere bundles at a late time
  obtain ⟨s₁, hs₁, Ξ, m, hΞ, hmm, hV⟩ := exists_sphereBundle_collision (h.isCollision 0 hz).lt_one
    (K := (fun z : ℝ × Slice (n + 1) => (p z.1, f z.1 z.2)) '' Icc 0 1 ×ˢ K)
    ((isCompact_Icc.prod hf.isCompact).image ((h.contDiff_data.continuous.comp
      continuous_fst).prodMk hf.contDiff.continuous)) (by
        rintro _ ⟨⟨r, y⟩, ⟨hr, hy⟩, rfl⟩
        exact ⟨h.isCollision r hr, hf.mapsTo r hr hy⟩)
  replace hV := fun r hr => hV (p r) (h.isCollision r hr) (f r '' K) (by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨(r, y), ⟨hr, hy⟩, rfl⟩)
  have hs₀ := h.nonneg.trans hs₁.1
  have hf' : IsExactPath (2 * n) (fun r => f r '' K) K f :=
    { hf with mapsTo := fun r _ => mapsTo_image (f r) K }
  have hmaps : ∀ r ∈ Icc (0 : ℝ) 1, MapsTo (fun z : Slice (n + 1) × EuclideanSpace ℝ (Fin 3) =>
      Ξ ((p r, z.1), z.2)) ((f r '' K) ×ˢ sphere 0 1)
        (level (fibreEquation (n + 1)) (b (r, s₁))) := fun r hr z hz => by
    obtain ⟨u, hu, hu', -⟩ := (hV r hr).1.superset (mem_image_of_mem _ hz)
    have h1 : u s₁ ∈ fibre (n + 1) (collisionPoints (p r) s₁) := (hu' s₁ ⟨le_rfl, hs₁.2⟩).1
    rwa [hu, ← h.fibre_eq r hr s₁ hs₁, ← level_fibreEquation (by omega)] at h1
  obtain ⟨g, hg, hg'⟩ := hf'.exists_sphereBundle h.contDiff_data hΞ hmm hmaps
    (fun r hr => (hV r hr).2.1) fun r hr => (hV r hr).2.2
  -- transport back to the beginning
  obtain ⟨φ, hφ, hφV⟩ := h.exists_isEvolution hs₁
  have hV0 := hφV 0 hz (f 0 '' K)
  rw [(hV 0 hz).1, (image_congr hf.zero).trans (image_id' K)] at hV0
  have key := hg.evolution (b := b) (p := fun _ => s₁) (q := fun _ => 0)
    (isTameFamily_fibreEquation (by omega)) contDiff_const Subset.rfl ordConnected_Icc hφ
    contDiff_const contDiff_const (fun _ _ => ⟨hs₀, le_rfl⟩) (fun _ _ => ⟨le_rfl, hs₀⟩)
    fun r hr => h.injective r hr s₁ ⟨hs₀, hs₁.2⟩
  rw [hV0] at key
  refine ⟨_, key.congr fun r _ => level_fibreEquation (by omega) _, fun r hr => ?_⟩
  rw [← hV0, ← hφV r hr, (hV r hr).1, ← hg' r]
  simp only [image_image, hφ.comp, hφ.self]

/-- The vanishing cycle of a product of spheres is one. -/
theorem isSpherePower {K : Set (Slice (n + 1))}
    (hK : IsExactPath (2 * n) (fun _ => doubleLocus n (p 0).1 (p 0).2.2) K fun _ => id)
    (hS : IsSpherePower n K) :
    IsSpherePower (n + 1) (vanishingSet (fun s => fibre (n + 1) (b (0, s))) K 0) := by
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hp := h.isCollision 0 hz
  obtain ⟨s₁, hs₁, Ξ, m, hΞ, -, hV⟩ := exists_sphereBundle_collision hp.lt_one (K := {p 0} ×ˢ K)
    (isCompact_singleton.prod hK.isCompact) (by
      rintro ⟨_, y⟩ ⟨rfl, hy⟩
      exact ⟨hp, hK.mapsTo 0 hz hy⟩)
  obtain ⟨hV, hi, him⟩ := hV (p 0) hp K fun k hk => ⟨rfl, hk⟩
  obtain ⟨φ, hφ, hφV⟩ := h.exists_isEvolution hs₁
  have hΞ₀ : ContDiff ℝ ∞ fun z : Slice (n + 1) × EuclideanSpace ℝ (Fin 3) =>
      Ξ ((p 0, z.1), z.2) :=
    hΞ.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  obtain ⟨Λ, hΛ, hΛ'⟩ := exists_leftInverse_sphereBundle hK.isCompact hK.isSubmanifold hΞ₀ hi
    fun k hk v hv k' hk' v' hv' h => (him k hk v hv k' hk' v' hv').1
      ((fderiv_parameter (hΞ.differentiable (by simp) _) k' v').symm.trans h)
  have hφs : ∀ r s, ContDiff ℝ ∞ (φ 0 r s) := fun r s =>
    hφ.contDiff.comp (f := fun y : Slice (n + 1) => (0, r, s, y)) (by fun_prop)
  rw [← hφV 0 hz K, hV, image_image]
  have hΛφ : ContDiff ℝ ∞ fun y => Λ (φ 0 0 s₁ y) := hΛ.comp (hφs 0 s₁)
  refine isSpherePower_sphereBundle hS ((hφs s₁ 0).comp hΞ₀) hΛφ fun k hk v hv => ?_
  simp only [hφ.comp, hφ.self]
  exact hΛ' (k, v) ⟨hk, hv⟩

end IsCollisionFamily

end FurtherTheory.SymplecticKhovanov
