import Canon.Lemmas.LieSuper.EnvelopingValue
import Canon.Lemmas.LieSuper.LegContraction
import Canon.Lemmas.LieSuper.SuperTriangle
import Canon.Lemmas.LieSuper.TensorParity

/-!
# The tensor of a Jacobi diagram by cutting it into chords and tripods

If all edges between the trivalent vertices of a Jacobi diagram are cut, it falls into chords and
tripods. Its tensor for a metrized Lie superalgebra is the product of the tensors of these pieces,
contracted with the invariant form at the two new legs of every cut. Legs change their places by the
action of the symmetric group on the tensor powers of a super vector space.

## Main results

* `Jacobi.Diagram.induction_on_cutAt`: every Jacobi diagram is glued from chords and tripods.
* `LieSuperalgebraB.tensorCoeff_sum`: the tensor of a disjoint union is the product.
* `LieSuperalgebraB.tensorCoeff_eq_sum_cutAt`: cutting an edge.
* `LieSuperalgebraB.eq_tensorCoeff`: these rules determine the tensors of all diagrams.
-/

namespace Jacobi

namespace Diagram

open Function

section Union

variable {R : Type*} [CommRing R] {ι : Type*}

/-- The weight of a labelling of two matchings that are written one behind the other is the
product of their weights. -/
theorem edgeWeight_sumCongr {H K : Type*} [Fintype H] [Fintype K] (p : ι → ZMod 2)
    (Ω : ι → ι → R) {r : H → ℕ} (s : K → ℕ) {N : ℕ} (hN : ∀ u, r u < N) (π : Equiv.Perm H)
    (ρ : Equiv.Perm K) (l : H → ι) (l' : K → ι) :
    edgeWeight p Ω (Sum.elim r fun k => N + s k) (Equiv.sumCongr π ρ) (Sum.elim l l') =
      edgeWeight p Ω r π l * edgeWeight p Ω s ρ l' := by
  have hN' (u : H) : edgeRank r π u < 2 * N := by
    have := hN u
    have := hN (π u)
    unfold edgeRank
    split_ifs <;> omega
  have e1 (u : H) : edgeRank (Sum.elim r fun k => N + s k) (Equiv.sumCongr π ρ) (.inl u) =
      edgeRank r π u := by simp [edgeRank]
  have e2 (k : K) : edgeRank (Sum.elim r fun k => N + s k) (Equiv.sumCongr π ρ) (.inr k) =
      2 * N + edgeRank s ρ k := by
    simp only [edgeRank, Sum.elim_inr, Equiv.sumCongr_apply, Sum.map_inr, add_lt_add_iff_left]
    split_ifs <;> omega
  have h1 (u : H) (k : K) : ¬ 2 * N + edgeRank s ρ k < edgeRank r π u := by
    have := hN' u
    omega
  have h2 (u : H) (k : K) : ¬ N + s k < r u := by
    have := hN u
    omega
  unfold edgeWeight koszul
  simp only [Fintype.prod_sum_type, e1, e2, Sum.elim_inl, Sum.elim_inr, h1, h2, false_and,
    and_false, if_false, Finset.prod_const_one, mul_one, one_mul, add_lt_add_iff_left,
    Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]
  exact mul_mul_mul_comm _ _ _ _

/-- The half-edges of two diagrams are those of their disjoint union, in which the vertices and the
legs of the first diagram have the first numbers. -/
def unionHalfEdges (n m n' m' : ℕ) : HalfEdge (Fin n) (Fin m) ⊕ HalfEdge (Fin n') (Fin m') ≃
    HalfEdge (Fin (n + n')) (Fin (m + m')) :=
  (sumEquiv _ _ _ _).trans ((vertexEquiv _ finSumFinEquiv).trans (legEquiv _ finSumFinEquiv))

theorem koszul_unionHalfEdges {n m n' m' : ℕ} (q : HalfEdge (Fin n) (Fin m) → ZMod 2)
    (q' : HalfEdge (Fin n') (Fin m') → ZMod 2)
    (hq : ∀ w, q' (.inl (w, 0)) + q' (.inl (w, 1)) + q' (.inl (w, 2)) = 0) :
    koszul R (Sum.elim rank fun z => 3 * n + m + rank z) (rank ∘ unionHalfEdges n m n' m')
      (Sum.elim q q') = 1 := by
  unfold koszul
  refine Finset.prod_eq_one fun u _ => ?_
  have h1 (w : Fin n') (d : ZMod 2) : ∏ i, ksgn R d (q' (.inl (w, i))) = 1 := by
    rw [Fin.prod_univ_three, ← ksgn_add_right, ← ksgn_add_right, hq, ksgn_zero_right]
  rcases u with (⟨v, i⟩ | l) | (⟨v, i⟩ | l)
  · refine Finset.prod_eq_one fun z _ => if_neg fun h => ?_
    rcases z with (⟨w, j⟩ | l') | (⟨w, j⟩ | l') <;>
      simp [rank, unionHalfEdges, sumEquiv, vertexEquiv, legEquiv] at h <;> omega
  · rw [← Fintype.prod_of_injective (fun x : Fin n' × Fin 3 => .inr (.inl x))
      (Sum.inr_injective.comp Sum.inl_injective) (fun x => ksgn R (q (.inr l)) (q' (.inl x))),
      Fintype.prod_prod_type]
    · exact Finset.prod_eq_one fun w _ => h1 w _
    · refine fun z hz => if_neg fun h => ?_
      rcases z with (⟨w, j⟩ | l') | (⟨w, j⟩ | l')
      · simp [rank, unionHalfEdges, sumEquiv, vertexEquiv, legEquiv] at h
        omega
      · simp [rank, unionHalfEdges, sumEquiv, vertexEquiv, legEquiv] at h
        omega
      · exact hz ⟨(w, j), rfl⟩
      · simp [rank, unionHalfEdges, sumEquiv, vertexEquiv, legEquiv] at h
        omega
    · rintro ⟨w, j⟩
      have e1 : 3 * n + (l : ℕ) < 3 * n + m + (3 * (w : ℕ) + j) := by omega
      have e2 : 3 * (n + (w : ℕ)) + j < 3 * (n + n') + l := by omega
      simp [rank, unionHalfEdges, sumEquiv, vertexEquiv, legEquiv, ksgn, e1, e2]
  · refine Finset.prod_eq_one fun z _ => if_neg fun h => ?_
    rcases z with (⟨w, j⟩ | l') | (⟨w, j⟩ | l') <;>
      simp [rank, unionHalfEdges, sumEquiv, vertexEquiv, legEquiv] at h <;> omega
  · refine Finset.prod_eq_one fun z _ => if_neg fun h => ?_
    rcases z with (⟨w, j⟩ | l') | (⟨w, j⟩ | l') <;>
      simp [rank, unionHalfEdges, sumEquiv, vertexEquiv, legEquiv] at h <;> omega

theorem pair_unionHalfEdges {n m n' m' : ℕ} (D : Diagram (Fin n) (Fin m))
    (E : Diagram (Fin n') (Fin m')) (z : HalfEdge (Fin n) (Fin m) ⊕ HalfEdge (Fin n') (Fin m')) :
    (((D.sum E).relabel finSumFinEquiv).relabelLegs finSumFinEquiv).pair
      (unionHalfEdges n m n' m' z) = unionHalfEdges n m n' m' (Equiv.sumCongr D.pair E.pair z) := by
  rcases z with (⟨w, j⟩ | l) | (⟨w, j⟩ | l) <;>
    simp [relabelLegs, relabel, unionHalfEdges, Diagram.sum, ofPerm, sumEquiv, vertexEquiv]

/-- **Disjoint unions.** The state sum of the disjoint union of two diagrams is the product of their
state sums, for coefficients `Ω` and `F` that are even and graded symmetric. -/
theorem superStateSum_sum [Fintype ι] (p : ι → ZMod 2) (Ω : ι → ι → R) (F : ι → ι → ι → R)
    (hΩ0 : ∀ i j, p i ≠ p j → Ω i j = 0) (hΩ : ∀ i j, Ω j i = ksgn R (p i) (p j) * Ω i j)
    (hF0 : ∀ i j k, p i + p j + p k ≠ 0 → F i j k = 0) {n m n' m' : ℕ}
    (D : Diagram (Fin n) (Fin m)) (E : Diagram (Fin n') (Fin m')) (a : Fin m → ι)
    (a' : Fin m' → ι) :
    superStateSum p Ω F (((D.sum E).relabel finSumFinEquiv).relabelLegs finSumFinEquiv)
      (Fin.append a a') = superStateSum p Ω F D a * superStateSum p Ω F E a' := by
  let e : (Fin n × Fin 3) ⊕ (Fin n' × Fin 3) ≃ Fin (n + n') × Fin 3 :=
    (Equiv.sumProdDistrib _ _ _).symm.trans (Equiv.prodCongr finSumFinEquiv (Equiv.refl _))
  let φ : (Fin n × Fin 3 → ι) × (Fin n' × Fin 3 → ι) ≃ (Fin (n + n') × Fin 3 → ι) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (Equiv.arrowCongr e (Equiv.refl ι))
  unfold superStateSum
  rw [← φ.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  have hl : Sum.elim (φ (s, s')) (Fin.append a a') ∘ unionHalfEdges n m n' m' =
      Sum.elim (Sum.elim s a) (Sum.elim s' a') := by
    funext z
    rcases z with (⟨w, j⟩ | l') | (⟨w, j⟩ | l') <;>
      simp [unionHalfEdges, sumEquiv, vertexEquiv, legEquiv, φ, e]
  have hF : ∏ v : Fin (n + n'), F (φ (s, s') (v, 0)) (φ (s, s') (v, 1)) (φ (s, s') (v, 2)) =
      (∏ v : Fin n, F (s (v, 0)) (s (v, 1)) (s (v, 2))) *
        ∏ v : Fin n', F (s' (v, 0)) (s' (v, 1)) (s' (v, 2)) := by
    rw [← finSumFinEquiv.prod_comp, Fintype.prod_sum_type]
    simp [φ, e]
  by_cases hv : ∀ w, p (s' (w, 0)) + p (s' (w, 1)) + p (s' (w, 2)) = 0
  · have hπ (z : HalfEdge (Fin n) (Fin m) ⊕ HalfEdge (Fin n') (Fin m')) :
        (unionHalfEdges n m n' m').symm ((((D.sum E).relabel finSumFinEquiv).relabelLegs
          finSumFinEquiv).pair (unionHalfEdges n m n' m' z)) = Equiv.sumCongr D.pair E.pair z := by
      rw [pair_unionHalfEdges, Equiv.symm_apply_apply]
    have hr : Injective (Sum.elim rank fun z : HalfEdge (Fin n') (Fin m') => 3 * n + m + rank z) :=
      (rank_injective n m).sumElim (fun u w h => rank_injective n' m' (by simpa using h))
        fun u w => by
          have := rank_lt u
          omega
    have hk := koszul_unionHalfEdges (R := R) (fun z => p (Sum.elim s a z))
      (fun z => p (Sum.elim s' a' z)) hv
    have hp : (fun z => p (Sum.elim (Sum.elim s a) (Sum.elim s' a') z)) =
        Sum.elim (fun z => p (Sum.elim s a z)) fun z => p (Sum.elim s' a' z) := by
      funext z
      cases z <;> rfl
    rw [← edgeWeight_comp (unionHalfEdges n m n' m'), hl, show _ ∘ _ ∘ _ = _ from funext hπ,
      edgeWeight_reorder hr ((rank_injective _ _).comp (Equiv.injective _)) _
        (by rintro (z | z) <;> simp) (by rintro (z | z) <;> simp [pair_ne]) p Ω hΩ0 hΩ, hp, hk,
      one_mul, edgeWeight_sumCongr p Ω _ rank_lt, hF]
    ring
  · obtain ⟨w, hw⟩ := not_forall.1 hv
    have h0 : ∏ v : Fin n', F (s' (v, 0)) (s' (v, 1)) (s' (v, 2)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ w) (hF0 _ _ _ hw)
    rw [hF, h0]
    ring

/-- If the last vertices and legs of a diagram are joined only to each other, the diagram is a
disjoint union. -/
theorem exists_eq_sum {n m n' m' : ℕ} (D : Diagram (Fin (n + n')) (Fin (m + m')))
    (hD : ∀ z, ∃ w, D.pair (unionHalfEdges n m n' m' (.inr z)) =
      unionHalfEdges n m n' m' (.inr w)) :
    ∃ (D' : Diagram (Fin n) (Fin m)) (E : Diagram (Fin n') (Fin m')),
      D = ((D'.sum E).relabel finSumFinEquiv).relabelLegs finSumFinEquiv := by
  let U := unionHalfEdges n m n' m'
  let π : Equiv.Perm (HalfEdge (Fin n) (Fin m) ⊕ HalfEdge (Fin n') (Fin m')) :=
    (U.trans D.pair).trans U.symm
  have hπ (z) : D.pair (U z) = U (π z) := by simp [π]
  have hππ (z) : π (π z) = z := by simp [π]
  have hne (z) : π z ≠ z := fun e => D.pair_ne (U z) (by rw [hπ, e])
  obtain ⟨⟨σ, τ⟩, hστ⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl (σ := π) (by
    rintro _ ⟨z, rfl⟩
    rcases h : π (.inl z) with w | w
    · exact ⟨w, rfl⟩
    · obtain ⟨w', hw'⟩ := hD w
      have h' := hππ (.inl z)
      rw [h] at h'
      rw [hπ] at hw'
      rw [U.injective hw'] at h'
      exact absurd h' (by simp))
  have hσ (z) : π (.inl z) = .inl (σ z) := by rw [← hστ]; rfl
  have hτ (z) : π (.inr z) = .inr (τ z) := by rw [← hστ]; rfl
  refine ⟨⟨σ, fun z => Sum.inl_injective (β := HalfEdge (Fin n') (Fin m')) ?_, fun z e => ?_⟩,
    ⟨τ, fun z => Sum.inr_injective (α := HalfEdge (Fin n) (Fin m)) ?_, fun z e => ?_⟩, ?_⟩
  · rw [← hσ, ← hσ, hππ]
  · exact hne (.inl z) (by rw [hσ, e])
  · rw [← hτ, ← hτ, hππ]
  · exact hne (.inr z) (by rw [hτ, e])
  · ext z
    obtain ⟨z, rfl⟩ := U.surjective z
    rw [hπ, pair_unionHalfEdges]
    rcases z with z | z
    · rw [hσ]; rfl
    · rw [hτ]; rfl

end Union

section Cut

variable {n m : ℕ}

/-- The diagram `D`, cut at the half-edge `x`: the edge of `x` becomes two edges, and the new ends
are the last two legs, the first of them joined to `x`. It arises from a separate edge when `x` and
the last leg exchange their partners. -/
def cutAt (D : Diagram (Fin n) (Fin m)) (x : HalfEdge (Fin n) (Fin m)) :
    Diagram (Fin n) (Fin (m + 2)) :=
  ofPerm (lastLegs n m) ((Equiv.swap (.inl x) (.inr 1)).trans
    ((Equiv.sumCongr D.pair (Equiv.swap 0 1)).trans (Equiv.swap (.inl x) (.inr 1))))
    (fun z => by
      have h (w : HalfEdge (Fin n) (Fin m) ⊕ Fin 2) : Equiv.sumCongr D.pair (Equiv.swap 0 1)
          (Equiv.sumCongr D.pair (Equiv.swap 0 1) w) = w := by rcases w with w | i <;> simp
      simp only [Equiv.trans_apply, Equiv.swap_apply_self, h])
    (fun z => by
      have h (w : HalfEdge (Fin n) (Fin m) ⊕ Fin 2) :
          Equiv.sumCongr D.pair (Equiv.swap 0 1) w ≠ w := by
        rcases w with w | i
        · simp [D.pair_ne]
        · fin_cases i <;> simp
      rw [Equiv.trans_apply, Equiv.trans_apply, Ne, Equiv.swap_apply_eq_iff]
      exact h _)

theorem cutAt_pair (D : Diagram (Fin n) (Fin m)) (x : HalfEdge (Fin n) (Fin m))
    (z : HalfEdge (Fin n) (Fin m) ⊕ Fin 2) :
    (D.cutAt x).pair (lastLegs n m z) = lastLegs n m (Equiv.swap (.inl x) (.inr 1)
      (Equiv.sumCongr D.pair (Equiv.swap 0 1) (Equiv.swap (.inl x) (.inr 1) z))) := by
  simp [cutAt, ofPerm]

theorem cutAt_pair_zero (D : Diagram (Fin n) (Fin m)) (x : HalfEdge (Fin n) (Fin m)) :
    (D.cutAt x).pair (lastLegs n m (.inr 0)) = lastLegs n m (.inl x) := by
  simp [cutAt_pair, Equiv.swap_apply_of_ne_of_ne]

theorem cutAt_pair_one (D : Diagram (Fin n) (Fin m)) (x : HalfEdge (Fin n) (Fin m)) :
    (D.cutAt x).pair (lastLegs n m (.inr 1)) = lastLegs n m (.inl (D.pair x)) := by
  simp [cutAt_pair, Equiv.swap_apply_of_ne_of_ne, D.pair_ne]

theorem cutAt_pair_inl (D : Diagram (Fin n) (Fin m)) {x u : HalfEdge (Fin n) (Fin m)} (hu : u ≠ x)
    (hu' : u ≠ D.pair x) :
    (D.cutAt x).pair (lastLegs n m (.inl u)) = lastLegs n m (.inl (D.pair u)) := by
  have h : D.pair u ≠ x := fun e => hu' (by rw [← e, D.pair_pair])
  simp [cutAt_pair, Equiv.swap_apply_of_ne_of_ne, hu, h]

/-- Cutting an edge between two vertices leaves fewer half-edges at vertices that are joined to
half-edges at vertices. -/
theorem card_inner_cutAt_lt {n m : ℕ} (D : Diagram (Fin n) (Fin m)) {x y : Fin n × Fin 3}
    (hxy : D.pair (.inl x) = .inl y) :
    (Finset.univ.filter fun u => ∃ v, (D.cutAt (.inl x)).pair (.inl u) = .inl v).card <
      (Finset.univ.filter fun u => ∃ v, D.pair (.inl u) = .inl v).card := by
  have key (u : Fin n × Fin 3) (hu : ∃ v, (D.cutAt (.inl x)).pair (.inl u) = .inl v) :
      u ≠ x ∧ ∃ v, D.pair (.inl u) = .inl v := by
    obtain ⟨v, hv⟩ := hu
    change (D.cutAt (.inl x)).pair (lastLegs n m (.inl (.inl u))) =
      lastLegs n m (.inl (.inl v)) at hv
    have h0 : u ≠ x := by
      rintro rfl
      rw [← (D.cutAt (.inl u)).pair_eq_iff.1 (D.cutAt_pair_zero (.inl u))] at hv
      simpa using (lastLegs n m).injective hv
    refine ⟨h0, ?_⟩
    by_cases h1 : Sum.inl u = D.pair (.inl x)
    · exact ⟨x, by rw [h1, D.pair_pair]⟩
    · rw [cutAt_pair_inl D (by simpa using h0) h1] at hv
      exact ⟨v, Sum.inl_injective ((lastLegs n m).injective hv)⟩
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun u hu => ?_) |>.2 ⟨x, ?_, ?_⟩)
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (key u (Finset.mem_filter.1 hu).2).2⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, y, hxy⟩
  · exact fun hx => (key x (Finset.mem_filter.1 hx).2).1 rfl

/-- **Every diagram is glued from chords and tripods.** A property of Jacobi diagrams holds for all
of them if it holds for the empty diagram, the chord and the tripod, for disjoint unions, after the
exchange of neighbouring legs, and for a diagram if it holds for that with an edge between two
vertices cut. -/
theorem induction_on_cutAt {P : ∀ {n m : ℕ}, Diagram (Fin n) (Fin m) → Prop}
    (empty : ∀ D : Diagram (Fin 0) (Fin 0), P D) (chord : ∀ D : Diagram (Fin 0) (Fin 2), P D)
    (tripod : P tripod)
    (union : ∀ {n m n' m' : ℕ} (D : Diagram (Fin n) (Fin m)) (E : Diagram (Fin n') (Fin m')),
      P D → P E → P (((D.sum E).relabel finSumFinEquiv).relabelLegs finSumFinEquiv))
    (legs : ∀ {n m : ℕ} (D : Diagram (Fin n) (Fin m)) (i j : Fin m), (j : ℕ) = i + 1 → P D →
      P (D.relabelLegs (Equiv.swap i j)))
    (cut : ∀ {n m : ℕ} (D : Diagram (Fin n) (Fin m)) (x y : Fin n × Fin 3),
      D.pair (.inl x) = .inl y → P (D.cutAt (.inl x)) → P D)
    {n m : ℕ} (D : Diagram (Fin n) (Fin m)) : P D := by
  have relabelLegs_mul {n m : ℕ} (σ τ : Equiv.Perm (Fin m)) (D : Diagram (Fin n) (Fin m)) :
      D.relabelLegs (σ * τ) = (D.relabelLegs τ).relabelLegs σ := by
    ext z
    rcases z with z | z
    · simp [relabelLegs, legEquiv]
    · simp [relabelLegs, legEquiv]
      rfl
  have relabelLegs_one {n m : ℕ} (D : Diagram (Fin n) (Fin m)) : D.relabelLegs 1 = D := by
    ext z
    rcases z with z | z
    · simp [relabelLegs, legEquiv]
    · simp [relabelLegs, legEquiv]
      rfl
  have pair_relabelLegs {n m : ℕ} (σ : Equiv.Perm (Fin m)) (D : Diagram (Fin n) (Fin m)) (z) :
      (D.relabelLegs σ).pair (legEquiv _ σ z) = legEquiv _ σ (D.pair z) := by
    simp [relabelLegs]
  -- renumbering the legs
  have hσ {n m : ℕ} (σ : Equiv.Perm (Fin m)) : ∀ D : Diagram (Fin n) (Fin m), P D →
      P (D.relabelLegs σ) := by
    cases m with
    | zero =>
      intro D hD
      rwa [Subsingleton.elim σ 1, relabelLegs_one]
    | succ m =>
      have hσ : σ ∈ Submonoid.closure
          (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) := by
        rw [Equiv.Perm.mclosure_swap_castSucc_succ]
        trivial
      induction hσ using Submonoid.closure_induction with
      | mem σ hσ =>
        obtain ⟨i, rfl⟩ := hσ
        exact fun D hD => legs D _ _ (by simp) hD
      | one =>
        intro D hD
        rwa [relabelLegs_one]
      | mul σ τ _ _ hσ hτ =>
        intro D hD
        rw [relabelLegs_mul]
        exact hσ _ (hτ _ hD)
  -- a piece at the last legs
  have step {n m n' m' : ℕ} (D : Diagram (Fin (n + n')) (Fin (m + m')))
      (hD : ∀ x y, D.pair (.inl x) ≠ .inl y) (σ : Equiv.Perm (Fin (m + m')))
      (hs : ∀ z, ∃ w, (D.relabelLegs σ).pair (unionHalfEdges n m n' m' (.inr z)) =
        unionHalfEdges n m n' m' (.inr w))
      (h1 : ∀ D' : Diagram (Fin n) (Fin m), (∀ x y, D'.pair (.inl x) ≠ .inl y) → P D')
      (h2 : ∀ E : Diagram (Fin n') (Fin m'), (∀ z, (D.relabelLegs σ).pair
        (unionHalfEdges n m n' m' (.inr z)) = unionHalfEdges n m n' m' (.inr (E.pair z))) →
        P E) : P D := by
    obtain ⟨D', E, hDE⟩ := exists_eq_sum _ hs
    have hE : P E := h2 E fun z => by
      rw [hDE, pair_unionHalfEdges]
      rfl
    have hD' : P D' := h1 D' fun x y hxy => by
      have e := pair_unionHalfEdges D' E (.inl (.inl x))
      rw [← hDE, Equiv.sumCongr_apply, Sum.map_inl, hxy] at e
      refine hD (Fin.castAdd n' x.1, x.2) (Fin.castAdd n' y.1, y.2) ?_
      exact (legEquiv (Fin (n + n')) σ).injective ((pair_relabelLegs σ D _).symm.trans e)
    have e2 := hσ σ⁻¹ _ (union D' E hD' hE)
    rwa [← hDE, ← relabelLegs_mul, inv_mul_cancel, relabelLegs_one] at e2
  -- diagrams without edges between vertices
  have base (m : ℕ) : ∀ {n : ℕ} (D : Diagram (Fin n) (Fin m)),
      (∀ x y, D.pair (.inl x) ≠ .inl y) → P D := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro n D hD
      rcases n with _ | n
      · rcases m with _ | _ | m
        · exact empty D
        · have : Subsingleton (HalfEdge (Fin 0) (Fin 1)) := ⟨by
            rintro (⟨v, _⟩ | l) (⟨w, _⟩ | l')
            · exact v.elim0
            · exact v.elim0
            · exact w.elim0
            · rw [Subsingleton.elim l l']⟩
          exact absurd (Subsingleton.elim _ _) (D.pair_ne (.inr 0))
        · obtain ⟨l, hl⟩ : ∃ l, D.pair (.inr (Fin.last (m + 1))) = .inr l := by
            rcases hx : D.pair (.inr (Fin.last (m + 1))) with ⟨v, _⟩ | l
            · exact v.elim0
            · exact ⟨l, rfl⟩
          have hne : l ≠ Fin.last (m + 1) := fun e =>
            D.pair_ne (.inr (Fin.last (m + 1))) (by rw [hl, e])
          obtain ⟨σ, h'⟩ := Equiv.Perm.exists_extending_pair ![l, Fin.last (m + 1)]
            (Fin.natAdd m : Fin 2 → Fin (m + 2)) (by
              simp [Injective, Fin.forall_fin_two, hne, hne.symm]) (Fin.natAdd_injective _ _)
          refine step (n := 0) (n' := 0) (m := m) (m' := 2) D hD σ ?_ (ih m (by omega))
            fun E _ => chord E
          have e0 : σ l = Fin.natAdd m (0 : Fin 2) := h' 0
          have e1 : σ (Fin.last (m + 1)) = Fin.natAdd m (1 : Fin 2) := h' 1
          have h1 : (D.relabelLegs σ).pair (.inr (Fin.natAdd m (1 : Fin 2))) =
              .inr (Fin.natAdd m (0 : Fin 2)) := by
            rw [← e1, ← e0]
            exact (pair_relabelLegs σ D (.inr (Fin.last (m + 1)))).trans (congrArg _ hl)
          rintro (⟨v, _⟩ | i)
          · exact v.elim0
          · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
            · exact ⟨.inr 1, ((D.relabelLegs σ).pair_eq_iff.1 h1).symm⟩
            · exact ⟨.inr 0, h1⟩
      · have hl (i : Fin 3) : ∃ l, D.pair (.inl (Fin.last n, i)) = .inr l := by
          rcases hx : D.pair (.inl (Fin.last n, i)) with y | l
          · exact (hD _ _ hx).elim
          · exact ⟨l, rfl⟩
        choose l hl using hl
        have hinj : Injective l := fun i j e => by
          simpa using D.pair.injective ((hl i).trans ((congrArg _ e).trans (hl j).symm))
        obtain ⟨m, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by
          have := Fintype.card_le_of_injective l hinj
          simp only [Fintype.card_fin] at this
          omega⟩
        obtain ⟨σ, h'⟩ := Equiv.Perm.exists_extending_pair l (Fin.natAdd m) hinj
          (Fin.natAdd_injective _ _)
        have h0 (i : Fin 3) : (D.relabelLegs σ).pair (.inl (Fin.last n, i)) =
            .inr (Fin.natAdd m i) := by
          rw [← h']
          exact (pair_relabelLegs σ D (.inl (Fin.last n, i))).trans (congrArg _ (hl i))
        have h1 (i : Fin 3) : (D.relabelLegs σ).pair (.inr (Fin.natAdd m i)) =
            .inl (Fin.last n, i) := ((D.relabelLegs σ).pair_eq_iff.1 (h0 i)).symm
        refine step (n := n) (n' := 1) (m := m) (m' := 3) D hD σ ?_ (fun D' => ih m (by omega) D')
          fun E hE => ?_
        · rintro (⟨v, i⟩ | i)
          · obtain rfl := Subsingleton.elim v 0
            exact ⟨.inr i, h0 i⟩
          · exact ⟨.inl (0, i), h1 i⟩
        · convert tripod
          ext z
          rcases z with ⟨v, i⟩ | i
          · obtain rfl := Subsingleton.elim v 0
            exact Sum.inr_injective ((unionHalfEdges n m 1 3).injective ((hE _).symm.trans (h0 i)))
          · exact Sum.inr_injective ((unionHalfEdges n m 1 3).injective ((hE _).symm.trans (h1 i)))
  induction hN : (Finset.univ.filter fun u => ∃ v, D.pair (.inl u) = .inl v).card using
    Nat.strong_induction_on generalizing m with
  | _ N ih =>
    by_cases hD : ∀ x y, D.pair (.inl x) ≠ .inl y
    · exact base _ D hD
    · push Not at hD
      obtain ⟨x, y, hxy⟩ := hD
      exact cut D x y hxy (ih _ (hN ▸ D.card_inner_cutAt_lt hxy) _ rfl)

end Cut

end Diagram

end Jacobi

namespace LieSuperalgebraB

open Jacobi Jacobi.Diagram

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L}

/-- **Disjoint unions.** The tensor of the disjoint union of two diagrams is the product of their
tensors. -/
theorem tensorCoeff_sum (h : g.IsMetrized B) (b : g.HomogeneousBasis ι) {n m n' m' : ℕ}
    (D : Diagram (Fin n) (Fin m)) (E : Diagram (Fin n') (Fin m')) (a : Fin m → ι)
    (a' : Fin m' → ι) :
    g.tensorCoeff B b (((D.sum E).relabel finSumFinEquiv).relabelLegs finSumFinEquiv)
      (Fin.append a a') = g.tensorCoeff B b D a * g.tensorCoeff B b E a' :=
  superStateSum_sum b.degree (casimirMatrix B b.basis)
    (fun i j k => -B (g.bracket (b.basis i) (b.basis j)) (b.basis k))
    (fun _ _ hij => casimirMatrix_eq_zero h b.mem_part (h.isUnit_det_toMatrix b.basis) hij)
    (fun i j => casimirMatrix_symm h b.mem_part (h.isUnit_det_toMatrix b.basis) i j)
    (fun _ _ _ hijk => structure_eq_zero h b.mem_part hijk) D E a a'

/-- **Cutting an edge.** If the edge of the half-edge `x` is cut, the tensor of the diagram is the
contraction with the form of the tensor of the new diagram at its two new legs. -/
theorem tensorCoeff_eq_sum_cutAt (h : g.IsMetrized B) (b : g.HomogeneousBasis ι) {n m : ℕ}
    (D : Diagram (Fin n) (Fin m)) (x : HalfEdge (Fin n) (Fin m)) (a : Fin m → ι) :
    g.tensorCoeff B b D a = ∑ i, ∑ j, B (b.basis i) (b.basis j) *
      g.tensorCoeff B b (D.cutAt x) (Fin.append a ![i, j]) := by
  have hG := h.isUnit_det_toMatrix b.basis
  have hβ (u w : ι) : ∑ i, ∑ j, B (b.basis i) (b.basis j) *
      (casimirMatrix B b.basis u i * casimirMatrix B b.basis j w) =
        casimirMatrix B b.basis u w := by
    rw [Finset.sum_comm]
    have e (j : ι) : ∑ i, B (b.basis i) (b.basis j) *
        (casimirMatrix B b.basis u i * casimirMatrix B b.basis j w) =
        (if u = j then 1 else 0) * casimirMatrix B b.basis j w := by
      rw [← sum_casimirMatrix_mul_form_basis b.basis hG, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp_rw [e]
    simp
  exact (sum_superStateSum_append b.degree (casimirMatrix B b.basis)
    (fun i j k => -B (g.bracket (b.basis i) (b.basis j)) (b.basis k)) (D.cutAt x) D
    (D.cutAt_pair_zero x) (D.cutAt_pair_one x) rfl (fun u hu hu' => D.cutAt_pair_inl hu hu')
    (fun _ _ hij => casimirMatrix_eq_zero h b.mem_part hG hij)
    (fun i j => casimirMatrix_symm h b.mem_part hG i j)
    (fun _ _ hij => form_basis_eq_zero h b.mem_part hij) hβ a).symm

/-- **The construction by cutting.** For a metrized Lie superalgebra there is only one way to give
every Jacobi diagram a tensor, in the coordinates of a homogeneous basis, by the following rules:
* a chord has the Casimir tensor of the form and a tripod minus the tensor of the bracket,
* a disjoint union has the product of the tensors,
* if two neighbouring legs are exchanged, so are their factors, with the sign of the degrees,
* if an edge between two vertices is cut, the tensor of the diagram is that of the cut diagram,
  contracted with the form at the two new legs. -/
theorem eq_tensorCoeff (h : g.IsMetrized B) (b : g.HomogeneousBasis ι)
    {T : ∀ {n m : ℕ}, Diagram (Fin n) (Fin m) → (Fin m → ι) → K}
    (empty : ∀ (D : Diagram (Fin 0) (Fin 0)) a, T D a = 1)
    (chord : ∀ (D : Diagram (Fin 0) (Fin 2)) a, T D a = casimirMatrix B b.basis (a 0) (a 1))
    (tripod : ∀ a, T tripod a =
      ksgn K (b.degree (a 0)) (b.degree (a 1)) * ksgn K (b.degree (a 0)) (b.degree (a 2)) *
        ksgn K (b.degree (a 1)) (b.degree (a 2)) *
        -B (g.bracket (dualVec B b.basis (a 0)) (dualVec B b.basis (a 1)))
          (dualVec B b.basis (a 2)))
    (union : ∀ {n m n' m' : ℕ} (D : Diagram (Fin n) (Fin m)) (E : Diagram (Fin n') (Fin m')) a a',
      T (((D.sum E).relabel finSumFinEquiv).relabelLegs finSumFinEquiv) (Fin.append a a') =
        T D a * T E a')
    (legs : ∀ {n m : ℕ} (D : Diagram (Fin n) (Fin m)) (i j : Fin m), (j : ℕ) = i + 1 → ∀ a,
      T (D.relabelLegs (Equiv.swap i j)) a =
        ksgn K (b.degree (a i)) (b.degree (a j)) * T D (a ∘ Equiv.swap i j))
    (cut : ∀ {n m : ℕ} (D : Diagram (Fin n) (Fin m)) (x y : Fin n × Fin 3),
      D.pair (.inl x) = .inl y → ∀ a, T D a =
        ∑ i, ∑ j, B (b.basis i) (b.basis j) * T (D.cutAt (.inl x)) (Fin.append a ![i, j]))
    {n m : ℕ} (D : Diagram (Fin n) (Fin m)) : T D = g.tensorCoeff B b D := by
  have hG := h.isUnit_det_toMatrix b.basis
  induction D using induction_on_cutAt with
  | empty D =>
    funext a
    simp [empty, tensorCoeff, superStateSum, edgeWeight, Jacobi.Diagram.koszul]
  | chord D =>
    funext a
    rw [chord, tensorCoeff_of_isEmpty_fin_two]
  | tripod =>
    funext a
    rw [tripod, tensorCoeff_tripod h b hG]
  | union D E hD hE =>
    funext a
    rw [← Fin.append_castAdd_natAdd (f := a), union, tensorCoeff_sum h b, hD, hE]
  | legs D i j hij hD =>
    funext a
    rw [legs D i j hij, tensorCoeff_relabelLegs_swap h b hG D hij, hD]
  | cut D x y hxy hD =>
    funext a
    rw [cut D x y hxy, tensorCoeff_eq_sum_cutAt h b D (.inl x)]
    simp_rw [hD]

end LieSuperalgebraB
