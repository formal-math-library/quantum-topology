import Canon.Lemmas.FloerApplications.Signs.Triangle.Characters
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.Orientation.Torsor.Proofs.Duality

/-!
# The sign of a triple

Let a third family `c` of curves lie on the surface of a diagram with curves `a`, `b`.  A periodic
domain of `(a, b)` or of `(a, c)` is the difference of a lift off `a` and a lift off `b ∪ c` of its
dual map, and a domain of `(b, c)` is one of the constant map.  If such a difference is even up to
a constant, the map is a square up to homotopy: the domain of `(a, b)` dual to it is then even up
to a constant on the connected surface off `b`, less finitely many points.  So a homomorphism on
maps to the circle gives one sign of functions off the three families, which is its value on the
periodic domains of the first two kinds and one on the domains of the third.  By it the systems of
orientations of the pairs and of the triangles of a move are twisted together (Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, Lemma 8.7).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.Differences.exists_tripleSign`: the sign.
-/

open Set Function Manifold3 HeegaardFloer HeegaardFloer.HasChernPairing FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.Orientation
  FurtherProofs.DInvariant.FloerAnalysis.Orientation

open FarFloer.Signs (offTriple offTriple_subset exists_common_extension)

open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.Differences

open FurtherProofs.DInvariant

variable {M : Type} [TopologicalSpace M] {S : Type} [TopologicalSpace S] {d : ℕ}
  (ι : S → M) (a b c : Fin d → Circle → S)

/-- The function `F` off the three families is the difference of a lift of `θ` off the first
family and one off the other two. -/
def IsLiftDifference (θ : C(M, Circle))
    (F : ↥(offTriple (range ∘ a) (range ∘ b) (range ∘ c)) → ℤ) : Prop :=
  ∃ f f' : S → ℝ, ContinuousOn f (circleSet a)ᶜ ∧
    ContinuousOn f' (circleSet b ∪ circleSet c)ᶜ ∧
    (∀ p ∈ (circleSet a)ᶜ, θ (ι p) = Circle.exp (2 * π * f p)) ∧
    (∀ p ∈ (circleSet b ∪ circleSet c)ᶜ,
      θ (ι p) = Circle.exp (2 * π * f' p)) ∧
    ∀ p : ↥(offTriple (range ∘ a) (range ∘ b) (range ∘ c)), f p - f' p = F p

variable {ι a b c}

omit [TopologicalSpace S] in
/-- Membership off the three families. -/
theorem mem_offTriple_iff {p : S} :
    p ∈ offTriple (range ∘ a) (range ∘ b) (range ∘ c) ↔
      p ∈ (circleSet a)ᶜ ∧ p ∈ (circleSet b)ᶜ ∧ p ∈ (circleSet c)ᶜ := by
  simp only [offTriple, offCurves, curveUnion, circleSet, mem_inter_iff, mem_compl_iff, mem_union,
    mem_iUnion, comp_apply, not_or, not_exists]
  tauto

/-- The image of the surface off some circles. -/
theorem image_compl_circleSet {H₁ H₂ : Set M} (hι : Topology.IsEmbedding ι)
    (hrange : range ι = H₁ ∩ H₂) {n : ℕ} (e : Fin n → Circle → S) :
    ι '' (circleSet e)ᶜ = (H₁ ∩ H₂) \ circleSet fun i => ι ∘ e i := by
  rw [compl_eq_univ_sdiff, image_sdiff hι.injective, image_univ, hrange, circleSet_comp]

/-- The differences of lifts multiply. -/
theorem IsLiftDifference.mul {θ θ' : C(M, Circle)} {F F'}
    (h : IsLiftDifference ι a b c θ F) (h' : IsLiftDifference ι a b c θ' F') :
    IsLiftDifference ι a b c (θ * θ') (F + F') := by
  obtain ⟨f, g, hf, hg, ef, eg, e⟩ := h
  obtain ⟨f', g', hf', hg', ef', eg', e'⟩ := h'
  refine ⟨f + f', g + g', hf.add hf', hg.add hg', fun p hp => ?_, fun p hp => ?_, fun p => ?_⟩
  · rw [Pi.add_apply, mul_add, Circle.exp_add, ← ef p hp, ← ef' p hp]
    rfl
  · rw [Pi.add_apply, mul_add, Circle.exp_add, ← eg p hp, ← eg' p hp]
    rfl
  · simp only [Pi.add_apply, Int.cast_add]
    linarith [e p, e' p]

/-- The inverse map has the opposite differences. -/
theorem IsLiftDifference.inv {θ : C(M, Circle)} {F} (h : IsLiftDifference ι a b c θ F) :
    IsLiftDifference ι a b c θ⁻¹ (-F) := by
  obtain ⟨f, g, hf, hg, ef, eg, e⟩ := h
  refine ⟨-f, -g, hf.neg, hg.neg, fun p hp => ?_, fun p hp => ?_, fun p => ?_⟩
  · rw [Pi.neg_apply, mul_neg, Circle.exp_neg, ← ef p hp]
    rfl
  · rw [Pi.neg_apply, mul_neg, Circle.exp_neg, ← eg p hp]
    rfl
  · simp only [Pi.neg_apply, Int.cast_neg]
    linarith [e p]

/-- A constant is a difference of lifts of one. -/
theorem isLiftDifference_const (k : ℤ) : IsLiftDifference ι a b c 1 fun _ => k := by
  refine ⟨fun _ => k, fun _ => 0, continuousOn_const, continuousOn_const, fun p _ => ?_,
    fun p _ => ?_, fun p => sub_zero _⟩
  · rw [ContinuousMap.one_apply, Circle.exp_eq_one.2 ⟨k, by ring⟩]
  · rw [ContinuousMap.one_apply, mul_zero, Circle.exp_zero]

variable [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

section Heegaard

variable (o : Manifold.Orientation (𝓡 3) M) {H₁ H₂ : Set M} {g : ℕ} {w : Fin 1 → M}
  {a b c : Fin (g + 1 - 1) → Circle → S} (hι : Topology.IsEmbedding ι)
  (hrange : range ι = H₁ ∩ H₂)
  (hD : IsPointedHeegaardDiagram g 1 H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) w)

include o hι hrange hD

omit [RiemannSurface S] [Nonempty S] in
/-- **A difference of lifts that is even up to a constant has sign one.** -/
theorem map_eq_one_of_even (ha : ∀ i, IsClosed (range (a i))) (hb : ∀ i, IsClosed (range (b i)))
    (hclosed : ∀ i, IsClosed (range (c i))) (hfin : (circleSet a ∩ circleSet c).Finite)
    (δ : C(M, Circle) →* ℤˣ)
    {θ : C(M, Circle)} {F} (h : IsLiftDifference ι a b c θ F) {k : ℤ}
    (hk : ∀ p, (2 : ℤ) ∣ F p - k) : δ θ = 1 := by
  classical
  obtain ⟨f, f', hf, hf', ef, ef', e⟩ := h
  have hwmem := hD.basepoint_mem 0
  obtain ⟨z, hzw⟩ : ∃ z, ι z = w 0 := by
    have h : w 0 ∈ range ι := hrange ▸ hwmem.1
    exact h
  obtain ⟨φ, hφ, hdual⟩ := exists_isPeriodicDomain_isDual o hD θ
  obtain ⟨p₁, p₂, hp₁, hp₂, e₁, e₂, e₁₂⟩ := SpinAdmissible.exists_surface_lifts hdual
  have hA : MapsTo ι (circleSet a)ᶜ
      ((H₁ ∩ H₂) \ circleSet fun i => ι ∘ a i) :=
    fun p hp => image_compl_circleSet hι hrange a ▸ mem_image_of_mem _ hp
  have hB : MapsTo ι (circleSet b)ᶜ
      ((H₁ ∩ H₂) \ circleSet fun i => ι ∘ b i) :=
    fun p hp => image_compl_circleSet hι hrange b ▸ mem_image_of_mem _ hp
  have hq₁ : ContinuousOn (p₁ ∘ ι) (circleSet a)ᶜ :=
    hp₁.comp hι.continuous.continuousOn hA
  have hq₂ : ContinuousOn (p₂ ∘ ι) (circleSet b)ᶜ :=
    hp₂.comp hι.continuous.continuousOn hB
  have hval : ∀ p, p ∈ (circleSet a)ᶜ → p ∈ (circleSet b)ᶜ →
      p₁ (ι p) - p₂ (ι p) = φ (ι p) := fun p ha hb =>
    e₁₂ _ ⟨(hA ha).1, fun h => h.elim (hA ha).2 (hB hb).2⟩
  have hz : z ∉ circleSet a ∧ z ∉ circleSet b := by
    refine ⟨fun h => hwmem.2 (Or.inl ?_), fun h => hwmem.2 (Or.inr ?_)⟩ <;>
    · rw [← hzw, circleSet_comp]
      exact mem_image_of_mem _ h
  -- the two lifts off the first family differ by a constant
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ p ∈ (circleSet a)ᶜ, p₁ (ι p) - f p = m := by
    have hc : IsPreconnected (circleSet a)ᶜ := by
      refine hι.isInducing.isPreconnected_image.1 ?_
      rw [image_compl_circleSet hι hrange]
      exact hD.isHeegaardDiagram.lower_connected.isPreconnected
    have hint : ∀ p ∈ (circleSet a)ᶜ, ∃ m : ℤ, p₁ (ι p) - f p = m := fun p hp =>
      SpinAdmissible.exists_int_of_exp_eq
        ((e₁ _ (hA hp)).symm.trans (congrArg Subtype.val (ef p hp)))
    obtain ⟨m, hm⟩ := hint _ hz.1
    exact ⟨m, fun p hp => (SpinAdmissible.eq_of_isPreconnected_of_intValued hc
      (hq₁.sub hf) hint hp hz.1).trans hm⟩
  -- those off the second differ by a locally constant integer off the third
  have hX : ∀ p, p ∈ (circleSet b ∪ circleSet c)ᶜ ↔
      p ∈ (circleSet b)ᶜ ∧ p ∈ (circleSet c)ᶜ := fun p => by simp
  have hn' : ∀ p, ∃ n : ℤ, p ∈ (circleSet b ∪ circleSet c)ᶜ →
      p₂ (ι p) - f' p = n := fun p => by
    by_cases hp : p ∈ (circleSet b ∪ circleSet c)ᶜ
    · obtain ⟨n, hn⟩ := SpinAdmissible.exists_int_of_exp_eq
        ((e₂ _ (hB ((hX p).1 hp).1)).symm.trans (congrArg Subtype.val (ef' p hp)))
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose n hn using hn'
  -- the parity of the domain off the second family and finitely many points
  let g : S → ZMod 2 := fun p =>
    if p ∈ circleSet a then ((k + m - n p : ℤ) : ZMod 2)
      else ((φ (ι p) : ℤ) : ZMod 2)
  have : T2Space S := hι.t2Space
  have hao : IsOpen (circleSet a)ᶜ := (isClosed_iUnion_of_finite ha).isOpen_compl
  have hbo : IsOpen (circleSet b)ᶜ := (isClosed_iUnion_of_finite hb).isOpen_compl
  have hco : IsOpen (circleSet c)ᶜ := (isClosed_iUnion_of_finite hclosed).isOpen_compl
  have hcast : ∀ {s : Set S} {u : S → ℤ},
      ContinuousOn (fun p => (u p : ℝ)) s → ContinuousOn (fun p => ((u p : ℤ) : ZMod 2)) s :=
    fun h => (continuous_of_discreteTopology (f := fun i : ℤ => (i : ZMod 2))).comp_continuousOn
      (Int.isClosedEmbedding_coe_real.isEmbedding.isInducing.continuousOn_iff.2 h)
  have hφA : ContinuousOn g ((circleSet a)ᶜ ∩ (circleSet b)ᶜ) := by
    refine (hcast (u := fun p => φ (ι p)) ?_).congr fun p hp => if_neg hp.1
    exact ((hq₁.mono inter_subset_left).sub (hq₂.mono inter_subset_right)).congr
      fun p hp => (hval p hp.1 hp.2).symm
  have hagree : ∀ p ∈ (circleSet b ∪ circleSet c)ᶜ,
      g p = ((k + m - n p : ℤ) : ZMod 2) := fun p hp => by
    by_cases hpa : p ∈ circleSet a
    · exact if_pos hpa
    refine (if_neg hpa).trans ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).2 ?_)
    obtain ⟨hpb, hpc⟩ := (hX p).1 hp
    have hpU : p ∈ offTriple (range ∘ a) (range ∘ b) (range ∘ c) :=
      mem_offTriple_iff.2 ⟨hpa, hpb, hpc⟩
    obtain ⟨q, hq⟩ := hk ⟨p, hpU⟩
    have h' : φ (ι p) = F ⟨p, hpU⟩ + m - n p := Int.cast_injective (α := ℝ) <| by
      push_cast
      linarith [hval p hpa hpb, hm p hpa, hn p hp, e ⟨p, hpU⟩]
    exact ⟨-q, by push_cast; omega⟩
  have hgX : ContinuousOn g (circleSet b ∪ circleSet c)ᶜ := by
    refine ContinuousOn.congr (hcast (u := fun p => k + m - n p) ?_) hagree
    exact ((continuousOn_const (c := ((k + m : ℤ) : ℝ))).sub
      ((hq₂.mono fun p hp => ((hX p).1 hp).1).sub hf')).congr fun p hp => by
        simp only [comp_apply, Pi.sub_apply]
        push_cast
        linarith [hn p hp]
  have hgW : ContinuousOn g ((circleSet b)ᶜ \ (circleSet a ∩ circleSet c)) := by
    intro p ⟨hpb, hp⟩
    by_cases hpa : p ∈ circleSet a
    · have hpX := (hX p).2 ⟨hpb, fun h => hp ⟨hpa, h⟩⟩
      exact (hgX.continuousAt
        ((compl_union _ _ ▸ hbo.inter hco).mem_nhds hpX)).continuousWithinAt
    · exact (hφA.continuousAt ((hao.inter hbo).mem_nhds ⟨hpa, hpb⟩)).continuousWithinAt
  have hW : IsPreconnected ((circleSet b)ᶜ \ (circleSet a ∩ circleSet c)) := by
    refine Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
      (Module.one_lt_rank_of_one_lt_finrank (by simp)) hbo ?_
      (fun x _ => BoundarylessManifold.isInteriorPoint) hfin
    refine hι.isInducing.isPreconnected_image.1 ?_
    rw [image_compl_circleSet hι hrange]
    exact hD.isHeegaardDiagram.upper_connected.isPreconnected
  -- the domain is twice a periodic one
  have heven : ∀ y ∈ (H₁ ∩ H₂) \ (circleSet (fun i => ι ∘ a i) ∪
      circleSet fun i => ι ∘ b i), φ y = 2 * (φ y / 2) := by
    intro y hy
    obtain ⟨p, rfl⟩ : y ∈ range ι := hrange ▸ hy.1
    have hp : p ∉ circleSet a ∧ p ∉ circleSet b := by
      refine ⟨fun h => hy.2 (Or.inl ?_), fun h => hy.2 (Or.inr ?_)⟩ <;>
      · rw [circleSet_comp]
        exact mem_image_of_mem _ h
    have h := hW.constant hgW ⟨hp.2, fun h => hp.1 h.1⟩ ⟨hz.2, fun h => hz.1 h.1⟩
    simp only [g, if_neg hp.1, if_neg hz.1, hφ.2.1 (ι z) hzw,
      Int.cast_zero] at h
    exact (Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h)).symm
  have hH : IsPeriodicDomain (H₁ ∩ H₂)
      (circleSet fun i => ι ∘ a i) (circleSet fun i => ι ∘ b i)
      {w 0} fun y => φ y / 2 := by
    refine ⟨fun x hx y hy => congrArg (· / 2) (hφ.1 x hx y hy), fun y hy => ?_,
      fun p hp c' hc' q hq => ?_⟩
    · show φ y / 2 = 0
      rw [hφ.2.1 y hy, Int.zero_ediv]
    · have h := hφ.2.2 p hp c' hc' q hq
      rw [Finset.sum_congr rfl fun j _ => show (-1 : ℤ) ^ j.val * φ (q j) =
          2 * ((-1) ^ j.val * (φ (q j) / 2)) by
        rw [mul_left_comm, ← heven (q j) (cornerSet_subset_diff hc' j (hq j))],
        ← Finset.mul_sum] at h
      linarith
  obtain ⟨η, hη⟩ := exists_isDual_of_isPeriodicDomain o hD hH
  obtain ⟨r, hr, her⟩ := SpinAdmissible.exists_lift_of_isDual hD
    (θ' := fun y => ((η * η) y : ℂ)) (by fun_prop) (by fun_prop) (fun x => Circle.norm_coe _)
    (fun x => Circle.norm_coe _) hdual
    (isDual_congr (isDual_mul o hD hη hη) fun y hy => (heven y hy).trans (two_mul _))
  let u : C(M, Circle) := ⟨fun x => Circle.exp (π * r x), by fun_prop⟩
  have hu : θ = η * η * (u * u) := ContinuousMap.ext fun x => Subtype.ext (by
    rw [her x]
    simp only [u, ContinuousMap.mul_apply, ContinuousMap.coe_mk, Circle.coe_mul, Circle.coe_exp,
      ← Complex.exp_add]
    push_cast
    ring_nf)
  simp only [hu, map_mul, Int.units_mul_self, mul_one]

/-- **The sign of a triple**: a multiplicative sign of functions off the three families, one on
constants, the homomorphism on the domains dual to a map for the first pair and for the outer
pair, and one on the domains of the last pair. -/
theorem exists_tripleSign (ha : ∀ i, IsClosed (range (a i))) (hb : ∀ i, IsClosed (range (b i)))
    (hclosed : ∀ i, IsClosed (range (c i)))
    (hfin : (circleSet a ∩ circleSet c).Finite) (δ : C(M, Circle) →* ℤˣ) :
    ∃ G : (↥(offTriple (range ∘ a) (range ∘ b) (range ∘ c)) → ℤ) → ℤˣ,
      (∀ f h, G (f + h) = G f * G h) ∧ (∀ k : ℤ, G (fun _ => k) = 1) ∧
      (∀ (P : M → ℤ) (θ : C(M, Circle)), IsDual H₁ H₂
          (fun i => ι ∘ a i) (fun i => ι ∘ b i) P
          (fun y => (θ y : ℂ)) → G (fun p => P (ι p)) = δ θ) ∧
      (∀ (P : M → ℤ) (θ : C(M, Circle)), IsDual H₁ H₂
          (fun i => ι ∘ a i) (fun i => ι ∘ c i) P
          (fun y => (θ y : ℂ)) → G (fun p => P (ι p)) = δ θ) ∧
      ∀ ⦃x y : ↥(torus (range ∘ b) ∩ torus (range ∘ c))⦄
        (φ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c))
          (x : SymmetricProductSpace S (g + 1 - 1)) y)
        (F : S → ℤ), IsDomain (range ∘ b) (range ∘ c) φ F →
          G (fun p => F p) = 1 := by
  classical
  let A : AddSubgroup (↥(offTriple (range ∘ a) (range ∘ b) (range ∘ c)) → ℤ) :=
    { carrier := {F | ∃ θ, IsLiftDifference ι a b c θ F}
      add_mem' := fun ⟨θ, h⟩ ⟨θ', h'⟩ => ⟨θ * θ', h.mul h'⟩
      zero_mem' := ⟨1, isLiftDifference_const 0⟩
      neg_mem' := fun ⟨θ, h⟩ => ⟨θ⁻¹, h.inv⟩ }
  choose τ hτ using fun F : A => F.2
  have heq : ∀ {θ θ' : C(M, Circle)} {F F'} (k : ℤ), IsLiftDifference ι a b c θ F →
      IsLiftDifference ι a b c θ' F' → (∀ p, (2 : ℤ) ∣ F p - F' p - k) → δ θ = δ θ' := by
    intro θ θ' F F' k h h' hd
    have := map_eq_one_of_even o hι hrange hD ha hb hclosed hfin δ (h.mul h'.inv) (k := k)
      fun p => by simpa [sub_eq_add_neg] using hd p
    rwa [map_mul, map_inv, mul_inv_eq_one] at this
  have hwd : ∀ (F : A) (θ : C(M, Circle)), IsLiftDifference ι a b c θ F.1 → δ (τ F) = δ θ :=
    fun F θ h => heq 0 (hτ F) h fun p => by simp
  have hmul : ∀ F F' : A, δ (τ (F + F')) = δ (τ F) * δ (τ F') := fun F F' => by
    rw [← map_mul]
    exact hwd _ _ ((hτ F).mul (hτ F'))
  obtain ⟨G, hG, hG1, hGA, -⟩ := exists_common_extension A A (fun F => δ (τ F))
    (fun F => δ (τ F)) hmul hmul fun F F' k hd => heq k (hτ F) (hτ F') hd
  have hval : ∀ {θ : C(M, Circle)} {F}, IsLiftDifference ι a b c θ F → G F = δ θ := fun {θ F} h =>
    (hGA ⟨F, θ, h⟩).trans (hwd ⟨F, θ, h⟩ θ h)
  -- the lifts of a dual map for either pair
  have hpair : ∀ (e : Fin (g + 1 - 1) → Circle → S),
      (circleSet b ∪ circleSet c)ᶜ ⊆ (circleSet e)ᶜ → ∀ (P : M → ℤ) (θ : C(M, Circle)),
      IsDual H₁ H₂ (fun i => ι ∘ a i)
        (fun i => ι ∘ e i) P (fun y => (θ y : ℂ)) →
      G (fun p => P (ι p)) = δ θ := by
    intro e he P θ h
    obtain ⟨f₁, f₂, hf₁, hf₂, e₁, e₂, e₁₂⟩ := SpinAdmissible.exists_surface_lifts h
    have hA : MapsTo ι (circleSet a)ᶜ
        ((H₁ ∩ H₂) \ circleSet fun i => ι ∘ a i) :=
      fun p hp => image_compl_circleSet hι hrange a ▸ mem_image_of_mem _ hp
    have hE : MapsTo ι (circleSet b ∪ circleSet c)ᶜ
        ((H₁ ∩ H₂) \ circleSet fun i => ι ∘ e i) :=
      fun p hp => image_compl_circleSet hι hrange e ▸ mem_image_of_mem _ (he hp)
    refine hval ⟨f₁ ∘ ι, f₂ ∘ ι, hf₁.comp hι.continuous.continuousOn hA,
      hf₂.comp hι.continuous.continuousOn hE, fun p hp => Circle.ext (e₁ _ (hA hp)),
      fun p hp => Circle.ext (e₂ _ (hE hp)), fun p => ?_⟩
    obtain ⟨ha, hb, hc⟩ := mem_offTriple_iff.1 p.2
    have hp : p.1 ∈ (circleSet b ∪ circleSet c)ᶜ := fun h => h.elim hb hc
    exact e₁₂ _ ⟨(hA ha).1, fun h => h.elim (hA ha).2 (hE hp).2⟩
  refine ⟨G, hG, hG1, hpair b (compl_subset_compl.2 subset_union_left),
    hpair c (compl_subset_compl.2 subset_union_right), fun x y φ F hF => ?_⟩
  have : T2Space S := hι.t2Space
  have hbc : ∀ k, IsClosed ((range ∘ b) k) := hb
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hoff : offCurves (range ∘ b) (range ∘ c) = (circleSet b ∪ circleSet c)ᶜ := rfl
  refine (hval (θ := 1) ⟨fun _ => 0, fun p => -(F p : ℝ), continuousOn_const, fun p hp => ?_,
    fun p _ => by simp, fun p _ => ?_, fun p => by simp⟩).trans (map_one δ)
  · rw [← hoff] at hp
    refine ((continuousAt_const (y := -(F p : ℝ))).congr ?_).continuousWithinAt
    filter_upwards [((isOpen_offCurves hbc hclosed).connectedComponentIn).mem_nhds
      (mem_connectedComponentIn hp)] with q hq
    rw [hF.eq_of_mem_connectedComponentIn hbc hclosed hp hq]
  · rw [ContinuousMap.one_apply, Circle.exp_eq_one.2 ⟨-F p, by push_cast; ring⟩]

end Heegaard

/-- **The sign of a triple on a placed diagram with one basepoint**, the number of circles
given apart. -/
theorem exists_tripleSign_of_eq (o : Manifold.Orientation (𝓡 3) M) {H₁ H₂ : Set M} {g k : ℕ}
    (hk : k = 1) (e : g + k - 1 = d) {w : Fin k → M} (hι : Topology.IsEmbedding ι)
    (hrange : range ι = H₁ ∩ H₂)
    (hD : IsPointedHeegaardDiagram g k H₁ H₂ (fun i => ι ∘ a (Fin.cast e i))
      (fun i => ι ∘ b (Fin.cast e i)) w)
    (ha : ∀ i, IsClosed (range (a i))) (hb : ∀ i, IsClosed (range (b i)))
    (hc : ∀ i, IsClosed (range (c i))) (hfin : (circleSet a ∩ circleSet c).Finite)
    (δ : C(M, Circle) →* ℤˣ) :
    ∃ G : (↥(offTriple (range ∘ a) (range ∘ b) (range ∘ c)) → ℤ) → ℤˣ,
      (∀ f h, G (f + h) = G f * G h) ∧ (∀ n : ℤ, G (fun _ => n) = 1) ∧
      (∀ (P : M → ℤ) (θ : C(M, Circle)), IsDual H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i) P
          (fun y => (θ y : ℂ)) → G (fun p => P (ι p)) = δ θ) ∧
      (∀ (P : M → ℤ) (θ : C(M, Circle)), IsDual H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ c i) P
          (fun y => (θ y : ℂ)) → G (fun p => P (ι p)) = δ θ) ∧
      ∀ ⦃x y : ↥(torus (range ∘ b) ∩ torus (range ∘ c))⦄
        (φ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c))
          (x : SymmetricProductSpace S d) y)
        (F : S → ℤ), IsDomain (range ∘ b) (range ∘ c) φ F → G (fun p => F p) = 1 := by
  subst hk e
  exact exists_tripleSign o hι hrange hD ha hb hc hfin δ

end FurtherProofs.DInvariant.FloerTheory.Differences

end
