/-
The first Chern class of the relative structure of a generator.
-/
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.DualLift
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.SmallPush
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.CarriedPairing
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.ClosestClass
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.PushedPeriodic
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.TorsionIndex

/-!
# The first Chern class of a relative structure

Let a class of triangles lead from a generator `x` of a marked diagram to a generator `y` of the
zero surgery with torsion.  Then the first Chern class of the relative structure of `x` is on the
capped Seifert surface twice the difference of the multiplicities of the class of triangles at the
two basepoints.

The value at a generator is the Euler measure of the domain of the surface plus twice its point
measure, and the point measure is the mean of the values of the domain at two opposite small pushes
of the generator.  A map to the circle that is dual to the domain has lifts off the lower circles
and off the circles of the surgery whose difference is the domain, and it turns once along the
meridian.

## Main results

* `FurtherNotions.KnotFloer.hasChernPairing_of_triangles`: the value from two triangles.
* `FurtherNotions.KnotFloer.HasRelativeClass.hasChernPairing`: the value at a relative structure.
-/

open scoped Topology Real Manifold ContDiff ComplexConjugate
open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis Manifold3
open FloerAnalysis.Surgery (IsCircleLift)

noncomputable section

namespace FurtherNotions.KnotFloer

section Lifts

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface}

/-- A value of the first Chern class comes with a map to the circle that has on a carried surface
real lifts off the circles of the two families. -/
theorem exists_lifts_of_hasChernPairing {n : ℕ} {a c : Fin n → Circle → S}
    (hA : (range fun i => range (e ∘ a i)) = range (range ∘ D.lower))
    (hC : (range fun i => range (e ∘ c i)) = range (range ∘ D.upper)) {P : Y → ℤ}
    {s : Manifold.VectorFieldClass (𝓡 3) Y} {K : ℤ}
    (h : HasChernPairing o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) P s K) :
    ∃ (u : C(S, Circle)) (f₁ f₂ : S → ℝ), ContinuousOn f₁ (circleSet a)ᶜ ∧
      ContinuousOn f₂ (circleSet c)ᶜ ∧ (∀ p ∉ circleSet a, u p = Circle.exp (2 * π * f₁ p)) ∧
      (∀ p ∉ circleSet c, u p = Circle.exp (2 * π * f₂ p)) ∧
      ∀ p ∉ circleSet a ∪ circleSet c, f₁ p - f₂ p = P (D.inclusion (e p)) := by
  obtain ⟨-, -, -, -, θ, -, -, -, hθ, hθ1, hd, -⟩ := h
  have hι := D.isDiagram.complexStructure
  obtain ⟨f₁, f₂, hf₁, hf₂, e₁, e₂, ef⟩ := SpinAdmissible.exists_surface_lifts hd
  have hmem : ∀ {b : Fin n → Circle → S} {b' : Fin (D.genus + 1 - 1) → Circle → D.Surface},
      (range fun i => range (e ∘ b i)) = range (range ∘ b') → ∀ {p}, p ∉ circleSet b →
        D.inclusion (e p) ∈ (D.lowerBody ∩ D.upperBody) \
          circleSet fun i => D.inclusion ∘ b' i := fun {b b'} hb {p} hp =>
    ⟨hι.range_eq ▸ mem_range_self _, fun h => by
      obtain ⟨i, t, ht⟩ := mem_iUnion.1 h
      have hi : range (b' i) ∈ range fun i => range (e ∘ b i) := hb ▸ mem_range_self i
      obtain ⟨k, hk⟩ := hi
      have hp' : e p ∈ range (e ∘ b k) := by
        rw [show range (e ∘ b k) = range (b' i) from hk, ← hι.isEmbedding.injective ht]
        exact mem_range_self t
      obtain ⟨r, hr⟩ := hp'
      exact hp (mem_iUnion.2 ⟨k, r, e.injective hr⟩)⟩
  have hcont : Continuous fun p => D.inclusion (e p) :=
    hι.isEmbedding.continuous.comp e.continuous
  refine ⟨⟨fun p => ⟨θ (D.inclusion (e p)), mem_sphere_zero_iff_norm.2 (hθ1 _)⟩,
    (hθ.continuous.comp hcont).subtype_mk _⟩, fun p => f₁ (D.inclusion (e p)),
    fun p => f₂ (D.inclusion (e p)), hf₁.comp hcont.continuousOn fun p hp => hmem hA hp,
    hf₂.comp hcont.continuousOn fun p hp => hmem hC hp, fun p hp => Circle.ext (e₁ _ (hmem hA hp)),
    fun p hp => Circle.ext (e₂ _ (hmem hC hp)), fun p hp => ef _ ⟨(hmem hA fun h => hp (.inl h)).1,
      fun h => h.elim (hmem hA fun h => hp (.inl h)).2 (hmem hC fun h => hp (.inr h)).2⟩⟩

variable [RiemannSurface S] [Nonempty S] {d : ℕ} {a b c : Fin d → Circle → S} {w z : S}
  {i j : Fin d} {Q : S → ℤ}

/-- **The degree along the meridian** of a map that is dual to the domain of the surface. -/
theorem IsZeroSurgeryTriple.degree_meridian (h : IsZeroSurgeryTriple a b c w z i j Q)
    {s₀ t₀ : Circle} (hst : b i s₀ = c j t₀) {u : C(S, Circle)} {f₁ f₂ : S → ℝ}
    (hf₁ : ContinuousOn f₁ (circleSet a)ᶜ) (hf₂ : ContinuousOn f₂ (circleSet c)ᶜ)
    (e₁ : ∀ p ∉ circleSet a, u p = Circle.exp (2 * π * f₁ p))
    (e₂ : ∀ p ∉ circleSet c, u p = Circle.exp (2 * π * f₂ p))
    (ef : ∀ p ∉ circleSet a ∪ circleSet c, f₁ p - f₂ p = Q p) :
    Circle.degree (u.comp ⟨b i, h.isCurveFamily_middle.continuous i⟩) =
      -crossingSign (b i) (c j) s₀ t₀ := by
  obtain ⟨-, ha, -, hc, -, -, hbc, habc⟩ := h.isTwoHandleTriple.1.1
  have hb := h.isCurveFamily_middle
  replace ha := ha.isCurveFamily
  replace hc := hc.isCurveFamily
  have hone : ∀ s, b i s ∈ circleSet c → s = s₀ := fun s hs => by
    obtain ⟨r, hr⟩ := Set.ncard_eq_one.1 h.ncard_eq_one
    obtain ⟨k, hk⟩ := mem_iUnion.1 hs
    obtain rfl : k = j := by_contra fun hkj => disjoint_left.1
      ((disjoint_of_meet_once h.isTwoHandleTriple.1.2 h.ncard_eq_one).1 k hkj) (mem_range_self s) hk
    have h₁ : b i s ∈ range (b i) ∩ range (c k) := ⟨mem_range_self s, hk⟩
    have h₂ : b i s₀ ∈ range (b i) ∩ range (c k) := ⟨mem_range_self s₀, t₀, hst.symm⟩
    rw [hr] at h₁ h₂
    exact hb.injective i (h₁.trans h₂.symm)
  have hoff : b i s₀ ∉ circleSet a := fun h =>
    (habc.subset ⟨⟨h, mem_iUnion.2 ⟨i, mem_range_self _⟩⟩, mem_iUnion.2 ⟨j, _, hst.symm⟩⟩ :)
  have hε := hbc i j s₀ t₀ hst
  obtain ⟨r, rfl⟩ := Circle.exp_surjective s₀
  obtain ⟨r', rfl⟩ := Circle.exp_surjective t₀
  have hclosed : ∀ {g : Fin d → Circle → S}, IsCurveFamily g → IsClosed (circleSet g) :=
    fun hg => isClosed_iUnion_of_finite hg.isClosed_range
  have hoffc : c j (Circle.exp r') ∉ otherCircles c (circleSet a) j := fun h => by
    rcases h with h | h
    · exact hoff (hst ▸ h)
    · obtain ⟨k, hk, hk'⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (hc.disjoint hk) hk' (mem_range_self _)
  have hcross := eventually_sub_eq_of_crossing (P := Q) (k := 1) (hc.injective j) (hc.contMDiff j)
    (hc.velocity_ne_zero j) (hb.contMDiff i) hst ?_ ?_ hε
  · refine degree_eq_of_crossing (hclosed ha) hf₁ hf₂ e₁ e₂ ef (hb.continuous i) hone hoff ?_
    simpa only [mul_one] using hcross
  · have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
    have hcl : IsClosed (otherCircles c (circleSet a) j) :=
      (hclosed ha).union ((Set.toFinite _).isClosed_biUnion fun k _ => hc.isClosed_range k)
    filter_upwards [hcl.isOpen_compl.mem_nhds hoffc] with q hq hqc
    have hqU : q ∈ univ \ (circleSet a ∪ circleSet c) := ⟨trivial, fun h => h.elim
      (fun h => hq (.inl h)) fun h => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 h
        by_cases hkj : k = j
        · exact hqc (hkj ▸ hk)
        · exact hq (.inr (mem_biUnion (x := k) hkj hk))⟩
    have hU : IsOpen (univ \ (circleSet a ∪ circleSet c)) :=
      isOpen_univ.sdiff ((hclosed ha).union (hclosed hc))
    filter_upwards [hU.connectedComponentIn.mem_nhds (_root_.mem_connectedComponentIn hqU)]
      with r hr
    exact h.isPeriodicDomain.1 q hqU r hr
  · filter_upwards [h.hasCircleJump (Circle.exp r') hoffc] with q hq
    simpa only [sidePoint, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using hq

/-- The third vertex of a class of triangles is on the first and the third subset. -/
theorem mem_inter_of_triangleClass {X : Type*} [TopologicalSpace X] {T₁ T₂ T₃ : Set X} {x y v : X}
    (ψ : TriangleClass T₁ T₂ T₃ x y v) : v ∈ T₁ ∩ T₃ := by
  obtain ⟨⟨f, -, -, hv, h₁, -, h₃⟩, -⟩ := Quot.exists_rep ψ
  have h := hv ⟨Complex.I, by simp⟩ rfl
  exact ⟨h ▸ h₁ _ (by simp) (by simp), h ▸ h₃ _ (by simp) (by simp) (by simp)⟩

/-- **The images of the third vertices of two triangles** under a map of the surface that is
homotopic to the identity and takes the circles off themselves. -/
theorem IsZeroSurgeryTriple.sum_comp_sub_of_triangles (h : IsZeroSurgeryTriple a b c w z i j Q)
    {u : C(S, Circle)} {f₁ f₂ : S → ℝ} (hf₁ : ContinuousOn f₁ (circleSet a)ᶜ)
    (hf₂ : ContinuousOn f₂ (circleSet c)ᶜ)
    (e₁ : ∀ p ∉ circleSet a, u p = Circle.exp (2 * π * f₁ p))
    (e₂ : ∀ p ∉ circleSet c, u p = Circle.exp (2 * π * f₂ p))
    (ef : ∀ p ∉ circleSet a ∪ circleSet c, f₁ p - f₂ p = Q p) {G : C(S, S)}
    (hG : (ContinuousMap.id S).Homotopic G) (hGa : ∀ p ∈ circleSet a, G p ∉ circleSet a)
    (hGc : ∀ p ∈ circleSet c, G p ∉ circleSet c) {x θ θ' : SymmetricProductSpace S d}
    {p q : Fin d → S} (φ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) θ θ')
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ
      (SymmetricProductSpace.mk p)}
    {ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ'
      (SymmetricProductSpace.mk q)}
    {nw nz k : ℤ} (hnw : IsTriangleMultiplicity w ψ nw) (hnz : IsTriangleMultiplicity z ψ nz)
    (hkw : IsTriangleMultiplicity w ψ' k) (hkz : IsTriangleMultiplicity z ψ' k) :
    ∑ k, Q (G (q k)) - ∑ k, Q (G (p k)) = nz - nw := by
  obtain ⟨s, t, -, hst, -⟩ := h.crosses
  have hT := h.isTwoHandleTriple.1.1
  have ha := hT.2.1.isCurveFamily
  have hb := h.isCurveFamily_middle
  have hc := hT.2.2.2.1.isCurveFamily
  obtain ⟨sa, ea, sc, ec, N, h₁, h₂, h₃, h₄, hN, hu⟩ :=
    h.exists_angles_of_triangles hst φ ψ ψ' hnw hnz hkw hkz
  have hlift : ∀ {g : Fin d → Circle → S}, IsCurveFamily g → ∀ {f : S → ℝ},
      ContinuousOn f (circleSet g)ᶜ → (∀ p ∉ circleSet g, u p = Circle.exp (2 * π * f p)) →
      (∀ p ∈ circleSet g, G p ∉ circleSet g) → ∀ k,
        IsCircleLift (u.comp G) (g k) fun t => 2 * π * f (G (g k (Circle.exp t))) := by
    intro g hg f hf he hGg k
    have hmem : ∀ t : ℝ, G (g k (Circle.exp t)) ∉ circleSet g := fun t =>
      hGg _ (mem_iUnion.2 ⟨k, mem_range_self _⟩)
    exact ⟨continuous_const.mul (hf.comp_continuous (G.continuous.comp
      ((hg.continuous k).comp Circle.exp.continuous)) hmem), fun t => (he _ (hmem t)).symm⟩
  have e := hu (u.comp G) _ _ (hlift ha hf₁ e₁ hGa) (hlift hc hf₂ e₂ hGc)
  -- the map turns along the meridian only
  have hdeg : ∀ k, N k * Circle.degree ((u.comp G).comp ⟨b k, hb.continuous k⟩) =
      if k = i then nw - nz else 0 := by
    intro k
    split_ifs with hk
    · subst hk
      have hhom : Circle.degree ((u.comp G).comp ⟨b k, hb.continuous k⟩) =
          Circle.degree (u.comp ⟨b k, hb.continuous k⟩) := Circle.degree_eq_of_homotopic
        (((ContinuousMap.Homotopic.refl u).comp hG.symm).comp (.refl _))
      have hε := hT.2.2.2.2.2.2.1 k j s t hst
      have hsq : crossingSign (b k) (c j) s t * crossingSign (b k) (c j) s t = 1 := by
        revert hε
        rw [crossingSign]
        rcases SignType.sign (starRingEnd ℂ (velocity (b k) s) * velocity (c j) t).im with _ | _ | _
        all_goals simp
      rw [hhom, h.degree_meridian hst hf₁ hf₂ e₁ e₂ ef, hN]
      linear_combination (nw - nz) * hsq
    · obtain ⟨l, κ, hκ⟩ := h.exists_degree_eq_mul hk
      have hl := hlift hc hf₂ e₂ hGc l
      rw [hκ, Circle.degree_eq_of_lift (f := (u.comp G).comp ⟨c l, hc.continuous l⟩) hl.1 hl.2
        (d := 0) (t := 0) (by simp), zero_mul, mul_zero]
  simp only [hdeg, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_sub_distrib] at e
  have hpts : ∀ (f : S → ℝ) {g : Fin d → Circle → S} {s : Fin d → ℝ} {r : Fin d → S},
      SymmetricProductSpace.mk (fun k => g k (Circle.exp (s k))) = SymmetricProductSpace.mk r →
        ∑ k, 2 * π * f (G (g k (Circle.exp (s k)))) = 2 * π * ∑ k, f (G (r k)) := by
    intro f g s r h
    rw [sum_eq_sum_points (fun p => 2 * π * f (G p)) h, Finset.mul_sum,
      ← sum_eq_sum_points (fun p => 2 * π * f (G p)) rfl]
  rw [hpts _ h₁, hpts _ h₂, hpts _ h₃, hpts _ h₄] at e
  have hval : ∀ {r : Fin d → S},
      SymmetricProductSpace.mk r ∈ torus (range ∘ a) ∩ torus (range ∘ c) →
        ∑ k, (Q (G (r k)) : ℝ) = ∑ k, f₁ (G (r k)) - ∑ k, f₂ (G (r k)) := fun {r} hr => by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => (ef _ fun h => ?_).symm
    have hk : r k ∈ SymmetricProductSpace.points (SymmetricProductSpace.mk r) :=
      SymmetricProductSpace.mem_points_mk.2 ⟨k, rfl⟩
    exact h.elim (hGa _ (Surgery.mem_circleSet_of_mem_torus hr.1 hk))
      (hGc _ (Surgery.mem_circleSet_of_mem_torus hr.2 hk))
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  suffices (∑ k, (Q (G (q k)) : ℝ)) - ∑ k, (Q (G (p k)) : ℝ) = nz - nw by exact_mod_cast this
  refine mul_left_cancel₀ h2π ?_
  rw [hval (mem_inter_of_triangleClass ψ'), hval (mem_inter_of_triangleClass ψ)]
  push_cast at e
  linear_combination e

/-- **The first Chern class from two triangles.** -/
theorem hasChernPairing_of_triangles {n : ℕ} {a b c : Fin (n + 1 - 1) → Circle → S}
    {i j : Fin (n + 1 - 1)} {P : Y → ℤ}
    (h : IsZeroSurgeryTriple a b c w z i j fun p => P (D.inclusion (e p)))
    (hA : (range fun i => range (e ∘ a i)) = range (range ∘ D.lower))
    (hC : (range fun i => range (e ∘ c i)) = range (range ∘ D.upper)) (hw : e w = D.basepoint)
    {x θ θ' y v : SymmetricProductSpace S (n + 1 - 1)}
    (φ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) θ θ')
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y}
    {ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ' v}
    {nw nz k : ℤ} (hnw : IsTriangleMultiplicity w ψ nw) (hnz : IsTriangleMultiplicity z ψ nz)
    (hkw : IsTriangleMultiplicity w ψ' k) (hkz : IsTriangleMultiplicity z ψ' k)
    (hy : eulerMeasure (range ∘ a) (range ∘ c) (fun p => P (D.inclusion (e p))) +
      2 * pointMeasure (range ∘ a) (range ∘ c) (fun p => P (D.inclusion (e p))) y = 0)
    {s : Manifold.VectorFieldClass (𝓡 3) Y} {g : D.Generator} (hg : g ∈ D.spinGenerators s)
    (hv : (SymmetricProductSpace.points v).map e = SymmetricProductSpace.points g.1) :
    HasChernPairing o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) P s (2 * (nz - nw)) := by
  obtain ⟨hS, ha, -, hc, -, hac, -⟩ := h.isTwoHandleTriple.1.1
  have haf := ha.isCurveFamily
  have hcf := hc.isCurveFamily
  obtain ⟨K, hK, hKe⟩ := exists_hasChernPairing_carried ha.1 hc.1 ha.2.1 hc.2.1 hac.crosses hA hC hw
    h.isPeriodicDomain hg hv
  obtain ⟨u, f₁, f₂, hf₁, hf₂, e₁, e₂, ef⟩ := exists_lifts_of_hasChernPairing hA hC hK
  -- small pushes to both sides of the circles
  have := hS.compactSpace
  have : T2Space S :=
    (D.isDiagram.complexStructure.isEmbedding.comp e.toHomeomorph.isEmbedding).t2Space
  obtain ⟨V, hV, hVa, hVc⟩ := TransverseField.exists_transverse haf hcf hac.crosses
    (sa := fun _ => 1) (sb := fun _ => 1) (by simp) (by simp)
  obtain ⟨Φ, hΦ⟩ := TransverseField.exists_push hV
  have hvT := mem_inter_of_triangleClass ψ'
  have hyT := mem_inter_of_triangleClass ψ
  obtain ⟨q, rfl⟩ := SymmetricProductSpace.mk_surjective v
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective y
  have hne : ∀ {g : Fin (n + 1 - 1) → Circle → S}, TransverseField.PointsTo g (fun _ => 1) V →
      ∀ k t, (conj (velocity (g k) t) * V (g k t)).im ≠ 0 :=
    fun h k t h0 => by simpa [h0] using h k t
  have hpush := fun {r : Fin (n + 1 - 1) → S} hr => eventually_sum_push_periodic (p := r) hS
    (Fin.pos i) haf hcf hac.crosses hr h.isPeriodicDomain (hne hVa) (hne hVc) hΦ
  have hapart := eventually_nhdsWithin_of_eventually_nhds (s := Ioi (0 : ℝ))
    ((TransverseField.eventually_pushApart_self hΦ haf hVa).and
      (TransverseField.eventually_pushApart_self hΦ hcf hVc))
  obtain ⟨r, hrv, hry, ⟨hra, hrc⟩, hr0⟩ :=
    ((hpush hvT).and ((hpush hyT).and (hapart.and eventually_mem_nhdsWithin))).exists
  have key : ∀ τ : ℝ, τ ≠ 0 → |τ| ≤ |r| →
      ∑ k, P (D.inclusion (e (Φ τ (q k)))) - ∑ k, P (D.inclusion (e (Φ τ (p k)))) = nz - nw :=
    fun τ hτ0 hτ => h.sum_comp_sub_of_triangles hf₁ hf₂ e₁ e₂ ef
      (G := ⟨Φ τ, hΦ.continuous.comp (by fun_prop : Continuous fun p => (τ, p))⟩)
      ⟨⟨⟨fun q => Φ (q.1 * τ) q.2, hΦ.continuous.comp (by fun_prop : Continuous
        fun q : unitInterval × S => ((q.1 : ℝ) * τ, q.2))⟩, fun p => by simp [hΦ.apply_zero],
        fun p => by simp⟩⟩
      (fun p hp h => hra.ne hΦ.apply_zero hτ0 hτ h hp rfl)
      (fun p hp h => hrc.ne hΦ.apply_zero hτ0 hτ h hp rfl) φ hnw hnz hkw hkz
  have hr0 : r ≠ 0 := ne_of_gt hr0
  have k₁ := congrArg (Int.cast (R := ℚ)) (key r hr0 le_rfl)
  have k₂ := congrArg (Int.cast (R := ℚ)) (key (-r) (neg_ne_zero.2 hr0) (abs_neg r).le)
  push_cast at k₁ k₂
  simp only [Finset.sum_add_distrib] at hrv hry
  have hKn : (K : ℚ) = (2 * (nz - nw) : ℤ) := by
    push_cast
    linear_combination hKe + hy - hrv + hry + k₁ + k₂
  exact Int.cast_injective hKn ▸ hK

end Lifts

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}
  {Y₀ : Type} [TopologicalSpace Y₀] [T2Space Y₀] [CompactSpace Y₀]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₀] [IsManifold (𝓡 3) ∞ Y₀]
  {o₀ : Manifold.Orientation (𝓡 3) Y₀} {D : AnalyticDiagram o} {z : D.Surface}
  {c : Fin (D.genus + 1 - 1) → Circle → D.Surface} {D₀ : AnalyticDiagram o₀}
  {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D₀.Surface} {P : Y₀ → ℤ}

/-- **The first Chern class of the relative structure**, read in a class of triangles to a generator
with torsion. -/
theorem HasRelativeClass.hasChernPairing (hZ : IsZeroSurgery D z c D₀ e P) {x : D.Generator}
    {s : Manifold.VectorFieldClass (𝓡 3) Y₀} (hs : HasRelativeClass D z c D₀ e x s)
    {θ y : D.SymProduct} (hθ : IsTopIntersectionPoint (range ∘ D.upper) (range ∘ c) D.basepoint θ)
    {ψ : TriangleClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (torus (range ∘ c))
      x.1 θ y} {nw nz : ℤ} (hw : IsTriangleMultiplicity D.basepoint ψ nw)
    (hz : IsTriangleMultiplicity z ψ nz)
    (hy : ∀ (γ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ c)) y y) (μ n : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ c) γ μ →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ c) D.basepoint γ n → μ = 2 * n) :
    HasChernPairing o₀ D₀.lowerBody D₀.upperBody (fun i => D₀.inclusion ∘ D₀.lower i)
      (fun i => D₀.inclusion ∘ D₀.upper i) P s (2 * (nz - nw)) := by
  obtain ⟨v, g, ⟨θ', ψ', hθ', hkw, hkz⟩, hv, hg⟩ := hs
  obtain ⟨i, j, h⟩ := hZ.isZeroSurgeryTriple
  obtain ⟨φ, -⟩ := hθ.2 θ' hθ'.1
  obtain ⟨hS, ha, -, hc, -, hac, -⟩ := h.isTwoHandleTriple.1.1
  exact hasChernPairing_of_triangles h hZ.hasSameLowerHalf.2.1 hZ.range_upper
    hZ.hasSameLowerHalf.2.2 φ hw hz hkw hkz (eulerMeasure_add_pointMeasure_eq_zero (Fin.pos i) hS
      ha hc hac (mem_inter_of_triangleClass ψ) hy h.isPeriodicDomain) hg hv

end FurtherNotions.KnotFloer

end
