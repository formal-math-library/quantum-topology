/-
Classes of triangles whose first Chern class is not torsion on an end.
-/
import Canon.Lemmas.FurtherTheory.PositiveFraming.UnknotShift
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.DiscTranslate

/-!
# Loops of disks at a corner of a triangle

A class of disks from a corner of a class of triangles to itself bounds a periodic domain of one
end of the cobordism.  The first Chern class takes on it the value `μ - 2 n_z`, and its
intersection number with every domain is zero.  So, when this value is not zero, no domain is
rationally dual to the first Chern class, and the class of triangles has no square.

## Main results

* `FurtherNotions.ChernSquare.exists_hasPeriodicBoundary_of_loop`: the periodic domain of a loop.
* `FurtherNotions.ChernSquare.hasTriangleChernPairing_iff_of_loop`: its value.
* `FurtherNotions.ChernSquare.not_hasTriangleChernSquare_of_loop`: no square.
-/

open scoped Manifold Topology Real
open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis

noncomputable section

namespace FurtherNotions.ChernSquare

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {z : S} {x θ y : SymmetricProductSpace S d}

omit [Nonempty S] in
/-- A family of attaching circles is a family of curves. -/
private theorem isCurveFamily_of_isAttachingFamily {g : Fin d → Circle → S} {z : S}
    (h : IsAttachingFamily g z) : IsCurveFamily g :=
  Diag.isCurveFamily_of_isSmoothEmbedding h.1 h.2.1

omit [RiemannSurface S] [Nonempty S] in
/-- Transverse families cross. -/
private theorem crosses_of_isTransversePair {g g' : Fin d → Circle → S}
    (h : IsTransversePair g g') : Crosses g g' :=
  fun i j s t e h0 => h i j s t e (by simp [crossingSign, h0])

/-- **The periodic domain of a loop** of disks of the first and the last family: its domain less
the value at the basepoint. -/
theorem exists_hasPeriodicBoundary_of_loop [CompactSpace S] (ha : IsCurveFamily a)
    (hc : IsCurveFamily c) {γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) y y}
    {f : S → ℤ} (hf : IsDomain (range ∘ a) (range ∘ c) γ f) :
    ∃ ja jc, HasPeriodicBoundary a b c z (fun p => f p - f z) ja 0 jc := by
  obtain ⟨s, t, s', t', hs, ht, hs', ht', hja, hjc⟩ := exists_boundary_jumps ha hc hf
  have ea : (fun k => Circle.exp (t k)) = fun k => Circle.exp (s k) :=
    (isClosedEmbedding_mk_curves ha).injective (ht.trans hs.symm)
  have ec : (fun k => Circle.exp (t' k)) = fun k => Circle.exp (s' k) :=
    (isClosedEmbedding_mk_curves hc).injective (ht'.trans hs'.symm)
  choose m hm using fun k => Circle.exp_eq_exp.1 (congrFun ea k)
  choose m' hm' using fun k => Circle.exp_eq_exp.1 (congrFun ec k)
  have hoff : ∀ {p : S}, p ∉ circleSet a → p ∉ circleSet c →
      p ∈ offCurves (range ∘ a) (range ∘ c) := fun hpa hpc h => h.elim hpa hpc
  have hjump : ∀ {g : Circle → S} {T : Set S} {k : ℤ},
      (∀ t, g (Circle.exp t) ∉ T → HasJump f g t k) →
        HasCircleJump (fun p => f p - f z) T g k := fun h s hs => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective s
    filter_upwards [h t hs] with r hr
    simpa only [sidePoint, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg, sub_sub_sub_cancel_right]
      using hr
  refine ⟨m, m', fun p hp q hq => ?_, sub_self _, fun i => hjump fun u hu => ?_,
    fun i => hjump fun u hu => ?_, fun i => hjump fun u hu => ?_⟩
  · exact congrArg (· - f z) (BP.eq_of_mem_connectedComponentIn (U' := offTriple a b c)
      (fun w hw => hf.eventually_eq ha hc (hoff (fun h => hw (Or.inl (Or.inl h)))
        fun h => hw (Or.inr h))) hq)
  · have h := hja i u fun j hj => hu (Or.inl (Or.inr (mem_iUnion.2 ⟨j, hj⟩)))
    rwa [hm i, DomainDetermines.crossCount_add_int_mul] at h
  · have ev := (tendsto_sidePoint (b i) u).eventually (hf.eventually_eq ha hc
      (hoff (fun h => hu (Or.inl (Or.inl h))) fun h => hu (Or.inl (Or.inr h))))
    have hneg : Tendsto (fun e : ℝ => -e) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ neg_zero
    filter_upwards [nhdsWithin_le_nhds ev, nhdsWithin_le_nhds (hneg.eventually ev)] with e e₁ e₂
    rw [e₁, e₂, sub_self, Pi.zero_apply]
  · have h := hjc i u fun j hj => hu (Or.inl (Or.inl (mem_iUnion.2 ⟨j, hj⟩)))
    rwa [hm' i, DomainDetermines.crossCount_add_int_mul] at h

variable (hT : IsPointedTriple a b c z) {P R : S → ℤ} {ja jc : Fin d → ℤ}

include hT in
/-- A domain with no part of the second family in its boundary has intersection number zero with
every domain. -/
theorem eq_zero_of_hasIntersectionPairing
    (hP : HasPeriodicBoundary a b c z P ja 0 jc) {q : ℤ}
    (h : HasIntersectionPairing a b c z R P q) : q = 0 := by
  obtain ⟨_, _, _, hR⟩ := h.isTriplyPeriodicDomain.1
  simpa using (h.symm hT).eq_sum (FloerTheory.AbsoluteGrading.hasFreeSides_of_isPointedTriple hT)
    hP hR (fun _ _ => rfl) fun _ _ => rfl

variable {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y}
  {γ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) y y} {f : S → ℤ} {μ : ℤ}

include hT in
/-- **The value of the first Chern class** on the domain of a loop of index `μ` is `μ - 2 n_z`. -/
theorem hasTriangleChernPairing_of_loop (hd : 0 < d)
    (hf : IsDomain (range ∘ a) (range ∘ c) γ f) (hμ : IsMaslovIndex (range ∘ a) (range ∘ c) γ μ) :
    HasTriangleChernPairing z ψ (fun p => f p - f z) (μ - 2 * f z) := by
  have := hT.1.compactSpace
  obtain ⟨hza, hzb, hzc⟩ := FloerTheory.AbsoluteGrading.notMem_range_of_isPointedTriple hT
  obtain ⟨-, ha₀, hb₀, hc₀, hab, hac, hbc, -⟩ := id hT
  have hA := isCurveFamily_of_isAttachingFamily ha₀
  have hB := isCurveFamily_of_isAttachingFamily hb₀
  have hC := isCurveFamily_of_isAttachingFamily hc₀
  have hab := crosses_of_isTransversePair hab
  have hac := crosses_of_isTransversePair hac
  have hbc := crosses_of_isTransversePair hbc
  obtain ⟨ja, jc, hP⟩ := exists_hasPeriodicBoundary_of_loop (b := b) (z := z) hA hC hf
  obtain ⟨ν, hν, -⟩ := Polygon.existsUnique_isTriangleIndex hA hB hC hab hbc hac ψ
  obtain ⟨m, hm⟩ := exists_isTriangleMultiplicity hza hzb hzc ψ
  have hmult : ∀ {p : S}, p ∉ circleSet a → p ∉ circleSet c →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ c) p γ (f p) :=
    fun hpa hpc => (hf _ (fun h => h.elim hpa hpc) _).2 rfl
  have ht : IsTranslatedBy ψ (spliceThird ψ γ) fun p => f p - f z := by
    refine ⟨f z, fun p hp => ?_⟩
    have hpa : p ∉ circleSet a := fun h => hp (Or.inl (Or.inl h))
    have hpb : p ∉ circleSet b := fun h => hp (Or.inl (Or.inr h))
    have hpc : p ∉ circleSet c := fun h => hp (Or.inr h)
    have hfam : ∀ {g : Fin d → Circle → S}, p ∉ circleSet g → ∀ k, p ∉ (range ∘ g) k :=
      fun h k hk => h (mem_iUnion.2 ⟨k, hk⟩)
    obtain ⟨n, hn⟩ := exists_isTriangleMultiplicity (hfam hpa) (hfam hpb) (hfam hpc) ψ
    refine ⟨n, hn, ?_⟩
    rw [add_assoc, sub_add_cancel]
    exact isTriangleMultiplicity_spliceThird (hfam hpa) (hfam hpb) (hfam hpc) hn (hmult hpa hpc)
  have h0 : HasIntersectionPairing a b c z (fun p => f p - f z) (fun p => f p - f z) 0 :=
    ⟨_, _, _, _, _, _, hP, hP, by simp⟩
  have key := (FloerTheory.AbsoluteGrading.hasQuadraticIndex_of_pos hd hT).hasTriangleChernPairing ht
    h0 ⟨ν, m, hν, hm, rfl⟩ ⟨_, _, Polygon.isTriangleIndex_spliceThird hA hB hC hab
      hbc hac hν hμ, isTriangleMultiplicity_spliceThird hza hzb hzc hm
      (hmult ha₀.2.2.2 hc₀.2.2.2), rfl⟩
  convert key using 1
  ring

include hT in
/-- No other number is the value of the first Chern class on the domain of a loop. -/
theorem hasTriangleChernPairing_iff_of_loop (hd : 0 < d)
    (hf : IsDomain (range ∘ a) (range ∘ c) γ f) (hμ : IsMaslovIndex (range ∘ a) (range ∘ c) γ μ)
    (l : ℤ) : HasTriangleChernPairing z ψ (fun p => f p - f z) l ↔ l = μ - 2 * f z := by
  have := hT.1.compactSpace
  obtain ⟨ja, jc, hP⟩ := exists_hasPeriodicBoundary_of_loop (b := b) (z := z)
    (isCurveFamily_of_isAttachingFamily hT.2.1)
    (isCurveFamily_of_isAttachingFamily hT.2.2.2.1) hf
  obtain ⟨L, -, -, hL⟩ :=
    (FloerTheory.AbsoluteGrading.hasQuadraticIndex_of_pos hd hT).exists_pairing ψ
  have h := hasTriangleChernPairing_of_loop hT (ψ := ψ) hd hf hμ
  rw [hL _ ⟨_, _, _, hP⟩] at h ⊢
  rw [h]

include hT in
/-- **No square**: when the first Chern class is not zero on the domain of a loop, no number is its
square. -/
theorem not_hasTriangleChernSquare_of_loop (hd : 0 < d)
    (hf : IsDomain (range ∘ a) (range ∘ c) γ f) (hμ : IsMaslovIndex (range ∘ a) (range ∘ c) γ μ)
    (hne : μ ≠ 2 * f z) (q : ℚ) : ¬ HasTriangleChernSquare z ψ q := by
  rintro ⟨R, m, Q, hm, -, hR, -⟩
  have := hT.1.compactSpace
  obtain ⟨ja, jc, hP⟩ := exists_hasPeriodicBoundary_of_loop (b := b) (z := z)
    (isCurveFamily_of_isAttachingFamily hT.2.1)
    (isCurveFamily_of_isAttachingFamily hT.2.2.2.1) hf
  obtain ⟨l, hl, hRl⟩ := hR _ ⟨_, _, _, hP⟩
  have e := (hasTriangleChernPairing_iff_of_loop hT hd hf hμ l).1 hl
  have h0 := (mul_eq_zero.1 (eq_zero_of_hasIntersectionPairing hT hP hRl)).resolve_left hm.ne'
  omega

end FurtherNotions.ChernSquare

end
