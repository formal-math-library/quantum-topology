/-
The points at which holomorphic triangles meet shrinking sets lie in small squares.
-/
import Canon.Lemmas.FloerApplications.Based.TRI.Proofs.TriangleLimitAtComplexStructure
import Canon.Lemmas.FloerApplications.Based.TRI.TriangleBreaking
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.MixedMeeting
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Squares.TriangleMeeting
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Squares.TriangleTimes

/-!
# The points of switching of holomorphic triangles

Let sets `U n` shrink to a closed set `Q` which in a closed set `C₀` holds no generators and only
tuples with a repeated point or a point among finitely many marks.  For holomorphic triangles of
an admissible diagram, in classes avoiding the basepoints, the points at which they are in `U n`
and in `C₀` then lie, along a subsequence, in boundedly many small squares of the two strips that
show the three ends.

## Main result

* `FloerTheory.BorderedUniqueness.exists_squares_of_holomorphic_triangle`: the squares.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Metric Filter HeegaardFloer FarFloer.Based
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}

include Δ in
/-- No tuple of a torus of the diagram has a repeated point. -/
theorem nodup_points_of_mem_torus_curve {a : Fin N} {q : SymmetricProductSpace D.Surface D.d}
    (hq : q ∈ torus (range ∘ D.curve a)) : (points q).Nodup :=
  nodup_points_of_notMem Δ.data_conditions.2.1 fun h =>
    disjoint_left.1 (Δ.disjoint_closure a) (subset_closure h) hq

include Δ in
/-- **The points of switching.**  Along a subsequence the points at which holomorphic triangles
avoiding the basepoints are in the shrinking sets and in `C₀` lie in boundedly many squares with
sides tending to zero. -/
theorem exists_squares_of_holomorphic_triangle (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hadm : D.IsAdmissible) {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    {ψ : ℕ → D.TriClass x y v} (hfree : ∀ n, IsWFreeTriangle D.w (ψ n))
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ)
      (fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)) (ψ n))
    {C₀ Q : Set (SymmetricProductSpace D.Surface D.d)} (hC₀ : IsClosed C₀)
    (hQ : IsClosed Q)
    (hQ₁ : ∀ g : D.Generator i j, g.1 ∈ C₀ → g.1 ∉ Q)
    (hQ₂ : ∀ g : D.Generator j l, g.1 ∈ C₀ → g.1 ∉ Q)
    (hQ₃ : ∀ g : D.Generator i l, g.1 ∈ C₀ → g.1 ∉ Q)
    {P : Set D.Surface} (hP : P.Finite) (hPoff : ∀ p ∈ P, p ∉ ⋃ a, familySet D.curve a)
    (hQC₀ : ∀ q ∈ C₀ ∩ Q, ¬ (points q).Nodup ∨ ∃ p ∈ P, p ∈ points q)
    {U : ℕ → Set (SymmetricProductSpace D.Surface D.d)}
    (hU : ∀ V : Set (SymmetricProductSpace D.Surface D.d), IsOpen V → Q ⊆ V →
      ∀ᶠ n in atTop, U n ⊆ V) :
    ∃ (σ : ℕ → ℕ) (M : ℕ) (Z₁ Z₂ : ℕ → Fin M → ℝ × ℝ) (δ : ℕ → ℝ) (ε₀ : ℝ),
      StrictMono σ ∧ Tendsto δ atTop (𝓝 0) ∧ 0 < ε₀ ∧
      ∀ n, ∀ z ∈ ball (0 : ℂ) 1, diskExtension (u (σ n)) z ∈ U (σ n) ∩ C₀ →
        (∃ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z = discChart 1 (q.1 + q.2 * Complex.I) ∧
            ε₀ ≤ dist q 0 ∧ ∃ a, dist q (Z₁ n a) ≤ δ n) ∨
          ∃ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
            z = discChart (-Complex.I) (q.1 + q.2 * Complex.I) ∧
              q.2 ≤ -ε₀ ∧ ∃ a, dist q (Z₂ n a) ≤ δ n := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  set J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) :=
    complexStructurePath (SymmetricProductSpace D.Surface D.d)
  have hJ₀ := Δ.isNearlySymmetricPathFor_complexStructurePath
  have hfam := Δ.isTriangleFamily_complexStructure i j l
  obtain ⟨A, hA⟩ := Δ.exists_energy_bound_varying G hij hjl hil (J := fun _ _ => J₀)
    (J' := fun _ => J₀) (fun _ _ => hJ₀) (fun _ => hfam) hfam tendsto_const_nhds
    (Δ.exists_bound_of_isAdmissible hadm hij hjl hil (subset_refl (range D.w)) x y v)
  obtain ⟨Nw, e, he⟩ := Δ.exists_isStripTarget
  obtain ⟨T', A', c₁, c₂, c₃⟩ := Δ.exists_isBoundedChart_triangles hij hjl hil (fun _ => hfam)
    hfam tendsto_const_nhds G (fun _ => hJ₀) (fun _ => hJ₀) (fun _ => hJ₀) hJ₀ hJ₀ hJ₀ hu hfree he
    fun n => hA n _ (by rintro q ⟨o, rfl⟩; exact (hfree n o 0).2 rfl) _ (hu n)
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  choose hwh hψ _ _ using hu
  obtain ⟨φ, V, x', y', v', b, C₁, C₂, C₃, hφ, -, hx', hy', hv', hVW, hVsm, hVeq, hloc,
    hch₁, hch₂, hch₃⟩ := exists_subseq_holomorphic_triangle c₁ c₂ c₃
      (fun z hz => (hfam.2.1 z (mem_puncturedTriangle_of_mem_ball hz)).1.2.1.1 0
        ⟨le_rfl, zero_le_one⟩) hwh
  have hPo : ∀ p ∈ P, ∀ (a : Fin N) k, p ∉ range (D.curve a k) := fun p hp a =>
    D.notMem_circle (hPoff p hp) a
  have hnd := fun {a : Fin N} {q} (hq : q ∈ torus (range ∘ D.curve a)) =>
    nodup_points_of_mem_torus_curve Δ hq
  -- the limit
  have hgen : ∀ {a b' : Fin N}, (∀ g : D.Generator a b', g.1 ∈ C₀ → g.1 ∉ Q) →
      ∀ g : D.Generator a b', g.1 ∉ C₀ ∩ Q := fun h g hg => h g hg.1 hg.2
  have hVQ : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) ∈ triangleVertices → V z ∉ C₀ ∩ Q := fun z hz => by
    rcases hz with h | h | h
    · rw [hVW.1 z h]; exact hgen hQ₁ ⟨x', hx'⟩
    · rw [hVW.2.1 z h]; exact hgen hQ₂ ⟨y', hy'⟩
    · rw [hVW.2.2.1 z h]; exact hgen hQ₃ ⟨v', hv'⟩
  have hmeet : {z | V z ∈ C₀ ∩ Q}.Finite :=
    (finite_setOf_triangle_meets_marks hP (fun p hp => ⟨hPo p hp i, hPo p hp j, hPo p hp l⟩)
      (by rintro q ((h | h) | h) <;> exact hnd h) hVW
      (hVsm.mono fun z hz => mem_puncturedTriangle_of_mem_ball hz) hVeq).subset
        fun z hz => hQC₀ _ hz
  -- the lines of breaking
  have hline : ∀ {a b' : Fin N}, a ≠ b' → (∀ g : D.Generator a b', g.1 ∉ C₀ ∩ Q) →
      ∀ {C : ℕ → ℝ} {σ : ℝ},
      σ = 1 ∨ σ = -1 → ∀ γ, IsEndLine (torus (range ∘ D.curve b')) (torus (range ∘ D.curve a))
        e J₀ A' C σ γ →
      Continuous γ ∧ {q : Icc (0 : ℝ) 1 × ℝ | γ q.2 q.1 ∈ C₀ ∩ Q}.Finite ∧
        ∀ g, Tendsto γ atTop (𝓝 g) → ∀ s, g s ∉ C₀ ∩ Q := by
    intro a b' hab hQab C σ hσ γ hγ
    obtain ⟨Dd, p, p', hD, rfl⟩ := hγ.exists_disc (he a b' hab)
    obtain ⟨hp, hp'⟩ := D.mem_of_isWhitneyDisk hD
    have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    refine ⟨continuous_endSlice 1 σ Dd, ?_, fun g hg s => ?_⟩
    · obtain ⟨w, hw, hγw⟩ := hγ
      have hDw : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm Dd z = w z := by
        rintro ⟨s, t⟩ ⟨hs, -⟩
        have h' := hγw (σ * t) ⟨s, hs⟩
        rwa [endSlice_one_apply, ← mul_assoc, hσσ, one_mul] at h'
      have hbot : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R),
          dist (e (w z)) (e p) < ε := fun ε hε => by
        obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_bot hD
          ((he a b' hab).isClosedEmbedding.continuous.continuousAt.preimage_mem_nhds
            (ball_mem_nhds (e p) hε))
        refine ⟨R, fun z hz => ?_⟩
        rw [← hDw z ⟨hz.1, mem_univ _⟩]
        simpa using hR (x := (z.1, -z.2)) ⟨hz.1, by simpa [le_neg] using hz.2⟩
      have htop : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R,
          dist (e (w z)) (e p') < ε := fun ε hε => by
        obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_top hD
          ((he a b' hab).isClosedEmbedding.continuous.continuousAt.preimage_mem_nhds
            (ball_mem_nhds (e p') hε))
        refine ⟨R, fun z hz => ?_⟩
        rw [← hDw z ⟨hz.1, mem_univ _⟩]
        simpa using hR (x := z) hz
      have hfin := finite_setOf_meets_marks hP (fun p hp => ⟨hPo p hp a, hPo p hp b'⟩)
        (by rintro q (h | h) <;> exact hnd h) (he a b' hab).isClosedEmbedding.isInducing
        (fun _ _ _ _ => rfl) hw.solution ⟨hp.2, hp.1⟩ ⟨hp'.2, hp'.1⟩ hbot htop
      refine (hfin.preimage (f := fun q : Icc (0 : ℝ) 1 × ℝ => ((q.1 : ℝ), σ * q.2))
        fun q _ q' _ h => ?_).subset fun q hq => ?_
      · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
        exact Prod.ext (Subtype.ext h₁) (mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hσσ) h₂)
      · refine ⟨⟨q.1.2, mem_univ _⟩, ?_⟩
        rw [← hγw q.2 q.1]
        exact hQC₀ _ hq
    · rw [tendsto_nhds_unique hg (tendsto_endSlice 1 hσ Dd), ContinuousMap.const_apply]
      rcases hσ with rfl | rfl
      · rw [hD.2.1 _ (by simp [endVertex])]; exact hQab ⟨p', hp'⟩
      · rw [hD.1 _ (by simp [endVertex])]; exact hQab ⟨p, hp⟩
  obtain ⟨σ, M, Z₁, Z₂, δ, ε₀, hσ, hδ, hε₀, hsq⟩ := exists_squares_of_triangle_chains hloc
    hch₁ hch₂ hch₃ (hC₀.inter hQ)
    (fun _ => ⟨hgen hQ₁ ⟨x', hx'⟩, hgen hQ₂ ⟨y', hy'⟩, hgen hQ₃ ⟨v', hv'⟩⟩)
    (fun γ h => h.elim (fun h => hline hij (hgen hQ₁) (Or.inr rfl) γ h) fun h =>
      h.elim (fun h => hline hjl (hgen hQ₂) (Or.inr rfl) γ h) fun h =>
        hline hil (hgen hQ₃) (Or.inl rfl) γ h)
    hmeet hVQ (U := fun n => U (φ n) ∩ C₀) fun O hO hQO => by
      filter_upwards [hφ.tendsto_atTop.eventually (hU (O ∪ C₀ᶜ) (hO.union hC₀.isOpen_compl)
        fun q hq => or_iff_not_imp_right.2 fun h => hQO ⟨not_not.1 h, hq⟩)] with n hn
      exact fun q hq => (hn hq.1).resolve_right (not_not.2 hq.2)
  exact ⟨φ ∘ σ, M, Z₁, Z₂, δ, ε₀, hφ.comp hσ, hδ, hε₀, hsq⟩

end FloerTheory.BorderedUniqueness

end
