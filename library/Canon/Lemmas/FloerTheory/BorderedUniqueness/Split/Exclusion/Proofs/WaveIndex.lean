/-
Lemmas only: finitely many test points decide the classes of index at most zero at two waves.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Exclusion.Proofs.LeftIndex
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Exclusion.Proofs.WaveTest
import Canon.Lemmas.FloerAnalysis.Diag.Regions

/-!
# Test points at two waves

Let every region of a family and the cores of bands be that of a basepoint or have points in an
open set off the bands, and let the discs of this pair be trivial.  At a small wave and the cores
finitely many points of the open set and of the bands, off any given set without interior, decide
the classes of triangles through the top of index at most zero that are zero at the basepoint:
non-negative at these points, they have the domain and the vertex of a thin class.

## Main results

* `FloerTheory.BorderedUniqueness.eq_of_mem_component`: multiplicities are constant on regions.
* `FloerTheory.BorderedUniqueness.exists_waveTests`: the points.
-/

open Set Function Filter Metric HeegaardFloer HeegaardFloer.CurveFamily SymmetricProductSpace
open Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsBandFamily bandCurve topAngle)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {K : Set S} {G : Fin d → ℝ × ℝ → S} {a b c : Fin d → Circle → S}

/-- The multiplicities of a class of triangles are constant on the regions. -/
theorem eq_of_mem_component (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    {x y z : SymmetricProductSpace S d}
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y z}
    {f : S → ℤ} (hf : HS.IsTriangleMultiplicities a b c ψ f) {p q : S}
    (hp : p ∈ (circleSet a ∪ circleSet b ∪ circleSet c)ᶜ)
    (hq : q ∈ connectedComponentIn (circleSet a ∪ circleSet b ∪ circleSet c)ᶜ p) : f q = f p := by
  induction ψ using Quot.ind with
  | mk u =>
    obtain ⟨F, hwind, hF⟩ := HS.exists_isTriangleDomain ha hb hc u.2
    have e : ∀ {e : Fin d → Circle → S} {w}, w ∉ circleSet e → ∀ k, w ∉ range (e k) :=
      fun h k hk => h (mem_iUnion.2 ⟨k, hk⟩)
    have key : ∀ w ∈ (circleSet a ∪ circleSet b ∪ circleSet c)ᶜ, f w = F w := fun w hw => by
      have h₁ := fun h => hw (Or.inl (Or.inl h))
      have h₂ := fun h => hw (Or.inl (Or.inr h))
      have h₃ := fun h => hw (Or.inr h)
      exact (existsUnique_isTriangleMultiplicity (a := range ∘ a) (b := range ∘ b)
        (c := range ∘ c) (e h₁) (e h₂) (e h₃) (Quot.mk _ u)).unique
        (hf w (e h₁) (e h₂) (e h₃)) ((isTriangleMultiplicity_mk_iff (a := range ∘ a)
          (b := range ∘ b) (c := range ∘ c) (e h₁) (e h₂) (e h₃) u.2).2 (hwind w h₁ h₂ h₃))
    have hT : (univ \ (circleSet a ∪ circleSet b)) \ circleSet c =
        (circleSet a ∪ circleSet b ∪ circleSet c)ᶜ := by
      ext w; simp
    rw [key q (connectedComponentIn_subset _ _ hq), key p hp]
    exact hF.const p (hT.symm ▸ hp) q (hT.symm ▸ hq)

variable [CompactSpace S] [PreconnectedSpace S]

/-- **Test points at two waves.** -/
theorem exists_waveTests (hG : IsBandFamily K G) (ha : IsCurveFamily a)
    (hac₀ : Crosses a (bandCurve G 0))
    (hoff : ∀ i u, Real.sin u = 0 → G i (u, 0) ∉ circleSet a) {R : Set S} (hR : IsOpen R)
    (hRG : ∀ i (q : ℝ × ℝ), |q.2| < 1 → G i q ∈ R) {w₀ : S} (hw₀a : w₀ ∉ circleSet a)
    (hw₀ : w₀ ∈ interior {p | ∀ i (r : ℝ × ℝ), |r.2| < 1 → G i r ≠ p})
    (hfar : ∀ p ∈ offCurves (range ∘ a) (range ∘ bandCurve G 0),
      ∃ q ∈ connectedComponentIn (offCurves (range ∘ a) (range ∘ bandCurve G 0)) p,
        q = w₀ ∨ q ∈ R ∩ interior {p | ∀ i (r : ℝ × ℝ), |r.2| < 1 → G i r ≠ p}) :
    ∃ τ > 0, ∀ {ε : ℝ}, 0 < ε → ∀ {c : ℝ}, c ≠ 0 → |c| < τ →
      ∀ {v v' : ℝ × ℝ}, v = 0 ∧ v' = (c, 0) ∨ v = (c, 0) ∧ v' = 0 →
      Crosses a (bandCurve G v) → Crosses (bandCurve G v) (bandCurve G v') →
      Crosses a (bandCurve G v') →
      (∀ (g₁ g₂ : SymmetricProductSpace S d)
          (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ bandCurve G 0)) g₁ g₂) (g : S → ℤ)
          (ν : ℤ),
          g₁ ∈ torus (range ∘ a) ∩ torus (range ∘ bandCurve G 0) →
          g₂ ∈ torus (range ∘ a) ∩ torus (range ∘ bandCurve G 0) →
          IsDomain (range ∘ a) (range ∘ bandCurve G 0) φ g →
          IsMaslovIndex (range ∘ a) (range ∘ bandCurve G 0) φ ν →
          (∀ q ∈ offCurves (range ∘ a) (range ∘ bandCurve G 0), 0 ≤ g q) → g w₀ = 0 → ν ≤ 0 →
          g₁ = g₂ ∧ ν = 0 ∧ ∀ q ∈ offCurves (range ∘ a) (range ∘ bandCurve G 0), g q = 0) →
      ∀ {X : Set S}, interior X = ∅ → w₀ ∉ X →
      ∃ O : Set S, O.Finite ∧ w₀ ∈ O ∧ O ⊆ R ∪ {w₀} ∧
        Disjoint O (X ∪ (circleSet a ∪ circleSet (bandCurve G v) ∪ circleSet (bandCurve G v'))) ∧
        ∀ {x y z : SymmetricProductSpace S d},
          x ∈ torus (range ∘ a) ∩ torus (range ∘ bandCurve G v) →
          y ∈ torus (range ∘ bandCurve G v) ∩ torus (range ∘ bandCurve G v') →
          z ∈ torus (range ∘ a) ∩ torus (range ∘ bandCurve G v') →
        ∀ {ψ₀ : TriangleClass (torus (range ∘ a)) (torus (range ∘ bandCurve G v))
            (torus (range ∘ bandCurve G v')) x y z} {f₀ : S → ℤ},
          IsTriangleIndex (range ∘ a) (range ∘ bandCurve G v) (range ∘ bandCurve G v') ψ₀ 0 →
          HS.IsTriangleMultiplicities a (bandCurve G v) (bandCurve G v') ψ₀ f₀ →
          (∀ p, p ∉ circleSet a → p ∉ circleSet (bandCurve G v) →
            p ∉ circleSet (bandCurve G v') → (∀ i (q : ℝ × ℝ), |q.2| < 1 →
              ε - 1 < Real.cos (q.1 - topAngle G v v' i) → G i q ≠ p) → f₀ p = 0) →
          (v = 0 → ∀ z' ∈ torus (range ∘ a) ∩ torus (range ∘ bandCurve G v'),
            ∃ x' ∈ torus (range ∘ a) ∩ torus (range ∘ bandCurve G v), (x' = x → z' = z) ∧
            ∃ (ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ bandCurve G v))
                (torus (range ∘ bandCurve G v')) x' y z') (f' : S → ℤ),
              IsTriangleIndex (range ∘ a) (range ∘ bandCurve G v) (range ∘ bandCurve G v') ψ' 0 ∧
              HS.IsTriangleMultiplicities a (bandCurve G v) (bandCurve G v') ψ' f' ∧
              ∀ p, p ∉ circleSet a → p ∉ circleSet (bandCurve G v) →
                p ∉ circleSet (bandCurve G v') → (∀ i (q : ℝ × ℝ), |q.2| < 1 →
                  ε - 1 < Real.cos (q.1 - topAngle G v v' i) → G i q ≠ p) → f' p = 0) →
        ∀ {z' : SymmetricProductSpace S d},
          z' ∈ torus (range ∘ a) ∩ torus (range ∘ bandCurve G v') →
        ∀ {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ bandCurve G v))
            (torus (range ∘ bandCurve G v')) x y z'} {μ : ℤ} {f : S → ℤ},
          IsTriangleIndex (range ∘ a) (range ∘ bandCurve G v) (range ∘ bandCurve G v') ψ μ →
          μ ≤ 0 → HS.IsTriangleMultiplicities a (bandCurve G v) (bandCurve G v') ψ f →
          (∀ p ∈ O, 0 ≤ f p) → f w₀ = 0 →
          μ = 0 ∧ z' = z ∧ ∀ p, p ∉ circleSet a → p ∉ circleSet (bandCurve G v) →
            p ∉ circleSet (bandCurve G v') → f p = f₀ p := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  obtain ⟨τ, hτ, hkill⟩ := exists_wave_jump_zero hG ha hoff
  refine ⟨τ, hτ.1, fun {ε} hε {c} hc hcτ {v v'} hvv' hab hbc hac hdisc {X} hX hwX => ?_⟩
  obtain ⟨M, hM, hMmem, hkillM⟩ := hkill hε hc hcτ hvv'
  have hv : |v.1| + |v.2| < τ ∧ |v'.1| + |v'.2| < τ := by
    rcases hvv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hcτ, hτ.1]
  have hb := hG.isCurveFamily_bandCurve (hv.1.trans_le hτ.2)
  have hc' := hG.isCurveFamily_bandCurve (hv.2.trans_le hτ.2)
  have hclosed : ∀ {e : Fin d → Circle → S}, IsCurveFamily e → IsClosed (circleSet e) :=
    fun he => isClosed_iUnion_of_finite fun k => (isCompact_range (he.continuous k)).isClosed
  set far := interior {p | ∀ i (r : ℝ × ℝ), |r.2| < 1 → G i r ≠ p}
  set off := interior {p | ∀ i (q : ℝ × ℝ), |q.2| < 1 →
    ε - 1 < Real.cos (q.1 - topAngle G v v' i) → G i q ≠ p}
  have hfo : far ⊆ off := interior_mono fun p hp i q hq _ => hp i q hq
  set T := (circleSet a ∪ circleSet (bandCurve G v) ∪ circleSet (bandCurve G v'))ᶜ
  have hTo : IsOpen T := (((hclosed ha).union (hclosed hb)).union (hclosed hc')).isOpen_compl
  -- points off the bands are off the waves
  have hwave : ∀ {w : ℝ × ℝ}, |w.1| + |w.2| < 1 → ∀ p ∈ far, p ∉ circleSet (bandCurve G w) := by
    intro w hw p hp h
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 h
    obtain ⟨s, rfl⟩ := Circle.exp_surjective s
    rw [hG.bandCurve_exp hw] at hs
    exact interior_subset hp j _ ((Isotopy.abs_wave_le w s).trans_lt hw) hs
  have hfarT : ∀ p ∈ far, p ∉ circleSet a → p ∈ T := fun p hp hpa h => h.elim
    (fun h => h.elim hpa (hwave (hv.1.trans_le hτ.2) p hp)) (hwave (hv.2.trans_le hτ.2) p hp)
  have hpick : ∀ U : Set S, IsOpen U → U.Nonempty → ∃ o ∈ U, o ∉ X := fun U hU hne => by
    by_contra h
    push Not at h
    obtain ⟨o, ho⟩ := hne
    exact notMem_empty o (hX ▸ interior_maximal h hU ho)
  -- a point in each region of the family and the cores
  set A := circleSet a ∪ circleSet (bandCurve G 0)
  obtain ⟨B, hB, -, hBd, hmeet⟩ := Diag.exists_finite_meetsEveryRegion ha
    (hG.isCurveFamily_bandCurve (v := 0) (by simp)) hac₀ (W := (∅ : Set S)) finite_empty
    (empty_disjoint _)
  have hA : offCurves (range ∘ a) (range ∘ bandCurve G 0) = Aᶜ := rfl
  have hAB : (⋃ k, (range ∘ a) k ∪ (range ∘ bandCurve G 0) k)ᶜ = Aᶜ := by
    rw [iUnion_union_distrib]
    rfl
  have hBA : ∀ p ∈ B, p ∈ Aᶜ := fun p hp => by
    rw [← hAB]
    exact disjoint_left.1 hBd hp
  have hfarA : ∀ p ∈ B, ∃ o ∈ connectedComponentIn Aᶜ p, o ∈ far ∧ (o = w₀ ∨ o ∈ R ∧ o ∉ X) := by
    intro p hp
    obtain ⟨q, hq, hqw | hqR⟩ := hfar p (hA ▸ hBA p hp)
    · exact ⟨q, hq, hqw ▸ hw₀, Or.inl hqw⟩
    · obtain ⟨o, ⟨ho, hoR, hof⟩, hoX⟩ := hpick (connectedComponentIn Aᶜ p ∩ (R ∩ far))
        ((((hclosed ha).union (hclosed (hG.isCurveFamily_bandCurve (v := 0) (by simp)))
          ).isOpen_compl.connectedComponentIn).inter (hR.inter isOpen_interior))
        ⟨q, hq, hqR⟩
      exact ⟨o, ho, hof, Or.inr ⟨hoR, hoX⟩⟩
  choose! oA hoA hoAf hoAR using hfarA
  -- a point beside each of the points of the bands
  have hmid : ∀ u ∈ M, ∃ o ∈ connectedComponentIn T u, o ∈ off ∧ o ∈ R ∧ o ∉ X := by
    intro u hu
    obtain ⟨h₁, h₂, h₃, h₄, hband⟩ := hMmem u hu
    obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hband
    have huT : G i q ∈ T := fun h => h.elim (fun h => h.elim h₁ h₂) h₃
    obtain ⟨o, ⟨ho, hoo, hoR⟩, hoX⟩ := hpick (connectedComponentIn T (G i q) ∩ (off ∩ R))
      (hTo.connectedComponentIn.inter (isOpen_interior.inter hR))
      ⟨_, mem_connectedComponentIn huT, h₄, hRG i q hq⟩
    exact ⟨o, ho, hoo, hoR, hoX⟩
  choose! oM hoM hoMo hoMR hoMX using hmid
  refine ⟨insert w₀ (oA '' B ∪ oM '' M), ((hB.image _).union (hM.image _)).insert _,
    mem_insert _ _, ?_, ?_, fun {x y z} hx hy hz {ψ₀ f₀} hμ₀ hf₀ hzero hthin {z'} hz'
      {ψ μ f} hμ hμ0 hf hnn hfw => ?_⟩
  · rintro o (rfl | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact Or.inr rfl
    · exact (hoAR p hp).elim (fun h => Or.inr h) fun h => Or.inl h.1
    · exact Or.inl (hoMR p hp)
  · refine disjoint_left.2 ?_
    rintro o (rfl | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩) (h | h)
    · exact hwX h
    · exact hfarT o hw₀ hw₀a h
    · rcases hoAR p hp with e | e
      · exact hwX (e ▸ h)
      · exact e.2 h
    · exact hfarT _ (hoAf p hp)
        (fun h' => connectedComponentIn_subset _ _ (hoA p hp) (Or.inl h')) h
    · exact hoMX p hp h
    · exact connectedComponentIn_subset _ _ (hoM p hp) h
  -- the test set and the reach
  set O' := {p | p ∈ far ∧ p ∉ circleSet a ∧ (p = w₀ ∨ p ∈ oA '' B)}
  set N := O' ∪ M
  have hN : ∀ p ∈ N, p ∉ circleSet a ∧ p ∉ circleSet (bandCurve G v) ∧
      p ∉ circleSet (bandCurve G v') := by
    rintro p (⟨hpf, hpa, -⟩ | hp)
    · exact ⟨hpa, hwave (hv.1.trans_le hτ.2) p hpf, hwave (hv.2.trans_le hτ.2) p hpf⟩
    · exact ⟨(hMmem p hp).1, (hMmem p hp).2.1, (hMmem p hp).2.2.1⟩
  have hNoff : ∀ p ∈ N, p ∈ off := by
    rintro p (⟨hpf, -, -⟩ | hp)
    exacts [hfo hpf, (hMmem p hp).2.2.2.1]
  have hO : ∀ p ∈ O', p ∈ N ∧ ∀ i q, |(q : ℝ × ℝ).2| < τ → G i q ≠ p := fun p hp =>
    ⟨Or.inl hp, fun i q hq => interior_subset hp.1 i q (hq.trans_le hτ.2)⟩
  have hnnN : ∀ p ∈ N, 0 ≤ f p := by
    rintro p (⟨-, -, rfl | hp⟩ | hp)
    · exact hfw.ge
    · exact hnn p (Or.inr (Or.inl hp))
    · have hpT : p ∈ T := fun h => h.elim
        (fun h => h.elim (hMmem p hp).1 (hMmem p hp).2.1) (hMmem p hp).2.2.1
      rw [← eq_of_mem_component ha hb hc' hf hpT (hoM p hp)]
      exact hnn _ (Or.inr (Or.inr ⟨p, hp, rfl⟩))
  have hreach : ∀ p ∈ offCurves (range ∘ a) (range ∘ bandCurve G 0),
      (connectedComponentIn (offCurves (range ∘ a) (range ∘ bandCurve G 0)) p ∩ O').Nonempty := by
    intro p hp
    rw [hA] at hp ⊢
    obtain ⟨q, hqB, hq⟩ := hmeet p (fun h => (hAB.symm ▸ hp) h)
    rw [hAB] at hq
    have ho := hoA q hqB
    rw [← connectedComponentIn_eq hq] at ho
    exact ⟨oA q, ho, hoAf q hqB, fun h => connectedComponentIn_subset _ _ ho (Or.inl h),
      Or.inr ⟨q, hqB, rfl⟩⟩
  have hkillN : ∀ (P : S → ℤ) (n : Fin d → ℤ),
      (∀ u ∈ offCurves (range ∘ bandCurve G v) (range ∘ bandCurve G v'),
        ∀ u' ∈ connectedComponentIn
          (offCurves (range ∘ bandCurve G v) (range ∘ bandCurve G v')) u, P u' = P u) →
      (∀ u ∈ N, 0 ≤ P u) →
      (∀ p, p ∉ circleSet (bandCurve G v) → p ∉ circleSet (bandCurve G v') →
        (∀ i q, |(q : ℝ × ℝ).2| < τ → G i q ≠ p) → P p = 0) →
      (∀ k t, bandCurve G v k (Circle.exp t) ∉ circleSet (bandCurve G v') →
        HasJump P (bandCurve G v k) t (n k)) → ∀ k, n k = 0 :=
    fun P n h₁ h₂ => hkillM P n h₁ fun u hu => h₂ u (Or.inr hu)
  have hwO : w₀ ∈ O' := ⟨hw₀, hw₀a, Or.inl rfl⟩
  have hzN : ∀ p ∈ N, f₀ p = 0 := fun p hp =>
    hzero p (hN p hp).1 (hN p hp).2.1 (hN p hp).2.2 (interior_subset (hNoff p hp))
  rcases hvv' with ⟨rfl, hv'⟩ | ⟨hv', rfl⟩
  · refine eq_thin_of_index_nonpos_third (σ := 1) hG hτ hv.1 hv.2 ha hb hc' hab hbc hac rfl rfl
      hx hy hN hO hwO hkillN hreach hdisc (fun w hw => ?_) hμ₀ hf₀ hzN hz hz' hμ hμ0 hf hnnN hfw
    obtain ⟨x', hx', hxz, ψ', f', hμ', hf', hz0⟩ := hthin rfl w hw
    exact ⟨x', hx', hxz, ψ', f', hμ', hf', fun p hp =>
      hz0 p (hN p hp).1 (hN p hp).2.1 (hN p hp).2.2 (interior_subset (hNoff p hp))⟩
  · exact eq_thin_of_index_nonpos_second (σ := 1) hG hτ hv.1 hv.2 ha hb hc' hab hbc hac rfl rfl
      hx hy hN hO hwO hkillN hz hreach hdisc hμ₀ hf₀ hzN hz' hμ hμ0 hf hnnN hfw

end FloerTheory.BorderedUniqueness

end
