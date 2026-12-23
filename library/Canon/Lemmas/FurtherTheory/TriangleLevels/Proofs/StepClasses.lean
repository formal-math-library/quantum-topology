/-
Lemmas only: the steps of a finger make no cycle beside a guard of loops.
-/
import Canon.Lemmas.FurtherTheory.TriangleLevels.Proofs.TriangleSupport
import Canon.Lemmas.FloerTheory.HFInvariance.Finger.Proofs.LoopGuard
import Canon.Lemmas.FloerAnalysis.Flavours.TriangularMaps
import Canon.Lemmas.FloerAnalysis.HS.Proofs.TranslateRegions
import Canon.Lemmas.FloerAnalysis.ISO.BandPeriodicClasses
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.LevelCounts
import Canon.Lemmas.FloerAnalysis.TRI.MultiPeriodic
import Canon.Lemmas.FurtherProofs.LightFloer.FloerTheory.Invariance.TriangularCone
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerApplications.Signs.Finger.FingerRegions

/-!
# The steps of a finger

The chain map of a finger sends each generator to its partner along a small triangle and the new
generators cancel along lenses.  Read at points outside the bands, the small triangles, the lenses
and the loops at the top vanish, so every other rigid triangle or disc from a source to a target
gives a class of index zero between targets with the multiplicity of the step at the basepoint and
non-negative values at those points.  Where the points tell the targets apart and a guard of
loops keeps such classes from closing up, the steps make no cycle: in multiplicity zero for a
guard at the basepoint, in every multiplicity for one with nothing prescribed (Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, Proposition 9.8, with
Lemmas 4.13 and 4.14 in place of admissibility of the triple).

## Main results

* `FurtherTheory.exists_loop_of_waves`: the loops at the top of two waves.
* `FurtherTheory.exists_class_of_waveRegions`: the class of a small triangle.
* `FurtherTheory.exists_stepClass`: the class of a step.
* `FurtherTheory.not_transGen_step_zero`, `FurtherTheory.not_transGen_step`: no cycle.
-/

open Set Function Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Degeneration
open FloerAnalysis.HS (IsTriangleMultiplicities)
open FloerAnalysis.Isotopy (IsBandFamily bandCurve wave topPoint abs_wave_le)
open FarFloer.Signs (HasWaveRegion')
open scoped Manifold

noncomputable section

namespace FurtherTheory

open FloerTheory
variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}

section Waves

variable {K₀ : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface} (hG : IsBandFamily K₀ G)
  {v v' : ℝ × ℝ} (hv : |v.1| + |v.2| < 1) (hv' : |v'.1| + |v'.2| < 1)
  (hj : D.curve j = bandCurve G v) (hl : D.curve l = bandCurve G v') {P : Set D.Surface}
  (hP : P ⊆ K₀) {θ : D.Generator j l}
  (hθ : θ.1 = SymmetricProductSpace.mk (topPoint G v v'))

include hG hv hv' hj hl hP in
/-- **The loops at the top of two waves** take all jumps across the first with index zero and
vanish at the points off the bands. -/
theorem exists_loop_of_waves (hne : v ≠ v') (θ : D.Generator j l) (n : Fin D.d → ℤ) :
    ∃ (φ : WhitneyClass (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) θ.1 θ.1)
      (f : D.Surface → ℤ), IsDomain (range ∘ D.curve j) (range ∘ D.curve l) φ f ∧
      IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) φ 0 ∧ (∀ p ∈ P, f p = 0) ∧
      ∀ k t, (∀ m, D.curve j k (Circle.exp t) ∉ range (D.curve l m)) →
        HasJump f (D.curve j k) t (n k) := by
  obtain ⟨x, hx⟩ := θ
  revert hx
  rw [hj, hl]
  intro hx
  obtain ⟨φ, f, hf, hμ, hout, hjump, -⟩ := hG.exists_periodicClass hv hv' hne hx.1 hx.2 n
  exact ⟨φ, f, hf, hμ, fun p hp => hout p fun k q hq e => hG.notMem k q hq (e ▸ hP hp), hjump⟩

include hG hv hv' hj hl hP hθ in
/-- **The class of a small triangle** has index zero and vanishes at the points off the bands. -/
theorem exists_class_of_waveRegions (hPoff : ∀ p ∈ P, ∀ a k, p ∉ range (D.curve a k)) {ε : ℝ}
    {x : D.Generator i j} {y : D.Generator i l} (τ : Equiv.Perm (Fin D.d))
    {r r' : Fin D.d → D.Surface} (hx : x.1 = SymmetricProductSpace.mk r)
    (hy : y.1 = SymmetricProductSpace.mk r')
    (hreg : ∀ k, HasWaveRegion' G (D.curve i) ε v v' k (τ k) (r k) (r' k)) :
    ∃ (ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x.1 θ.1 y.1) (f : D.Surface → ℤ),
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 ∧
        IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) ψ f ∧ ∀ p ∈ P, f p = 0 := by
  choose K E Φ Ψ χ hT hKG hΨx hΨy hΨθ using hreg
  -- the regions meet the waves of their own band only
  have hband : ∀ k, ∀ z ∈ K k, ∀ b (q : ℝ × ℝ), |q.2| < 1 → G b q = z → b = τ k := by
    intro k z hz b q hq e
    obtain ⟨s, ⟨hs, -⟩, hsz⟩ := hKG k hz
    exact hG.eq_of_apply_eq b (τ k) q s hq hs (e.trans hsz.symm)
  have hdisj : Pairwise (onFun Disjoint K) := fun k k' hkk => disjoint_left.2 fun z hz hz' => by
    obtain ⟨s, ⟨hs, -⟩, hsz⟩ := hKG k hz
    exact hkk (τ.injective (hband k' z hz' (τ k) s hs hsz))
  have hown : ∀ {u : ℝ × ℝ}, |u.1| + |u.2| < 1 → ∀ k, ∀ z ∈ K k, z ∈ circleSet (bandCurve G u) →
      z ∈ range (bandCurve G u (τ k)) := fun {u} hu k z hzK hz => by
    obtain ⟨b, hb⟩ := mem_iUnion.1 hz
    have hb' := hb
    rw [hG.range_bandCurve] at hb'
    obtain ⟨t, ht⟩ := hb'
    rwa [← hband k z hzK b (t, wave u t) ((abs_wave_le _ t).trans_lt hu) ht]
  have hT' : ∀ k, HS.IsTranslateRegion (circleSet (D.curve i)) (D.curve i k) (D.curve j (τ k))
      (D.curve l (τ k)) (K k) (E k) (Φ k) (Ψ k) (χ k) := fun k => by rw [hj, hl]; exact hT k
  have hother : ∀ k, ∀ z ∈ K k, z ∈ circleSet (D.curve j) ∪ circleSet (D.curve l) →
      z ∈ range (D.curve j (τ k)) ∪ range (D.curve l (τ k)) := fun k z hz h => by
    rw [hj, hl] at h ⊢
    exact h.imp (hown hv k z hz) (hown hv' k z hz)
  have hθ' : θ.1 = SymmetricProductSpace.mk fun k => Ψ k (-1) :=
    hθ.trans ((FloerAnalysis.Transport.mk_comp_perm (topPoint G v v') τ).symm.trans
      (congrArg _ (funext fun k => (hΨθ k).symm)))
  have hKc : IsClosed (⋃ k, K k) := isClosed_iUnion_of_finite fun k =>
    ((hT' k).region.image_eq ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      (hT' k).region.inv_continuousOn : IsCompact (K k)).isClosed
  set T : Set D.Surface := (⋃ a, familySet D.curve a)ᶜ \ ⋃ k, K k with hTdef
  have hPT : P ⊆ T := fun p hp => ⟨fun h => by
      obtain ⟨a, ha⟩ := mem_iUnion.1 h
      obtain ⟨k, hk⟩ := mem_iUnion.1 ha
      exact hPoff p hp a k hk, fun h => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      obtain ⟨s, ⟨hs, -⟩, hsz⟩ := hKG k hk
      exact hG.notMem _ s hs (hsz ▸ hP hp)⟩
  have hTd : (⋃ k, K k)ᶜ ⊆ closure T := by
    rw [hTdef, sdiff_eq, inter_comm]
    exact D.dense_compl_curves.open_subset_closure_inter hKc.isOpen_compl
  obtain ⟨u, hu, -, hindex, hzero, -⟩ := HS.exists_translateTriangle
    (D.isCurveFamily_curve i) (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) τ hT' hdisj
    hother (hx.trans (congrArg _ (funext fun k => (hΨx k).symm))) hθ'
    (hy.trans (congrArg _ (funext fun k => (hΨy k).symm))) hTd
    (fun q hq h => hq.1 (by
      rcases h with (h | h) | h <;> exact mem_iUnion.2 ⟨_, h⟩))
    fun q hq k hk => hq.2 (mem_iUnion.2 ⟨k, hk⟩)
  obtain ⟨f, hf⟩ := HS.exists_isTriangleMultiplicities (Quot.mk _ ⟨u, hu⟩ :
    TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 θ.1 y.1)
  refine ⟨_, f, hindex, hf, fun p hp => ?_⟩
  have hp' := fun a k => hPoff p hp a k
  exact ((existsUnique_isTriangleMultiplicity (hp' i) (hp' j) (hp' l) _).unique
    (hf p (hp' i) (hp' j) (hp' l)) (hzero p (hPT hp)))

end Waves

variable (Δ : MultiAnalyticData D) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (m : Fin D.k)
  {T : ℝ} {Jab Jbc : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  (hJ : (Δ.pairData i l hil).IsPath J)
  {K : ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  (hfam : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc J T K)
  {Q : Set D.Surface} (hQ : ∀ p ∈ Q, ∀ a k, p ∉ range (D.curve a k)) (hw : D.w m ∈ Q)
  {θ : D.Generator j l}
  (hfree : ∀ n : Fin D.d → ℤ, ∃ (φ : WhitneyClass (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) θ.1 θ.1) (f : D.Surface → ℤ),
      IsDomain (range ∘ D.curve j) (range ∘ D.curve l) φ f ∧
      IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) φ 0 ∧ (∀ p ∈ Q, f p = 0) ∧
      ∀ k t, (∀ a, D.curve j k (Circle.exp t) ∉ range (D.curve l a)) →
        HasJump f (D.curve j k) t (n k))
  {G : Set (D.Generator i j)} {G' : Set (D.Generator i l)} {E : Type*}
  (e : G ⊕ (E ⊕ E) ≃ G') {R : Type*} [CommRing R]
  {f : G → G' → ℤ → R} {c' : G' → G' → ℤ → R}
  (htri : ∀ x y n, f x y n ≠ 0 → Nonempty (MinusTriangle.LevelTriangle (D.curve i) (D.curve j)
    (D.curve l) (D.w m) K x.1 θ y.1 n))
  (hdisc : ∀ y y' n, c' y y' n ≠ 0 → Nonempty (DiscLevels.Counted
    (fun a b (t : Disc (D.curve i) (D.curve l) J a b) => t.1.1) (D.w m) y.1 y'.1 n))
  (hsmall : ∀ x : G, ∃ (ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1.1 θ.1 (e (.inl x)).1.1) (g : D.Surface → ℤ),
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 ∧
      IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) ψ g ∧ ∀ p ∈ Q, g p = 0)
  (hlens : ∀ q : E, ∃ (β : WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))
      (e (.inr (.inl q))).1.1 (e (.inr (.inr q))).1.1) (g : D.Surface → ℤ),
    IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve l) β 1 ∧
      IsDomain (range ∘ D.curve i) (range ∘ D.curve l) β g ∧ ∀ p ∈ Q, g p = 0)

include hJ hfam hQ hw hfree htri hdisc hsmall hlens hij hjl hil in
/-- **The class of a step**: between targets, of index zero, with the multiplicity of the step at
the basepoint and non-negative values at the points. -/
theorem exists_stepClass {a b : G ⊕ E} {n : ℤ}
    (h : blockCoeff' f c' ((matchingSplit' G E).trans e) a b n ≠ 0) :
    ∃ (φ : WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))
        (e (Sum.map id Sum.inr a)).1.1 (e (Sum.map id Sum.inr b)).1.1) (g : D.Surface → ℤ),
      IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve l) φ 0 ∧
        IsDomain (range ∘ D.curve i) (range ∘ D.curve l) φ g ∧ g (D.w m) = n ∧
        ∀ p ∈ Q, 0 ≤ g p := by
  have ha := D.isCurveFamily_curve i
  have hb := D.isCurveFamily_curve j
  have hc := D.isCurveFamily_curve l
  have hb' : (matchingSplit' G E).trans e (.inl b) = e (Sum.map id Sum.inr b) := by
    rcases b with x | q <;> rfl
  rcases a with x | q
  · simp only [blockCoeff', Sum.elim_inl, hb'] at h
    obtain ⟨t⟩ := htri _ _ _ h
    obtain ⟨f₁, hf₁, h0, hm⟩ := exists_values_of_rigid Δ hfam hQ t.1
    obtain ⟨ψ₀, f₀, hμ₀, hf₀, hz⟩ := hsmall x
    obtain ⟨φ, g, hμ, hg, hgQ⟩ := exists_class_triangle_sub_source ha hb hc
      ((D.pair _ _ hij).crosses) ((D.pair _ _ hjl).crosses) ((D.pair _ _ hil).crosses)
      (fun p hp => ⟨hQ p hp i, hQ p hp j, hQ p hp l⟩) x.1.2 θ.2 (e (.inl x)).1.2
      (e (Sum.map id Sum.inr b)).1.2 hfree hμ₀ t.1.1.2 hf₀ hf₁
    rw [sub_zero] at hμ
    exact ⟨φ, g, hμ, hg, by rw [hgQ _ hw, hz _ hw, sub_zero, hm _ hw n t.2], fun p hp => by
      rw [hgQ p hp, hz p hp, sub_zero]
      exact h0 p hp⟩
  · have hq : (matchingSplit' G E).trans e (.inr q) = e (.inr (.inl q)) := rfl
    simp only [blockCoeff', Sum.elim_inr, hb', hq] at h
    obtain ⟨t⟩ := hdisc _ _ _ h
    obtain ⟨u, hu, -⟩ := t.1.2.2
    obtain ⟨f₁, hf₁⟩ := exists_isDomain t.1.1.1
    obtain ⟨β, f₀, hβ, hf₀, hz⟩ := hlens q
    obtain ⟨ψ, hμ, hg⟩ := exists_class_disc_sub_source ha hc ((D.pair _ _ hil).crosses)
      (e (.inr (.inl q))).1.2 (e (.inr (.inr q))).1.2 (e (Sum.map id Sum.inr b)).1.2 t.1.1.2 hf₁
      hβ hf₀
    rw [sub_self] at hμ
    have hoff : ∀ p ∈ Q, p ∈ offCurves (range ∘ D.curve i) (range ∘ D.curve l) := fun p hp =>
      mem_offCurves_of_notMem (hQ p hp i) (hQ p hp l)
    refine ⟨ψ, _, hμ, hg, by
      rw [Pi.sub_apply, hz _ hw, sub_zero, ← (hf₁ _ (hoff _ hw) n).1 t.2], fun p hp => ?_⟩
    rw [Pi.sub_apply, hz p hp, sub_zero]
    exact GLUA.isClassMultiplicity_nonneg (D := D.pair i l hil)
      (Δ.pairData i l hil).toNearlySymmetricData hJ hu (hoff p hp) ((hf₁ p (hoff p hp) _).2 rfl)

variable {P Q' : Set D.Surface} (hPQ : P ⊆ Q) (hQ'Q : Q' ⊆ Q)
  (hsep : ∀ (y y' : G ⊕ E) (φ : WhitneyClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve l)) (e (Sum.map id Sum.inr y)).1.1 (e (Sum.map id Sum.inr y')).1.1)
    (g : D.Surface → ℤ), IsDomain (range ∘ D.curve i) (range ∘ D.curve l) φ g →
      (∀ p ∈ P, g p = 0) → y = y')

include hJ hfam hQ hw hfree htri hdisc hsmall hlens hij hjl hil hPQ hQ'Q hsep in
/-- **No cycle in multiplicity zero**, where the guard of loops prescribes the basepoint. -/
theorem not_transGen_step_zero (hk : D.k = 1)
    (hguard : HasLoopGuard (D.pair i l hil) (range D.w) Q' G') (a : G ⊕ E) :
    ¬ Relation.TransGen (fun a b : G ⊕ E => b ≠ a ∧
      blockCoeff' f c' ((matchingSplit' G E).trans e) a b 0 ≠ 0) a a := by
  refine not_transGen_self_of_classes (Q := Q) (W := range D.w) (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve l) ((D.pair _ _ hil).crosses) (fun z => (e (Sum.map id Sum.inr z)).1.2)
    (fun z φ g hμ hg hgW hg0 p hp => hguard _ (e (Sum.map id Sum.inr z)).2 φ g hμ hg hgW
      (fun u hu => hg0 u (hQ'Q hu)) p (mem_offCurves_of_notMem (hQ p hp i) (hQ p hp l)))
    (fun z z' ⟨hne, h⟩ => ?_) a
  obtain ⟨φ, g, hμ, hg, hgw, hg0⟩ :=
    exists_stepClass Δ hij hjl hil m hJ hfam hQ hw hfree e htri hdisc hsmall hlens h
  refine ⟨φ, g, hμ, hg, ?_, hg0, ?_⟩
  · rintro _ ⟨k, rfl⟩
    have := Fin.subsingleton_iff_le_one.2 hk.le
    rwa [Subsingleton.elim k m]
  · by_contra! h0
    exact hne (hsep z z' φ g hg fun p hp => h0 p (hPQ hp)).symm

include hJ hfam hQ hw hfree htri hdisc hsmall hlens hij hjl hil hPQ hQ'Q hsep in
/-- **No cycle in any multiplicity**, where the guard of loops prescribes nothing; a step back to
the own target counts when its multiplicity is not zero. -/
theorem not_transGen_step (hguard : HasLoopGuard (D.pair i l hil) ∅ Q' G') (a : G ⊕ E) :
    ¬ Relation.TransGen (fun a b : G ⊕ E => ∃ n, (b ≠ a ∨ n ≠ 0) ∧
      blockCoeff' f c' ((matchingSplit' G E).trans e) a b n ≠ 0) a a := by
  refine not_transGen_self_of_classes (Q := Q) (W := ∅) (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve l) ((D.pair _ _ hil).crosses) (fun z => (e (Sum.map id Sum.inr z)).1.2)
    (fun z φ g hμ hg hgW hg0 p hp => hguard _ (e (Sum.map id Sum.inr z)).2 φ g hμ hg hgW
      (fun u hu => hg0 u (hQ'Q hu)) p (mem_offCurves_of_notMem (hQ p hp i) (hQ p hp l)))
    (fun z z' ⟨n, hne, h⟩ => ?_) a
  obtain ⟨φ, g, hμ, hg, hgw, hg0⟩ :=
    exists_stepClass Δ hij hjl hil m hJ hfam hQ hw hfree e htri hdisc hsmall hlens h
  refine ⟨φ, g, hμ, hg, fun _ h' => absurd h' (notMem_empty _), hg0, ?_⟩
  by_contra! h0
  rcases hne with hne | hn
  · exact hne (hsep z z' φ g hg fun p hp => h0 p (hPQ hp)).symm
  · exact hn (hgw ▸ h0 _ hw)

end FurtherTheory
end
