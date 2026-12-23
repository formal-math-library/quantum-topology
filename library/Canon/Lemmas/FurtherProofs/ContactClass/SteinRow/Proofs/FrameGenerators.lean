/-
Lemmas only: the generators of a structure on the diagram of a winding frame.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.GeneratorClasses
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.TwoGenerators
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.WoundLens
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.ClassLabels

/-!
# The two generators on the diagram of a frame

The lower circles of a winding frame and the longitude that winds once forth and back have two
generators over each generator of the cores.  If the sum of the lifts of the map to the circle at
one of them, `c`, is at no other generator, then the two generators over `c` are all of their class
and bound a lens.  So with negative pairings the plus group of this class is infinite cyclic.

## Main results

* `FurtherProofs.ContactClass.exists_plusGroup_equiv_of_frame`
-/

open scoped Manifold ContDiff Real
open Set Function Manifold3 HeegaardFloer FloerAnalysis
open FloerAnalysis.AnalyticBridge (pointed)
open FloerAnalysis.Surgery

noncomputable section

namespace FurtherProofs.ContactClass

/-- The points of a tuple, one of them first. -/
theorem points_mk_eq_cons {S : Type*} [TopologicalSpace S] {d : ℕ} (p : Fin d → S) (μ : Fin d) :
    SymmetricProductSpace.points (SymmetricProductSpace.mk p) =
      p μ ::ₘ (Finset.univ.erase μ).val.map p := by
  rw [SymmetricProductSpace.points_mk, ← Fin.univ_val_map, Finset.erase_val, ← Multiset.map_cons,
    Multiset.cons_erase (Finset.mem_univ μ)]

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}

/-- **The plus group on the diagram of a frame.**  The basepoint lies in the band of the meridian
between the last lower circle, at the angle `s₁`, and the longitude; the sum of the lifts at the
generator `c` of the cores on this circle is at no other generator.  If one of the generators over
`c` has a class with negative pairings, the plus group of this class is infinite cyclic. -/
theorem exists_plusGroup_equiv_of_frame (hd : 0 < D.genus + 1 - 1)
    {F : WindingFrame D.Surface (D.genus + 1 - 1)} (hl : D.lower = F.lower)
    (hu : D.upper = F.wound (bumpShift 1)) {Hb : Fin (D.genus + 1 - 1) → ℝ → ℝ}
    {M : Fin (D.genus + 1 - 1) → ℝ × ℝ → ℝ} {Hw : Fin (D.genus + 1 - 1) → ℝ → ℝ}
    (hM : F.IsBandLifts Hb M) (hHw : F.IsWoundLifts 1 M Hw) {i₀ : Fin (D.genus + 1 - 1)} {s₁ : ℝ}
    (hs₁ : s₁ ∈ Ioo (F.s₀ - 2 * π) F.s₀) (hlev : s₁ ∈ F.level F.μ i₀)
    (hfree : ∀ i, ∀ r ∈ Ioo (F.s₀ - 2 * π) s₁, r ∉ F.level F.μ i) {x : ℝ}
    (hx : x ∈ Ioo (F.s₀ - 2 * π) s₁) (hw : D.basepoint = F.band F.μ (x, 1 / 2))
    {c : Fin (D.genus + 1 - 1) → Circle} (hc : IsCrossingTuple (range ∘ F.lower) F.core c)
    (hcμ : c F.μ = Circle.exp s₁)
    (huniq : ∀ σ, IsCrossingTuple (range ∘ F.lower) F.core σ →
      baseTurns F.s₀ F.μ Hb σ = baseTurns F.s₀ F.μ Hb c → σ = c)
    (hout : ∀ τ, IsCrossingTuple (range ∘ F.lower) F.longFamily τ →
      pointSum (F.wound (bumpShift 1)) Hw
        (SymmetricProductSpace.mk fun j => F.wound (bumpShift 1) j (τ j)) ≠
          baseTurns F.s₀ F.μ Hb c * (2 * π))
    {s : Manifold.VectorFieldClass (𝓡 3) Y}
    (hneg : HasNegativePairings o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint) s)
    {g : D.Generator} (hg : g ∈ D.spinGenerators s)
    (hgc : g.1 = SymmetricProductSpace.mk (fun j => F.wound (bumpShift 1) j (F.fallTuple 1 c 0 j)) ∨
      g.1 = SymmetricProductSpace.mk fun j => F.wound (bumpShift 1) j (F.returnTuple 1 c 0 j))
    {P : D.StructurePath → Prop} (hP : D.HoldsForGenericPath P) :
    ∃ J, P J ∧ ∀ or : D.Orientations,
      Nonempty (D.integralHomology or J Flavour.plus (D.spinGenerators s) ≃+ ℤ) := by
  have hπ := Real.two_pi_pos
  obtain ⟨G, lo, hi, ρ, h, L, hG, hlens⟩ := exists_lensWindow_wound (D := pointed D hd)
    hl hu hs₁ hlev hfree
  have hv : F.turnsAt (c F.μ) 0 = (F.s₀ - s₁) / (2 * π) := by
    rw [WindingFrame.turnsAt, hcμ, coreLevel_exp ⟨hs₁.1.le, hs₁.2⟩, Nat.cast_zero, add_zero]
  obtain ⟨e, he⟩ := id hc
  have hvI : (F.s₀ - s₁) / (2 * π) ∈ Ioo (0 : ℝ) (1 : ℕ) :=
    hv ▸ F.turnsAt_mem_Ioo (he F.μ) one_pos
  -- the two generators over `c`
  have hmem : ∀ τ, (τ = F.fallTuple 1 c 0 ∨ τ = F.returnTuple 1 c 0) →
      SymmetricProductSpace.mk (fun j => F.wound (bumpShift 1) j (τ j)) ∈
        torus (range ∘ D.lower) ∩ torus (range ∘ D.upper) := fun τ hτ => by
    rw [hl, hu]
    exact ⟨mk_mem_torus_iff.2 (F.isCrossingTuple_wound_iff.2 (Or.inl ⟨c, 0, hc, one_pos, hτ⟩)),
      ⟨_, fun j => mem_range_self _, rfl⟩⟩
  obtain ⟨R, hR⟩ : ∃ R : Multiset D.Surface, ∀ t : ℝ, |t| < 1 →
      bumpTurns 1 t = (F.s₀ - s₁) / (2 * π) → SymmetricProductSpace.points
        (SymmetricProductSpace.mk fun j => F.wound (bumpShift 1) j
          (update c F.μ (Circle.exp t) j)) = G (t, 0) ::ₘ R := by
    refine ⟨(Finset.univ.erase F.μ).val.map fun j => F.wound (bumpShift 1) j (c j),
      fun t ht he => ?_⟩
    rw [points_mk_eq_cons _ F.μ, update_self, F.wound_self_exp _ ht, hG, bumpShift, he,
      mul_div_cancel₀ _ hπ.ne', neg_sub, add_sub_cancel]
    refine congrArg _ (Multiset.map_congr rfl fun j hj => ?_)
    rw [update_of_ne (Finset.ne_of_mem_erase (Finset.mem_val.mp hj))]
  obtain ⟨f1, f2⟩ := fallHeight_spec hvI
  obtain ⟨r1, r2⟩ := returnHeight_spec hvI
  have hf : |fallHeight 1 ((F.s₀ - s₁) / (2 * π))| < 1 :=
    abs_lt.2 ⟨lt_of_le_of_lt (by norm_num) f1.1, f1.2.trans_le (by norm_num)⟩
  have hr : |returnHeight 1 ((F.s₀ - s₁) / (2 * π))| < 1 :=
    abs_lt.2 ⟨lt_of_le_of_lt (by norm_num) r1.1, r1.2.trans_le (by norm_num)⟩
  let a : D.Generator := ⟨_, hmem _ (Or.inl rfl)⟩
  let b : D.Generator := ⟨_, hmem _ (Or.inr rfl)⟩
  have ha : SymmetricProductSpace.points a.1 =
      G (fallHeight 1 ((F.s₀ - s₁) / (2 * π)), 0) ::ₘ R := by
    rw [← hR _ hf f2, ← hv]
    rfl
  have hb : SymmetricProductSpace.points b.1 =
      G (returnHeight 1 ((F.s₀ - s₁) / (2 * π)), 0) ::ₘ R := by
    rw [← hR _ hr r2, ← hv]
    rfl
  obtain ⟨⟨φ, -, -⟩, -⟩ := L.exists_class ha hb
  have has : a ∈ D.spinGenerators s := by
    rcases hgc with h | h
    · exact (Subtype.ext h : g = a) ▸ hg
    · obtain rfl : g = b := Subtype.ext h
      by_contra hn
      obtain ⟨t, ht, -⟩ := SpinClass.existsUnique_mem_spinGenerators D a
      exact hn (SpinClass.eq_of_mem_spinGenerators_of_whitneyClass D ht hg φ ▸ ht)
  have hbs : b ∈ D.spinGenerators s := (SpinClass.mem_spinGenerators_iff_joined D has).2 ⟨φ⟩
  have hlab : pointSum (F.wound (bumpShift 1)) Hw a.1 = baseTurns F.s₀ F.μ Hb c * (2 * π) := by
    have := hHw.pointSum_eq hM hc (k := 0) hf (f2.trans hv.symm)
    rw [← hv, Nat.cast_zero, sub_zero] at this
    exact this
  refine exists_plusGroup_equiv_of_lens L (x := ⟨a, has⟩) (y := ⟨b, hbs⟩) (hw ▸ hlens x hx) hneg
    ha hb (fun z => ?_) hP
  obtain ⟨ψ⟩ : Nonempty (WhitneyClass (torus (range ∘ F.lower))
      (torus (range ∘ F.wound (bumpShift 1))) (a.1 : D.SymProduct) z.1.1) :=
    hl ▸ hu ▸ SpinClass.joined_of_mem_spinGenerators D has z.2
  have hin : ∀ v : D.Generator, (v.1 : D.SymProduct) ∈
      torus (range ∘ F.lower) ∩ torus (range ∘ F.wound (bumpShift 1)) := fun v =>
    ⟨hl ▸ v.2.1, hu ▸ v.2.2⟩
  obtain ⟨τ, hτ, h | ⟨σ, k, hσ, hk, hkl, h⟩⟩ :=
    exists_turns_of_whitneyClass hM hHw (hin a) (hin z.1) ψ hlab
  · refine absurd ?_ (hout τ h)
    rw [hτ, pointSum_eq_of_whitneyClass hHw (hin a) (hin z.1) ψ, hlab]
  · obtain rfl : k = 0 := by omega
    obtain rfl := huniq σ hσ (by omega)
    exact h.imp (fun h => Subtype.ext (Subtype.ext (hτ.symm.trans (by rw [h]))))
      fun h => Subtype.ext (Subtype.ext (hτ.symm.trans (by rw [h])))

end FurtherProofs.ContactClass
