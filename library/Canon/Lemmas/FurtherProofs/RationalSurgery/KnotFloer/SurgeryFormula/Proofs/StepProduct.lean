/-
The product at a template of two steps.
-/
import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.FloerAnalysis.MOV.Diagrams
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductConnected
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductFlat
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepCornerCycles
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepLoops
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepTemplate
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.WaveCoreFlat

/-!
# The product at a template

Two steps and the cores are three pairs of families of waves.  The loops at the meridian of the
two steps, with the constant loop at the corner of the lower one and the cores, are loops to
splice that see both signs near the falling end of the lens, so away from the region of a
template.  The twisted product of the vertices of a template is then its third vertex, with the
difference of the two basepoints in the region as its label.

## Main results

* `KnotFloer.SurgeryFormula.IsStepSystem.isMoveTriple`: two steps and the cores.
* `KnotFloer.SurgeryFormula.IsMovePair.exists_spliceClasses`: the loops to splice.
* `KnotFloer.SurgeryFormula.IsTemplate.triangleSum_eq_single`: the labelled product.
* `KnotFloer.SurgeryFormula.IsStepSystem.exists_generic_product`,
  `exists_generic_product_of_regions`: cycles and products at generic choices in the quadruple.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted HeegaardFloer
  HeegaardFloer.CurveFamily SymmetricProductSpace
open FloerAnalysis.Isotopy (wave topPoint)
open FloerAnalysis.Degeneration (Gen Cls Orbits)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {t : ℕ}
  {F : WindingFrame S (t + 1)}

section Triple

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K} {φT : Fin t → E3 → Y} {ι : S → Y} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ}
  {N : ℤ} {ε b' b η : ℝ} {L' L : ℤ → ℝ → ℝ} {v' v : ℝ × ℝ} {γ' γ : Circle → S} {d r : ℤ}
  {l₁ h₁ l₂ h₂ : ℝ}

/-- **Two steps and the cores** are three pairs of families of waves. -/
theorem IsStepSystem.isMoveTriple
    (D : IsStepSystem T φT ι F a₀ δ₀ σ q N ε b' b η L' L v' v γ' γ d r l₁ h₁ l₂ h₂) :
    IsMoveTriple F v' v 0 γ' γ (F.core F.μ) where
  first := D.isMovePair
  second := D.lower.isMovePair_wave_core D.waves.small D.waves.ne_zero.2 D.preconnected
  third := D.upper.isMovePair_wave_core D.waves.small' D.waves.ne_zero.1 D.preconnected'
  det := fun h => D.waves.det_ne (by
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero] at h
    linear_combination h)
  connected := by rw [waveFamily_core]; exact F.core_isPreconnected

/-- **One value out of the tunnels** for every disc of a fractional curve's family and the
cores, as none jumps on the curve at the meridian. -/
theorem IsFractionalSystem.eq_on_tunnelOutside_core [Nonempty S]
    (D : IsFractionalSystem T φT ι F a₀ δ₀ σ q N ε b η L γ) (hv : |v.1| + |v.2| ≤ 1 / 4)
    (hP : IsMovePair F v 0 γ (F.core F.μ)) {x y : Gen (waveFamily F v γ) F.core}
    {φ : WhitneyClass (torus (range ∘ waveFamily F v γ)) (torus (range ∘ F.core)) x.1 y.1}
    {f : S → ℤ} (hf : IsDomain (range ∘ waveFamily F v γ) (range ∘ F.core) φ f) {p p' : S}
    (hp : p ∈ tunnelOutside F (waveFamily F v γ) F.core)
    (hp' : p' ∈ tunnelOutside F (waveFamily F v γ) F.core) : f p = f p' := by
  have hX : IsPreconnected (circleSet (waveFamily F 0 (F.core F.μ)))ᶜ := by
    rw [waveFamily_core]
    exact F.core_isPreconnected
  have key : ∀ C, waveFamily F 0 (F.core F.μ) = C → ∀ {x y : SymmetricProductSpace S (t + 1)}
      {φ : WhitneyClass (torus (range ∘ waveFamily F v γ)) (torus (range ∘ C)) x y},
      IsDomain (range ∘ waveFamily F v γ) (range ∘ C) φ f →
      (∀ θ, (∀ j, waveFamily F v γ F.μ (Circle.exp θ) ∉ range (C j)) →
        HasJump f (waveFamily F v γ F.μ) θ 0) →
      p ∈ tunnelOutside F (waveFamily F v γ) C → p' ∈ tunnelOutside F (waveFamily F v γ) C →
        f p = f p' := by
    rintro _ rfl x y φ hf hj hp hp'
    exact hP.eq_on_tunnelOutside hX hf hj hp hp'
  exact key F.core waveFamily_core hf (D.hasFlatDiscs_core hv x y φ f hf).1 hp hp'

end Triple

omit [RiemannSurface S] in
/-- A tuple with the tops off the meridian is that of the tops with its point there. -/
theorem mk_eq_moveTuple {v v' : ℝ × ℝ} {f : Fin (t + 1) → S}
    (h : ∀ k, k ≠ F.μ → f k = topPoint F.band v v' k) :
    SymmetricProductSpace.mk f = moveTuple F v v' (f F.μ) := by
  classical
  refine congrArg SymmetricProductSpace.mk (funext fun k => ?_)
  rcases eq_or_ne k F.μ with rfl | hk
  · rw [update_self]
  · rw [update_of_ne hk, h k hk]

variable [Nonempty S] {va vb : ℝ × ℝ} {γa γb : Circle → S}

/-- **Loops to splice.**  The loops at the meridian of the first pair, with the constant loop at
any corner of the second, see both signs at points off a closed set that misses the falling end
of the lens. -/
theorem IsMovePair.exists_spliceClasses (h : IsMovePair F va vb γa γb) {p₀ : S}
    (hp₀ : p₀ ∉ circleSet (waveFamily F va γa) ∪ circleSet (waveFamily F vb γb))
    {G : ℝ × ℝ → S} {lo hi ρ θ₁ θ₂ : ℝ} {hh : ℝ → ℝ}
    (L : IsLensWindow (h.diagram hp₀) G lo hi ρ θ₁ θ₂ hh F.μ F.μ)
    (hwL : p₀ ∉ G '' lensSet θ₁ θ₂ hh)
    {J : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
    (hadm : (h.diagram hp₀).IsAdmissible) (hX : IsPreconnected (circleSet (waveFamily F 0 γb))ᶜ)
    (hp₀t : p₀ ∈ tunnelOutside F (waveFamily F va γa) (waveFamily F vb γb))
    (hopp : ∀ (z : Gen (waveFamily F va γa) (waveFamily F vb γb))
      (c : Cls (waveFamily F va γa) (waveFamily F vb γb) z z) (g : S → ℤ) (ma mb : ℤ),
      IsDomain (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb) c g → g p₀ = 0 →
      (∀ θ, (∀ j, waveFamily F va γa F.μ (Circle.exp θ) ∉ range (waveFamily F vb γb j)) →
        HasJump g (waveFamily F va γa F.μ) θ ma) →
      (∀ θ, (∀ j, waveFamily F vb γb F.μ (Circle.exp θ) ∉ range (waveFamily F va γa j)) →
        HasJump g (waveFamily F vb γb F.μ) θ mb) → ma + mb = 0)
    (hpos : ∀ (x y : Gen (waveFamily F va γa) (waveFamily F vb γb))
      (φ : Cls (waveFamily F va γa) (waveFamily F vb γb) x y),
      (Orbits (waveFamily F va γa) (waveFamily F vb γb) J φ).Nonempty →
      ∀ p ∈ offCurves (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb), ∀ n,
        IsClassMultiplicity (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb) p φ n → 0 ≤ n)
    (hhat : (h.diagram hp₀).hatDifferential J = 0)
    (hodd : ∀ (x y : (h.diagram hp₀).Generator) (R : Multiset (h.diagram hp₀).Surface),
      points x.1 = G (θ₁, 0) ::ₘ R → points y.1 = G (θ₂, 0) ::ₘ R →
      Odd (⋃ (ψ : WhitneyClass (torus (range ∘ (h.diagram hp₀).lower))
          (torus (range ∘ (h.diagram hp₀).upper)) x.1 y.1)
          (_ : IsDomain (range ∘ (h.diagram hp₀).lower) (range ∘ (h.diagram hp₀).upper) ψ
            ((G '' lensSet θ₁ θ₂ hh).indicator 1)),
        unparametrizedModuli 𝓘(ℝ, Fin (t + 1) → ℂ) J (torus (range ∘ (h.diagram hp₀).lower))
          (torus (range ∘ (h.diagram hp₀).upper)) x.1 y.1 ψ).ncard)
    {C : Fin (t + 1) → Circle → S} (hC : IsCurveFamily C)
    (hBC : Crosses (waveFamily F vb γb) C) {x : Gen (waveFamily F va γa) (waveFamily F vb γb)}
    (hx : x.1 = moveTuple F va vb (G (θ₁, 0))) (y : Gen (waveFamily F vb γb) C) {K₀ : Set S}
    (hK₀ : IsClosed K₀) (hvK : G (θ₂, 0) ∉ K₀) (hvC : G (θ₂, 0) ∉ circleSet C) :
    ∃ T : Set S, T ⊆ tripleOutside F (waveFamily F va γa) (waveFamily F vb γb) C \ K₀ ∧
      ∀ n, HasSpliceClasses F (waveFamily F va γa) (waveFamily F vb γb) C p₀ T x y n := by
  have hU : K₀ᶜ ∩ (circleSet C)ᶜ ∈ 𝓝 (G (θ₂, 0)) :=
    (hK₀.isOpen_compl.inter (isClosed_iUnion_of_finite fun k =>
      (isCompact_range (hC.continuous k)).isClosed).isOpen_compl).mem_nhds ⟨hvK, hvC⟩
  obtain ⟨T, hT, -, hloops⟩ :=
    h.exists_meridian_loops hp₀ L hwL hadm hX hp₀t hopp hpos hhat hodd hx hU
  refine ⟨T, fun p hp => ?_, fun n => ?_⟩
  · obtain ⟨⟨hpK, hpC⟩, hpt⟩ := hT hp
    have hoff := hpt.1
    rw [offCurves_eq, iUnion_union_distrib] at hoff
    exact ⟨⟨fun e => e.elim hoff hpC, hpt.2⟩, hpK⟩
  obtain ⟨c₁, g₁, hg₁, hμ₁, hg₀, -, hjb, hT₁⟩ := hloops n
  obtain ⟨c₂, hc₂, hμ₂⟩ := exists_null_loop h.isCurveFamily' hC hBC y
  refine ⟨c₁, g₁, c₂, 0, hg₁, hμ₁, hc₂, by simpa [hg₀] using hμ₂,
    fun θ hθ _ => by simpa using hjb θ hθ, fun hq p _ => ?_⟩
  rw [hT₁ fun q hq' => by simpa [hg₀] using hq q hq']
  simp

namespace IsTemplate

variable {N m : ℕ} {R : MoveRegions F.core (waveFamily F va γa) (waveFamily F vb γb)}

omit [RiemannSurface S] [Nonempty S] in
/-- The first vertices of a template are the tops with the one at the meridian. -/
theorem mk_first (hR : IsTemplate F va vb γa γb R) :
    SymmetricProductSpace.mk (fun k => R.Ψ k (-1)) = moveTuple F va vb (R.Ψ F.μ (-1)) :=
  mk_eq_moveTuple fun k hk => hR.top_ab k hk

omit [RiemannSurface S] [Nonempty S] in
/-- So are the second ones. -/
theorem mk_second (hR : IsTemplate F va vb γa γb R) :
    SymmetricProductSpace.mk (fun k => R.Ψ k Complex.I) = moveTuple F vb 0 (R.Ψ F.μ Complex.I) :=
  mk_eq_moveTuple fun k hk => hR.top_bc k hk

omit [RiemannSurface S] [Nonempty S] in
/-- And the third. -/
theorem mk_third (hR : IsTemplate F va vb γa γb R) :
    SymmetricProductSpace.mk (fun k => R.Ψ k (-Complex.I)) =
      moveTuple F va 0 (R.Ψ F.μ (-Complex.I)) :=
  mk_eq_moveTuple fun k hk => hR.top_ac k hk

variable [PreconnectedSpace S]

open Classical in
/-- **The product at a template**, given loops to splice out of its region at the meridian: the
third vertex, labelled by the two basepoints in that region. -/
theorem triangleSum_eq_single (hR : IsTemplate F va vb γa γb R)
    (h : IsMoveTriple F va vb 0 γa γb (F.core F.μ))
    {x : Gen (waveFamily F va γa) (waveFamily F vb γb)} {y : Gen (waveFamily F vb γb) F.core}
    {z₀ : Gen (waveFamily F va γa) F.core}
    (hx : x.1 = SymmetricProductSpace.mk fun k => R.Ψ k (-1))
    (hy : y.1 = SymmetricProductSpace.mk fun k => R.Ψ k Complex.I)
    (hz : z₀.1 = SymmetricProductSpace.mk fun k => R.Ψ k (-Complex.I)) {w : Fin 3 → S}
    (hw : ∀ i, w i ∈ tripleOutside F (waveFamily F va γa) (waveFamily F vb γb) F.core)
    (hw₀ : w 0 ∉ R.K F.μ) {T D : Set S}
    (hT : T ⊆ tripleOutside F (waveFamily F va γa) (waveFamily F vb γb) F.core \ R.K F.μ)
    (hflat : HasFlatDiscs F (waveFamily F va γa) F.core z₀)
    (hP : ∀ n, HasSpliceClasses F (waveFamily F va γa) (waveFamily F vb γb) F.core (w 0) T x y n)
    (hD : ∀ p ∈ D, p ∉ circleSet (waveFamily F va γa) ∪ circleSet (waveFamily F vb γb) ∪
      circleSet F.core ∧ ∀ k, p ∉ R.K k)
    {J : ℂ → ∀ q : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) q}
    (hnn : ∀ (z : Gen (waveFamily F va γa) F.core)
      (s : Triangle (waveFamily F va γa) (waveFamily F vb γb) F.core J x y z) (p : S),
      p ∉ circleSet (waveFamily F va γa) ∪ circleSet (waveFamily F vb γb) ∪ circleSet F.core →
        ∀ n, IsTriangleMultiplicity p s.1.1 n → 0 ≤ n)
    (hodd : Odd (Nat.card {s : Triangle (waveFamily F va γa) (waveFamily F vb γb) F.core J x y z₀ //
      ∀ p ∈ D, IsTriangleMultiplicity p s.1.1 0}))
    (v : Gen (waveFamily F va γa) F.core) :
    triangleSum (twistedValue N m) (waveFamily F va γa) (waveFamily F vb γb) F.core w J x y v =
      if v = z₀ then AddMonoidAlgebra.single
        (((R.K F.μ).indicator (1 : S → ZMod m) (w 2)) - (R.K F.μ).indicator 1 (w 1)) 1
      else 0 := by
  have hCA : Crosses F.core (waveFamily F va γa) := MOV.crosses_symm (by
    simpa only [waveFamily_core] using h.third.crosses_families)
  have hCB : Crosses F.core (waveFamily F vb γb) := MOV.crosses_symm (by
    simpa only [waveFamily_core] using h.second.crosses_families)
  obtain ⟨x', y', z', hx', hy', hz', -, -, htop⟩ := hR.exists_generators
  obtain rfl : z' = z₀ := Subtype.ext (hz'.trans hz.symm)
  obtain ⟨ψ₀, f₀, hμ₀, hf₀, hout, hone, hband⟩ := hR.exists_class h.first hCA hCB hx hy hz
    (dense_compl_three h.first.isCurveFamily h.first.isCurveFamily' F.isCurveFamily_core)
  -- a point out of the tunnels is in a region only at the meridian
  have hK : ∀ {p}, p ∈ tripleOutside F (waveFamily F va γa) (waveFamily F vb γb) F.core →
      ∀ k, p ∈ R.K k → k = F.μ := fun {p} hp k hk => by
    by_contra hne
    obtain ⟨u, ⟨hu, -, -⟩, e⟩ := hR.subset k hne hk
    refine hp.2 k hne (u.1, 2 * u.2) (by rw [abs_mul, abs_two]; linarith) ?_
    rwa [tunnelBand, mul_div_cancel_left₀ _ two_ne_zero]
  have hval : ∀ {p}, p ∈ tripleOutside F (waveFamily F va γa) (waveFamily F vb γb) F.core →
      f₀ p = (R.K F.μ).indicator (1 : S → ℤ) p := fun {p} hp => by
    by_cases hm : p ∈ R.K F.μ
    · rw [indicator_of_mem hm, hone p hp.1 _ hm, Pi.one_apply]
    · rw [indicator_of_notMem hm, hout p fun k hk => hm (hK hp k hk ▸ hk)]
  have hcast : ∀ i, ((f₀ (w i) : ℤ) : ZMod m) = (R.K F.μ).indicator (1 : S → ZMod m) (w i) :=
    fun i => by rw [hval (hw i)]; by_cases hm : w i ∈ R.K F.μ <;> simp [hm]
  rw [h.triangleSum_eq_single rfl rfl waveFamily_core.symm hw (fun p hp => (hT hp).1) htop hflat
    hP hμ₀ hf₀ (by rw [hval (hw 0), indicator_of_notMem hw₀])
    (fun p hp => by rw [hval (hT hp).1, indicator_of_notMem (hT hp).2]) hband
    (fun p hp => ⟨(hD p hp).1, hout p (hD p hp).2⟩) hnn hodd v, Int.cast_sub, hcast, hcast]

end IsTemplate

section Generic

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K} {φT : Fin t → E3 → Y} {ι : S → Y} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ}
  {N₀ : ℤ} {ε b' b η : ℝ} {L' L : ℤ → ℝ → ℝ} {v' v : ℝ × ℝ} {γ' γ : Circle → S} {d r : ℤ}
  {l₁ h₁ l₂ h₂ : ℝ}

open Classical in
/-- **Cycles and products at generic choices.**  In the quadruple of two steps let the rising
corner of a lens at the meridian be the first vertex of templates with odd counts, whose regions
miss the basepoint and the falling corner, and let the hat differential of the two steps vanish.
At generic paths near the complex structure the three kinds of corners are cycles and every
generic set of families holds one with the labelled products at all templates. -/
theorem IsStepSystem.exists_generic_product [PreconnectedSpace S] [Fact (1 ≤ (3 : ℝ≥0∞))]
    (D : IsStepSystem T φT ι F a₀ δ₀ σ q N₀ ε b' b η L' L v' v γ' γ d r l₁ h₁ l₂ h₂) {x₀ : S}
    (hx₀ : ∀ i, x₀ ∉ circleSet (stepFamilies F v' v γ' γ i))
    (hadm : (D.quadruple x₀ hx₀).IsAdmissible) (Δ : MultiAnalyticData (D.quadruple x₀ hx₀))
    (I : MinusParity.SystemInputs) {w : Fin 3 → S} (hw₀ : w 0 = x₀)
    (hw : ∀ i, w i ∈ tripleOutside F (waveFamily F v' γ') (waveFamily F v γ) F.core)
    {Z : Set S} (hZ : IsPreconnected Z) (hZ₁ : w 1 ∈ Z) (hZ₂ : w 2 ∈ Z)
    (hZd : ∀ p ∈ Z, p ∉ circleSet (waveFamily F v' γ') ∪ circleSet (waveFamily F v γ))
    {G : ℝ × ℝ → S} {lo hi ρ s₁ s₂ : ℝ} {hh : ℝ → ℝ}
    (W : IsLensWindow (D.isMovePair.diagram
      (fun e => e.elim (hx₀ 1) (hx₀ 2) : x₀ ∉ circleSet (waveFamily F v' γ') ∪
        circleSet (waveFamily F v γ))) G lo hi ρ s₁ s₂ hh F.μ F.μ)
    (hwL : x₀ ∉ G '' lensSet s₁ s₂ hh)
    (hmeet : ∀ p ∈ range γ', p ∈ range γ → p = G (s₁, 0) ∨ p = G (s₂, 0))
    (hhat : (Δ.pairData 1 2 (by decide)).HoldsForGenericPath fun J =>
      (D.isMovePair.diagram (fun e => e.elim (hx₀ 1) (hx₀ 2) : x₀ ∉ circleSet
        (waveFamily F v' γ') ∪ circleSet (waveFamily F v γ))).hatDifferential J = 0)
    {κ : Type*} [Finite κ] {R : κ → MoveRegions F.core (waveFamily F v' γ') (waveFamily F v γ)}
    (hR : ∀ c, IsTemplate F v' v γ' γ (R c)) (hfirst : ∀ c, (R c).Ψ F.μ (-1) = G (s₁, 0))
    (hwR : ∀ c, x₀ ∉ (R c).K F.μ) (hvR : ∀ c, G (s₂, 0) ∉ (R c).K F.μ)
    {x : Gen (waveFamily F v' γ') (waveFamily F v γ)} {y : κ → Gen (waveFamily F v γ) F.core}
    {z₀ : κ → Gen (waveFamily F v' γ') F.core}
    (hx : x.1 = moveTuple F v' v (G (s₁, 0)))
    (hy : ∀ c, (y c).1 = SymmetricProductSpace.mk fun k => (R c).Ψ k Complex.I)
    (hz : ∀ c, (z₀ c).1 = SymmetricProductSpace.mk fun k => (R c).Ψ k (-Complex.I))
    (hodd : ∀ c, HasOddCountAt Δ 1 2 3 x.1 (y c).1 (z₀ c).1 (D.templateTest (R c)))
    (N m : ℕ) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace (D.quadruple x₀ hx₀).Surface
        (D.quadruple x₀ hx₀).d) : (D.quadruple x₀ hx₀).PathOn),
      ∃ P₁₂ P₂₃ P₁₃ : (D.quadruple x₀ hx₀).PathOn → Prop,
      (Δ.pairData 1 2 (by decide)).HoldsForGenericPath P₁₂ ∧
      (Δ.pairData 2 3 (by decide)).HoldsForGenericPath P₂₃ ∧
      (Δ.pairData 1 3 (by decide)).HoldsForGenericPath P₁₃ ∧
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 1 2 (by decide)).IsPath J₁ →
        (Δ.pairData 2 3 (by decide)).IsPath J₂ → (Δ.pairData 1 3 (by decide)).IsPath J₃ →
        P₁₂ J₁ → P₂₃ J₂ → P₁₃ J₃ →
        (∀ u, discSum (twistedValue N m) (waveFamily F v' γ') (waveFamily F v γ) w
          (show ℝ → ∀ p : SymmetricProductSpace S (t + 1),
            TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p
            from J₁) x u = 0) ∧
        (∀ c u, discSum (twistedValue N m) (waveFamily F v' γ') F.core w
          (show ℝ → ∀ p : SymmetricProductSpace S (t + 1),
            TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p
            from J₃) (z₀ c) u = 0) ∧
        (∀ c u, discSum (twistedValue N m) (waveFamily F v γ) F.core w
          (show ℝ → ∀ p : SymmetricProductSpace S (t + 1),
            TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p
            from J₂) (y c) u = 0) ∧
        ∀ Q, HoldsForGenericTriangleFamily (range ∘ (D.quadruple x₀ hx₀).curve 1)
            (range ∘ (D.quadruple x₀ hx₀).curve 2) (range ∘ (D.quadruple x₀ hx₀).curve 3)
            Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ Q →
          ∃ L, Q L ∧ ∀ c u,
            triangleSum (twistedValue N m) (waveFamily F v' γ') (waveFamily F v γ) F.core w
              (show ℂ → ∀ p : SymmetricProductSpace S (t + 1),
                TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p
                from L) x (y c) u =
              if u = z₀ c then AddMonoidAlgebra.single (((R c).K F.μ).indicator (1 : S → ZMod m)
                (w 2) - ((R c).K F.μ).indicator 1 (w 1)) 1 else 0 := by
  have hX := isPreconnected_waveFamily_zero D.waves.small D.isMovePair.misses' D.preconnected
  have hP := D.isMovePair
  have hp₀ : x₀ ∉ circleSet (waveFamily F v' γ') ∪ circleSet (waveFamily F v γ) :=
    fun e => e.elim (hx₀ 1) (hx₀ 2)
  have hAB : ∀ i, w i ∈ tunnelOutside F (waveFamily F v' γ') (waveFamily F v γ) := fun i =>
    ⟨IsMovePair.mem_offCurves fun e => (hw i).1 (Or.inl e), (hw i).2⟩
  have hAC : ∀ i, w i ∈ tunnelOutside F (waveFamily F v' γ') F.core := fun i =>
    ⟨Weighted.mem_offCurves_of_notMem (fun k e => (hw i).1 (Or.inl (Or.inl (mem_iUnion.2 ⟨k, e⟩))))
      fun k e => (hw i).1 (Or.inr (mem_iUnion.2 ⟨k, e⟩)), (hw i).2⟩
  have hBC : ∀ i, w i ∈ tunnelOutside F (waveFamily F v γ) F.core := fun i =>
    ⟨Weighted.mem_offCurves_of_notMem (fun k e => (hw i).1 (Or.inl (Or.inr (mem_iUnion.2 ⟨k, e⟩))))
      fun k e => (hw i).1 (Or.inr (mem_iUnion.2 ⟨k, e⟩)), (hw i).2⟩
  -- the generic paths of the three pairs
  have hA₀ := D.isMoveTriple.third
  have hB₀ := D.isMoveTriple.second
  have h₁₃ := D.holdsForGenericPath_cycle_of_pair hx₀ hadm Δ I N m hw₀ (i := 1) (by decide) rfl
    hA₀ hAC fun hf _ hp _ hp' => D.upper.eq_on_tunnelOutside_core D.waves.small' hA₀ hf hp hp'
  have h₂₃ := D.holdsForGenericPath_cycle_of_pair hx₀ hadm Δ I N m hw₀ (i := 2) (by decide) rfl
    hB₀ hBC fun hf _ hp _ hp' => D.lower.eq_on_tunnelOutside_core D.waves.small hB₀ hf hp hp'
  have hopp : ∀ (z : Gen (waveFamily F v' γ') (waveFamily F v γ))
      (c : Cls (waveFamily F v' γ') (waveFamily F v γ) z z) (g : S → ℤ) (ma mb : ℤ),
      IsDomain (range ∘ waveFamily F v' γ') (range ∘ waveFamily F v γ) c g → g x₀ = 0 →
      (∀ θ, (∀ j, waveFamily F v' γ' F.μ (Circle.exp θ) ∉ range (waveFamily F v γ j)) →
        HasJump g (waveFamily F v' γ' F.μ) θ ma) →
      (∀ θ, (∀ j, waveFamily F v γ F.μ (Circle.exp θ) ∉ range (waveFamily F v' γ' j)) →
        HasJump g (waveFamily F v γ F.μ) θ mb) → ma + mb = 0 :=
    fun _ _ _ _ _ hg _ ha hb => D.jumps_add_eq_zero hg ha hb
  have hadm₁₂ : (hP.diagram hp₀).IsAdmissible := hadm.pair (by decide : (1 : Fin 4) ≠ 2)
  obtain ⟨Jp, hJp, hzero, hlens⟩ :=
    hP.exists_good_path hp₀ (Δ.pairData 1 2 (by decide)) W hwL hhat
  have hp₀t : x₀ ∈ tunnelOutside F (waveFamily F v' γ') (waveFamily F v γ) := hw₀ ▸ hAB 0
  have hsplice : ∀ c, ∃ T, T ⊆ tripleOutside F (waveFamily F v' γ') (waveFamily F v γ) F.core \
      (R c).K F.μ ∧ ∀ n, HasSpliceClasses F (waveFamily F v' γ') (waveFamily F v γ) F.core (w 0) T
        x (y c) n := fun c => by
    have := F.isOfType.t2Space
    rw [hw₀]
    exact hP.exists_spliceClasses hp₀ W hwL hadm₁₂ hX hp₀t hopp
      (hP.multiplicity_nonneg hp₀ (Δ.pairData 1 2 (by decide)).toNearlySymmetricData hJp) hzero
      hlens F.isCurveFamily_core (D.crosses 2 3 (by decide)) hx (y c)
      ((((R c).region F.μ).region.image_eq ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
        ((R c).region F.μ).region.inv_continuousOn).isClosed) (hvR c) fun e => by
      obtain ⟨ha, hb⟩ := (W.corner_mem (Or.inr rfl)).2.2
      obtain ⟨k, hk⟩ := mem_iUnion.1 e
      exact (D.disjoint_three F.μ F.μ F.μ k).2.2.2.subset ⟨⟨ha, hb⟩, hk⟩
  choose T hT hsp using hsplice
  -- one family for all templates
  obtain ⟨_, hJ₀⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨O, hO, hgen⟩ := exists_nhds_forall_generic (hJ₀ 1 2).1 (hJ₀ 2 3).1
    (Q := fun L => ∀ c, Odd (trianglesVanishingAt (D.quadruple x₀ hx₀) 1 2 3 L x.1 (y c).1 (z₀ c).1
      (D.templateTest (R c))).ncard)
    fun J hJ hlim L hL hLlim => eventually_all.2 fun c => hodd c J hJ hlim L hL hLlim
  refine ⟨O, hO, _, _, _, hhat, h₂₃, h₁₃, ?_⟩
  intro J₁ o₁ J₂ o₂ J₃ o₃ p₁ p₂ p₃ g₁ g₂ g₃
  have hlabel : ∀ (u : Gen (waveFamily F v' γ') (waveFamily F v γ))
      (φ : Cls (waveFamily F v' γ') (waveFamily F v γ) x u) (f : S → ℤ),
      IsDomain (range ∘ waveFamily F v' γ') (range ∘ waveFamily F v γ) φ f → f (w 1) = f (w 2) :=
    fun u φ f hf => (eq_of_domain_component hP.isCurveFamily hP.isCurveFamily' hf _
      (hZd _ hZ₁) _ (hZ.subset_connectedComponentIn hZ₁ hZd hZ₂)).symm
  have htops : ∀ c, (∀ k, k ≠ F.μ → topPoint F.band v 0 k ∈ points (y c).1) ∧
      ∀ k, k ≠ F.μ → topPoint F.band v' 0 k ∈ points (z₀ c).1 := fun c => by
    obtain ⟨_, y', z', -, hy', hz', -, hy'', hz''⟩ := (hR c).exists_generators
    rw [hy c, hz c, ← hy', ← hz']
    exact ⟨hy'', hz''⟩
  refine ⟨fun u => hP.discSum_eq_zero hp₀ W hwL hX hp₀t hw₀ (fun i => (hAB i).1) hlabel hmeet hx
      (fun n => D.exists_loops hp₀ (Δ.pairData 1 2 (by decide)) hadm₁₂ hX hp₀t W hwL hhat hx (-n))
      (hP.multiplicity_nonneg hp₀ (Δ.pairData 1 2 (by decide)).toNearlySymmetricData p₁) g₁ u,
    fun c u => g₃ (z₀ c) (htops c).2 u, fun c u => g₂ (y c) (htops c).1 u, fun Q hQ => ?_⟩
  obtain ⟨L, ⟨hQL, τ, hfam⟩, hL⟩ := hgen J₁ o₁ J₂ o₂ J₃ o₃ p₁ p₂ p₃
    (fun L => Q L ∧ ∃ τ, IsTriangleFamily (range ∘ (D.quadruple x₀ hx₀).curve 1)
      (range ∘ (D.quadruple x₀ hx₀).curve 2)
      (range ∘ (D.quadruple x₀ hx₀).curve 3) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ τ L)
    fun τ hτ => by
    obtain ⟨hne, G', hG, hGd, hGP⟩ := hQ τ hτ
    exact ⟨hne, G', hG, hGd, fun J hJ => ⟨hGP J hJ, τ, J.2⟩⟩
  refine ⟨L, hQL, fun c u => ?_⟩
  refine (hR c).triangleSum_eq_single D.isMoveTriple
    (hx.trans (by rw [(hR c).mk_first, hfirst c])) (hy c) (hz c) hw (hw₀ ▸ hwR c) (hT c)
    (D.upper.hasFlatDiscs_core D.waves.small' _) (hsp c) (D := D.templateTest (R c))
    (fun p hp => ⟨fun e => e.elim (fun e => e.elim (hp.1 1) (hp.1 2)) (hp.1 3), hp.2⟩)
    (fun z s p hp n hn => ?_) ?_ u
  · obtain ⟨g, -, hnn, hg⟩ := HS.exists_nonneg_domain_of_mem_triangleModuli Δ hfam s.2.2
    obtain ⟨⟨e₁, e₂⟩, e₃⟩ : (p ∉ circleSet (waveFamily F v' γ') ∧
        p ∉ circleSet (waveFamily F v γ)) ∧ p ∉ circleSet F.core := by
      simpa only [mem_union, not_or] using hp
    rw [(hg p e₁ e₂ e₃ n).1 hn]
    exact hnn p ⟨⟨trivial, fun h => h.elim e₁ e₂⟩, e₃⟩
  · exact (natCard_triangles_vanishing (M := D.quadruple x₀ hx₀) (i := 1) (j := 2) (l := 3)
      (by decide) (by decide)
      (by decide) L x (y c) (z₀ c) (D.templateTest (R c))).symm ▸ hL c

open Classical in
/-- **Cycles and products from regions at the meridian.**  As before, for regions of translates at
the meridian out of the middle halves of the tunnels that reach their frontiers off each step
with the cores: with the tunnels' triangles they are templates. -/
theorem IsStepSystem.exists_generic_product_of_regions [PreconnectedSpace S] [Fact (1 ≤ (3 : ℝ≥0∞))]
    (D : IsStepSystem T φT ι F a₀ δ₀ σ q N₀ ε b' b η L' L v' v γ' γ d r l₁ h₁ l₂ h₂) {x₀ : S}
    (hx₀ : ∀ i, x₀ ∉ circleSet (stepFamilies F v' v γ' γ i))
    (hadm : (D.quadruple x₀ hx₀).IsAdmissible) (Δ : MultiAnalyticData (D.quadruple x₀ hx₀))
    (I : MinusParity.SystemInputs) {w : Fin 3 → S} (hw₀ : w 0 = x₀)
    (hw : ∀ i, w i ∈ tripleOutside F (waveFamily F v' γ') (waveFamily F v γ) F.core)
    {Z : Set S} (hZ : IsPreconnected Z) (hZ₁ : w 1 ∈ Z) (hZ₂ : w 2 ∈ Z)
    (hZd : ∀ p ∈ Z, p ∉ circleSet (waveFamily F v' γ') ∪ circleSet (waveFamily F v γ))
    {G : ℝ × ℝ → S} {lo hi ρ s₁ s₂ : ℝ} {hh : ℝ → ℝ}
    (W : IsLensWindow (D.isMovePair.diagram
      (fun e => e.elim (hx₀ 1) (hx₀ 2) : x₀ ∉ circleSet (waveFamily F v' γ') ∪
        circleSet (waveFamily F v γ))) G lo hi ρ s₁ s₂ hh F.μ F.μ)
    (hwL : x₀ ∉ G '' lensSet s₁ s₂ hh)
    (hmeet : ∀ p ∈ range γ', p ∈ range γ → p = G (s₁, 0) ∨ p = G (s₂, 0))
    (hhat : (Δ.pairData 1 2 (by decide)).HoldsForGenericPath fun J =>
      (D.isMovePair.diagram (fun e => e.elim (hx₀ 1) (hx₀ 2) : x₀ ∉ circleSet
        (waveFamily F v' γ') ∪ circleSet (waveFamily F v γ))).hatDifferential J = 0)
    {κ : Type*} [Finite κ] {K₀ E₀ : κ → Set S} {Φ₀ : κ → S → ℂ} {Ψ₀ : κ → ℂ → S}
    {φ₀ : κ → OpenPartialHomeomorph S ℂ}
    (hreg : ∀ c, HS.IsTranslateRegion (circleSet F.core) (F.core F.μ) γ' γ (K₀ c) (E₀ c) (Φ₀ c)
      (Ψ₀ c) (φ₀ c))
    (hK : ∀ c k, k ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| ≤ 1 / 2 → F.band k p ∉ K₀ c)
    (hreach : ∀ c, HS.ReachesFrontier (circleSet (waveFamily F v' γ') ∪ circleSet F.core) (K₀ c) ∧
      HS.ReachesFrontier (circleSet (waveFamily F v γ) ∪ circleSet F.core) (K₀ c))
    (hfirst : ∀ c, Ψ₀ c (-1) = G (s₁, 0)) (hwR : ∀ c, x₀ ∉ K₀ c)
    (hvR : ∀ c, G (s₂, 0) ∉ K₀ c)
    {x : Gen (waveFamily F v' γ') (waveFamily F v γ)} {y : κ → Gen (waveFamily F v γ) F.core}
    {z₀ : κ → Gen (waveFamily F v' γ') F.core}
    (hx : x.1 = moveTuple F v' v (G (s₁, 0)))
    (hy : ∀ c, (y c).1 = moveTuple F v 0 (Ψ₀ c Complex.I))
    (hz : ∀ c, (z₀ c).1 = moveTuple F v' 0 (Ψ₀ c (-Complex.I))) (N m : ℕ) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace (D.quadruple x₀ hx₀).Surface
        (D.quadruple x₀ hx₀).d) : (D.quadruple x₀ hx₀).PathOn),
      ∃ P₁₂ P₂₃ P₁₃ : (D.quadruple x₀ hx₀).PathOn → Prop,
      (Δ.pairData 1 2 (by decide)).HoldsForGenericPath P₁₂ ∧
      (Δ.pairData 2 3 (by decide)).HoldsForGenericPath P₂₃ ∧
      (Δ.pairData 1 3 (by decide)).HoldsForGenericPath P₁₃ ∧
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 1 2 (by decide)).IsPath J₁ →
        (Δ.pairData 2 3 (by decide)).IsPath J₂ → (Δ.pairData 1 3 (by decide)).IsPath J₃ →
        P₁₂ J₁ → P₂₃ J₂ → P₁₃ J₃ →
        (∀ u, discSum (twistedValue N m) (waveFamily F v' γ') (waveFamily F v γ) w
          (show ℝ → ∀ p : SymmetricProductSpace S (t + 1),
            TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p
            from J₁) x u = 0) ∧
        (∀ c u, discSum (twistedValue N m) (waveFamily F v' γ') F.core w
          (show ℝ → ∀ p : SymmetricProductSpace S (t + 1),
            TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p
            from J₃) (z₀ c) u = 0) ∧
        (∀ c u, discSum (twistedValue N m) (waveFamily F v γ) F.core w
          (show ℝ → ∀ p : SymmetricProductSpace S (t + 1),
            TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p
            from J₂) (y c) u = 0) ∧
        ∀ Q, HoldsForGenericTriangleFamily (range ∘ (D.quadruple x₀ hx₀).curve 1)
            (range ∘ (D.quadruple x₀ hx₀).curve 2) (range ∘ (D.quadruple x₀ hx₀).curve 3)
            Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ Q →
          ∃ L, Q L ∧ ∀ c u,
            triangleSum (twistedValue N m) (waveFamily F v' γ') (waveFamily F v γ) F.core w
              (show ℂ → ∀ p : SymmetricProductSpace S (t + 1),
                TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) p
                from L) x (y c) u =
              if u = z₀ c then AddMonoidAlgebra.single ((K₀ c).indicator (1 : S → ZMod m) (w 2) -
                (K₀ c).indicator 1 (w 1)) 1 else 0 := by
  choose R hR hRK _ hRΨ using fun c => D.isMovePair.exists_templateRegions D.waves.det_ne (hreg c)
    (hK c) (MOV.crosses_symm (D.crosses 1 3 (by decide)))
    (MOV.crosses_symm (D.crosses 2 3 (by decide))) (hreach c)
  simp only [← hRK, ← hRΨ] at hfirst hwR hvR hy hz ⊢
  have hy' : ∀ c, (y c).1 = SymmetricProductSpace.mk fun k => (R c).Ψ k Complex.I := fun c =>
    (hy c).trans (hR c).mk_second.symm
  have hz' : ∀ c, (z₀ c).1 = SymmetricProductSpace.mk fun k => (R c).Ψ k (-Complex.I) := fun c =>
    (hz c).trans (hR c).mk_third.symm
  refine D.exists_generic_product hx₀ hadm Δ I hw₀ hw hZ hZ₁ hZ₂ hZd W hwL hmeet hhat hR hfirst
    hwR hvR hx hy' hz' (fun c => ?_) N m
  refine Δ.hasOddCountAt_rotatedTranslate (i := 1) (j := 2) (l := 3) (by decide) (by decide)
    (by decide) (R c).region (R c).disjoint (R c).other (hR c).reach_a (hR c).reach_b
    (hx.trans (by rw [← hfirst c]; exact (hR c).mk_first.symm)) (hy' c) (hz' c)
    (fun _ k hk => ?_) hadm
  rcases eq_or_ne k F.μ with rfl | hne
  · exact hwR c hk
  obtain ⟨u, ⟨hu, -, -⟩, e⟩ := (hR c).subset k hne hk
  refine (hw 0).2 k hne (u.1, 2 * u.2) (by rw [abs_mul, abs_two]; linarith) ?_
  show F.band k (u.1, 2 * u.2 / 2) = w 0
  rw [mul_div_cancel_left₀ _ two_ne_zero]
  exact e.trans hw₀.symm

end Generic

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
