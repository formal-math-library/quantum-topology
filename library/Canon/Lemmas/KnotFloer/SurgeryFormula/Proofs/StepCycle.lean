/-
The loops at the meridian of a pair of families of waves with a lens.
-/
import Canon.Lemmas.FloerAnalysis.CLS.JuxtaposeClass
import Canon.Lemmas.FloerAnalysis.CLS.ShiftedDomainBound
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.LensCounts
import Canon.Lemmas.FloerAnalysis.Flavours.DiscCounts
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.ProductSteps
import Canon.Lemmas.KnotFloer.SurgeryFormula.TwistedCounts
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.StepLens

/-!
# Loops at the meridian

Two families of waves whose curves at the meridian bound a lens between two of their crossings
have, when the hat differential vanishes and the diagram is admissible, a second class of index
one beside the lens.  The two together are a loop of index zero that misses the basepoint, has
both signs near a corner of the lens, and jumps once across each of the two curves: modulo the
jump it is constant out of the tunnels, where it takes the values `-1` and `0`.

## Main results

* `KnotFloer.SurgeryFormula.IsMovePair.moveTuple_mem`: the tops with a crossing at the meridian.
* `KnotFloer.SurgeryFormula.IsMovePair.exists_other_disc`: the second class.
* `KnotFloer.SurgeryFormula.IsMovePair.exists_meridian_loops`: the loops of every jump.
* `KnotFloer.SurgeryFormula.IsMovePair.two_mul_le_index`: the index from the rising corner.
* `KnotFloer.SurgeryFormula.IsMovePair.discSum_eq_zero`: the rising corner is a cycle.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery HeegaardFloer HeegaardFloer.CurveFamily SymmetricProductSpace
open FloerAnalysis.Isotopy (wave topPoint bandCurve)
open FloerAnalysis.Degeneration (Gen Cls Disc Orbits)

noncomputable section

namespace FloerAnalysis.MinusTriangle

/-- The counts of discs of multiplicity zero are the entries of the hat differential. -/
private theorem levelCount_zero {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d k : ℕ} [Subsingleton (Fin k)] {a b : Fin d → Set S}
    [Finite ↥(torus a ∩ torus b)] (w : Fin k → S) (i₀ : Fin k)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x y : ↥(torus a ∩ torus b)) :
    hatFloerDifferential SymmetricProductSpace.mk a b w w J (Finsupp.single x 1) y =
      levelCount SymmetricProductSpace.mk a b (w i₀) J x.1 y.1 0 := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk a ∩
      torus.model SymmetricProductSpace.mk b) := ‹_›
  rw [levelCount, if_neg (lt_irrefl 0)]
  exact (HatDifferential.single_apply x y).trans (HatDifferential.diskCount_congr fun _ _ =>
    and_congr_right fun _ => ⟨fun h => h i₀, fun h i => Subsingleton.elim i₀ i ▸ h⟩)

end FloerAnalysis.MinusTriangle

namespace KnotFloer.SurgeryFormula

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} {F : WindingFrame S (t + 1)}
  {va vb : ℝ × ℝ} {γa γb : Circle → S}

variable [RiemannSurface S]

/-- A loop of discs jumps by one number across every circle. -/
theorem exists_loop_jumps [CompactSpace S] [Nonempty S] {A B : Fin (t + 1) → Circle → S}
    (hA : IsCurveFamily A)
    (hB : IsCurveFamily B) {x : SymmetricProductSpace S (t + 1)}
    {c : WhitneyClass (torus (range ∘ A)) (torus (range ∘ B)) x x} {g : S → ℤ}
    (hg : IsDomain (range ∘ A) (range ∘ B) c g) :
    ∃ mA mB : Fin (t + 1) → ℤ,
      (∀ k θ, (∀ j, A k (Circle.exp θ) ∉ range (B j)) → HasJump g (A k) θ (mA k)) ∧
      ∀ k θ, (∀ j, B k (Circle.exp θ) ∉ range (A j)) → HasJump g (B k) θ (mB k) := by
  obtain ⟨s, t', u, w, es, et, eu, ew, hjA, hjB⟩ := exists_boundary_jumps hA hB hg
  have hturn : ∀ {P : Fin (t + 1) → Circle → S}, IsCurveFamily P → ∀ {u w : Fin (t + 1) → ℝ},
      SymmetricProductSpace.mk (fun k => P k (Circle.exp (u k))) =
        SymmetricProductSpace.mk (fun k => P k (Circle.exp (w k))) →
      ∀ k, ∃ m : ℤ, ∀ θ, crossCount θ (u k) (w k) = m := fun hP u w e k => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
      (congrFun ((isClosedEmbedding_mk_curves hP).injective e.symm) k)
    exact ⟨m, fun θ => by rw [hm, DomainDetermines.crossCount_add_int_mul]⟩
  choose mA hmA using hturn hA (es.trans et.symm)
  choose mB hmB using hturn hB (eu.trans ew.symm)
  exact ⟨mA, mB, fun k θ h => hmA k θ ▸ hjA k θ h, fun k θ h => hmB k θ ▸ hjB k θ h⟩

omit [RiemannSurface S] in
/-- The remainder of a jump by a multiple of `b` is no jump. -/
theorem hasJump_emod {f : S → ℤ} {c : Circle → S} {θ : ℝ} {a b : ℤ} (h : HasJump f c θ a)
    (hab : b ∣ a) : HasJump (fun p => f p % b) c θ 0 := by
  filter_upwards [h] with ε hε
  exact sub_eq_zero.2 (Int.emod_eq_emod_iff_emod_sub_eq_zero.2
    (Int.emod_eq_zero_of_dvd (hε ▸ hab)))

omit [RiemannSurface S] in
/-- A multiple jumps by the multiple. -/
theorem hasJump_zsmul {f : S → ℤ} {c : Circle → S} {θ : ℝ} {a : ℤ} (n : ℤ)
    (h : HasJump f c θ a) : HasJump (n • f) c θ (n * a) := by
  filter_upwards [h] with ε hε
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, hε]

variable [Nonempty S]

/-- **The powers of a loop of index zero.** -/
theorem exists_multiple_loop {d : ℕ} {A B : Fin d → Circle → S} (hA : IsCurveFamily A)
    (hB : IsCurveFamily B) (hAB : Crosses A B) {x : SymmetricProductSpace S d}
    (hx : x ∈ torus (range ∘ A) ∩ torus (range ∘ B))
    {c : WhitneyClass (torus (range ∘ A)) (torus (range ∘ B)) x x} {g : S → ℤ}
    (hg : IsDomain (range ∘ A) (range ∘ B) c g)
    (hμ : IsMaslovIndex (range ∘ A) (range ∘ B) c 0) (n : ℤ) :
    ∃ c' : WhitneyClass (torus (range ∘ A)) (torus (range ∘ B)) x x,
      IsDomain (range ∘ A) (range ∘ B) c' (n • g) ∧
        IsMaslovIndex (range ∘ A) (range ∘ B) c' 0 := by
  obtain ⟨r, -, -, hrd, hrμ⟩ := exists_inverse_class hA hB hAB hx hx c
  induction n using Int.induction_on with
  | zero =>
    exact ⟨juxtapose c r, by simpa using isDomain_juxtapose hx hx hx hg (hrd g hg),
      (isMaslovIndex_juxtapose hA hB hAB hx hx hx hμ (hrμ 0 hμ) 0).2 (by simp)⟩
  | succ i ih =>
    obtain ⟨c', h1, h2⟩ := ih
    exact ⟨juxtapose c' c, by simpa [add_smul] using isDomain_juxtapose hx hx hx h1 hg,
      (isMaslovIndex_juxtapose hA hB hAB hx hx hx h2 hμ 0).2 (by simp)⟩
  | pred i ih =>
    obtain ⟨c', h1, h2⟩ := ih
    exact ⟨juxtapose c' r,
      (isDomain_juxtapose hx hx hx h1 (hrd g hg)).congr fun p _ => by simp; ring,
      (isMaslovIndex_juxtapose hA hB hAB hx hx hx h2 (hrμ 0 hμ) 0).2 (by simp)⟩

namespace IsMovePair

variable (h : IsMovePair F va vb γa γb)

include h

omit [Nonempty S] in
/-- **The tops with a crossing at the meridian** are a common point of the two tori. -/
theorem moveTuple_mem {p : S} (hp : p ∈ range γa) (hp' : p ∈ range γb) :
    moveTuple F va vb p ∈
      torus (range ∘ waveFamily F va γa) ∩ torus (range ∘ waveFamily F vb γb) := by
  classical
  have hG : Isotopy.IsBandFamily (∅ : Set S) (tunnelBand F) := isBandFamily_tunnelBand
  have hsmall : ∀ {u : ℝ × ℝ}, |u.1| + |u.2| ≤ 1 / 4 →
      |((2 : ℝ) • u).1| + |((2 : ℝ) • u).2| < 1 := fun hu => by
    simp [abs_mul]
    linarith
  have key : ∀ {u : ℝ × ℝ}, |u.1| + |u.2| ≤ 1 / 4 → ∀ (γ : Circle → S) {k}, k ≠ F.μ →
      bandCurve (tunnelBand F) ((2 : ℝ) • u) k = waveFamily F u γ k := by
    intro u hu γ k hk
    funext e
    obtain ⟨s, rfl⟩ := Circle.exp_surjective e
    rw [IsMovePair.waveFamily_tunnel u γ hk, hG.bandCurve_exp (hsmall hu)]
  have htop : ∀ k, k ≠ F.μ → topPoint F.band va vb k ∈
      range (waveFamily F va γa k) ∩ range (waveFamily F vb γb k) := fun k hk => by
    have := Isotopy.topPoint_mem hG ((2 : ℝ) • va) ((2 : ℝ) • vb) k
    rwa [IsMovePair.topPoint_tunnelBand, key h.small γa hk, key h.small' γb hk] at this
  refine ⟨⟨_, fun k => ?_, rfl⟩, ⟨_, fun k => ?_, rfl⟩⟩ <;>
    rcases eq_or_ne k F.μ with rfl | hk <;>
    simp only [comp_apply, update_self, update_of_ne, ne_eq, not_false_eq_true, waveFamily_self, *]
  exacts [(htop k hk).1, (htop k hk).2]

omit h [RiemannSurface S] [Nonempty S] in
/-- A point off the two families is off their curves. -/
theorem mem_offCurves {p : S}
    (hp : p ∉ circleSet (waveFamily F va γa) ∪ circleSet (waveFamily F vb γb)) :
    p ∈ offCurves (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb) := by
  rw [offCurves_eq, iUnion_union_distrib]
  exact hp

variable {p₀ : S} (hp₀ : p₀ ∉ circleSet (waveFamily F va γa) ∪ circleSet (waveFamily F vb γb))
  {G : ℝ × ℝ → S} {lo hi ρ θ₁ θ₂ : ℝ} {hh : ℝ → ℝ}
  (L : IsLensWindow (h.diagram hp₀) G lo hi ρ θ₁ θ₂ hh F.μ F.μ)
  (hwL : p₀ ∉ G '' lensSet θ₁ θ₂ hh)
  {J : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {x y : Gen (waveFamily F va γa) (waveFamily F vb γb)}

include hwL

/-- **A second disc.**  When the differential vanishes and the lens counts oddly, some disc of
index one that misses the basepoint has another domain. -/
theorem exists_other_disc
    (hhat : (h.diagram hp₀).hatDifferential J = 0)
    (hμ : ∃ ψ : Cls (waveFamily F va γa) (waveFamily F vb γb) x y,
      IsDomain (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb) ψ
        ((G '' lensSet θ₁ θ₂ hh).indicator 1) ∧
      IsMaslovIndex (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb) ψ 1)
    (hodd : Odd (⋃ (ψ : Cls (waveFamily F va γa) (waveFamily F vb γb) x y)
      (_ : IsDomain (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb) ψ
        ((G '' lensSet θ₁ θ₂ hh).indicator 1)),
      unparametrizedModuli 𝓘(ℝ, Fin (t + 1) → ℂ) J (torus (range ∘ waveFamily F va γa))
        (torus (range ∘ waveFamily F vb γb)) x.1 y.1 ψ).ncard) :
    ∃ d : Disc (waveFamily F va γa) (waveFamily F vb γb) J x y,
      IsClassMultiplicity (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb) p₀ d.1.1 0 ∧
      ¬IsDomain (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb) d.1.1
        ((G '' lensSet θ₁ θ₂ hh).indicator 1) := by
  classical
  set D := h.diagram hp₀
  obtain ⟨ψ, hψ, hψμ⟩ := hμ
  by_contra hno
  push Not at hno
  have hoff : p₀ ∈ offCurves (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb) :=
    mem_offCurves hp₀
  have hodd' := Isotopy.LensTable.odd_natCard_discs (D := h.diagram hp₀) hψμ hψ hodd
  have e : {d : Disc (waveFamily F va γa) (waveFamily F vb γb) J x y //
      IsDomain (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb) d.1.1
        ((G '' lensSet θ₁ θ₂ hh).indicator 1)} ≃
      DiscLevels.LevelDisc (waveFamily F va γa) (waveFamily F vb γb) p₀ J x y 0 :=
    Equiv.subtypeEquivRight fun d => ⟨fun hd => (hd p₀ hoff 0).2
      (indicator_of_notMem hwL _).symm, hno d⟩
  replace hodd' : Odd (Nat.card (DiscLevels.LevelDisc (waveFamily F va γa) (waveFamily F vb γb) p₀
      J x y 0)) := Nat.card_congr e ▸ hodd'
  have hfin : Finite (DiscLevels.LevelDisc (waveFamily F va γa) (waveFamily F vb γb) p₀ J x y 0) :=
    Nat.finite_of_card_ne_zero hodd'.pos.ne'
  have : Finite ↥(torus (range ∘ waveFamily F va γa) ∩ torus (range ∘ waveFamily F vb γb)) :=
    finite_generators h.isCurveFamily h.isCurveFamily' h.crosses_families
  have hcount := DiscLevels.levelCount_eq_natCard h.isCurveFamily h.isCurveFamily'
    h.crosses_families hoff le_rfl hfin
  have hzero := MinusTriangle.levelCount_zero (a := range ∘ waveFamily F va γa)
    (b := range ∘ waveFamily F vb γb) (fun _ : Fin 1 => p₀) 0 J x y
  have h0 : D.hatDifferential J (Finsupp.single x 1) y = 0 := by rw [hhat]; rfl
  have hc0 : DiscLevels.count (waveFamily F va γa) (waveFamily F vb γb) p₀ J x y 0 = 0 :=
    hzero.symm.trans h0
  rw [hcount, ZMod.natCast_eq_zero_iff_even] at hc0
  exact (Nat.not_even_iff_odd.2 hodd') hc0

variable (hadm : (h.diagram hp₀).IsAdmissible)
  (hX : IsPreconnected (circleSet (waveFamily F 0 γb))ᶜ)
  (hp₀t : p₀ ∈ tunnelOutside F (waveFamily F va γa) (waveFamily F vb γb))

include L hadm hX hp₀t

/-- **The loops at the meridian.**  When the jumps of loops on the two curves at the meridian
cancel, every number is the jump of a loop of index zero at the lower end of the lens, and one
finite set near the other end sees both signs of all of them. -/
theorem exists_meridian_loops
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
    (hx : x.1 = moveTuple F va vb (G (θ₁, 0))) {U : Set S} (hU : U ∈ 𝓝 (G (θ₂, 0))) :
    ∃ T : Set S, T ⊆ U ∩ tunnelOutside F (waveFamily F va γa) (waveFamily F vb γb) ∧ T.Finite ∧
      ∀ n : ℤ, ∃ (c : Cls (waveFamily F va γa) (waveFamily F vb γb) x x) (g : S → ℤ),
        IsDomain (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb) c g ∧
        IsMaslovIndex (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb) c 0 ∧ g p₀ = 0 ∧
        (∀ θ, (∀ j, waveFamily F va γa F.μ (Circle.exp θ) ∉ range (waveFamily F vb γb j)) →
          HasJump g (waveFamily F va γa F.μ) θ (-n)) ∧
        (∀ θ, (∀ j, waveFamily F vb γb F.μ (Circle.exp θ) ∉ range (waveFamily F va γa j)) →
          HasJump g (waveFamily F vb γb F.μ) θ n) ∧
        ((∀ q ∈ T, g q ≤ 0) → g = 0) := by
  classical
  have := F.isOfType.compactSpace
  have hA : IsCurveFamily (waveFamily F va γa) := h.isCurveFamily
  have hB : IsCurveFamily (waveFamily F vb γb) := h.isCurveFamily'
  have hAB : Crosses (waveFamily F va γa) (waveFamily F vb γb) := h.crosses_families
  have hcorner : ∀ {θ}, θ = θ₁ ∨ θ = θ₂ → G (θ, 0) ∈ range γa ∧ G (θ, 0) ∈ range γb := fun hθ => by
    obtain ⟨ha, hb⟩ := (L.corner_mem hθ).2.2
    exact ⟨(waveFamily_self va γa) ▸ ha, (waveFamily_self vb γb) ▸ hb⟩
  set y : Gen (waveFamily F va γa) (waveFamily F vb γb) := ⟨moveTuple F va vb (G (θ₂, 0)),
    h.moveTuple_mem (hcorner (Or.inr rfl)).1 (hcorner (Or.inr rfl)).2⟩ with hy
  have hpx := (congrArg points hx).trans (points_moveTuple F va vb (G (θ₁, 0)))
  have hpy : points y.1 = _ := points_moveTuple F va vb (G (θ₂, 0))
  obtain ⟨ψ, hψ, hψμ⟩ := (L.exists_class (x := x) (y := y) hpx hpy).1
  obtain ⟨d, hd0, hdne⟩ := h.exists_other_disc hp₀ hwL hhat ⟨ψ, hψ, hψμ⟩ (hodd x y _ hpx hpy)
  obtain ⟨f, hf⟩ := exists_isDomain (a := range ∘ waveFamily F va γa)
    (b := range ∘ waveFamily F vb γb) d.1.1
  have hfnn : ∀ p ∈ offCurves (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb),
      0 ≤ f p := fun p hp =>
    hpos x y d.1.1 ⟨d.2.1, d.2.2⟩ p hp _ ((hf p hp _).2 rfl)
  have hoff₀ : p₀ ∈ offCurves (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb) :=
    mem_offCurves hp₀
  have hf0 : f p₀ = 0 := ((hf p₀ hoff₀ 0).1 hd0).symm
  have hw0 : ∀ m, (G '' lensSet θ₁ θ₂ hh).indicator (1 : S → ℤ) ((h.diagram hp₀).w m) =
      f ((h.diagram hp₀).w m) := fun _ =>
    (indicator_of_notMem hwL _).trans hf0.symm
  -- below the lens somewhere
  obtain ⟨r, hr, hrlt⟩ : ∃ r ∈ offCurves (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb),
      f r < (G '' lensSet θ₁ θ₂ hh).indicator 1 r := by
    by_contra hno
    push Not at hno
    exact hdne (hf.congr fun p hp => (PointedDiagram.eqOn_of_isDomain_of_le (D := h.diagram hp₀)
      hadm hψ hf
      hno hw0 hp).symm)
  have hrO : r ∈ (G '' lensSet θ₁ θ₂ hh) := by
    by_contra hn
    rw [indicator_of_notMem hn] at hrlt
    exact (hfnn r hr).not_gt hrlt
  have hfr : f r = 0 := by
    rw [indicator_of_mem hrO, Pi.one_apply] at hrlt
    have := hfnn r hr
    omega
  obtain ⟨y₀, hy₀, hO⟩ := L.mem_regions.1
  have hfO : ∀ p ∈ (G '' lensSet θ₁ θ₂ hh), f p = 0 := fun p hp => by
    have key : ∀ p ∈ (G '' lensSet θ₁ θ₂ hh), f p = f y₀ := fun p hp =>
      hf.eq_of_mem_connectedComponentIn (fun k => (isCompact_range (hA.continuous k)).isClosed)
        (fun k => (isCompact_range (hB.continuous k)).isClosed)
        hy₀ (show p ∈ connectedComponentIn (offCurves (range ∘ (h.diagram hp₀).lower)
          (range ∘ (h.diagram hp₀).upper)) y₀ by rw [hO]; exact hp)
    rw [key p hp, ← key r hrO, hfr]
  -- the loop
  obtain ⟨ψ', -, -, hψ'd, hψ'μ⟩ := exists_inverse_class hA hB hAB x.2 y.2 ψ
  set c₀ := juxtapose d.1.1 ψ'
  set g : S → ℤ := f - (G '' lensSet θ₁ θ₂ hh).indicator 1
  have hg : IsDomain (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb) c₀ g :=
    (isDomain_juxtapose x.2 y.2 x.2 hf (hψ'd _ hψ)).congr fun p _ => by
      simp only [g, Pi.add_apply, sub_eq_add_neg]
      rfl
  have hgμ : IsMaslovIndex (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb) c₀ 0 :=
    (isMaslovIndex_juxtapose hA hB hAB x.2 y.2 x.2 d.1.2 (hψ'μ 1 hψμ) 0).2 (by norm_num)
  have hg0 : g p₀ = 0 := by simp [g, hf0, indicator_of_notMem hwL]
  have hper := (h.diagram hp₀).isPeriodicDomain_sub hψ hf hw0
  -- the quarters at the falling corner
  obtain ⟨Ψ, hΨ, hax, hk⟩ : ∃ Ψ : OpenPartialHomeomorph S ℂ, IsStraightening 1 (G (θ₂, 0)) Ψ ∧
      (∀ x ∈ Ψ.source, (x ∈ circleSet (waveFamily F va γa) ↔ (Ψ x).im = 0) ∧
        (x ∈ circleSet (waveFamily F vb γb) ↔ (Ψ x).re = 0)) ∧
      ∀ k, quadrantPoint (CornerChart.onUniv Ψ) k ∈ G '' lensSet θ₁ θ₂ hh ↔ k = 3 :=
    L.isCornerQuarter (θ := θ₂) (q := 3) (Or.inr ⟨rfl, rfl⟩)
  set χ := CornerChart.onUniv Ψ
  have hchart := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
  have hreg : ∀ z ∉ circleSet (waveFamily F va γa) ∪ circleSet (waveFamily F vb γb),
      ∀ z' ∈ connectedComponentIn (circleSet (waveFamily F va γa) ∪ circleSet (waveFamily F vb γb))ᶜ
        z, g z' = g z :=
    eq_of_domain_component hA hB hg
  have hcr : G (θ₂, 0) ∈ circleSet (waveFamily F va γa) ∩ circleSet (waveFamily F vb γb) :=
    ⟨mem_iUnion.2 ⟨F.μ, (L.corner_mem (Or.inr rfl)).2.2.1⟩,
      mem_iUnion.2 ⟨F.μ, (L.corner_mem (Or.inr rfl)).2.2.2⟩⟩
  have hq : ∀ j, quadrantPoint χ j ∈
      offCurves (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb) := fun j =>
    mem_offCurves (hchart.cornerSet_subset j ⟨_, CornerChart.middle_mem_sector j, rfl⟩).2
  have hq3 : g (quadrantPoint χ 3) = -1 := by
    have hm : quadrantPoint χ 3 ∈ (G '' lensSet θ₁ θ₂ hh) := (hk 3).2 rfl
    simp only [g, Pi.sub_apply, indicator_of_mem hm, hfO _ hm, Pi.one_apply]; norm_num
  have hqnn : ∀ j, j ≠ 3 → 0 ≤ g (quadrantPoint χ j) := fun j hj => by
    have hm : quadrantPoint χ j ∉ (G '' lensSet θ₁ θ₂ hh) := fun e => hj ((hk j).1 e)
    simp only [g, Pi.sub_apply, indicator_of_notMem hm, sub_zero]; exact hfnn _ (hq j)
  have halt : CornerChart.alternatingSum g χ = 0 :=
    DomainBoundary.alternatingSum_eq_zero hper hcr hchart
  have hq1 : 1 ≤ g (quadrantPoint χ 1) := by
    have h0 := hqnn 0 (by decide)
    have h2 := hqnn 2 (by decide)
    change g (quadrantPoint χ 0) - g (quadrantPoint χ 1) + g (quadrantPoint χ 2) -
      g (quadrantPoint χ 3) = 0 at halt
    omega
  -- small points in the quarters
  have hK : IsClosed (⋃ j : Tunnel F, F.band j '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))) :=
    isClosed_iUnion_of_finite fun j => (F.isBand j.1).isClosed_image_middle
  have hvK : G (θ₂, 0) ∉ ⋃ j : Tunnel F, F.band j '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)) := by
    intro hm
    obtain ⟨j, p, ⟨-, hp⟩, e⟩ := mem_iUnion.1 hm
    obtain ⟨u, hu⟩ := (hcorner (Or.inr rfl)).1
    exact h.misses j.1 j.2 p (abs_le.2 hp) u (e.trans hu.symm)
  have hsymm : Tendsto (fun z => (χ.symm z : S)) (𝓝 0) (𝓝 (G (θ₂, 0))) := by
    have h0 : (0 : ℂ) ∈ χ.symm.source := by
      rw [χ.symm_source, hchart.1]
      exact mem_ball_self one_pos
    have h2 := (continuous_subtype_val.continuousAt.comp (χ.symm.continuousAt h0)).tendsto
    rwa [comp_apply, hchart.2.1] at h2
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.1
    (hsymm (inter_mem hU (hK.isOpen_compl.mem_nhds hvK)))
  have hpick : ∀ j, ∃ p ∈ U ∩ tunnelOutside F (waveFamily F va γa) (waveFamily F vb γb),
      g p = g (quadrantPoint χ j) := fun j => by
    obtain ⟨z, hz, hzr⟩ := Manifold3.exists_mem_sector_inter_ball j hr₀
    obtain ⟨hzU, hzK⟩ := hball hzr
    refine ⟨_, ⟨hzU, ?_, fun i hi p hp e => hzK (mem_iUnion.2 ⟨⟨i, hi⟩, (p.1, p.2 / 2), ?_, e⟩)⟩,
      CornerChart.apply_eq_quadrantPoint hreg hchart hz⟩
    · exact mem_offCurves (hchart.cornerSet_subset j ⟨z, hz, rfl⟩).2
    · refine ⟨trivial, abs_le.1 ?_⟩
      rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      linarith
  obtain ⟨l, hl, hgl⟩ := hpick 3
  obtain ⟨o, ho, hgo⟩ := hpick 1
  rw [hq3] at hgl
  have hgo1 : 1 ≤ g o := hgo ▸ hq1
  -- the jumps
  obtain ⟨mA, mB, hjA, hjB⟩ := exists_loop_jumps hA hB hg
  have hab := hopp x c₀ g _ _ hg hg0 (hjA F.μ) (hjB F.μ)
  set b := mB F.μ
  have hdvd : b ∣ mA F.μ := ⟨-1, by omega⟩
  have hmod : g l % b = g p₀ % b := by
    have hsafe : ∀ p ∈ tunnelOutside F (waveFamily F va γa) (waveFamily F vb γb), p ∉ range γb ∧
        p ∉ (⋃ i : Fin 2, circleSet (![waveFamily F va γa, waveFamily F vb γb] i)) ∪
          (circleSet (waveFamily F va γa) ∩ circleSet (waveFamily F vb γb)) := fun p hp => by
      refine ⟨fun e => hp.1 (Or.inr (mem_iUnion.2 ⟨F.μ, ?_⟩)), ?_⟩
      · simpa [waveFamily_self] using e
      · rw [iUnion_circleSet_two]
        exact fun e => hp.1 (e.elim id fun e => Or.inl e.1)
    refine eq_on_outside (C := ![waveFamily F va γa, waveFamily F vb γb])
      (Z := circleSet (waveFamily F va γa) ∩ circleSet (waveFamily F vb γb)) (γ := γb)
      (g := fun p => g p % b)
      (Fin.forall_fin_two.2 ⟨hA, hB⟩)
      (Fin.forall_fin_two.2 ⟨fun k hk u => waveFamily_mem_inner h.small γa hk u,
        fun k hk u => waveFamily_mem_inner h.small' γb hk u⟩)
      (finite_curves_inter hA hB hAB) (fun i i' hii => inter_circleSet_two _ _ hii) ?_
      h.smooth'.isEmbedding.continuous h.misses' hX
      (Fin.forall_fin_two.2 ⟨fun θ _ hθZ => ?_, fun θ hθ _ => ?_⟩) hl.2.2 (hsafe l hl.2).1
      (hsafe l hl.2).2 hp₀t.2 (hsafe p₀ hp₀t).1 (hsafe p₀ hp₀t).2
    · rw [iUnion_circleSet_two]
      exact fun u hu u' hu' => congrArg (· % b) (hreg u hu u' hu')
    · exact hasJump_emod (hjA F.μ θ fun j hj => hθZ ⟨mem_iUnion.2 ⟨F.μ, mem_range_self _⟩,
        mem_iUnion.2 ⟨j, hj⟩⟩) hdvd
    · exact absurd ⟨_, (congrFun (waveFamily_self vb γb) _).symm⟩ hθ
  have hb : b = 1 ∨ b = -1 := by
    rw [hgl, hg0, Int.zero_emod] at hmod
    exact Int.isUnit_iff.1 (isUnit_of_dvd_one (Int.dvd_neg.1 (Int.dvd_of_emod_eq_zero hmod)))
  have hbb : b * b = 1 := by rcases hb with e | e <;> simp [e]
  -- the multiples
  refine ⟨{l, o}, fun p hp => ?_, (finite_singleton o).insert l, fun n => ?_⟩
  · rcases hp with rfl | rfl
    exacts [hl, ho]
  obtain ⟨c, hc, hcμ⟩ := exists_multiple_loop hA hB hAB x.2 hg hgμ (n * b)
  refine ⟨c, _, hc, hcμ, by simp [hg0], fun θ hθ => ?_, fun θ hθ => ?_, fun hT => ?_⟩
  · have e := hasJump_zsmul (n * b) (hjA F.μ θ hθ)
    rwa [show n * b * mA F.μ = -n by
      rw [show mA F.μ = -b by omega, mul_neg, mul_assoc, hbb, mul_one]] at e
  · have e := hasJump_zsmul (n * b) (hjB F.μ θ hθ)
    rwa [mul_assoc, hbb, mul_one] at e
  · have e₁ := hT l (Or.inl rfl)
    have e₂ := hT o (Or.inr rfl)
    simp only [Pi.smul_apply, smul_eq_mul, hgl] at e₁ e₂
    have h0 : n * b = 0 := by nlinarith
    rw [h0, zero_smul]

omit hwL hadm hX hp₀t in
/-- **The lens replaced at the falling corner.**  A tuple through it has a companion through the
rising one, with a class of the lens between them. -/
theorem exists_lens_companion {z : Gen (waveFamily F va γa) (waveFamily F vb γb)}
    {f : Fin (t + 1) → S} (hf : ∀ k, f k ∈ range (waveFamily F va γa k))
    (hz : SymmetricProductSpace.mk f = z.1) (hμ : f F.μ = G (θ₂, 0)) :
    ∃ (z' : Gen (waveFamily F va γa) (waveFamily F vb γb))
      (ψ : Cls (waveFamily F va γa) (waveFamily F vb γb) z' z),
      G (θ₁, 0) ∈ points z'.1 ∧
      IsDomain (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb) ψ
        ((G '' lensSet θ₁ θ₂ hh).indicator 1) ∧
      IsMaslovIndex (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb) ψ 1 := by
  classical
  obtain ⟨hua, hub⟩ := (L.corner_mem (Or.inl rfl)).2.2
  obtain ⟨g, hg, hgz⟩ := z.2.2
  obtain ⟨σ, hσ'⟩ := (SymmetricProductSpace.mk_eq_mk_iff g f).1 (hgz.trans hz.symm)
  have hσ : ∀ k, f k = g (σ k) := fun k => congrFun hσ' k
  have hσμ : σ F.μ = F.μ := by
    by_contra hne
    have hm : G (θ₂, 0) ∈ range (waveFamily F vb γb F.μ) := (L.corner_mem (Or.inr rfl)).2.2.2
    refine disjoint_left.1 (h.isCurveFamily'.disjoint hne) ?_ hm
    rw [← hμ, hσ]
    exact hg _
  have hrest : ∀ k, k ≠ F.μ → f k ∈ range (waveFamily F vb γb (σ k)) ∧ σ k ≠ F.μ := fun k hk =>
    ⟨by rw [hσ]; exact hg _, fun e => hk (σ.injective (e.trans hσμ.symm))⟩
  set f' := update f F.μ (G (θ₁, 0)) with hf'
  have hA' : SymmetricProductSpace.mk f' ∈ torus (range ∘ waveFamily F va γa) := by
    refine ⟨f', fun k => ?_, rfl⟩
    rcases eq_or_ne k F.μ with rfl | hk
    · rw [hf', update_self]; exact hua
    · rw [hf', update_of_ne hk]; exact hf k
  have hB' : SymmetricProductSpace.mk f' ∈ torus (range ∘ waveFamily F vb γb) := by
    refine ⟨fun k => f' (σ.symm k), fun k => ?_, ?_⟩
    · show f' (σ.symm k) ∈ range (waveFamily F vb γb k)
      rcases eq_or_ne k F.μ with rfl | hk
      · rw [σ.symm_apply_eq.2 hσμ.symm, hf', update_self]; exact hub
      · have hk' : σ.symm k ≠ F.μ := fun e => hk (by rw [← σ.apply_symm_apply k, e, hσμ])
        rw [hf', update_of_ne hk']
        have := (hrest _ hk').1
        rwa [σ.apply_symm_apply] at this
    · exact (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ, funext fun k => by simp⟩
  have hpts : ∀ (q : S), points (SymmetricProductSpace.mk (update f F.μ q)) =
      q ::ₘ ((Finset.univ.erase F.μ).val.map f) := fun q => by
    rw [points_mk, ← Fin.univ_val_map, ← Finset.insert_erase (Finset.mem_univ F.μ),
      Finset.insert_val_of_notMem (by simp), Multiset.map_cons, update_self,
      Finset.insert_erase (Finset.mem_univ F.μ)]
    exact congrArg _ (Multiset.map_congr rfl fun k hk =>
      update_of_ne (Finset.mem_erase.1 (Finset.mem_def.2 hk)).1 _ _)
  have hz2 : points z.1 = G (θ₂, 0) ::ₘ ((Finset.univ.erase F.μ).val.map f) := by
    rw [← hz, ← hpts, ← hμ, update_eq_self]
  obtain ⟨ψ, hψ, hψμ⟩ :=
    (L.exists_class (x := ⟨_, hA', hB'⟩) (y := z) (hpts _) hz2).1
  exact ⟨⟨_, hA', hB'⟩, ψ, by rw [hpts]; exact Multiset.mem_cons_self _ _, hψ, hψμ⟩

omit hadm in
/-- **The index from the rising corner**: twice the multiplicity at the basepoint is at most
the index. -/
theorem two_mul_le_index
    (hmeet : ∀ q ∈ range γa, q ∈ range γb → q = G (θ₁, 0) ∨ q = G (θ₂, 0))
    (hx : x.1 = moveTuple F va vb (G (θ₁, 0)))
    (hloop : ∀ n : ℤ, ∃ (c : Cls (waveFamily F va γa) (waveFamily F vb γb) x x) (g : S → ℤ),
      IsDomain (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb) c g ∧
      IsMaslovIndex (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb) c 0 ∧ g p₀ = 0 ∧
      ∀ θ, (∀ j, waveFamily F va γa F.μ (Circle.exp θ) ∉ range (waveFamily F vb γb j)) →
        HasJump g (waveFamily F va γa F.μ) θ (-n))
    {z : Gen (waveFamily F va γa) (waveFamily F vb γb)}
    {φ : Cls (waveFamily F va γa) (waveFamily F vb γb) x z} {f : S → ℤ} {μ : ℤ}
    (hf : IsDomain (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb) φ f)
    (hμ : IsMaslovIndex (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb) φ μ) :
    2 * f p₀ ≤ μ := by
  classical
  have hA := h.isCurveFamily
  have hB := h.isCurveFamily'
  have hAB := h.crosses_families
  have := F.isOfType.compactSpace
  obtain ⟨fz, hfz, hzf⟩ := z.2.1
  obtain ⟨gz, hgz, hzg⟩ := z.2.2
  -- the meridian point of the end
  have hfμ : fz F.μ ∈ range γb := by
    obtain ⟨σ, hσ'⟩ := (SymmetricProductSpace.mk_eq_mk_iff gz fz).1 (hzg.trans hzf.symm)
    have hσ : fz F.μ = gz (σ F.μ) := congrFun hσ' F.μ
    obtain ⟨u, hu⟩ := hfz F.μ
    obtain ⟨w, hw⟩ := hgz (σ F.μ)
    obtain ⟨-, hcase⟩ := waveFamily_cases (h.small.trans (by norm_num))
      (h.small'.trans (by norm_num)) h.misses h.misses'
      (show waveFamily F va γa F.μ u = waveFamily F vb γb (σ F.μ) w by rw [hu, hw, hσ])
    obtain ⟨-, he⟩ := hcase.resolve_left fun e => e.1 rfl
    exact ⟨w, he.symm.trans (by rw [← hu, waveFamily_self])⟩
  -- a companion through the rising corner, with a smaller index
  obtain ⟨z', φ', f', μ', hpz, hf', hμ', hf'0, hle⟩ : ∃ (z' : Gen (waveFamily F va γa)
      (waveFamily F vb γb)) (φ' : Cls (waveFamily F va γa) (waveFamily F vb γb) x z')
      (f' : S → ℤ) (μ' : ℤ), G (θ₁, 0) ∈ points z'.1 ∧
      IsDomain (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb) φ' f' ∧
      IsMaslovIndex (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb) φ' μ' ∧
      f' p₀ = f p₀ ∧ μ' ≤ μ := by
    rcases hmeet _ ((waveFamily_self va γa) ▸ hfz F.μ) hfμ with e | e
    · exact ⟨z, φ, f, μ, hzf ▸ SymmetricProductSpace.mem_points_mk.2 ⟨_, e⟩, hf, hμ, rfl, le_rfl⟩
    obtain ⟨z', ψ, hpz, hψ, hψμ⟩ := h.exists_lens_companion hp₀ L hfz hzf e
    obtain ⟨r, -, -, hrd, hrμ⟩ := exists_inverse_class hA hB hAB z'.2 z.2 ψ
    refine ⟨z', juxtapose φ r, _, μ - 1, hpz, isDomain_juxtapose x.2 z.2 z'.2 hf (hrd _ hψ),
      (isMaslovIndex_juxtapose hA hB hAB x.2 z.2 z'.2 hμ (hrμ 1 hψμ) _).2 (by ring), ?_, by omega⟩
    rw [Pi.add_apply, Pi.neg_apply, indicator_of_notMem hwL]
    simp
  -- its passage on the first curve is whole turns
  obtain ⟨s, t', u, w, es, et, -, -, hjA, -⟩ := exists_boundary_jumps hA hB hf'
  have hpick : ∀ (r : Fin (t + 1) → ℝ) (q : Gen (waveFamily F va γa) (waveFamily F vb γb)),
      SymmetricProductSpace.mk (fun k => waveFamily F va γa k (Circle.exp (r k))) = q.1 →
      G (θ₁, 0) ∈ points q.1 → waveFamily F va γa F.μ (Circle.exp (r F.μ)) = G (θ₁, 0) := by
    intro r q e hm
    rw [← e] at hm
    obtain ⟨k, hk⟩ := SymmetricProductSpace.mem_points_mk.1 hm
    rcases eq_or_ne k F.μ with rfl | hne
    · exact hk
    · exact absurd (show G (θ₁, 0) ∈ range (waveFamily F va γa k) from ⟨_, hk⟩)
        (disjoint_right.1 (hA.disjoint hne) (L.corner_mem (Or.inl rfl)).2.2.1)
  have hex : G (θ₁, 0) ∈ points x.1 := by
    rw [hx, points_moveTuple]
    exact Multiset.mem_cons_self _ _
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
    (hA.injective F.μ ((hpick t' z' et hpz).trans (hpick s x es hex).symm))
  obtain ⟨c, g, hg, hgμ, hg0, hjg⟩ := hloop m
  -- no passage left
  have hd := isDomain_juxtapose x.2 x.2 z'.2 hg hf'
  have hflat : ∀ θ, (∀ j, waveFamily F va γa F.μ (Circle.exp θ) ∉
      range (waveFamily F vb γb j)) → HasJump (g + f') (waveFamily F va γa F.μ) θ 0 :=
        fun θ hθ => by
    have e := (hjg θ hθ).add (hjA F.μ θ hθ)
    rwa [hm, DomainDetermines.crossCount_add_int_mul, neg_add_cancel] at e
  obtain ⟨Dg, hDg0, hDg⟩ := h.exists_degree hp₀
  have htop : Dg x = 0 := (hDg0 x).2 fun k hk => by
    rw [hx, points_moveTuple]
    exact Multiset.mem_cons_of_mem (Multiset.mem_map.2
      ⟨k, Finset.mem_def.1 (Finset.mem_erase.2 ⟨hk, Finset.mem_univ k⟩), rfl⟩)
  have key := hDg x htop z' _ _ ((g + f') p₀) (g + f')
    ((isMaslovIndex_juxtapose hA hB hAB x.2 x.2 z'.2 hgμ hμ' μ').2 (by ring)) hd
    fun p hp => h.eq_on_tunnelOutside hX hd hflat hp hp₀t
  simp only [Pi.add_apply, hg0, zero_add, hf'0] at key
  omega

omit hadm in
/-- **The rising corner is a cycle.**  When the labels agree on all domains its twisted sums of
discs vanish. -/
theorem discSum_eq_zero {N m : ℕ} {w : Fin 3 → S} (hw₀ : w 0 = p₀)
    (hw : ∀ i, w i ∈ offCurves (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb))
    (hlabel : ∀ (z : Gen (waveFamily F va γa) (waveFamily F vb γb))
      (φ : Cls (waveFamily F va γa) (waveFamily F vb γb) x z) (f : S → ℤ),
      IsDomain (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb) φ f → f (w 1) = f (w 2))
    (hmeet : ∀ q ∈ range γa, q ∈ range γb → q = G (θ₁, 0) ∨ q = G (θ₂, 0))
    (hx : x.1 = moveTuple F va vb (G (θ₁, 0)))
    (hloop : ∀ n : ℤ, ∃ (c : Cls (waveFamily F va γa) (waveFamily F vb γb) x x) (g : S → ℤ),
      IsDomain (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb) c g ∧
      IsMaslovIndex (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb) c 0 ∧ g p₀ = 0 ∧
      ∀ θ, (∀ j, waveFamily F va γa F.μ (Circle.exp θ) ∉ range (waveFamily F vb γb j)) →
        HasJump g (waveFamily F va γa F.μ) θ (-n))
    (hpos : ∀ (x y : Gen (waveFamily F va γa) (waveFamily F vb γb))
      (φ : Cls (waveFamily F va γa) (waveFamily F vb γb) x y),
      (Orbits (waveFamily F va γa) (waveFamily F vb γb) J φ).Nonempty →
      ∀ p ∈ offCurves (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb), ∀ n,
        IsClassMultiplicity (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb) p φ n → 0 ≤ n)
    (hhat : (h.diagram hp₀).hatDifferential J = 0)
    (y : Gen (waveFamily F va γa) (waveFamily F vb γb)) :
    Weighted.discSum (twistedValue N m) (waveFamily F va γa) (waveFamily F vb γb) w J x y = 0 := by
  classical
  have hoff := mem_offCurves (va := va) (vb := vb) (F := F) hp₀
  have hall : ∀ d : Disc (waveFamily F va γa) (waveFamily F vb γb) J x y,
      IsClassMultiplicity (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb) p₀ d.1.1 0 ∧
      Weighted.discWeight (twistedValue N m) (waveFamily F va γa) (waveFamily F vb γb) w J d =
        1 := by
    intro d
    obtain ⟨f, hf⟩ := exists_isDomain (a := range ∘ waveFamily F va γa)
      (b := range ∘ waveFamily F vb γb) d.1.1
    have hnn : ∀ p ∈ offCurves (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb),
        0 ≤ f p := fun p hp => hpos x y d.1.1 ⟨d.2.1, d.2.2⟩ p hp _ ((hf p hp _).2 rfl)
    have h0 : f p₀ = 0 := by
      have := h.two_mul_le_index hp₀ L hwL hX hp₀t hmeet hx hloop hf d.1.2
      have := hnn p₀ hoff
      omega
    refine ⟨(hf p₀ hoff 0).2 h0.symm, ?_⟩
    rw [Weighted.discWeight, weight_twistedValue]
    unfold Degeneration.exponent
    simp only [Degeneration.exponentOf_eq (n := fun i => f (w i))
      fun i k => hf (w i) (hw i) k, hlabel y d.1.1 f hf, hw₀, h0, sub_self, Int.toNat_zero,
      pow_zero]
    rfl
  rw [Weighted.discSum]
  simp only [fun d => (hall d).2]
  rcases finite_or_infinite (Disc (waveFamily F va γa) (waveFamily F vb γb) J x y) with hfin | hinf
  swap
  · rcases eq_or_ne (1 : TwistedRing N m) 0 with h1 | h1
    · simp [h1]
    · refine finsum_of_infinite_support ?_
      rw [Function.support_const h1]
      exact Set.infinite_univ
  have := Fintype.ofFinite (Disc (waveFamily F va γa) (waveFamily F vb γb) J x y)
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
  have e := Equiv.subtypeUnivEquiv (p := fun d : Disc (waveFamily F va γa) (waveFamily F vb γb)
      J x y =>
    IsClassMultiplicity (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb) p₀ d.1.1 0)
    fun d => (hall d).1
  rw [← Nat.card_congr e]
  have hlev : Finite (DiscLevels.LevelDisc (waveFamily F va γa) (waveFamily F vb γb) p₀ J x y 0) :=
    Finite.of_equiv _ e.symm
  have : Finite ↥(torus (range ∘ waveFamily F va γa) ∩ torus (range ∘ waveFamily F vb γb)) :=
    finite_generators h.isCurveFamily h.isCurveFamily' h.crosses_families
  have hzero := MinusTriangle.levelCount_zero (a := range ∘ waveFamily F va γa)
    (b := range ∘ waveFamily F vb γb) (fun _ : Fin 1 => p₀) 0 J x y
  have hh0 : (h.diagram hp₀).hatDifferential J (Finsupp.single x 1) y = 0 := by rw [hhat]; rfl
  have hc0 : DiscLevels.count (waveFamily F va γa) (waveFamily F vb γb) p₀ J x y 0 = 0 :=
    hzero.symm.trans hh0
  rw [DiscLevels.levelCount_eq_natCard h.isCurveFamily h.isCurveFamily' h.crosses_families hoff
    le_rfl hlev, ZMod.natCast_eq_zero_iff_even] at hc0
  obtain ⟨k, hk⟩ := hc0
  have h2 : (2 : TwistedRing N m) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) (TwistedRing N m)) 2, show (2 : ZMod 2) = 0 from rfl,
      map_zero]
  rw [hk, ← two_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two, h2, zero_mul, zero_mul]


end IsMovePair

end KnotFloer.SurgeryFormula

end
