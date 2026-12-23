/-
The order of the generators of a class of a twisted curve.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.KnotFloer.SurgeryFormula.LevelTriangles
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.WindingRelation
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FractionalRadius
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FractionalWindow
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedQuadruple
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedSpiral

/-!
# The hook of a class of a twisted curve is triangular

The generator of the class of `t` over a generator `p` of the knot's diagram is on the strand of
`a + ⌊t / q⌋ - A p` turns in the descent.  A selected triangle from it to `r` on the hook of
`⌊t / q⌋` has a non-negative domain without jump across the curve, which vanishes at `w` for
`A r ≤ ⌊t / q⌋` and at `z` otherwise.  Seen from the far points it is then a domain of the knot's
diagram from `p` to `r` that vanishes at the far point of that side, so that those of the first
kind start at `A p ≤ ⌊t / q⌋`.  By admissibility they form no cycle.

## Main definitions

* `KnotFloer.SurgeryFormula.HookStep`: the steps.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.crossHeight_spec`: the height in the descent.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.hookStep_of_natCard_ne_zero`: the entries are steps.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.not_transGen_hookStep`: no cycle.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 Manifold3.TunnelFilling
  FloerAnalysis FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

/-- The strand of the class `t` over the generator `p` of the knot's diagram. -/
def generatorStrand {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
    (F : WindingFrame S d) (q a : ℕ) (Hb : Fin d → ℝ → ℝ) (t : ℤ)
    (p : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core))) : ℤ :=
  classStrand q a t (baseTurns F.s₀ F.μ Hb (torusParam F.core p.1))

/-- *A step on the hook of `⌊t / q⌋`*: a selected domain from the point of the class of `t` over
`p` to `r` that vanishes at `w` for a level of `r` at most `⌊t / q⌋` and at `z` for the others. -/
def HookStep {t₀ : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    (F : WindingFrame S (t₀ + 1)) (a₀ δ₀ : ℝ) (q : ℕ) (N : ℤ) (L : ℤ → ℝ → ℝ)
    (γ : Circle → S) (a : ℕ) (x₀ : ℝ) (Hb : Fin (t₀ + 1) → ℝ → ℝ) (t : ℤ)
    (p r : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core))) : Prop :=
  p ≠ r ∧ ∃ (θ : ℝ) (f : S → ℤ),
    IsSelectedDomain F a₀ δ₀ q N L γ a x₀ (torusParam F.core p.1) (generatorStrand F q a Hb t p) θ
      r.1 f ∧
    (F.coreGrading Hb r.1 ≤ t / q ∧ f F.wPoint = 0 ∨
      t / q < F.coreGrading Hb r.1 ∧ f F.zPoint = 0)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t₀ : ℕ} {T : Knot.Tube K} {φT : Fin t₀ → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t₀ + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}
  {Hb : Fin (t₀ + 1) → ℝ → ℝ} {M : Fin (t₀ + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ} {Hw : ℝ → ℝ}
  {x₀ : ℝ} {t : ℤ}

omit [RiemannSurface S] in
/-- A generator of the knot's diagram is a crossing tuple of its parameters. -/
theorem isCrossingTuple_torusParam (p : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core))) :
    IsCrossingTuple (range ∘ F.lower) F.core (torusParam F.core p.1) :=
  mk_mem_torus_iff.1 (mem_of_eq_of_mem (mk_torusParam (c := F.core) p.2.2) p.2.1)

omit [RiemannSurface S] in
/-- The turns of the strand of a class over a generator. -/
theorem generatorStrand_ediv (hq : 0 < q)
    (p : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core))) :
    generatorStrand F q a Hb t p / q = a + t / q - F.coreGrading Hb p.1 := by
  rw [generatorStrand, classStrand_ediv hq, WindingFrame.coreGrading]
  ring

omit [RiemannSurface S] in
/-- The residue of the strand of a class over a generator. -/
theorem generatorStrand_emod (p : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core))) :
    generatorStrand F q a Hb t p % q = t % q := by
  rw [generatorStrand, classStrand, add_comm, Int.add_mul_emod_self_left]

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)

include D

omit [RiemannSurface S] in
/-- **The height in the descent**: a strand of the window of classes takes the level of a
generator of the knot at a height below a half. -/
theorem crossHeight_spec {ρ : Fin (t₀ + 1) → Circle}
    (hρ : IsCrossingTuple (range ∘ F.lower) F.core ρ) {j : ℤ}
    (hj : j ∈ Ico (max 0 (-n)) (q * m + min 0 n)) :
    |crossHeight (twistLevel q n m a ε (b + c)) (coreLevel F.s₀ (ρ F.μ)) j| < 1 / 2 ∧
      twistLevel q n m a ε (b + c) j
          (crossHeight (twistLevel q n m a ε (b + c)) (coreLevel F.s₀ (ρ F.μ)) j) =
        coreLevel F.s₀ (ρ F.μ) := by
  obtain ⟨i, hi⟩ := exists_coreLevel_mem hρ
  have hwin := isClassWindow_twistLevel (n := n) D.second.gap.toIsSlotGap D.second.strands.pos
    D.width_pos
    (show |b + c - F.s₀| + ε * q < η by
      rw [abs_of_pos (by linarith [D.radius_lt])]
      linarith [D.lt_gap, D.neg]) D.turns_lt
  obtain ⟨⟨-, he⟩, huniq⟩ := hwin.crossHeight_spec hi (coreLevel_mem _ _) hj
  obtain ⟨h1, h2⟩ := D.descentHeight_spec hi (j := j)
    ⟨(le_max_left _ _).trans hj.1, by linarith [hj.2, min_le_left 0 n]⟩
  refine ⟨?_, he⟩
  rw [← huniq _ (abs_lt.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩) h2]
  exact abs_lt.2 h1

variable (hx₀ : x₀ ∈ Ioo (a₀ + δ₀ * (3 / 4)) (a₀ + 2 * π - δ₀ * (3 / 4)))
  (hrange : ∀ p, generatorStrand F q a Hb t p ∈ Ico (max 0 (-n)) (q * m + min 0 n))

include hx₀ hrange

/-- **The values at the far points** of a step, and where one below starts. -/
theorem HookStep.exists_outside {p r : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core))}
    (h : HookStep F a₀ δ₀ q (n + q * m) (twistLevel q n m a ε (b + c)) δ a x₀ Hb t p r) :
    ∃ f g : S → ℤ,
      WindingFrame.IsRadialDomain F (fractionalFamily F δ) (torusParam F.core p.1) r.1 f ∧
      WindingFrame.IsOutsideExtension F (fractionalFamily F δ) f g ∧
      (F.band F.μ (F.s₀, -(3 / 4)) ∈ (univ \ (circleSet F.lower ∪ circleSet F.core)) \ F.halfBands →
        F.coreGrading Hb r.1 ≤ t / q →
          F.coreGrading Hb p.1 ≤ t / q ∧ g (F.band F.μ (F.s₀, -(3 / 4))) = 0) ∧
      (F.band F.μ (F.s₀, 3 / 4) ∈ (univ \ (circleSet F.lower ∪ circleSet F.core)) \ F.halfBands →
        t / q < F.coreGrading Hb r.1 → g (F.band F.μ (F.s₀, 3 / 4)) = 0) := by
  obtain ⟨-, θ, f, hf, hcase⟩ := h
  obtain ⟨hj0, hj1⟩ := hrange p
  obtain ⟨g, hg⟩ := hf.exists_extension D.second hx₀
  obtain ⟨hw, hz⟩ := D.far_values hx₀ hf ((le_max_left _ _).trans hj0)
    (by linarith [min_le_left 0 n]) hg
  rw [generatorStrand_ediv D.second.strands.pos] at hw hz
  refine ⟨f, g, hf.isRadialDomain D.second, hg, fun hu hle => ?_, fun hu hlt => ?_⟩
  · obtain ⟨-, h0⟩ := hcase.resolve_right fun h' => not_lt.2 hle h'.1
    have := (hg.2 _ hu).1
    omega
  · obtain ⟨-, h0⟩ := hcase.resolve_left fun h' => not_le.2 hlt h'.1
    have := (hg.2 _ hu).1
    omega

/-- **No cycle.**  In a diagram of the knot that is admissible at both far points beside the
basepoints the steps form no cycle. -/
theorem not_transGen_hookStep {Q K' : Set S} {circ : S → Fin (t₀ + 1)} {lo hi : S → ℝ}
    {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {qd : S → ZMod 4 → S}
    (hfar : HS.IsFarData F.lower F.core Q K' circ lo hi ch qd) (hHK : Disjoint F.halfBands K')
    (hw : F.band F.μ (F.s₀, -(3 / 4)) ∈ Q) (hz : F.band F.μ (F.s₀, 3 / 4) ∈ Q)
    (hadmw : IsAdmissibleDiagram univ F.lower F.core {F.band F.μ (F.s₀, -(3 / 4))})
    (hadmz : IsAdmissibleDiagram univ F.lower F.core {F.band F.μ (F.s₀, 3 / 4)})
    (p : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core))) :
    ¬ Relation.TransGen
      (HookStep F a₀ δ₀ q (n + q * m) (twistLevel q n m a ε (b + c)) δ a x₀ Hb t) p p := by
  intro h
  have hwo := WindingFrame.far_mem_outside hfar hHK hw
  have hzo := WindingFrame.far_mem_outside hfar hHK hz
  have he : Injective fun p : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) =>
      torusParam F.core p.1 := fun p r (e : torusParam F.core p.1 = torusParam F.core r.1) =>
    Subtype.ext ((mk_torusParam (c := F.core) p.2.2).symm.trans
      (by rw [e]; exact mk_torusParam (c := F.core) r.2.2))
  have hsplit : Relation.TransGen (fun p r =>
      (F.coreGrading Hb r.1 ≤ t / q ∧
          HookStep F a₀ δ₀ q (n + q * m) (twistLevel q n m a ε (b + c)) δ a x₀ Hb t p r) ∨
        (t / q < F.coreGrading Hb r.1 ∧
          HookStep F a₀ δ₀ q (n + q * m) (twistLevel q n m a ε (b + c)) δ a x₀ Hb t p r)) p p :=
    Relation.TransGen.mono (fun p r h => (le_or_gt _ _).imp (⟨·, h⟩) (⟨·, h⟩)) _ _ h
  rcases transGen_self_cases (P := fun p : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) =>
      F.coreGrading Hb p.1 ≤ t / q)
    (fun p r h => by
      obtain ⟨f, g, -, -, hb, -⟩ := HookStep.exists_outside D hx₀ hrange h.2
      exact ⟨(hb hwo h.1).1, h.1⟩)
    (fun p r h => not_le.2 h.1) hsplit with h' | h'
  · refine WindingFrame.not_transGen_self_of_radialDomains hfar hHK hw hadmw he
      isCrossingTuple_torusParam (fun p r hpr => ?_) p h'
    obtain ⟨hle, hst⟩ := hpr
    obtain ⟨f, g, hr, hg, hb, -⟩ := HookStep.exists_outside D hx₀ hrange hst
    exact ⟨hst.1, _, f, g, (mk_torusParam (c := F.core) r.2.2).symm ▸ hr, hg, (hb hwo hle).2⟩
  · refine WindingFrame.not_transGen_self_of_radialDomains hfar hHK hz hadmz he
      isCrossingTuple_torusParam (fun p r hpr => ?_) p h'
    obtain ⟨hlt, hst⟩ := hpr
    obtain ⟨f, g, hr, hg, -, ha⟩ := HookStep.exists_outside D hx₀ hrange hst
    exact ⟨hst.1, _, f, g, (mk_torusParam (c := F.core) r.2.2).symm ▸ hr, hg, ha hzo hlt⟩

variable [Nonempty S] (hM : F.IsBandLifts Hb M)
  (hHw : IsFractionalLift F a₀ δ₀ q (n + q * m) ε (b + c)
    (twistLevel q n m a ε (b + c)) δ (M F.μ) R Hw)
  (hcut : ∀ i : ℤ, δ (Circle.exp (cutPosition x₀ q i)) ∉ circleSet F.lower)

include hM hHw hcut

/-- **The entries of the hook part are steps.**  Where triangles have non-negative domains, an
odd count of selected triangles from the point of the class of `t` over `p` through the corner of
its residue to `r ≠ p` with multiplicity `(A r - ⌊t / q⌋)⁺` at `w` is a step. -/
theorem hookStep_of_natCard_ne_zero {J : ℂ → ∀ x : SymmetricProductSpace S (t₀ + 1),
      TangentSpace 𝓘(ℝ, Fin (t₀ + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t₀ + 1) → ℂ) x}
    {p r : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core))} (hpr : p ≠ r)
    {x : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ fractionalFamily F δ))}
    (hx : torusParam (fractionalFamily F δ) x.1 = largeTuple F.μ a₀ δ₀ q (n + q * m)
      (twistLevel q n m a ε (b + c)) F.s₀ (torusParam F.core p.1) (generatorStrand F q a Hb t p))
    {θv : ↥(torus (range ∘ fractionalFamily F δ) ∩ torus (range ∘ F.core))}
    (hθv : torusParam (fractionalFamily F δ) θv.1 F.μ =
      strandParam a₀ δ₀ q (n + q * m) (q * a + t % q) 0)
    (hpos : ∀ ψ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ fractionalFamily F δ))
        (torus (range ∘ F.core)) x.1 θv.1 r.1,
      (triangleModuli 𝓘(ℝ, Fin (t₀ + 1) → ℂ) J ψ).Nonempty → ∃ f : S → ℤ,
        HS.IsTriangleDomain F.lower (fractionalFamily F δ) F.core x.1 θv.1 r.1 f ∧
        (∀ u ∈ (univ \ (circleSet F.lower ∪ circleSet (fractionalFamily F δ))) \ circleSet F.core,
          0 ≤ f u) ∧
        HS.IsTriangleMultiplicities F.lower (fractionalFamily F δ) F.core ψ f)
    (hne : (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ F.lower)
        (range ∘ fractionalFamily F δ) (range ∘ F.core) J
        (LevelTriangles.selection (range ∘ F.lower) (range ∘ fractionalFamily F δ) (range ∘ F.core)
          F.wPoint F.zPoint (fun v => F.coreGrading Hb v) (t / q)) x.1 θv.1 r.1 //
      IsTriangleMultiplicity F.wPoint u.1.1.1
        ((F.coreGrading Hb r.1 - t / q).toNat : ℤ)} : ZMod 2) ≠ 0) :
    HookStep F a₀ δ₀ q (n + q * m) (twistLevel q n m a ε (b + c)) δ a x₀ Hb t p r := by
  obtain ⟨⟨⟨⟨⟨ψ, _⟩, u⟩, hsel⟩, hmult⟩⟩ :=
    (Nat.card_ne_zero.1 fun h => hne ((congrArg Nat.cast h).trans Nat.cast_zero)).1
  obtain ⟨f, hfd, hnn, hf⟩ := hpos ψ ⟨_, u.2⟩
  obtain ⟨k, l, hk, hl, hkl⟩ := hsel
  have hρ := isCrossingTuple_torusParam p
  have hoff : ∀ s : ℝ, |s| ≤ 1 / 4 → s ≠ 0 → (∀ i, F.band F.μ (F.s₀, s) ∉ range (F.lower i)) ∧
      (∀ i, F.band F.μ (F.s₀, s) ∉ range (fractionalFamily F δ i)) ∧
      ∀ i, F.band F.μ (F.s₀, s) ∉ range (F.core i) := fun s hs h0 =>
    ⟨fun i h => D.segment_notMem hs (Or.inl (Or.inl (mem_iUnion.2 ⟨i, h⟩))),
      fun i h => D.segment_notMem hs (Or.inr (mem_iUnion.2 ⟨i, h⟩)),
      fun i h => F.notMem_core (hs.trans_lt (by norm_num)) h0 (mem_iUnion.2 ⟨i, h⟩)⟩
  obtain ⟨hw₁, hw₂, hw₃⟩ := hoff (-(1 / 4)) (by norm_num) (by norm_num)
  obtain ⟨hz₁, hz₂, hz₃⟩ := hoff (1 / 4) (by norm_num) (by norm_num)
  have ew : f F.wPoint = k :=
    (existsUnique_isTriangleMultiplicity hw₁ hw₂ hw₃ ψ).unique (hf _ hw₁ hw₂ hw₃) hk
  have ez : f F.zPoint = l :=
    (existsUnique_isTriangleMultiplicity hz₁ hz₂ hz₃ ψ).unique (hf _ hz₁ hz₂ hz₃) hl
  have ek : k = ((F.coreGrading Hb r.1 - t / q).toNat : ℤ) :=
    (existsUnique_isTriangleMultiplicity hw₁ hw₂ hw₃ ψ).unique hk hmult
  obtain ⟨hθ, hlev⟩ := D.crossHeight_spec hρ (hrange p)
  have hxmk : x.1 = SymmetricProductSpace.mk fun i => fractionalFamily F δ i
      (update (torusParam F.core p.1) F.μ (strandParam a₀ δ₀ q (n + q * m)
        (generatorStrand F q a Hb t p)
        (crossHeight (twistLevel q n m a ε (b + c))
          (coreLevel F.s₀ (torusParam F.core p.1 F.μ)) (generatorStrand F q a Hb t p))) i) :=
    (mk_torusParam (c := fractionalFamily F δ) x.2.2).symm.trans
      (congrArg _ (funext fun i => by rw [hx]; rfl))
  obtain ⟨J', hJ', hlevel⟩ := D.second.triangle_level D.isMiddleCluster hx₀ hM hHw hρ
    (hθ.trans (by norm_num)) hlev hxmk θv.2 hθv r.2 hf (hcut 0)
  have hN : n + (q : ℤ) * m ≠ 0 := by
    have := abs_lt.1 D.slope_lt
    omega
  obtain rfl : J' = 0 := by
    have h0 : (n + (q : ℤ) * m) * J' = 0 := by linarith
    exact (mul_eq_zero.1 h0).resolve_left hN
  refine ⟨hpr, _, f, ⟨hρ, hθ.le, hlev, ⟨θv.1, θv.2.1, ?_, hxmk ▸ hfd⟩, hnn, 0, hcut 0, hJ'⟩, ?_⟩
  · rw [generatorStrand_emod]
    exact hθv
  · rcases le_or_gt (F.coreGrading Hb r.1) (t / q) with h | h
    · exact Or.inl ⟨h, by omega⟩
    · exact Or.inr ⟨h, by omega⟩

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
