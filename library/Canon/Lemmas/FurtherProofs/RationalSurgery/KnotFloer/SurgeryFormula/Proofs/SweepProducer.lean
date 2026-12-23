/-
The sweeps of all the residues at common generic choices of a level.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SweepBasepoints
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SweepResidueProducer

/-!
# The sweeps of a level

Each residue has three further quadruples and a band whose points beside the first slot serve as
the basepoints of its sweep.  These points are taken so close to the slot that they are off the
quadruples of every residue, and off the circles of the level, so a level may mark them.  On common
data that mark them the sweeps of all the residues to the next hold at one generic choice of the
paths of the three outer pairs, for every family in finitely many generic sets.

Ozsváth and Szabó, *Knot Floer homology and rational surgeries*, Section 4.

## Main results

* `KnotFloer.SurgeryFormula.SurgeryGeometry.LevelChains.exists_sweepProducer`: the sweeps.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Diag HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

/-- Countably many properties that hold for a generic path hold together for a generic path. -/
private theorem holdsForGenericPath_forall_of_compactSpace {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] [CompactSpace S] {d : ℕ}
    {a b : Fin d → Set S} {B : Set S} {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (h : ∃ J, IsNearlySymmetric a b B V g J) {ι : Type*} [Countable ι]
    {P : ι → (ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop}
    (hP : ∀ i, HeegaardFloer.HoldsForGenericPath h (P i)) :
    HeegaardFloer.HoldsForGenericPath h fun J => ∀ i, P i J := by
  obtain ⟨K, hK⟩ := id h
  have : BaireSpace (nearlySymmetricPaths SymmetricProductSpace.mk V g
      {F | IsNearlySymmetric a b B V g F}) := by
    rw [HeegaardFloer.HoldsForGenericPath.nearlySymmetricPaths_eq_setOf h]
    exact baireSpace_isNearlySymmetricPathFor hK.1.2.2.1 hK.1.2.2.2.1
  choose U hU hd hP using hP
  exact ⟨⋂ i, U i, IsGδ.iInter hU, dense_iInter_of_Gδ hU hd,
    fun J hJ i => hP i J (mem_iInter.1 hJ i)⟩

namespace SurgeryGeometry.LevelChains

variable {K₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K₀}
  {q : ℕ} {n : ℤ} {G : SurgeryGeometry T q n} {m a : ℕ} {r₀ : ℤ} (C : G.LevelChains m a r₀)

/-- **The sweeps of the residues of a level**: further quadruples and marked points off them and
off the circles such that on common data of the level that serve them, at paths of the three outer
pairs near the complex structure in generic sets, the families in finitely many generic sets have
the sweep of every residue to the next. -/
theorem exists_sweepProducer (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hN : (q : ℤ) < n + q * m) {Hb : Fin (G.t + 1) → ℝ → ℝ} {M : Fin (G.t + 1) → ℝ × ℝ → ℝ}
    (hM : G.F.IsBandLifts Hb M) {R : ℝ × ℝ → ℝ} {H₀ : ℝ → ℝ}
    (hH₀ : IsFractionalLift G.F G.a₀ G.δ₀ q (n + q * m) G.ε (G.b + C.c)
      (twistLevel q n m 0 G.ε (G.b + C.c)) (G.δ C.c m 0) (M G.F.μ) R H₀) :
    ∃ (ck : Fin q × Fin 3 → Fin 4 → Fin (G.t + 1) → Circle → G.S) (W : Set G.S),
      (∀ e i, IsCurveFamily (ck e i)) ∧
      (∀ e (x : G.S), ∃ U ∈ 𝓝 x, ∃ P : Bool × Bool → Set G.S,
        (∀ σ, IsPreconnected (P σ) ∧ P σ ⊆ (⋃ i, ⋃ j, range (ck e i j))ᶜ) ∧
          U \ (⋃ i, ⋃ j, range (ck e i j)) ⊆ ⋃ σ, P σ) ∧
      (∀ e i, G.F.wPoint ∉ circleSet (ck e i) ∧ G.F.zPoint ∉ circleSet (ck e i) ∧
        G.p ∉ circleSet (ck e i)) ∧
      W.Finite ∧ (∀ x ∈ W, x ∉ C.circles) ∧ (∀ x ∈ W, ∀ e i, x ∉ circleSet (ck e i)) ∧
      ∀ (B : Set G.S) (V : Set (SymmetricProductSpace G.S (G.t + 1)))
        (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : G.S => TangentSpace 𝓘(ℝ, ℂ) p),
        C.IsData B V g → W ⊆ B →
        (∀ e, ∀ x ∉ ⋃ i, ⋃ j, range (ck e i j),
          ∃ z ∈ B, z ∈ connectedComponentIn (⋃ i, ⋃ j, range (ck e i j))ᶜ x) →
        (∀ e i, Disjoint (closure V) (torus (range ∘ ck e i))) →
        (∃ J, ∀ e i e' i', IsNearlySymmetric (range ∘ ck e i) (range ∘ ck e' i') B V g J) →
        ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace G.S (G.t + 1))),
          ∃ (ha : ∃ J, IsNearlySymmetric (range ∘ G.F.lower)
              (range ∘ fractionalFamily G.F (G.δ C.c m 0)) B V g J)
            (h₀ : ∃ J, IsNearlySymmetric (range ∘ fractionalFamily G.F (G.δ C.c m 0))
              (range ∘ G.F.core) B V g J)
            (hc : ∃ J, IsNearlySymmetric (range ∘ G.F.lower) (range ∘ G.F.core) B V g J)
            (Sa S₀ Sc : (ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
              TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ]
                TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x) → Prop),
            (HeegaardFloer.HoldsForGenericPath ha Sa ∧ HeegaardFloer.HoldsForGenericPath h₀ S₀ ∧
              HeegaardFloer.HoldsForGenericPath hc Sc) ∧
            ∀ Ja ∈ O, ∀ J₀ ∈ O, ∀ Jc ∈ O,
              IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Ja →
              IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₀ →
              IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jc →
              Sa Ja → S₀ J₀ → Sc Jc →
            ∃ Fs : {p : Fin q × Fin q // (strandWindow q (n + q * m) (p.2 : ℕ) -
                strandWindow q (n + q * m) (p.1 : ℕ) - 1) % (q : ℤ) = 0} × Bool →
                (ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
                  TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ]
                    TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x) → Prop,
              (∀ i, HoldsForGenericTriangleFamily (range ∘ G.F.lower)
                (range ∘ fractionalFamily G.F (G.δ C.c m 0)) (range ∘ G.F.core) B V g Ja J₀ Jc
                (Fs i)) ∧
              ∀ L, (∀ i, Fs i L) → ∀ r r' : Fin q, (strandWindow q (n + q * m) (r' : ℕ) -
                  strandWindow q (n + q * m) (r : ℕ) - 1) % (q : ℤ) = 0 →
                C.bottomSystem.HasResidueSweep Hb r r' Ja Jc L := by
  have D := C.bottomSystem
  choose cr ρ' P hP hcr hcov hpts hev ρ hρ hmain using
    G.exists_residueProducer ho D hN hM hH₀
  set y := windowParam G.a₀ G.δ₀ q 0 (1 / 4) with hy
  -- the points of every band near the slot are off every quadruple
  have hA := D.second.strands.isAngleStrands D.second.frame D.second.injective
  have hlim : ∀ r, ∀ᶠ s in 𝓝 (0 : ℝ), ∀ r', P r (y, s) ∉ circleSet (fractionalFamily G.F
      (G.δ C.c m 0)) → ∀ e i, P r (y, s) ∉ circleSet (cr r' e i) := by
    intro r
    have hat : P r (y, 0) = G.δ C.c m 0 (Circle.exp y) :=
      ((hP r).apply_zero D.second.injective
        (hA.isSlopeLevel D.second.frame.pos D.second.frame.le_one) D.second.curve.apply_eq y).symm
    have hcont : Continuous fun s : ℝ => P r (y, s) :=
      (hP r).isBand.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)
    exact hcont.continuousAt.tendsto.eventually (hat ▸ eventually_all.2 hev)
  choose ε hε hoff using fun r => Metric.eventually_nhds_iff.1 (hlim r)
  -- one point in the band of each residue
  have hv : ∀ r, ∃ v ∈ Ioc 0 (ρ r), P r (y, v) ∉ C.circles ∧
      ∀ r' e i, P r (y, v) ∉ circleSet (cr r' e i) := by
    intro r
    have hρr : min (ρ r) (ε r / 2) ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_min (hρ r).1 (half_pos (hε r)), (min_le_left _ _).trans_lt (by linarith [(hρ r).2])⟩
    obtain ⟨v, hv, hvC⟩ := C.exists_notMem_circles D (hP r) hρr fun v hv0 hv =>
      ((hmain r |v| ⟨abs_pos.2 hv0, hv.trans (min_le_left _ _)⟩).1 v rfl).2
    have hvρ : v ∈ Ioc 0 (ρ r) := ⟨hv.1, hv.2.trans (min_le_left _ _)⟩
    refine ⟨v, hvρ, hvC _ (mem_insert _ _), fun r' => hoff r ?_ r' ?_⟩
    · rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hv.1]
      linarith [hv.2.trans (min_le_right _ _), hε r]
    · exact ((hmain r v hvρ).1 v (abs_of_pos hv.1)).1
  choose v hv hvC hvr using hv
  refine ⟨fun e => cr e.1 e.2, range fun r => P r (y, v r), fun e => hcr e.1 e.2,
    fun e => hcov e.1 e.2, fun e => hpts e.1 e.2, finite_range _,
    forall_mem_range.2 hvC, forall_mem_range.2 fun r e => hvr r e.1 e.2, ?_⟩
  intro B V g hB hWB hmeet hcl hJ
  have := G.F.isOfType.compactSpace
  -- the sweep of each pair
  have hpair : ∀ p : {p : Fin q × Fin q // (strandWindow q (n + q * m) (p.2 : ℕ) -
      strandWindow q (n + q * m) (p.1 : ℕ) - 1) % (q : ℤ) = 0}, _ := fun p =>
    (hmain p.1.1 (v p.1.1) (hv p.1.1)).2 B V g hB.wPoint_mem (hWB (mem_range_self p.1.1))
      (fun e => hmeet (p.1.1, e)) (fun e => hcl (p.1.1, e))
      (hJ.imp fun J h e i e' i' => h (p.1.1, e) i (p.1.1, e') i') p.1.2 p.2
  choose O hO _ _ _ Sa S₀ Sc hgen hsw using hpair
  obtain ⟨Δ, rfl, rfl, rfl⟩ := hB.bottom
  have hΔ := Δ.exists_isNearlySymmetric
  refine ⟨⋂ p, O p, iInter_mem.2 hO, hΔ.imp fun J h => h 0 2, hΔ.imp fun J h => h 2 3,
    hΔ.imp fun J h => h 0 3, fun J => ∀ p, Sa p J, fun J => ∀ p, S₀ p J, fun J => ∀ p, Sc p J,
    ⟨holdsForGenericPath_forall_of_compactSpace _ fun p => (hgen p).1,
      holdsForGenericPath_forall_of_compactSpace _ fun p => (hgen p).2.1,
      holdsForGenericPath_forall_of_compactSpace _ fun p => (hgen p).2.2⟩,
    fun Ja oa J₀ o₀ Jc oc pa p₀ pc sa s₀ sc => ?_⟩
  choose Fs hFs hL using fun p => hsw p Ja (mem_iInter.1 oa p) J₀ (mem_iInter.1 o₀ p) Jc
    (mem_iInter.1 oc p) pa p₀ pc (sa p) (s₀ p) (sc p)
  exact ⟨fun i => Fs i.1 i.2, fun i => hFs i.1 i.2,
    fun L hLs r r' h => hL ⟨(r, r'), h⟩ L fun b => hLs (⟨(r, r'), h⟩, b)⟩

end SurgeryGeometry.LevelChains

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
