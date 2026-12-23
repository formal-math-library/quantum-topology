/-
Lemmas only: the auxiliary map at the labels zero and one is the value of one triangle.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.TorusValues.Proofs.CornerCount
import Canon.Lemmas.FloerTheory.SignedRectangles.LabelledLevels
import Canon.Lemmas.FloerTheory.SignedRectangles.Loops.ExponentLevels
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxAdmissible
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.AuxTopMap

/-!
# The auxiliary map next to the base

At the tops of the auxiliary family, the meridian and the longitude, the triangles of multiplicity
zero at the basepoint with label `(0, 0)` or `(0, 1)` are those that vanish off the regions of one
corner.  For one family of every generic set there is one of these at each label, so with signs
the auxiliary map there is a sign, a unit of every ring (Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, Section 9, with signs).

## Main results

* `FloerTheory.RectangleSigns.triangle_auxTop_iff`: the triangles of a label at the three tops.
* `FloerTheory.RectangleSigns.exists_nhds_forall_auxTop_triangle`: one family, one at each label.
* `FloerTheory.RectangleSigns.coeff_labelledLevels_eq`: the coefficient is its value.
-/

open Set Filter Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Degeneration (Gen exponentOf_eq)
open FloerAnalysis.Weighted FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

/-- **One triangle of a label and a level.**  The labelled count there is its value. -/
theorem coeff_labelledLevels_eq {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d l : ℕ} {α β γ : Fin d → Circle → S} {w : Fin l → S}
    {i₀ : Fin l}
    {K : ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {M R : Type*} [AddCommMonoid M] [CommRing R] (m : Fin l → M)
    (sg : ∀ x y v, Triangle α β γ K x y v → R) {x : Gen α β} {y : Gen β γ} {v : Gen α γ} {n : ℤ}
    [Finite {s : Triangle α β γ K x y v // IsTriangleMultiplicity (w i₀) s.1.1 n}] {e : M}
    (t₀ : Triangle α β γ K x y v)
    (h : ∀ s : Triangle α β γ K x y v, (IsTriangleMultiplicity (w i₀) s.1.1 n ∧
      ∑ k, triangleExponent α β γ w s.1.1 k • m k = e) ↔ s = t₀) :
    (SignedRectangles.labelledLevels α β γ w i₀ sg m x y v n).coeff e = sg x y v t₀ := by
  rw [SignedRectangles.labelledLevels, SignedRectangles.coeff_levelCount_single]
  exact finsum_eq_single (fun s : {s // IsTriangleMultiplicity (w i₀) s.1.1 n ∧
      ∑ k, triangleExponent α β γ w s.1.1 k • m k = e} => sg x y v s.1) ⟨t₀, (h t₀).2 rfl⟩
    fun s hs => absurd (Subtype.ext ((h s.1).1 s.2)) hs

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {t : ℕ} {F : TriangleFrame S t} {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1} {σ c : ℝ}
  (hε20 : ε < 1 / 20) (hr : ε ≤ F.radius) (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
  (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ) {hε8 : ε < 1 / 8}
  (Δ : MultiAnalyticData (F.auxQuadruple hε hε' hε8 hr hS hc))

include hε20 hr hS hc Δ in
/-- **The triangles of the label of a corner**, in multiplicity zero at the basepoint, vanish off
the regions of that corner, and conversely. -/
theorem triangle_auxTop_iff {J₁ J₂ J₃ : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x} {T₀ : ℝ}
    {L : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
    (hfam : IsTriangleFamily (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 0)
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 1)
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ T₀ L)
    (T : F.AuxTopRegions hε hε' σ c) (hσc : IsAuxCorner σ c)
    (s : F.AuxTopTriangle hε hε' (by linarith) hr L) :
    (IsTriangleMultiplicity (F.auxPoints ε (auxBaseIndex t)) s.1.1 0 ∧
      ∑ i, triangleExponent (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)
          (F.auxFamilies hε hε' 3) (F.auxPoints ε) s.1.1 i • auxSteps t i =
        if σ = 1 then ((0 : ℤ), (1 : ℤ)) else (0, 0)) ↔
      ∀ q ∈ (⋃ a, circleSet (F.auxFamilies hε hε' a))ᶜ ∩ (⋃ k, T.K k)ᶜ,
        IsTriangleMultiplicity q s.1.1 0 := by
  classical
  have : ConnectedSpace S := hS.connectedSpace
  have hε2 : ε < 1 / 2 := by linarith
  have hfam' := F.isCurveFamily_auxFamilies hε hε' hε2 hr
  have hw := F.auxPoints_notMem hε hε' hε8 hr
  have hlab : ∀ j a, F.labelPoint ε j ∉ circleSet (F.auxFamilies hε hε' a) := fun j a hm =>
    F.labelPoint_notMem hε hε' hε2 hr j (mem_iUnion.2 ⟨a, hm⟩)
  obtain ⟨ψ₀, f₀, -, hb₀, hz₀, hf₀, hlab₀⟩ := T.exists_class hε20 hr hσc
  obtain ⟨g, hg, hnn, hmult⟩ := HS.exists_nonneg_domain_of_mem_triangleModuli Δ hfam s.2.2
  have hnn' : ∀ p, (∀ a, p ∉ circleSet (F.auxFamilies hε hε' a)) → 0 ≤ g p := fun p hp =>
    hnn p ⟨⟨trivial, fun h => h.elim (hp 0) (hp 1)⟩, hp 3⟩
  have hval : ∀ i n, IsTriangleMultiplicity (F.auxPoints ε i) s.1.1 n ↔ n = g (F.auxPoints ε i) :=
    fun i => hmult _ (hw i 0) (hw i 1) (hw i 3)
  have hsum : ∑ i, triangleExponent (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)
      (F.auxFamilies hε hε' 3) (F.auxPoints ε) s.1.1 i • auxSteps t i = F.label ε g := by
    refine (Plus.sum_exponentOf_smul hval (fun i n hn => ?_) (auxSteps t)).trans
      (F.sum_auxSteps ε g)
    rw [(hval i n).1 hn]
    exact hnn' _ (hw i)
  rw [hsum, hval]
  constructor
  · rintro ⟨h0, hl⟩ q ⟨hq, hqK⟩
    refine (F.triangleMultiplicity_eq_of_label hS hε hε' hε8 hr hc (i := 0) (j := 1) (l := 3)
      (by decide) (by decide) (by decide) T.toEdgeRegions.isClosed_iUnion
      (T.exists_free_fibres hε20 hr hσc)
      (x := ⟨F.auxTopFirst ε, F.auxTopFirst_mem hε hε' (by linarith) hr⟩)
      (y := ⟨F.topThird, F.topThird_mem_auxFamilies hε hε'⟩)
      (v := ⟨F.auxTopThird ε, F.auxTopThird_mem hε hε' (by linarith) hr⟩)
      (ψ := s.1.1) (ψ₀ := ψ₀) ?_ hb₀ (fun p hp n hn => ?_) (fun p _ hpK => hz₀ p hpK)
      (fun j => (hmult _ (hlab j 0) (hlab j 1) (hlab j 3) _).2 rfl) hf₀
      (hl.trans hlab₀.symm) hq 0).2 (hz₀ q hqK)
    · have := (hval (auxBaseIndex t) 0).2 h0
      rwa [(F.auxPoints_base ε 0 1).1] at this
    · have h₃ := fun a (h : p ∈ circleSet (F.auxFamilies hε hε' a)) => hp (mem_iUnion.2 ⟨a, h⟩)
      rw [(hmult p (h₃ 0) (h₃ 1) (h₃ 3) n).1 hn]
      exact hnn' p h₃
  · intro hz
    have hgE : ∀ p ∈ (⋃ a, circleSet (F.auxFamilies hε hε' a))ᶜ ∩ (⋃ k, T.K k)ᶜ, g p = 0 :=
      fun p hp => ((hmult p (fun h => hp.1 (mem_iUnion.2 ⟨0, h⟩))
        (fun h => hp.1 (mem_iUnion.2 ⟨1, h⟩)) (fun h => hp.1 (mem_iUnion.2 ⟨3, h⟩)) 0).1
          (hz p hp)).symm
    refine ⟨(hgE _ ⟨fun h => ?_, ?_⟩).symm, T.label_eq hε20 hr hσc hg fun p h₀ h₁ h₃ hk => ?_⟩
    · obtain ⟨a, ha⟩ := mem_iUnion.1 h
      exact hw _ a ha
    · rw [(F.auxPoints_base ε 0 1).1]
      exact T.base_notMem hε20 hr hσc
    -- near `p` lies a point off the four families and off the regions
    have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
    have hcl : ∀ a, IsClosed (circleSet (F.auxFamilies hε hε' a)) := fun a =>
      isClosed_iUnion_of_finite fun k => (isCompact_range ((hfam' a).continuous k)).isClosed
    have hp : p ∈ (circleSet (F.auxFamilies hε hε' 0) ∪ circleSet (F.auxFamilies hε hε' 1) ∪
        circleSet (F.auxFamilies hε hε' 3))ᶜ := fun h => h.elim (fun h => h.elim h₀ h₁) h₃
    obtain ⟨q, ⟨hqV, hqK⟩, hq⟩ := (F.auxQuadruple hε hε' hε8 hr hS hc).dense_compl_curves
      |>.inter_open_nonempty _
        (((((hcl 0).union (hcl 1)).union (hcl 3)).isOpen_compl.connectedComponentIn (x := p)).inter
          T.toEdgeRegions.isClosed_iUnion.isOpen_compl)
        ⟨p, mem_connectedComponentIn hp, fun h => by
          obtain ⟨k, hk'⟩ := mem_iUnion.1 h
          exact hk k hk'⟩
    exact (Plus.constant_of_isTriangleDomain hg p hp q hqV).symm.trans (hgE _ ⟨hq, hqK⟩)

include hε20 hr hS hc Δ in
/-- **One triangle at each label next to the base.**  Near the complex structure every generic set
has a family with one triangle at the auxiliary tops in multiplicity zero at the basepoint with
the label `(0, 0)`, and one with `(0, 1)`. -/
theorem exists_nhds_forall_auxTop_triangle {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfred : HasTriangleFredholm (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 0)
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 1)
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 p)
    (hindex : HasTriangleFredholmIndex (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 0)
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 1)
      (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 p) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace
        (F.auxQuadruple hε hε' hε8 hr hS hc).Surface
        (F.auxQuadruple hε hε' hε8 hr hS hc).d)),
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₁ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₂ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J₃ →
        ∀ P, HoldsForGenericTriangleFamily (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 0)
            (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 1)
            (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 3)
            Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
          ∃ L, P L ∧ (∃ T, IsTriangleFamily (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 0)
              (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 1)
              (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 3)
              Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ T L) ∧
            ∀ j : ℤ, j = 0 ∨ j = 1 → ∃ t₀ : F.AuxTopTriangle hε hε' (by linarith) hr L,
              ∀ s : F.AuxTopTriangle hε hε' (by linarith) hr L,
                (IsTriangleMultiplicity (F.auxPoints ε (auxBaseIndex t)) s.1.1 0 ∧
                  ∑ i, triangleExponent (F.auxFamilies hε hε' 0) (F.auxFamilies hε hε' 1)
                    (F.auxFamilies hε hε' 3) (F.auxPoints ε) s.1.1 i • auxSteps t i = (0, j)) ↔
                  s = t₀ := by
  have : ConnectedSpace S := hS.connectedSpace
  have hε4 : ε < 1 / 4 := by linarith
  have hneg : IsAuxCorner (-1) (13 / 20) := Or.inr ⟨rfl, rfl⟩
  have hpos : IsAuxCorner 1 (7 / 20) := Or.inl ⟨rfl, rfl⟩
  obtain ⟨T₁⟩ := F.nonempty_auxTopRegions hε hε' hε20 hr hneg
  obtain ⟨T₂⟩ := F.nonempty_auxTopRegions hε hε' hε20 hr hpos
  have hone : ∀ {σ c : ℝ} (T : F.AuxTopRegions hε hε' σ c), IsAuxCorner σ c →
      ∀ J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin (F.auxQuadruple hε hε' hε8 hr hS hc).d → ℂ)
        (SymmetricProductSpace (F.auxQuadruple hε hε' hε8 hr hS hc).Surface
          (F.auxQuadruple hε hε' hε8 hr hS hc).d),
      (∀ n a, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n a)) →
      (∀ a, Tendsto (fun n => J n a) atTop (𝓝 (complexStructurePath _))) →
      ∀ K : ℕ → EndomorphismFamily 𝓘(ℝ, Fin (F.auxQuadruple hε hε' hε8 hr hS hc).d → ℂ)
        (SymmetricProductSpace (F.auxQuadruple hε hε' hε8 hr hS hc).Surface
          (F.auxQuadruple hε hε' hε8 hr hS hc).d),
        (∀ n, IsTriangleFamily (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 0)
          (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 1)
          (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve 3)
          Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) 1 (K n)) →
        Tendsto K atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace
          (F.auxQuadruple hε hε' hε8 hr hS hc).Surface
          (F.auxQuadruple hε hε' hε8 hr hS hc).d)) →
        ∀ᶠ n in atTop, (trianglesVanishingAt
          (F.auxQuadruple hε hε' hε8 hr hS hc) 0 1 3 (K n) (F.auxTopFirst ε) F.topThird
          (F.auxTopThird ε)
          ((⋃ a, circleSet (F.auxFamilies hε hε' a))ᶜ ∩ (⋃ k, T.K k)ᶜ)).ncard = 1 :=
    fun T hσc J hJ hlim K hK hKlim =>
      eventually_ncard_edgeRegions (M := F.auxQuadruple hε hε' hε8 hr hS hc) (i := 0) (j := 1)
        (l := 3) T.toEdgeRegions
        (by decide) (by decide) (by decide) (T.disjoint hε20 hr hσc)
        (F.auxQuadruple_isAdmissible hS hε hε' hε8 hr hc) hp hp' Δ hfred hindex
        ⟨F.auxTopFirst ε, F.auxTopFirst_mem hε hε' hε4 hr⟩
        ⟨F.topThird, F.topThird_mem_auxFamilies hε hε'⟩
        ⟨F.auxTopThird ε, F.auxTopThird_mem hε hε' hε4 hr⟩ T.top₁ T.top₂ T.top₃
        (D := (⋃ a, circleSet (F.auxFamilies hε hε' a))ᶜ ∩ (⋃ k, T.K k)ᶜ)
        (range_subset_iff.2 fun _ => ⟨fun h => by
          obtain ⟨a, ha⟩ := mem_iUnion.1 h
          exact F.base_outside (F.circleSet_auxFamilies_subset_inner hε hε' hε8 hr a ha),
          T.base_notMem hε20 hr hσc⟩)
        ((F.auxQuadruple hε hε' hε8 hr hS hc).dense_compl_curves.open_subset_closure_inter
          T.toEdgeRegions.isClosed_iUnion.isOpen_compl |>.trans (closure_mono fun q hq =>
            ⟨hq.2, hq.1⟩))
        (fun q hq => ⟨fun h => hq.1 (mem_iUnion.2 ⟨0, h⟩), fun h => hq.1 (mem_iUnion.2 ⟨1, h⟩),
          fun h => hq.1 (mem_iUnion.2 ⟨3, h⟩)⟩)
        (fun q hq k h => hq.2 (mem_iUnion.2 ⟨k, h⟩)) hJ hlim hK hKlim
  obtain ⟨O, hO, h⟩ := exists_nhds_forall_one_triangle Δ (i := 0) (j := 1) (l := 3)
    (by decide) (by decide) (by decide) ⟨F.auxTopFirst ε, F.auxTopFirst_mem hε hε' hε4 hr⟩
    ⟨F.topThird, F.topThird_mem_auxFamilies hε hε'⟩
    ⟨F.auxTopThird ε, F.auxTopThird_mem hε hε' hε4 hr⟩
    (fun b : Bool => if b then (⋃ a, circleSet (F.auxFamilies hε hε' a))ᶜ ∩ (⋃ k, T₂.K k)ᶜ
      else (⋃ a, circleSet (F.auxFamilies hε hε' a))ᶜ ∩ (⋃ k, T₁.K k)ᶜ)
    (Bool.rec (hone T₁ hneg) (hone T₂ hpos))
  refine ⟨O, hO, fun J₁ m₁ J₂ m₂ J₃ m₃ p₁ p₂ p₃ P hP => ?_⟩
  obtain ⟨L, hPL, ⟨T₀, hfam⟩, hcard⟩ := h J₁ m₁ J₂ m₂ J₃ m₃ p₁ p₂ p₃ P hP
  refine ⟨L, hPL, ⟨T₀, hfam⟩, fun j hj => ?_⟩
  rcases hj with rfl | rfl
  · obtain ⟨hsub, ⟨t₀, ht₀⟩⟩ := Nat.card_eq_one_iff_unique.1 (hcard false)
    refine ⟨t₀, fun s => ?_⟩
    have := triangle_auxTop_iff hε20 hr hS hc Δ hfam T₁ hneg s
    rw [if_neg (by norm_num : (-1 : ℝ) ≠ 1)] at this
    exact this.trans ⟨fun hs => congrArg Subtype.val (hsub.elim ⟨s, hs⟩ ⟨t₀, ht₀⟩),
      fun e => e ▸ ht₀⟩
  · obtain ⟨hsub, ⟨t₀, ht₀⟩⟩ := Nat.card_eq_one_iff_unique.1 (hcard true)
    refine ⟨t₀, fun s => ?_⟩
    have := triangle_auxTop_iff hε20 hr hS hc Δ hfam T₂ hpos s
    rw [if_pos rfl] at this
    exact this.trans ⟨fun hs => congrArg Subtype.val (hsub.elim ⟨s, hs⟩ ⟨t₀, ht₀⟩),
      fun e => e ▸ ht₀⟩

end FloerTheory.RectangleSigns

end
