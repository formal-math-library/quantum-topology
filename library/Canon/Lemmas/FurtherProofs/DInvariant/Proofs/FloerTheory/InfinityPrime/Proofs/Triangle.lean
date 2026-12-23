import Canon.Lemmas.FloerTheory.TriangleLevels.Proofs.SignedLeibniz
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityPrime.Proofs.SignedCount
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Step.Proofs.GenericFrame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.FramingShift
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.TriangleCoordinatesTransport
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.KnotFloer.SurgeryFormula.AnalyticOfData

/-!
# Subadditivity modulo a prime in surgery triangles

A knot has a frame of the surgery triangle on a surface with a generic complex structure, whose
pairs with the lower circles at small widths are diagrams of the manifold and of its two
surgeries with no spheres through their generators.  So an inequality between the signed folded
complexes of these pairs at paths near the complex structure is one between the numbers of towers
of the three manifolds modulo the prime.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.HasSignedTriangle`: the inequality at one
  quadruple.
* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.HasSignedTriangles`: it holds at the small
  quadruples of a frame.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.exists_sphereFreeFrame`: the frame.
* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.primeCount_triangle`: subadditivity.
-/

open scoped Manifold ContDiff Topology

open Set Function Module Manifold3 Manifold3.TunnelFilling HeegaardFloer FloerAnalysis

open FloerAnalysis.GradedTower FloerAnalysis.Surgery
  FurtherProofs.DInvariant.FloerAnalysis.Surgery FloerAnalysis.Diag

open FloerTheory.TriangleLevels (signedDiscs)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.InfinityPrime

open FurtherProofs.DInvariant

/-- Finitely many systems of the pairs of the first family are given before the paths, and at
paths near the complex structure with any generic properties one of them makes the excess of the
folded cycles modulo `q` of the middle pair at most the sum of those of the outer two. -/
def HasSignedTriangle {M : MultiDiagram 4} (Δ : MultiAnalyticData M) (p : M.Surface) (q : ℕ) :
    Prop :=
  ∃ (I : Type) (_ : Finite I)
    (o₁ : I → CoherentOrientation {J : M.PathOn | (Δ.pairData 0 1 (by decide)).IsPath J}
      (torus (range ∘ M.curve 0)) (torus (range ∘ M.curve 1)))
    (o₂ : I → CoherentOrientation {J : M.PathOn | (Δ.pairData 0 2 (by decide)).IsPath J}
      (torus (range ∘ M.curve 0)) (torus (range ∘ M.curve 2)))
    (o₃ : I → CoherentOrientation {J : M.PathOn | (Δ.pairData 0 3 (by decide)).IsPath J}
      (torus (range ∘ M.curve 0)) (torus (range ∘ M.curve 3))),
    ∀ U ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)),
    ∀ R₁ R₂ R₃ : M.PathOn → Prop, (Δ.pairData 0 1 (by decide)).HoldsForGenericPath R₁ →
      (Δ.pairData 0 2 (by decide)).HoldsForGenericPath R₂ →
      (Δ.pairData 0 3 (by decide)).HoldsForGenericPath R₃ →
      ∃ (i : I) (J₁ J₂ J₃ : M.PathOn), J₁ ∈ U ∧ J₂ ∈ U ∧ J₃ ∈ U ∧ R₁ J₁ ∧ R₂ J₂ ∧ R₃ J₃ ∧
        finrank (ZMod q) (LinearMap.ker (foldedDifferential fun (x y : M.Generator 0 2) k =>
            (signedDiscs (o₂ i) J₂ p x y k : ZMod q))) +
          finrank (ZMod q) (LinearMap.range (foldedDifferential fun (x y : M.Generator 0 1) k =>
            (signedDiscs (o₁ i) J₁ p x y k : ZMod q))) +
          finrank (ZMod q) (LinearMap.range (foldedDifferential fun (x y : M.Generator 0 3) k =>
            (signedDiscs (o₃ i) J₃ p x y k : ZMod q))) ≤
        finrank (ZMod q) (LinearMap.ker (foldedDifferential fun (x y : M.Generator 0 1) k =>
            (signedDiscs (o₁ i) J₁ p x y k : ZMod q))) +
          finrank (ZMod q) (LinearMap.ker (foldedDifferential fun (x y : M.Generator 0 3) k =>
            (signedDiscs (o₃ i) J₃ p x y k : ZMod q))) +
          finrank (ZMod q) (LinearMap.range (foldedDifferential fun (x y : M.Generator 0 2) k =>
            (signedDiscs (o₂ i) J₂ p x y k : ZMod q)))

/-- For some far data and all small widths the quadruples of a generic frame with admissible coarse
picture, with pairs of the lower circles diagrams of rational homology spheres, have data with the
inequality. -/
def HasSignedTriangles {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] [CompactSpace S] {t : ℕ} (F : TriangleFrame S t) (q : ℕ) : Prop :=
  F.IsAuxGeneric → ∀ hS : _root_.Surface.IsOfType S (t + 1) 0 0,
    (∀ φ, IsPeriodicDomain univ (circleSet F.lower) (circleSet F.coarseSystem) {F.base} φ →
      (∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), 0 ≤ φ v) →
      ∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), φ v = 0) →
    ∃ (Q K : Set S) (circ : S → Fin (t + 1)) (lo hi : S → ℝ)
      (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q' : S → ZMod 4 → S) (ε₀ : ℝ),
      0 < ε₀ ∧ ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ →
        ∃ h : F.IsSmall Q K circ lo hi ch q' hε hε',
          ∀ hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ,
            (∀ j (hj : (0 : Fin 4) ≠ j), ∃ M : BordismB.ClosedOrientedManifold 3,
              IsRationalHomologySphere (𝓡 3) M.carrier ∧
                ((F.quadruple h hS hc).pair 0 j hj).IsDiagramOf M.orientation) →
            ∃ Δ : MultiAnalyticData (F.quadruple h hS hc), HasSignedTriangle Δ F.base q

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube L}

/-- **A sphere-free frame of the triangle**: generic, with admissible coarse picture, and at small
widths with pairs of the lower circles that are diagrams of any two surgeries with coefficients
`0`, `1` and of the manifold, with no sphere through their generators. -/
theorem exists_sphereFreeFrame (hT : T.PreservesOrientation oY)
    {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₀]
    [IsManifold (𝓡 3) ∞ M₀] {o₀ : Manifold.Orientation (𝓡 3) M₀}
    (h₀ : IsOrientedDehnSurgery oY T (fun _ => 0) (fun _ => 1) o₀)
    {M₁ : Type} [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M₁]
    [IsManifold (𝓡 3) ∞ M₁] {o₁ : Manifold.Orientation (𝓡 3) M₁}
    (h₁ : IsOrientedDehnSurgery oY T (fun _ => 1) (fun _ => 1) o₁) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : Nonempty S) (_ : CompactSpace S) (n : ℕ) (F : TriangleFrame S n)
      (hS : _root_.Surface.IsOfType S (n + 1) 0 0), F.IsAuxGeneric ∧
      (∀ φ, IsPeriodicDomain univ (circleSet F.lower) (circleSet F.coarseSystem) {F.base} φ →
        (∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), 0 ≤ φ v) →
        ∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), φ v = 0) ∧
      ∃ ε₀ > 0, ∀ (Q K : Set S) (circ : S → Fin (n + 1)) (lo hi : S → ℝ)
        (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q' : S → ZMod 4 → S) (ε : ℝ)
        (hε : 0 < ε) (hε' : ε ≤ 1) (hs : F.IsSmall Q K circ lo hi ch q' hε hε'), ε < ε₀ →
        ∃ hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ,
          (∀ j : Fin 4, j ≠ 0 → ∀ u v : ℂ → SymmetricProductSpace S (n + 1),
            MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) u →
            MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (n + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
            u 0 ∈ torus (range ∘ (F.quadruple hs hS hc).curve 0) ∩
              torus (range ∘ (F.quadruple hs hS hc).curve j) → ∀ z, u z = u 0) ∧
          (∃ (A B : Set M₀) (ι : S → M₀), IsComplexHeegaardDiagram o₀ (n + 1) 1 A B
            (fun k : Fin (n + 1 + 1 - 1) => ι ∘ (F.quadruple hs hS hc).curve 0 k)
            (fun k : Fin (n + 1 + 1 - 1) => ι ∘ (F.quadruple hs hS hc).curve 1 k)
            (fun _ => ι F.base) ι) ∧
          (∃ (A B : Set M₁) (ι : S → M₁), IsComplexHeegaardDiagram o₁ (n + 1) 1 A B
            (fun k : Fin (n + 1 + 1 - 1) => ι ∘ (F.quadruple hs hS hc).curve 0 k)
            (fun k : Fin (n + 1 + 1 - 1) => ι ∘ (F.quadruple hs hS hc).curve 2 k)
            (fun _ => ι F.base) ι) ∧
          ∃ (A B : Set Y) (ι : S → Y), IsComplexHeegaardDiagram oY (n + 1) 1 A B
            (fun k : Fin (n + 1 + 1 - 1) => ι ∘ (F.quadruple hs hS hc).curve 0 k)
            (fun k : Fin (n + 1 + 1 - 1) => ι ∘ (F.quadruple hs hS hc).curve 3 k)
            (fun _ => ι F.base) ι := by
  obtain ⟨n, φ, X, _, _, _, _, _, oX, C, S₀, _, _, _, _, _, _, oS₀, Φ₀, a₀, θ₀, R, F₀, hφ, hH,
    hC, hoS₀, hΦ₀, -, H₀, hFr, hαD, ⟨U, T', -, -, hfing, hU⟩, haux⟩ :=
    exists_triangleFrame (oY := oY) hT
  obtain ⟨S, _, _, _, _, _, _, _, oS, Φ, e, hpos, hoS, hΦ, hS, hΦe, ε₀, hε₀, hsph⟩ :=
    NegativeDefinite.exists_generic_transport (hC.isOfType hT hφ hH) hoS₀ hΦ₀ F₀
  have hι : (level C ∘ Φ) ∘ ⇑e = level C ∘ Φ₀ := by
    rw [comp_assoc, hΦe]
  have hD : ∀ k, Bridge.BoundsSingularDisc (tunnelExterior T φ)
      ((level C ∘ Φ) '' range ((F₀.transport e hpos).lower k)) := fun k => by
    rw [show (level C ∘ Φ) '' range ((F₀.transport e hpos).lower k) =
        (level C ∘ Φ₀) '' range (F₀.lower k) by rw [← range_comp, ← range_comp, ← hι]; rfl]
    exact hαD k
  obtain ⟨G₀⟩ := Filling.nonempty_of_isOrientedDehnSurgery (r := -1) (s := 0) h₀ (by norm_num)
  obtain ⟨G₁⟩ := Filling.nonempty_of_isOrientedDehnSurgery (r := 0) (s := 1) h₁ (by norm_num)
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, n,
    F₀.transport e hpos, hS, NegativeDefinite.isAuxGeneric_transport e F₀ hpos haux,
    fun ψ hψ hψ0 => TriangleFrame.coarse_eq_zero_transport e F₀ hpos
      (fun χ hχ hχ0 => F₀.coarse_eq_zero hfing hU hχ hχ0) hψ hψ0,
    ε₀, hε₀, fun Q K circ lo hi ch q' ε hε hε' hs hlt => ?_⟩
  obtain ⟨hc, d₀, d₁, d₃⟩ := (H₀.transport e hpos hι).complexDiagrams hC hφ hH hoS hΦ hFr hD G₀ G₁
    (Filling.meridian (oY := oY) hT) hs
  refine ⟨hc, fun j hj => hsph ε hε hε' hlt _ ?_, ⟨_, _, _, d₀⟩, ⟨_, _, _, d₁⟩, ⟨_, _, _, d₃⟩⟩
  fin_cases j
  exacts [(hj rfl).elim, subset_union_left.trans subset_union_left,
    subset_union_right.trans subset_union_left, subset_union_right]

/-- **Subadditivity modulo a prime in a surgery triangle.** -/
theorem primeCount_triangle {q : ℕ} (hq : q.Prime)
    (hsigned : ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
      [Nonempty S] [CompactSpace S] {t : ℕ} (F : TriangleFrame S t), HasSignedTriangles F q)
    (hcount : ∀ M : BordismB.ClosedOrientedManifold 3, IsRationalHomologySphere (𝓡 3) M.carrier →
      ∃ n, HasPrimeCount M.orientation n)
    (Y N N' : BordismB.ClosedOrientedManifold 3) (K : Knot.Link (𝓡 3) Y.carrier 1)
    (T : Knot.Tube K) (a : ℤ) (hY : IsRationalHomologySphere (𝓡 3) Y.carrier)
    (hN : IsRationalHomologySphere (𝓡 3) N.carrier)
    (hN' : IsRationalHomologySphere (𝓡 3) N'.carrier)
    (hs : IsOrientedDehnSurgery Y.orientation T (fun _ => a) (fun _ => 1) N.orientation)
    (hs' : IsOrientedDehnSurgery Y.orientation T (fun _ => a + 1) (fun _ => 1) N'.orientation) :
    primeCount q N' ≤ primeCount q Y + primeCount q N := by
  have : ConnectedSpace Y.carrier := hY.2.2.2.2.1
  have h₀ := (isOrientedDehnSurgery_twist_iff (T := T) 0 a).2
    (by rwa [zero_add] : IsOrientedDehnSurgery Y.orientation T (fun _ => 0 + a) (fun _ => 1)
      N.orientation)
  have h₁ := (isOrientedDehnSurgery_twist_iff (T := T) 1 a).2
    (by rwa [add_comm] : IsOrientedDehnSurgery Y.orientation T (fun _ => 1 + a) (fun _ => 1)
      N'.orientation)
  obtain ⟨S, _, _, _, _, _, n, F, hS, haux, hcoarse, ε₀, hε₀, hF⟩ :=
    exists_sphereFreeFrame h₀.2.1 h₀ h₁
  obtain ⟨Q, R, circ, lo, hi, ch, q', ε₁, hε₁, hsig⟩ := hsigned F haux hS hcoarse
  set ε := min (min ε₀ ε₁) 1 / 2
  have hm : 0 < min (min ε₀ ε₁) 1 := lt_min (lt_min hε₀ hε₁) one_pos
  have hε : 0 < ε := half_pos hm
  obtain ⟨hlt, hε'⟩ := lt_min_iff.1 (half_lt_self hm : ε < _)
  obtain ⟨hsm, hΔ⟩ := hsig ε hε hε'.le (hlt.trans_le (min_le_right _ _))
  obtain ⟨hc, hsph, ⟨A₀, B₀, ι₀, d₀⟩, ⟨A₁, B₁, ι₁, d₁⟩, A₃, B₃, ι₃, d₃⟩ :=
    hF Q R circ lo hi ch q' ε hε hε'.le hsm (hlt.trans_le (min_le_left _ _))
  have hpairs : ∀ j (hj : (0 : Fin 4) ≠ j), ∃ M : BordismB.ClosedOrientedManifold 3,
      IsRationalHomologySphere (𝓡 3) M.carrier ∧
        ((F.quadruple hsm hS hc).pair 0 j hj).IsDiagramOf M.orientation := fun j hj => by
    fin_cases j
    exacts [(hj rfl).elim, ⟨N, hN, _, _, _, d₀⟩, ⟨N', hN', _, _, _, d₁⟩, ⟨Y, hY, _, _, _, d₃⟩]
  obtain ⟨Δ, I, _, o₁, o₂, o₃, htri⟩ := hΔ hc hpairs
  -- the three pairs as diagrams with analytic data
  have hg : 0 < n + 1 := Nat.succ_pos n
  have hd : 0 < n + 1 + 1 - 1 := by omega
  have hbase : ∀ j hj, F.base ∈ (Δ.pairData 0 j hj).marked := fun j hj =>
    (Δ.pairData 0 j hj).w_mem ⟨0, Nat.one_pos⟩
  let D₁ := KnotFloer.SurgeryFormula.analyticDiagramOfData d₀ (hsph 1 (by decide))
    (Δ.pairData 0 1 (by decide)).exists_isNearlySymmetric
    (Δ.pairData 0 1 (by decide)).meetsEveryRegion (hbase 1 (by decide))
    (Δ.pairData 0 1 (by decide)).disjoint_closure
  let D₂ := KnotFloer.SurgeryFormula.analyticDiagramOfData d₁ (hsph 2 (by decide))
    (Δ.pairData 0 2 (by decide)).exists_isNearlySymmetric
    (Δ.pairData 0 2 (by decide)).meetsEveryRegion (hbase 2 (by decide))
    (Δ.pairData 0 2 (by decide)).disjoint_closure
  let D₃ := KnotFloer.SurgeryFormula.analyticDiagramOfData d₃ (hsph 3 (by decide))
    (Δ.pairData 0 3 (by decide)).exists_isNearlySymmetric
    (Δ.pairData 0 3 (by decide)).meetsEveryRegion (hbase 3 (by decide))
    (Δ.pairData 0 3 (by decide)).disjoint_closure
  choose U₁ hU₁ hP₁ using fun i =>
    exists_nhds_primeCount_data hN (hcount N hN) D₁ hg hd (o₁ i)
  choose U₂ hU₂ hP₂ using fun i =>
    exists_nhds_primeCount_data hN' (hcount N' hN') D₂ hg hd (o₂ i)
  choose U₃ hU₃ hP₃ using fun i =>
    exists_nhds_primeCount_data hY (hcount Y hY) D₃ hg hd (o₃ i)
  obtain ⟨i, J₁, J₂, J₃, hJ₁, hJ₂, hJ₃, hR₁, hR₂, hR₃, hle⟩ :=
    htri ((⋂ i, U₁ i) ∩ (⋂ i, U₂ i) ∩ ⋂ i, U₃ i)
      (Filter.inter_mem (Filter.inter_mem (Filter.iInter_mem.2 hU₁) (Filter.iInter_mem.2 hU₂))
        (Filter.iInter_mem.2 hU₃))
      _ _ _ ((Δ.pairData 0 1 (by decide)).holdsForGenericPath_forall fun i => hP₁ i)
      ((Δ.pairData 0 2 (by decide)).holdsForGenericPath_forall fun i => hP₂ i)
      ((Δ.pairData 0 3 (by decide)).holdsForGenericPath_forall fun i => hP₃ i)
  have e₁ := hR₁ i (mem_iInter.1 hJ₁.1.1 i) q hq
  have e₂ := hR₂ i (mem_iInter.1 hJ₂.1.2 i) q hq
  have e₃ := hR₃ i (mem_iInter.1 hJ₃.2 i) q hq
  have key : ∀ {k₁ r₁ k₂ r₂ k₃ r₃ : ℕ} {p₁ p₂ p₃ : ℤ}, (k₁ : ℤ) = r₁ + p₁ →
      (k₂ : ℤ) = r₂ + p₂ → (k₃ : ℤ) = r₃ + p₃ → k₂ + r₁ + r₃ ≤ k₁ + k₃ + r₂ → p₂ ≤ p₃ + p₁ := by
    intros
    omega
  exact key e₁ e₂ e₃ hle

end FurtherProofs.DInvariant.FloerTheory.InfinityPrime

end
