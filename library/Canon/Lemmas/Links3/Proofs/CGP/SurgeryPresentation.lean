/-
Surgery presentations of coloured triples are those of the ribbon graphs that they read.
-/
import Canon.Bridge.Proofs.CGP.PresentationOfGluing
import Canon.Bridge.Proofs.CGP.State.ValueSurgery
import Canon.Bridge.Proofs.CGP.State.Value.Presentation
import Canon.Lemmas.Links3.Proofs.CGP.DepictsMotion
import Canon.Lemmas.Links3.Proofs.CGP.ReadingMotion
import Canon.Lemmas.Links3.Proofs.CGP.SurgeryFraming
import Canon.Lemmas.Links3.Proofs.CGP.TripleReading

/-!
# Surgery presentations of coloured triples

A diagram of a framed link and a coloured graph in its complement presents a coloured triple when
surgery on the link gives the manifold and carries the graph to that of the triple.  This is a
surgery presentation in the official sense of the ribbon graph that the triple reads: the official
presentation consists of a closed ribbon diagram with annuli, and the diagram of the proofs is a
diagram of the link of these annuli and the rest.

## Main results

* `Published3.Links.exists_presents_iff`
* `Published3.Links.isComputable_iff`
-/

open CategoryTheory Set Function Canon AlgebraicTopology QuantumGroup UnrolledSl2 Metric
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {X : ColouredTriple r}
  {T : RibbonGraphB.InManifold (WeightModuleB r)
    (Manifold.Orientation.ofOther X.manifold.orientation)}
  {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
  {D : SurgeryRibbonDiagram r} {g : Fin D.numSurgery → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}

/-- **Surgery presentations of coloured triples.**  Let the coloured triple `X` read the ribbon
graph `T` with the class `w`.  A diagram `D` presents `X` and induces the degrees `g` exactly when
some surgery presentation `Λ` of `T`, coloured by `w`, has `D` as a diagram of the link of its
annuli and of the rest of `Λ`, and `g` lists the colours of the annuli. -/
theorem exists_presents_iff (hX : CGP.IsTripleReading X T w) :
    (∃ L, D.Presents X g L) ↔
      ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
        (Tb : Knot.Tube L) (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → X.manifold.carrier)
        (Λ : RibbonGraphB.Diagram
          (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
          RibbonGraphB.Boundary.empty)
        (κ : Fin n → Fin Λ.graph.ribbons)
        (k : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (h : CGP.IsPresentationColouring Tb φ Λ κ T w k) (R : h.1.rest.Realisation)
        (num : Fin n ≃ Fin D.numSurgery),
        D.Depicts (Λ.annuliLink h.1.2.1 fun j => (h.1.2.2.1 j).1) num (h.1.readingGraph R).1 ∧
          ∀ i, g (num i) = k (κ i) := by
  obtain ⟨P, RP, θ, rfl, hK, hd, hθ⟩ := hX.exists_isDiffeomorphic
  set Y : ColouredTriple r := ⟨X.manifold, _, _, θ⟩
  have he : IsOrientationPreserving X.manifold.orientation
      (Manifold.Orientation.ofOther X.manifold.orientation).toOther
      (Diffeomorph.refl (𝓡 3) X.manifold.carrier ∞) := by
    rw [Manifold.Orientation.toOther_ofOther]
    exact isOrientationPreserving_id _
  constructor
  · rintro ⟨L, hP⟩
    obtain ⟨num, T₀, τ, ψ, σ, hD, hτ, hg, hcar, hdeg⟩ := hP.of_isDiffeomorphic hd
    have hR : Y.IsReadBy L ψ ⟨T₀, hD.1⟩ (g ∘ num) := ⟨hD.disjoint, hcar, hdeg⟩
    have hi : (ψ ∘ toSphereThree) '' T₀.image = P.graph.support := hcar.image_eq.trans hK
    obtain ⟨a, ha, v, e, Φ, ψ', Lk, Tb, Λ, κ, hpres, hc, hψ, hΛ, -, -⟩ :=
      CGP.exists_presentation_of_covered he P hτ hg fun q hq => by
        have h : P.chart q ∈ P.graph.support := P.support_graph.symm ▸ mem_image_of_mem _ hq
        rw [← hi] at h
        obtain ⟨x, hx, hxq⟩ := h
        exact ⟨x, fun hxL => disjoint_left.1 hD.disjoint hxL hx, hxq⟩
    obtain ⟨k, hk⟩ := hpres.exists_colouring w
    obtain ⟨R⟩ := hpres.rest.exists_realisation
    have hG := hpres.isReadingGraph R P rfl RP (Y := Y)
      (Diffeomorph.refl (𝓡 3) X.manifold.carrier ∞) rfl
    have hR' := hG.isReadBy (h := hk) ((image_id _).trans hK) fun γ γ' hγ => hθ γ γ' hγ
    obtain ⟨τ', σ', hτ', hg'⟩ := hpres.exists_gluing_copy he
    have hc' : ∀ i t, Φ.toFun 1 (L.curve i t) =
        (Λ.annuliLink hpres.2.1 fun j => (hpres.2.2.1 j).1).curve (e i) t := fun i t =>
      (hc i t).trans (hΛ (e i) t).symm
    have hT := isCarriedBy_of_motion (Y := Y) hg' hR.disjoint hR.carried hR'.disjoint hR'.carried
      hc' hψ
    refine ⟨_, Lk, Tb, _, Λ, κ, k, hk, R, e.symm.trans num, depicts_of_motion
      (L' := Λ.annuliLink hpres.2.1 fun j => (hpres.2.2.1 j).1) hD Φ e hc'
      (fun i => areFramingsHomotopic_of_isSurgeryGluing hτ hg hτ' hg' (Φ.smooth_at 1)
        (Φ.smooth_inv_at 1) (Φ.left_inv 1) hψ (hc' i)) hT (hpres.readingGraph R).2 hR'.disjoint,
      fun i => ?_⟩
    obtain ⟨i, rfl⟩ := e.surjective i
    rw [Equiv.trans_apply, e.symm_apply_apply]
    exact (degree_eq_of_motion (Y := Y) hg hR hR' hc' hψ hT.image_eq i).symm
  · rintro ⟨n, L, Tb, φ, Λ, κ, k, h, R, num, hD, hk⟩
    have hG := h.1.isReadingGraph R P rfl RP (Y := Y)
      (Diffeomorph.refl (𝓡 3) X.manifold.carrier ∞) rfl
    obtain ⟨τ, σ, hτ, hg⟩ := h.1.exists_gluing_copy he
    have hR := hG.isReadBy (h := h) ((image_id _).trans hK) fun γ γ' hγ => hθ γ γ' hγ
    obtain rfl : g = fun j => k (κ (num.symm j)) := funext fun j => by
      rw [← hk, num.apply_symm_apply]
    exact ⟨_, (SurgeryRibbonDiagram.presents_of_isReadBy (X := Y) hτ hg hR hD).of_isDiffeomorphic
      hd.symm⟩

/-- The colours of the strands of a ribbon graph are those of the ribbons of its surgery
presentations along the empty link. -/
theorem exists_strands_iff_of_isSurgeryPresentation {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {T : RibbonGraphB.InManifold C o}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0} {Tb : Knot.Tube L}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty} {κ : Fin 0 → Fin Λ.graph.ribbons}
    (h : CGP.IsSurgeryPresentation Tb φ Λ κ T) (p : C → Prop) :
    (∃ z ∈ T.strands, p z.2.2.2) ↔ ∃ ρ, p (Λ.colouring.ribbon ρ) := by
  have hT : T.strands = (RibbonGraphB.Figure.image (𝓡 3) (φ ∘ CGP.sphereChart)
      ({z ∈ Λ.figure.1 | ∀ i s, z.1 ≠ Λ.strand (κ i) s}, Λ.figure.2)).1 :=
    congrArg Prod.fst h.2.2.2
  rw [hT]
  constructor
  · rintro ⟨_, ⟨_, ⟨⟨ρ, s, -, a, -, b, -, c, rfl⟩, -⟩, rfl⟩, hp⟩
    exact ⟨ρ, hp⟩
  · rintro ⟨ρ, hp⟩
    exact ⟨_, ⟨_, ⟨⟨ρ, 0, left_mem_Icc.2 zero_le_one, 1, one_pos, 1, one_pos, 0, rfl⟩,
      fun i => i.elim0⟩, rfl⟩, hp⟩

/-- **Computable presentations of coloured triples.**  Let the coloured triple `X` read the ribbon
graph `T` with the class `w`.  A diagram `D` is a computable presentation of `X` that induces the
degrees `g` exactly when some official computable surgery presentation of `T` and `w` has `D` as a
diagram of the link of its annuli and of the rest, and `g` lists the colours of the annuli. -/
theorem isComputable_iff (hX : CGP.IsTripleReading X T w) :
    D.IsComputable X g ↔
      ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
        (Tb : Knot.Tube L) (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → X.manifold.carrier)
        (Λ : RibbonGraphB.Diagram
          (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
          RibbonGraphB.Boundary.empty)
        (κ : Fin n → Fin Λ.graph.ribbons)
        (k : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (h : CGP.IsComputablePresentation T w Tb φ Λ κ k) (R : h.1.1.rest.Realisation)
        (num : Fin n ≃ Fin D.numSurgery),
        D.Depicts (Λ.annuliLink h.1.1.2.1 fun j => (h.1.1.2.2.1 j).1) num
          (h.1.1.readingGraph R).1 ∧ ∀ i, g (num i) = k (κ i) := by
  rw [SurgeryRibbonDiagram.IsComputable, exists_presents_iff hX,
    hasProjectiveEdge_iff_of_isTripleReading hX]
  constructor
  · rintro ⟨⟨n, L, Tb, φ, Λ, κ, k, h, R, num, hD, hk⟩, hc⟩
    have hn : n = D.numSurgery := Fin.equiv_iff_eq.1 ⟨num⟩
    refine ⟨n, L, Tb, φ, Λ, κ, k, ⟨h, hc.imp (fun hc => ⟨hn ▸ hc.1, fun i m => ?_⟩) fun hc => ?_⟩,
      R, num, hD, hk⟩
    · exact hk i ▸ hc.2 (num i) m
    · obtain rfl : n = 0 := hn.trans hc.1
      exact ⟨rfl, (exists_strands_iff_of_isSurgeryPresentation h.1 _).1 hc.2⟩
  · rintro ⟨n, L, Tb, φ, Λ, κ, k, ⟨h, hc⟩, R, num, hD, hk⟩
    have hn : n = D.numSurgery := Fin.equiv_iff_eq.1 ⟨num⟩
    refine ⟨⟨n, L, Tb, φ, Λ, κ, k, h, R, num, hD, hk⟩,
      hc.imp (fun hc => ⟨hn ▸ hc.1, fun i m => ?_⟩) fun hc => ?_⟩
    · obtain ⟨i, rfl⟩ := num.surjective i
      exact hk i ▸ hc.2 i m
    · obtain rfl : n = 0 := hc.1
      exact ⟨hn.symm, (exists_strands_iff_of_isSurgeryPresentation h.1 _).2 hc.2⟩

end Published3.Links

end
