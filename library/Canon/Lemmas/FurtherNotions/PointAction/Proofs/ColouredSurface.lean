/-
The quantum representation of a surface with coloured marked points or boundary circles.
-/
import Canon.Lemmas.FurtherNotions.JointFaithful.Proofs.Kernel
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.SurjectiveAction
import Canon.Lemmas.FurtherNotions.PointAction.Representative
import Canon.Lemmas.FurtherNotions.Proofs.CappedBoundary.ClosedSurface

/-!
# The quantum representation of a surface with coloured marked points or boundary circles

The mapping class group of a surface with coloured boundary circles and coloured marked points acts
on the operator space `QuantumRep.OperatorSpace` by moving links.  For a connected surface the
operator space is the space of all endomorphisms of the vector space of the universal construction
for the closed surface with banded points of these colours: a framed link of the thickened surface
acts by gluing the cylinder with the link and with the straight strands over the points.  The action
of a mapping class on the operators is the conjugation by its operator on this vector space.

## Main results

* `FurtherNotions.PointAction.exists_equiv_end_rep_eq_conj`: a closed surface with coloured points.
* `FurtherNotions.PointAction.exists_equiv_end_rep_eq_conj_of_boundary`: a surface with coloured
  boundary circles and coloured points.
-/

open scoped Manifold ContDiff
open BordismB Function FurtherNotions.MarkedPoints Set Skein TopologicalSpace WRT

noncomputable section

namespace FurtherNotions.PointAction

open QuantumRep (punctured)

variable {S : ExtendedSurface} [ConnectedSpace S.surface.carrier] {P : BandedPoints S} {p : ℕ}
  {A : ℂˣ} (hp : 3 ≤ p) (hA : orderOf A = 2 * p)

include hp hA in
/-- **The action on links is the conjugation by the action on the vector space.**  Let `Σ` be a
connected closed surface with coloured banded points, at least one, let their colours be colours of
the theory `V_p`, and let `d` be the colours of their centres.  The operator space of the surface
with these coloured marked points is isomorphic to the space of all endomorphisms of the vector
space `V_p(Σ)` of the surface with the banded points, with the following properties.

* The operator of a framed link of the thickened surface that misses the intervals is given by
  gluing: it sends the vector of a 3-manifold with a tangle to the vector of its gluing with the
  cylinder over the surface, with the framed link and the straight strands over the points in it.
* Every mapping class that preserves the colours has a representative that preserves the coloured
  banded points.
* Its action on the operator space by the quantum representation is, for every such representative
  and every integer `n`, the conjugation by the operator of its extended ribbon mapping class. -/
theorem exists_equiv_end_rep_eq_conj (hP : (markedPoints P).Nonempty)
    (hdp : ∀ i, P.colour i ∈ theoryColours p)
    (c : ConnectedComponents ((𝓡 2).boundary S.surface.carrier) → ℕ) {d : S.surface.carrier → ℕ}
    (hd : ∀ i, d (P.interval i 0) = P.colour i) :
    ∃ Ψ : QuantumRep.OperatorSpace S.surface.orientation (markedPoints P) A c d ≃ₗ[ℂ]
        Module.End ℂ (PointStateSpace p A P),
      (∀ (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured (markedPoints P) × ℝ))
        (F : PointFilling P) (X : ExtendedBordismB F.1.1 S) (LX : Set X.toBordismB.carrier)
        (hLX : P.IsTangle X.toBordismB.outCollar LX)
        (j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier)
        (j₂ : (BordismB.cylinder S.surface).carrier → X.toBordismB.carrier),
        Disjoint (QuantumRep.shadow L) (intervalSet P ×ˢ univ) →
        F.2.1.IsGluing (QuantumAction.cylinder S) X j₁ j₂ →
        LX = j₁ '' F.2.2.1 ∪
          j₂ '' (QuantumAction.squeeze S.surface '' QuantumRep.shadow L ∪ P.strands) →
        Ψ (QuantumRep.OperatorSpace.mk S.surface.orientation (markedPoints P) A c d L)
            (PointStateSpace.mk p A F) = PointStateSpace.mk p A ⟨F.1, X, LX, hLX⟩) ∧
      ∀ φ : Surface.Mod S.surface.orientation (markedPoints P),
        ∀ hφ : QuantumRep.PreservesColours d φ,
        (∃ (f : Surface.diffeoGroup S.surface.orientation (markedPoints P))
          (g : StatementNotions.PreservingDiffeo P), φ = QuotientGroup.mk f ∧
            ∀ x, g.1.1 x = (f : S.surface.carrier ≃ₜ S.surface.carrier) x) ∧
        ∀ (f : Surface.diffeoGroup S.surface.orientation (markedPoints P))
          (g : StatementNotions.PreservingDiffeo P), φ = QuotientGroup.mk f →
            (∀ x, g.1.1 x = (f : S.surface.carrier ≃ₜ S.surface.carrier) x) →
          ∀ ρ, StatementNotions.IsRibbonQuantumRepresentation p A P ρ → ∀ (n : ℤ) x,
            Ψ (QuantumRep.rep S.surface.orientation (markedPoints P) A c d φ hφ x) =
              (ρ (StatementNotions.RibbonClass.mk g, n)).conj (Ψ x) := by
  have h4 : p = 4 → ∀ i, P.colour i ≤ 1 := fun h i => by
    have h2 : theoryColours p = QuantumRep.colours (p / 2) := if_pos (h.symm ▸ by decide)
    have h3 := QuantumRep.mem_colours.1 (h2.le (hdp i))
    omega
  have h := relations_le_ker_markedMap hp hA hP h4 c hd
  have : Nonempty (Fin P.count) := ⟨hP.some_mem.choose⟩
  have hb : Bijective (operatorMap hp hA h) := ⟨LinearMap.ker_eq_bot.1
    (Submodule.ker_liftQ_eq_bot _ _ h (JointFaithful.ker_markedMap_le hp hA hP c hd hdp)),
    fun T => by
      obtain ⟨x, rfl⟩ := surjective_markedMap hp hA hdp T
      exact ⟨Submodule.Quotient.mk x, rfl⟩⟩
  refine ⟨LinearEquiv.ofBijective _ hb, fun L F X LX hLX j₁ j₂ hL hX hset => ?_,
    fun φ hφ => ⟨?_, ?_⟩⟩
  · exact markedMap_mk_mk hp hA L hL hLX hX hset
  · obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    obtain ⟨f', g, hf, hg⟩ := exists_preservingDiffeo P hd f (hφ f rfl)
    exact ⟨f', g, hf, hg⟩
  · rintro f g rfl hfg ρ hρ n x
    exact operatorMap_rep hp hA h hρ f g hfg n hφ x

/-- An embedding of a bordered surface in a surface carries the framed links of the thickened
surface with it. -/
theorem exists_shadow_eq_image {S : Type*} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {X : Type*} [TopologicalSpace X]
    [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡 2) X} {ι : S → X}
    (hι : ContMDiff (𝓡∂ 2) (𝓡 2) ∞ ι) (hιi : Injective ι) (hιo : o.Preserves o' ι) {C : Set S}
    {C' : Set X} (h : ∀ x : punctured C, ι x ∈ punctured C')
    (L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (punctured C × ℝ)) :
    ∃ L' : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (punctured C' × ℝ),
      QuantumRep.shadow L' = Prod.map ι id '' QuantumRep.shadow L := by
  refine ⟨L.map (Prod.map (QuantumRep.opensMap _ _ ι h) id), ?_⟩
  rw [QuantumRep.shadow, FramedLink.coe_map (o := thickenedOrientation (o.restrictOpens _))
    (o' := thickenedOrientation (o'.restrictOpens _))
    ((QuantumRep.contMDiff_opensMap hι h).prodMap contMDiff_id)
    ((QuantumRep.injective_opensMap hιi h).prodMap injective_id)
    (preserves_prodMap_id_of_contMDiff (QuantumRep.contMDiff_opensMap hι h)
      (QuantumRep.preserves_opensMap hι hιo h)), QuantumRep.shadow, image_image, image_image]
  rfl

include hp hA in
/-- **Coloured boundary circles and marked points.**  Let `S` be a connected surface of genus `g`
with boundary circles and finitely many marked points `C` in its interior, at least one circle or
point, coloured with colours of the theory `V_p`.  It lies in a closed surface of genus `g` in which
every boundary circle bounds a disc around a banded point of its colour, and every marked point is
the centre of a banded point of its colour.  The operator space of `S` is isomorphic to the space of
all endomorphisms of the vector space `V_p` of the closed surface with these points, with the
following properties.

* The operator of a framed link of the thickened surface `S` that misses the intervals is given by
  gluing the cylinder over the closed surface with the link and with the straight strands over the
  points.
* Every mapping class of `S` that preserves the colours has a representative `f` with an extension
  `F` to the closed surface by the identity, and the class of `F` has a representative that
  preserves the coloured banded points.  The action of `f` on the operator space by the quantum
  representation is the conjugation by the operator of the extended ribbon mapping class of this
  representative. -/
theorem exists_equiv_end_rep_eq_conj_of_boundary {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) {g n : ℕ} (hS : Surface.IsOfType S g n 0) {C : Set S}
    (hCf : C.Finite) (hCi : C ⊆ (𝓡∂ 2).interior S)
    (hne : ((𝓡∂ 2).boundary S).Nonempty ∨ C.Nonempty)
    (c : ConnectedComponents ((𝓡∂ 2).boundary S) → ℕ) (hc : ∀ b, c b ∈ theoryColours p) (d : S → ℕ)
    (hd : ∀ x ∈ C, d x ∈ theoryColours p) :
    ∃ (Y : ExtendedSurface) (P : BandedPoints Y) (ι : S → Y.surface.carrier)
      (σ : ConnectedComponents ((𝓡∂ 2).boundary S) ⊕ C ≃ Fin P.count)
      (Ψ : QuantumRep.OperatorSpace o C A c d ≃ₗ[ℂ] Module.End ℂ (PointStateSpace p A P)),
      Surface.IsOfType Y.surface.carrier g 0 0 ∧ ContMDiff (𝓡∂ 2) (𝓡 2) ∞ ι ∧ Injective ι ∧
      o.Preserves Y.surface.orientation ι ∧
      (∀ b, P.colour (σ (.inl b)) = c b ∧
        (∀ t ∈ Icc (-1 : ℝ) 1, P.interval (σ (.inl b)) t ∉ range ι) ∧
        ∃ e : ℂ → Y.surface.carrier,
          IsPointDisc (markedPoints P) (P.interval (σ (.inl b)) 0) e ∧
          e '' Metric.sphere 0 1 = ι '' (Subtype.val '' (ConnectedComponents.mk ⁻¹' {b})) ∧
          e '' Metric.closedBall 0 1 ∩ range ι = e '' Metric.sphere 0 1) ∧
      (∀ x, P.colour (σ (.inr x)) = d x ∧ P.interval (σ (.inr x)) 0 = ι x) ∧
      (∀ (L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (punctured C × ℝ))
        (F : PointFilling P) (X : ExtendedBordismB F.1.1 Y) (LX : Set X.toBordismB.carrier)
        (hLX : P.IsTangle X.toBordismB.outCollar LX)
        (j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier)
        (j₂ : (BordismB.cylinder Y.surface).carrier → X.toBordismB.carrier),
        Disjoint (Prod.map ι id '' QuantumRep.shadow L) (intervalSet P ×ˢ univ) →
        F.2.1.IsGluing (QuantumAction.cylinder Y) X j₁ j₂ →
        LX = j₁ '' F.2.2.1 ∪ j₂ '' (QuantumAction.squeeze Y.surface ''
          (Prod.map ι id '' QuantumRep.shadow L) ∪ P.strands) →
        Ψ (QuantumRep.OperatorSpace.mk o C A c d L) (PointStateSpace.mk p A F) =
          PointStateSpace.mk p A ⟨F.1, X, LX, hLX⟩) ∧
      ∀ (φ : Surface.Mod o C) (hφ : QuantumRep.PreservesColours d φ),
        ∃ (f : Surface.diffeoGroup o C)
          (F F' : Surface.diffeoGroup Y.surface.orientation (markedPoints P))
          (g : StatementNotions.PreservingDiffeo P), φ = QuotientGroup.mk f ∧
          (∀ x, (F : Y.surface.carrier ≃ₜ Y.surface.carrier) (ι x) = ι ((f : S ≃ₜ S) x)) ∧
          (∀ y ∉ range ι, (F : Y.surface.carrier ≃ₜ Y.surface.carrier) y = y) ∧
          (QuotientGroup.mk F : Surface.Mod Y.surface.orientation (markedPoints P)) =
            QuotientGroup.mk F' ∧
          (∀ x, g.1.1 x = (F' : Y.surface.carrier ≃ₜ Y.surface.carrier) x) ∧
          ∀ ρ, StatementNotions.IsRibbonQuantumRepresentation p A P ρ → ∀ (m : ℤ) x,
            Ψ (QuantumRep.rep o C A c d φ hφ x) =
              (ρ (StatementNotions.RibbonClass.mk g, m)).conj (Ψ x) := by
  obtain ⟨Y, P, ι, σ, dY, E, hY, hι, hιi, hιo, hdY, hb, hx, hE, hrep⟩ :=
    CappedBoundary.exists_bandedPoints o hS hCf hCi A c d
  have : ConnectedSpace Y.surface.carrier := hY.connectedSpace
  have hP : (markedPoints P).Nonempty := by
    obtain ⟨x, hx⟩ | ⟨x, hx⟩ := hne
    · exact ⟨_, σ (.inl (ConnectedComponents.mk ⟨x, hx⟩)), rfl⟩
    · exact ⟨_, σ (.inr ⟨x, hx⟩), rfl⟩
  have hdp : ∀ i, P.colour i ∈ theoryColours p := fun i => by
    obtain ⟨b | x, rfl⟩ := σ.surjective i
    · exact (hb b).1 ▸ hc b
    · exact (hx x).1 ▸ hd x x.2
  obtain ⟨Ψ, hΨ, hΨrep⟩ := exists_equiv_end_rep_eq_conj hp hA hP hdp 0 hdY
  refine ⟨Y, P, ι, σ, E.trans Ψ, hY, hι, hιi, hιo, hb, hx,
    fun L F X LX hLX j₁ j₂ hL hX hset => ?_, fun φ hφ => ?_⟩
  · obtain ⟨L', hL'⟩ := exists_shadow_eq_image hι hιi hιo (C := C) (C' := markedPoints P)
      (fun y hy => by
        rw [(finite_markedPoints P).isClosed.closure_eq] at hy
        obtain ⟨i, hi⟩ := hy
        obtain ⟨b | x, rfl⟩ := σ.surjective i
        · exact (hb b).2.1 0 (by norm_num) ⟨y, hi.symm⟩
        · exact y.2 (subset_closure (hιi (hi.symm.trans (hx x).2) ▸ x.2))) L
    rw [LinearEquiv.trans_apply, hE L L' hL']
    rw [← hL'] at hL hset
    exact hΨ L' F X LX hLX j₁ j₂ hL hX hset
  · obtain ⟨f, F, hF, rfl, hFf, hFι, hφ'⟩ := hrep φ hφ
    obtain ⟨⟨F', g, hF', hg⟩, h⟩ := hΨrep _ hF
    exact ⟨f, F, F', g, rfl, hFf, hFι, hF', hg, fun ρ hρ m x => by
      rw [LinearEquiv.trans_apply, hφ', h F' g hF' hg ρ hρ m]
      rfl⟩

end FurtherNotions.PointAction
