/-
The image of the quantum representation as a subgroup of the projective linear group.
-/
import Canon.LinearAlgebra.ProjectiveGeneralLinearGroup
import Canon.Lemmas.LinearAlgebra.SkolemNoether
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.ColouredSurface
import Canon.Lemmas.FurtherNotions.QuantumAction.Proofs.ClosedSurface
import Canon.Lemmas.StatementNotions.WRT.RibbonRepresentation
import Canon.QuantumRep.Image

/-!
# The image of the quantum representation in `PGL(V)`

The image of the quantum representation of a surface is recorded by `QuantumRep.projectiveImage` as
a group of automorphisms of the operator space.  For a connected surface this group is isomorphic to
the image of the mapping class group in `PGL(V)`, where `V` is the vector space `V_p` of the
universal construction: it embeds in `PGL(V)`, and the automorphism of the operators which a mapping
class gives goes to the class of its operator on `V`.

## Main results

* `FurtherNotions.PointAction.exists_injective_projGenLinGroup`: a group of conjugations by
  automorphisms of `V` embeds in `PGL(V)`.
* `FurtherNotions.PointAction.exists_projectiveImage_of_empty`: closed surfaces.
* `FurtherNotions.PointAction.exists_projectiveImage`: closed surfaces with coloured points.
* `FurtherNotions.PointAction.exists_projectiveImage_of_boundary`: surfaces with coloured boundary
  circles and coloured points.
-/

open scoped Manifold ContDiff
open BordismB Function FurtherNotions.MarkedPoints Set StatementNotions WRT

noncomputable section

namespace FurtherNotions.PointAction

open LinearEquiv (ProjGenLinGroup quotientCenterEquivAlgAut)
open QuantumRep (PreservesColours projectiveImage rep)

/-- **A group of conjugations lies in `PGL(V)`.**  Let a space `O` be isomorphic to the space of
endomorphisms of `V`, and let each element of a group `G` of automorphisms of `O` be the conjugation
by an automorphism of `V`.  Then `G` embeds in `PGL(V)`: an element of `G` goes to the class of the
automorphisms by which it conjugates. -/
theorem exists_injective_projGenLinGroup {k V O : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup O] [Module k O] (Ψ : O ≃ₗ[k] Module.End k V) (G : Subgroup (O ≃ₗ[k] O))
    (hG : ∀ T ∈ G, ∃ U : V ≃ₗ[k] V, ∀ x, Ψ (T x) = U.conj (Ψ x)) :
    ∃ e : G →* ProjGenLinGroup k V, Injective e ∧
      ∀ (T : G) (U : V ≃ₗ[k] V), (∀ x, Ψ (T.1 x) = U.conj (Ψ x)) → e T = QuotientGroup.mk U := by
  choose! U hU using hG
  have key : ∀ (T : G) (W : V ≃ₗ[k] V), (∀ x, Ψ (T.1 x) = W.conj (Ψ x)) →
      (QuotientGroup.mk (U T.1) : ProjGenLinGroup k V) = QuotientGroup.mk W := fun T W hW =>
    (quotientCenterEquivAlgAut k V).injective (AlgEquiv.ext fun X => by
      obtain ⟨x, rfl⟩ := Ψ.surjective X
      exact (hU T.1 T.2 x).symm.trans (hW x))
  refine ⟨MonoidHom.mk' (fun T => QuotientGroup.mk (U T.1)) fun S T => ?_, fun S T h => ?_, key⟩
  · refine key (S * T) (U S.1 * U T.1) fun x => ?_
    show Ψ (S.1 (T.1 x)) = _
    rw [hU S.1 S.2, hU T.1 T.2]
    rfl
  · refine Subtype.ext (LinearEquiv.ext fun x => Ψ.injective ?_)
    rw [hU S.1 S.2, hU T.1 T.2]
    exact congrArg (fun q => quotientCenterEquivAlgAut k V q (Ψ x)) h

variable {S : ExtendedSurface} {p : ℕ} {A : ℂˣ} (hp : 3 ≤ p) (hA : orderOf A = 2 * p)

include hp hA in
/-- **The image in `PGL(V)` for a closed surface.**  Let `Σ` be a connected closed surface and `ρ`
the quantum representation on its vector space `V_p(Σ)`.  The image of the quantum representation in
operator form is isomorphic to the image of `ρ` in `PGL(V_p(Σ))`; the element of the class of a
diffeomorphism `f` goes to the class of the operator of `(f, n)`, for every weight `n`. -/
theorem exists_projectiveImage_of_empty [ConnectedSpace S.surface.carrier]
    (c : ConnectedComponents ((𝓡 2).boundary S.surface.carrier) → ℕ) (d : S.surface.carrier → ℕ)
    {ρ : S.extendedMappingClassGroup →* (PointStateSpace p A (BandedPoints.empty S) ≃ₗ[ℂ]
      PointStateSpace p A (BandedPoints.empty S))}
    (hρ : PointStateSpace.IsQuantumRepresentation p A S ρ) :
    ∃ e : projectiveImage S.surface.orientation ∅ A c d finite_empty →*
        ProjGenLinGroup ℂ (PointStateSpace p A (BandedPoints.empty S)),
      Injective e ∧ e.range = ((QuotientGroup.mk' (Subgroup.center _)).comp ρ).range ∧
      ∀ (f : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier))
        (g : ClosedOrientedManifold.OrientedDiffeo S.surface S.surface),
        (∀ x, g.toFun x = (f : S.surface.carrier ≃ₜ S.surface.carrier) x) → ∀ n : ℤ,
          e ⟨rep S.surface.orientation ∅ A c d (QuotientGroup.mk f)
              (QuantumRep.preservesColours_empty d _),
            _, QuantumRep.preservesColours_empty d _, rfl⟩ =
            QuotientGroup.mk (ρ (ClosedOrientedManifold.IsotopyClass.mk g, n)) := by
  obtain ⟨Ψ, -, hΨ⟩ := QuantumAction.exists_equiv_end_rep_eq_conj hp hA S c d
  have hfg : ∀ f : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier),
      ∃ g : ClosedOrientedManifold.OrientedDiffeo S.surface S.surface,
        ∀ x, g.toFun x = (f : S.surface.carrier ≃ₜ S.surface.carrier) x := fun f =>
    ⟨⟨⟨f.1.toEquiv, f.2.1.1.1, f.2.1.1.2.1⟩, f.2.1.1.2.2⟩, fun _ => rfl⟩
  obtain ⟨e, he, h⟩ := exists_injective_projGenLinGroup Ψ
    (projectiveImage S.surface.orientation ∅ A c d finite_empty) (by
      rintro _ ⟨φ, hφ, rfl⟩
      obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
      obtain ⟨g, hg⟩ := hfg f
      exact ⟨_, hΨ ρ hρ f g hg 0⟩)
  have key := fun f g hg n => h ⟨rep S.surface.orientation ∅ A c d (QuotientGroup.mk f)
    (QuantumRep.preservesColours_empty d _), _, QuantumRep.preservesColours_empty d _, rfl⟩ _
      (hΨ ρ hρ f g hg n)
  refine ⟨e, he, le_antisymm ?_ ?_, key⟩
  · rintro _ ⟨⟨_, φ, hφ, rfl⟩, rfl⟩
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    obtain ⟨g, hg⟩ := hfg f
    exact ⟨_, (key f g hg 0).symm⟩
  · rintro _ ⟨⟨⟨g⟩, n⟩, rfl⟩
    refine ⟨_, key ⟨g.1.toHomeomorph, ⟨⟨g.1.contMDiff, g.1.symm.contMDiff, g.2⟩, fun x hx => ?_⟩,
      image_empty _⟩ g (fun _ => rfl) n⟩
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim

include hp hA in
/-- **The image in `PGL(V)` for a surface with coloured points.**  Let `Σ` be a connected closed
surface with coloured banded points, at least one, let their colours be colours of the theory `V_p`,
and let `ρ` be the quantum representation on the vector space `V_p(Σ)`.  The image of the quantum
representation in operator form is isomorphic to the image of `ρ` in `PGL(V_p(Σ))`; the element of
the class of a diffeomorphism `f` that preserves the coloured banded points goes to the class of the
operator of `(f, n)`, for every weight `n`. -/
theorem exists_projectiveImage [ConnectedSpace S.surface.carrier] {P : BandedPoints S}
    (hP : (markedPoints P).Nonempty) (hdp : ∀ i, P.colour i ∈ theoryColours p)
    (c : ConnectedComponents ((𝓡 2).boundary S.surface.carrier) → ℕ) {d : S.surface.carrier → ℕ}
    (hd : ∀ i, d (P.interval i 0) = P.colour i)
    {ρ : RibbonExtendedClass P →* (PointStateSpace p A P ≃ₗ[ℂ] PointStateSpace p A P)}
    (hρ : IsRibbonQuantumRepresentation p A P ρ) :
    ∃ e : projectiveImage S.surface.orientation (markedPoints P) A c d (finite_markedPoints P) →*
        ProjGenLinGroup ℂ (PointStateSpace p A P),
      Injective e ∧ e.range = ((QuotientGroup.mk' (Subgroup.center _)).comp ρ).range ∧
      ∀ (f : Surface.diffeoGroup S.surface.orientation (markedPoints P)) (g : PreservingDiffeo P)
        (hf : PreservesColours d
          (QuotientGroup.mk f : Surface.Mod S.surface.orientation (markedPoints P))),
        (∀ x, g.1.1 x = (f : S.surface.carrier ≃ₜ S.surface.carrier) x) → ∀ n : ℤ,
          e ⟨rep S.surface.orientation (markedPoints P) A c d (QuotientGroup.mk f) hf, _, hf, rfl⟩ =
            QuotientGroup.mk (ρ (RibbonClass.mk g, n)) := by
  obtain ⟨Ψ, -, hΨ⟩ := exists_equiv_end_rep_eq_conj hp hA hP hdp c hd
  obtain ⟨e, he, h⟩ := exists_injective_projGenLinGroup Ψ
    (projectiveImage S.surface.orientation (markedPoints P) A c d (finite_markedPoints P)) (by
      rintro _ ⟨φ, hφ, rfl⟩
      obtain ⟨⟨f, g, hf, hg⟩, hΨ⟩ := hΨ φ hφ
      exact ⟨_, hΨ f g hf hg ρ hρ 0⟩)
  refine ⟨e, he, le_antisymm ?_ ?_, fun f g hf hg n => h _ _ ((hΨ _ hf).2 f g rfl hg ρ hρ n)⟩
  · rintro _ ⟨⟨_, φ, hφ, rfl⟩, rfl⟩
    obtain ⟨⟨f, g, rfl, hg⟩, hΨ⟩ := hΨ φ hφ
    exact ⟨_, (h _ _ (hΨ f g rfl hg ρ hρ 0)).symm⟩
  · rintro _ ⟨⟨⟨g⟩, n⟩, rfl⟩
    obtain ⟨g', ⟨σ, hσ, hg'⟩, hgg'⟩ := exists_isotopic_isCarried g
    have h0 : ∀ i, g'.1.1 (P.interval i 0) = P.interval (σ i) 0 := fun i => hg' i 0 (by norm_num)
    let f : Surface.diffeoGroup S.surface.orientation (markedPoints P) :=
      ⟨g'.1.1.toHomeomorph, ⟨(mem_diffeoGroup g').1.1, (mem_diffeoGroup g').1.2⟩, by
        show g'.1.1 '' range (fun i => P.interval i 0) = range fun i => P.interval i 0
        exact (range_comp _ _).symm.trans ((congrArg range (funext h0)).trans
          (σ.surjective.range_comp fun i => P.interval i 0))⟩
    have hf : PreservesColours d
        (QuotientGroup.mk f : Surface.Mod S.surface.orientation (markedPoints P)) :=
      QuantumRep.preservesColours_mk_of_isTotallyDisconnected
        (finite_markedPoints P).isTotallyDisconnected f (by
          rintro _ ⟨i, rfl⟩
          exact (congrArg d (h0 i)).trans ((hd _).trans ((hσ i).trans (hd i).symm)))
    exact ⟨_, (h ⟨rep S.surface.orientation (markedPoints P) A c d (QuotientGroup.mk f) hf, _, hf,
      rfl⟩ _ ((hΨ _ hf).2 f g' rfl (fun _ => rfl) ρ hρ n)).trans
      (congrArg (fun q => QuotientGroup.mk (ρ (q, n))) (Quot.sound hgg').symm)⟩

include hp hA in
/-- **The image in `PGL(V)` for a surface with coloured boundary circles and points.**  Let `S` be a
connected surface of genus `g` with boundary circles and finitely many marked points `C` in its
interior, at least one circle or point, coloured with colours of the theory `V_p`.  It lies in a
closed surface of genus `g` with one banded point for every marked point, centred at it, and one for
every boundary circle, in the disc which the circle bounds outside `S`, with the same colours.  For
the quantum representation `ρ` on the vector space `V_p` of this closed surface, the image of the
quantum representation of `S` in operator form embeds in `PGL(V_p)`.  The element of a mapping class
goes to the class of the operator of `(F, m)`, for every weight `m`, where `F` extends a
representative of the mapping class by the identity, up to an isotopy that keeps the centres of the
banded points. -/
theorem exists_projectiveImage_of_boundary {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) {g n : ℕ} (hS : Surface.IsOfType S g n 0) {C : Set S}
    (hCf : C.Finite) (hCi : C ⊆ (𝓡∂ 2).interior S)
    (hne : ((𝓡∂ 2).boundary S).Nonempty ∨ C.Nonempty)
    (c : ConnectedComponents ((𝓡∂ 2).boundary S) → ℕ) (hc : ∀ b, c b ∈ theoryColours p) (d : S → ℕ)
    (hd : ∀ x ∈ C, d x ∈ theoryColours p) :
    ∃ (Y : ExtendedSurface) (P : BandedPoints Y) (ι : S → Y.surface.carrier)
      (σ : ConnectedComponents ((𝓡∂ 2).boundary S) ⊕ C ≃ Fin P.count),
      Surface.IsOfType Y.surface.carrier g 0 0 ∧ ContMDiff (𝓡∂ 2) (𝓡 2) ∞ ι ∧ Injective ι ∧
      o.Preserves Y.surface.orientation ι ∧
      (∀ b, P.colour (σ (.inl b)) = c b ∧ ∃ e : ℂ → Y.surface.carrier,
        IsPointDisc (markedPoints P) (P.interval (σ (.inl b)) 0) e ∧
        e '' Metric.sphere 0 1 = ι '' (Subtype.val '' (ConnectedComponents.mk ⁻¹' {b})) ∧
        e '' Metric.closedBall 0 1 ∩ range ι = e '' Metric.sphere 0 1) ∧
      (∀ x, P.colour (σ (.inr x)) = d x ∧ P.interval (σ (.inr x)) 0 = ι x) ∧
      ∀ ρ, IsRibbonQuantumRepresentation p A P ρ →
        ∃ e : projectiveImage o C A c d hCf →* ProjGenLinGroup ℂ (PointStateSpace p A P),
          Injective e ∧ ∀ (φ : Surface.Mod o C) (hφ : PreservesColours d φ),
            ∃ (f : Surface.diffeoGroup o C)
              (F F' : Surface.diffeoGroup Y.surface.orientation (markedPoints P))
              (g : PreservingDiffeo P), φ = QuotientGroup.mk f ∧
              (∀ x, (F : Y.surface.carrier ≃ₜ Y.surface.carrier) (ι x) = ι ((f : S ≃ₜ S) x)) ∧
              (∀ y ∉ range ι, (F : Y.surface.carrier ≃ₜ Y.surface.carrier) y = y) ∧
              (QuotientGroup.mk F : Surface.Mod Y.surface.orientation (markedPoints P)) =
                QuotientGroup.mk F' ∧
              (∀ x, g.1.1 x = (F' : Y.surface.carrier ≃ₜ Y.surface.carrier) x) ∧
              ∀ m : ℤ, e ⟨rep o C A c d φ hφ, φ, hφ, rfl⟩ =
                QuotientGroup.mk (ρ (RibbonClass.mk g, m)) := by
  obtain ⟨Y, P, ι, σ, Ψ, hY, hι, hιi, hιo, hb, hx, -, hΨ⟩ :=
    exists_equiv_end_rep_eq_conj_of_boundary hp hA o hS hCf hCi hne c hc d hd
  refine ⟨Y, P, ι, σ, hY, hι, hιi, hιo, fun b => ⟨(hb b).1, (hb b).2.2⟩, hx, fun ρ hρ => ?_⟩
  obtain ⟨e, he, h⟩ := exists_injective_projGenLinGroup Ψ
    (projectiveImage o C A c d hCf) (by
      rintro _ ⟨φ, hφ, rfl⟩
      obtain ⟨-, -, -, g, -, -, -, -, -, hg⟩ := hΨ φ hφ
      exact ⟨_, hg ρ hρ 0⟩)
  refine ⟨e, he, fun φ hφ => ?_⟩
  obtain ⟨f, F, F', g, hf, hF, hFι, hFF', hg, hgρ⟩ := hΨ φ hφ
  exact ⟨f, F, F', g, hf, hF, hFι, hFF', hg, fun m => h _ _ (hgρ ρ hρ m)⟩

end FurtherNotions.PointAction
