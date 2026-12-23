import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Differences.Proofs.MatchingTrans
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Invariance.Proofs.BendStep

/-!
# Matched stages

Two stages on one manifold are matched for a flavour and a `Spin^c` structure when their placed
diagrams have matched systems of orientations in both orders and isomorphic homology modulo two.
The generators of one structure are joined by classes of discs, so matchings compose through any
stage at a side, with or without generators (Ozsváth and Szabó, *Holomorphic disks and topological
invariants for closed three-manifolds*, Theorem 7.1).

## Main definitions

* `FloerTheory.stagePlaced A s`: the diagram of a stage, placed, with the generators of a structure.
* `FloerTheory.StageMatched f s A B`: the relation.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.nonempty_cls_of_mem_spinSet`: the generators of one
  structure are joined.
* `FurtherProofs.DInvariant.FloerTheory.StageMatched.trans`: composition through a stage at a side.
  -/

open Set Function Canon HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.MOV FloerAnalysis.Degeneration

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory

open FurtherProofs.DInvariant

open FloerAnalysis.FlavourLevels FloerAnalysis.SymFamily

open _root_.FloerAnalysis.AnalyticBridge (pointed)

/-- Classes of discs between all generators of a set follow a pointed diffeomorphism. -/
theorem nonempty_cls_of_isPointedDiffeomorphism {D D' : PointedDiagram}
    {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface} (he : D.IsPointedDiffeomorphism D' e)
    {S : Set D.Generator} {S' : Set D'.Generator} (himg : IsImageSet e S S')
    (h : ∀ x ∈ S, ∀ y ∈ S, Nonempty (Cls D.lower D.upper x y)) {x y : D'.Generator}
    (hx : x ∈ S') (hy : y ∈ S') : Nonempty (Cls D'.lower D'.upper x y) := by
  obtain ⟨g', k', d', hd1', hd0', T, hT, lo', up', w', hls', hus', hld', hud', htr', hwi',
    hwn', hlc', huc'⟩ := D'
  obtain ⟨-, hl, hu, -⟩ := he
  have hd : d' = D.d := by
    have hi : Injective fun i => range (e ∘ D.lower i) := fun i i' hii' =>
      Transport.injective_range_of_disjoint D.lower_disjoint
        ((show Injective (⇑e) from e.injective).image_injective (by
          simpa only [range_comp] using hii'))
    obtain ⟨τ, -⟩ := Transport.exists_equiv_of_range_eq hi
      (Transport.injective_range_of_disjoint hld') hl
    exact Fin.equiv_iff_eq.1 ⟨τ⟩
  subst hd
  obtain ⟨π, hπ⟩ := Transport.exists_perm_of_range_eq e.injective D.lower_disjoint hld' hl
  obtain ⟨ρ, hρ⟩ := Transport.exists_perm_of_range_eq e.injective D.upper_disjoint hud' hu
  have hto : ∀ (c : Fin D.d → Circle → D.Surface) (c' : Fin D.d → Circle → T)
      (σ : Equiv.Perm (Fin D.d)), (∀ k, (range ∘ c') k = e '' (range ∘ c) (σ k)) →
      MapsTo (symmetricHomeomorph (d := D.d) e) (torus (range ∘ c)) (torus (range ∘ c')) ∧
      MapsTo (symmetricHomeomorph (d := D.d) e).symm (torus (range ∘ c'))
        (torus (range ∘ c)) := by
    intro c c' σ hσ
    constructor
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨fun k => e (p (σ k)), fun k => hσ k ▸ mem_image_of_mem e (hp (σ k)), ?_⟩
      refine Eq.trans ?_ (symmetricMap_mk e p).symm
      exact ((SymmetricProductSpace.mk_eq_mk_iff (fun k => e (p k))
        fun k => e (p (σ k))).2 ⟨σ, rfl⟩).symm
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨fun k => e.symm (p (σ.symm k)), fun k => ?_, ?_⟩
      · obtain ⟨q, hq, hqp⟩ := σ.apply_symm_apply k ▸ hσ (σ.symm k) ▸ hp (σ.symm k)
        simpa [← hqp] using hq
      · refine Eq.trans ?_ (symmetricMap_mk e.symm p).symm
        exact ((SymmetricProductSpace.mk_eq_mk_iff (fun k => e.symm (p k))
          fun k => e.symm (p (σ.symm k))).2 ⟨σ.symm, rfl⟩).symm
  obtain ⟨ha, ha'⟩ := hto D.lower lo' π hπ
  obtain ⟨hb, hb'⟩ := hto D.upper up' ρ hρ
  let back : ↥(torus (range ∘ lo') ∩ torus (range ∘ up')) → D.Generator := fun z =>
    ⟨(symmetricHomeomorph e).symm z.1, ha' z.2.1, hb' z.2.2⟩
  have hback : ∀ z ∈ S', back z ∈ S := fun z hz => by
    obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective (back z).1
    refine (himg rfl (back z) z p hp.symm ?_).2 hz
    have := congrArg (symmetricHomeomorph (d := D.d) e) hp
    rw [(symmetricHomeomorph e).apply_symm_apply] at this
    exact this.symm.trans (symmetricMap_mk e p)
  obtain ⟨φ⟩ := h _ (hback x hx) _ (hback y hy)
  exact ⟨PlaneModel.whitneyClassEquiv (symmetricHomeomorph e) ha hb ha' hb'
    ((symmetricHomeomorph e).apply_symm_apply x.1) ((symmetricHomeomorph e).apply_symm_apply y.1)
    φ⟩

variable {M : Canon.ClosedOrientedManifold 3} {f : Flavour}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier} {A B C : Stage M}

/-- The diagram of a stage, placed, with the generators of a structure. -/
@[reducible] def stagePlaced (A : Stage M) (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier) :
    PlacedSet M.carrier :=
  ⟨A.diagram, closure A.side, A.sideᶜ, A.map, A.spinSet s⟩

/-- The surface of a stage is all of the level between its closed sides. -/
theorem range_map (A : Stage M) : range A.map = closure A.side ∩ A.sideᶜ := by
  rw [A.placed.range_eq, A.isOpen_side.frontier_eq]
  rfl

/-- **The generators of one structure of a stage at a side are joined.** -/
theorem nonempty_cls_of_mem_spinSet [ConnectedSpace M.carrier] (hA : IsSide A.side)
    {x y : A.diagram.Generator} (hx : x ∈ A.spinSet s) (hy : y ∈ A.spinSet s) :
    Nonempty (Cls A.diagram.lower A.diagram.upper x y) := by
  obtain ⟨X, hX⟩ := exists_isDiagramOverStage A hA
  have hd : 0 < X.genus + 1 - 1 := by have := hX.genus_pos; omega
  obtain ⟨φ, hφ, he⟩ := hX.exists_pointedDiffeomorphism hA hd
  have himg := hX.isImageSet_spinSet (s := s) hd (e := φ.symm) fun a =>
    (he (φ.symm a)).symm.trans (congrArg A.map (φ.apply_symm_apply a))
  refine nonempty_cls_of_isPointedDiffeomorphism hφ
    (S := (X.spinGenerators s : Set (pointed X hd).Generator)) (fun h x' y' q hx' hy' => ?_)
    (fun u hu v hv => SpinClass.joined_of_mem_spinGenerators X hu hv) hx hy
  refine (himg h.symm y' x' (fun i => φ (q (Fin.cast h i))) hy' (hx'.trans ?_)).symm
  exact congrArg SymmetricProductSpace.mk (funext fun i => (φ.symm_apply_apply _).symm)

/-- Two stages are matched: systems of orientations in both orders, and homology modulo two. -/
def StageMatched (f : Flavour) (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier)
    (A B : Stage M) : Prop :=
  SignedMatched f (stagePlaced A s) (stagePlaced B s) ∧
    SignedMatched f (stagePlaced B s) (stagePlaced A s) ∧
    AreLevelEquivalentOn f A.diagram (A.spinSet s) B.diagram (B.spinSet s)

/-- Matched stages are matched in the other order. -/
theorem StageMatched.symm (h : StageMatched f s A B) : StageMatched f s B A :=
  ⟨h.2.1, h.1, h.2.2.symm (isCountRelation_levelIso f)⟩

/-- The systems of a stage at a side have every difference. -/
theorem exists_hasTamedDifference_stagePlaced [ConnectedSpace M.carrier] (hA : IsSide A.side)
    (õ : TamedOrientations A.diagram) (δ : C(M.carrier, Circle) →* ℤˣ) :
    ∃ õ', HasTamedDifference (stagePlaced A s) õ õ' δ :=
  Differences.exists_hasTamedDifference (_root_.Manifold.Orientation.ofOther M.orientation)
    (P := stagePlaced A s) A.k_eq_one A.placed.isEmbedding (range_map A)
    (A.isComplexHeegaardDiagram hA).isPointed õ δ

/-- **Matchings compose through a stage at a side.** -/
theorem StageMatched.trans [ConnectedSpace M.carrier] (hA : IsSide A.side) (hC : IsSide C.side)
    (h : StageMatched f s A B) (h' : StageMatched f s B C) : StageMatched f s A C := by
  have hk : 0 < B.diagram.k := B.k_eq_one ▸ one_pos
  have compose : ∀ {P R : Stage M}, IsSide P.side → IsSide R.side →
      SignedMatched f (stagePlaced P s) (stagePlaced B s) →
      SignedMatched f (stagePlaced B s) (stagePlaced R s) →
      SignedMatched f (stagePlaced R s) (stagePlaced B s) →
        SignedMatched f (stagePlaced P s) (stagePlaced R s) := fun {P R} hP hR h₁ h₂ h₃ =>
    Differences.signedMatched_trans_of_back
      (_root_.Manifold.Orientation.ofOther M.orientation) P.k_eq_one P.placed.isEmbedding
      (range_map P) (P.isComplexHeegaardDiagram hP).isPointed
      (fun _ hx _ hy => nonempty_cls_of_mem_spinSet hP hx hy)
      (exists_hasTamedDifference_stagePlaced hR) hk h₁ h₂ h₃
  exact ⟨compose hA hC h.1 h'.1 h'.2.1, compose hC hA h'.2.1 h.2.1 h.1,
    h.2.2.trans (isCountRelation_levelIso f) hk h'.2.2⟩

end FurtherProofs.DInvariant.FloerTheory

end
