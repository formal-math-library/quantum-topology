import Canon.Lemmas.LanglandsTheory.ChartDetect.SmoothSectionCover
import Canon.Lemmas.LanglandsTheory.Grassmannian.BaseChange

/-!
# Trivialisations of the first bundle exist smooth locally

A chain with roots over the identity operation of a Hecke colour with one cluster gets a
trivialisation of its first bundle after a smooth covering of the algebra, so it becomes there a
point of the Beilinson–Drinfeld Grassmannian with roots.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Lemma 1.3.7 and Section 3.1.

## Main results

* `LanglandsTheory.exists_grassmannianPoint_after_smooth_cover`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  LanglandsStatement.FactorisationOperation DerivedGeometry

namespace LanglandsTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {n : ℕ}

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- Over the identity operation no input precedes another. -/
theorem not_precedes_of_eq {ρ : FactorisationOperation.{u + 1}} {c : FactorisationColour.{u + 1}}
    (h : ρ = identity c) (a b : Fin ρ.src.index.card) : ¬ Precedes ρ a b := by
  subst h
  exact not_precedes_identity _ a b

/-- **A chain over the identity operation is trivialised on a smooth covering.** -/
theorem exists_grassmannianPoint_after_smooth_cover (hH : HopfAlgebra.IsReductive k H)
    (A : RootedChainPoint.{u, u + 1} k H X)
    (hA : A.chain.operation = identity (FactorisationColour.whole n true)) :
    ∃ (W : CommAlgCat.{u} k) (ι : A.chain.algebra ⟶ W), ι.hom.toRingHom.Smooth ∧
      Function.Surjective (PrimeSpectrum.comap ι.hom.toRingHom) ∧
      ∃ (G : (grassmannianGerbe k H X n).obj) (m : A ⟶ G.obj.point),
        (RootedChainPoint.Hom.chain m).operation = eqToHom (hA.trans G.obj.operation_eq.symm) ∧
          ∃ e : G.obj.point.chain.algebra = W,
            (RootedChainPoint.Hom.chain m).map ≫ eqToHom e = ι := by
  let N₀ := (ChainPoint.startNode (ρ := A.chain.operation) (hA ▸ rfl)).around Set.univ
  obtain ⟨W, ι, hι, hW, hsec⟩ := exists_section_after_smooth_cover (A.chain.discOn Set.univ)
    (Finset.eq_empty_of_forall_notMem fun p hp => by
      obtain ⟨_, hi, -⟩ := (ChainNode.mem_pointsAt _).1 hp
      exact hi.elim)
    (A.chain.torsor N₀)
  obtain ⟨P, m, hρ, hR, h₁, h₂⟩ := Grassmannian.exists_push_of_not_isSplit
    (LanglandsSpectral.invertible_runDet_chainPoint hH)
    (fun {_ _} f {_ _} h => exists_runPushMap hH f h) A
    (ρ := identity (FactorisationColour.whole n true)) (Grassmannian.not_isSplit_identity rfl)
    (eqToHom hA) ι
  subst hR
  rw [eqToHom_refl, Category.comp_id] at h₂
  subst h₂
  have hm : (RootedChainPoint.Hom.chain m).operation = eqToHom (hA.trans hρ.symm) := by
    rw [← cancel_mono (eqToHom hρ), h₁, eqToHom_trans]
  let t := ChainPoint.pushTorsor (RootedChainPoint.Hom.chain m) (L := Set.univ) (L' := Set.univ)
    (n := ChainPoint.startNode (hA ▸ rfl)) (n' := ChainPoint.startNode (hρ ▸ rfl))
    (start_le_lift (hA ▸ rfl) (hρ ▸ rfl)
      (fun a b => not_precedes_of_eq hA a b) (RootedChainPoint.Hom.chain m).operation)
  obtain ⟨s, hs⟩ := hsec (P.chain.discOn Set.univ)
    (ChainPoint.pushDiscHom (RootedChainPoint.Hom.chain m) (L := Set.univ) (L' := Set.univ)
      (Set.subset_univ _))
    (Finset.eq_empty_of_forall_notMem fun p hp => by
      obtain ⟨_, hi, -⟩ := (ChainNode.mem_pointsAt _).1 hp
      exact hi.elim) (𝟙 _) (Category.comp_id _)
  let G : RootedGrassmannianPoint k H X n :=
    { point := P
      operation_eq := hρ
      frame := t.isPullback.lift s (𝟙 _) (hs.trans (Category.id_comp _).symm)
      frame_proj := t.isPullback.lift_snd _ _ _ }
  exact ⟨_, _, hι, hW, ⟨G, Grassmannian.hasBaseChanges_point hH G⟩, m, hm, rfl,
    Category.comp_id _⟩

end LanglandsTheory

end
