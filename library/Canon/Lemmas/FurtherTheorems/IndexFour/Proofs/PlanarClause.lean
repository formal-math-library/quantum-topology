import Canon.Lemmas.JonesPlanar.TowerFacts
import Canon.Lemmas.FurtherTheorems.IndexFour.Invariants
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.PlanarGraph
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.PlanarInvariants
import Canon.PlanarAlgebra.SubfactorPlanarAlgebra.Proofs

/-!
# Counting subfactor planar algebras of index four

A pointed graph that is the principal graph of exactly `c` standard invariants of index four is the
principal graph of exactly `c` subfactor planar algebras with loop parameter two: subfactor planar
algebras and extremal inclusions determine each other up to isomorphism of planar star-algebras and
of standard invariants.

## Main definitions

* `FurtherTheorems.IndexFour.IsPlanarAlgebraOf`: a planar algebra is that of an inclusion.

## Main results

* `FurtherTheorems.IndexFour.HasInvariants.exists_operations`: the count of planar algebras.
-/

namespace FurtherTheorems.IndexFour

open PlanarAlgebraB PlanarEmbedding PointedGraph ShadedPlanar Subfactor
open VonNeumannAlgebra (IsPrincipalGraph jonesIndex)

universe v w

variable {R S : Colour → Type*} [∀ c, AddCommGroup (R c)] [∀ c, Module ℂ (R c)]
  [∀ c, AddCommGroup (S c)] [∀ c, Module ℂ (S c)] {O : Operations R} {O' : Operations S} {δ : ℝ}
  {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N M : VonNeumannAlgebra H} {P Q : VonNeumannAlgebra K}

/-- A subfactor planar algebra is the planar algebra of the inclusion `N ⊆ M`: its presentation is
isomorphic to the planar algebra of a Jones tower of the inclusion. -/
def IsPlanarAlgebraOf (h : IsSubfactor O δ) (N M : VonNeumannAlgebra H) : Prop :=
  ∃ (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B) (_ : StarModule ℂ B)
    (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ)
    (incl : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1)))
    (Ψ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
      (fun k => relativeCommutant (T 0) (T k)) incl),
    IsTowerPlanarAlgebra N M δ T e tr Ψ ∧ ArePlanarIsomorphic (subfactorCalculus h).presentation Ψ

/-- An inclusion and its planar algebra have the same principal graphs. -/
theorem IsPlanarAlgebraOf.isPrincipalGraph_iff {h : IsSubfactor O δ}
    (hN : IsPlanarAlgebraOf h N M) {V : Type*} (Γ : PointedGraph V) :
    IsPrincipalGraph N M Γ ↔
      PointedGraph.Isomorphic ⟨(Operations.principalGraph h).1.adj,
        (Operations.principalGraph h).1.adj_comm, (Operations.principalGraph h).2⟩ Γ := by
  obtain ⟨B, _, _, _, _, T, e, tr, incl, Ψ, hΨ, θ, hθ⟩ := hN
  exact isPrincipalGraph_iff_isomorphic_operations h hΨ θ hθ Γ

/-- Inclusions have isomorphic standard invariants exactly when their planar algebras are
isomorphic. -/
theorem IsPlanarAlgebraOf.haveIsomorphicStandardInvariants_iff {h : IsSubfactor O δ}
    {h' : IsSubfactor O' δ} (hN : IsPlanarAlgebraOf h N M) (hP : IsPlanarAlgebraOf h' P Q) :
    HaveIsomorphicStandardInvariants N M P Q ↔
      ∃ F, IsStarHom O O' F ∧ ∀ c, Function.Bijective (F c) := by
  obtain ⟨B, _, _, _, _, T, e, tr, incl, Ψ, hΨ, hN⟩ := hN
  obtain ⟨B', _, _, _, _, T', e', tr', incl', Ψ', hΨ', hP⟩ := hP
  rw [PlanarIso.exists_isStarHom_iff h h',
    FurtherTheorems.IndexFour.haveIsomorphicStandardInvariants_iff hΨ hΨ']
  exact ⟨fun g => (hN.trans g).trans (hP.symm (presentation_box _)),
    fun g => ((hN.symm (presentation_box _)).trans g).trans hP⟩

/-- Every extremal inclusion has a planar algebra. -/
theorem exists_isPlanarAlgebraOf (hext : IsExtremal N M) (hδ : 0 < δ)
    (hindex : jonesIndex N M = ENNReal.ofReal (δ ^ 2)) :
    ∃ (R : Colour → Type) (_ : ∀ c, AddCommGroup (R c)) (_ : ∀ c, Module ℂ (R c))
      (O : Operations R) (h : IsSubfactor O δ), IsPlanarAlgebraOf h N M := by
  obtain ⟨B, _, _, _, _, T, e, tr, hJ⟩ :=
    exists_isJonesTower_of_jonesIndex_ne_top hext.1 hext.2.1 hext.2.2.1 hext.2.2.2.1
  obtain ⟨incl, Ψ, hΨ, -⟩ := exists_isTowerPlanarAlgebra_of_isExtremal hext hδ hindex hJ
  obtain ⟨R, _, _, O, h, hO⟩ := FurtherTheorems.IndexFour.exists_operations Ψ hΨ.2.1 hδ
    (hΨ.loopParameter_eq hJ false)
  exact ⟨R, _, _, O, h, B, _, _, _, _, T, e, tr, incl, Ψ, hΨ,
    hO.symm fun k x => (hΨ.2.2.1 k x).1⟩

/-- Every subfactor planar algebra is the planar algebra of an extremal inclusion. -/
theorem exists_isExtremal (h : IsSubfactor O δ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), IsExtremal N M ∧ jonesIndex N M = ENNReal.ofReal (δ ^ 2) ∧
        IsPlanarAlgebraOf h N M := by
  obtain ⟨H, _, _, _, N, M, B, _, _, _, _, T, e, tr, incl, Ψ, Ω, hext, hindex, -, -, -, -, -, hΨ,
    hΩ⟩ := exists_extremal_subfactor_of_isSubfactorPlanarAlgebra_proved
      (subfactorCalculus h).presentation (subfactorCalculus h).presentation_isSubfactorPlanarAlgebra
      δ h.pos_delta (subfactorCalculus h).presentation_loopParameter
  exact ⟨H, _, _, _, N, M, hext, hindex, B, _, _, _, _, T, e, tr, incl, Ψ, hΨ,
    fun k => (Ω k).symm, hΩ⟩

/-- **The count of planar algebras.** A pointed graph that is the principal graph of exactly `c`
standard invariants of index four is the principal graph of exactly `c` subfactor planar algebras
with loop parameter two. -/
theorem HasInvariants.exists_operations {V : Type} {Γ : PointedGraph V} {c : ℕ}
    (h : HasInvariants.{0, v} Γ c) :
    ∃ (P : Fin c → Colour → Type) (_ : ∀ i k, AddCommGroup (P i k)) (_ : ∀ i k, Module ℂ (P i k))
      (O : ∀ i, Operations (P i)) (hO : ∀ i, IsSubfactor (O i) 2),
      (∀ i, PointedGraph.Isomorphic ⟨(Operations.principalGraph (hO i)).1.adj,
        (Operations.principalGraph (hO i)).1.adj_comm, (Operations.principalGraph (hO i)).2⟩ Γ) ∧
      (∀ i j, (∃ F, IsStarHom (O i) (O j) F ∧ ∀ k, Function.Bijective (F k)) → i = j) ∧
      ∀ (Q : Colour → Type v) [∀ k, AddCommGroup (Q k)] [∀ k, Module ℂ (Q k)]
        (O' : Operations Q) (h' : IsSubfactor O' 2),
        PointedGraph.UnderlyingIsomorphic ⟨(Operations.principalGraph h').1.adj,
          (Operations.principalGraph h').1.adj_comm, (Operations.principalGraph h').2⟩ Γ →
        PointedGraph.Isomorphic ⟨(Operations.principalGraph h').1.adj,
          (Operations.principalGraph h').1.adj_comm, (Operations.principalGraph h').2⟩ Γ ∧
          ∃ i F, IsStarHom O' (O i) F ∧ ∀ k, Function.Bijective (F k) := by
  obtain ⟨H, _, _, _, N, M, hN, hinj, huniq⟩ := h
  have h4 : (4 : ENNReal) = ENNReal.ofReal (2 ^ 2) := by norm_num
  choose P _ _ O hO hP using fun i =>
    exists_isPlanarAlgebraOf (hN i).1 two_pos ((hN i).2.2.1.trans h4)
  refine ⟨P, _, _, O, hO, fun i => (hP i).isPrincipalGraph_iff Γ |>.1 (hN i).2.2.2,
    fun i j hij => hinj i j (((hP i).haveIsomorphicStandardInvariants_iff (hP j)).2 hij),
    fun Q _ _ O' h' hΓ => ?_⟩
  obtain ⟨K, _, _, _, P', Q', hext, hindex, hQ⟩ := exists_isExtremal h'
  obtain ⟨hiso, i, hi⟩ := huniq K P' Q' _ _ hext (hindex.trans h4.symm)
    ((hQ.isPrincipalGraph_iff _).2 ⟨Equiv.refl _, rfl, fun _ _ => rfl⟩) hΓ
  exact ⟨hiso, i, (hQ.haveIsomorphicStandardInvariants_iff (hP i)).1 hi⟩

end FurtherTheorems.IndexFour
