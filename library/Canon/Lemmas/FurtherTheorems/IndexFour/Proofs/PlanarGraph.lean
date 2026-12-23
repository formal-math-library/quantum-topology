/-
The principal graph of a subfactor and of its planar algebra.
-/
import Canon.Lemmas.SharedLemmasB.JonesProjections
import Canon.Lemmas.SharedLemmasB.LatticePrincipalGraph
import Canon.Subfactor.SmallIndex.Proofs.Foundations.GraphTransport

/-!
# The principal graph of a subfactor and of its planar algebra

A subfactor planar algebra whose presentation is isomorphic to the planar algebra of a Jones tower
of an inclusion has the principal graph of the inclusion.

## Main results

* `FurtherTheorems.IndexFour.isPrincipalGraph_iff_isomorphic_operations`.
-/

namespace FurtherTheorems.IndexFour

open SharedLemmasB.LatticePrincipalGraph PlanarAlgebraB PlanarEmbedding ShadedPlanar Subfactor

universe u v

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
  {O : Operations P} {δ δ' : ℝ}
  {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}
  {incl : ∀ k, relativeCommutant (T 0) (T k) →ₐ[ℂ] relativeCommutant (T 0) (T (k + 1))}
  {Ψ : Presentation ℂ (fun k => relativeCommutant (T 0) (T k))
    (fun k => relativeCommutant (T 0) (T k)) incl}

/-- **The principal graph of a subfactor is that of its planar algebra.** -/
theorem isPrincipalGraph_iff_isomorphic_operations (h : IsSubfactor O δ')
    (hΨ : IsTowerPlanarAlgebra N M δ T e tr Ψ)
    (θ : ∀ k, (subfactorCalculus h).EndBox k ≃⋆ₐ[ℂ] relativeCommutant (T 0) (T k))
    (hθ : (subfactorCalculus h).presentation.IsPlanarHom Ψ fun k => (θ k).toAlgEquiv.toLinearMap)
    {V : Type*} (Γ : PointedGraph V) :
    VonNeumannAlgebra.IsPrincipalGraph N M Γ ↔
      PointedGraph.Isomorphic ⟨(Operations.principalGraph h).1.adj,
        (Operations.principalGraph h).1.adj_comm, (Operations.principalGraph h).2⟩ Γ := by
  have hJ := hΨ.1.1
  set L := (Tower.isTrace_lattice hJ hΨ.1.2.1).toLambdaLattice
  let φ : ∀ k, P (false, k) →ₗ[ℂ] Tower.relativeCommutantUnion T := fun k =>
    { toFun := fun x => ⟨θ k (boxEquiv h k x),
        Tower.relativeCommutant_le_iSup hJ.isAlgebraic 0 k (θ k _).2⟩
      map_add' := fun x y => Subtype.ext (by rw [map_add, map_add]; rfl)
      map_smul' := fun c x => Subtype.ext (by rw [map_smul, map_smul]; rfl) }
  have hincl : ∀ k (y : (subfactorCalculus h).EndBox k),
      (θ (k + 1) ((subfactorCalculus h).stringHom k y) : B) = θ k y := by
    intro k y
    have h1 := hθ.2 (k + 1) (TangleB.box y).addStrand
    rw [Presentation.map_addStrand, TangleB.relabel_addStrand, TangleB.relabel_box,
      Presentation.map_addStrand, (hΨ.2.2.1 k _).1, SubfactorCalculus.presentation_of,
      SubfactorCalculus.valHom_box] at h1
    exact (congrArg Subtype.val h1).trans (hΨ.2.2.1 k _).2.1
  have hφ : IsRealization O L φ := by
    refine ⟨fun k x y hxy => ?_, fun k y => ⟨fun hy => ?_, ?_⟩, fun k x y => Subtype.ext ?_,
      fun k x => Subtype.ext ?_, fun k x => Subtype.ext ?_, fun m => Subtype.ext ?_⟩
    · exact (boxEquiv h k).injective ((θ k).injective
        (Subtype.ext (congrArg (fun z : Tower.relativeCommutantUnion T => (z : B)) hxy)))
    · refine ⟨(boxEquiv h k).symm ((θ k).symm ⟨y, hy⟩), Subtype.ext ?_⟩
      show (θ k (boxEquiv h k _) : B) = y
      rw [LinearEquiv.apply_symm_apply, StarAlgEquiv.apply_symm_apply]
    · rintro ⟨x, rfl⟩
      exact (θ k (boxEquiv h k x)).2
    · show (θ k (boxEquiv h k _) : B) = _
      rw [boxEquiv_mul, map_mul]
      rfl
    · show (θ k (boxEquiv h k _) : B) = _
      rw [boxEquiv_star, map_star]
      rfl
    · show (θ (k + 1) (boxEquiv h (k + 1) _) : B) = _
      rw [show boxEquiv h (k + 1) (O.incl x) = (subfactorCalculus h).stringHom k (boxEquiv h k x)
        from SubfactorCalculus.EndBox.ext (towerSingle_incl h x), hincl]
      rfl
    · have hδ : (δ : ℂ) ≠ 0 := by exact_mod_cast hΨ.1.2.2.1.ne'
      refine smul_right_injective B hδ ?_
      refine (SharedLemmasB.JonesProjections.map_jonesProjection h hJ hΨ hθ m).trans ?_
      rw [← SharedLemmasB.JonesProjections.tower_jonesE hJ hΨ (k := m + 2) (by omega) (by omega),
        hΨ.2.2.2.1 (m + 2) (m + 1) (by omega) (by omega)]
      rfl
  have h1 : PointedGraph.Isomorphic ⟨(Operations.principalGraph h).1.adj,
      (Operations.principalGraph h).1.adj_comm, (Operations.principalGraph h).2⟩
      L.principalGraph := hφ.exists_equiv_principalVertex h
  have h2 : L.principalGraph.Isomorphic (principalGraphOfTower hJ) :=
    SmallIndexSubfactors.projectionGraph_isomorphic (Tower.relativeCommutantUnion T).subtype
      Subtype.val_injective (A := fun k => L.alg 0 k) (fun k => SetLike.ext fun c =>
        ⟨fun hc => by
          obtain ⟨x, hx, rfl⟩ := StarSubalgebra.mem_map.1 hc
          exact hx, fun hc => StarSubalgebra.mem_map.2
            ⟨⟨c, Tower.relativeCommutant_le_iSup hJ.isAlgebraic 0 k hc⟩, hc, rfl⟩⟩)
      (fun k => rfl) (SmallIndexSubfactors.monotone_relativeCommutant_add hJ 0)
      L.isMinimalProjection_one (isMinimalProjection_one_of_isJonesTower hJ)
  have h3 := isomorphic_trans h1 h2
  rw [SmallIndexSubfactors.isPrincipalGraph_iff_isomorphic_tower hJ]
  exact ⟨fun g => isomorphic_trans h3 (isomorphic_symm g),
    fun g => isomorphic_trans (isomorphic_symm g) h3⟩

end FurtherTheorems.IndexFour
