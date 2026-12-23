/-
The exact triangle of the total homology of a glued bordism.
-/
import Canon.Bordism.Ends
import Canon.Bordism.Gluing
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.FurtherTheory.OddTheory.TotalHomology
import Canon.Lemmas.FurtherTheory.OddTheory.Triangle
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.SingularHomology.PointClass
import Canon.Lemmas.SingularHomology.TwoPieces
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Total homology of glued bordisms

A space that is the union of two closed pieces with collared seam has an exact triangle: the total
homology groups of the seam, of the two pieces and of the space.

## Main results

* `FurtherTheory.OddTheory.isExactTriangle_of_isGluing`: the exact triangle of a gluing of bordisms.
* `FurtherTheory.OddTheory.bijective_totalMap_sum`: the total homology of a disjoint union.
-/

open AlgebraicTopology BordismB CategoryTheory Function Set Topology
open scoped Manifold

noncomputable section

namespace FurtherTheory.OddTheory

section Pieces

variable {X X₁ X₂ P : Type} [TopologicalSpace X] [TopologicalSpace X₁] [TopologicalSpace X₂]
  [TopologicalSpace P] {e₁ : C(X₁, X)} {e₂ : C(X₂, X)} {s₁ : C(P, X₁)} {s₂ : C(P, X₂)}

/-- Two pieces that cover a space generate its homology in degree zero. -/
theorem exists_homologyMap_zero_add_eq (R : Type) [CommRing R]
    (hcov : range e₁ ∪ range e₂ = univ) (y : (singularChainComplexB R X).homology 0) :
    ∃ u v, (HomologicalComplex.homologyMap (singularChainMap R e₁) 0).hom u +
      (HomologicalComplex.homologyMap (singularChainMap R e₂) 0).hom v = y := by
  let f₁ := (HomologicalComplex.homologyMap (singularChainMap R e₁) 0).hom
  let f₂ := (HomologicalComplex.homologyMap (singularChainMap R e₂) 0).hom
  have h : (LinearMap.range f₁ ⊔ LinearMap.range f₂).mkQ = 0 :=
    linearMap_ext_pointClass R fun x => (Submodule.Quotient.mk_eq_zero _).2 <| by
      rcases hcov.symm.subset (mem_univ x) with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact Submodule.mem_sup_left ⟨_, homologyMap_pointClass R e₁ a⟩
      · exact Submodule.mem_sup_right ⟨_, homologyMap_pointClass R e₂ b⟩
  obtain ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, huv⟩ := Submodule.mem_sup.1
    ((Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun h y))
  exact ⟨u, v, huv⟩

/-- An element of a finitely generated group without torsion is detected by a homomorphism to the
complex numbers. -/
theorem exists_hom_ne_zero {G : Type*} [AddCommGroup G] [Module.Finite ℤ G]
    [Module.IsTorsionFree ℤ G] {z : G} (hz : z ≠ 0) : ∃ ψ : G →+ ℂ, ψ z ≠ 0 := by
  let b := Module.Free.chooseBasis ℤ G
  obtain ⟨i, hi⟩ : ∃ i, b.repr z i ≠ 0 := by
    by_contra! h
    exact hz (b.repr.map_eq_zero_iff.1 (Finsupp.ext h))
  exact ⟨(Int.castAddHom ℂ).comp (b.coord i).toAddMonoidHom, by simpa using hi⟩

/-- **The exact triangle of two collared pieces**: a space is the union of two closed pieces that
meet in a seam, which has no torsion in its homology and no homology in degree three. -/
theorem isExactTriangle_of_pieces (he₁ : IsClosedEmbedding e₁) (he₂ : IsClosedEmbedding e₂)
    (hcov : range e₁ ∪ range e₂ = univ) (hs₁ : IsEmbedding s₁)
    (hseam : ∀ p, e₁ (s₁ p) = e₂ (s₂ p))
    (hmeet : ∀ x y, e₁ x = e₂ y → ∃ p, s₁ p = x ∧ s₂ p = y) {Q₁ : Set X₁} {Q₂ : Set X₂}
    (hQ₁ : IsOpen Q₁) (hQ₂ : IsOpen Q₂) (hsQ₁ : range s₁ ⊆ Q₁) (hsQ₂ : range s₂ ⊆ Q₂)
    (hd₁ : Q₁.DeformsInto (range s₁)) (hd₂ : Q₂.DeformsInto (range s₂))
    (hP : ∀ n, Module.IsTorsionFree ℤ (HomologyGroup n P))
    (hfin : ∀ n, Module.Finite ℤ (HomologyGroup n P)) (h3 : Subsingleton (HomologyGroup 3 P)) :
    IsExactTriangle (totalMap s₁) (totalMap s₂) (totalMap e₁) (totalMap e₂) := by
  obtain ⟨hagree, hδ⟩ := SingularHomology.mayerVietoris_of_pieces (ModuleCat.of ℤ (ULift.{0} ℤ))
    he₁ he₂ hcov hs₁ hseam hmeet hQ₁ hQ₂ hsQ₁ hsQ₂ hd₁ hd₂
  refine ⟨fun u v => ⟨fun h => ?_, ?_⟩, fun h y => ?_, fun z hz h1 h2 => ?_⟩
  · choose z hz hz' using fun n : Fin 4 => (hagree n (u n) (v n)).1 (congrFun h n)
    exact ⟨z, funext hz, funext hz'⟩
  · rintro ⟨z, rfl, rfl⟩
    exact funext fun n => (hagree n _ _).2 ⟨z n, rfl, rfl⟩
  · have h' : ∀ (n : Fin 4) (z : HomologyGroup n P), homologyHom n s₁ z = 0 →
        homologyHom n s₂ z = 0 → z = 0 := fun n z h1 h2 => by
      have h0 : ∀ {Y : Type} [TopologicalSpace Y] (s : C(P, Y)), homologyHom n s z = 0 →
          totalMap s (Pi.single n z) = 0 := fun s hs => funext fun m => by
        have h3 := Pi.apply_single (fun m : Fin 4 => homologyHom m s) (fun _ => map_zero _) n z m
        rw [hs, Pi.single_zero] at h3
        exact h3
      have := congrFun (h (Pi.single n z) (h0 s₁ h1) (h0 s₂ h2)) n
      rwa [Pi.single_eq_same] at this
    have key : ∀ n : Fin 4, ∃ u v, homologyHom n e₁ u + homologyHom n e₂ v = y n := by
      rintro ⟨_ | k, hk⟩
      · exact exists_homologyMap_zero_add_eq ℤ hcov (y 0)
      · obtain ⟨δ, hδ₁, hδ₂⟩ := hδ k
        obtain ⟨h1, h2⟩ := (hδ₂ _).1 ⟨y ⟨k + 1, hk⟩, rfl⟩
        exact (hδ₁ _).1 (h' ⟨k, (Nat.lt_succ_self k).trans hk⟩ _ h1 h2)
    choose u v huv using key
    exact ⟨u, v, funext huv⟩
  · obtain ⟨⟨k, hk⟩, hzk⟩ := Function.ne_iff.1 hz
    have hk3 : k ≠ 3 := by
      rintro rfl
      exact hzk (Subsingleton.elim _ _)
    obtain ⟨δ, hδ₁, hδ₂⟩ := hδ k
    obtain ⟨y, hy⟩ := (hδ₂ _).2 ⟨congrFun h1 ⟨k, hk⟩, congrFun h2 ⟨k, hk⟩⟩
    obtain ⟨ψ, hψ⟩ := exists_hom_ne_zero hzk
    let δ' : HomologyGroup (k + 1) X →+ HomologyGroup k P := δ.toAddMonoidHom
    let i : Fin 4 := ⟨k + 1, by omega⟩
    have h0 : ∀ u v, δ' (homologyHom (k + 1) e₁ u + homologyHom (k + 1) e₂ v) = 0 := fun u v =>
      (hδ₁ _).2 ⟨u, v, rfl⟩
    refine ⟨(ψ.comp δ').comp (Pi.evalAddMonoidHom (fun n : Fin 4 => HomologyGroup n X) i),
      fun h => hψ ?_, fun u => ?_, fun v => ?_⟩
    · have h' := DFunLike.congr_fun h (Pi.single i y)
      have hi : (Pi.single i y : TotalHomology X) i = y := Pi.single_eq_same _ _
      exact (congrArg ψ ((congrArg δ' hi).trans hy)).symm.trans h'
    · have h' := h0 (u i) 0
      rw [map_zero, add_zero] at h'
      exact (congrArg ψ h').trans (map_zero ψ)
    · have h' := h0 0 (v i)
      rw [map_zero, zero_add] at h'
      exact (congrArg ψ h').trans (map_zero ψ)

end Pieces

/-- The half line times a space deforms into its zero level. -/
theorem deformsInto_halfLine_zero (P : Type*) [TopologicalSpace P] :
    (univ : Set (EuclideanHalfSpace 1 × P)).DeformsInto
      (range fun y : P => (Manifold.halfLineMk 0, y)) := by
  refine ⟨⟨fun p => (Manifold.halfLineMk ((1 - (p.1 : ℝ)) * Manifold.halfLineCoord p.2.1.1),
    p.2.1.2), ?_⟩, fun x => ?_, fun _ => mem_univ _, fun t x hx => ?_, fun x => ?_⟩
  · have := Manifold.continuous_halfLineMk
    have := Manifold.continuous_halfLineCoord
    fun_prop
  · simp [Manifold.halfLineMk_coord]
  · obtain ⟨y, hy⟩ := hx
    simp [← hy, Manifold.halfLineCoord_mk_of_nonneg le_rfl]
  · exact ⟨x.1.2, by simp⟩

/-- **The exact triangle of a glued bordism**: the common end has no torsion in its homology and no
homology in degree three, as is the case for surfaces. -/
theorem isExactTriangle_of_isGluing {M N P : ClosedOrientedManifold 2} {W₁ : BordismB M N}
    {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
    {j₂ : W₂.carrier → X.carrier} (h : W₁.IsGluing W₂ X j₁ j₂)
    (hN : ∀ n, Module.IsTorsionFree ℤ (HomologyGroup n N.carrier))
    (hN' : Subsingleton (HomologyGroup 3 N.carrier)) :
    IsExactTriangle (totalMap W₁.outEnd) (totalMap W₂.inEnd) (totalMap ⟨j₁, h.continuous_left⟩)
      (totalMap ⟨j₂, h.continuous_right⟩) := by
  have hd₁ : (range W₁.outCollar).DeformsInto (range W₁.outEnd) := by
    rw [← image_univ, show range W₁.outEnd =
      W₁.outCollar '' range fun y => (Manifold.halfLineMk 0, y) from range_comp W₁.outCollar _]
    exact (deformsInto_halfLine_zero N.carrier).image W₁.isOpenEmbedding_outCollar.isEmbedding
  have hd₂ : (range W₂.inCollar).DeformsInto (range W₂.inEnd) := by
    rw [← image_univ, show range W₂.inEnd =
      W₂.inCollar '' range fun y => (Manifold.halfLineMk 0, y) from range_comp W₂.inCollar _]
    exact (deformsInto_halfLine_zero N.carrier).image W₂.isOpenEmbedding_inCollar.isEmbedding
  exact isExactTriangle_of_pieces (h.continuous_left.isClosedEmbedding h.injective_left)
    (h.continuous_right.isClosedEmbedding h.injective_right) h.range_union
    W₁.isClosedEmbedding_outCollar_zero.isEmbedding
    (fun p => (h.eq_iff _ _).2 ⟨p, rfl, rfl⟩)
    (fun x y hxy => by
      obtain ⟨p, hx, hy⟩ := (h.eq_iff x y).1 hxy
      exact ⟨p, hx.symm, hy.symm⟩)
    W₁.isOpenEmbedding_outCollar.isOpen_range W₂.isOpenEmbedding_inCollar.isOpen_range
    (range_subset_iff.2 fun y => ⟨(_, y), rfl⟩) (range_subset_iff.2 fun y => ⟨(_, y), rfl⟩) hd₁ hd₂
    hN (finite_homologyGroup (𝓡 2) N.carrier) hN'

/-- The total homology of a disjoint union is the sum of those of its two parts. -/
theorem bijective_totalMap_sum (A B : Type) [TopologicalSpace A] [TopologicalSpace B] :
    Bijective fun p : TotalHomology A × TotalHomology B =>
      totalMap (⟨Sum.inl, continuous_inl⟩ : C(A, A ⊕ B)) p.1 +
        totalMap (⟨Sum.inr, continuous_inr⟩ : C(B, A ⊕ B)) p.2 := by
  have h0 : ∀ n, Subsingleton (HomologyGroup n Empty) := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · exact (singularHomologyZeroLinearEquivOfTotallyDisconnected (ModuleCat.of ℤ (ULift.{0} ℤ))
        Empty).toEquiv.subsingleton
    · exact ModuleCat.isZero_iff_subsingleton.1
        (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{0} ℤ) n
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of Empty) hn)
  have h := isExactTriangle_of_pieces (e₁ := (⟨Sum.inl, continuous_inl⟩ : C(A, A ⊕ B)))
    (e₂ := (⟨Sum.inr, continuous_inr⟩ : C(B, A ⊕ B)))
    (s₁ := (⟨Empty.elim, continuous_of_discreteTopology⟩ : C(Empty, A)))
    (s₂ := (⟨Empty.elim, continuous_of_discreteTopology⟩ : C(Empty, B))) (Q₁ := ∅) (Q₂ := ∅)
    IsClosedEmbedding.inl IsClosedEmbedding.inr range_inl_union_range_inr
    (IsEmbedding.of_subsingleton _) (fun p => p.elim) (fun x y h => (Sum.inl_ne_inr h).elim)
    isOpen_empty isOpen_empty (range_eq_empty _).subset (range_eq_empty _).subset
    (deformsInto_of_subset (empty_subset _)) (deformsInto_of_subset (empty_subset _))
    (fun n => inferInstance) (fun n => inferInstance) (h0 3)
  refine ⟨fun p q hpq => ?_, fun y => ?_⟩
  · obtain ⟨z, hz, hz'⟩ := (h.eq_iff (p.1 - q.1) (q.2 - p.2)).1 (by
      rw [map_sub, map_sub, sub_eq_sub_iff_add_eq_add, add_comm (totalMap _ q.2)]
      exact hpq)
    rw [Subsingleton.elim z 0, map_zero] at hz hz'
    exact Prod.ext (sub_eq_zero.1 hz.symm) (sub_eq_zero.1 hz'.symm).symm
  · obtain ⟨u, v, huv⟩ := h.exists_add_eq (fun z _ _ => Subsingleton.elim z 0) y
    exact ⟨(u, v), huv⟩

end FurtherTheory.OddTheory

end
