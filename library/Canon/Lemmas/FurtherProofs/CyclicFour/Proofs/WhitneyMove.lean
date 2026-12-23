/-
The flat Whitney move over a cyclic group.
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.FurtherProofs.CyclicFour.Proofs.FlatWhitneyDisc
import Canon.Lemmas.FurtherProofs.CyclicFour.Proofs.FullModel
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.FlatGlue
import Canon.Lemmas.SimplyConnectedFour.Proofs.Whitney.Move
import Mathlib.Analysis.Complex.Cardinality

/-!
# The flat Whitney move over a cyclic group

Let two subsets of a spin open set of a closed four-manifold be seen as two sheets near a Whitney
circle, and let the rest of the open set be path connected with cyclic fundamental group, the small
circles near the Whitney circle being contractible there.  A homeomorphism with compact support
moves the second subset off the two corners of the circle and makes no new common points.

## Main results

* `FurtherProofs.CyclicFour.exists_universalCover`: the universal covering as a quotient covering.
* `FurtherProofs.CyclicFour.exists_homeomorph_flatWhitneyMove`: the move.
-/

open Set Function Filter Topology Metric Module Manifold
open Canon HandleCalculus.Wall SimplyConnectedFour
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.CyclicFour

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The two-sphere maps onto each set of pairs of complex numbers with a point. -/
private theorem exists_range_eq {T : Set (ℂ × ℂ)} (hT : T.Nonempty) :
    ∃ f : S2 → ℂ × ℂ, range f = T := by
  classical
  obtain ⟨t, ht⟩ := hT
  have h : Cardinal.mk (EuclideanSpace ℝ (Fin 2)) = Cardinal.mk (ℂ × ℂ) := by
    rw [Cardinal.mk_congr Complex.orthonormalBasisOneI.repr.symm.toEquiv, Cardinal.mk_prod,
      Cardinal.mk_complex, Cardinal.lift_continuum, Cardinal.continuum_mul_self]
  obtain ⟨e⟩ := Cardinal.eq.1 h
  let φ := stereographic' 2 (⟨EuclideanSpace.single 0 1, by simp⟩ : S2)
  refine ⟨fun x => if e (φ x) ∈ T then e (φ x) else t, subset_antisymm ?_ fun y hy => ?_⟩
  · rintro _ ⟨x, rfl⟩
    dsimp only
    split_ifs with hx
    · exact hx
    · exact ht
  · have hx : e (φ (φ.symm (e.symm y))) = y := by
      rw [φ.right_inv (by rw [stereographic'_target]; trivial), e.apply_symm_apply]
    exact ⟨φ.symm (e.symm y), by dsimp only; rw [hx, if_pos hy]⟩

variable {X : ClosedFour} {S O A B : Set X.carrier}

/-- **The universal covering** of a connected open set, as a quotient covering. -/
theorem exists_universalCover (hS : IsOpen S) [PathConnectedSpace ↥S] (x : ↥S) :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : MulAction (FundamentalGroup ↥S x) E) (q : E → ↥S),
      IsQuotientCoveringMap q (FundamentalGroup ↥S x) ∧ SimplyConnectedSpace E := by
  let _ : ChartedSpace (EuclideanHalfSpace 4) ↥S := inferInstanceAs
    (ChartedSpace (EuclideanHalfSpace 4) (⟨S, hS⟩ : TopologicalSpace.Opens X.carrier))
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 4) ↥S
  obtain ⟨E, tE, aE, p, hp, e, he⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq (G := FundamentalGroup ↥S x)
      (β := (MulEquiv.inv' (FundamentalGroup ↥S x)).toMonoidHom)
      (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 4) ↥S)
  refine ⟨E, tE, aE, p, hp, hp.simplyConnectedSpace_of_bijective e ?_⟩
  rw [he]
  exact (MulEquiv.inv' (FundamentalGroup ↥S x)).bijective

/-- **The flat Whitney move.** -/
theorem exists_homeomorph_flatWhitneyMove (hO : IsOpen O) (hS : IsOpen S) [PathConnectedSpace ↥S]
    (hSO : S = O \ (A ∪ B)) (hcyc : ∀ x : ↥S, IsCyclic (FundamentalGroup ↥S x))
    {u : singularHomology 1 ↥(framesOn X.orientation O) →+ ZMod 2} (hu : IsTurnOdd u)
    {Θ : ℂ × ℂ → X.carrier} {N : Set (ℂ × ℂ)} (hN : IsOpen N)
    (hedge : whitneyEdge ×ˢ ({0} : Set ℂ) ⊆ N)
    (hΘ : ∀ z ∈ N, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Θ z) (hinj : InjOn Θ N)
    (hNO : MapsTo Θ N O) (hA : ∀ z ∈ N, (Θ z ∈ A ↔ z ∈ sheet))
    (hB : ∀ z ∈ N, (Θ z ∈ B ↔ z ∈ sheet')) (hnull : IsContracted S Θ N) :
    ∃ (φ : X.carrier ≃ₜ X.carrier) (C : Set X.carrier), IsCompact C ∧ C ⊆ O ∧
      (∀ x ∉ C, φ x = x) ∧ A ∩ φ '' B = (A ∩ B) \ {Θ (-1, 0), Θ (1, 0)} := by
  have hl : ((-1 : ℂ), (0 : ℂ)) ∈ whitneyEdge ×ˢ ({0} : Set ℂ) := by
    simp [whitneyEdge, whitneyDisc]
  have hr : ((1 : ℂ), (0 : ℂ)) ∈ whitneyEdge ×ˢ ({0} : Set ℂ) := by
    simp [whitneyEdge, whitneyDisc]
  have hl1 : ((-1 : ℂ), (0 : ℂ)) ∈ sheet := by simp [sheet]
  have hl2 : ((-1 : ℂ), (0 : ℂ)) ∈ sheet' := by simp [sheet']
  have hr1 : ((1 : ℂ), (0 : ℂ)) ∈ sheet := by simp [sheet]
  -- two maps of spheres with the sheets as cores
  obtain ⟨f, hf⟩ := exists_range_eq (T := N ∩ sheet) ⟨_, hedge hl, hl1⟩
  obtain ⟨f', hf'⟩ := exists_range_eq (T := N ∩ sheet') ⟨_, hedge hl, hl2⟩
  let F : (S2 → ℂ × ℂ) → SphereModel → X.carrier := fun f q => Θ (f q.1)
  have hcore : ∀ {f : S2 → ℂ × ℂ} {T : Set (ℂ × ℂ)}, range f = N ∩ T → ∀ z ∈ N,
      (Θ z ∈ sphereCore (F f) ↔ z ∈ T) := fun {f T} h z hz => by
    refine ⟨?_, fun hT => ?_⟩
    · rintro ⟨q, -, hq⟩
      have hm := h ▸ mem_range_self (f := f) q.1
      exact hinj hm.1 hz hq ▸ hm.2
    · have hz' : z ∈ range f := h.symm ▸ ⟨hz, hT⟩
      obtain ⟨x, rfl⟩ := hz'
      exact ⟨(x, 0), rfl, rfl⟩
  obtain ⟨p, hp⟩ : ((-1 : ℂ), (0 : ℂ)) ∈ range f := hf.symm ▸ ⟨hedge hl, hl1⟩
  obtain ⟨q, hq⟩ : ((1 : ℂ), (0 : ℂ)) ∈ range f := hf.symm ▸ ⟨hedge hr, hr1⟩
  have hm : IsWhitneyModel (F f) (F f') p q Θ N :=
    ⟨hN, hedge, hΘ, hinj, hcore hf, hcore hf', congrArg Θ hp.symm, congrArg Θ hq.symm⟩
  have hoff : ∀ z ∈ N, (Θ z ∈ S ↔ z ∉ sheet ∪ sheet') := fun z hz => by
    rw [hSO, Set.mem_sdiff, mem_union, hA z hz, hB z hz, mem_union, and_iff_right (hNO hz)]
  have hsub : S ⊆ O := hSO ▸ sdiff_subset
  obtain ⟨Φ₁, U₁, N₁, hΦ₁, himg, hedgeΦ⟩ :=
    CyclicFour.exists_fullModel hS hO hsub hu hm hNO hoff hnull
  obtain ⟨Φ, U, N', hΦ, hUU, heq⟩ := exists_genericModel hΦ₁
  have hUΘ : MapsTo Φ U (Θ '' N) := fun z hz => himg ⟨z, hUU hz, (heq hz).symm⟩
  have hread : ∀ z ∈ U, (Φ z ∈ A ↔ z ∈ sheet) ∧ (Φ z ∈ B ↔ z ∈ sheet') ∧ Φ z ∈ O :=
    fun z hz => by
      obtain ⟨w, hw, hwz⟩ := hUΘ hz
      rw [← hΦ.mem_core_iff z hz, ← hΦ.mem_core_iff' z hz, ← hwz, hcore hf w hw, hcore hf' w hw]
      exact ⟨hA w hw, hB w hw, hNO hw⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty ↥S)
  have := hcyc x
  obtain ⟨E, _, _, π, hπ, _⟩ := exists_universalCover hS x
  obtain ⟨δ, r, c, e, hsize, hc, he, hei, heK, hrim⟩ := exists_flatWhitneyDisc hS hsub hu hΦ
    (fun z hz => (hread z hz).2.2) (hnull.of_mapsTo hN hΘ hinj hUΘ) hπ
  obtain ⟨g, V, hV, hD, hg, hgd, hgA, hgB, hgO, hcorner⟩ :=
    exists_openEmbeddings_of_flatDiscs (κ := Unit) (fun _ => hΦ.toIsFullModel)
      (fun i j h => (h (Subsingleton.elim i j)).elim) hsize (e := fun _ => e) (fun _ => he)
      (fun _ => hei) (fun _ => heK) (fun i j h => (h (Subsingleton.elim i j)).elim)
      (fun _ => hc) (fun _ => hrim) hsub (A := A) (B := B)
      (disjoint_left.2 fun x hx hxA => (hSO ▸ hx).2 (Or.inl hxA))
      (disjoint_left.2 fun x hx hxB => (hSO ▸ hx).2 (Or.inr hxB)) fun _ => hread
  obtain ⟨φ, ⟨C, hC, hCsub, hfix⟩, hmeet⟩ := exists_homeomorph_whitneyMove hV hD hg hgA hgB hgd
  refine ⟨φ, C, hC, hCsub.trans (iUnion_subset fun k => (hgO k).image_subset), hfix, ?_⟩
  have hΘΦ : ∀ z ∈ whitneyEdge ×ˢ ({0} : Set ℂ), Φ z = Θ z := fun z hz =>
    (heq (hΦ.edge_subset hz)).trans (hedgeΦ z hz)
  rw [hmeet, iUnion_congr fun k => image_congr (hcorner k), iUnion_const, image_pair, hΘΦ _ hl,
    hΘΦ _ hr]

end FurtherProofs.CyclicFour
