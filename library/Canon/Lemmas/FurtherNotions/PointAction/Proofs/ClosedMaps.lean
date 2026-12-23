/-
The linear maps of framed links in the thickened surface without banded points.
-/
import Canon.Lemmas.FurtherNotions.ColouredCylinder.OffDiscs
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.ThroughTangle
import Canon.Lemmas.FurtherNotions.QuantumAction.Proofs.SurfaceAction
import Canon.Lemmas.WRT.PointStateSpace.Empty

/-!
# Framed links off given discs act as all endomorphisms

The combinations of 3-manifolds with framed links, taken modulo those which no closed 3-manifold
can tell from zero, are the vector space of the surface.  Framed links in the thickened surface act
on it as all the endomorphisms, also those that stay off given disjoint discs and near height zero.

## Main results

* `FurtherNotions.PointAction.span_throughMap_link_eq_top`
-/

open BordismB hiding cylinder
open Function Metric Set Manifold
open FurtherNotions.ColouredCylinder FurtherNotions.QuantumAction
open Skein (FramedLink SkeinModule)
open WRT
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.PointAction

/-- Disjoint planes with complex coordinates form a system of planes. -/
theorem exists_planeSystem {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier] {n : ℕ}
    {E : Fin n → ℂ → S.carrier} (hE : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (E i))
    (hEi : ∀ i, Injective (E i))
    (hEd : Pairwise fun i j => Disjoint (range (E i)) (range (E j))) :
    ∃ D : PlaneSystem S (range fun i => E i 0), ∀ i r, E i '' closedBall 0 r ⊆ D.discs r := by
  obtain ⟨D₀⟩ := nonempty_planeSystem S (finite_range fun i => E i 0)
  have hd : ∀ i (φ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ),
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (E i ∘ φ) := fun i φ v =>
    IsLocalDiffeomorphAt.comp _ _
      (φ.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph v) (hE i _)
  have hφ : ∀ i, ∃ φ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ,
      (Manifold.Orientation.ofModel (𝓡 2) D₀.orient).Preserves S.orientation (E i ∘ φ) := by
    intro i
    let c := Complex.orthonormalBasisOneI.repr.symm
    obtain ⟨ν, hν⟩ := Manifold.Orientation.exists_ofModel_preserves (by simp) (hd i c)
      S.orientation
    rcases _root_.Orientation.eq_or_eq_neg ν D₀.orient (Fintype.card_fin _) with rfl | rfl
    · exact ⟨c, hν⟩
    · let r : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
        (ℝ ∙ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)))ᗮ.reflection
      have hr := Manifold.Orientation.preserves_ofModel_continuousLinearEquiv
        r.toContinuousLinearEquiv D₀.orient
      have hdet : LinearMap.det r.toLinearEquiv.toLinearMap < 0 := by
        refine (Submodule.det_reflection _).trans_lt ?_
        rw [Submodule.orthogonal_orthogonal, finrank_span_singleton (by simp)]
        norm_num
      have hneg : _root_.Orientation.map _ r.toContinuousLinearEquiv.toLinearEquiv D₀.orient =
          -D₀.orient :=
        (_root_.Orientation.map_eq_neg_iff_det_neg _ r.toLinearEquiv (Fintype.card_fin _)).2 hdet
      rw [hneg] at hr
      exact ⟨r.trans c, fun v => (hν (r v)).comp (hr v)
        ((hd i c).contMDiff.mdifferentiable (by simp) _)
        (r.toContinuousLinearEquiv.contDiff.contMDiff.mdifferentiable (n := ∞) (by simp) _)⟩
  choose φ hφ using hφ
  have hF : ∀ p : S.carrier, ∃ F : EuclideanSpace ℝ (Fin 2) → S.carrier,
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ F ∧ Injective F ∧
      (Manifold.Orientation.ofModel (𝓡 2) D₀.orient).Preserves S.orientation F ∧
      (p ∈ range (fun i => E i 0) → ∃ i, E i 0 = p ∧ F = E i ∘ φ i) := by
    intro p
    by_cases hp : p ∈ range fun i => E i 0
    · obtain ⟨i, rfl⟩ := hp
      exact ⟨_, hd i (φ i), (hEi i).comp (φ i).injective, hφ i, fun _ => ⟨i, rfl, rfl⟩⟩
    · exact ⟨_, D₀.isLocalDiffeomorph_disc p, D₀.injective_disc p, D₀.preserves_disc p,
        fun h => absurd h hp⟩
  choose F hFd hFi hFo hFE using hF
  have hij : ∀ {i j : Fin n} {v w : ℂ}, E i v = E j w → i = j := fun {i j v w} h => by
    by_contra hne
    exact disjoint_left.1 (hEd hne) ⟨v, rfl⟩ ⟨w, h.symm⟩
  refine ⟨⟨F, D₀.orient, hFd, hFi, hFo, fun {p} hp => ?_, fun p hp q hq v w h => ?_⟩, ?_⟩
  · obtain ⟨i, rfl, h⟩ := hFE p hp
    rw [h, comp_apply, map_zero]
  · obtain ⟨i, rfl, h₁⟩ := hFE p hp
    obtain ⟨j, rfl, h₂⟩ := hFE q hq
    rw [h₁, h₂] at h
    rw [hij h]
  · rintro i r _ ⟨z, hz, rfl⟩
    obtain ⟨j, hj, h⟩ := hFE (E i 0) ⟨i, rfl⟩
    obtain rfl := hij hj
    refine mem_biUnion ⟨j, rfl⟩ ⟨(φ j).symm z, by simpa using hz, ?_⟩
    simp [h]

/-- **Links off the discs near height zero.**  Every framed link of the thickened surface is
isotopic to one at heights between `-1` and `1` off the columns over the given discs. -/
theorem exists_isotopicB_low {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier] {n : ℕ}
    {E : Fin n → ℂ → S.carrier} (hE : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (E i))
    (hEi : ∀ i, Injective (E i))
    (hEd : Pairwise fun i j => Disjoint (range (E i)) (range (E j))) (r : ℝ)
    (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.carrier × ℝ)) :
    ∃ K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.carrier × ℝ), L.IsotopicB K ∧
      ∀ y ∈ K, |y.2| ≤ 1 ∧ ∀ i, y.1 ∉ E i '' closedBall 0 r := by
  obtain ⟨D, hD⟩ := exists_planeSystem hE hEi hEd
  obtain ⟨L', hL, hoff⟩ := D.exists_isotopicB (finite_range _) (le_max_right r 0) L
  obtain ⟨m, b, hb, hL'⟩ := L'.exists_bands
  have hs : ContDiff ℝ ∞ Real.sigmoid := contDiff_sigmoid.of_le le_top
  let K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.carrier × ℝ) :=
    ⟨Prod.map id Real.sigmoid '' (L' : Set (S.carrier × ℝ)), m, _,
      hb.prodMap_id hs deriv_sigmoid_pos, (congrArg _ hL').trans (Skein.bandSet_comp _ b).symm⟩
  refine ⟨K, hL.trans _ _ _ (FramedLink.BandIsotopic.isotopic
    (FramedLink.bandIsotopic_heightChange (L := L') contDiff_id (fun t => by simp) hs
      deriv_sigmoid_pos (by simp) rfl)), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨abs_le.2 ⟨neg_one_lt_zero.le.trans (Real.sigmoid_pos _).le, (Real.sigmoid_lt_one _).le⟩,
    fun i hi => hoff y hy (hD i _ (image_mono (closedBall_subset_closedBall (le_max_left r 0)) hi))⟩

variable {S : ExtendedSurface} {p : ℕ} {A : ℂˣ}

variable (S p A) in
/-- Without banded points only the zero combination of 3-manifolds with framed links has the vector
zero. -/
theorem injective_toState_empty : Injective (toState p A (BandedPoints.empty S)) := by
  have hT : turnbackSpan (BandedPoints.empty S) = ⊥ := by
    rw [turnbackSpan, show {F : PointFilling (BandedPoints.empty S) | F.HasTurnback} = ∅ from
      eq_empty_iff_forall_notMem.2 fun F ⟨i, _⟩ => Fin.elim0 i, Finsupp.supported_empty]
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨a, rfl⟩ := surjective_toRaw x
  have h := (Submodule.Quotient.mk_eq_zero _).1 hx
  rw [hT, sup_bot_eq] at h
  exact (Submodule.Quotient.mk_eq_zero _).2 h

variable (S p A) in
/-- Without banded points the combinations of 3-manifolds with framed links are the vector space
of the surface. -/
theorem exists_linearEquiv_rawSpace :
    ∃ f : StateSpace p A S ≃ₗ[ℂ] RawSpace p A (BandedPoints.empty S),
      ∀ (F : PointFilling (BandedPoints.empty S)) [IsEmpty F.1.1.surface.carrier]
        (L : FramedLink (𝓡∂ (2 + 1)) F.2.1.toBordismB.carrier), (L : Set _) = F.2.2.1 →
          f (StateSpace.mk p A F.2.1 L) = rawMk p A F := by
  obtain ⟨e, he⟩ := PointStateSpace.exists_linearEquiv_stateSpace S p A
  refine ⟨e.trans (LinearEquiv.ofBijective _ ⟨injective_toState_empty S p A,
    surjective_toState⟩).symm, fun F _ L hL => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
  refine (he F.1.1 F.1.2 F.2.1 L).trans (congrArg (PointStateSpace.mk p A) ?_)
  exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Subtype.ext hL))))

variable {M : ExtendedBordismB S S} {L : FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier}
  {V : Set M.toBordismB.carrier}

/-- Without banded points a framed link in a bordism runs through. -/
theorem isThrough_link (hL : (L : Set M.toBordismB.carrier) = V) :
    IsThrough (BandedPoints.empty S) (BandedPoints.empty S) M.toBordismB V :=
  hL ▸ ⟨(L.isDirectedRelLink_univ _).2,
    ((PointStateSpace.isTangle_empty_inCollar_iff M L).2 ⟨L, rfl⟩).2,
    ((PointStateSpace.isTangle_empty_outCollar_iff M L).2 ⟨L, rfl⟩).2⟩

/-- **The linear map of a framed link** is its map in the topological quantum field theory. -/
theorem throughMap_eq_conj (hp : 3 ≤ p) (hA : orderOf A = 2 * p)
    (hA' : IsPrimitiveRoot (A : ℂ) (2 * p))
    {f : StateSpace p A S ≃ₗ[ℂ] RawSpace p A (BandedPoints.empty S)}
    (hf : ∀ (F : PointFilling (BandedPoints.empty S)) [IsEmpty F.1.1.surface.carrier]
      (L : FramedLink (𝓡∂ (2 + 1)) F.2.1.toBordismB.carrier), (L : Set _) = F.2.2.1 →
        f (StateSpace.mk p A F.2.1 L) = rawMk p A F)
    (hL : (L : Set M.toBordismB.carrier) = V)
    (hV : IsThrough (BandedPoints.empty S) (BandedPoints.empty S) M.toBordismB V) :
    throughMap hp hA' hV = f.conj ((theory hp hA).linkMap M L) := by
  refine raw_hom_ext fun F => ?_
  have := F.1.2
  obtain ⟨X, j₁, j₂, hj⟩ := ExtendedBordismB.exists_extendedGluing F.2.1 M
  obtain ⟨K, hK⟩ := (PointStateSpace.isTangle_empty_outCollar_iff F.2.1 F.2.2.1).1 F.2.2.2
  have hX := hV.isTangle hj
  obtain ⟨J, hJ⟩ := (PointStateSpace.isTangle_empty_outCollar_iff X _).1 hX
  rw [throughMap_rawMk hp hA' hV hX hj rfl, LinearEquiv.conj_apply_apply, ← hf F K hK,
    LinearEquiv.symm_apply_apply, theory_linkMap_mk hp hA hj (hJ.trans (by rw [hK, hL]))]
  exact (hf ⟨F.1, X, _, hX⟩ J hJ).symm

/-- **Framed links act as all endomorphisms.**  Framed links of the thickened surface off given
discs, at heights between `-1` and `1`, span the endomorphisms of the combinations of 3-manifolds
with framed links. -/
theorem span_throughMap_link_eq_top [ConnectedSpace S.surface.carrier] (hp : 3 ≤ p)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {n : ℕ}
    {E : Fin n → ℂ → S.surface.carrier} (hE : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (E i))
    (hEi : ∀ i, Injective (E i)) (hEd : Pairwise fun i j => Disjoint (range (E i)) (range (E j)))
    (r : ℝ) :
    Submodule.span ℂ {Z : Module.End ℂ (RawSpace p A (BandedPoints.empty S)) |
      ∃ K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.surface.carrier × ℝ),
        (∀ y ∈ K, |y.2| ≤ 1 ∧ ∀ i, y.1 ∉ E i '' closedBall 0 r) ∧
        ∃ hK : IsThrough (BandedPoints.empty S) (BandedPoints.empty S) (cylinder S).toBordismB
          (squeeze S.surface '' K), throughMap hp hA hK = Z} = ⊤ := by
  have hA' : orderOf A = 2 * p := (IsPrimitiveRoot.coe_units_iff.1 hA).eq_orderOf.symm
  obtain ⟨f, hf⟩ := exists_linearEquiv_rawSpace S p A
  refine (Submodule.eq_top_iff').2 fun Z => ?_
  obtain ⟨T, rfl⟩ := f.conj.surjective Z
  obtain ⟨x, rfl⟩ := surjective_surfaceMap hp hA' S T
  induction x using SkeinModule.induction_on with
  | hmk L =>
    obtain ⟨K, hL, hK⟩ := exists_isotopicB_low hE hEi hEd r L
    have hK' := FramedLink.coe_map (contMDiff_squeeze S.surface) (injective_squeeze S.surface)
      (preserves_squeeze S.surface) K
    rw [SkeinModule.mk_eq_of_isotopic _ _ _ hL, surfaceMap_mk hp hA' hK']
    exact Submodule.subset_span ⟨K, hK, isThrough_link hK', throughMap_eq_conj hp hA' hA hf hK' _⟩
  | hadd x y hx hy =>
    rw [map_add, map_add]
    exact add_mem hx hy
  | hsmul a x hx =>
    rw [map_smul, map_smul]
    exact Submodule.smul_mem _ a hx

end FurtherNotions.PointAction
