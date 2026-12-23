/-
The degree of a capping surface.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.CappingExists
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.OrientedFamilies
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.AnnulusCohomology

/-!
# The degree of a capping surface

The surfaces that turn closed boundaries into open ones have degree `-1` for each closed boundary,
because their annuli are homotopy equivalent to the collars of the closed boundaries.

## Main results

* `FurtherNotions.CircleCapping.IsCapping.degree_eq`
-/

open AlgebraicTopology Function Manifold Module Set Topology StatementNotions.OpenModuli
open ChainFactorization ContinuousMap Filter
open FurtherNotions.OpenClosedModuli (EndPoint OrientedFamily bijective_map_sigmaMk)

universe u

noncomputable section

namespace FurtherNotions.CircleCapping

variable {L : Type u} {α : OpenClosedBoundary L} {β : OpenBoundary L}

/-- The components of a capping surface are homotopy equivalent to the collars. -/
theorem nonempty_pieceEquiv {c o : ℕ} (k : Fin c ⊕ Fin o) :
    Nonempty (HomotopyEquiv (capPiece k) (collar k)) := by
  rcases k with k | k
  swap; · exact ⟨.refl _⟩
  let a : Plane := !₂[9, 0]
  have ha : ‖a‖ = 9 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [a]
  have h0 {x : Plane} (h : dist x a < 8) : 0 ≤ x 0 := by
    have h1 := (abs_lt.1 ((PiLp.norm_apply_le (x - a) 0).trans_lt (dist_eq_norm x a ▸ h))).1
    have h2 : (x - a) 0 = x 0 - 9 := rfl
    linarith
  have key {K : Set Plane} (hK : Convex ℝ K) (hK' : Metric.sphere a 2 ⊆ K) (h : ∀ x ∈ K, 0 ≤ x 0)
      {Y : Set (EuclideanHalfSpace 2)} (hY : ∀ x, x ∈ Y ↔ x.1 ∈ K ∧ 1 < dist x.1 a) :
      Nonempty (HomotopyEquiv Y (Metric.sphere a 2)) :=
    hK.nonempty_sphereEquiv zero_le_one one_lt_two hK' (.comp .subtypeVal .subtypeVal) <|
      ext fun x => ⟨fun ⟨y, h⟩ => h ▸ (hY _).1 y.2, fun hx => ⟨⟨⟨x, h x hx.1⟩, (hY _).2 hx⟩, rfl⟩⟩
  obtain ⟨e⟩ := key (Y := capPiece (.inl k : Fin c ⊕ Fin o))
    ((convex_halfSpace_ge (EuclideanSpace.proj 0).isLinear 0).inter (convex_ball 0 160))
    (fun x hx => by
      have h1 : dist x a = 2 := hx
      have h2 := norm_le_norm_add_norm_sub' x a
      rw [← dist_eq_norm] at h2
      exact ⟨h0 (by linarith), mem_ball_zero_iff.2 (by linarith)⟩) (fun x hx => hx.1)
    fun x => by simp [capPiece, annulus, a, dist_eq_norm, and_comm]
  obtain ⟨f⟩ := key (Y := collar (.inl k : Fin c ⊕ Fin o)) (convex_ball a 8)
    (Metric.sphere_subset_ball (by norm_num)) (fun x => h0)
    fun x => by simp [collar, collarRadius, a, dist_eq_norm, and_comm]
  exact ⟨e.trans f.symm⟩

/-- A surface with one component for each boundary, homotopy equivalent to its collar, has the
cohomology of the collars. -/
theorem finrank_cohomology {γ : OpenClosedBoundary L} {X : OpenClosedFamily α γ 0}
    {Y : Fin α.numClosed ⊕ Fin α.numOpen → Type} [∀ k, TopologicalSpace (Y k)]
    {f : (Σ k, Y k) → X.carrier} (hf : IsHomeomorph f)
    (h : ∀ k, Nonempty (HomotopyEquiv (Y k) (collar k))) {i : ℕ} (hi : i < 2) :
    finrank ℤ (relativeCohomology ℤ (ExtendedSimplex 0 × X.carrier) ℤ ∅ i) =
      finrank ℤ (∀ k : Fin α.numClosed ⊕ Fin α.numOpen, relativeCohomology ℤ (collar k) ℤ ∅ i) := by
  have b : ExtendedSimplex 0 := Classical.arbitrary _
  obtain ⟨e⟩ := nonempty_cohomologyEquiv (hf.homeomorph f).toHomotopyEquiv i
  refine (LinearEquiv.ofBijective _ (bijective_map_of_isQuis
    (OpenClosedFamily.isQuis_fibreMap_empty b (mapsTo_empty _ _)) i hi)).finrank_eq.trans
      (e.finrank_eq.trans ?_)
  exact ((LinearEquiv.ofBijective (LinearMap.pi fun k => relativeCohomology.map ℤ ℤ i
    (.sigmaMk k) (mapsTo_empty (Sigma.mk k) (∅ : Set (Σ k, Y k)))) (bijective_map_sigmaMk i)).trans
      (.piCongrRight fun k => (nonempty_cohomologyEquiv (h k).some i).some.symm)).finrank_eq

variable {A : OpenClosedFamily α β.1 0} {e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin β.1.numOpen}
  {g : Fin α.numClosed → EuclideanHalfSpace 2 → A.carrier}

/-- A capping surface is the disjoint union of annuli and strips. -/
theorem IsCapping.exists_isHomeomorph (hA : IsCapping A e g) :
    ∃ f : (Σ k : Fin α.numClosed ⊕ Fin α.numOpen, capPiece k) → A.carrier, IsHomeomorph f := by
  have b : ExtendedSimplex 0 := Classical.arbitrary _
  let f : ∀ k : Fin α.numClosed ⊕ Fin α.numOpen, capPiece k → A.carrier
    | .inl k, x => g k x.1
    | .inr k, z => A.incoming (.inr k) b z
  have hf : ∀ k x, map (f k) (𝓝 x) = 𝓝 (f k x) := by
    rintro (k | k) x
    · refine Eq.trans ?_ (hA.isLocalDiffeomorphAt k x.1 x.2).map_nhds_eq'
      rw [← map_nhds_subtype_coe_eq_nhds x.2 ((isOpen_annulus 1).mem_nhds x.2), map_map]
      rfl
    · exact ((A.isCollar_incoming (.inr k)).1.isOpenEmbedding b).map_nhds_eq x
  refine ⟨fun p => f p.1 p.2, continuous_sigma fun k => continuous_iff_continuousAt.2 fun x =>
    (hf k x).le, isOpenMap_sigma.2 fun k => isOpenMap_iff_nhds_le.2 fun x => (hf k x).ge, ?_, ?_⟩
  · rintro ⟨k | k, x⟩ ⟨l | l, y⟩ h
    · obtain ⟨rfl, h⟩ := hA.eq_of_eq k l x.1 x.2 y.1 y.2 h
      exact congrArg (Sigma.mk _) (Subtype.ext h)
    · exact (hA.ne_incoming k x.1 x.2 l b y h).elim
    · exact (hA.ne_incoming l y.1 y.2 k b x h.symm).elim
    · by_cases hkl : k = l
      · subst hkl
        exact congrArg (Sigma.mk _) ((A.isCollar_incoming (.inr k)).1.injective b h)
      · exact (A.incoming_ne _ _ (Sum.inr_injective.ne hkl) b x y h).elim
  · intro p
    obtain ⟨k, x, hx, h⟩ | ⟨k, z, h⟩ := hA.mem_range b p
    exacts [⟨⟨.inl k, x, hx⟩, h⟩, ⟨⟨.inr k, z⟩, h⟩]

/-- An annulus has degree `-1`, a strip has degree `0`. -/
theorem IsCapping.degree_eq (hA : IsCapping A e g) : A.degree = -α.numClosed := by
  obtain ⟨f, hf⟩ := hA.exists_isHomeomorph
  obtain ⟨S, hS⟩ := OrientedFamily.exists_isThin 0 (.refl α)
  have h := hS.degree_eq
  have b : ExtendedSimplex 0 := Classical.arbitrary _
  have hS' : IsHomeomorph fun p : EndPoint α => S.1.incoming p.1 b p.2 :=
    ⟨continuous_sigma fun k => ((S.1.isCollar_incoming k).1.isOpenEmbedding b).continuous,
      isOpenMap_sigma.2 fun k => ((S.1.isCollar_incoming k).1.isOpenEmbedding b).isOpenMap,
      FurtherNotions.StatementNotions.OpenModuli.OpenClosedFamily.inPoint_injective S.1 b, hS.1.2 b⟩
  have he := Fintype.card_congr e
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at he
  rw [OpenClosedFamily.degree, finrank_cohomology hS' (fun k => ⟨.refl _⟩) two_pos,
    finrank_cohomology hS' (fun k => ⟨.refl _⟩) one_lt_two] at h
  rw [OpenClosedFamily.degree, finrank_cohomology hf nonempty_pieceEquiv two_pos,
    finrank_cohomology hf nonempty_pieceEquiv one_lt_two]
  omega

end FurtherNotions.CircleCapping
