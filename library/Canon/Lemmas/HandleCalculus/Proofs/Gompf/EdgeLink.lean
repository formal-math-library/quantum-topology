/-
The link of an edge of a smooth triangulation.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.LocalSystem.CommonCycle
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.TriangleSheet

/-!
# The link of an edge of a smooth triangulation

Near each point of an edge of a smooth triangulation of a closed four-manifold there is a product of
a disc and a sphere which goes round the edge: it does not meet the edges, and it meets each
triangle with this edge in the product of the disc and a point.

## Main definitions

* `HandleCalculus.Gompf.IsLinkChart`: such a product.

## Main results

* `HandleCalculus.Gompf.exists_isLinkChart`: its existence.
-/

open Set Function Filter Topology Metric
open HandleCalculus.Wall (ClosedFour)
open EulerVect (coords carrier mem_simplex_iff_carrier_subset carrier_subset_iff)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {N : ClosedFour} {T : TriangulationB N.carrier}

/-- An injective local diffeomorphism is a tube up to an isometry. -/
theorem exists_isCellTube_comp {k l : ℕ} (hk : 0 < k) {φ : CellModel k l → N.carrier}
    (hφ : IsLocalDiffeomorph ((𝓡 k).prod (𝓡 l)) (𝓡∂ 4) ∞ φ) (hi : Injective φ) :
    ∃ r : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k),
      IsCellTube N fun p => φ (r p.1, p.2) := by
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg
    ((Manifold.Orientation.euclidean k).prod (Manifold.Orientation.euclidean l)) N.orientation
    (n := ∞) (by simp) isPreconnected_univ (fun p _ => hφ p) with h | h
  · exact ⟨.refl ℝ _, hφ, hi, fun p => h p (mem_univ p)⟩
  · have : Nontrivial (EuclideanSpace ℝ (Fin k)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hk)
    obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin k))
    obtain ⟨r, hr⟩ : ∃ r : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k),
        (Manifold.Orientation.euclidean k).Reverses (Manifold.Orientation.euclidean k) r :=
      ⟨_, Manifold.Orientation.euclidean_reverses_reflection v hv⟩
    have hr' : ((Manifold.Orientation.euclidean k).prod (Manifold.Orientation.euclidean l)).Reverses
        ((Manifold.Orientation.euclidean k).prod (Manifold.Orientation.euclidean l))
        (Prod.map r id) := by
      have h1 := Manifold.Orientation.Preserves.prodMap hr
        (Manifold.Orientation.Preserves.id (Manifold.Orientation.euclidean l))
        (r.toContinuousLinearEquiv.contDiff.contMDiff.mdifferentiable one_ne_zero)
        mdifferentiable_id
      rwa [Manifold.Orientation.neg_prod] at h1
    have hrd : IsLocalDiffeomorph ((𝓡 k).prod (𝓡 l)) ((𝓡 k).prod (𝓡 l)) ∞
        (Prod.map r id : CellModel k l → CellModel k l) := fun p =>
      (r.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph p.1).prodMap
        ((Diffeomorph.refl (𝓡 l) _ ∞).isLocalDiffeomorph p.2)
    refine ⟨r, fun p => (hrd p).comp _ _ (hφ _), hi.comp (r.injective.prodMap injective_id),
      fun p => ?_⟩
    have h1 := (Manifold.Orientation.preservesAt_neg_neg_iff.2 (h _ (mem_univ _))).comp (hr' p)
      ((hφ _).mdifferentiableAt (by simp)) ((hrd p).mdifferentiableAt (by simp))
    rwa [Manifold.Orientation.neg_neg] at h1

/-- A smooth map between spaces of one dimension with injective differentials is a local
diffeomorphism. -/
theorem isLocalDiffeomorph_of_injective_fderiv {E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] (h : Module.finrank ℝ E = Module.finrank ℝ E') {f : E → E'}
    (hf : ContDiff ℝ ∞ f) (hi : ∀ x, Injective (fderiv ℝ f x)) :
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f := fun x => by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun _ => hf.contMDiff.contMDiffAt) ?_
  rw [mfderiv_eq_fderiv]
  exact ⟨hi x, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ f x).toLinearMap) h).1 (hi x)⟩

/-- A chart about the link of an edge of a triangulation: the products of a disc and the points of
a sphere. -/
structure IsLinkChart (t : T.Simplex 1) (κ : ℂ × OnePoint ℂ → N.carrier) : Prop where
  isOpenEmbedding : IsOpenEmbedding κ
  isCellTube : IsCellTube N fun p : CellModel 2 2 =>
    κ (Complex.orthonormalBasisOneI.repr.symm p.1, Complex.orthonormalBasisOneI.repr.symm p.2)
  exists_isCellTube : ∃ φ : CellModel 1 3 → N.carrier, IsCellTube N φ ∧ range κ ⊆ range φ
  disjoint_skeleton : Disjoint (skeleton T 2) (range κ)
  exists_forall_mem_iff : ∀ s : T.Simplex 2, t.1 ⊆ s.1 →
    ∃ y : ℂ, ‖y‖ < 1 / 8 ∧ ∀ x z, κ (x, z) ∈ T.simplex s.1 ↔ z = y
  disjoint_simplex : ∀ s : T.Simplex 2, ¬t.1 ⊆ s.1 → Disjoint (T.simplex s.1) (range κ)

/-- **An edge of a smooth triangulation has a link chart** near each of its points. -/
theorem exists_isLinkChart (hT : T.IsOfClass (𝓡∂ 4) ∞) (t : T.Simplex 1) {O : Set N.carrier}
    (hO : IsOpen O) (htO : (T.simplex t.1 ∩ O).Nonempty) :
    ∃ κ, IsLinkChart t κ ∧ range κ ⊆ O := by
  obtain ⟨x₀, hx₀, hx₀O⟩ := htO
  obtain ⟨p₀, hp₀O, hp₀⟩ := exists_mem_carrier_eq t.2.1 hx₀ hO hx₀O
  obtain ⟨φ, hφ, hφc, hφt, hφU, -⟩ := exists_isCellTube_simplex (l := 3) hT t rfl
    (isOpen_compl_singleton (x := p₀)) fun x hx h => hx.ne ((mem_singleton_iff.1 h) ▸ hp₀)
  obtain ⟨a, rfl⟩ : ∃ a, φ a = p₀ := by
    obtain h | ⟨a, -, ha⟩ := hφU (mem_simplex_iff_carrier_subset.2 hp₀.le)
    exacts [(h rfl).elim, ⟨a, ha⟩]
  obtain ⟨i, j, hij, hts⟩ := Finset.card_eq_two.1 t.2.2
  have hex : ∀ s : {s : T.Simplex 2 // t.1 ⊆ s.1}, ∃ k, i ≠ k ∧ j ≠ k ∧ {k, i, j} = s.1.1 := by
    rintro ⟨s, hs⟩
    obtain ⟨k, hk, hks⟩ := Finset.exists_eq_insert_iff.2 ⟨hs, by rw [t.2.2, s.2.2]⟩
    rw [hts] at hk hks
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact ⟨k, Ne.symm hk.1, Ne.symm hk.2, hks⟩
  choose k hik hjk hks using hex
  choose e F hF m hm hFk using fun s => exists_isHalfSheet hT hφ hij (hik s) (hjk s)
    (fun p hp => (hφt p).1 (hts ▸ hp)) (hp₀.trans hts) (hks s ▸ s.1.2.1)
  have he : Injective e := fun s s' h => by
    by_contra hs
    have h1 : k s ≠ k s' := fun h => hs (Subtype.ext (Subtype.ext (by rw [← hks, ← hks, h])))
    refine (hF s).ne hT hφ (hF s') (hm s) (hFk s) ?_ h
    filter_upwards [(hF s').mem] with q hq hq0
    exact (carrier_subset_iff.1 (mem_simplex_iff_carrier_subset.1 (hq hq0))).2 _
      (by simp [h1, (hik s).symm, (hjk s).symm])
  have hφ' := hφ.isLocalDiffeomorph.contMDiff.continuous
  obtain ⟨κ, hκ, hκO, hκ0, hκs, hκi, hκF⟩ := exists_linkShell hF he (O := {v | φ (a + v) ∈ O})
    ((hO.preimage (hφ'.comp (continuous_const_add a))).mem_nhds (by simpa using hp₀O))
  -- the orientation
  let B := Complex.orthonormalBasisOneI.repr
  let b : CellModel 2 2 ≃L[ℝ] ℂ × ℂ :=
    B.symm.toContinuousLinearEquiv.prodCongr B.symm.toContinuousLinearEquiv
  have hf : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) ((𝓡 1).prod (𝓡 3)) ∞
      fun p : CellModel 2 2 => a + κ ((b p).1, (b p).2) := by
    have h1 : ContDiff ℝ ∞ fun p : CellModel 2 2 => a + κ ((b p).1, (b p).2) :=
      contDiff_const.add (hκs.comp b.contDiff)
    have h2 := isLocalDiffeomorph_of_injective_fderiv (by simp) h1 fun p => by
      have h3 : HasFDerivAt (fun p : CellModel 2 2 => a + κ ((b p).1, (b p).2)) _ p :=
        ((hκs.differentiable (by simp) (b p)).hasFDerivAt.comp p b.hasFDerivAt).const_add a
      rw [h3.fderiv]
      exact (hκi (b p)).comp b.injective
    rwa [modelWithCornersSelf_prod, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod,
      ← chartedSpaceSelf_prod] at h2
  obtain ⟨r, hr⟩ := exists_isCellTube_comp two_pos
    (φ := fun p : CellModel 2 2 => φ (a + κ ((b p).1, (b p).2)))
    (fun p => (hf p).comp _ _ (hφ.isLocalDiffeomorph _)) fun p q h => b.injective (by
      have h1 := hκ.injective (add_left_cancel (hφ.injective h))
      exact Prod.ext (Prod.ext_iff.1 h1).1 (OnePoint.coe_injective (Prod.ext_iff.1 h1).2))
  let c : ℂ ≃ₗᵢ[ℝ] ℂ := B.trans (r.trans B.symm)
  have hφo : IsOpenEmbedding φ :=
    .of_continuous_injective_isOpenMap hφ' hφ.injective hφ.isLocalDiffeomorph.isOpenMap
  refine ⟨fun p => φ (a + κ (c p.1, p.2)), ⟨hφo.comp ((Homeomorph.addLeft a).isOpenEmbedding.comp
    (hκ.comp (c.toHomeomorph.isOpenEmbedding.prodMap IsOpenEmbedding.id))), ?_, ⟨φ, hφ, ?_⟩, ?_,
    fun s hs => ?_, fun s hs => ?_⟩, ?_⟩
  · have h1 : ∀ p : CellModel 2 2, c (B.symm p.1) = B.symm (r p.1) := fun p => by
      show B.symm (r (B (B.symm p.1))) = _
      rw [B.apply_symm_apply]
    simp only [B] at h1
    simp only [h1]
    exact hr
  · rintro _ ⟨p, rfl⟩
    exact mem_range_self _
  · rw [disjoint_left]
    rintro _ hx ⟨p, rfl⟩
    have h1 := Finset.eq_of_subset_of_card_le (hφc (a + κ (c p.1, p.2))) (hx.trans_eq t.2.2.symm)
    have h2 := (hφt _).1 (mem_simplex_iff_carrier_subset.2 h1.ge)
    have h3 := (hφt a).1 (mem_simplex_iff_carrier_subset.2 hp₀.le)
    rw [Prod.snd_add, h3, zero_add] at h2
    exact hκ0 _ h2
  · obtain ⟨y, hy, hyκ⟩ := hκF ⟨s, hs⟩
    refine ⟨y, hy, fun x z => ?_⟩
    have h1 := hyκ (c x) z
    rwa [hks] at h1
  · rw [disjoint_left]
    rintro _ hx ⟨p, rfl⟩
    exact hs ((hφc _).trans (mem_simplex_iff_carrier_subset.1 hx))
  · rintro _ ⟨p, rfl⟩
    exact hκO (mem_range_self _)

end HandleCalculus.Gompf
