/-
Tubes with non-separating core curves cut a surface with one boundary circle to a planar domain.
-/
import Canon.Lemmas.Knot.AlexanderOne.CompressDisc
import Canon.Lemmas.Knot.AlexanderOne.Proofs.PlanarCut

/-!
# Tubes that cut a surface to a planar domain

For a surface of type `(g, 1, 0)` with `g` disjoint tubes whose core curves do not separate it,
the hypothesis of `TopManifold.Compression.isSliceDisc_compressed` holds.

## Main results

* `TopManifold.Compression.isOfType_diff_bands`
-/

open Set Metric Topology

namespace TopManifold.Compression

/-- **Tubes with non-separating curves.**  If `F` has type `(g, 1, 0)` and the `g` core curves of
disjoint tubes do not separate it, then `F` without the bands has type `(0, 2 g + 1, 0)`. -/
theorem isOfType_diff_bands {M : Type*} [TopologicalSpace M] {g : ℕ} {F : Set M}
    {e : Fin g → OpenPartialHomeomorph Coords M} (he : ∀ i, IsTube (e i) F)
    (hd : Pairwise fun i j => Disjoint (e i).target (e j).target)
    (hS : Surface.IsOfType F g 1 0)
    (hc : IsConnected (F \ ⋃ i, e i ''
      (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ (({0} : Set ℝ) ×ˢ ({0} : Set ℝ))))) :
    Surface.IsOfType ↥(F \ ⋃ i, e i '' modelBand) 0 (2 * g + 1) 0 := by
  let m : Circle × ℝ → Coords := fun p => (Surface.circlePlane p.1, p.2, 0)
  have hm : ∀ p, m p ∈ modelAnnulus := fun p => ⟨Surface.norm_circlePlane p.1, rfl⟩
  have hdom : ∀ p, m p ∈ tubeDomain := fun p =>
    mem_tubeDomain_iff.2 (by simp [m, Surface.norm_circlePlane])
  have hsrc : ∀ i p, m p ∈ (e i).source := fun i p => (he i).source_eq.symm ▸ hdom p
  have hsurj : ∀ q ∈ modelAnnulus, ∃ p, m p = q := by
    rintro ⟨v, s, t⟩ ⟨hv, rfl : t = 0⟩
    obtain ⟨z, rfl⟩ : v ∈ range Surface.circlePlane := by
      rw [Surface.range_circlePlane]
      exact mem_sphere_zero_iff_norm.2 hv
    exact ⟨(z, s), rfl⟩
  let A : Fin g → Circle × ℝ → F := fun i p =>
    ⟨e i (m p), ((he i).mem_iff _ (hdom p)).2 (hm p)⟩
  have hmemb : IsEmbedding m :=
    ((Surface.continuous_circlePlane.isClosedEmbedding
      Surface.injective_circlePlane).isEmbedding.prodMap (isEmbedding_prodMkLeft 0))
  have hA : ∀ i, IsOpenEmbedding (A i) := by
    intro i
    refine ⟨IsEmbedding.codRestrict ?_ _ fun p => ((he i).mem_iff _ (hdom p)).2 (hm p), ?_⟩
    · exact (e i).isOpenEmbedding_restrict.isEmbedding.comp (hmemb.codRestrict _ (hsrc i))
    · have : range (A i) = Subtype.val ⁻¹' (e i).target := by
        ext y
        refine ⟨?_, fun hy => ?_⟩
        · rintro ⟨p, rfl⟩
          exact (e i).map_source (hsrc i p)
        · have hy' := (e i).map_target hy
          rw [(he i).source_eq] at hy'
          have hq := ((he i).mem_iff _ hy').1 (by rw [(e i).right_inv hy]; exact y.2)
          obtain ⟨p, hp⟩ := hsurj _ hq
          exact ⟨p, Subtype.ext (by rw [show (A i p : M) = e i (m p) from rfl, hp,
            (e i).right_inv hy])⟩
      rw [this]
      exact (e i).open_target.preimage continuous_subtype_val
  have hAd : Pairwise fun i j => Disjoint (range (A i)) (range (A j)) := fun i j hij => by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact disjoint_left.1 (hd hij) ((e i).map_source (hsrc i p))
      ((show e j (m q) = e i (m p) from congrArg Subtype.val hq) ▸ (e j).map_source (hsrc j q))
  have key : ∀ (K : Set ℝ) (x : F),
      x ∈ ⋃ i, A i '' (univ ×ˢ K) ↔
        (x : M) ∈ ⋃ i, e i '' {q | ‖q.1‖ = 1 ∧ q.2.1 ∈ K ∧ q.2.2 = 0} := by
    intro K x
    simp only [mem_iUnion]
    refine exists_congr fun i => ⟨?_, ?_⟩
    · rintro ⟨p, ⟨-, hp⟩, rfl⟩
      exact ⟨m p, ⟨(hm p).1, hp, rfl⟩, rfl⟩
    · rintro ⟨q, ⟨h1, h2, h3⟩, hq⟩
      obtain ⟨p, rfl⟩ := hsurj q ⟨h1, h3⟩
      exact ⟨p, ⟨mem_univ _, h2⟩, Subtype.ext hq⟩
  have hcore : {q : Coords | ‖q.1‖ = 1 ∧ q.2.1 ∈ ({0} : Set ℝ) ∧ q.2.2 = 0} =
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ (({0} : Set ℝ) ×ˢ ({0} : Set ℝ)) := by
    ext q
    simp [Prod.ext_iff]
  have hc' : IsConnected (⋃ i, A i '' (univ ×ˢ {(0 : ℝ)}))ᶜ := by
    have himg : Subtype.val '' (⋃ i, A i '' (univ ×ˢ {(0 : ℝ)}))ᶜ = F \ ⋃ i, e i ''
        (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ×ˢ (({0} : Set ℝ) ×ˢ ({0} : Set ℝ))) := by
      ext y
      rw [← hcore]
      exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ ⟨x.2, fun h => hx ((key _ x).2 h)⟩,
        fun ⟨hy, hy'⟩ => ⟨⟨y, hy⟩, fun h => hy' ((key _ _).1 h), rfl⟩⟩
    refine ⟨?_, IsInducing.subtypeVal.isPreconnected_image.1 (himg ▸ hc.isPreconnected)⟩
    exact image_nonempty.1 (himg ▸ hc.nonempty)
  refine (hS.isOfType_compl_bands hA hAd hc').of_homeomorph
    { toFun := fun x => ⟨x.1, x.1.2, fun h => x.2 ((key _ x.1).2 h)⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, fun h => y.2.2 ((key _ _).1 h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

end TopManifold.Compression
