/-
Diffeomorphisms which permute the spheres and carry a further sphere.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.Split
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.Turns

/-!
# Carrying spheres

Two families of spheres with ball pictures are carried to one another, in any order and with any
exchange of the faces, by a diffeomorphism preserving the orientation; for one family this
diffeomorphism carries a further sphere to any other one with the corresponding faces on its
sides.

## Main results

* `HandleCalculus.Calculus.exists_realise`: two pictures, in particular permutations.
* `HandleCalculus.Calculus.exists_carry`: with a further sphere.
-/

open Set Metric Filter Function Topology Module
open scoped Manifold ContDiff
open Canon (SphereThree)

noncomputable section

namespace HandleCalculus.Calculus

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The three-sphere is connected. -/
private theorem preconnectedSpace_sphereThree : PreconnectedSpace SphereThree :=
  Subtype.preconnectedSpace
    (isPreconnected_sphere (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)

/-- The permutation of the faces is injective. -/
theorem facePerm_injective {k : ℕ} (s : Equiv.Perm (Fin k)) (σ : Fin k → Bool) :
    Injective (facePerm s σ) := by
  rintro ⟨l, b⟩ ⟨l', b'⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  obtain rfl : l = l' := s.injective h1
  exact Prod.ext rfl (Bool.xor_left_inj.1 h2)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {k : ℕ}
  {o : Canon.ManifoldOrientation (𝓡 3) N} {c : Fin k → S2 × ℝ → N} {ι : N → SphereThree}
  {e : Fin k × Bool → E3 → SphereThree}

omit [T2Space N] in
/-- A parametrised ball read through an isometry. -/
private theorem isBall_comp (hι : IsBallPicture o c ι e) (q : Fin k × Bool) (A : E3 ≃ₗᵢ[ℝ] E3) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e q ∘ A) ∧ Injective (e q ∘ A) ∧
      range (e q ∘ A) ⊆ range (e q) :=
  ⟨fun u => IsLocalDiffeomorphAt.comp _ _
      (A.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph u)
      (hι.isLocalDiffeomorph_ball _ _),
    (hι.injective_ball q).comp A.injective, range_comp_subset_range _ _⟩

variable {c' : Fin k → S2 × ℝ → N} {ι' : N → SphereThree} {e' : Fin k × Bool → E3 → SphereThree}

omit [T2Space N] in
/-- The balls go to their images by an isotopy of the picture. -/
private theorem exists_ballMove (hc : IsSphereFamily c) (hι : IsBallPicture o c ι e)
    (hc' : IsSphereFamily c') (hι' : IsBallPicture o c' ι' e')
    (p : Orientation ℝ E3 (Fin (finrank ℝ E3))) (s : Equiv.Perm (Fin k)) (σ : Fin k → Bool) :
    ∃ (A : Fin k → E3 ≃ₗᵢ[ℝ] E3) (h : SphereThree → SphereThree),
      Canon.IsIsotopicToIdIn (𝓡 3) univ h ∧
      ∀ q, ∀ u ∈ closedBall (0 : E3) 1, h (e q u) = e' (facePerm s σ q) (A q.1 u) := by
  have := preconnectedSpace_sphereThree
  obtain ⟨A, hA⟩ := exists_turn hc hι hc' hι' p s σ
  obtain ⟨h, hh, hhe⟩ := exists_isIsotopicToIdIn_balls (p := p) isOpen_univ isPreconnected_univ
    hι.isLocalDiffeomorph_ball hι.injective_ball (fun _ => subset_univ _) hι.disjoint_ball
    (fun q => (isBall_comp hι' (facePerm s σ q) (A q.1)).1)
    (fun q => (isBall_comp hι' (facePerm s σ q) (A q.1)).2.1) (fun _ => subset_univ _)
    (fun q q' hqq => (hι'.disjoint_ball ((facePerm_injective s σ).ne hqq)).mono
      (isBall_comp hι' _ _).2.2 (isBall_comp hι' _ _).2.2)
    (fun q => by
      obtain ⟨o', -, h1, h2⟩ := exists_orientation_of_iff (Canon.ManifoldOrientation.sphere 3)
        (hι.isLocalDiffeomorph_ball q 0) ((isBall_comp hι' (facePerm s σ q) (A q.1)).1 0) (hA q 0)
      exact ⟨o', h1, h2⟩) 1
  exact ⟨A, h, hh, hhe⟩

/-- **Two pictures.** Two families of spheres with ball pictures for one orientation are carried
to one another in any order and with any exchange of the faces. -/
theorem exists_realise (hc : IsSphereFamily c) (hι : IsBallPicture o c ι e)
    (hc' : IsSphereFamily c') (hι' : IsBallPicture o c' ι' e')
    (s : Equiv.Perm (Fin k)) (σ : Fin k → Bool) :
    ∃ g : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, Canon.IsOrientationPreserving o o g ∧
      ∀ l, g '' core (c l) = core (c' (s l)) := by
  let p : Orientation ℝ E3 (Fin (finrank ℝ E3)) := (Module.finBasis ℝ _).orientation
  obtain ⟨A, h, hh, hhe⟩ := exists_ballMove hc hι hc' hι' p s σ
  obtain ⟨H, rfl⟩ := hh.exists_diffeomorph
  obtain ⟨g, hg, hgc, -⟩ := exists_gluing hc hι hc' hι' H
    hh.isCompactlyIsotopicToId.isOrientationPreserving s σ A (by norm_num : (1 / 2 : ℝ) < 1)
    fun l b => hhe (l, b)
  exact ⟨g, hg, hgc⟩

/-- **Carrying a sphere.** A permutation of the spheres and faces is realised by a diffeomorphism
which carries a sphere off the family to any one with the corresponding faces on its sides. -/
theorem exists_carry (hc : IsSphereFamily c) (hι : IsBallPicture o c ι e)
    (s : Equiv.Perm (Fin k)) (σ : Fin k → Bool) {cX cX' : S2 × ℝ → N} (hcX : IsSphereChart cX)
    (hcX' : IsSphereChart cX') (hd : ∀ l, Disjoint (core cX) (core (c l)))
    (hd' : ∀ l, Disjoint (core cX') (core (c l))) {J : Set (Fin k × Bool)} (hJ : J.Nonempty)
    (hJc : Jᶜ.Nonempty) (hs : HasSide c (core cX) J)
    (hs' : HasSide c (core cX') (facePerm s σ '' J)) :
    ∃ g : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N, Canon.IsOrientationPreserving o o g ∧
      (∀ l, g '' core (c l) = core (c (s l))) ∧ g '' core cX = core cX' := by
  classical
  have : IsManifold (𝓡 3) 1 SphereThree := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨R₁, P, Q, hR₁, hR₁', hPQ, hJP, hJQ⟩ :=
    hs.exists_split hc hι hcX.isCompact_core.isClosed hd
  obtain ⟨R₂, P', Q', hR₂, hR₂', hPQ', hJP', hJQ'⟩ :=
    hs'.exists_split hc hι hcX'.isCompact_core.isClosed hd'
  obtain ⟨d, hdc, hdX⟩ := exists_isSphereChart_picture hc hι hcX hd
  obtain ⟨d', hdc', hdX'⟩ := exists_isSphereChart_picture hc hι hcX' hd'
  let p : Orientation ℝ E3 (Fin (finrank ℝ E3)) := (Module.finBasis ℝ _).orientation
  obtain ⟨A, h₀, hh₀, hh₀e⟩ := exists_ballMove hc hι hc hι p s σ
  obtain ⟨H₀, rfl⟩ := hh₀.exists_diffeomorph
  set π := facePerm s σ
  have hπ : ∀ q, π q ∈ π '' J ↔ q ∈ J := fun q => (facePerm_injective s σ).mem_set_image
  set G : Fin k × Bool → E3 → SphereThree := fun q => e (π q) ∘ A q.1
  -- the balls near the faces, in both pictures
  set R := min R₁ R₂
  have hR : 1 / 2 < R := lt_min hR₁ hR₂
  set r := (1 / 2 + R) / 2
  have hr : r < R := by simp only [r]; linarith
  have hr' : 1 / 2 < r := by simp only [r]; linarith
  have hGball : ∀ q, ∀ u ∈ closedBall (0 : E3) R, G q u ∈ e (π q) '' closedBall 0 R₂ ∧
      H₀ (e q u) = G q u ∧ e q u ∈ e q '' closedBall 0 R₁ := fun q u hu => by
    have h1 : u ∈ closedBall (0 : E3) R₁ := closedBall_subset_closedBall (min_le_left _ _) hu
    have h2 : u ∈ closedBall (0 : E3) R₂ := closedBall_subset_closedBall (min_le_right _ _) hu
    exact ⟨mem_image_of_mem _ (by simpa using h2),
      hh₀e q u (closedBall_subset_closedBall hR₁' h1), mem_image_of_mem _ h1⟩
  -- the first sphere moved, then carried to the second
  have hc₁ : IsSphereChart (H₀ ∘ d) := hdc.comp_diffeomorph H₀
  have hcore₁ : core (H₀ ∘ d) = H₀ '' (ι '' core cX) := by
    rw [← hdX, core, core, ← range_comp]
    rfl
  obtain ⟨q₁, hq₁⟩ := hJ
  obtain ⟨q₀, hq₀⟩ := hJc
  have h0R : (0 : E3) ∈ closedBall (0 : E3) R := mem_closedBall_self (by linarith)
  obtain ⟨hP'c, hQ'c, f, hf, hfX, hfP, hfQ⟩ := exists_isIsotopicToIdIn_sides hc₁ hdc'
    (A := H₀ '' P) (B := H₀ '' Q) (hcore₁ ▸ hPQ.image H₀.toHomeomorph) (hdX' ▸ hPQ')
    ⟨_, mem_image_of_mem _ (hJP q₁ hq₁ (hGball q₁ 0 h0R).2.2)⟩
    ⟨_, hJP' _ ((hπ q₁).2 hq₁) (hGball q₁ 0 h0R).1⟩ (p := G q₀ 0)
    ⟨_, hJQ q₀ hq₀ (hGball q₀ 0 h0R).2.2, (hGball q₀ 0 h0R).2.1⟩
    (hJQ' _ (fun h => hq₀ ((hπ q₀).1 h)) (hGball q₀ 0 h0R).1)
  -- a copy of space inside the small ball
  obtain ⟨b, R₀, hb, hbi, hbR, hbr, -⟩ := exists_shrunk_ball (e := id)
    (Diffeomorph.refl (𝓡 3) E3 ∞).isLocalDiffeomorph injective_id (show 0 < R by linarith) hr
  rw [image_id] at hbR hbr
  have hGb : ∀ q, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (G q ∘ b) := fun q u =>
    IsLocalDiffeomorphAt.comp _ _ (hb u) ((isBall_comp hι (π q) (A q.1)).1 _)
  have hGbi : ∀ q, Injective (G q ∘ b) := fun q => (isBall_comp hι (π q) (A q.1)).2.1.comp hbi
  have hfGb : ∀ q, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (f ∘ G q ∘ b) := fun q u =>
    IsLocalDiffeomorphAt.comp _ _ (hGb q u) (f.isLocalDiffeomorph _)
  have hGbd : Pairwise fun q q' => Disjoint (range (G q ∘ b)) (range (G q' ∘ b)) :=
    fun q q' hqq => (hι.disjoint_ball ((facePerm_injective s σ).ne hqq)).mono
      ((range_comp_subset_range _ _).trans (isBall_comp hι _ _).2.2)
      ((range_comp_subset_range _ _).trans (isBall_comp hι _ _).2.2)
  have hin : ∀ q w, (q ∈ J → G q (b w) ∈ P' ∧ f (G q (b w)) ∈ P') ∧
      (q ∉ J → G q (b w) ∈ Q' ∧ f (G q (b w)) ∈ Q') := fun q w => by
    obtain ⟨h1, h2, h3⟩ := hGball q (b w) (hbR (mem_range_self w))
    refine ⟨fun hq => ⟨hJP' _ ((hπ q).2 hq) h1, hfP.subset (mem_image_of_mem f ?_)⟩,
      fun hq => ⟨hJQ' _ (fun h => hq ((hπ q).1 h)) h1, hfQ.subset (mem_image_of_mem f ?_)⟩⟩
    · exact h2 ▸ mem_image_of_mem H₀ (hJP q hq h3)
    · exact h2 ▸ mem_image_of_mem H₀ (hJQ q hq h3)
  have ho : ∀ q, ∃ o' : Canon.ManifoldOrientation (𝓡 3) SphereThree,
      Canon.PreservesOrientationAt (Canon.ManifoldOrientation.ofVectorSpace p) o' (f ∘ G q ∘ b) 0 ∧
      Canon.PreservesOrientationAt (Canon.ManifoldOrientation.ofVectorSpace p) o' (G q ∘ b) 0 :=
    fun q => by
      obtain ⟨o', h1, h2⟩ := exists_orientation_ball (Canon.ManifoldOrientation.sphere 3) p
        (hGb q 0) (f.mdifferentiable (by simp) _)
        (hf.isCompactlyIsotopicToId.isOrientationPreserving _)
      exact ⟨o', h2, h1⟩
  obtain ⟨gP, hgP, hgPe⟩ := exists_isIsotopicToIdIn_balls (ι := {q // q ∈ J}) hPQ'.isOpen_left hP'c
    (e := fun q => f ∘ G q ∘ b) (fun q => hfGb q) (fun q => f.injective.comp (hGbi q))
    (fun q => by rintro _ ⟨w, rfl⟩; exact ((hin q w).1 q.2).2)
    (fun q q' hqq => by
      show Disjoint (range (f ∘ (G q ∘ b))) (range (f ∘ (G q' ∘ b)))
      rw [range_comp f, range_comp f]
      exact disjoint_image_of_injective f.injective (hGbd (Subtype.val_injective.ne hqq)))
    (e' := fun q => G q ∘ b) (fun q => hGb q) (fun q => hGbi q)
    (fun q => by rintro _ ⟨w, rfl⟩; exact ((hin q w).1 q.2).1)
    (fun q q' hqq => hGbd (Subtype.val_injective.ne hqq)) (fun q => ho q) R₀
  obtain ⟨gQ, hgQ, hgQe⟩ := exists_isIsotopicToIdIn_balls (ι := {q // q ∉ J}) hPQ'.isOpen_right hQ'c
    (e := fun q => f ∘ G q ∘ b) (fun q => hfGb q) (fun q => f.injective.comp (hGbi q))
    (fun q => by rintro _ ⟨w, rfl⟩; exact ((hin q w).2 q.2).2)
    (fun q q' hqq => by
      show Disjoint (range (f ∘ (G q ∘ b))) (range (f ∘ (G q' ∘ b)))
      rw [range_comp f, range_comp f]
      exact disjoint_image_of_injective f.injective (hGbd (Subtype.val_injective.ne hqq)))
    (e' := fun q => G q ∘ b) (fun q => hGb q) (fun q => hGbi q)
    (fun q => by rintro _ ⟨w, rfl⟩; exact ((hin q w).2 q.2).1)
    (fun q q' hqq => hGbd (Subtype.val_injective.ne hqq)) (fun q => ho q) R₀
  -- the diffeomorphism of the picture
  have hiso : Canon.IsIsotopicToIdIn (𝓡 3) univ ((gQ ∘ gP) ∘ f ∘ H₀) :=
    ((hgQ.mono (subset_univ _)).comp (hgP.mono (subset_univ _))).comp (hf.comp hh₀)
  obtain ⟨H, hH⟩ := hiso.exists_diffeomorph
  have hHe : ∀ l b', ∀ u ∈ closedBall (0 : E3) r, H (e (l, b') u) = e (π (l, b')) (A l u) := by
    intro l b' u hu
    obtain ⟨w, hw, rfl⟩ := hbr hu
    obtain ⟨-, h2, -⟩ := hGball (l, b') (b w) (closedBall_subset_closedBall hr.le hu)
    rw [hH]
    show gQ (gP (f (H₀ (e (l, b') (b w))))) = G (l, b') (b w)
    rw [h2]
    by_cases hq : (l, b') ∈ J
    · rw [show gP (f (G (l, b') (b w))) = G (l, b') (b w) from hgPe ⟨_, hq⟩ w hw]
      exact hgQ.apply_of_notMem (disjoint_left.1 hPQ'.disjoint ((hin _ w).1 hq).1)
    · rw [hgP.apply_of_notMem (disjoint_right.1 hPQ'.disjoint ((hin _ w).2 hq).2)]
      exact hgQe ⟨_, hq⟩ w hw
  have hHX : H '' (ι '' core cX) = ι '' core cX' := by
    rw [hH, image_comp, image_comp f, ← hcore₁, hfX, hdX']
    refine (image_congr fun y hy => ?_).trans (image_id _)
    have hy' : y ∉ P' ∧ y ∉ Q' := not_or.1 fun h => hPQ'.union_eq.subset h hy
    show gQ (gP y) = y
    rw [hgP.apply_of_notMem hy'.1, hgQ.apply_of_notMem hy'.2]
  obtain ⟨g, hg, hgc, hgo⟩ := exists_gluing hc hι hc hι H
    (hH ▸ hiso.isCompactlyIsotopicToId.isOrientationPreserving) s σ A hr' hHe
  refine ⟨g, hg, hgc, ?_⟩
  have hC : ∀ {cY : S2 × ℝ → N}, (∀ l, Disjoint (core cY) (core (c l))) →
      core cY ⊆ (⋃ l, core (c l))ᶜ := fun hY x hx h => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hY l) hx hl
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hgx, hιgx⟩ := hgo x (hC hd hx)
    obtain ⟨y, hy, hye⟩ := hHX.subset (mem_image_of_mem H (mem_image_of_mem ι hx))
    exact hι.injOn (hC hd' hy) hgx (hye.trans hιgx.symm) ▸ hy
  · obtain ⟨_, ⟨x, hx, rfl⟩, hxe⟩ := hHX.symm.subset (mem_image_of_mem ι hy)
    obtain ⟨hgx, hιgx⟩ := hgo x (hC hd hx)
    exact ⟨x, hx, hι.injOn hgx (hC hd' hy) (hιgx.trans hxe)⟩

end HandleCalculus.Calculus

end
