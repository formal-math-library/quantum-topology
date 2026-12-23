/-
Orientations of the balls of a picture.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.BallMoves
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.Realise

/-!
# Turning balls

When the faces of one sphere of a picture go to those of one sphere, one isometry of space makes
both comparisons of the balls preserve the orientation: the comparison is read off a map of the
collar of the one sphere to that of the other, and the collar is connected.

## Main results

* `HandleCalculus.Calculus.exists_turn`: the isometry.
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

variable {F : Type*} [TopologicalSpace F] [ChartedSpace E3 F] [IsManifold (𝓡 3) ∞ F]

/-- Where two parametrised balls agree about one orientation, they agree about some orientation. -/
theorem exists_orientation_of_iff (o : Canon.ManifoldOrientation (𝓡 3) F)
    {p : Orientation ℝ E3 (Fin (finrank ℝ E3))} {e e' : E3 → F} {u : E3}
    (he : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e u) (he' : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e' u)
    (h : Canon.PreservesOrientationAt (Canon.ManifoldOrientation.ofVectorSpace p) o e u ↔
      Canon.PreservesOrientationAt (Canon.ManifoldOrientation.ofVectorSpace p) o e' u) :
    ∃ o' : Canon.ManifoldOrientation (𝓡 3) F, (o' = o ∨ o' = -o) ∧
      Canon.PreservesOrientationAt (Canon.ManifoldOrientation.ofVectorSpace p) o' e u ∧
      Canon.PreservesOrientationAt (Canon.ManifoldOrientation.ofVectorSpace p) o' e' u := by
  have : IsManifold (𝓡 3) 1 F := IsManifold.of_le (n := ∞) (by simp)
  rcases Canon.preservesOrientationAt_or_neg (o := Canon.ManifoldOrientation.ofVectorSpace p)
    (o' := o) (Canon.bijective_differential he (by simp)) with h1 | h1
  · exact ⟨o, Or.inl rfl, h1, h.1 h1⟩
  · exact ⟨-o, Or.inr rfl, h1, (Canon.preservesOrientationAt_or_neg
      (Canon.bijective_differential he' (by simp))).resolve_left fun h2 => Canon.PreservesOrientationAt.not_neg (h.2 h2) h1⟩

/-- On space a local diffeomorphism preserves the orientation everywhere if it does at one
point. -/
theorem preservesOrientationAt_iff_apply {o : Canon.ManifoldOrientation (𝓡 3) F}
    {p : Orientation ℝ E3 (Fin (finrank ℝ E3))} {g : E3 → F}
    (hg : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ g) (u v : E3) :
    Canon.PreservesOrientationAt (Canon.ManifoldOrientation.ofVectorSpace p) o g u ↔
      Canon.PreservesOrientationAt (Canon.ManifoldOrientation.ofVectorSpace p) o g v := by
  have : IsManifold (𝓡 3) 1 F := IsManifold.of_le (n := ∞) (by simp)
  have h : ∀ a b, Canon.PreservesOrientationAt (Canon.ManifoldOrientation.ofVectorSpace p) o g a →
      Canon.PreservesOrientationAt (Canon.ManifoldOrientation.ofVectorSpace p) o g b := fun a b h =>
    Canon.PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun y _ => (hg y).contMDiffAt.of_le (by simp))
      (fun y _ => Canon.bijective_differential (hg y) (by simp)) (mem_univ a) h (mem_univ b)
  exact ⟨h u v, h v u⟩

/-- Two parametrised balls agree about an orientation exactly when the comparison between them
preserves it. -/
theorem preservesOrientationAt_comparison {o : Canon.ManifoldOrientation (𝓡 3) F}
    {p : Orientation ℝ E3 (Fin (finrank ℝ E3))} {f g : E3 → F}
    (hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f) (hfi : Injective f)
    (hg : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ g) (u : E3) :
    Canon.PreservesOrientationAt o o (g ∘ invFunOn f univ) (f u) ↔
      (Canon.PreservesOrientationAt (Canon.ManifoldOrientation.ofVectorSpace p) o f u ↔
        Canon.PreservesOrientationAt (Canon.ManifoldOrientation.ofVectorSpace p) o g u) := by
  have : IsManifold (𝓡 3) 1 F := IsManifold.of_le (n := ∞) (by simp)
  set P := Canon.ManifoldOrientation.ofVectorSpace p
  have hK : MDifferentiableAt (𝓡 3) (𝓡 3) (g ∘ invFunOn f univ) (f u) :=
    (IsLocalDiffeomorphAt.comp _ _
      (isLocalDiffeomorphAt_invFunOn isOpen_univ hfi.injOn (mem_univ u) (hf u))
      (hg _)).mdifferentiableAt (by simp)
  have hfd := (hf u).mdifferentiableAt (n := ∞) (by simp)
  have he : g =ᶠ[𝓝 u] (g ∘ invFunOn f univ) ∘ f := Eventually.of_forall fun z =>
    congrArg g (hfi.injOn.leftInvOn_invFunOn (mem_univ z)).symm
  constructor
  · intro h
    exact ⟨fun h1 => (h.comp h1 hK hfd).congr he,
      fun h1 => h.of_comp_left (h1.congr he.symm) hK hfd⟩
  · intro h
    rcases Canon.preservesOrientationAt_or_neg (o := P) (o' := o)
      (Canon.bijective_differential (hf u) (by simp)) with h1 | h1
    · exact h1.of_comp_right ((h.1 h1).congr he.symm) hK hfd
    · have h2 : Canon.PreservesOrientationAt P (-o) g u :=
        (Canon.preservesOrientationAt_or_neg
          (Canon.bijective_differential (hg u) (by simp))).resolve_left fun h3 =>
            Canon.PreservesOrientationAt.not_neg (h.2 h3) h1
      exact Canon.preservesOrientationAt_neg_neg_iff.1 (h1.of_comp_right (h2.congr he.symm) hK hfd)

/-- The sign of a face changes with the side. -/
theorem faceSign_xor (b σ : Bool) :
    (bif σ then -1 else 1 : ℝ) * faceSign b = faceSign (xor b σ) := by
  cases b <;> cases σ <;> simp [faceSign]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {k : ℕ}
  {o : Canon.ManifoldOrientation (𝓡 3) N} {c : Fin k → S2 × ℝ → N} {ι : N → SphereThree}
  {e : Fin k × Bool → E3 → SphereThree}

/-- **Turning balls.** Isometries which make the balls of the permuted faces agree with the
balls. -/
theorem exists_turn (hc : IsSphereFamily c) (hι : IsBallPicture o c ι e)
    {c' : Fin k → S2 × ℝ → N} {ι' : N → SphereThree} {e' : Fin k × Bool → E3 → SphereThree}
    (hc' : IsSphereFamily c') (hι' : IsBallPicture o c' ι' e')
    (p : Orientation ℝ E3 (Fin (finrank ℝ E3))) (s : Equiv.Perm (Fin k)) (σ : Fin k → Bool) :
    ∃ A : Fin k → E3 ≃ₗᵢ[ℝ] E3, ∀ q u,
      Canon.PreservesOrientationAt (Canon.ManifoldOrientation.ofVectorSpace p)
          (Canon.ManifoldOrientation.sphere 3) (e q) u ↔
        Canon.PreservesOrientationAt (Canon.ManifoldOrientation.ofVectorSpace p)
          (Canon.ManifoldOrientation.sphere 3) (e' (facePerm s σ q) ∘ A q.1) u := by
  have : IsManifold (𝓡 3) 1 N := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold (𝓡 3) 1 SphereThree := IsManifold.of_le (n := ∞) (by simp)
  set P := Canon.ManifoldOrientation.ofVectorSpace p
  set std := Canon.ManifoldOrientation.sphere 3
  have hchoice : ∀ l, ∃ A : E3 ≃ₗᵢ[ℝ] E3,
      Canon.PreservesOrientationAt P std (e (l, true)) 0 ↔
        Canon.PreservesOrientationAt P std (e' (facePerm s σ (l, true)) ∘ A) 0 := fun l => by
    rcases Canon.preservesOrientationAt_or_neg (o := P) (o' := std)
      (Canon.bijective_differential (hι.isLocalDiffeomorph_ball (l, true) 0) (by simp)) with h | h
    · obtain ⟨A, -, hA⟩ :=
        exists_oriented_reparam std p (hι'.isLocalDiffeomorph_ball (facePerm s σ (l, true)) 0)
      exact ⟨A, fun _ => hA, fun _ => h⟩
    · obtain ⟨A, -, hA⟩ :=
        exists_oriented_reparam (-std) p (hι'.isLocalDiffeomorph_ball (facePerm s σ (l, true)) 0)
      exact ⟨A, fun h' => absurd h (Canon.PreservesOrientationAt.not_neg h'),
        fun h' => absurd hA (Canon.PreservesOrientationAt.not_neg h')⟩
  choose A hA using hchoice
  refine ⟨A, ?_⟩
  have hG : ∀ q, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e' (facePerm s σ q) ∘ A q.1) := fun q u =>
    IsLocalDiffeomorphAt.comp _ _
      ((A q.1).toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph u)
      (hι'.isLocalDiffeomorph_ball _ _)
  suffices h0 : ∀ q, Canon.PreservesOrientationAt P std (e q) 0 ↔
      Canon.PreservesOrientationAt P std (e' (facePerm s σ q) ∘ A q.1) 0 from fun q u =>
    ((preservesOrientationAt_iff_apply (hι.isLocalDiffeomorph_ball q) u 0).trans (h0 q)).trans
      (preservesOrientationAt_iff_apply (hG q) 0 u)
  rintro ⟨l, b⟩
  cases b
  swap
  · exact hA l
  obtain ⟨v₀⟩ : Nonempty S2 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have : Nonempty (S2 × ℝ) := ⟨(v₀, 0)⟩
  let T : N → N := c' (s l) ∘ collarTurn (A l) (σ l) ∘ invFun (c l)
  let r₀ : ℝ := 3 / 4
  let x : Bool → N := fun b => c l (v₀, faceSign b * (r₀ - 1 / 2))
  have hinv : ∀ w, invFun (c l) (c l w) = w := leftInverse_invFun (hc.isSphereChart l).injective
  have hT : ∀ z, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ T (c l z) := fun z => by
    let θ : (S2 × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), (𝓡 2).prod 𝓘(ℝ, ℝ)⟯ (S2 × ℝ) :=
      { toFun := collarTurn (A l) (σ l)
        invFun := collarTurn (A l).symm (σ l)
        left_inv := collarTurn_symm (A l) (σ l)
        right_inv := fun w => by simpa using collarTurn_symm (A l).symm (σ l) w
        contMDiff_toFun := contMDiff_collarTurn _ _
        contMDiff_invFun := contMDiff_collarTurn _ _ }
    refine IsLocalDiffeomorphAt.comp _ _ ?_ ((hc'.isSphereChart (s l)).isLocalDiffeomorph _)
    refine IsLocalDiffeomorphAt.comp _ _ ((hc.isSphereChart l).isLocalDiffeomorphAt_invFun z) ?_
    exact θ.isLocalDiffeomorph _
  have hconst : ∀ b b', Canon.PreservesOrientationAt o o T (x b) →
      Canon.PreservesOrientationAt o o T (x b') := fun b b' h =>
    Canon.PreservesOrientationAt.of_isPreconnected (s := range (c l))
      (isPreconnected_range (hc.isSphereChart l).isOpenEmbedding.continuous)
      (by rintro _ ⟨z, rfl⟩; exact (hT z).contMDiffAt.of_le (by simp))
      (by rintro _ ⟨z, rfl⟩; exact Canon.bijective_differential (hT z) (by simp))
      (mem_range_self _) h (mem_range_self _)
  have hside : ∀ b, Canon.PreservesOrientationAt o o T (x b) ↔
      (Canon.PreservesOrientationAt P std (e (l, b)) 0 ↔
        Canon.PreservesOrientationAt P std (e' (facePerm s σ (l, b)) ∘ A l) 0) := by
    intro b
    set G := e' (facePerm s σ (l, b)) ∘ A l
    set W : Set N := c l '' univ ×ˢ ((fun r => faceSign b * (r - 1 / 2)) '' Ioo (1 / 2) 1)
    have hsign : faceSign b * faceSign b = 1 := by cases b <;> simp [faceSign]
    have hW : W ∈ 𝓝 (x b) := by
      refine ((hc.isSphereChart l).isOpenEmbedding.isOpenMap _ (isOpen_univ.prod ?_)).mem_nhds
        (mem_image_of_mem _ ⟨mem_univ _, mem_image_of_mem _ ⟨by norm_num [r₀], by norm_num [r₀]⟩⟩)
      have : (fun r => faceSign b * (r - 1 / 2)) '' Ioo (1 / 2 : ℝ) 1 =
          (fun t => faceSign b * t + 1 / 2) ⁻¹' Ioo (1 / 2 : ℝ) 1 := by
        ext t
        constructor
        · rintro ⟨r, hr, rfl⟩
          show faceSign b * (faceSign b * (r - 1 / 2)) + 1 / 2 ∈ Ioo (1 / 2 : ℝ) 1
          rw [← mul_assoc, hsign]
          simpa using hr
        · intro ht
          exact ⟨_, ht, by show faceSign b * _ = t; rw [add_sub_cancel_right, ← mul_assoc, hsign,
            one_mul]⟩
      rw [this]
      exact isOpen_Ioo.preimage (by fun_prop)
    have hW' : ∀ z ∈ W, z ∈ (⋃ l, core (c l))ᶜ ∧ T z ∈ (⋃ l, core (c' l))ᶜ ∧
        ι' (T z) = (G ∘ invFunOn (e (l, b)) univ) (ι z) := by
      rintro _ ⟨⟨w, _⟩, ⟨-, r, hr, rfl⟩, rfl⟩
      have hmem : ∀ {f : Fin k → S2 × ℝ → N}, IsSphereFamily f → ∀ m v, ∀ t : ℝ, t ≠ 0 →
          f m (v, t) ∈ (⋃ l, core (f l))ᶜ := fun {f} hf m v t ht h => by
        obtain ⟨l', hl'⟩ := mem_iUnion.1 h
        by_cases he : l' = m
        · subst he; exact notMem_core (hf.isSphereChart _).injective ht hl'
        · obtain ⟨u, hu⟩ := hl'
          exact disjoint_left.1 (hf.disjoint he) (mem_range_self (u, (0 : ℝ))) ⟨(v, t), hu.symm⟩
      have hne : ∀ b', faceSign b' * (r - 1 / 2) ≠ 0 := fun b' =>
        mul_ne_zero (by cases b' <;> simp [faceSign]) (by linarith [hr.1])
      have hTz : T (c l (w, faceSign b * (r - 1 / 2))) = c' (s l) (Canon.sphereIsometryMap (A l) w,
          faceSign (xor b (σ l)) * (r - 1 / 2)) := by
        show c' (s l) (collarTurn (A l) (σ l) (invFun (c l) _)) = _
        rw [hinv, collarTurn, ← mul_assoc, faceSign_xor]
      refine ⟨hmem hc _ _ _ (hne b), hTz ▸ hmem hc' _ _ _ (hne _), ?_⟩
      rw [hTz, hι'.apply_face _ _ _ r hr.1 hr.2, hι.apply_face _ _ _ r hr.1 hr.2, comp_apply,
        (hι.injective_ball _).injOn.leftInvOn_invFunOn (mem_univ _)]
      show e' (s l, _) _ = e' (facePerm s σ (l, b)) (A l _)
      rw [map_smul]
      rfl
    obtain ⟨hx, hTx, hιTx⟩ := hW' _ (mem_of_mem_nhds hW)
    have hιx : ι (x b) = e (l, b) (r₀ • (v₀ : E3)) :=
      hι.apply_face l b v₀ r₀ (by norm_num [r₀]) (by norm_num [r₀])
    have hev : ι' ∘ T =ᶠ[𝓝 (x b)] (G ∘ invFunOn (e (l, b)) univ) ∘ ι :=
      eventually_of_mem hW fun z hz => (hW' z hz).2.2
    have hTd := (hT (v₀, faceSign b * (r₀ - 1 / 2))).mdifferentiableAt (n := ∞) (by simp)
    have hιd := hι.isLocalDiffeomorphAt
    have hKd : MDifferentiableAt (𝓡 3) (𝓡 3) (G ∘ invFunOn (e (l, b)) univ) (ι (x b)) := by
      rw [hιx]
      exact (IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorphAt_invFunOn isOpen_univ
        (hι.injective_ball _).injOn (mem_univ _) (hι.isLocalDiffeomorph_ball _ _))
        (hG (l, b) _)).mdifferentiableAt (by simp)
    rw [preservesOrientationAt_iff_apply (hι.isLocalDiffeomorph_ball _) 0 (r₀ • (v₀ : E3)),
      preservesOrientationAt_iff_apply (hG (l, b)) 0 (r₀ • (v₀ : E3)),
      ← preservesOrientationAt_comparison (hι.isLocalDiffeomorph_ball _) (hι.injective_ball _)
        (hG (l, b)) (r₀ • (v₀ : E3)), ← hιx]
    constructor
    · intro h
      exact Canon.PreservesOrientationAt.of_comp_right (hι.preserves _ hx)
        ((Canon.PreservesOrientationAt.comp (hι'.preserves _ hTx) h
          ((hι'.isLocalDiffeomorphAt _ hTx).mdifferentiableAt (by simp)) hTd).congr hev.symm) hKd
        ((hιd _ hx).mdifferentiableAt (by simp))
    · intro h
      exact Canon.PreservesOrientationAt.of_comp_left (hι'.preserves _ hTx)
        ((Canon.PreservesOrientationAt.comp h (hι.preserves _ hx) hKd
          ((hιd _ hx).mdifferentiableAt (by simp))).congr hev)
        ((hι'.isLocalDiffeomorphAt _ hTx).mdifferentiableAt (by simp)) hTd
  exact (hside false).1 (hconst true false ((hside true).2 (hA l)))

end HandleCalculus.Calculus

end
