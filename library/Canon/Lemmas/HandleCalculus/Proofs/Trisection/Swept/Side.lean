/-
The good side in the level of a swept piece.
-/
import Canon.Lemmas.HandleCalculus.Proofs.PieceSplitting.FaceMap
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.Moving
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Swept.LevelFaces
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Swept.Transfer
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph

/-!
# The good side in the level

Let the pieces of a wall system be a trisection and let tubes in the boundary of the model of the
second piece, with a good side read as the face with the first piece, be mapped onto tubes in the
level of the second wall.  In a copy of that level the side below the first wall is a good side of
the tubes.

## Main results

* `HandleCalculus.Trisect.exists_transferMap`: two parametrisations give a map of neighbourhoods;
* `HandleCalculus.Trisect.IsWallSystem.exists_levelCopy_isGoodSide`: the good side.
-/

noncomputable section

open Set Filter Function Metric Canon HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

open PieceSplitting

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The points where a map is a local diffeomorphism form an open set. -/
theorem isOpen_setOf_isLocalDiffeomorphAt {C : Type*} [TopologicalSpace C] [ChartedSpace E3 C]
    {F : E3 → C} : IsOpen {x | IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F x} :=
  isOpen_iff_mem_nhds.2 fun _ ⟨Φ, hx, he⟩ => mem_of_superset (Φ.open_source.mem_nhds hx)
    fun _ hy => ⟨Φ, hy, he⟩

/-- A map which is injective and a local diffeomorphism on a compact set is injective on a
neighbourhood of it. -/
theorem exists_isOpen_injOn {C : Type*} [TopologicalSpace C] [T2Space C] [ChartedSpace E3 C]
    {F : E3 → C} {H : Set E3} (hH : IsCompact H) (hF : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ F H)
    (hFi : InjOn F H) : ∃ O, IsOpen O ∧ H ⊆ O ∧ InjOn F O :=
  hFi.exists_isOpen_superset hH (fun x hx => (hF ⟨x, hx⟩).contMDiffAt.continuousAt) fun x hx => by
    obtain ⟨Φ, hxΦ, he⟩ := hF ⟨x, hx⟩
    exact ⟨Φ.source, Φ.open_source.mem_nhds hxΦ,
      fun a ha b hb e => Φ.toPartialEquiv.injOn ha hb ((he ha).symm.trans (e.trans (he hb)))⟩

/-- Two parametrisations of compact domains are joined by a local diffeomorphism of a neighbourhood
of the image of the first. -/
theorem exists_transferMap {A B : Type*} [TopologicalSpace A] [T2Space A] [ChartedSpace E3 A]
    [TopologicalSpace B] [T2Space B] [ChartedSpace E3 B] {H : Set E3} (hH : IsCompact H)
    {E : E3 → A} {G : E3 → B} (hE : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ E H) (hEi : InjOn E H)
    (hG : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ G H) (hGi : InjOn G H) :
    ∃ (V : Set A) (Ψ : A → B), IsOpen V ∧ E '' H ⊆ V ∧
      (∀ x ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Ψ x) ∧ InjOn Ψ V ∧
      ∀ x ∈ H, Ψ (E x) = G x := by
  obtain ⟨OE, hOE, hHE, hOEi⟩ := exists_isOpen_injOn hH hE hEi
  obtain ⟨OG, hOG, hHG, hOGi⟩ := exists_isOpen_injOn hH hG hGi
  set O := OE ∩ OG ∩ {x | IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ E x} ∩
    {x | IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G x}
  have hO : IsOpen O := ((hOE.inter hOG).inter isOpen_setOf_isLocalDiffeomorphAt).inter
    isOpen_setOf_isLocalDiffeomorphAt
  have hHO : H ⊆ O := fun x hx => ⟨⟨⟨hHE hx, hHG hx⟩, hE ⟨x, hx⟩⟩, hG ⟨x, hx⟩⟩
  have hi : InjOn E O := hOEi.mono fun x hx => hx.1.1.1
  refine ⟨E '' O, G ∘ invFunOn E O, isOpen_iff_mem_nhds.2 ?_, image_mono hHO, ?_, ?_,
    fun x hx => congrArg G (hi.leftInvOn_invFunOn (hHO hx))⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Φ, hxΦ, he⟩ := hx.1.2
    refine mem_of_superset ((Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
      (hO.inter Φ.open_source) inter_subset_right).mem_nhds ⟨x, ⟨hx, hxΦ⟩, (he hxΦ).symm⟩) ?_
    rintro _ ⟨y, ⟨hy, hyΦ⟩, rfl⟩
    exact ⟨y, hy, he hyΦ⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hxE : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ E x := hx.1.2
    have hinv : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (invFunOn E O) (E x) := by
      refine hxE.localInverse_isLocalDiffeomorphAt.congr_of_eventuallyEq ?_
      have hback : hxE.localInverse (E x) = x := hxE.localInverse_eventuallyEq_left.self_of_nhds
      filter_upwards [hxE.localInverse_contMDiffAt.continuousAt.eventually_mem
        (hO.mem_nhds (x := hxE.localInverse (E x)) (by rwa [hback])),
        hxE.localInverse_eventuallyEq_right] with y hyO hy
      exact (congrArg (invFunOn E O) hy).symm.trans (hi.leftInvOn_invFunOn hyO)
    have hxG : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G (invFunOn E O (E x)) := by
      rw [hi.leftInvOn_invFunOn hx]
      exact hx.2
    exact IsLocalDiffeomorphAt.comp (K := 𝓡 3) (P := B) hinv hxG
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
    simp only [comp_apply, hi.leftInvOn_invFunOn hx, hi.leftInvOn_invFunOn hy] at e
    exact congrArg E (hOGi hx.1.1.2 hy.1.1.2 e)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
  {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {W : WallTriple M} {g m : ℕ}
  {k : Fin 3 → ℕ}

/-- **The good side in the level.** In a copy of the level of the second wall the side below the
first is a good side of the tubes which come from a good side in the boundary of the model of the
second piece. -/
theorem IsWallSystem.exists_levelCopy_isGoodSide (hW : IsWallSystem X φ W)
    (o : Manifold.Orientation (𝓡 4) M) (hT : IsTrisection g k W.piece)
    {f : EuclideanSpace ℝ (Fin 4) → M} (hfs : ContinuousOn f (Trisection.model (k 1)))
    (hinj : InjOn f (Trisection.model (k 1))) (himg : f '' Trisection.model (k 1) = W.piece 1)
    (hfl : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ f
      (Trisection.model (k 1) \ f ⁻¹' ⋂ c', W.piece c'))
    (hcorner : ∀ q ∈ Trisection.model (k 1), f q ∈ ⋂ c', W.piece c' →
      ∃ a φ, Topology.IsOpenEmbedding a ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ a ∧ a 0 = q ∧
        a ⁻¹' Trisection.model (k 1) = {x : EuclideanSpace ℝ (Fin 4) | 0 ≤ x 3} ∧
        IsTrisectionChart W.piece φ ∧ ∀ x, 0 ≤ x 3 → f (a x) = φ (cornerMap 1 x))
    {U : Set (boundary (k 1)).carrier} (hU : U = interior ((f ∘ incl) ⁻¹' W.piece 0))
    {S : Fin m → ℝ × ℂ → (boundary (k 1)).carrier} {tube : Fin m → ℝ × ℂ → M}
    (ht : IsTubeSystem {x | W.right x = 0} tube) (hST : ∀ i p, tube i p = f (incl (S i p)))
    {g₀ : (boundary (k 1)).carrier → ℝ} (hg₀ : IsTubeFun S (3 / 4) g₀)
    (hgood : IsGoodSide g₀ (tubeDomain S (3 / 4)) U) :
    ∃ (N : ClosedOrientedManifold 3) (κ : N.carrier → M) (S' : Fin m → ℝ × ℂ → N.carrier)
      (g' : N.carrier → ℝ), ConnectedSpace N.carrier ∧ IsLevelCopy κ W.right ∧ IsTubes S' ∧
      (∀ i p, κ (S' i p) = tube i p) ∧ IsTubeFun S' (3 / 4) g' ∧
      IsGoodSide g' (tubeDomain S' (3 / 4)) {q | W.left (κ q) < 0} := by
  obtain ⟨N, κ, hκ⟩ := exists_isLevelCopy o hW.cut_right
  have hreg := hW.isRegular
  set H := Manifold3.smoothHandlebody g
  have : Nonempty N.carrier := by
    obtain ⟨hA, -, -, -, -, -, -, himgA, -⟩ := hT.inter 1
    obtain ⟨x, hx⟩ := (Manifold3.interior_smoothHandlebody_nonempty g).mono interior_subset
    have h := himgA.subset (mem_image_of_mem hA hx)
    rw [show (1 : Fin 3) + 2 = 0 from rfl, hreg.piece_zero_inter_one] at h
    obtain ⟨q, -⟩ := hκ.range_eq.symm.subset h.1
    exact ⟨q⟩
  obtain ⟨hconn, hsplit, hFA⟩ := hW.exists_isMorseFunction_isSplittingSet hT hκ
  obtain ⟨E, hE, hEi, hEimg, hEfr⟩ := hκ.exists_param hW.cut_right hFA
  have hlevel : W.piece 0 ∩ W.piece 1 ⊆ range κ := by
    rw [hκ.range_eq, hreg.piece_zero_inter_one]
    exact fun x hx => hx.1
  set UE := {x : E3 | IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ E x}
  have hUE : IsOpen UE := isOpen_setOf_isLocalDiffeomorphAt
  obtain ⟨G, hG, hGi, hGf⟩ := hT.exists_faceMap (j := 0) (by decide) hfs hinj himg hfl hcorner
    (hh := κ ∘ E) hUE (fun x hx => hE ⟨x, hx⟩)
    (fun x hx => ((hκ.contMDiff _).comp x hx.contMDiffAt).contMDiffWithinAt)
    (fun x hx => by
      rw [mfderiv_comp x (hκ.contMDiff.mdifferentiableAt (by simp))
        ((hE ⟨x, hx⟩).mdifferentiableAt (by simp))]
      exact (hκ.mfderiv_injective _).comp
        ((hE ⟨x, hx⟩).mfderivToContinuousLinearEquiv (by simp)).injective)
    (fun a ha b hb e => hEi ha hb (hκ.injective e))
    (by rw [image_comp, hEimg, image_preimage_eq_of_subset hlevel, inter_comm])
  have hmodel : ∀ y : (boundary (k 1)).carrier, incl y ∈ Trisection.model (k 1) := fun y =>
    (Model.isClosed_model _).frontier_subset (range_incl ▸ mem_range_self y)
  have hfi : ∀ y y' : (boundary (k 1)).carrier, f (incl y) = f (incl y') → y = y' :=
    fun y y' e => incl_injective (hinj (hmodel y) (hmodel y') e)
  have hface : ∀ y, f (incl y) ∈ W.piece 0 → y ∈ G '' H := fun y hy => by
    have h01 : f (incl y) ∈ W.piece 0 ∩ W.piece 1 := ⟨hy, himg ▸ mem_image_of_mem f (hmodel y)⟩
    obtain ⟨q, hq⟩ := hlevel h01
    obtain ⟨x, hx, rfl⟩ : q ∈ E '' H := hEimg ▸ (hq ▸ h01 : κ q ∈ W.piece 0 ∩ W.piece 1)
    exact ⟨x, hx, hfi _ _ ((hGf x hx).trans hq)⟩
  have hpre : (f ∘ incl (k := k 1)) ⁻¹' W.piece 0 = G '' H := by
    refine Subset.antisymm hface ?_
    rintro _ ⟨x, hx, rfl⟩
    show f (incl (G x)) ∈ W.piece 0
    rw [hGf x hx]
    exact ((hEimg.subset ⟨x, hx, rfl⟩ : κ (E x) ∈ W.piece 0 ∩ W.piece 1)).1
  have hint : ∀ {C : Type} [TopologicalSpace C] [T2Space C] [ChartedSpace E3 C]
      [IsManifold (𝓡 3) ∞ C] {F : E3 → C}, IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ F H → InjOn F H →
        interior (F '' H) = F '' interior H := fun {C} _ _ _ _ {F} hF hFi => by
    rw [← self_sdiff_frontier, ← self_sdiff_frontier H, hFi.image_sdiff_subset
      (Manifold3.isClosed_smoothHandlebody g).frontier_subset]
    exact congrArg (F '' H \ ·) ((Manifold3.IsSmoothHandlebody.frontier_eq hF hFi).trans
      (congrArg (F '' ·) (Manifold3.frontier_smoothHandlebody g).symm))
  have hEint : E '' interior H = {q | W.left (κ q) < 0} := by
    rw [← self_sdiff_frontier H, hEi.image_sdiff_subset
      (Manifold3.isClosed_smoothHandlebody g).frontier_subset, hEimg, hEfr,
      hreg.piece_zero_inter_one]
    ext q
    exact ⟨fun h => h.1.2.lt_of_ne fun e => h.2 ⟨e, h.1.1⟩,
      fun h => ⟨⟨hκ.apply_eq_zero q, le_of_lt h⟩, fun e => (ne_of_lt h) e.1⟩⟩
  obtain ⟨V, Ψ, hV, hHV, hΨ, hΨi, hΨE⟩ :=
    exists_transferMap (Manifold3.isCompact_smoothHandlebody g) hE hEi hG hGi
  obtain ⟨f₁, hf₁, hf₁U⟩ := hsplit
  obtain ⟨X₁, u, hu, huU⟩ := id hf₁U
  obtain ⟨hS', hlift⟩ := hκ.exists_isTubes hW.cut_right ht
  obtain ⟨g', hg'⟩ := exists_isTubeFun hS' (ρ := 3 / 4) (by norm_num)
  refine ⟨N, κ, fun i p => invFun κ (tube i p), g', hconn, hκ, hS', hlift, hg', ?_⟩
  have hcl : E '' H ⊆ closure {q | W.left (κ q) < 0} := by
    rw [← hEint]
    rintro _ ⟨x, hx, rfl⟩
    exact mem_closure_image (hE ⟨x, hx⟩).contMDiffAt.continuousAt
      (Manifold3.TunnelFilling.subset_closure_interior_smoothHandlebody g hx)
  refine isGoodSide_tubeDomain_of_image hu.cut.contMDiff huU
    (fun q hq hc => (hu.cut.pos q hq).ne' (DFunLike.congr_fun hc.2 _)) ⟨f₁, hf₁, hf₁U⟩ hV ?_ hΨ hΨi
    ?_ hS' (fun l p => ?_) (by norm_num) hg₀ hgood hg'
  · refine Subset.trans ?_ hHV
    rw [← hEint]
    exact closure_minimal (image_mono interior_subset)
      ((Manifold3.isCompact_smoothHandlebody g).image_of_continuousOn
        hE.contMDiffOn.continuousOn).isClosed
  · rw [← hEint, ← image_comp, hU, hpre, hint hG hGi]
    exact image_congr fun x hx => hΨE x (interior_subset hx)
  · have hq : κ (invFun κ (tube l p)) = f (incl (S l p)) := (hlift l p).trans (hST l p)
    have h1 : κ (invFun κ (tube l p)) ∈ W.piece 1 := hq ▸ himg ▸ mem_image_of_mem f (hmodel _)
    have h0 : κ (invFun κ (tube l p)) ∈ W.piece 0 ∩ W.piece 1 := by
      rw [hreg.piece_zero_inter_one]
      refine ⟨hκ.apply_eq_zero _, not_lt.1 fun hpos => ?_⟩
      exact (hW.top_pos hpos (hκ.apply_eq_zero _).le).not_ge h1.2
    have hmem : invFun κ (tube l p) ∈ E '' H := hEimg.symm.subset h0
    obtain ⟨x, hx, hxq⟩ := hmem
    refine ⟨hcl ⟨x, hx, hxq⟩, ?_⟩
    rw [← hxq, hΨE x hx]
    exact hfi _ _ ((hGf x hx).trans ((congrArg κ hxq).trans hq))

end HandleCalculus.Trisect

end
