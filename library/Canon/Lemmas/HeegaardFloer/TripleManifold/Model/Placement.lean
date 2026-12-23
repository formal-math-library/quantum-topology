/-
The common handlebody of two ends of the four-manifold of a Heegaard triple.
-/
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.Placement
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.Boundary

/-!
# The common handlebody of two ends

The four-manifold glued from three open handlebodies contains the product of the interval and the
first handlebody.  It joins the ends over the two vertices at the side of this handlebody.

## Main results

* `FloerAnalysis.TripleManifold.IsGluing.isPlacement`
* `FloerAnalysis.TripleManifold.IsGluing.exists_isPlacement`: the ends and the product exist.
-/

open Set Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.TripleManifold

open Manifold3 TriangleSpinClass

variable {S : Type} {V : Fin 3 → Type} [∀ i, TopologicalSpace (V i)] {k : ∀ i, S × ℝ → V i}
  {X : Type} [TopologicalSpace X] {j : ∀ i, unitInterval × V i → X} {f : ℂ × S → X}

/-- Two sides at a vertex meet over the vertex only in the ends of their handlebodies: the same as
`exists_end_of_zero` from the other side. -/
theorem IsGluing.exists_end_of_one (h : IsGluing k j f) {m : Fin 3} {x : V (m + 1)} {y : V (m + 2)}
    {r : unitInterval} (hxy : j (m + 1) (r, x) = j (m + 2) (1, y)) :
    r = 0 ∧ ∃ p t, k (m + 1) (p, t) = x ∧ k (m + 2) (p, -t) = y := by
  obtain ⟨q, ⟨r', p, t⟩, h4, h5, h6⟩ := h.exists_toPlane_eq _ _ _ _ hxy (by simp)
  obtain rfl : r' = 1 := congrArg Prod.fst h5
  rw [← neg_neg t, ← toPlane_zero_eq] at h6
  obtain rfl := injective_toPlane _ h6
  exact ⟨(congrArg Prod.fst h4).symm, p, -t, congrArg Prod.snd h4, by
    rw [neg_neg]
    exact congrArg Prod.snd h5⟩

variable {M N : Type} [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (V i)]
  [∀ i, IsManifold (𝓡 3) ∞ (V i)] [ChartedSpace (EuclideanHalfSpace 4) X]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {oV : ∀ i, Manifold.Orientation (𝓡 3) (V i)} {oM : Manifold.Orientation (𝓡 3) M}
  {oN : Manifold.Orientation (𝓡 3) N} {u : V 0 → M} {v : V 1 → M} {u' : V 0 → N} {v' : V 2 → N}
  {c : M × unitInterval → X} {e : N → X}

/-- **The placement of two ends** of the four-manifold glued from three open handlebodies. -/
theorem IsGluing.isPlacement [Nonempty (V 0)] (h : IsGluing k j f)
    (hj : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ (j 0))
    (hM : IsHandlebodyUnion (k 0) (k 1) (oV 0) (oV 1) oM u v)
    (hN : IsHandlebodyUnion (k 0) (k 2) (oV 0) (oV 2) oN u' v')
    (hc : IsBoundaryPiece fun q => c (q, 0)) (he : IsBoundaryPiece e)
    (hcu : ∀ y t, c (u y, t) = j 0 (t, y)) (hcv : ∀ y, c (v y, 0) = j 1 (1, y))
    (heu : ∀ y, e (u' y) = j 0 (1, y)) (hev : ∀ y, e (v' y) = j 2 (0, y)) :
    IsPlacement oM oN (u '' (k 0 '' (univ ×ˢ Ioi 0))ᶜ) (u' '' (k 0 '' (univ ×ˢ Ioi 0))ᶜ)
      (fun p => u (k 0 (p, 0))) (fun p => u' (k 0 (p, 0))) c e := by
  have hinj (i : Fin 3) := (h.isOpenEmbedding i).injective
  -- the points of the product and the others of the first end
  have hcase (a : M × unitInterval) (ha : a.2 = 0 ∨ a.1 ∈ u '' (k 0 '' (univ ×ˢ Ioi 0))ᶜ) :
      (∃ x t, a = (u x, t)) ∨ ∃ x, a = (v x, 0) := by
    obtain ⟨q, t⟩ := a
    obtain rfl | ⟨x, -, rfl⟩ := ha
    · exact (hM.exists_eq q).imp (fun ⟨x, hx⟩ => ⟨x, 0, hx ▸ rfl⟩) fun ⟨x, hx⟩ => ⟨x, hx ▸ rfl⟩
    · exact .inl ⟨x, t, rfl⟩
  have huv (x t y) (hxy : c (u x, t) = c (v y, 0)) : (u x, t) = (v y, 0) := by
    rw [hcu, hcv] at hxy
    obtain ⟨rfl, p, s, rfl, rfl⟩ := h.exists_end_of_one (m := 2) hxy
    exact Prod.ext (hM.apply_end p s) rfl
  refine ⟨hc, he, ?_, fun a ha b hb hab => ?_, fun y a ha hya => ?_, ?_⟩
  · rintro _ ⟨y, -, rfl⟩ t
    have h1 : c ∘ Prod.map u id = j 0 ∘ Prod.swap := funext fun q => hcu q.1 q.2
    have h2 : IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡∂ 1)) (𝓡∂ 4) ∞ c (Prod.map u id (y, t)) := by
      refine Manifold.isLocalDiffeomorphAt_of_comp_right ((hM.isLocalDiffeomorph_fst y).prodMap
        ((Diffeomorph.refl (𝓡∂ 1) unitInterval ∞).isLocalDiffeomorph t)) ?_
      rw [h1]
      exact ((Diffeomorph.prodComm (𝓡 3) (𝓡∂ 1) (V 0) unitInterval ∞).isLocalDiffeomorph _).comp
        _ _ (hj _)
    exact ⟨h2.contMDiffAt, (h2.mfderivToContinuousLinearEquiv (by simp)).injective⟩
  · obtain ⟨x, t, rfl⟩ | ⟨x, rfl⟩ := hcase a ha <;> obtain ⟨y, s, rfl⟩ | ⟨y, rfl⟩ := hcase b hb
    · rw [hcu, hcu] at hab
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hinj 0 hab)
      rfl
    · exact huv x t y hab
    · exact (huv y s x hab.symm).symm
    · rw [hcv, hcv] at hab
      obtain rfl : x = y := congrArg Prod.snd (hinj 1 hab)
      rfl
  · obtain ⟨x, t, rfl⟩ | ⟨x, rfl⟩ := hcase a ha
    · suffices h1 : t = 1 ∧ y = u' x by
        obtain ⟨rfl, rfl⟩ := h1
        obtain ⟨x', hx', hx⟩ := ha.resolve_left one_ne_zero
        exact ⟨rfl, x', hx', congrArg u' (hM.injective_fst hx)⟩
      rw [hcu] at hya
      obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := hN.exists_eq y
      · rw [heu] at hya
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hinj 0 hya)
        exact ⟨rfl, rfl⟩
      · rw [hev] at hya
        obtain ⟨rfl, p, s, rfl, rfl⟩ := h.exists_end_of_zero (m := 1) hya
        exact ⟨rfl, hN.symm.apply_end p s⟩
    · exfalso
      rw [hcv] at hya
      obtain ⟨y, rfl⟩ | ⟨y, rfl⟩ := hN.exists_eq y
      · rw [heu] at hya
        exact one_ne_zero (h.exists_end_of_one (m := 2) hya).1
      · rw [hev] at hya
        obtain ⟨⟨r, p, s⟩, ⟨r', p', s'⟩, h1, h2, h3⟩ := h.exists_toPlane_eq _ _ _ _ hya (by simp)
        obtain rfl : r = 0 := congrArg Prod.fst h1
        obtain rfl : r' = 1 := congrArg Prod.fst h2
        have h4 := (toPlane_zero_eq 1 p s).symm.trans (h3.trans
          ((neg_neg s' ▸ toPlane_zero_eq 2 p' (-s')).symm))
        exact one_ne_zero (congrArg Prod.fst (injective_toPlane _ h4))
  · let x₀ : V 0 := Classical.arbitrary _
    have h1 : extend u' u (fun _ => u x₀) ∘ u' = u := extend_comp hN.injective_fst _ _
    have h2 (x : V 0) : extend u' u (fun _ => u x₀) (u' x) = u x := congrFun h1 x
    have h3 (x : V 0) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (extend u' u fun _ => u x₀) (u' x) := by
      rw [← (hN.isLocalDiffeomorph_fst x).contMDiffAt_comp_iff, h1]
      exact (hM.isLocalDiffeomorph_fst x).contMDiffAt
    refine ⟨extend u' u fun _ => u x₀, range u',
      hN.isLocalDiffeomorph_fst.isLocalHomeomorph.isOpenMap.isOpen_range, image_subset_range _ _,
      ?_, ?_, ?_, fun p => h2 _⟩
    · rintro _ ⟨x, rfl⟩
      exact (h3 x).contMDiffWithinAt
    · rintro _ ⟨x, rfl⟩
      refine ⟨(hN.preserves_fst x).of_comp_right ?_ ((h3 x).mdifferentiableAt (by simp))
        ((hN.isLocalDiffeomorph_fst x).mdifferentiableAt (by simp)), ?_⟩
      · rw [h1]
        exact hM.preserves_fst x
      · rw [heu, h2, hcu]
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx, (h2 x).symm⟩

variable [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] [CompactSpace S]
  [Nonempty S] [∀ i, T2Space (V i)] [T2Space X] {d : ℕ} {g : Fin 3 → Fin d → Circle → S}
  {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}

/-- **Two ends of the four-manifold of a triple with the common handlebody between them.** -/
theorem IsGluing.exists_isPlacement (h : IsGluing k j f)
    (hj : ∀ i, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ (j i))
    (hV : ∀ i, IsOpenHandlebody oS (oV i) (g i) (k i)) :
    ∃ (M N : BordismB.ClosedOrientedManifold 3) (u : V 0 → M.carrier) (v : V 1 → M.carrier)
      (u' : V 0 → N.carrier) (v' : V 2 → N.carrier) (c : M.carrier × unitInterval → X)
      (e : N.carrier → X),
      IsHandlebodyUnion (k 0) (k 1) (oV 0) (oV 1) M.orientation u v ∧
        IsHandlebodyUnion (k 0) (k 2) (oV 0) (oV 2) N.orientation u' v' ∧
        (∀ y t, c (u y, t) = j 0 (t, y)) ∧ (∀ y, c (v y, 0) = j 1 (1, y)) ∧
        (∀ y, e (u' y) = j 0 (1, y)) ∧ (∀ y, e (v' y) = j 2 (0, y)) ∧
        IsPlacement M.orientation N.orientation (u '' (k 0 '' (univ ×ˢ Ioi 0))ᶜ)
          (u' '' (k 0 '' (univ ×ˢ Ioi 0))ᶜ) (fun p => u (k 0 (p, 0))) (fun p => u' (k 0 (p, 0)))
          c e := by
  have : Nonempty (V 0) := ‹Nonempty S›.map fun p => k 0 (p, 0)
  obtain ⟨M, u, v, e₀, hM, he₀, hu, hv⟩ := h.exists_isBoundaryPiece hj hV 2
  obtain ⟨N, v', u', e, hN, he, hv', hu'⟩ := h.exists_isBoundaryPiece hj hV 1
  let c : M.carrier × unitInterval → X :=
    extend (Prod.map u id) (j 0 ∘ Prod.swap) fun a => e₀ a.1
  have hcu (y t) : c (u y, t) = j 0 (t, y) :=
    (hM.injective_fst.prodMap injective_id).extend_apply _ _ (y, t)
  have hc (q : M.carrier) : c (q, 0) = e₀ q := by
    by_cases hq : q ∈ range u
    · obtain ⟨y, rfl⟩ := hq
      exact (hcu y 0).trans (hu y).symm
    · exact extend_apply' _ _ _ fun ⟨a, ha⟩ => hq ⟨a.1, congrArg Prod.fst ha⟩
  have hcv (y) : c (v y, 0) = j 1 (1, y) := (hc _).trans (hv y)
  exact ⟨M, ⟨N.carrier, -N.orientation⟩, u, v, u', v', c, e, hM, hN.symm, hcu, hcv, hu', hv',
    h.isPlacement (hj 0) hM hN.symm ((funext hc : (fun q => c (q, 0)) = e₀) ▸ he₀) he hcu hcv hu'
      hv'⟩

end FloerAnalysis.TripleManifold
