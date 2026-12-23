/-
The fibres over the triangles are joined for maps close to a homeomorphism.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.Surjective
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.TriangleJoins

/-!
# Joined fibres for maps close to a homeomorphism

The balls in barycentric coordinates are connected, and so are their images under a homeomorphism.
Hence the fibres over the triangles can be joined, by a small change, for every map that is close
enough to the homeomorphism and standard over certain finitely many points and over the edges.

## Main results

* `HandleCalculus.Gompf.isPreconnected_coordsBall`
* `HandleCalculus.Gompf.exists_joined_triangles_of_homeomorph`
-/

open Set Function Filter Topology Metric
open HandleCalculus.Wall (ClosedFour)
open EulerVect (coords carrier continuous_coords coords_injective)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

section

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {w x : X} {r r' : ℝ}

/-- A ball lies in the larger one. -/
theorem coordsBall_subset_coordsBall (h : r ≤ r') : coordsBall T w r ⊆ coordsBall T w r' :=
  preimage_mono (ball_subset_ball h)

/-- A small ball in barycentric coordinates is connected. -/
theorem isPreconnected_coordsBall (hr : ∀ x ∈ coordsBall T w r, carrier T w ⊆ carrier T x) :
    IsPreconnected (coordsBall T w r) := by
  have : Nonempty X := ⟨w⟩
  refine isPreconnected_of_forall w fun x hx =>
    ⟨(fun t => pull T w t x) '' Icc 0 1, ?_, ⟨1, by simp, ?_⟩, ⟨0, by simp, pull_zero⟩,
      isPreconnected_Icc.image _ ((continuousOn_pull (T := T) (w := w)).comp
        (f := fun t => (t, x)) (by fun_prop) fun t ht => ⟨ht, hr x hx⟩)⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact pull_mem_coordsBall (hr x hx) ht ((mul_le_of_le_one_left dist_nonneg
      (by linarith [ht.1])).trans_lt (show dist (coords T x) (coords T w) < r from hx))
  · refine coords_injective (T := T) ?_
    rw [coords_pull (hr x hx) (by simp), sub_self, zero_smul, zero_add, one_smul]

end

variable {M N : ClosedFour} {T : TriangulationB N.carrier}

/-- **The fibres over the triangles are joined** for maps close to a homeomorphism `h`, by a change
inside a neighbourhood `O` of its graph.  The maps have to be standard over certain finitely many
points. -/
theorem exists_joined_triangles_of_homeomorph (hT : T.IsOfClass (𝓡∂ 4) ∞)
    (h : M.carrier ≃ₜ N.carrier) {O : Set (M.carrier × N.carrier)} (hO : IsOpen O)
    (hhO : ∀ x, (x, h x) ∈ O) :
    ∃ (S : Set N.carrier) (O₁ : Set (M.carrier × N.carrier)), S.Finite ∧ IsOpen O₁ ∧
      (∀ x, (x, h x) ∈ O₁) ∧ O₁ ⊆ O ∧ ∀ f : C(M.carrier, N.carrier),
      f.Homotopic (h : C(M.carrier, N.carrier)) → (∀ x, (x, f x) ∈ O₁) →
      IsStandardOver f (skeleton T 2) → IsStandardOver f S →
      (∀ (s : T.Simplex 2) (y : M.carrier), f y ∈ T.simplex s.1 →
        IsStandardAt f (f y) ∨ IsRegularOver f (T.simplex s.1) y) →
      ∀ φ : T.Simplex 2 → CellModel 2 2 → N.carrier, (∀ s, IsSimplexTube s (φ s)) →
      ∃ g : C(M.carrier, N.carrier), f.Homotopic g ∧ (∀ x, (x, g x) ∈ O) ∧
        (∀ x, f x ∈ skeleton T 3 ∨ g x ∈ skeleton T 3 → g =ᶠ[𝓝 x] f) ∧
        ∀ s, ∃ D, IsPreconnected D ∧ g ⁻¹' (φ s '' (closedBall 0 1 ×ˢ {0})) ⊆ D ∧
          MapsTo g D (range (φ s)) := by
  have hr : ∀ w : N.carrier, ∃ r > 0, (∀ x ∈ coordsBall T w r, carrier T w ⊆ carrier T x) ∧
      ∀ x ∈ coordsBall T w r, ∀ q ∈ coordsBall T w r, (h.symm x, q) ∈ O := fun w => by
    obtain ⟨r₁, hr₁, h1⟩ := exists_subset_carrier (T := T) w
    have h2 : (fun p : N.carrier × N.carrier => (h.symm p.1, p.2)) ⁻¹' O ∈ 𝓝 (w, w) :=
      (hO.preimage (by fun_prop)).mem_nhds (by simpa using hhO (h.symm w))
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 h2
    obtain ⟨r₂, hr₂, h3⟩ := exists_coordsBall_subset (T := T) (Filter.inter_mem hU hV)
    exact ⟨min r₁ r₂, lt_min hr₁ hr₂,
      fun x hx => h1 x (coordsBall_subset_coordsBall (min_le_left _ _) hx),
      fun x hx q hq => hUV (a := (x, q))
        ⟨(h3 (coordsBall_subset_coordsBall (min_le_right _ _) hx)).1,
          (h3 (coordsBall_subset_coordsBall (min_le_right _ _) hq)).2⟩⟩
  choose r hr0 hrw hrO using hr
  obtain ⟨S, -, hS⟩ := isCompact_univ.elim_nhds_subcover (fun w => coordsBall T w (r w / 4))
    fun w _ => isOpen_coordsBall.mem_nhds (mem_coordsBall_self (by linarith [hr0 w]))
  obtain ⟨δ, hδ, hδS⟩ : ∃ δ > 0, ∀ w ∈ S, δ ≤ r w / 4 := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ w ∈ S, δ ≤ r w / 4 := (Finset.eventually_all S).2 fun w _ =>
      nhdsWithin_le_nhds (Iic_mem_nhds (by linarith [hr0 w]))
    exact (h1.and self_mem_nhdsWithin).exists.imp fun δ h => ⟨h.2, h.1⟩
  have hc := continuous_coords (T := T)
  refine ⟨S, O ∩ {p | dist (coords T p.2) (coords T (h p.1)) < δ}, S.finite_toSet,
    hO.inter (isOpen_lt (by fun_prop) continuous_const), fun x => ⟨hhO x, by simpa using hδ⟩,
    inter_subset_left, fun f hfh hfO hs hsS hreg φ hφ => ?_⟩
  have hd : ∀ x, dist (coords T (f x)) (coords T (h x)) < δ := fun x => (hfO x).2
  have hV : ∀ w : S, IsPreconnected (h ⁻¹' coordsBall T w (r w / 2)) := fun w => by
    rw [← h.image_symm]
    exact (isPreconnected_coordsBall fun x hx => hrw w x (coordsBall_subset_coordsBall
      (by linarith [hr0 w]) hx)).image _ h.symm.continuous.continuousOn
  have hVf : ∀ w : S, MapsTo f (h ⁻¹' coordsBall T w (r w / 2)) (coordsBall T w (r w)) :=
    fun w x hx => by
      have h1 : dist (coords T (h x)) (coords T w) < r w / 2 := hx
      show dist (coords T (f x)) (coords T w) < r w
      linarith [dist_triangle (coords T (f x)) (coords T (h x)) (coords T w), hd x, hδS w w.2]
  have hfV : ∀ w : S, f ⁻¹' coordsBall T w (r w / 4) ⊆ h ⁻¹' coordsBall T w (r w / 2) :=
    fun w x hx => by
      have h1 : dist (coords T (f x)) (coords T w) < r w / 4 := hx
      show dist (coords T (h x)) (coords T w) < r w / 2
      linarith [dist_triangle_left (coords T (h x)) (coords T w) (coords T (f x)), hd x, hδS w w.2]
  have hr4 : ∀ w : S, w.1 ∈ coordsBall T w.1 (r w / 4) := fun w =>
    mem_coordsBall_self (by linarith [hr0 w])
  obtain ⟨g, F, hF, hg, hD⟩ := exists_joined_triangles hT
    (surjective_of_homotopic_homeomorph h hfh) hs hreg (κ := S) (w := (↑)) (fun w => hsS w w.2)
    (fun w => hr0 w) (fun w => hrw w) (fun w => isOpen_coordsBall.preimage h.continuous) hV hVf
    (fun w x hx => hfV w (mem_preimage.2 ((mem_singleton_iff.1 hx).symm ▸ hr4 w))) (fun q => by
      obtain ⟨w, hw, hq⟩ := mem_iUnion₂.1 (hS (mem_univ q))
      exact ⟨⟨w, hw⟩, _, isOpen_coordsBall.mem_nhds hq,
        coordsBall_subset_coordsBall (by linarith [hr0 w]), hfV ⟨w, hw⟩⟩) hφ
  refine ⟨g, ⟨F⟩, fun x => ?_, hg, hD⟩
  have h1 := hF 1 x
  rw [F.apply_one] at h1
  rcases h1 with h1 | ⟨w, hx, hw⟩
  · exact h1 ▸ (hfO x).1
  · simpa using hrO w (h x) (coordsBall_subset_coordsBall (by linarith [hr0 w]) hx) _ hw

end HandleCalculus.Gompf
