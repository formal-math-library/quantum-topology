import Canon.Lemmas.FurtherNotions.SingularManifold.Feet
import Canon.Lemmas.FurtherNotions.SingularManifold.CutOpen

/-!
# The cut-open strata of a manifold with singularities

The structure on the tangent vectors of a stratum does not change along the collars, so the stratum,
cut open along its walls, is a stratum of a bordism with corners.
-/

open Bundle HigherBord Set Function Real Filter

open scoped ContDiff Manifold Topology

namespace CobordismSingularities

section Slide

variable {d : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin d)) S]
  {ι : Type*} {a : ℝ} {h : ι → S → ℝ} {σ : ι → ℝ × S → S} {r : ℕ} {pos : ι → Fin r}
  {Φ : S → Fin r → ℝ} (P : IsProfile d a h σ pos Φ) (H : IsCollared d a h σ) {i : ι} {x : S}

include P H

/-- Near a wall the coordinate of the wall of a tangent vector is the differential of the
distance. -/
theorem IsProfile.mfderiv_pos (hx : h i x < a) (u : TangentSpace (𝓡 d) x) :
    (mfderiv (𝓡 d) 𝓘(ℝ, Fin r → ℝ) Φ x u : Fin r → ℝ) (pos i) = mfderiv (𝓡 d) 𝓘(ℝ) (h i) x u := by
  rw [mfderiv_coord ((P.smooth x).mdifferentiableAt (by simp)) u (pos i)]
  have e : (fun y => Φ y (pos i)) =ᶠ[𝓝 x] h i := by
    filter_upwards [(isOpen_lt (H.continuous_height i) continuous_const).mem_nhds hx] with y hy
    have hy' : h i y < a := hy
    rw [P.apply_pos, levelOff_of_le H.pos (by linarith [H.pos])]
  rw [e.mfderiv_eq]
  rfl

/-- In the coordinates of a stratum changing a small distance changes one coordinate of a tangent
vector. -/
theorem IsProfile.mfderiv_slide {s : ℝ} (hx : h i x < a) (h0 : 0 < s) (hs : s < a) (b : ℝ)
    (u : TangentSpace (𝓡 d) x) :
    (mfderiv (𝓡 d) 𝓘(ℝ, Fin r → ℝ) Φ (σ i (s, x)) (mfderiv (𝓘(ℝ).prod (𝓡 d)) (𝓡 d) (σ i) (s, x)
      (b, u)) : Fin r → ℝ) =
        update (mfderiv (𝓡 d) 𝓘(ℝ, Fin r → ℝ) Φ x u : Fin r → ℝ) (pos i) b := by
  have ha := H.pos
  have hΦ : ∀ y, MDifferentiableAt (𝓡 d) 𝓘(ℝ, Fin r → ℝ) Φ y := fun y =>
    (P.smooth y).mdifferentiableAt (by simp)
  have hc : ∀ (p : Fin r) y, MDifferentiableAt (𝓡 d) 𝓘(ℝ) (fun y => Φ y p) y := fun p y =>
    (contMDiff_pi_space.1 P.smooth p).mdifferentiableAt (by simp)
  have hopen : IsOpen {q : ℝ × S | (0 < q.1 ∧ q.1 < a) ∧ h i q.2 < a} :=
    ((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)).inter
        (isOpen_lt ((H.continuous_height i).comp continuous_snd) continuous_const)
  have hmem : ((s, x) : ℝ × S) ∈ {q : ℝ × S | (0 < q.1 ∧ q.1 < a) ∧ h i q.2 < a} := ⟨⟨h0, hs⟩, hx⟩
  have hσ : MDifferentiableAt (𝓘(ℝ).prod (𝓡 d)) (𝓡 d) (σ i) (s, x) := by
    refine (((H.smooth_slide i).mono ?_).contMDiffAt (hopen.mem_nhds hmem)).mdifferentiableAt
      (by simp)
    rintro q ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, by linarith⟩, by linarith⟩
  funext p
  refine (mfderiv_coord (hΦ _) _ p).trans ?_
  refine (mfderiv_comp_apply (s, x) (hc p _) hσ _).symm.trans ?_
  by_cases hp : p = pos i
  · subst hp
    have e1 : (fun y => Φ y (pos i)) ∘ σ i =ᶠ[𝓝 (s, x)] Prod.fst := by
      filter_upwards [hopen.mem_nhds hmem] with q hq
      rw [comp_apply, P.apply_pos, H.height_slide i _ _ (by linarith [hq.2]) hq.1.1
        (by linarith [hq.1.2]), levelOff_of_le ha (by linarith [hq.1.2])]
    rw [e1.mfderiv_eq, mfderiv_fst]
    exact (update_self (β := fun _ => ℝ) (pos i) b _).symm
  · have e1 : (fun y => Φ y p) ∘ σ i =ᶠ[𝓝 (s, x)] (fun y => Φ y p) ∘ Prod.snd := by
      filter_upwards [hopen.mem_nhds hmem] with q hq
      exact P.apply_slide i q.2 q.1 hq.2.le hq.1.1 hq.1.2.le p hp
    rw [e1.mfderiv_eq]
    refine (mfderiv_comp_apply (s, x) (hc p _) mdifferentiableAt_snd _).trans ?_
    rw [mfderiv_snd]
    exact ((update_of_ne (β := fun _ => ℝ) hp b _).trans (mfderiv_coord (hΦ x) u p)).symm

end Slide

variable {n k : ℕ} {X : StructuredSingularityDatum n k} {M : Type} [TopologicalSpace M]
  {S : ConeMaps X M}

namespace ConeMaps.CollarSystem

variable {C : S.CollarSystem} {β : ∀ c : Fin (k + 1), S.Stratum c → ℕ → ℝ} {r : ℕ}
  (B : C.IsBody r β)

/-- The coordinates of a stratum. -/
noncomputable def coords (C : S.CollarSystem) (β : ∀ c : Fin (k + 1), S.Stratum c → ℕ → ℝ) (r : ℕ)
    (j : Fin (k + 1)) (y : S.Stratum j) (p : Fin r) : ℝ :=
  C.profile β j y p

/-- The places of the radial coordinates. -/
def place (hr : k ≤ r) (j : Fin (k + 1)) (i : Deeper k j) : Fin r :=
  ⟨radialCoord k i.1, radialCoord_lt.trans_le hr⟩

include B

/-- The structure does not change along the collars. -/
theorem IsBody.frame_eq (j : Fin (k + 1)) (i : Deeper k j) (y : S.Stratum j) (s : ℝ)
    (hy : C.height i.1 j y < C.a) (h0 : 0 < s) (hs : s < C.a)
    (u : TangentSpace (𝓡 (n - (j : ℕ))) y)
    (v : TangentSpace (𝓡 (n - (j : ℕ))) (C.slide i.1 j (s, y)))
    (h : (mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ, Fin r → ℝ) (C.coords β r j) _ v : Fin r → ℝ) =
      mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ, Fin r → ℝ) (C.coords β r j) y u) :
    S.frame j ⟨C.slide i.1 j (s, y), v⟩ = S.frame j ⟨y, u⟩ := by
  have ha := C.pos
  have h1 := ((B.isProfile j).mfderiv_slide (C.isCollared j) (i := i) hy h0 hs
    (mfderiv (𝓡 (n - (j : ℕ))) 𝓘(ℝ) (C.height i.1 j) y u) u).trans
      (update_eq_self_iff.2 ((B.isProfile j).mfderiv_pos (C.isCollared j) hy u).symm)
  have h2 := (B.isProfile j).immersive _ (h.trans h1.symm)
  rw [h2]
  exact C.frame_slide i.1 j i.2 y (by linarith) u s h0 (by linarith)

/-- **The cut-open strata.** -/
theorem IsBody.exists_isBundleGraph (j : Fin (k + 1)) :
    ∃ τ : PBordSimplex r (n - (j : ℕ)) n (fun _ => 1) 0, τ.I = (fun _ => endIntervals 1) ∧
      IsWallSymmetric τ.M (k - (j : ℕ)) ∧ IsBundleGraph τ (k - (j : ℕ))
        (IsProfile.graphOf n C.a (place B.le j) (C.coords β r j) (S.frame j)) := by
  refine CobordismSingularities.exists_isBundleGraph (B.isProfile j) (C.isCollared j) (fun p => ?_)
    (S.continuous_frame j) (S.frame_linear j) (B.frame_eq j)
  constructor
  · rintro ⟨i, rfl⟩
    have := i.2
    have := i.1.isLt
    show k - ((i.1 : ℕ) + 1) < k - (j : ℕ)
    omega
  · intro hp
    refine ⟨⟨⟨k - 1 - (p : ℕ), by omega⟩, by simp only; omega⟩, Fin.ext ?_⟩
    show k - (k - 1 - (p : ℕ) + 1) = (p : ℕ)
    omega

end ConeMaps.CollarSystem

end CobordismSingularities
