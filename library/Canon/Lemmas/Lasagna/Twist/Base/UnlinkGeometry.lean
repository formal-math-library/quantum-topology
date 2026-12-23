/-
Parts of framed links and translations of space as diffeomorphisms of the sphere.
-/
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Lasagna.Twist.Base.SphereShift
import Canon.Lasagna.FramedLink

/-!
# Parts of framed links and translations of space

The components of a framed link over a closed set which meets the link in an open part form a
framed link.  A translation of space along the first axis extends over the pole of the
stereographic projection to a diffeomorphism of the sphere isotopic to the identity.

## Main results

* `Lasagna.OrientedFramedLink.exists_part`: the part of a link over a set.
* `Lasagna.exists_spaceShift`: the translation.
-/

open scoped Manifold ContDiff
open Metric Set Module

noncomputable section

namespace Lasagna

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- **The part of a framed link over a set.**  If a closed set meets the link within an open
subset of it, the vectors over the set form a framed link. -/
theorem OrientedFramedLink.exists_part (K : OrientedFramedLink I M) {B O : Set M}
    (hB : IsClosed B) (hO : IsOpen O) (hOB : O ⊆ B) (hK : K.carrier ∩ B ⊆ O) :
    ∃ K' : OrientedFramedLink I M, K'.tangents = {v ∈ K.tangents | v.proj ∈ B} ∧
      K'.framing = {v ∈ K.framing | v.proj ∈ B} := by
  classical
  obtain ⟨n, L, ν, hν, hper, hproj, hne, hT, hF⟩ := K.exists_parametrization'
  have hmem : ∀ i t, L i t ∈ K.carrier := fun i t =>
    ⟨_, by rw [hT]; exact ⟨i, t, 1, one_pos, rfl⟩, rfl⟩
  have hpart : ∀ i t, L i t ∈ B ↔ L i 0 ∈ B := by
    intro i
    have hc : IsPreconnected (range (L i)) := isPreconnected_range (L.contMDiff i).continuous
    have h : ∀ s t, L i s ∈ B → L i t ∈ B := by
      intro s t hs
      by_contra ht
      obtain ⟨z, ⟨u, rfl⟩, hzB, hzO⟩ := isPreconnected_closed_iff.1 hc B Oᶜ hB hO.isClosed_compl
        (fun z _ => (em (z ∈ B)).imp_right fun hz hz' => hz (hOB hz'))
        ⟨_, mem_range_self s, hs⟩ ⟨_, mem_range_self t, fun h => ht (hOB h)⟩
      exact hzO (hK ⟨hmem i u, hzB⟩)
    exact fun t => ⟨h t 0, h 0 t⟩
  let e := Fintype.equivFin {i : Fin n // L i 0 ∈ B}
  let σ : Fin (Fintype.card {i : Fin n // L i 0 ∈ B}) → Fin n := fun j => (e.symm j).1
  have hσ : Function.Injective σ := fun a b h => e.symm.injective (Subtype.ext h)
  have hσB : ∀ j t, L (σ j) t ∈ B := fun j t => (hpart _ t).2 (e.symm j).2
  have hsurj : ∀ i t, L i t ∈ B → ∃ j, σ j = i := fun i t h =>
    ⟨e ⟨i, (hpart i t).1 h⟩, by simp [σ]⟩
  let P : Knot.Link I M (Fintype.card {i : Fin n // L i 0 ∈ B}) :=
    { toFun := fun j => L (σ j)
      contMDiff' := fun j => L.contMDiff (σ j)
      periodic' := fun j => L.periodic (σ j)
      mfderiv_ne_zero' := fun j => L.mfderiv_ne_zero (σ j)
      injective' := fun a b s t h => ⟨hσ (L.injective h).1, (L.injective h).2⟩ }
  refine ⟨{ tangents := {v ∈ K.tangents | v.proj ∈ B}
            framing := {v ∈ K.framing | v.proj ∈ B}
            exists_parametrization' := ⟨_, P, fun j => ν (σ j), fun j => hν _, fun j => hper _,
              fun j => hproj _, fun j t a => hne (σ j) t a, ?_, ?_⟩ }, rfl, rfl⟩
  · rw [hT]
    ext v
    constructor
    · rintro ⟨⟨i, t, a, ha, rfl⟩, hv⟩
      obtain ⟨j, rfl⟩ := hsurj i t hv
      exact ⟨j, t, a, ha, rfl⟩
    · rintro ⟨j, t, a, ha, rfl⟩
      exact ⟨⟨σ j, t, a, ha, rfl⟩, hσB j t⟩
  · rw [hF]
    ext v
    constructor
    · rintro ⟨⟨i, t, rfl⟩, hv⟩
      obtain ⟨j, rfl⟩ := hsurj i t (hproj i t ▸ hv)
      exact ⟨j, t, rfl⟩
    · rintro ⟨j, t, rfl⟩
      exact ⟨⟨σ j, t, rfl⟩, show (ν (σ j) t).proj ∈ B from (hproj (σ j) t).symm ▸ hσB j t⟩

/-- A positive multiple of the translate by `c` along the first axis. -/
private def shiftVec (c : ℝ) (q : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  q + (c * (1 - q 3)) • EuclideanSpace.single 0 1 +
    (c * q 0 + c ^ 2 / 2 * (1 - q 3)) • EuclideanSpace.single 3 1

/-- The translate as seen on the sphere. -/
private theorem shiftVec_stereoInv (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    shiftVec c (Knot.stereoInv p) =
      ((‖p + c • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ^ 2 + 1) / (‖p‖ ^ 2 + 1)) •
        (Knot.stereoInv (p + c • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) :
          EuclideanSpace ℝ (Fin 4)) := by
  have h1 : (0 : ℝ) < ‖p‖ ^ 2 + 1 := by positivity
  have h2 : (0 : ℝ) < ‖p + c • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ^ 2 + 1 := by positivity
  have hp := Knot.norm_sq_eq_sum_three p
  have hpc : ‖p + c • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ^ 2 =
      (p 0 + c) ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    rw [Knot.norm_sq_eq_sum_three]
    simp
  rw [shiftVec, Knot.stereoInv_apply, Knot.stereoInv_apply]
  ext i
  fin_cases i <;> simp [hpc] <;> field_simp <;> rw [hp] <;> ring

/-- The pole stays. -/
private theorem shiftVec_of_apply_three_eq_one (c : ℝ) {q : EuclideanSpace ℝ (Fin 4)}
    (hq : ‖q‖ = 1) (h3 : q 3 = 1) : shiftVec c q = q := by
  have h := Knot.norm_sq_eq_sum_four q
  rw [hq, h3] at h
  have h0 : q 0 = 0 := sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2)])
  simp [shiftVec, h3, h0]

/-- The directions of the translates. -/
private theorem direction_shiftVec_stereoInv (c : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    ‖shiftVec c (Knot.stereoInv p)‖⁻¹ • shiftVec c (Knot.stereoInv p) =
      (Knot.stereoInv (p + c • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) :
        EuclideanSpace ℝ (Fin 4)) := by
  rw [shiftVec_stereoInv]
  exact inv_norm_smul_smul (norm_eq_of_mem_sphere _) (by positivity)

/-- **A translation of space along the first axis as an isotopy of the sphere.** -/
theorem exists_spaceShift (c : ℝ) :
    ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Manifold.IsSmoothlyIsotopicRefl g ∧ ∀ p, g (Knot.stereoInv p) =
        Knot.stereoInv (p + c • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hcases : ∀ q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (q : EuclideanSpace ℝ (Fin 4)) 3 = 1 ∨ ∃ p, Knot.stereoInv p = q := fun q =>
    (em _).imp_right fun h => ⟨_, Subtype.ext (Knot.stereoInv_stereoProj (norm_eq_of_mem_sphere q) h)⟩
  have hne : ∀ (a : ℝ) (q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      shiftVec a q ≠ 0 := fun a q h => by
    rcases hcases q with h3 | ⟨p, rfl⟩
    · rw [shiftVec_of_apply_three_eq_one a (norm_eq_of_mem_sphere q) h3] at h
      exact ne_zero_of_mem_unit_sphere q h
    · have e := direction_shiftVec_stereoInv a p
      rw [h, smul_zero] at e
      exact ne_zero_of_mem_unit_sphere _ e.symm
  have hinv : ∀ (a b : ℝ), a + b = 0 → ∀ q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ‖shiftVec b (‖shiftVec a q‖⁻¹ • shiftVec a q)‖⁻¹ •
        shiftVec b (‖shiftVec a q‖⁻¹ • shiftVec a q) = (q : EuclideanSpace ℝ (Fin 4)) := by
    intro a b hab q
    rcases hcases q with h3 | ⟨p, rfl⟩
    · rw [shiftVec_of_apply_three_eq_one a (norm_eq_of_mem_sphere q) h3, norm_eq_of_mem_sphere,
        inv_one, one_smul, shiftVec_of_apply_three_eq_one b (norm_eq_of_mem_sphere q) h3,
        norm_eq_of_mem_sphere, inv_one, one_smul]
    · rw [direction_shiftVec_stereoInv, direction_shiftVec_stereoInv, add_assoc, ← add_smul, hab,
        zero_smul, add_zero]
  have hd : ∀ k : ℝ → ℝ, ContDiff ℝ ∞ k →
      ContDiff ℝ ∞ fun x : ℝ × EuclideanSpace ℝ (Fin 4) => shiftVec (k x.1) x.2 := fun k hk => by
    unfold shiftVec
    fun_prop
  obtain ⟨g, hg, hge⟩ := exists_directionDiffeo (F := fun s => shiftVec (s * c))
    (G := fun s => shiftVec (-(s * c))) (hd _ (contDiff_id.mul contDiff_const))
    (hd _ (contDiff_id.mul contDiff_const).neg) (fun _ => hne _) (fun _ => hne _)
    (fun s => hinv _ _ (add_neg_cancel _)) (fun s => hinv _ _ (neg_add_cancel _))
    (fun q => by simp [shiftVec, norm_eq_of_mem_sphere])
  exact ⟨g, hg, fun p => Subtype.ext (by rw [hge, one_mul]; exact direction_shiftVec_stereoInv c p)⟩

end Lasagna

end
