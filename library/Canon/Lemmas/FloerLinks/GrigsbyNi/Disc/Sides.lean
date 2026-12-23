/-
The two sides of a level disc of the infinite cylinder.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Disc.LayerStack

/-!
# Sides of a level disc

A flattening of a level disc is a diffeomorphism supported in the open infinite cylinder that
carries the level onto it.  Its height is a function without critical points which is the height
near infinity and takes the level exactly on the disc; which points lie above the disc does not
depend on the flattening.

## Main definitions and results

* `FloerLinks.GrigsbyNi.IsFlattening`, `FloerLinks.GrigsbyNi.flatHeight`.
* `FloerLinks.GrigsbyNi.IsFlattening.lt_flatHeight_iff`: the sides are well defined.
* `FloerLinks.GrigsbyNi.IsFlattening.fderiv_flatHeight`: the differential along the disc.
-/

open Set Metric Topology Filter Function
open scoped ContDiff Manifold

noncomputable section

namespace FloerLinks

namespace GrigsbyNi

/-- A diffeomorphism supported in a compact part of the open infinite cylinder that carries the
level `h` of the closed disc onto the disc `D`. -/
structure IsFlattening (h : ℝ) (D : ℂ → ℂ × ℝ) (G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) : Prop where
  image : G '' (closedBall 0 1 ×ˢ {h}) = D '' closedBall 0 1
  support : ∃ K, IsCompact K ∧ K ⊆ ball (0 : ℂ) 1 ×ˢ univ ∧ ∀ p ∉ K, G p = p

/-- The height in the coordinates of a flattening. -/
def flatHeight (G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (p : ℂ × ℝ) : ℝ := (G.symm p).2

/-- The height in flat coordinates is smooth. -/
theorem contDiff_flatHeight (G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) : ContDiff ℝ ∞ (flatHeight G) :=
  contDiff_snd.comp G.symm.contDiff

/-- The height in flat coordinates of a point given in them. -/
theorem flatHeight_apply (G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (p : ℂ × ℝ) : flatHeight G (G p) = p.2 := by
  simp [flatHeight]

/-- The vertical direction of flat coordinates raises the flat height at unit rate. -/
theorem fderiv_flatHeight_vertical (G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (p : ℂ × ℝ) :
    fderiv ℝ (flatHeight G) p (fderiv ℝ G (G.symm p) (0, 1)) = 1 := by
  have h1 : HasFDerivAt (fun q => flatHeight G (G q))
      ((fderiv ℝ (flatHeight G) p).comp (fderiv ℝ G (G.symm p))) (G.symm p) := by
    refine HasFDerivAt.comp (g := flatHeight G) (G.symm p) ?_
      (G.contDiff.differentiable (by simp) _).hasFDerivAt
    rw [G.apply_symm_apply]
    exact ((contDiff_flatHeight G).differentiable (by simp) p).hasFDerivAt
  rw [show (fun q => flatHeight G (G q)) = Prod.snd from funext (flatHeight_apply G)] at h1
  exact DFunLike.congr_fun (h1.unique hasFDerivAt_snd) (0, 1)

variable {h : ℝ} {D : ℂ → ℂ × ℝ} {G G' : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

namespace IsFlattening

variable (hG : IsFlattening h D G)

include hG in
/-- A flattening fixes the outside of the open infinite cylinder. -/
theorem apply_of_le {p : ℂ × ℝ} (hp : 1 ≤ ‖p.1‖) : G p = p ∧ G.symm p = p := by
  obtain ⟨K, -, hKU, hfix⟩ := hG.support
  have h1 : G p = p := hfix p fun hK => (mem_ball_zero_iff.1 (hKU hK).1).not_ge hp
  exact ⟨h1, G.symm_apply_eq.2 h1.symm⟩

include hG in
/-- A flattening keeps the open infinite cylinder. -/
theorem norm_fst_lt {p : ℂ × ℝ} (hp : ‖p.1‖ < 1) : ‖(G p).1‖ < 1 ∧ ‖(G.symm p).1‖ < 1 := by
  constructor
  · by_contra hc
    have := (hG.apply_of_le (not_lt.1 hc)).2
    rw [G.symm_apply_apply] at this
    exact hc (by rwa [← this])
  · by_contra hc
    have := (hG.apply_of_le (not_lt.1 hc)).1
    rw [G.apply_symm_apply] at this
    exact hc (by rwa [← this])

include hG in
/-- Outside the open infinite cylinder the flat height is the height. -/
theorem flatHeight_of_le {p : ℂ × ℝ} (hp : 1 ≤ ‖p.1‖) : flatHeight G p = p.2 := by
  rw [flatHeight, (hG.apply_of_le hp).2]

include hG in
/-- In the closed cylinder the flat height is the level exactly on the disc. -/
theorem flatHeight_eq_iff {p : ℂ × ℝ} (hp : ‖p.1‖ ≤ 1) :
    flatHeight G p = h ↔ p ∈ D '' closedBall 0 1 := by
  rw [← hG.image]
  constructor
  · intro he
    refine ⟨G.symm p, ⟨mem_closedBall_zero_iff.2 ?_, he⟩, G.apply_symm_apply p⟩
    rcases hp.lt_or_eq with h1 | h1
    · exact (hG.norm_fst_lt h1).2.le
    · rw [(hG.apply_of_le h1.ge).2, h1]
  · rintro ⟨q, hq, rfl⟩
    rw [flatHeight_apply]
    exact hq.2

include hG in
/-- The points at the level outside and on the disc are those of the flat height `h`. -/
theorem image_level : G '' (univ ×ˢ {h}) = D '' closedBall 0 1 ∪ {p | 1 ≤ ‖p.1‖ ∧ p.2 = h} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨q, ⟨-, hq : q.2 = h⟩, rfl⟩
    rcases lt_or_ge ‖q.1‖ 1 with h1 | h1
    · exact Or.inl ((hG.flatHeight_eq_iff (hG.norm_fst_lt h1).1.le).1
        ((flatHeight_apply G q).trans hq))
    · exact Or.inr (by rw [(hG.apply_of_le h1).1]; exact ⟨h1, hq⟩)
  · rintro p (hp | ⟨hp, hp2⟩)
    · rw [← hG.image] at hp
      exact image_mono (prod_mono_left (subset_univ _)) hp
    · exact ⟨p, ⟨mem_univ _, hp2⟩, (hG.apply_of_le hp).1⟩

include hG in
/-- **The sides are well defined**: two flattenings of one disc have the same points above it. -/
theorem lt_flatHeight_iff (hG' : IsFlattening h D G') (p : ℂ × ℝ) :
    h < flatHeight G p ↔ h < flatHeight G' p := by
  suffices key : ∀ A B : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsFlattening h D A → IsFlattening h D B →
      ∀ p, h < flatHeight A p → h < flatHeight B p from ⟨key G G' hG hG' p, key G' G hG' hG p⟩
  intro A B hA hB p hp
  by_contra hle
  have hne : ∀ q : ℂ × ℝ, h < q.2 → flatHeight B (A q) ≠ h := fun q hq he => by
    have hm : B.symm (A q) ∈ univ ×ˢ {h} := ⟨mem_univ _, he⟩
    have h1 : A q ∈ A '' (univ ×ˢ {h}) := by
      rw [hA.image_level, ← hB.image_level]
      exact ⟨_, hm, B.apply_symm_apply _⟩
    obtain ⟨q', hq', hqe⟩ := h1
    exact hq.ne' (A.injective hqe ▸ hq'.2)
  -- the upper half space is connected and far away it is fixed by both
  have hc : Continuous fun q => flatHeight B (A q) :=
    (contDiff_flatHeight B).continuous.comp A.continuous
  have hfar : flatHeight B (A ((2 : ℂ), h + 1)) = h + 1 := by
    have h2 : (1 : ℝ) ≤ ‖(((2 : ℂ), h + 1) : ℂ × ℝ).1‖ := by simp
    rw [(hA.apply_of_le h2).1, hB.flatHeight_of_le h2]
  have hq : A.symm p ∈ (univ : Set ℂ) ×ˢ Ioi h := ⟨mem_univ _, hp⟩
  obtain ⟨q, hqm, hqe⟩ :=
    (isPreconnected_univ.prod isPreconnected_Ioi).intermediate_value hq
      (show ((2 : ℂ), h + 1) ∈ (univ : Set ℂ) ×ˢ Ioi h from ⟨mem_univ _, by simp⟩)
      hc.continuousOn (show h ∈ Icc _ _ from ⟨by simpa using not_lt.1 hle, by rw [hfar]; linarith⟩)
  exact hne q hqm.2 hqe

include hG in
/-- The sides are well defined, non strictly. -/
theorem le_flatHeight_iff (hG' : IsFlattening h D G') (p : ℂ × ℝ) :
    h ≤ flatHeight G p ↔ h ≤ flatHeight G' p := by
  have heq : ∀ A B : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), IsFlattening h D A → IsFlattening h D B →
      flatHeight A p = h → flatHeight B p = h := fun A B hA hB he => by
    have h1 : p ∈ B '' (univ ×ˢ {h}) := by
      rw [hB.image_level, ← hA.image_level]
      exact ⟨A.symm p, ⟨mem_univ _, he⟩, A.apply_symm_apply p⟩
    obtain ⟨q, hq, rfl⟩ := h1
    exact (flatHeight_apply B q).trans hq.2
  rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hG.lt_flatHeight_iff hG']
  exact or_congr_right ⟨fun e => (heq G G' hG hG' e.symm).symm, fun e => (heq G' G hG' hG e.symm).symm⟩

include hG in
/-- **The differential along the disc**: at a point of the open disc the differential of the flat
height vanishes exactly on the tangent plane. -/
theorem fderiv_flatHeight (hD : IsLevelDisc h D) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (v : ℂ × ℝ) :
    fderiv ℝ (flatHeight G) (D z) v = 0 ↔ v ∈ range (fderiv ℝ D z) := by
  have hconst : (fun w => flatHeight G (D w)) =ᶠ[𝓝 z] fun _ => h := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (hG.flatHeight_eq_iff (hD.mapsTo w hw).le).2
      ⟨w, ball_subset_closedBall hw, rfl⟩
  set L := fderiv ℝ (flatHeight G) (D z)
  have hzero : ∀ w, L (fderiv ℝ D z w) = 0 := fun w => by
    have h1 : HasFDerivAt (fun w => flatHeight G (D w)) (L.comp (fderiv ℝ D z)) z :=
      ((contDiff_flatHeight G).differentiable (by simp) _).hasFDerivAt.comp z
        (hD.contDiff.differentiable (by simp) z).hasFDerivAt
    exact DFunLike.congr_fun (h1.unique ((hasFDerivAt_const h z).congr_of_eventuallyEq hconst)) w
  have hle : LinearMap.range (fderiv ℝ D z).toLinearMap ≤ LinearMap.ker L.toLinearMap := by
    rintro _ ⟨w, rfl⟩
    exact hzero w
  have heq : LinearMap.range (fderiv ℝ D z).toLinearMap = LinearMap.ker L.toLinearMap := by
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    rw [LinearMap.finrank_range_of_inj (hD.immersed z hz)]
    have hsurj : LinearMap.range L.toLinearMap = ⊤ := by
      refine LinearMap.range_eq_top.2 fun r =>
        ⟨r • fderiv ℝ G (G.symm (D z)) (0, 1), ?_⟩
      rw [map_smul]
      show r • L _ = r
      rw [fderiv_flatHeight_vertical, smul_eq_mul, mul_one]
    have := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
    rw [hsurj, finrank_top] at this
    simp only [Module.finrank_self, Module.finrank_prod, Complex.finrank_real_complex] at this ⊢
    omega
  exact (Set.ext_iff.1 (congrArg (SetLike.coe) heq) v).symm

end IsFlattening

/-- The layer flattening is one of each of its discs. -/
theorem exists_layer_flattening {a b : ℝ} (hab : a < b) {D₀ D₁ : ℂ → ℂ × ℝ}
    (h₀ : IsLevelDisc a D₀) (h₁ : IsLevelDisc b D₁)
    (hdisj : Disjoint (D₀ '' ball 0 1) (D₁ '' ball 0 1)) :
    ∃ G, IsFlattening a D₀ G ∧ IsFlattening b D₁ G := by
  obtain ⟨G, ha, hb, hK⟩ := exists_diffeomorph_layer hab h₀ h₁ hdisj
  exact ⟨G, ⟨ha, hK⟩, ⟨hb, hK⟩⟩

end GrigsbyNi

end FloerLinks
