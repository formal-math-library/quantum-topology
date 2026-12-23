/-
A diagram made of a smaller one and moving strands around it has the same value.
-/
import Canon.Lemmas.Lasagna.Cutting.ImageFrames
import Canon.Lemmas.Lasagna.TwoHandle.Unique.Shell.Turned
import Canon.Lemmas.Lasagna.UnitBall.BallCongr
import Canon.Lemmas.Lasagna.UnitBall.ImageDiagram

/-!
# Diagrams with moving strands around them

If a diagram consists of another one scaled by `c` and, for the radii from `c` to `1`, of the
sheets of strands that move along paths which rest near `1`, with any field, then both have the
same class of value: after a change of the radius the one is inserted into a diagram of moving
strands.

## Main results

* `Lasagna.cabledValue_eq_of_sheets`.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {A : Theory.{v} R N} {T : Knot.Tube L}
  {ι : Type} [Fintype ι] [LinearOrder ι] {Ls : ι → SphereLink}
  {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- **Moving strands around a diagram keep its value.** -/
theorem cabledValue_eq_of_sheets (hT : TwistModel.TwistInvariant A T)
    {D₀ D : Diagram Ls (cable T k)} {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) {π : CablePerm k}
    {γ V : Strand k → ℝ → ℂ} (hγs : ∀ a, ContDiff ℝ ∞ (γ a)) (hVs : ∀ a, ContDiff ℝ ∞ (V a))
    (hγc : ∀ a, γ a c = a.point ∧ γ a 1 = (π.onStrands a).point)
    (hVc : ∀ a, V a c = Complex.I ∧ V a 1 = Complex.I) (hγn : ∀ a r, ‖γ a r‖ < 1)
    (hγi : ∀ a a' r, a.1 = a'.1 → γ a r = γ a' r → a = a') (hV0 : ∀ a r, V a r ≠ 0)
    (hrest : ∀ᶠ r in 𝓝 1, ∀ a, γ a r = γ a 1)
    (hball : ∀ j, ∀ p ∈ closedBall (0 : E4) 1, (D.ball j).toFun p = c • (D₀.ball j).toFun p)
    (hcar : D.surface.carrier =
      (fun x : E4 => c • x) '' D₀.surface.carrier ∪ sheetPoints T γ (Icc c 1))
    (hCF : Prod.map (tangentMap (𝓡 4) (𝓡 4) fun x : E4 => c • x)
      (tangentMap (𝓡 4) (𝓡 4) fun x : E4 => c • x) '' D₀.surface.frames ⊆ D.surface.frames)
    (hSF : sheetBases T γ (Icc c 1) ⊆ D.surface.frames)
    (hCN : tangentMap (𝓡 4) (𝓡 4) (fun x : E4 => c • x) '' D₀.surface.normal ⊆ D.surface.normal)
    (hSN : sheetVectors T γ V (Icc c 1) ⊆ D.surface.normal)
    (d : ι → ℤ × ℤ) (v : ∀ j, A.space (Ls j) (d j)) :
    cabledValue A D d v = cabledValue A D₀ d v := by
  obtain ⟨hc0, hc1⟩ := hc
  obtain ⟨G, G₁, κ, κ', hκ, hκ', hGG, hback, hforth⟩ :=
    exists_isRadialChange (a := c) (b := 1 / 2) ⟨hc0, hc1⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨D₄, ⟨hD₄b, hD₄c, hD₄f, hD₄n⟩, -⟩ :=
    (isBallIsotopy_of_supportedFamily hκ.supported).exists_image_diagram 1 D
  set J : Set ℝ := Icc (1 / 2 : ℝ) 1
  set K : Set ℝ := Icc c 1
  have hpath : IsBraidPath π fun a r => γ a (κ' r) := by
    refine ⟨fun a => (hγs a).comp hκ'.contDiff_radius, fun a => ⟨?_, ?_⟩, fun a r _ => hγn a _,
      fun a a' r _ => hγi a a' _⟩
    · change γ a (κ' _) = _
      rw [hκ'.map_radius]; exact (hγc a).1
    · change γ a (κ' _) = _
      rw [hκ'.map_one]; exact (hγc a).2
  have hVe : ∀ a, V a (κ' (1 / 2)) = Complex.I ∧ V a (κ' 1) = Complex.I := fun a => by
    rw [hκ'.map_radius, hκ'.map_one]
    exact hVc a
  obtain ⟨E, hE, hEc, hEf, hEn⟩ := hpath.exists_fieldDiagram T (V := fun a r => V a (κ' r))
    (fun a => (hVs a).comp hκ'.contDiff_radius) (fun a r _ => hV0 a _) hVe
  obtain ⟨b₁, hb₁, hb₁r⟩ : ∃ b₁ ∈ Ioo (1 / 2 : ℝ) 1, ∀ r ∈ Icc b₁ 1, ∀ a,
      γ a (κ' r) = γ a (κ' 1) := by
    obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1
      ((hκ'.contDiff_radius.continuous.tendsto 1).eventually
        (p := fun r => ∀ a, γ a r = γ a 1) (by rw [hκ'.map_one]; exact hrest))
    refine ⟨max ((l + 1) / 2) (3 / 4), ⟨lt_max_of_lt_right (by norm_num),
      max_lt (by linarith) (by norm_num)⟩, fun r hr a => ?_⟩
    rw [hκ'.map_one]
    exact hlu ⟨by linarith [le_max_left ((l + 1) / 2) (3 / 4 : ℝ), hr.1], by linarith [hr.2]⟩ a
  have hact : ActsOnRays (G₁ 1) κ' J :=
    ⟨(hκ'.supported.contDiff 1).differentiable (by simp), hκ'.contDiff_radius,
      hκ'.deriv_pos (by norm_num) (by norm_num) hc1,
      fun r hr => hκ'.eventually_apply_smul (by linarith [hr.1])⟩
  have himg : κ' '' J = K := Subset.antisymm hκ'.mapsTo.image_subset
    fun r hr => ⟨κ r, hκ.mapsTo hr, hback r hr⟩
  have hEK : G₁ 1 '' E.surface.carrier = sheetPoints T γ K := by
    rw [hEc, ← himg, ← hact.image_sheetPoints]
    exact congrArg _ (Set.ext fun _ => mem_strandCylinders_iff)
  have hEKf : Prod.map (tangentMap (𝓡 4) (𝓡 4) (G₁ 1)) (tangentMap (𝓡 4) (𝓡 4) (G₁ 1)) ''
      E.surface.frames = sheetBases T γ K := by
    rw [hEf, ← himg, ← hact.image_sheetBases hγs]
    rfl
  have hEKn : tangentMap (𝓡 4) (𝓡 4) (G₁ 1) '' E.surface.normal = sheetVectors T γ V K := by
    rw [hEn, ← himg, ← hact.image_sheetVectors]
  -- everything in the diagram comes from the small one or from the sheets
  have hDF : D.surface.frames = Prod.map (tangentMap (𝓡 4) (𝓡 4) fun x : E4 => c • x)
      (tangentMap (𝓡 4) (𝓡 4) fun x : E4 => c • x) '' D₀.surface.frames ∪ sheetBases T γ K := by
    refine Subset.antisymm (fun q hq => ?_) (union_subset hCF hSF)
    have hp := (D.surface.proj_mem_carrier_of_mem_frames hq).1
    rw [hcar, ← hEK] at hp
    rcases hp with hp | hp
    · exact Or.inl (Surface.mem_frames_image _ _ hCF hq hp)
    · exact Or.inr (hEKf ▸ Surface.mem_frames_image _ _ (hEKf.symm ▸ hSF) hq hp)
  have hDN : D.surface.normal = tangentMap (𝓡 4) (𝓡 4) (fun x : E4 => c • x) ''
      D₀.surface.normal ∪ sheetVectors T γ V K := by
    refine Subset.antisymm (fun q hq => ?_) (union_subset hCN hSN)
    have hp := D.surface.proj_mem_carrier_of_mem_normal hq
    rw [hcar, ← hEK] at hp
    rcases hp with hp | hp
    · exact Or.inl (Surface.mem_normal_image _ _ hCN hq hp)
    · exact Or.inr (hEKn ▸ Surface.mem_normal_image _ _ (hEKn.symm ▸ hSN) hq hp)
  -- so after the change of the radius it is the small one inserted into the moving strands
  have hGd : ∀ x, MDifferentiableAt (𝓡 4) (𝓡 4) (G 1) x := fun x =>
    ((hκ.supported.contDiff 1).differentiable (by simp) x).mdifferentiableAt
  have hGG' : ∀ q, tangentMap (𝓡 4) (𝓡 4) (G 1) (tangentMap (𝓡 4) (𝓡 4) (G₁ 1) q) = q :=
    fun q => by
      rw [← tangentMap_comp_at q (hGd _)
        ((hκ'.supported.contDiff 1).differentiable (by simp) _).mdifferentiableAt,
        show G 1 ∘ G₁ 1 = id from funext fun x => (hGG x).2, tangentMap_id]
      rfl
  have hGc : ∀ p : E4, ‖p‖ ≤ 1 → G 1 (c • p) = (E.ball ()).toFun p := fun p hp => by
    rw [hκ.apply_of_le _ (by
      rw [norm_smul, Real.norm_of_nonneg hc0.le]; exact mul_le_of_le_one_right hc0.le hp),
      smul_smul, div_mul_cancel₀ _ hc0.ne', hE p (mem_closedBall_zero_iff.2 hp)]
  have hGct : ∀ q : TangentBundle (𝓡 4) E4, q.proj ∈ closedBall (0 : E4) 1 →
      tangentMap (𝓡 4) (𝓡 4) (G 1) (tangentMap (𝓡 4) (𝓡 4) (fun x : E4 => c • x) q) =
        tangentMap (𝓡 4) (𝓡 4) (E.ball ()).toFun q := fun q hq => by
    have hd : MDifferentiableAt (𝓡 4) (𝓡 4) (fun x : E4 => c • x) q.proj :=
      (differentiableAt_id.const_smul c).mdifferentiableAt
    rw [← tangentMap_comp_at q (hGd _) hd]
    exact tangentMap_eq_of_eqOn_closedBall (fun p hp => hGc p (mem_closedBall_zero_iff.1 hp)) hq
      ((hGd _).comp _ hd) ((E.ball ()).mdifferentiableAt_toFun hq)
  have hunion : Surface.IsUnionAlong (E.ball ()) E.surface D₀.surface D₄.surface := by
    refine ⟨?_, ?_, ?_⟩
    · rw [← hD₄c, hcar, ← hEK, image_union, image_image, image_image, union_comm]
      congr 1
      · exact (image_congr fun x _ => (hGG x).2).trans (image_id' _)
      · exact image_congr fun p hp => hGc p (mem_closedBall_zero_iff.1 (D₀.carrier_subset' hp))
    · rw [← hD₄f, hDF, ← hEKf, image_union, image_image, image_image, union_comm]
      congr 1
      · exact (image_congr fun q _ => Prod.ext (hGG' q.1) (hGG' q.2)).trans (image_id' _)
      · exact image_congr fun q hq => Prod.ext
          (hGct _ (D₀.carrier_subset' (D₀.surface.proj_mem_carrier_of_mem_frames hq).1))
          (hGct _ (D₀.carrier_subset' (D₀.surface.proj_mem_carrier_of_mem_frames hq).2))
    · rw [← hD₄n, hDN, ← hEKn, image_union, image_image, image_image, union_comm]
      congr 1
      · exact (image_congr fun q _ => hGG' q).trans (image_id' _)
      · exact image_congr fun q hq =>
          hGct _ (D₀.carrier_subset' (D₀.surface.proj_mem_carrier_of_mem_normal hq))
  have hins : ∀ j, ∀ p ∈ closedBall (0 : E4) 1,
      (D₄.ball j).toFun p = (E.ball ()).toFun ((D₀.ball j).toFun p) := fun j p hp => by
    rw [hD₄b j p hp, hball j p hp, hGc _ (mem_closedBall_zero_iff.1
      (ball_subset_closedBall (D₀.image_subset' j (mem_image_of_mem _ hp))))]
  calc cabledValue A D d v = cabledValue A D₄ d v :=
        (cabledValue_eq_of_isImageUnder hκ.supported ⟨hD₄b, hD₄c, hD₄f, hD₄n⟩ d v).symm
    _ = cabledValue A E (fun _ => D₀.surface.degree N d) (fun _ => A.evaluate D₀ d v) :=
        cabledValue_of_oneBall D₀ E D₄ hins hunion d v
    _ = cableClass A T k (DirectSum.of (fun p => A.space (cable T k) p) (D₀.surface.degree N d)
          (A.evaluate D₀ d v)) :=
        hpath.cabledValue_fieldDiagram hT hb₁
          (fun a r hr => hb₁r r hr a)
          (fun a => (hVs a).comp hκ'.contDiff_radius) (fun a r _ => hV0 a _) hVe hE hEc hEf hEn _ _
    _ = cabledValue A D₀ d v := (cabledValue_eq D₀ d v).symm

end Lasagna

end
