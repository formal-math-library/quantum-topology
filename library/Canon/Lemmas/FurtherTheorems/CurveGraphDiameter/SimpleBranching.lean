/-
Square root coordinates at the branch points of double coverings of the sphere.
-/
import Canon.Lemmas.BranchedCover.Models
import Canon.Lemmas.BranchedCover.SqrtChart
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherTheorems.CurveGraphDiameter.FibreChart
import Canon.Lemmas.FurtherTheorems.CurveGraphDiameter.HalfTranslation
import Canon.Lemmas.Surface.BirmanHilden.Orientation

/-!
# Double coverings of the sphere have simple branch points

Every coordinate of the sphere at a branch point of a double covering is the square of a
coordinate of the covering surface.

## Main results

* `FurtherTheorems.CurveGraphDiameter.isSimplyBranched_of_isBranchedOver`
-/

open Function Metric Set Topology
open Surface.BirmanHilden
open scoped Manifold

noncomputable section

namespace FurtherTheorems.CurveGraphDiameter

/-- A homeomorphism is a covering without branch points. -/
theorem isSimplyBranched_homeomorph {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]
    (e : M ≃ₜ X) : IsSimplyBranched e ∅ := fun x k hx hk =>
  ⟨e.toOpenPartialHomeomorph.trans k, 1, by simpa using hx, by simpa using hk,
    fun y hy => ⟨by simpa using hy, by simp⟩, Or.inr ⟨notMem_empty x, rfl⟩⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  {n : ℕ} {q : M → OnePoint ℂ}

/-- At a branch point of a double covering of the sphere every coordinate of the sphere is the
square of a coordinate of the covering surface. -/
theorem exists_sqrt_chart (hq : IsBranchedOver n q) {x : M} (hx : q x ∈ branchSet n)
    {k : OpenPartialHomeomorph (OnePoint ℂ) ℂ} (hxk : q x ∈ k.source) (hk : k (q x) = 0) :
    ∃ h : OpenPartialHomeomorph M ℂ, x ∈ h.source ∧ h x = 0 ∧
      ∀ y ∈ h.source, q y ∈ k.source ∧ k (q y) = h y ^ 2 := by
  -- a disc in the coordinate that meets the branch set at the point alone
  have hfin : (branchSet n).Finite := ((finite_range _).image _).insert _
  obtain ⟨r, hr, hball⟩ : ∃ r > 0, ∀ z ∈ ball (0 : ℂ) (r ^ 2), z ∈ k.target ∧
      (k.symm z ∈ branchSet n → k.symm z = q x) := by
    have h0 : (0 : ℂ) ∈ k.target := hk ▸ k.map_source hxk
    have hk' : k.symm 0 = q x := by rw [← hk, k.left_inv hxk]
    have h1 : k.symm ⁻¹' (branchSet n \ {q x})ᶜ ∈ 𝓝 (0 : ℂ) :=
      (k.symm.continuousAt h0).preimage_mem_nhds
        ((hfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp [hk']))
    obtain ⟨t, ht, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (k.open_target.mem_nhds h0) h1)
    refine ⟨√t, Real.sqrt_pos.2 ht, fun z hz => ?_⟩
    obtain ⟨h2, h3⟩ := hball (Real.sq_sqrt ht.le ▸ hz)
    exact ⟨h2, fun h => by_contra fun h' => h3 ⟨h, h'⟩⟩
  -- the plane as a disc, compatibly with squares
  let R : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univUnitBall.trans
    (Homeomorph.smulOfNeZero r hr.ne').toOpenPartialHomeomorph
  have hRs : R.source = univ := by
    rw [OpenPartialHomeomorph.trans_source]
    exact univ_inter _
  have hR : IsOpenEmbedding R := R.isOpenEmbedding hRs
  have hR0 : R 0 = 0 := by simp [R]
  have hRneg : ∀ w, R (-w) = -R w := fun w => by
    simp [R, OpenPartialHomeomorph.univUnitBall_apply]
  have hR1 : ∀ w, R w ^ 2 ∈ ball (0 : ℂ) (r ^ 2) := fun w => by
    have h : ‖OpenPartialHomeomorph.univUnitBall w‖ < 1 := mem_ball_zero_iff.1
      (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ w))
    have e : R w = r • OpenPartialHomeomorph.univUnitBall w := rfl
    rw [mem_ball_zero_iff, norm_pow, e, norm_smul, Real.norm_of_nonneg hr.le]
    exact pow_lt_pow_left₀ (mul_lt_of_lt_one_right hr h) (by positivity) two_ne_zero
  have hR2 : ∀ w v : ℂ, w ^ 2 = v ^ 2 ↔ R w ^ 2 = R v ^ 2 := fun w v => by
    rw [sq_eq_sq_iff_eq_or_eq_neg, sq_eq_sq_iff_eq_or_eq_neg, ← hRneg, hR.injective.eq_iff,
      hR.injective.eq_iff]
  obtain ⟨ρ, hρs, hρt, hρ⟩ := exists_openPartialHomeomorph_of_fibres (continuous_pow 2)
    BranchedCover.isOpenMap_sq (hR.continuous.pow 2) (BranchedCover.isOpenMap_sq.comp hR.isOpenMap)
    isOpen_univ fun a _ b _ => hR2 a b
  have hsq : ∀ z : ℂ, ∃ w, w ^ 2 = z := fun z => IsAlgClosed.exists_pow_nat_eq z two_pos
  have hρr : ∀ z, ρ z ∈ ball (0 : ℂ) (r ^ 2) := fun z => by
    obtain ⟨w, rfl⟩ := hsq z
    rw [hρ w (mem_univ w)]
    exact hR1 w
  have hc₀ : IsOpenEmbedding (ρ.trans k.symm) := (ρ.trans k.symm).isOpenEmbedding <| by
    refine eq_univ_of_forall fun z => ?_
    rw [OpenPartialHomeomorph.trans_source, hρs]
    exact ⟨(hsq z).imp fun w hw => ⟨mem_univ w, hw⟩, (hball _ (hρr z)).1⟩
  set c₀ : ℂ → OnePoint ℂ := ⇑(ρ.trans k.symm)
  have hkc : ∀ w, k (c₀ (w ^ 2)) = R w ^ 2 := fun w =>
    (k.right_inv (hball _ (hρr _)).1).trans (hρ w (mem_univ w))
  have hc0 : c₀ 0 = q x := by
    have h : ρ 0 = 0 := by simpa [hR0] using hρ 0 (mem_univ 0)
    show k.symm (ρ 0) = q x
    rw [h, ← hk, k.left_inv hxk]
  let c : ℂ → OnePoint ℂ × ℝ := fun z => (c₀ z, 0)
  have hc : IsEmbedding c := (isEmbedding_prodMkLeft 0).comp hc₀.isEmbedding
  have h0B : c 0 ∈ branchSet n ×ˢ (univ : Set ℝ) :=
    ⟨(hc0.symm ▸ hx : c₀ 0 ∈ branchSet n), mem_univ _⟩
  have hB : ∀ z, z ≠ 0 → c z ∉ branchSet n ×ˢ (univ : Set ℝ) := fun z hz h =>
    hz (hc₀.injective (((hball _ (hρr z)).2 h.1).trans hc0.symm))
  have hW : ∀ y, Prod.map q (id : ℝ → ℝ) y ∈ range c ↔ q y.1 ∈ range c₀ ∧ y.2 = 0 := by
    rintro ⟨y, t⟩
    simp [c, Prod.ext_iff, eq_comm]
  have hWo : IsOpen (q ⁻¹' range c₀) := hc₀.isOpen_range.preimage hq.continuous_fun
  have hconn : IsPreconnected (Prod.map q (id : ℝ → ℝ) ⁻¹' (c '' {0}ᶜ)) := by
    have h1 : IsPreconnected (q ⁻¹' range c₀) := by
      convert (BranchedCover.isPreconnected_preimage_of_mem hq (isPreconnected_range hc.continuous)
        (mem_range_self 0) h0B).image Prod.fst continuous_fst.continuousOn using 1
      ext y
      exact ⟨fun h => ⟨(y, 0), (hW _).2 ⟨h, rfl⟩, rfl⟩, fun ⟨z, hz, e⟩ => e ▸ ((hW z).1 hz).1⟩
    have h2 := (Manifold.isPreconnected_diff_finite (I := 𝓡 2)
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) hWo h1
      (fun _ _ => BoundarylessManifold.isInteriorPoint) (finite_singleton x)).image
      (fun y => (y, (0 : ℝ))) (by fun_prop)
    convert h2 using 1
    obtain ⟨y₀, -, huniq⟩ := BranchedCover.existsUnique_of_mem hq h0B
    have hx' : ∀ y, q y = q x → y = x := fun y hy => by
      have h3 := huniq (y, 0) (Prod.ext (hy.trans hc0.symm) rfl)
      rw [← huniq (x, 0) (Prod.ext hc0.symm rfl)] at h3
      exact congrArg Prod.fst h3
    ext ⟨y, t⟩
    constructor
    · rintro ⟨z, hz, e⟩
      obtain ⟨e1, rfl⟩ := Prod.ext_iff.1 e
      exact ⟨y, ⟨⟨z, e1⟩, fun h => hz (hc₀.injective (e1.trans ((congrArg q h).trans hc0.symm)))⟩,
        rfl⟩
    · rintro ⟨y, ⟨⟨z, hz⟩, hy⟩, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
      refine ⟨z, fun h => hy (hx' _ ?_), Prod.ext hz rfl⟩
      rw [← hz, h, hc0]
  obtain ⟨G, hG, hGp, hGr⟩ := BranchedCover.exists_sqrt_chart hq hc h0B hB hconn
  have hG0 : ∀ w, (G w).2 = 0 := fun w => congrArg Prod.snd (hGp w)
  have hqG : ∀ w, q (G w).1 = c₀ (w ^ 2) := fun w => congrArg Prod.fst (hGp w)
  have hg : IsOpenEmbedding fun w => (G w).1 := by
    refine ⟨IsEmbedding.of_comp (g := fun y => (y, (0 : ℝ))) (continuous_fst.comp hG.continuous)
      (by fun_prop) ?_, ?_⟩
    · convert hG using 1
      exact funext fun w => Prod.ext rfl (hG0 w).symm
    · convert hWo using 1
      ext y
      refine ⟨fun ⟨w, hw⟩ => ⟨w ^ 2, hw ▸ (hqG w).symm⟩, fun hy => ?_⟩
      obtain ⟨w, hw⟩ : (y, (0 : ℝ)) ∈ range G := hGr ▸ (hW _).2 ⟨hy, rfl⟩
      exact ⟨w, congrArg Prod.fst hw⟩
  have hxW : x ∈ range fun w => (G w).1 := by
    obtain ⟨w, hw⟩ : (x, (0 : ℝ)) ∈ range G := hGr ▸ (hW _).2 ⟨⟨0, hc0⟩, rfl⟩
    exact ⟨w, congrArg Prod.fst hw⟩
  have hs : ((hg.toOpenPartialHomeomorph _).symm.trans R).source = range fun w => (G w).1 := by
    rw [OpenPartialHomeomorph.trans_source, hRs]
    simp
  have hkey : ∀ w, (hg.toOpenPartialHomeomorph _).symm.trans R (G w).1 = R w := fun w =>
    congrArg R ((hg.toOpenPartialHomeomorph _).left_inv (mem_univ w))
  refine ⟨(hg.toOpenPartialHomeomorph _).symm.trans R, hs ▸ hxW, ?_, fun y hy => ?_⟩
  · obtain ⟨w, rfl⟩ := hxW
    have hw : w ^ 2 = 0 := hc₀.injective ((hqG w).symm.trans hc0.symm)
    rw [hkey, pow_eq_zero_iff two_ne_zero |>.1 hw, hR0]
  · rw [hs] at hy
    obtain ⟨w, rfl⟩ := hy
    rw [hkey, hqG]
    exact ⟨k.map_target (hball _ (hρr _)).1, hkc w⟩

omit [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] in
/-- A double covering of the sphere is an open map. -/
theorem isOpenMap_of_isBranchedOver (hq : IsBranchedOver n q) : IsOpenMap q := fun V hV => by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  have h := BranchedCover.image_mem_nhds hq (hV.prod isOpen_univ) (y := (x, (0 : ℝ)))
    ⟨hx, mem_univ _⟩
  have hc : Continuous fun y : OnePoint ℂ => (y, (0 : ℝ)) := by fun_prop
  refine Filter.mem_of_superset (hc.continuousAt.preimage_mem_nhds h) ?_
  rintro y ⟨z, hz, e⟩
  exact ⟨z.1, hz.1, congrArg Prod.fst e⟩

/-- Double coverings of the sphere have simple branch points. -/
theorem isSimplyBranched_of_isBranchedOver (hq : IsBranchedOver n q) :
    IsSimplyBranched q (q ⁻¹' branchSet n) := by
  intro x k hxk hk
  by_cases hx : q x ∈ branchSet n
  · obtain ⟨h, h1, h2, h3⟩ := exists_sqrt_chart hq hx hxk hk
    exact ⟨h, 2, h1, h2, h3, Or.inl ⟨hx, rfl⟩⟩
  obtain ⟨U, hU, hxU, -, hinj⟩ := hq.exists_isOpen_injOn hx
  have : Nonempty M := ⟨x⟩
  obtain ⟨E, hEs, -, hE⟩ := exists_openPartialHomeomorph_of_fibres continuous_id IsOpenMap.id
    hq.continuous_fun (isOpenMap_of_isBranchedOver hq) hU fun a ha b hb =>
      ⟨fun h => congrArg q h, fun h => hinj ha hb h⟩
  rw [image_id] at hEs
  have hs : ∀ y, y ∈ (E.trans k).source ↔ y ∈ U ∧ q y ∈ k.source := fun y => by
    rw [OpenPartialHomeomorph.trans_source, hEs]
    exact and_congr_right fun hy => by rw [mem_preimage, ← hE y hy]; rfl
  have hkE : ∀ y ∈ U, E.trans k y = k (q y) := fun y hy => congrArg k (hE y hy)
  exact ⟨E.trans k, 1, (hs x).2 ⟨hxU, hxk⟩, (hkE x hxU).trans hk,
    fun y hy => ⟨((hs y).1 hy).2, by rw [hkE y ((hs y).1 hy).1, pow_one]⟩, Or.inr ⟨hx, rfl⟩⟩

end FurtherTheorems.CurveGraphDiameter

end
