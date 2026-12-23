/-
Straight maps of a side from functions that rest along the collars.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.StepSheet
import Canon.Bridge.Proofs.Sutured.PieceBridge.Copy
import Canon.Lemmas.Manifold.BoundaryExtension
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Direction
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.EmbeddedExtension
import Canon.Lemmas.Sutured.BoundaryCoordinate

/-!
# Straight maps from collars

Functions on the collars of a sutured manifold extend to a manifold in which it is a side.  So the
angle along the sutures extends, and the collars give a band in which every map that is constant
across the annuli is straight.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_contMDiff_collar`
* `FurtherTheorems.ZeroSurgery.isStraight_of_collar`
-/

noncomputable section

open Set Filter Function Topology Real Sutured Sutured.SuturedManifold Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X] [T2Space X]
  [SigmaCompactSpace X] {o₀ : Manifold.Orientation (𝓡 3) X} {h s : X → ℝ} {e : M → X}

/-- **Functions on the collars extend** to the manifold around. -/
theorem exists_contMDiff_collar (hc : γ.IsSideCopy o₀ h s e) {F : Fin γ.numAnnuli → Circle × ℝ → ℝ}
    (hF : ∀ i, ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (F i)) :
    ∃ S : X → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ S ∧
      ∀ i z t, |t| ≤ 1 → S (e (γ.collar i (z, t))) = F i (z, t) := by
  let f : Fin γ.numAnnuli → Circle × ℝ → ℝ := fun i p => smoothTransition (2 - p.2 ^ 2) * F i p
  have hf : ∀ i, ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (f i) := fun i =>
    ((smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))).contMDiff.comp
      contMDiff_snd).mul (hF i)
  let g : (𝓡∂ 3).boundary M → ℝ := fun y => ∑ i, extend (γ.collarToBoundary i) (f i) 0 y
  have hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ g := contMDiff_finsetSum fun i _ =>
    Manifold.contMDiff_extend_zero (γ.isLocalDiffeomorph_collarToBoundary i)
      (γ.injective_collarToBoundary i) (hf i)
      (isCompact_univ.prod (isCompact_Icc (a := -2) (b := 2))) fun p hp => by
        have h2 : 2 < |p.2| := not_le.1 fun h => hp ⟨mem_univ _, abs_le.1 h⟩
        have h3 : smoothTransition (2 - p.2 ^ 2) = 0 := smoothTransition.zero_of_nonpos (by
          nlinarith [sq_abs p.2])
        simp [f, h3]
  obtain ⟨G, hG, hGe⟩ := Manifold.exists_contMDiff_boundary_extension hg
  obtain ⟨S, hS, hSe⟩ := FurtherProofs.PropertyP.exists_contMDiff_apply_eq
    (E := EuclideanSpace ℝ (Fin 3)) (by simp) hc.contMDiff hc.isEmbedding.injective
    hc.injective_mfderiv hG
  refine ⟨S, hS, fun i z t ht => ?_⟩
  have h1 : smoothTransition (2 - t ^ 2) = 1 := smoothTransition.one_of_one_le (by
    nlinarith [sq_abs t, abs_nonneg t])
  rw [hSe]
  refine (hGe (γ.collarToBoundary i (z, t))).trans ((Finset.sum_eq_single i (fun j _ hj => ?_)
    fun h => absurd (Finset.mem_univ i) h).trans ?_)
  · refine extend_apply' _ _ _ fun ⟨p, hp⟩ => ?_
    exact disjoint_left.1 (γ.collar_disjoint hj) (mem_range_self p)
      ⟨(z, t), (congrArg Subtype.val hp).symm⟩
  · rw [(γ.injective_collarToBoundary i).extend_apply]
    show smoothTransition (2 - t ^ 2) * F i (z, t) = F i (z, t)
    rw [h1, one_mul]

/-- **A map that is constant across the annuli is straight.** -/
theorem isStraight_of_collar {P : Piece X} (hc : γ.IsSideCopy o₀ P.height P.sign e) {α : X → ℂ}
    (hα : ∀ i z t, |t| ≤ 1 → α (e (γ.collar i (z, t))) = α (e (γ.collar i (z, 0)))) :
    ∃ δ, P.IsStraight α δ := by
  obtain ⟨δ, ⟨hδ, hδ1⟩, hA, hP, hm⟩ := hc.exists_width
  obtain ⟨a, ha, hae⟩ := exists_contMDiff_collar hc (F := fun i _ => (i : ℝ)) fun i =>
    contMDiff_const
  have hcirc : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) ∞ fun p : Circle × ℝ => (p.1 : ℂ) := by
    have := finrank_real_complex_fact'
    exact (contMDiff_coe_sphere (E := ℂ) (n := 1)).comp contMDiff_fst
  obtain ⟨b, hb, hbe⟩ := exists_contMDiff_collar hc (F := fun _ p => (p.1 : ℂ).re) fun i =>
    Complex.reCLM.contDiff.contMDiff.comp hcirc
  obtain ⟨c, hcs, hce⟩ := exists_contMDiff_collar hc (F := fun _ p => (p.1 : ℂ).im) fun i =>
    Complex.imCLM.contDiff.contMDiff.comp hcirc
  let ζ : X → ℂ := fun x => ⟨b x, c x⟩
  have hζ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ ζ :=
    Complex.equivRealProdCLM.symm.contDiff.contMDiff.comp (hb.prodMk_space hcs)
  have hζe : ∀ i z, ζ (e (γ.collar i (z, 0))) = z := fun i z =>
    Complex.ext (hbe i z 0 (by norm_num)) (hce i z 0 (by norm_num))
  have huniq : ∀ {x : X} {i j : Fin γ.numAnnuli}, |a x - i| < 1 / 2 → |a x - j| < 1 / 2 → i = j :=
    fun {x i j} h1 h2 => by
      have h3 : |(i : ℝ) - j| < 1 := by
        rw [abs_lt] at h1 h2 ⊢
        constructor <;> linarith
      have h4 : |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| < 1 := by exact_mod_cast h3
      exact Fin.ext (by exact_mod_cast sub_eq_zero.1 (Int.abs_lt_one_iff.1 h4))
  let c' : Fin γ.numAnnuli → X × ℝ → X := fun i p =>
    e (γ.collar i (Circle.exp (Complex.arg (ζ p.1)), p.2 / δ))
  open Classical in
  let E : X × ℝ → X := fun p =>
    if h : ∃ i : Fin γ.numAnnuli, |a p.1 - i| < 1 / 2 then c' h.choose p else p.1
  have hE : ∀ {i : Fin γ.numAnnuli} {p : X × ℝ}, |a p.1 - i| < 1 / 2 → E p = c' i p := by
    intro i p h
    have h' : ∃ i : Fin γ.numAnnuli, |a p.1 - i| < 1 / 2 := ⟨i, h⟩
    simp only [E, dif_pos h']
    rw [huniq h'.choose_spec h]
  have hEe : ∀ i z t, E (e (γ.collar i (z, 0)), t) = e (γ.collar i (z, t / δ)) := fun i z t => by
    rw [hE (i := i) (by rw [hae i z 0 (by norm_num), sub_self, abs_zero]; norm_num)]
    show e (γ.collar i (Circle.exp (Complex.arg (ζ (e (γ.collar i (z, 0))))), t / δ)) = _
    rw [hζe, Circle.exp_arg]
  have hsut : ∀ x, P.height x = 0 → |P.sign x| < δ → ∃ i z, x = e (γ.collar i (z, P.sign x / δ)) :=
    fun x hx hxs => by
      obtain ⟨q, hq, rfl⟩ := hc.image_boundary.superset hx
      rw [abs_lt] at hxs
      rcases γ.boundary_eq.subset hq with ((h1 | h1) | h1) | h1
      · linarith [hP q h1]
      · linarith [hm q h1]
      · exact absurd h1 (hc.tori_eq ▸ notMem_empty q)
      · obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 h1
        exact ⟨i, z, by rw [hA i z t (Ioo_subset_Icc_self ht), mul_div_cancel_left₀ _ hδ.ne']⟩
  have hsut0 : ∀ x ∈ P.sutures, ∃ i z, x = e (γ.collar i (z, 0)) := fun x hx => by
    obtain ⟨i, z, h⟩ := hsut x hx.1 (by rw [hx.2, abs_zero]; exact hδ)
    exact ⟨i, z, by rwa [hx.2, zero_div] at h⟩
  have hdiv : ∀ t ∈ Icc (-(δ / 2)) (δ / 2), |t / δ| ≤ 1 := fun t ht => by
    rw [abs_div, abs_of_pos hδ, div_le_one hδ]
    exact (abs_le.2 ht).trans (by linarith)
  refine ⟨δ / 2, half_pos hδ, by linarith,
    {x | ζ x ≠ 0} ∩ ⋃ i : Fin γ.numAnnuli, {x | |a x - i| < 1 / 2}, E, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (isOpen_ne_fun hζ.continuous continuous_const).inter (isOpen_iUnion fun i =>
      isOpen_lt (ha.continuous.sub continuous_const).abs continuous_const)
  · intro x hx
    obtain ⟨i, z, rfl⟩ := hsut0 x hx
    refine ⟨show ζ _ ≠ 0 from hζe i z ▸ Circle.coe_ne_zero z, mem_iUnion.2 ⟨i, ?_⟩⟩
    show |a (e (γ.collar i (z, 0))) - i| < 1 / 2
    rw [hae i z 0 (by norm_num), sub_self, abs_zero]
    norm_num
  · rintro p ⟨⟨hp0, hp⟩, -⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    refine ContMDiffAt.contMDiffWithinAt ?_
    have h1 : ContMDiffAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (c' i) p :=
      (hc.contMDiff _).comp p (((γ.collar i).contMDiff _).comp p
        (((FurtherProofs.PropertyP.contMDiffAt_exp_arg hp0).comp p ((hζ _).comp p
          contMDiffAt_fst)).prodMk (contMDiffAt_snd.div_const δ)))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [((isOpen_lt (ha.continuous.sub continuous_const).abs
      continuous_const).preimage continuous_fst).mem_nhds hi] with q hq using hE hq
  · rintro ⟨x, t⟩ ⟨hx, ht⟩
    obtain ⟨i, z, rfl⟩ := hsut0 x hx
    rw [hEe]
    refine ⟨hc.image_boundary.subset
      (mem_image_of_mem e (γ.collar_subset i (mem_range_self _))), ?_⟩
    rw [hA i z _ (abs_le.1 (hdiv t ht)), mul_div_cancel₀ _ hδ.ne']
    exact abs_le.2 ht
  · rintro ⟨x, t⟩ ⟨hx, ht⟩ ⟨x', t'⟩ ⟨hx', ht'⟩ hxx
    obtain ⟨i, z, rfl⟩ := hsut0 x hx
    obtain ⟨i', z', rfl⟩ := hsut0 x' hx'
    rw [hEe, hEe] at hxx
    have h1 := hc.isEmbedding.injective hxx
    obtain rfl : i = i' := by
      by_contra hne
      exact disjoint_left.1 (γ.collar_disjoint hne) ⟨_, rfl⟩ ⟨_, h1.symm⟩
    obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 ((γ.collar_isEmbedding i).injective h1)
    rw [(div_left_inj' hδ.ne').1 h2]
  · rintro x ⟨hx, hxs⟩
    obtain ⟨i, z, h⟩ := hsut x hx (hxs.trans_lt (half_lt_self hδ))
    refine ⟨(e (γ.collar i (z, 0)), P.sign x), ⟨⟨hc.image_boundary.subset (mem_image_of_mem e
      (γ.collar_subset i (mem_range_self _))), (hA i z 0 (by norm_num)).trans (mul_zero δ)⟩,
        abs_le.1 hxs⟩, ?_⟩
    rw [hEe]
    exact h.symm
  · intro x hx t ht
    obtain ⟨i, z, rfl⟩ := hsut0 x hx
    rw [hEe]
    exact ⟨by rw [hA i z _ (abs_le.1 (hdiv t ht)), mul_div_cancel₀ _ hδ.ne'],
      hα i z _ (hdiv t ht)⟩

end FurtherTheorems.ZeroSurgery

end
