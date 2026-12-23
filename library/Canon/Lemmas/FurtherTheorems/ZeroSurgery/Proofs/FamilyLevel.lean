/-
Levels of families of functions.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.GeneralTurn

/-!
# Levels of families

A compact part of a level, cut off transversally by a second function, has copies among the levels
of nearby members of a family.

## Main results

* `FurtherTheorems.ZeroSurgery.eventually_nonempty_homeomorph_level`
-/

noncomputable section

open Set Filter Function Topology Metric Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The product box with a parameter. -/
theorem exists_productBox_prod {G : N × V → F} {f : N × V → ℝ} {W C : Set (N × V)}
    (hW : IsOpen W) (hG : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, V)) 𝓘(ℝ, F) ∞ G W)
    (hf : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, V)) 𝓘(ℝ, ℝ) ∞ f W)
    (hCeq : C = {x | x ∈ W ∧ 0 ≤ f x ∧ G x = 0}) (hC : IsCompact C)
    (hreg : ∀ x ∈ C, Surjective (mfderiv ((𝓡 3).prod 𝓘(ℝ, V)) 𝓘(ℝ, F) G x))
    (hregf : ∀ x ∈ C, f x = 0 →
      Surjective (mfderiv ((𝓡 3).prod 𝓘(ℝ, V)) 𝓘(ℝ, F × ℝ) (fun y => (G y, f y)) x)) :
    ∃ O : Set (N × V), IsOpen O ∧ C ⊆ O ∧ O ⊆ W ∧ ∃ r₀ > (0 : ℝ), ∀ r ∈ Ioc 0 r₀,
      ∃ e : {x | x ∈ O ∧ 0 ≤ f x ∧ G x ∈ ball (0 : F) r} ≃ₜ C × ball (0 : F) r,
        (∀ x, ((e x).2 : F) = G x.1) ∧ (∀ x, f x.1 = 0 ↔ f (e x).1.1 = 0) ∧
        ∀ x, x.1 ∈ C → (e x).1.1 = x.1 := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3) × V) (N × V) :=
    prodChartedSpace (EuclideanSpace ℝ (Fin 3)) N V V
  have : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × V) ∞ (N × V) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod N V
  rw [← modelWithCornersSelf_prod] at hG hf
  refine exists_productBox (E := EuclideanSpace ℝ (Fin 3) × V) (M := N × V) hW hG hf hCeq hC ?_ ?_
  · rw [modelWithCornersSelf_prod]
    exact hreg
  · rw [modelWithCornersSelf_prod]
    exact hregf

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [FiniteDimensional ℝ V] [FiniteDimensional ℝ F] in
/-- The parameter and a map are submersive together where the map alone is for fixed parameter. -/
theorem surjective_snd_prod_iff {K : N × V → F} {q : N × V}
    (hK : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ, V)) 𝓘(ℝ, F) K q) :
    Surjective (mfderiv ((𝓡 3).prod 𝓘(ℝ, V)) 𝓘(ℝ, V × F) (fun y => (y.2, K y)) q) ↔
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, F) (fun y => K (y, q.2)) q.1) := by
  have hpair (u : EuclideanSpace ℝ (Fin 3)) (p : V) :
      (show V × F from mfderiv ((𝓡 3).prod 𝓘(ℝ, V)) 𝓘(ℝ, V × F) (fun y => (y.2, K y)) q (u, p)) =
        (p, (show F from mfderiv (𝓡 3) 𝓘(ℝ, F) (fun y => K (y, q.2)) q.1 u) +
          (show F from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, F) (fun y => K (q.1, y)) q.2 p)) := by
    have h2 : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) (Prod.snd : N × V → V) q :=
      mdifferentiableAt_snd
    have h := (h2.prodMk_space hK).hasMFDerivAt
    refine Prod.ext ?_ ?_
    · refine (DFunLike.congr_fun
        ((ContinuousLinearMap.fst ℝ V F).hasMFDerivAt.comp q h).mfderiv (u, p)).symm.trans ?_
      exact DFunLike.congr_fun (mfderiv_snd (I := 𝓡 3) (I' := 𝓘(ℝ, V))) (u, p)
    · refine (DFunLike.congr_fun
        ((ContinuousLinearMap.snd ℝ V F).hasMFDerivAt.comp q h).mfderiv (u, p)).symm.trans ?_
      exact mfderiv_prod_eq_add_apply hK
  refine ⟨fun h c => ?_, fun h c => ?_⟩
  · obtain ⟨⟨u, p⟩, hu⟩ := h ((0, c) : V × F)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((hpair u p).symm.trans hu)
    obtain rfl : p = 0 := h1
    exact ⟨u, (add_zero _).symm.trans ((congrArg _ (map_zero _).symm).trans h2)⟩
  · obtain ⟨p, a⟩ := (show V × F from c)
    obtain ⟨u, hu⟩ := h (show F from a -
      (show F from mfderiv 𝓘(ℝ, V) 𝓘(ℝ, F) (fun y => K (q.1, y)) q.2 p))
    refine ⟨(u, p), (hpair u p).trans (Prod.ext rfl ?_)⟩
    rw [show (show F from mfderiv (𝓡 3) 𝓘(ℝ, F) (fun y => K (y, q.2)) q.1 u) = _ from hu]
    exact sub_add_cancel _ _

/-- A smooth map that is a submersion at a point for one parameter is one at nearby points for
nearby parameters. -/
theorem eventually_surjective_slice {K : N × V → F} {W : Set (N × V)} (hW : IsOpen W)
    (hK : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, V)) 𝓘(ℝ, F) ∞ K W) {q : N × V} (hqW : q ∈ W)
    (hq : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, F) (fun y => K (y, q.2)) q.1)) :
    ∀ᶠ z in 𝓝 q, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, F) (fun y => K (y, z.2)) z.1) := by
  have hd {z} (hz : z ∈ W) : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ, V)) 𝓘(ℝ, F) K z :=
    (hK.contMDiffAt (hW.mem_nhds hz)).mdifferentiableAt (by simp)
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3) × V) (N × V) :=
    prodChartedSpace (EuclideanSpace ℝ (Fin 3)) N V V
  have : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × V) ∞ (N × V) := by
    rw [modelWithCornersSelf_prod]
    exact IsManifold.prod N V
  have hG : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, V)) 𝓘(ℝ, V × F) ∞ (fun y : N × V => (y.2, K y)) W :=
    contMDiff_snd.contMDiffOn.prodMk_space hK
  rw [← modelWithCornersSelf_prod] at hG
  obtain ⟨O, hO, hqO, hOW, h⟩ := exists_open_forall_surjective
    (E := EuclideanSpace ℝ (Fin 3) × V) (M := N × V) (C := {q}) (f := fun _ => 1) hW
    hG contMDiffOn_const isCompact_singleton (singleton_subset_iff.2 hqW) (fun x hx => by
      rw [modelWithCornersSelf_prod, mem_singleton_iff.1 hx]
      exact (surjective_snd_prod_iff (hd hqW)).2 hq) (fun _ _ h => absurd h one_ne_zero)
    fun _ _ h => absurd h one_ne_zero
  filter_upwards [hO.mem_nhds (hqO rfl)] with z hz
  refine (surjective_snd_prod_iff (hd (hOW hz))).1 ?_
  have := (h z hz).1
  rwa [modelWithCornersSelf_prod] at this

/-- **Levels of a family.**  A compact part of a level, on which a second function is not negative,
has copies for small parameters, cut off transversally by the second function as well. -/
theorem eventually_nonempty_homeomorph_level {D K : Set N} (hD : IsOpen D) {G f : N × ℝ → ℝ}
    (hG : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ G (D ×ˢ univ))
    (hf : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f (D ×ˢ univ))
    (hK : IsCompact K) (hKD : K ⊆ D)
    (hin : ∀ᶠ s in 𝓝[≥] (0 : ℝ), ∀ x ∈ D, G (x, s) = 0 → 0 ≤ f (x, s) → x ∈ K)
    (hreg : ∀ x ∈ D, G (x, 0) = 0 → 0 ≤ f (x, 0) →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => G (y, 0)) x))
    (htr : ∀ x ∈ D, G (x, 0) = 0 → f (x, 0) = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (G (y, 0), f (y, 0))) x)) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (∀ x ∈ D, G (x, s) = 0 → f (x, s) = 0 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (G (y, s), f (y, s))) x)) ∧
      Nonempty (↥{x | x ∈ D ∧ G (x, s) = 0 ∧ 0 ≤ f (x, s)} ≃ₜ
        ↥{x | x ∈ D ∧ G (x, 0) = 0 ∧ 0 ≤ f (x, 0)}) := by
  have hW : IsOpen (D ×ˢ (univ : Set ℝ)) := hD.prod isOpen_univ
  have hd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {L : N × ℝ → F}
      (hL : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) ∞ L (D ×ˢ univ)) {x : N} (hx : x ∈ D) (s : ℝ) :
      MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) L (x, s) :=
    (hL.contMDiffAt (hW.mem_nhds ⟨hx, trivial⟩)).mdifferentiableAt (by simp)
  have h0 : ∀ x ∈ D, G (x, 0) = 0 → 0 ≤ f (x, 0) → x ∈ K :=
    hin.self_of_nhdsWithin (mem_Ici.2 le_rfl)
  have hcK : ContinuousOn (fun x : N => ((x, (0 : ℝ)) : N × ℝ)) K := by fun_prop
  have hKW : MapsTo (fun x : N => ((x, (0 : ℝ)) : N × ℝ)) K (D ×ˢ univ) :=
    fun x hx => ⟨hKD hx, trivial⟩
  set C₀ : Set N := {x | x ∈ D ∧ G (x, 0) = 0 ∧ 0 ≤ f (x, 0)}
  have hC₀ : IsCompact C₀ := by
    have e : C₀ = K ∩ (fun x => G (x, 0)) ⁻¹' {0} ∩ (K ∩ (fun x => f (x, 0)) ⁻¹' Ici 0) := by
      ext x
      exact ⟨fun h => ⟨⟨h0 x h.1 h.2.1 h.2.2, h.2.1⟩, h0 x h.1 h.2.1 h.2.2, h.2.2⟩,
        fun h => ⟨hKD h.1.1, h.1.2, h.2.2⟩⟩
    rw [e]
    exact hK.of_isClosed_subset (((hG.continuousOn.comp hcK hKW).preimage_isClosed_of_isClosed
      hK.isClosed isClosed_singleton).inter
        ((hf.continuousOn.comp hcK hKW).preimage_isClosed_of_isClosed hK.isClosed isClosed_Ici))
      fun x hx => hx.1.1
  have hC : C₀ ×ˢ {0} = {q | q ∈ D ×ˢ univ ∧ 0 ≤ f q ∧ (q.2, G q) = 0} := by
    ext ⟨x, s⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨h1, h2, h3⟩, rfl : s = 0⟩
      exact ⟨⟨h1, trivial⟩, h3, Prod.ext rfl h2⟩
    · rintro ⟨⟨h1, -⟩, h2, h3⟩
      obtain ⟨hs, h4⟩ := Prod.ext_iff.1 h3
      obtain rfl : s = 0 := hs
      exact ⟨⟨h1, h4, h2⟩, rfl⟩
  have hsw {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {L₁ : N × ℝ → F} {L₂ : N × ℝ → ℝ}
      (h1 : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) ∞ L₁ (D ×ˢ univ))
      (h2 : ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ L₂ (D ×ˢ univ)) {x : N} (hx : x ∈ D)
      (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, F × ℝ) (fun y => (L₁ (y, 0), L₂ (y, 0))) x)) :
      Surjective (mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, (ℝ × F) × ℝ)
        (fun q => ((q.2, L₁ q), L₂ q)) (x, 0)) := by
    have h3 := (surjective_snd_prod_iff (hd (h1.prodMk_space h2) hx 0)).2 h
    have h4 := ((ContinuousLinearEquiv.prodAssoc ℝ ℝ F ℝ).symm.hasFDerivAt.hasMFDerivAt.comp
      (x, (0 : ℝ)) (hd (contMDiff_snd.contMDiffOn.prodMk_space (h1.prodMk_space h2)) hx
        0).hasMFDerivAt).mfderiv
    exact (congrArg (fun L : _ →L[ℝ] _ => Surjective L) h4).mpr
      ((ContinuousLinearEquiv.prodAssoc ℝ ℝ F ℝ).symm.surjective.comp h3)
  obtain ⟨O, hO, hCO, hOW, r, hr, hbox⟩ := exists_productBox_prod (F := ℝ × ℝ)
    (G := fun q => (q.2, G q)) hW (contMDiff_snd.contMDiffOn.prodMk_space hG) hf hC
    (hC₀.prod isCompact_singleton) (fun q hq => by
      obtain ⟨x, s⟩ := q
      obtain ⟨⟨h1, h2, h3⟩, rfl : s = 0⟩ := hq
      exact (surjective_snd_prod_iff (hd hG h1 0)).2 (hreg x h1 h2 h3)) fun q hq h => by
      obtain ⟨x, s⟩ := q
      obtain ⟨⟨h1, h2, h3⟩, rfl : s = 0⟩ := hq
      exact hsw hG hf h1 (htr x h1 h2 h)
  obtain ⟨e, he, -, -⟩ := hbox r ⟨hr, le_rfl⟩
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x ∈ K, G (x, s) = 0 → 0 ≤ f (x, s) → (x, s) ∈ O ∧
      (f (x, s) = 0 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (G (y, s), f (y, s))) x)) := by
    refine hK.eventually_forall_of_forall_eventually fun y hy => ?_
    have hsw : Tendsto Prod.swap (𝓝 ((0 : ℝ), y)) (𝓝 (y, (0 : ℝ))) := continuous_swap.continuousAt
    have hy' := hW.mem_nhds (hKW hy)
    have hGc := hG.continuousOn.continuousAt hy'
    have hfc := hf.continuousOn.continuousAt hy'
    by_cases h1 : G (y, 0) = 0
    swap
    · filter_upwards [hsw.eventually (hGc.eventually_ne h1)] with q hq h' using absurd h' hq
    by_cases h2 : 0 ≤ f (y, 0)
    swap
    · filter_upwards [hsw.eventually (hfc.eventually_lt continuousAt_const (not_le.1 h2))]
        with q hq _ h' using absurd h' hq.not_ge
    have h3 : ∀ᶠ q in 𝓝 (y, (0 : ℝ)), f q = 0 → Surjective
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (G (y, q.2), f (y, q.2))) q.1) := by
      by_cases h : f (y, 0) = 0
      · exact (eventually_surjective_slice hW (hG.prodMk_space hf) (q := (y, 0)) ⟨hKD hy, trivial⟩
          (htr y (hKD hy) h1 h)).mono fun _ h _ => h
      · filter_upwards [hfc.eventually_ne h] with q hq h' using absurd h' hq
    filter_upwards [hsw.eventually (hO.mem_nhds (hCO ⟨⟨hKD hy, h1, h2⟩, rfl⟩)),
      hsw.eventually h3] with q h4 h5 _ _ using ⟨h4, h5⟩
  filter_upwards [hin.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self),
    hev.filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsGT hr] with s h1 h2 hs
  refine ⟨fun x hx h3 h4 => (h2 x (h1 x hx h3 h4.ge) h3 h4.ge).2 h4, ⟨?_⟩⟩
  have hb : ((s, (0 : ℝ)) : ℝ × ℝ) ∈ ball (0 : ℝ × ℝ) r := by
    rw [mem_ball_zero_iff, Prod.norm_def, norm_zero, Real.norm_of_nonneg hs.1.le]
    exact max_lt hs.2 hr
  have hto (x : ↥{x | x ∈ D ∧ G (x, s) = 0 ∧ 0 ≤ f (x, s)}) :
      (x.1, s) ∈ {q | q ∈ O ∧ 0 ≤ f q ∧ (q.2, G q) ∈ ball (0 : ℝ × ℝ) r} :=
    ⟨(h2 x (h1 x x.2.1 x.2.2.1 x.2.2.2) x.2.2.1 x.2.2.2).1, x.2.2.2, by
      rw [x.2.2.1]
      exact hb⟩
  let m (c : C₀) := e.symm (⟨(c, 0), c.2, rfl⟩, ⟨_, hb⟩)
  have hm (c : C₀) : (m c).1.2 = s ∧ G (m c).1 = 0 := by
    have h := he (m c)
    rw [e.apply_symm_apply] at h
    exact ⟨(Prod.ext_iff.1 h).1.symm, (Prod.ext_iff.1 h).2.symm⟩
  have hm' (c : C₀) : (m c).1 = ((m c).1.1, s) := Prod.ext rfl (hm c).1
  have hl (x) : m ⟨(e ⟨_, hto x⟩).1.1.1, (e ⟨_, hto x⟩).1.2.1⟩ = ⟨_, hto x⟩ := by
    refine e.symm_apply_eq.2 (Prod.ext (Subtype.ext (Prod.ext rfl ?_)) (Subtype.ext ?_))
    · exact (show (e ⟨_, hto x⟩).1.1.2 = 0 from (e ⟨_, hto x⟩).1.2.2).symm
    · rw [he ⟨_, hto x⟩, x.2.2.1]
  have hn (c : C₀) : (m c).1.1 ∈ {x | x ∈ D ∧ G (x, s) = 0 ∧ 0 ≤ f (x, s)} :=
    ⟨(hOW (m c).2.1).1, by rw [← hm', (hm c).2], by rw [← hm']; exact (m c).2.2.1⟩
  have hr (c) : (⟨_, hto ⟨(m c).1.1, hn c⟩⟩ : {q | q ∈ O ∧ 0 ≤ f q ∧
      (q.2, G q) ∈ ball (0 : ℝ × ℝ) r}) = m c := Subtype.ext (hm' c).symm
  exact
    { toFun := fun x => ⟨(e ⟨_, hto x⟩).1.1.1, (e ⟨_, hto x⟩).1.2.1⟩
      invFun := fun c => ⟨(m c).1.1, hn c⟩
      left_inv := fun x => Subtype.ext (congrArg (fun q => q.1.1) (hl x))
      right_inv := fun c => Subtype.ext (by
        simp only [hr]
        rw [e.apply_symm_apply])
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

end FurtherTheorems.ZeroSurgery
