/-
A surface outside the unit ball made a cone over its link near the sphere.
-/
import Canon.Lemmas.Lasagna.Twist.Collared.Cone
import Canon.Lemmas.Lasagna.UnitBall.LinkField
import Canon.Lemmas.Lasagna.UnitBall.Split
import Canon.Lemmas.Manifold.SupportedFamily
import Canon.Models.LasagnaBall.Straighten

/-!
# Straightening outside the unit ball

A surface outside the open unit ball which meets the unit sphere in a link in its boundary is
carried, by a family of diffeomorphisms supported near the sphere and fixed on it, to a surface
which is the product of the link with `[1, a]` near the sphere and crosses the spheres of these
radii along the link, framing included.

## Main results

* `Lasagna.Surface.exists_germ`: the local maps glued.
* `Lasagna.exists_supportedFamily_of_germ`: the family with that germ.
* `Lasagna.Surface.exists_straight_outside`: the straightened surface.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Metric Set Function Filter Module

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- **The germ of the straightening.**  A smooth map which is the identity on the unit sphere,
pushes outwards there and sends the surface with its framing near the link to the scaled framing
vectors of the link. -/
theorem Surface.exists_germ {T : SphereLink} (M : Surface (𝓡 4) E4)
    (hX : M.Crosses Ball.standard T) (hTb : Subtype.val '' T.carrier ⊆ M.boundary)
    (hnear : ∀ q ∈ Subtype.val '' T.carrier,
      ∀ᶠ x in 𝓝 q, x ∈ M.boundary → x ∈ Subtype.val '' T.carrier) :
    ∃ (g : E4 → E4) (Ω : Set E4), ContDiff ℝ ∞ g ∧ (∀ y ∈ sphere (0 : E4) 1, g y = y) ∧
      (∀ y ∈ sphere (0 : E4) 1, 0 < ⟪y, fderiv ℝ g y y⟫) ∧ IsOpen Ω ∧
      Subtype.val '' T.carrier ⊆ Ω ∧
      ∀ v ∈ M.normal, v.proj ∈ Ω → ∃ w ∈ T.framing,
        g v.proj = ‖v.proj‖ • (w.proj : E4) ∧
          fderiv ℝ g v.proj v.2 = ‖v.proj‖ • sphereVec w := by
  obtain ⟨U, R, V, hU, hTU, hR, hV, hval, hfix⟩ := T.exists_linkField
  have hloc := fun q hq =>
    M.exists_local_straightening hX hTb hU hTU hR hV hval hfix (q := q) hq (hnear q hq)
  choose! O G hO hqO hG hGfix hGpos hGval hGder using hloc
  obtain ⟨S, _, _, _, _, _, oS, j, ν, hj, -, -, -, -, -, hScar, -, -, -⟩ :=
    M.exists_parametrization'
  have hC : IsCompact (Subtype.val '' T.carrier : Set E4) := by
    have h := hX.1
    rw [show Ball.standard.sphereMap = Subtype.val from rfl, Subtype.range_coe] at h
    exact h ▸ (hScar ▸ isCompact_range hj.continuous).inter_right isClosed_sphere
  obtain ⟨t, htC, ht, hcover⟩ := hC.elim_finite_subcover_image (c := O) hO
    fun q hq => mem_biUnion hq (hqO q hq)
  have : Fintype t := ht.fintype
  obtain ⟨N, hN, hCN, hNU⟩ :=
    exists_compact_between hC (isOpen_biUnion fun q hq => hO q (htC hq)) hcover
  let O' : Option t → Set E4 := fun o => o.elim Nᶜ fun q => O q
  let G' : Option t → E4 → E4 := fun o => o.elim (fun x => x) fun q => G q
  have hO' : ∀ o, IsOpen (O' o) := by
    rintro (_ | q)
    · exact hN.isClosed.isOpen_compl
    · exact hO q (htC q.2)
  have hcov : ∀ x, ∃ o, x ∈ O' o := fun x => by
    by_cases hx : x ∈ N
    · obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (hNU hx)
      exact ⟨some ⟨q, hq⟩, hxq⟩
    · exact ⟨none, hx⟩
  have hG' : ∀ o, ContDiffOn ℝ ∞ (G' o) (O' o) := by
    rintro (_ | q)
    · exact contDiffOn_id
    · exact hG q (htC q.2)
  obtain ⟨g, hg, hgw⟩ := exists_contDiff_glue hO' hcov hG'
  have hfixO : ∀ x ∈ sphere (0 : E4) 1, ∀ o, x ∈ O' o → G' o x = x := by
    rintro x hx (_ | q) hxo
    · rfl
    · exact hGfix q (htC q.2) x ⟨hxo, hx⟩
  have hposO : ∀ x ∈ sphere (0 : E4) 1, ∀ o, x ∈ O' o → 0 < ⟪x, fderiv ℝ (G' o) x x⟫ := by
    rintro x hx (_ | q) hxo
    · simp [G', mem_sphere_zero_iff_norm.1 hx]
    · exact hGpos q (htC q.2) x ⟨hxo, hx⟩
  have hunit : ContinuousOn (fun y : E4 => ‖y‖⁻¹ • y) {0}ᶜ := fun y hy =>
    ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hy)).smul
      continuousAt_id).continuousWithinAt
  refine ⟨g, interior N ∩ ({0}ᶜ ∩ (fun y : E4 => ‖y‖⁻¹ • y) ⁻¹' U), hg, fun x hx => ?_,
    fun x hx => ?_, isOpen_interior.inter (hunit.isOpen_inter_preimage isOpen_compl_singleton hU),
    fun x hx => ?_, fun v hv hvΩ => ?_⟩
  · obtain ⟨w, -, -, -, hw⟩ := hgw x
    exact (hw x (hfixO x hx)).1
  · obtain ⟨w, hw0, hwz, hw1, hw⟩ := hgw x
    rw [(hw x (hfixO x hx)).2 x, inner_sum]
    obtain ⟨o, -, ho⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hw1.trans_ne one_ne_zero)
    refine Finset.sum_pos' (fun o' _ => ?_) ⟨o, Finset.mem_univ o, ?_⟩
    · rw [real_inner_smul_right]
      by_cases h : x ∈ O' o'
      · exact mul_nonneg (hw0 o') (hposO x hx o' h).le
      · simp [hwz o' h]
    · rw [real_inner_smul_right]
      exact mul_pos ((hw0 o).lt_of_ne ho.symm)
        (hposO x hx o (by_contra fun h => ho (hwz o h)))
  · have hx' := hx
    obtain ⟨p, -, rfl⟩ := hx
    have hp : ‖(p : E4)‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
    refine ⟨hCN hx', fun h => ?_, ?_⟩
    · rw [h, norm_zero] at hp
      exact zero_ne_one hp
    · show ‖(p : E4)‖⁻¹ • (p : E4) ∈ U
      rw [hp, inv_one, one_smul]
      exact hTU hx'
  · obtain ⟨hvN, -, hvU⟩ := hvΩ
    obtain ⟨u, hu, hRu, hVu⟩ := hval _ hvU
    obtain ⟨w, -, hwz, hw1, hw⟩ := hgw v.proj
    have hact : ∀ o, v.proj ∈ O' o → G' o v.proj = ‖v.proj‖ • (u.proj : E4) ∧
        fderiv ℝ (G' o) v.proj v.2 = ‖v.proj‖ • sphereVec u := by
      rintro (_ | q) hvo
      · exact absurd (interior_subset hvN) hvo
      · exact ⟨(hGval q (htC q.2) _ ⟨hvo, M.proj_mem_carrier_of_mem_normal hv⟩).trans
          (congrArg _ hRu), (hGder q (htC q.2) v hv hvo).trans (congrArg _ hVu)⟩
    refine ⟨u, hu, (hw _ fun o ho => (hact o ho).1).1, ?_⟩
    rw [(hw _ fun o ho => (hact o ho).1).2 v.2]
    have e : ∀ o, w o • fderiv ℝ (G' o) v.proj v.2 = w o • (‖v.proj‖ • sphereVec u) := fun o => by
      by_cases h : v.proj ∈ O' o
      · rw [(hact o h).2]
      · simp [hwz o h]
    rw [Finset.sum_congr rfl fun o _ => e o, ← Finset.sum_smul, hw1, one_smul]

/-- A map which fixes the unit sphere moves the radial component of a vector at a point of it by
that of the image of the radial vector. -/
theorem inner_fderiv_of_fix_sphere {g : E4 → E4} {y : E4} (hd : DifferentiableAt ℝ g y)
    (hfix : ∀ z ∈ sphere (0 : E4) 1, g z = z) (hy : ‖y‖ = 1) (u : E4) :
    ⟪y, fderiv ℝ g y u⟫ = ⟪y, u⟫ * ⟪y, fderiv ℝ g y y⟫ := by
  have hperp : ⟪y, u - ⟪y, u⟫ • y⟫ = 0 := by
    simp [inner_sub_right, real_inner_smul_right, hy]
  have h := fderiv_eq_self_of_fix_sphere hd hfix hy hperp
  rw [map_sub, map_smul] at h
  have h' := congrArg (fun z => ⟪y, z⟫) h
  simp only [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hy, one_pow,
    mul_one, sub_self] at h'
  linarith

/-- **The family of a germ.**  A smooth map which is the identity on the unit sphere and pushes
outwards there agrees near the sphere with the last stage of a family supported in a given
neighbourhood of the sphere, which fixes the sphere and keeps the closed ball. -/
theorem exists_supportedFamily_of_germ {g : E4 → E4} (hg : ContDiff ℝ ∞ g)
    (hfix : ∀ y ∈ sphere (0 : E4) 1, g y = y)
    (hpos : ∀ y ∈ sphere (0 : E4) 1, 0 < ⟪y, fderiv ℝ g y y⟫) {O : Set E4} (hO : IsOpen O)
    (hSO : sphere (0 : E4) 1 ⊆ O) :
    ∃ Θ : ℝ → E4 → E4, Manifold.IsSupportedFamily O Θ ∧
      (∀ t, ∀ y ∈ sphere (0 : E4) 1, Θ t y = y) ∧
      (∀ t x, Θ t x ∈ closedBall (0 : E4) 1 ↔ x ∈ closedBall (0 : E4) 1) ∧
      ∀ᶠ y in 𝓝ˢ (sphere (0 : E4) 1), Θ 1 y = g y := by
  let φ : ℝ → E4 → E4 := fun s x => x + s • (g x - x)
  have hφ : ContDiff ℝ ∞ (uncurry φ) :=
    contDiff_snd.add (contDiff_fst.smul ((hg.comp contDiff_snd).sub contDiff_snd))
  have hφfix : ∀ s, ∀ y ∈ sphere (0 : E4) 1, φ s y = y := fun s y hy => by simp [φ, hfix y hy]
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ sphere (0 : E4) 1, Bijective (fderiv ℝ (φ s) y) := by
    intro s hs y hy
    have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
    have hdg : DifferentiableAt ℝ g y := hg.differentiable (by simp) y
    have hdφ : DifferentiableAt ℝ (φ s) y :=
      (hφ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) y
    have hrad : 0 < ⟪y, fderiv ℝ (φ s) y y⟫ := by
      have hd : HasFDerivAt (φ s) (ContinuousLinearMap.id ℝ E4 +
          s • (fderiv ℝ g y - ContinuousLinearMap.id ℝ E4)) y :=
        (hasFDerivAt_id y).add ((hdg.hasFDerivAt.sub (hasFDerivAt_id y)).const_smul s)
      rw [hd.fderiv]
      simp only [add_apply, ContinuousLinearMap.coe_id', _root_.id_eq, smul_apply, sub_apply,
        inner_add_right, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, hy1,
        one_pow]
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · simp
      · nlinarith [hs.2, mul_pos hs0 (hpos y hy)]
    have hi : Injective (fderiv ℝ (φ s) y) := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      have h := inner_fderiv_of_fix_sphere hdφ (hφfix s) hy1 u
      rw [hu, inner_zero_right] at h
      rw [← fderiv_eq_self_of_fix_sphere hdφ (hφfix s) hy1
        ((mul_eq_zero.1 h.symm).resolve_right hrad.ne'), hu]
    exact ⟨hi, LinearMap.surjective_of_injective hi⟩
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, -, hag⟩ := Manifold.exists_supportedFamily_extending
    (isCompact_sphere (0 : E4) 1) isOpen_univ (subset_univ _) (O := O) (V := ∅)
    hφ.contDiffOn (fun y _ => by simp [φ]) hO isOpen_empty
    (fun s y hy => hy.1.elim)
    (fun s _ x hx y hy h => by rwa [hφfix s x hx, hφfix s y hy] at h) hder
    (fun s _ y hy => Or.inl (by rw [hφfix s y hy]; exact hSO hy))
  have hsphere : ∀ t, ∀ y ∈ sphere (0 : E4) 1, Θ t y = y := fun t y hy => by
    rw [hag.self_of_nhdsSet y hy t, hφfix _ y hy]
  refine ⟨Θ, hΘ, hsphere, fun t x => ?_, ?_⟩
  · have hmaps : ∀ {Ξ : ℝ → E4 → E4}, Manifold.IsSupportedFamily O Ξ →
        (∀ t, ∀ y ∈ sphere (0 : E4) 1, Ξ t y = y) →
        MapsTo (Ξ t) (closedBall 0 1) (closedBall 0 1) := by
      intro Ξ hΞ hfixΞ x hx
      by_contra hne
      simp only [mem_closedBall_zero_iff, not_le] at hne
      have hc : Continuous fun s => ‖Ξ s x‖ :=
        (hΞ.1.continuous.comp (continuous_id.prodMk continuous_const)).norm
      have h0 : ‖Ξ 0 x‖ ≤ 1 := by
        rw [hΞ.2.1 x]
        exact mem_closedBall_zero_iff.1 hx
      obtain ⟨s, hs⟩ := intermediate_value_univ 0 t hc ⟨h0, hne.le⟩
      have hy : Ξ s x ∈ sphere (0 : E4) 1 := mem_sphere_zero_iff_norm.2 hs
      have hxy : Ξ s x = x := (hΞ.bijective s).1 (hfixΞ s _ hy)
      rw [hxy] at hy
      rw [hfixΞ t x hy, mem_sphere_zero_iff_norm.1 hy] at hne
      exact lt_irrefl _ hne
    obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
    refine ⟨fun h => ?_, fun h => hmaps hΘ hsphere h⟩
    rw [← (hinv t x).1]
    refine hmaps hΘ' (fun t y hy => ?_) h
    conv_lhs => rw [← hsphere t y hy]
    exact (hinv t y).1
  · filter_upwards [hag] with y hy
    rw [hy 1, hτ1]
    simp [φ]

/-- **Straightening outside the unit ball.**  A surface outside the open unit ball meeting the
sphere in a link in its boundary is carried by a family supported near the sphere, which fixes
the sphere and keeps the closed ball, to a surface which is the product of the link near the
sphere and crosses the nearby centred spheres outside along the link. -/
theorem Surface.exists_straight_outside {T : SphereLink} (M : Surface (𝓡 4) E4)
    (hX : M.Crosses Ball.standard T) (hTb : Subtype.val '' T.carrier ⊆ M.boundary)
    (hnear : ∀ q ∈ Subtype.val '' T.carrier,
      ∀ᶠ x in 𝓝 q, x ∈ M.boundary → x ∈ Subtype.val '' T.carrier)
    (hout : ∀ x ∈ M.carrier, 1 ≤ ‖x‖) {O : Set E4} (hO : IsOpen O)
    (hSO : sphere (0 : E4) 1 ⊆ O) :
    ∃ (Θ : ℝ → E4 → E4) (M' : Surface (𝓡 4) E4), Manifold.IsSupportedFamily O Θ ∧
      (∀ t, ∀ y ∈ sphere (0 : E4) 1, Θ t y = y) ∧
      (∀ t x, Θ t x ∈ closedBall (0 : E4) 1 ↔ x ∈ closedBall (0 : E4) 1) ∧
      M'.carrier = Θ 1 '' M.carrier ∧
      M'.frames = Prod.map (tangentMap (𝓡 4) (𝓡 4) (Θ 1)) (tangentMap (𝓡 4) (𝓡 4) (Θ 1)) ''
        M.frames ∧
      M'.normal = tangentMap (𝓡 4) (𝓡 4) (Θ 1) '' M.normal ∧ M'.Crosses Ball.standard T ∧
      ∀ᶠ a in 𝓝[>] (1 : ℝ), M'.carrier ∩ closedBall 0 a =
          {x | ∃ p ∈ T.carrier, ∃ t ∈ Icc 1 a, x = t • (p : E4)} ∧
        ∀ ha : 0 < a, M'.Crosses (Ball.affine 0 a ha) T := by
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨g, Ω, hg, hgfix, hgpos, hΩ, hTΩ, hgv⟩ := M.exists_germ hX hTb hnear
  obtain ⟨Θ, hΘ, hΘS, hΘB, hev⟩ := exists_supportedFamily_of_germ hg hgfix hgpos hO hSO
  obtain ⟨W₀, hW₀, hSW₀, hΘg⟩ := eventually_nhdsSet_iff_exists.1 hev
  have hsm : ContMDiff (𝓡 4) (𝓡 4) ∞ (Θ 1) := (hΘ.contDiff 1).contMDiff
  obtain ⟨M', hMc, hMb, hMf, hMn⟩ := M.exists_image uniqueMDiffOn_univ (subset_univ _)
    hsm.contMDiffOn (hΘ.bijective 1).1.injOn fun x _ => by
      rw [mfderivWithin_univ, mfderiv_eq_fderiv]
      exact (hΘ.bijective_fderiv 1 x).1
  rw [tangentMapWithin_univ] at hMf hMn
  refine ⟨Θ, M', hΘ, hΘS, hΘB, hMc, hMf, hMn, ?_⟩
  have hstd : Ball.standard.sphereMap = Subtype.val := rfl
  have hTM : M.carrier ∩ sphere (0 : E4) 1 = Subtype.val '' T.carrier := by
    have h := hX.1
    rwa [hstd, Subtype.range_coe] at h
  -- the sphere is untouched
  have hd1 : ∀ y : E4, DifferentiableAt ℝ (Θ 1) y := (hΘ.contDiff 1).differentiable (by simp)
  have hvec : ∀ v : TangentBundle (𝓡 3) (sphere (0 : E4) 1),
      fderiv ℝ (Θ 1) (v.proj : E4) (sphereVec v) = sphereVec v := fun v =>
    fderiv_eq_self_of_fix_sphere (hd1 _) (hΘS 1) (norm_eq_of_mem_sphere _)
      (inner_proj_sphereVec v)
  have hX' : M'.Crosses Ball.standard T := by
    refine ⟨?_, fun v hv => ?_, ?_⟩
    · rw [hstd, Subtype.range_coe, hMc]
      refine Subset.antisymm ?_ fun y hy => ⟨⟨y, (hTM.symm.subset hy).1, ?_⟩, ?_⟩
      · rintro _ ⟨⟨x, hx, rfl⟩, hs⟩
        have he : Θ 1 x = x := (hΘ.bijective 1).1 (hΘS 1 _ hs)
        rw [he] at hs ⊢
        exact hTM.subset ⟨hx, hs⟩
      · exact hΘS 1 y (hTM.symm.subset hy).2
      · exact (hTM.symm.subset hy).2
    · obtain ⟨A, hA, hfr⟩ := hX.2.1 v hv
      have hp : ‖(v.proj : E4)‖ = 1 := norm_eq_of_mem_sphere _
      refine ⟨fderiv ℝ (Θ 1) v.proj A, ?_, hMf ▸ ⟨_, hfr, Prod.ext ?_ ?_⟩⟩
      · have hev1 : Θ 1 =ᶠ[𝓝 (v.proj : E4)] g :=
          eventually_of_mem (hW₀.mem_nhds (hSW₀ v.proj.2)) hΘg
        rw [real_inner_comm, inner_fderiv_of_fix_sphere (hd1 _) (hΘS 1) hp]
        refine mul_pos (by rwa [real_inner_comm]) ?_
        rw [hev1.fderiv_eq]
        exact hgpos _ v.proj.2
      · show (⟨Θ 1 (v.proj : E4), mfderiv (𝓡 4) (𝓡 4) (Θ 1) (v.proj : E4)
            (mfderiv (𝓡 4) (𝓡 4) _root_.id (v.proj : E4) A)⟩ : TangentBundle (𝓡 4) E4) =
          ⟨(v.proj : E4), mfderiv (𝓡 4) (𝓡 4) _root_.id (v.proj : E4)
            (fderiv ℝ (Θ 1) v.proj A)⟩
        rw [mfderiv_id, hΘS 1 _ v.proj.2, mfderiv_eq_fderiv]
        rfl
      · show (⟨Θ 1 (v.proj : E4), mfderiv (𝓡 4) (𝓡 4) (Θ 1) (v.proj : E4) (sphereVec v)⟩ :
            TangentBundle (𝓡 4) E4) = ⟨(v.proj : E4), sphereVec v⟩
        rw [hΘS 1 _ v.proj.2, mfderiv_eq_fderiv]
        exact congrArg (fun c => (⟨(v.proj : E4), c⟩ : TangentBundle (𝓡 4) E4)) (hvec v)
    · rintro _ ⟨v, hv, rfl⟩
      rw [hMn]
      refine ⟨_, hX.2.2 ⟨v, hv, rfl⟩, ?_⟩
      show (⟨Θ 1 (v.proj : E4), mfderiv (𝓡 4) (𝓡 4) (Θ 1) (v.proj : E4) (sphereVec v)⟩ :
        TangentBundle (𝓡 4) E4) = ⟨(v.proj : E4), sphereVec v⟩
      rw [hΘS 1 _ v.proj.2, mfderiv_eq_fderiv]
      exact congrArg (fun c => (⟨(v.proj : E4), c⟩ : TangentBundle (𝓡 4) E4)) (hvec v)
  refine ⟨hX', ?_⟩
  have hTsph : ∀ q ∈ Subtype.val '' T.carrier, q ∈ sphere (0 : E4) 1 := fun q hq => by
    obtain ⟨p, -, rfl⟩ := hq
    exact p.2
  have hTb' : Subtype.val '' T.carrier ⊆ M'.boundary := fun q hq =>
    hMb ▸ ⟨q, hTb hq, hΘS 1 q (hTsph q hq)⟩
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  have hnear' : ∀ q ∈ Subtype.val '' T.carrier,
      ∀ᶠ x in 𝓝 q, x ∈ M'.boundary → x ∈ Subtype.val '' T.carrier := fun q hq => by
    have hq' : Θ' 1 q = q := by
      conv_lhs => rw [← hΘS 1 q (hTsph q hq)]
      exact (hinv 1 q).1
    have hlim := (hΘ'.contDiff 1).continuous.tendsto q
    rw [hq'] at hlim
    filter_upwards [hlim.eventually (hnear q hq)] with x hx hxb
    rw [hMb] at hxb
    obtain ⟨y, hy, rfl⟩ := hxb
    rw [(hinv 1 y).1] at hx
    rw [hΘS 1 y (hTsph y (hx hy))]
    exact hx hy
  have hout' : ∀ x ∈ M'.carrier, 1 ≤ ‖x‖ := by
    rw [hMc]
    rintro _ ⟨x, hx, rfl⟩
    by_contra h
    have hxb := (hΘB 1 x).1 (mem_closedBall_zero_iff.2 (le_of_lt (not_le.1 h)))
    have hx1 : x ∈ sphere (0 : E4) 1 :=
      mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 hxb) (hout x hx))
    rw [hΘS 1 x hx1, mem_sphere_zero_iff_norm.1 hx1] at h
    exact h le_rfl
  -- near the sphere the surface is in the cone
  obtain ⟨P, _, _, _, _, _, oP, j, ν, hj, -, -, -, hνp, -, hPc, -, -, hPn⟩ :=
    M.exists_parametrization'
  let C : Set E4 := Θ 1 '' (M.carrier \ (Ω ∩ W₀))
  have hC : IsCompact C := ((hPc ▸ isCompact_range hj.continuous : IsCompact M.carrier).diff
    (hΩ.inter hW₀)).image (hΘ.contDiff 1).continuous
  have hCd : Disjoint (closedBall (0 : E4) 1) C := by
    refine disjoint_left.2 ?_
    rintro _ hy ⟨x, ⟨hx, hxn⟩, rfl⟩
    have hx1 : x ∈ sphere (0 : E4) 1 := mem_sphere_zero_iff_norm.2
      (le_antisymm (mem_closedBall_zero_iff.1 ((hΘB 1 x).1 hy)) (hout x hx))
    exact hxn ⟨hTΩ (hTM.subset ⟨hx, hx1⟩), hSW₀ hx1⟩
  obtain ⟨η, hη, hηd⟩ := hCd.exists_thickenings (isCompact_closedBall _ _) hC.isClosed
  set a₀ : ℝ := 1 + η / 2 with ha₀def
  have ha₀ : 1 < a₀ := by linarith
  have hframe : ∀ v ∈ M'.normal, ‖v.proj‖ ≤ a₀ → ∃ w ∈ T.framing,
      v = ⟨‖v.proj‖ • (w.proj : E4), ‖v.proj‖ • sphereVec w⟩ := by
    rw [hMn]
    rintro _ ⟨v, hv, rfl⟩ hle
    have hle' : ‖Θ 1 v.proj‖ ≤ a₀ := hle
    have hin : v.proj ∈ Ω ∩ W₀ := by
      by_contra hn
      refine disjoint_left.1 hηd ?_
        (self_subset_thickening hη _ ⟨v.proj, ⟨M.proj_mem_carrier_of_mem_normal hv, hn⟩, rfl⟩)
      rw [thickening_closedBall hη zero_le_one, mem_ball_zero_iff]
      linarith
    obtain ⟨w, hw, e1, e2⟩ := hgv v hv hin.1
    have heq : Θ 1 =ᶠ[𝓝 v.proj] g := eventually_of_mem (hW₀.mem_nhds hin.2) hΘg
    have hn : ‖Θ 1 v.proj‖ = ‖v.proj‖ := by
      rw [heq.self_of_nhds, e1, norm_smul, norm_eq_of_mem_sphere, mul_one, norm_norm]
    refine ⟨w, hw, ?_⟩
    show (⟨Θ 1 v.proj, mfderiv (𝓡 4) (𝓡 4) (Θ 1) v.proj v.2⟩ : TangentBundle (𝓡 4) E4) =
      ⟨‖Θ 1 v.proj‖ • (w.proj : E4), ‖Θ 1 v.proj‖ • sphereVec w⟩
    rw [hn]
    refine Bundle.TotalSpace.ext (heq.self_of_nhds.trans e1) (heq_of_eq ?_)
    show mfderiv (𝓡 4) (𝓡 4) (Θ 1) v.proj v.2 = ‖v.proj‖ • sphereVec w
    rw [mfderiv_eq_fderiv, heq.fderiv_eq]
    exact e2
  have hframT : ∀ w ∈ T.framing, w.proj ∈ T.carrier := fun w hw => by
    obtain ⟨p, hp, hpw⟩ : (w.proj : E4) ∈ Subtype.val '' T.carrier := hTM.subset
      ⟨M.proj_mem_carrier_of_mem_normal (hX.2.2 ⟨w, hw, rfl⟩), w.proj.2⟩
    exact Subtype.ext hpw ▸ hp
  have hnor : ∀ x ∈ M'.carrier, ∃ v ∈ M'.normal, v.proj = x := fun x hx => by
    rw [hMc, hPc] at hx
    obtain ⟨_, ⟨s, rfl⟩, rfl⟩ := hx
    refine ⟨tangentMap (𝓡 4) (𝓡 4) (Θ 1) (ν s), hMn ▸ ⟨_, hPn ▸ mem_range_self s, rfl⟩, ?_⟩
    show Θ 1 (ν s).proj = Θ 1 (j s)
    rw [hνp]
  have hcone : ∀ x ∈ M'.carrier, ‖x‖ ≤ a₀ → ∃ p ∈ T.carrier, x = ‖x‖ • (p : E4) :=
    fun x hx hxa => by
    obtain ⟨v, hv, rfl⟩ := hnor x hx
    obtain ⟨w, hw, e⟩ := hframe v hv hxa
    exact ⟨w.proj, hframT w hw, congrArg Bundle.TotalSpace.proj e⟩
  -- it contains a collar of the cone
  have hTcomp : IsCompact (Subtype.val '' T.carrier : Set E4) :=
    hTM ▸ (hPc ▸ isCompact_range hj.continuous : IsCompact M.carrier).inter_right isClosed_sphere
  have hfill : ∀ᶠ t in 𝓝 (1 : ℝ), ∀ q ∈ Subtype.val '' T.carrier,
      q ∈ Subtype.val '' T.carrier → 1 ≤ t → t • q ∈ M'.carrier := by
    refine hTcomp.eventually_forall_of_forall_eventually fun q hq => ?_
    have hlim : Tendsto (fun z : ℝ × E4 => z.1 • z.2) (𝓝 (1, q)) (𝓝 ((1 : ℝ) • q)) :=
      (continuous_fst.smul continuous_snd).tendsto _
    rw [one_smul] at hlim
    have hmem : ∀ᶠ z : ℝ × E4 in 𝓝 (1, q), z.2 ∈ Subtype.val '' T.carrier → 1 ≤ z.1 →
        z.1 • z.2 ∈ M'.carrier := by
      filter_upwards [hlim.eventually (M'.eventually_mem_cone hX' hTb' hq (hnear' q hq) hout'
        ha₀ hcone)] with z hz hzT hz1
      obtain ⟨p, hp, hpz⟩ := hzT
      have hn : ‖z.1 • z.2‖ = z.1 := by
        rw [← hpz, norm_smul, norm_eq_of_mem_sphere, mul_one,
          Real.norm_of_nonneg (zero_le_one.trans hz1)]
      exact hz (hn.symm ▸ hz1) ⟨p, hp, by rw [hn, hpz]⟩
    exact hmem
  obtain ⟨ε, hε, hεfill⟩ := Metric.eventually_nhds_iff.1 hfill
  filter_upwards [Ioo_mem_nhdsGT (show (1 : ℝ) < min a₀ (1 + ε) from lt_min ha₀ (by linarith))]
    with a ⟨ha1, ha⟩
  have ha0 : a ≤ a₀ := (ha.le.trans (min_le_left _ _))
  have hmem : ∀ t ∈ Icc 1 a, ∀ p ∈ T.carrier, t • ((p : sphere (0 : E4) 1) : E4) ∈ M'.carrier :=
    fun t ht p hp => hεfill (y := t) (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
      linarith [ht.2, min_le_right a₀ (1 + ε)]) _ ⟨p, hp, rfl⟩ ⟨p, hp, rfl⟩ ht.1
  have hn : ∀ (t : ℝ) (p : sphere (0 : E4) 1), 0 ≤ t → ‖t • (p : E4)‖ = t := fun t p h => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg h]
  have heqc : M'.carrier ∩ closedBall 0 a =
      {x | ∃ p ∈ T.carrier, ∃ t ∈ Icc 1 a, x = t • (p : E4)} := by
    ext x
    constructor
    · rintro ⟨hx, hxa⟩
      have hxa' := mem_closedBall_zero_iff.1 hxa
      obtain ⟨p, hp, e⟩ := hcone x hx (hxa'.trans ha0)
      exact ⟨p, hp, ‖x‖, ⟨hout' x hx, hxa'⟩, e⟩
    · rintro ⟨p, hp, t, ht, rfl⟩
      exact ⟨hmem t ht p hp, mem_closedBall_zero_iff.2 ((hn t p (zero_le_one.trans ht.1)).trans_le
        ht.2)⟩
  refine ⟨heqc, fun ha' => ?_⟩
  have hsph : (Ball.affine 0 a ha').sphereMap = (fun x : E4 => a • x) ∘
      fun q : sphere (0 : E4) 1 => (q : E4) := funext fun q => by
    simp [Ball.affine, Ball.sphereMap]
  have htan : ∀ v : TangentBundle (𝓡 3) (sphere (0 : E4) 1),
      tangentMap (𝓡 3) (𝓡 4) (Ball.affine 0 a ha').sphereMap v =
        ⟨a • (v.proj : E4), a • sphereVec v⟩ := fun v => by
    rw [hsph, tangentMap_comp_at (g := fun x : E4 => a • x) v
      ((contDiff_const_smul a).contMDiff.mdifferentiableAt (n := ∞) (by simp))
      ((contMDiff_coe_sphere (m := ∞) v.proj).mdifferentiableAt (by simp)),
      tangentMap_smul_apply]
    rfl
  have haa : a ∈ Icc 1 a := ⟨ha1.le, le_rfl⟩
  refine ⟨?_, fun v hv => ⟨(v.proj : E4), ?_, ?_⟩, ?_⟩
  · ext x
    constructor
    · rintro ⟨hx, p, rfl⟩
      obtain ⟨p', hp', t, ht, e⟩ := heqc.subset ⟨hx, mem_closedBall_zero_iff.2
        (le_of_eq (by rw [hsph]; exact hn a p ha'.le))⟩
      refine ⟨p', hp', ?_⟩
      rw [hsph] at e ⊢
      have hta : a = t := by
        have := congrArg norm e
        rwa [show ((fun x : E4 => a • x) ∘ fun q : sphere (0 : E4) 1 => (q : E4)) p = a • (p : E4)
          from rfl, hn a p ha'.le, hn t p' (zero_le_one.trans ht.1)] at this
      rw [e, hta]
      rfl
    · rintro ⟨p, hp, rfl⟩
      refine ⟨?_, p, rfl⟩
      rw [hsph]
      exact hmem a haa p hp
  · rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
    norm_num
  · refine ((M'.frames_inter_of_carrier_inter hX' (J := Icc 1 a)
      (fun t ht => zero_lt_one.trans_le ht.1) (uniqueDiffOn_Icc ha1) isPreconnected_Icc
      ⟨le_rfl, ha1.le⟩ ?_).symm.subset ⟨v, hv, a, haa, a, 0, 0, a, by nlinarith, Prod.ext ?_ ?_⟩).1
    · rw [← heqc]
      exact Set.ext fun x => and_congr_right fun hx =>
        ⟨fun h => mem_closedBall_zero_iff.2 h.2, fun h => ⟨hout' x hx, mem_closedBall_zero_iff.1 h⟩⟩
    · have hf : (Ball.affine 0 a ha').toFun = fun x : E4 => a • x :=
        funext fun x => by simp [Ball.affine]
      refine Bundle.TotalSpace.ext (congrFun hf _) (heq_of_eq ?_)
      show mfderiv (𝓡 4) (𝓡 4) (Ball.affine 0 a ha').toFun (v.proj : E4) (v.proj : E4) = _
      have hd : HasFDerivAt (fun x : E4 => a • x) (a • ContinuousLinearMap.id ℝ E4)
          (v.proj : E4) := (hasFDerivAt_id (v.proj : E4)).const_smul a
      rw [hf, mfderiv_eq_fderiv, hd.fderiv]
      simp
      rfl
    · exact (htan v).trans (by simp)
  · rintro _ ⟨w, hw, rfl⟩
    rw [htan]
    obtain ⟨u, hu, hup⟩ := hnor _ (hmem a haa w.proj (hframT w hw))
    obtain ⟨w', hw', e⟩ := hframe u hu (by rw [hup, hn a _ ha'.le]; exact ha0)
    rw [hup, hn a _ ha'.le] at e
    have hp : (w'.proj : E4) = w.proj := smul_right_injective E4 ha'.ne'
      ((congrArg Bundle.TotalSpace.proj e).symm.trans hup)
    -- a link has one framing vector at each point
    have hsame : sphereVec w' = sphereVec w := by
      have hu1 := hX.2.2 ⟨w, hw, rfl⟩
      have hu2 := hX.2.2 ⟨w', hw', rfl⟩
      rw [hPn] at hu1 hu2
      obtain ⟨s₁, hs₁⟩ := hu1
      obtain ⟨s₂, hs₂⟩ := hu2
      have hp1 : (ν s₁).proj = (w.proj : E4) := congrArg Bundle.TotalSpace.proj hs₁
      have hp2 : (ν s₂).proj = (w'.proj : E4) := congrArg Bundle.TotalSpace.proj hs₂
      obtain ⟨S', _, _, _, _, _, oS', j', ν', -, hj'i, -, -, hν'p, -, -, -, -, hn'⟩ :=
        M.exists_parametrization'
      obtain ⟨r₁, hr₁⟩ := hn'.subset (hPn ▸ mem_range_self s₁)
      obtain ⟨r₂, hr₂⟩ := hn'.subset (hPn ▸ mem_range_self s₂)
      have hr : r₁ = r₂ := hj'i (by rw [← hν'p, ← hν'p, hr₁, hr₂, hp1, hp2, hp])
      have he : ν s₁ = ν s₂ := by rw [← hr₁, ← hr₂, hr]
      exact congrArg (fun x : TangentBundle (𝓡 4) E4 => (x.2 : E4))
        (hs₂.symm.trans (he.symm.trans hs₁))
    rw [e, hp, hsame] at hu
    exact hu

end Lasagna

end
