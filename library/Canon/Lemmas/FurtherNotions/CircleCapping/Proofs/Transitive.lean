/-
Two systems of collars about half discs differ by a diffeomorphism isotopic to the identity.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.CollarIsotopy
import Canon.Lemmas.FurtherNotions.CircleCapping.Proofs.Isotopy

/-!
# Comparison of collars about half discs

Two systems of collars about the same half discs, which agree on them, differ below height `1` by a
diffeomorphism isotopic to the identity relative to the half discs: the collars are squeezed to the
circles, where they differ by an isotopy.

## Main results

* `FurtherNotions.CircleCapping.IsCollars.exists_mem_isotopyGroup`
-/

open Set Filter Function Topology Manifold StatementNotions.OpenModuli
open StableMappingClass.EarleEells
open scoped ContDiff

noncomputable section

namespace FurtherNotions.CircleCapping.IsCollars

variable {ι κ : Type} {M : CappedSurface ι} [Finite κ] {s : κ → ι} {r R : ℝ}
  {c c' : κ → Cylinder → M.carrier}

/-- A family of diffeomorphisms of the cylinder acts on all collars. -/
theorem exists_implant (hc : IsCollars M s r R c) (ρ : Move ((𝓡∂ 1).prod (𝓡 1)) ℝ Cylinder) :
    ∃ G : Move (𝓡∂ 2) ℝ M.carrier, (∀ t k z, G.toFun (t, c k z) = c k (ρ.toFun (t, z))) ∧
      ∀ t x, (∀ k, x ∉ range (c k)) → G.toFun (t, x) = x := by
  choose G hG hGoff _ using fun k =>
    ρ.exists_implant (I := 𝓡∂ 2) (hc.injective k) (hc.isLocalDiffeomorph k)
  obtain ⟨F, hF, hFoff⟩ := exists_move_of_disjoint hc.disjoint G hGoff
  exact ⟨F, fun t k z => (hF k t _ (mem_range_self z)).trans (hG k t z), hFoff⟩

/-- **Two systems of collars that agree on the half discs** differ by a diffeomorphism isotopic to
the identity relative to the half discs. -/
theorem exists_mem_isotopyGroup [Finite ι] (hc : IsCollars M s r R c) (hc' : IsCollars M s r R c')
    (hr : 0 < r) (hR : r < R)
    (h : ∀ k z, c k z ∈ M.cap (s k) '' {y | ‖y.1‖ ≤ r} → c' k z = c k z) :
    ∃ φ ∈ isotopyGroup (𝓡∂ 2) (discs M r), ∀ k z, halfLineCoord z.1 < 1 → φ (c k z) = c' k z := by
  have hzero : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have hnhds : ∀ i {ε : ℝ}, 0 < ε →
      M.cap i '' {y | ‖y.1‖ < ε} ∈ 𝓝 (M.cap i ((𝓡∂ 2).symm 0)) := fun i ε hε =>
    (M.isLocalDiffeomorph_cap i).isLocalHomeomorph.isOpenMap.image_mem_nhds
      ((isOpen_lt continuous_subtype_val.norm continuous_const).mem_nhds
        (norm_symm_zero.trans_lt hε))
  choose y hy using hc.exists_cap_eq hr
  have hev : ∀ k, ∀ᶠ z in 𝓝 (halfLineMk 0, y k), c' k z = c k z := fun k => by
    filter_upwards [(hc.isLocalDiffeomorph k).contMDiff.continuous.continuousAt.preimage_mem_nhds
      (hy k ▸ hnhds (s k) hr)] with z ⟨w, (hw : ‖w.1‖ < r), hwz⟩
    exact h k z ⟨w, hw.le, hwz⟩
  -- near the circles the collars differ by an isotopy
  choose N ε hε hN0 hN1 hNoff hNnear using fun k => exists_move_collar_eq
    (hc.isLocalDiffeomorph k) (hc.injective k) (hc.preserves k) (hc'.isLocalDiffeomorph k)
    (hc'.injective k) (hc'.preserves k) (hev k)
  obtain ⟨F, hF, hFoff⟩ := exists_move_of_disjoint hc.disjoint N hNoff
  obtain ⟨ε₀, hε₀k, hε₀⟩ : ∃ ε₀ : ℝ, (∀ k, ε₀ < ε k) ∧ 0 < ε₀ :=
    ((eventually_all.2 fun k => nhdsWithin_le_nhds (Iio_mem_nhds (hε k))).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  -- squeeze the collars there
  obtain ⟨l, b, Θ, hl, -, hΘ, -, hΘ1⟩ :=
    exists_isLineFlow (lt_min hε₀ one_pos) (min_le_right ε₀ 1) one_lt_two
  obtain ⟨ρ, hρ⟩ := hΘ.exists_move_cylinder hl
  have hρl : ∀ t z, Θ t (halfLineCoord z.1) = halfLineCoord z.1 → ρ.toFun (t, z) = z :=
    fun t z hz => by rw [hρ, hz, halfLineMk_coord]
  have hρ1 : ∀ z : Cylinder, halfLineCoord z.1 < 1 → halfLineCoord (ρ.toFun (1, z)).1 < ε₀ :=
    fun z hz => by
      rw [hρ]
      exact (halfLineCoord_mk_of_nonneg (hΘ.nonneg hl 1 (halfLineCoord_nonneg _))).trans_lt
        (((hΘ.strictMono 1 hz).trans hΘ1).trans_le (min_le_left _ _))
  obtain ⟨G, hG, hGoff⟩ := hc.exists_implant ρ
  obtain ⟨G', hG', hG'off⟩ := hc'.exists_implant ρ
  set T : Move (𝓡∂ 2) ℝ M.carrier := (G'.symm.mul F).mul G
  have hT : ∀ t x, T.toFun (t, x) = G'.invFun (t, F.toFun (t, G.toFun (t, x))) := fun _ _ => rfl
  have hTfix : ∀ {t x}, G.toFun (t, x) = x → F.toFun (t, x) = x → G'.toFun (t, x) = x →
      T.toFun (t, x) = x := fun h1 h2 h3 => by
    rw [hT, h1, h2, invFun_eq_of_toFun_eq G' h3]
  have hT1 : ∀ k z, halfLineCoord z.1 < 1 → T.toFun (1, c k z) = c' k z := fun k z hz => by
    rw [hT, hG, hF k 1 _ (mem_range_self _), hN1 k _ ((hρ1 z hz).trans (hε₀k k)), ← hG']
    exact G'.left_inv 1 _
  have hT0 : ∀ x, T.toFun (0, x) = x := fun x => by
    have hact : ∀ {d : κ → Cylinder → M.carrier} {H : Move (𝓡∂ 2) ℝ M.carrier},
        (∀ k z, H.toFun (0, d k z) = d k z) → (∀ x, (∀ k, x ∉ range (d k)) → H.toFun (0, x) = x) →
          H.toFun (0, x) = x := fun {d H} h1 h2 => by
      by_cases hx : ∃ k, x ∈ range (d k)
      · obtain ⟨k, z, rfl⟩ := hx
        exact h1 k z
      · exact h2 x (not_exists.1 hx)
    exact hTfix (hact (fun k z => by rw [hG, hρl 0 z (hΘ.zero _)]) (hGoff 0))
      (hact (fun k z => by rw [hF k 0 _ (mem_range_self z), hN0]) (hFoff 0))
      (hact (fun k z => by rw [hG', hρl 0 z (hΘ.zero _)]) (hG'off 0))
  -- nothing moves on the other half discs, or near the centres
  have hoff : ∀ i ∉ range s, ∀ y, ‖y.1‖ ≤ R → ∀ t, T.toFun (t, M.cap i y) = M.cap i y :=
    fun i hi y hy t => hTfix (hGoff _ _ fun k => hc.notMem k i hi y hy)
      (hFoff _ _ fun k => hc.notMem k i hi y hy) (hG'off _ _ fun k => hc'.notMem k i hi y hy)
  have hnear : ∀ i, ∀ᶠ x in 𝓝 (M.cap i ((𝓡∂ 2).symm 0)), ∀ t, T.toFun (t, x) = x := fun i => by
    by_cases hi : i ∈ range s
    · obtain ⟨k, rfl⟩ := hi
      have hlow : ∀ {d : κ → Cylinder → M.carrier}, IsCollars M s r R d →
          d k (halfLineMk 0, y k) = M.cap (s k) ((𝓡∂ 2).symm 0) →
          d k '' {z | halfLineCoord z.1 < l} ∈ 𝓝 (M.cap (s k) ((𝓡∂ 2).symm 0)) := fun hd hdk =>
        hdk ▸ (hd.isLocalDiffeomorph k).isLocalHomeomorph.isOpenMap.image_mem_nhds
          ((isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
            continuous_const).mem_nhds (hzero.trans_lt hl))
      filter_upwards [hy k ▸ hNnear k, hlow hc (hy k).symm,
        hlow hc' ((hev k).self_of_nhds.trans (hy k).symm)] with x hx ⟨z, hz, hzx⟩ ⟨z', hz', hzx'⟩ t
      refine hTfix ?_ ?_ ?_
      · rw [← hzx, hG, hρl t z (hΘ.eq_of_lt t hz)]
      · rw [hF k t x ⟨z, hzx⟩, hx]
      · rw [← hzx', hG', hρl t z' (hΘ.eq_of_lt t hz')]
    · filter_upwards [hnhds i (hr.trans hR)] with x ⟨w, (hw : ‖w.1‖ < R), hwx⟩ t
      rw [← hwx]
      exact hoff i hi w hw.le t
  set U : Set M.carrier := {x | ∀ t, T.toFun (t, x) = x}
  refine ⟨(member T 1).toEquiv, (isSqueezable_halfDiscs M.isLocalDiffeomorph_cap M.injective_cap
    M.disjoint_cap hr).mem_isotopyGroup (fun x hx => ?_) isOpen_interior
    (range_subset_iff.2 fun i => mem_interior_iff_mem_nhds.2 (hnear i))
    ⟨T, hT0, fun _ => rfl, fun t x hx => (interior_subset hx : x ∈ U) t⟩, hT1⟩
  obtain ⟨i, w, (hw : ‖w.1‖ < r), rfl⟩ := mem_iUnion.1 hx
  by_cases hi : i ∈ range s
  · obtain ⟨k, rfl⟩ := hi
    obtain ⟨z, hz, hzw⟩ := hc.subset k ⟨w, hw.le, rfl⟩
    rw [← hzw]
    exact (hT1 k z hz).trans (h k z ⟨w, hw.le, hzw.symm⟩)
  · exact hoff i hi w (hw.trans hR).le 1

end FurtherNotions.CircleCapping.IsCollars
