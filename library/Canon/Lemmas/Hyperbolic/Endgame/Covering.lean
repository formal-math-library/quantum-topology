/-
A map standard on the collars covers everything below the deep cusps.
-/
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Hyperbolic.Endgame.CollarMap
import Canon.Lemmas.TopManifold.DegreeCovering
import Canon.Lemmas.TopManifold.ModTwoClass

/-!
# A compact set and the horoballs meet every orbit

Let a map of a compact 3-manifold with toroidal boundary to an orbit space be standard on the
collars, with the tori deep in cusps that meet only trivially.  A point of height `h + 1` of a
cusp has one preimage, near which the map is an open embedding, so the mod 2 degree is odd there.
Everything outside the deep cusps is then in the image, which is compact: the translates of a
compact set and of the horoballs cover hyperbolic space.

## Main results

* `Hyperbolic.exists_isCompact_cover_of_collarMap`: this covering.
-/

noncomputable section

open Set Topology Function Filter AlgebraicTopology
open scoped MatrixGroups unitInterval
open SmoothEulerStructure (torusExp torusExp_surjective torusExp_eq_iff)

namespace Hyperbolic

open UpperHalfSpace

/-- Lattice coordinates are determined by the point of the plane. -/
theorem eq_of_combination_eq {u w : ℂ} (h : LinearIndependent ℝ ![u, w]) {v v' : ℝ × ℝ}
    (e : (v.1 : ℂ) * u + v.2 * w = v'.1 * u + v'.2 * w) : v = v' := by
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 h (v.1 - v'.1) (v.2 - v'.2)
    (by simp only [Complex.real_smul]; push_cast; linear_combination e)
  exact Prod.ext (sub_eq_zero.1 h1) (sub_eq_zero.1 h2)

/-- Below the middle of the collar the cusp point is a homeomorphism near every inner point. -/
theorem map_nhds_cuspPoint {u w : ℂ} (hli : LinearIndependent ℝ ![u, w]) {h : ℝ} (hh : 0 < h)
    (v : ℝ × ℝ) {s : I} (hs0 : (0 : ℝ) < s) (hs : (s : ℝ) < 1 / 2) :
    map (fun y : (ℝ × ℝ) × I => cuspPoint u w h y.1 y.2) (𝓝 (v, s)) =
      𝓝 (cuspPoint u w h v s) := by
  let lin : (ℝ × ℝ) →ₗ[ℝ] ℂ :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight u + (LinearMap.snd ℝ ℝ ℝ).smulRight w
  have hlin : ∀ y : ℝ × ℝ, lin y = y.1 * u + y.2 * w := fun y => by simp [lin]
  let e : (ℝ × ℝ) ≃L[ℝ] ℂ := (LinearEquiv.ofInjectiveOfFinrankEq lin
    (fun y y' hy => eq_of_combination_eq hli (by rwa [hlin, hlin] at hy))
    (by simp [Complex.finrank_real_complex])).toContinuousLinearEquiv
  let L : (ℝ × ℝ) × ℝ ≃ₜ ℂ × ℝ := e.toHomeomorph.prodCongr
    ((Homeomorph.mulLeft₀ (-2 * h) (by simp [hh.ne'])).trans (Homeomorph.addLeft (2 + h)))
  have hev : (fun y : (ℝ × ℝ) × I => coords (cuspPoint u w h y.1 y.2)) =ᶠ[𝓝 (v, s)]
      fun y => L (y.1, (y.2 : ℝ)) := by
    filter_upwards [(continuous_subtype_val.comp continuous_snd).continuousAt.preimage_mem_nhds
      (Iio_mem_nhds hs)] with y hy
    have hy' : (y.2 : ℝ) < 1 / 2 := hy
    refine Prod.ext ?_ ?_
    · exact (hlin y.1).symm
    · show (cuspPoint u w h y.1 y.2).t = 2 + h + -2 * h * (y.2 : ℝ)
      rw [cuspPoint_t u w hh.le, max_eq_right (by linarith)]
      ring
  have hval : map (Subtype.val : I → ℝ) (𝓝 s) = 𝓝 (s : ℝ) := by
    rw [IsInducing.subtypeVal.map_nhds_of_mem]
    rw [Subtype.range_coe]
    exact Icc_mem_nhds hs0 (by linarith)
  refine Filter.map_injective coords_injective ?_
  rw [Filter.map_map, show (coords ∘ fun y : (ℝ × ℝ) × I => cuspPoint u w h y.1 y.2) =
    fun y => coords (cuspPoint u w h y.1 y.2) from rfl, Filter.map_congr hev,
    isOpenEmbedding_coords.map_nhds_eq, hev.eq_of_nhds,
    show (fun y : (ℝ × ℝ) × I => L (y.1, (y.2 : ℝ))) = L ∘ Prod.map id Subtype.val from rfl,
    ← Filter.map_map, nhds_prod_eq, ← Filter.prod_map_map_eq', Filter.map_id, hval, ← nhds_prod_eq,
    L.map_nhds_eq]

variable {M : Type} [TopologicalSpace M] [CompactSpace M] {n : ℕ}

/-- **The covering.** -/
theorem exists_isCompact_cover_of_collarMap (hM : TopManifold.IsTopologicalManifold 3 M)
    (i₀ : Fin n) (T : Fin n × (Circle × Circle) ≃ₜ TopManifold.boundary 3 M)
    (k : C(TopManifold.boundary 3 M × I, M)) (hk : IsClosedEmbedding k)
    (hk0 : ∀ y, k (y, 0) = (y : M)) (hkb : ∀ y t, k (y, t) ∈ TopManifold.boundary 3 M → t = 0)
    (hko : IsOpen (k '' {y | (y.2 : ℝ) < 1}))
    {X : Type} [TopologicalSpace X] (S : CompleteStructure X) (P : Fin n → SL(2, ℂ))
    (u w : Fin n → ℂ) (hli : ∀ i, LinearIndependent ℝ ![u i, w i])
    (hmeet : ∀ i j, ∀ γ ∈ S.Γ, ∀ p q : UpperHalfSpace, 1 < p.t → 1 < q.t →
      γ (P i • p) = P j • q → i = j ∧ ∃ m : ℤ × ℤ, ∀ x,
        γ (P i • x) = P i • translation (m.1 * u i + m.2 * w i) x)
    {h : ℝ} (hh : 2 ≤ h) (f : C(M, X))
    (hf : ∀ j v (s : I), (s : ℝ) ≤ 1 / 2 →
      f (k (T (j, torusExp v), s)) = S.proj (P j • cuspPoint (u j) (w j) h v s))
    (hfar : ∀ y, (∀ a (s : I), (s : ℝ) ≤ 1 / 2 → k (a, s) ≠ y) →
      ∀ j (x : UpperHalfSpace), h < x.t → f y ≠ S.proj (P j • x)) :
    ∃ K : Set UpperHalfSpace, IsCompact K ∧
      ∀ x, ∃ γ ∈ S.Γ, γ x ∈ K ∪ ⋃ i, horoball (P i) := by
  have := hM.t2Space
  have := (CompleteStructure.t2Space_and_secondCountableTopology S).1
  have hh0 : 0 < h := by linarith
  have hmeet' : ∀ i j, ∀ γ ∈ S.Γ, ∀ p q : UpperHalfSpace, 1 < p.t → 1 < q.t →
      γ (P i • p) = P j • q → i = j ∧ ∀ x : UpperHalfSpace, ((P i)⁻¹ • γ (P i • x)).t = x.t := by
    intro i j γ hγ p q hp hq hpq
    obtain ⟨rfl, m, hm⟩ := hmeet i j γ hγ p q hp hq hpq
    exact ⟨rfl, fun x => by rw [hm, inv_smul_smul, translation_apply_t]⟩
  have hcoord : ∀ a : TopManifold.boundary 3 M, ∃ j v, T (j, torusExp v) = a := fun a => by
    obtain ⟨v, hv⟩ := torusExp_surjective (T.symm a).2
    exact ⟨(T.symm a).1, v, by rw [hv]; exact T.apply_symm_apply a⟩
  -- the map is injective on the lower half of the collar
  have hinj : ∀ a a' (s s' : I), (s : ℝ) ≤ 1 / 2 → (s' : ℝ) ≤ 1 / 2 →
      f (k (a, s)) = f (k (a', s')) → (a, s) = (a', s') := by
    intro a a' s s' hs hs' heq
    obtain ⟨i, v, rfl⟩ := hcoord a
    obtain ⟨j, v', rfl⟩ := hcoord a'
    rw [hf i v s hs, hf j v' s' hs'] at heq
    obtain ⟨γ, hγ, hγp⟩ := S.proj_eq_iff_exists_mem.1 heq
    obtain ⟨rfl, m, hm⟩ := hmeet i j γ hγ _ _ (one_lt_cuspPoint_t _ _ hh0.le v s)
      (one_lt_cuspPoint_t _ _ hh0.le v' s') hγp
    rw [hm, ← cuspPoint_add_intVec] at hγp
    have hp' := smul_left_cancel _ hγp
    have hv := eq_of_combination_eq (hli i) (congrArg UpperHalfSpace.z hp')
    have ht := congrArg UpperHalfSpace.t hp'
    rw [cuspPoint_t _ _ hh0.le, cuspPoint_t _ _ hh0.le, max_eq_right (by linarith),
      max_eq_right (by linarith)] at ht
    refine Prod.ext ?_ (Subtype.ext (by nlinarith))
    rw [(torusExp_eq_iff v v').2 ⟨m, hv.symm⟩]
  -- the middle point of a slab and its one preimage
  let s₀ : I := ⟨1 / (2 * h), by positivity, by rw [div_le_one (by positivity)]; linarith⟩
  have hs₀ : (0 : ℝ) < s₀ ∧ (s₀ : ℝ) < 1 / 2 := ⟨show (0 : ℝ) < 1 / (2 * h) by positivity,
    show 1 / (2 * h) < 1 / 2 by rw [div_lt_div_iff₀ (by positivity) two_pos]; linarith⟩
  let q : Fin n → UpperHalfSpace := fun j => cuspPoint (u j) (w j) h 0 s₀
  have hqt : ∀ j, (q j).t = h + 1 := fun j => by
    show (cuspPoint (u j) (w j) h 0 s₀).t = _
    rw [cuspPoint_t _ _ hh0.le, max_eq_right (by linarith [hs₀.2]),
      show (s₀ : ℝ) = 1 / (2 * h) from rfl]
    field_simp
    ring
  let pt : Fin n → M := fun j => k (T (j, torusExp 0), s₀)
  have hpre : ∀ j, f ⁻¹' {S.proj (P j • q j)} = {pt j} := by
    intro j
    refine Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.2 (hf j 0 s₀ hs₀.2.le))
    by_cases hy' : ∀ a (s : I), (s : ℝ) ≤ 1 / 2 → k (a, s) ≠ y
    · exact absurd hy (hfar y hy' j (q j) (by rw [hqt]; linarith))
    push Not at hy'
    obtain ⟨a, s, hs, rfl⟩ := hy'
    exact congrArg k (hinj a _ s s₀ hs hs₀.2.le
      ((show f (k (a, s)) = _ from hy).trans (hf j 0 s₀ hs₀.2.le).symm))
  -- the inner lower half of the collar
  have hsurj : ∀ y ∈ k '' {y | (0 : ℝ) < y.2 ∧ (y.2 : ℝ) < 1 / 2},
      ∃ j v, ∃ s : I, (0 : ℝ) < s ∧ (s : ℝ) < 1 / 2 ∧ k (T (j, torusExp v), s) = y := by
    rintro _ ⟨⟨a, s⟩, hs, rfl⟩
    obtain ⟨j, v, rfl⟩ := hcoord a
    exact ⟨j, v, s, hs.1, hs.2, rfl⟩
  set W := k '' {y | (0 : ℝ) < y.2 ∧ (y.2 : ℝ) < 1 / 2} with hWdef
  have hWopen : IsOpen W := by
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    obtain ⟨j, v, s, hs0, hs, rfl⟩ := hsurj y hy
    rw [← map_nhds_collar T k hk.isEmbedding hko j v (by linarith), mem_map]
    have hc : Continuous fun y : (ℝ × ℝ) × I => (y.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    have hO : IsOpen {y : (ℝ × ℝ) × I | (0 : ℝ) < y.2 ∧ (y.2 : ℝ) < 1 / 2} :=
      (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
    exact mem_of_superset (hO.mem_nhds ⟨hs0, hs⟩) fun z hz => mem_image_of_mem _ hz
  have hfW : IsOpenEmbedding (W.domRestrict f) := by
    refine .of_continuous_injective_isOpenMap (f.continuous.comp continuous_subtype_val) ?_ ?_
    · rintro ⟨_, ⟨a, s⟩, hs, rfl⟩ ⟨_, ⟨a', s'⟩, hs', rfl⟩ he
      exact Subtype.ext (congrArg k (hinj a a' s s' hs.2.le hs'.2.le he))
    · refine IsOpenMap.of_nhds_le fun y => ?_
      obtain ⟨j, v, s, hs0, hs, hy⟩ := hsurj y.1 y.2
      have hev : (fun z : (ℝ × ℝ) × I => f (k (T (j, torusExp z.1), z.2))) =ᶠ[𝓝 (v, s)]
          fun z => S.proj (P j • cuspPoint (u j) (w j) h z.1 z.2) := by
        filter_upwards [(continuous_subtype_val.comp continuous_snd).continuousAt.preimage_mem_nhds
          (Iio_mem_nhds hs)] with z hz
        exact hf j z.1 z.2 (le_of_lt hz)
      refine le_of_eq ?_
      calc 𝓝 (W.domRestrict f y) = 𝓝 (S.proj (P j • cuspPoint (u j) (w j) h v s)) := by
            rw [show W.domRestrict f y = f y.1 from rfl, ← hy, hf j v s hs.le]
        _ = map (fun z : (ℝ × ℝ) × I => S.proj (P j • cuspPoint (u j) (w j) h z.1 z.2))
              (𝓝 (v, s)) := by
            rw [show (fun z : (ℝ × ℝ) × I => S.proj (P j • cuspPoint (u j) (w j) h z.1 z.2)) =
              S.proj ∘ (moebius (P j)).toHomeomorph ∘
                fun z => cuspPoint (u j) (w j) h z.1 z.2 from rfl, ← Filter.map_map,
              ← Filter.map_map, map_nhds_cuspPoint (hli j) hh0 v hs0 hs,
              Homeomorph.map_nhds_eq]
            exact (S.proj_isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph.map_nhds_eq _).symm
        _ = map f (map (fun z : (ℝ × ℝ) × I => k (T (j, torusExp z.1), z.2)) (𝓝 (v, s))) := by
            rw [Filter.map_map]
            exact Filter.map_congr hev.symm
        _ = map f (𝓝 y.1) := by
            rw [map_nhds_collar T k hk.isEmbedding hko j v (by linarith), hy]
        _ = map (W.domRestrict f) (𝓝 y) := by
            rw [← map_nhds_subtype_coe_eq_nhds y.2 (hWopen.mem_nhds y.2), Filter.map_map]
            rfl
  -- the mod 2 degree
  obtain ⟨z, hz⟩ := TopManifold.exists_modTwo_class_ne_zero (n := 2) hM
  have hbdry : ∀ y ∈ TopManifold.boundary 3 M, ∃ j, ∃ x : UpperHalfSpace, h + 2 ≤ x.t ∧
      f y = S.proj (P j • x) := by
    intro y hy
    obtain ⟨j, v, hv⟩ := hcoord ⟨y, hy⟩
    refine ⟨j, cuspPoint (u j) (w j) h v (0 : I), ?_, ?_⟩
    · rw [cuspPoint_t _ _ hh0.le]
      simp [add_comm]
    · rw [← hf j v 0 (by simp), hk0, hv]
  have hfB : f '' TopManifold.boundary 3 M ⊆ S.deepPart P h := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨j, x, hx, hfy⟩ := hbdry y hy
    exact mem_iUnion.2 ⟨j, _, ⟨x, hx, rfl⟩, hfy.symm⟩
  have hchart : ∀ y : X, ∃ e : OpenPartialHomeomorph X (ℂ × ℝ), y ∈ e.source := fun y => by
    obtain ⟨a, rfl⟩ := S.proj_isQuotientCoveringMap.surjective y
    obtain ⟨φ, hφ, hφp⟩ := S.proj_isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph a
    have : Nonempty UpperHalfSpace := ⟨a⟩
    refine ⟨φ.symm.trans (isOpenEmbedding_coords.toOpenPartialHomeomorph coords), ?_, ?_⟩
    · rw [hφp]; exact φ.map_source hφ
    · simp
  have hrange : (S.deepPart P h)ᶜ ⊆ range f := by
    refine S.compl_deep_subset hmeet' (by linarith) i₀ q (fun j => by rw [hqt]; constructor <;> linarith)
      fun j O hO hDO hqO => ?_
    have hq : S.proj (P j • q j) ∉ S.deepPart P h :=
      S.proj_notMem_deepPart hmeet' (by linarith) (by rw [hqt]; linarith) (by rw [hqt]; linarith)
    have hmaps : MapsTo f (TopManifold.manifoldBoundary 3 M) ({S.proj (P j • q j)}ᶜ : Set X) :=
      fun y hy he => hq (he ▸ hfB ⟨y, hy, rfl⟩)
    have hptB : pt j ∉ TopManifold.manifoldBoundary 3 M := fun hb => by
      have h0 := congrArg Subtype.val (hkb _ s₀ hb)
      exact hs₀.1.ne' h0
    have hid : MapsTo (ContinuousMap.id M) (TopManifold.manifoldBoundary 3 M)
        ({pt j}ᶜ : Set M) := fun y hy he => hptB (he ▸ hy)
    refine relativeHomology.subset_range_of_map_ne_zero f (fun y _ => hchart y)
      ?_ hO ?_ z hqO hmaps
      (relativeHomology.map_ne_zero_of_unique_preimage f hWopen
        (mem_image_of_mem _ hs₀) hfW (hpre j) hid hmaps z (hz _ hptB hid))
    · exact ((TopManifold.isClosed_boundary_of_forall_exists_chart fun y =>
        hM.exists_halfSpace_chart y).isCompact.image f.continuous).isClosed
    · exact hDO.mono_left hfB
  -- the compact set
  obtain ⟨K, hK, hKf⟩ := S.exists_isCompact_subset_proj_image (isCompact_range f.continuous)
  refine ⟨K, hK, fun x => ?_⟩
  by_cases hx : S.proj x ∈ S.deepPart P h
  · obtain ⟨j, _, ⟨y, hy, rfl⟩, hyx⟩ := mem_iUnion.1 hx
    obtain ⟨γ, hγ, hγx⟩ := S.proj_eq_iff_exists_mem.1 hyx.symm
    exact ⟨γ, hγ, Or.inr (mem_iUnion.2 ⟨j, y,
      show 1 < y.t by linarith [show h + 2 ≤ y.t from hy], hγx.symm⟩)⟩
  · obtain ⟨y, hy, hyx⟩ := hKf (hrange hx)
    obtain ⟨γ, hγ, hγx⟩ := S.proj_eq_iff_exists_mem.1 hyx.symm
    exact ⟨γ, hγ, Or.inl (hγx ▸ hy)⟩

end Hyperbolic

end
