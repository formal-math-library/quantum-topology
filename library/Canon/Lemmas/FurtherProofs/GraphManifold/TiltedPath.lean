/-
Tilting paths in leaves into upward paths.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafHomotopy
import Mathlib.Order.Monotone.Union
import Mathlib.Topology.UrysohnsLemma

/-!
# Tilted paths

An upward path followed by a path in a leaf is homotopic to an upward path: the path in the leaf is
slid along the end of the upward path.  So the leaves of the universal cover are ordered by upward
paths.

## Main results

* `IsUpPath.exists_homotopic_trans`, `IsUpPath.exists_homotopic_leaf_trans`: an upward path after or
  before a path in a leaf is homotopic to an upward path.
* `IsUpPath.trans`: upward paths compose.
* `LeafSpace.IsBelow.trans`: the relation between leaves of the universal cover is transitive.
-/

open Set Filter Topology Topology.Pseudogroup
open scoped unitInterval

noncomputable section

namespace FurtherProofs.GraphManifold

universe u

variable {Y : Type u} [TopologicalSpace Y] {F : CodimensionFoliation 3 1 Y}
  {S : Set (HeightChart Y)} {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]

theorem IsHeightAt.of_isOpenEmbedding {e : W → Z} (he : IsOpenEmbedding e) {f : Z → Y} {a : Z → ℝ}
    {w : W} (h : IsHeightAt S (f ∘ e) (a ∘ e) w) : IsHeightAt S f a (e w) := fun φ hφ hz => by
  have := (he.prodMap he).map_nhds_eq (w, w)
  rw [SameOrder, show (e w, e w) = Prod.map e e (w, w) from rfl, ← this, eventually_map]
  exact h φ hφ hz

theorem IsHeightAt.congr_map {f g : Z → Y} {a : Z → ℝ} {z : Z} (h : IsHeightAt S f a z)
    (hfg : f =ᶠ[𝓝 z] g) : IsHeightAt S g a z := fun φ hφ hz =>
  (h φ hφ (by rwa [hfg.self_of_nhds])).trans
    (.of_eventuallyEq (hfg.mono fun w hw => congrArg (fun y => (φ y).2 0) hw))

/-- **Tilting.**  A path in a leaf from a point of an upward path slides along this path near the
point. -/
theorem IsUpPath.exists_tilt (hS : IsCoorientation F S) {x y z : Y} {t : Path x y}
    (ht : IsUpPath S t) {r₁ r₂ : I} (hr : r₁ ≠ r₂) {d : Path (t r₁) z} (hd : IsLeafMap F d) :
    ∃ G : C(I × I, Y), (∀ r, G (r, 0) = t r) ∧ (∀ s, G (r₁, s) = d s) ∧ (∀ s, G (r₂, s) = t r₂) ∧
      ∀ w, IsHeightAt S G (fun w => (w.1 : ℝ)) w := by
  classical
  obtain ⟨V, hV, h, Φ, hΦ, hl, hΦd⟩ := hS.exists_slide hd
  have hU : t ⁻¹' V ∩ {r₂}ᶜ ∈ 𝓝 r₁ := inter_mem
    ((V.isOpen.preimage t.continuous).mem_nhds hV) (isOpen_compl_singleton.mem_nhds hr)
  obtain ⟨K, hK, hKc, hKU⟩ := exists_mem_nhds_isClosed_subset hU
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_interior (s := K)).isClosed_compl (isClosed_singleton (x := r₁))
    (disjoint_singleton_right.2 fun h => h (mem_interior_iff_mem_nhds.2 hK))
  let κ : I → I := fun r => ⟨ρ r, hρ r⟩
  have hκ : Continuous κ := ρ.continuous.subtype_mk _
  have hκK : ∀ r ∉ K, κ r = 0 := fun r hr =>
    Subtype.ext (hρ0 fun h => hr (interior_subset h))
  let G : I × I → Y := fun w => if hw : t w.1 ∈ V then Φ ⟨t w.1, hw⟩ (κ w.1 * w.2) else t w.1
  have hG : ∀ w (hw : t w.1 ∈ V), G w = Φ ⟨t w.1, hw⟩ (κ w.1 * w.2) := fun w hw => dif_pos hw
  have hGK : ∀ w : I × I, w.1 ∉ K → G w = t w.1 := fun w hw => by
    by_cases h : t w.1 ∈ V
    · rw [hG w h, hκK _ hw, zero_mul]
      exact (Φ _).source
    · exact dif_neg h
  have hG0 : ∀ r, G (r, 0) = t r := fun r => by
    by_cases h : t r ∈ V
    · rw [hG _ h, mul_zero]
      exact (Φ _).source
    · exact dif_neg h
  -- near the point the path slides
  let f : {r : I // t r ∈ V} × I → Y := fun w => Φ ⟨t w.1, w.1.2⟩ w.2
  have hf : Continuous f := hΦ.comp (by fun_prop :
    Continuous fun w : {r : I // t r ∈ V} × I => ((⟨t w.1, w.1.2⟩ : V), w.2))
  have hfh : ∀ w, IsHeightAt S f (fun w => ((w.1 : I) : ℝ)) w := fun w => by
    refine hS.isHeightAt_slide hf (fun r => hl ⟨t r, r.2⟩) (a := fun r => ((r : I) : ℝ))
      (z := w.1) (s := 0) ?_ w.2
    rw [show (fun w => f (w, 0)) = t ∘ Subtype.val from funext fun w => (Φ _).source]
    exact ((isUpPath_iff.1 ht) w.1).comp continuousAt_subtype_val
  have he : IsOpenEmbedding (Prod.map Subtype.val id : {r : I // t r ∈ V} × I → I × I) :=
    (V.isOpen.preimage t.continuous).isOpenEmbedding_subtypeVal.prodMap .id
  let g : {r : I // t r ∈ V} × I → {r : I // t r ∈ V} × I := fun w => (w.1, κ w.1 * w.2)
  have hg : Continuous g := by fun_prop
  have hGe : G ∘ Prod.map Subtype.val id = f ∘ g := funext fun w => hG _ w.1.2
  have hloc : ∀ w, ContinuousAt G w ∧ IsHeightAt S G (fun w => (w.1 : ℝ)) w := fun w => by
    by_cases hw : t w.1 ∈ V
    · refine ⟨(he.continuousAt_iff (x := (⟨w.1, hw⟩, w.2))).1 ?_,
        IsHeightAt.of_isOpenEmbedding he (w := (⟨w.1, hw⟩, w.2)) ?_⟩
      · rw [hGe]
        exact (hf.comp hg).continuousAt
      · rw [hGe]
        exact (hfh _).comp hg.continuousAt
    · have hK' : (fun w : I × I => t w.1) =ᶠ[𝓝 w] G := by
        filter_upwards [(hKc.isOpen_compl.preimage continuous_fst).mem_nhds
          fun h => hw (hKU h).1] with w hw using (hGK w hw).symm
      exact ⟨(t.continuous.comp continuous_fst).continuousAt.congr hK',
        (((isUpPath_iff.1 ht) w.1).comp continuousAt_fst).congr_map hK'⟩
  refine ⟨⟨G, continuous_iff_continuousAt.2 fun w => (hloc w).1⟩, hG0, fun s => ?_, fun s => ?_,
    fun w => (hloc w).2⟩
  · have h1 : κ r₁ = 1 := Subtype.ext (hρ1 rfl)
    exact (hG (r₁, s) hV).trans ((hΦd _).trans (by rw [h1, one_mul]))
  · exact hGK _ fun h => (hKU h).2 rfl

/-- Paths in the square with the same ends have homotopic images. -/
theorem homotopic_of_square (G : C(I × I, Y)) {a b : I × I} (p q : Path a b) {x y : Y}
    {p' q' : Path x y} (hp : ∀ r, p' r = G (p r)) (hq : ∀ r, q' r = G (q r)) :
    p'.Homotopic q' := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  obtain rfl : G a = x := by rw [← p'.source, hp, p.source]
  obtain rfl : G b = y := by rw [← p'.target, hp, p.target]
  rw [show p' = p.map G.continuous from Path.ext (funext hp),
    show q' = q.map G.continuous from Path.ext (funext hq)]
  exact (SimplyConnectedSpace.paths_homotopic p q).map G

/-- An upward path followed by a path in a leaf is homotopic to an upward path. -/
theorem IsUpPath.exists_homotopic_trans (hS : IsCoorientation F S) {x y z : Y} {t : Path x y}
    (ht : IsUpPath S t) {d : Path y z} (hd : IsLeafMap F d) :
    ∃ t' : Path x z, IsUpPath S t' ∧ t'.Homotopic (t.trans d) := by
  obtain ⟨G, hG0, hG1, hG, hGh⟩ := ht.exists_tilt hS (r₁ := 1) (r₂ := 0) one_ne_zero
    (d := d.cast t.target rfl) hd
  let p : Path ((0, 0) : I × I) (1, 1) := ⟨⟨fun r => (r, r), by fun_prop⟩, rfl, rfl⟩
  let q : Path ((0, 0) : I × I) (1, 0) := ⟨⟨fun r => (r, 0), by fun_prop⟩, rfl, rfl⟩
  let r : Path ((1, 0) : I × I) (1, 1) := ⟨⟨fun r => (1, r), by fun_prop⟩, rfl, rfl⟩
  refine ⟨⟨⟨fun r => G (p r), by fun_prop⟩, (hG0 0).trans t.source, (hG1 1).trans d.target⟩,
    isUpPath_iff.2 fun r => (hGh (p r)).comp p.continuous.continuousAt,
    homotopic_of_square G p (q.trans r) (fun _ => rfl) fun s => ?_⟩
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  exacts [(hG0 _).symm, (hG1 _).symm]

/-- A path in a leaf followed by an upward path is homotopic to an upward path. -/
theorem IsUpPath.exists_homotopic_leaf_trans (hS : IsCoorientation F S) {x y z : Y} {t : Path y z}
    (ht : IsUpPath S t) {d : Path x y} (hd : IsLeafMap F d) :
    ∃ t' : Path x z, IsUpPath S t' ∧ t'.Homotopic (d.trans t) := by
  obtain ⟨G, hG0, hG1, hG, hGh⟩ := ht.exists_tilt hS (r₁ := 0) (r₂ := 1) zero_ne_one
    (d := d.symm.cast t.source rfl) hd.symm
  let p : Path ((0, 1) : I × I) (1, 0) := ⟨⟨fun r => (r, unitInterval.symm r), by fun_prop⟩,
    by simp, by simp⟩
  let q : Path ((0, 1) : I × I) (0, 0) := ⟨⟨fun r => (0, unitInterval.symm r), by fun_prop⟩,
    by simp, by simp⟩
  let r : Path ((0, 0) : I × I) (1, 0) := ⟨⟨fun r => (r, 0), by fun_prop⟩, rfl, rfl⟩
  have hd1 : ∀ r, G (0, unitInterval.symm r) = d r := fun r => (hG1 _).trans (by simp)
  refine ⟨⟨⟨fun r => G (p r), by fun_prop⟩, (hd1 0).trans d.source, by simp [p, hG0]⟩,
    isUpPath_iff.2 fun r => (hGh (p r)).comp p.continuous.continuousAt,
    homotopic_of_square G p (q.trans r) (fun _ => rfl) fun s => ?_⟩
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  exacts [(hd1 _).symm, (hG0 _).symm]

/-- Upward paths compose. -/
theorem IsUpPath.trans {x y z : Y} {t : Path x y} {t' : Path y z} (ht : IsUpPath S t)
    (ht' : IsUpPath S t') : IsUpPath S (t.trans t') := by
  let D : I → I := fun r => projIcc 0 1 zero_le_one (2 * r)
  let E : I → I := fun r => projIcc 0 1 zero_le_one (2 * r - 1)
  have hD : Continuous D := continuous_projIcc.comp (by fun_prop)
  have hE : Continuous E := continuous_projIcc.comp (by fun_prop)
  let m : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have h1 : ∀ r ≤ m, (t.trans t') r = t (D r) := fun r hr => if_pos (show (r : ℝ) ≤ 1 / 2 from hr)
  have h2 : ∀ r, m ≤ r → (t.trans t') r = t' (E r) := fun r hr => by
    rcases hr.eq_or_lt with rfl | hr
    · rw [h1 _ le_rfl, show D m = 1 from Subtype.ext (by simp [D, m]),
        show E m = 0 from Subtype.ext (by simp [E, m]), t.target, t'.source]
    · exact if_neg (show ¬ (r : ℝ) ≤ 1 / 2 from not_le.2 hr)
  have hDm : StrictMonoOn D (Iic m) := fun r hr r' hr' h => by
    have hm : ∀ r : I, r ≤ m → (r : ℝ) ≤ 1 / 2 := fun _ h => h
    have h' : (r : ℝ) < r' := h
    exact strictMonoOn_projIcc zero_le_one ⟨by linarith [r.2.1], by linarith [hm r hr]⟩
      ⟨by linarith [r'.2.1], by linarith [hm r' hr']⟩ (by linarith)
  have hEm : StrictMonoOn E (Ici m) := fun r hr r' hr' h => by
    have hm : ∀ r : I, m ≤ r → 1 / 2 ≤ (r : ℝ) := fun _ h => h
    have h' : (r : ℝ) < r' := h
    exact strictMonoOn_projIcc zero_le_one ⟨by linarith [hm r hr], by linarith [r.2.2]⟩
      ⟨by linarith [hm r' hr'], by linarith [r'.2.2]⟩ (by linarith)
  have key : ∀ {a b : Y} {γ : Path a b}, IsUpPath S γ → ∀ {c : I → I}, Continuous c →
      ∀ {K : Set I}, StrictMonoOn c K → (∀ r ∈ K, (t.trans t') r = γ (c r)) → ∀ s ∈ K, ∀ φ ∈ S,
      (t.trans t') s ∈ φ.source →
      ∃ U ∈ 𝓝 s, StrictMonoOn (fun r => (φ ((t.trans t') r)).2 0) (U ∩ K) := by
    intro a b γ hγ c hc K hK he s hs φ hφ h
    rw [he s hs] at h
    obtain ⟨U, hU, hm⟩ := hγ (c s) φ hφ h
    refine ⟨c ⁻¹' U, hc.continuousAt hU, fun r hr r' hr' hrr' => ?_⟩
    simp only [he r hr.2, he r' hr'.2]
    exact hm hr.1 hr'.1 (hK hr.2 hr'.2 hrr')
  intro s φ hφ h
  rcases lt_trichotomy s m with hs | rfl | hs
  · obtain ⟨U, hU, hm⟩ := key ht hD hDm h1 s hs.le φ hφ h
    exact ⟨U ∩ Iio m, inter_mem hU (Iio_mem_nhds hs),
      hm.mono (inter_subset_inter_right _ Iio_subset_Iic_self)⟩
  · obtain ⟨U, hU, hm⟩ := key ht hD hDm h1 m self_mem_Iic φ hφ h
    obtain ⟨U', hU', hm'⟩ := key ht' hE hEm h2 m self_mem_Ici φ hφ h
    have := (hm.mono (inter_subset_inter_left _ (inter_subset_left (t := U')))).union
      (hm'.mono (inter_subset_inter_left _ (inter_subset_right (s := U))))
      ⟨⟨⟨mem_of_mem_nhds hU, mem_of_mem_nhds hU'⟩, self_mem_Iic⟩, fun _ h => h.2⟩
      ⟨⟨⟨mem_of_mem_nhds hU, mem_of_mem_nhds hU'⟩, self_mem_Ici⟩, fun _ h => h.2⟩
    rw [← inter_union_distrib_left, Iic_union_Ici, inter_univ] at this
    exact ⟨U ∩ U', inter_mem hU hU', this⟩
  · obtain ⟨U, hU, hm⟩ := key ht' hE hEm h2 s hs.le φ hφ h
    exact ⟨U ∩ Ioi m, inter_mem hU (Ioi_mem_nhds hs),
      hm.mono (inter_subset_inter_right _ Ioi_subset_Ici_self)⟩

namespace LeafSpace

variable {x : Y}

/-- The relation between the leaves of the universal cover by upward paths is transitive. -/
theorem IsBelow.trans (hS : IsCoorientation F S) {l m k : LeafSpace F x} (h : IsBelow S l m)
    (h' : IsBelow S m k) : IsBelow S l k := by
  obtain ⟨y, z, g, t, ht, rfl, rfl⟩ := h
  obtain ⟨y', z', g', t', ht', e, rfl⟩ := h'
  obtain ⟨δ, hδ, rfl⟩ := mk_eq_mk_iff.1 e
  obtain ⟨s, hs, hst⟩ := ht.exists_homotopic_trans hS hδ
  refine ⟨y, z', g, s.trans t', hs.trans ht', rfl, ?_⟩
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.2 hst,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc]

end LeafSpace

end FurtherProofs.GraphManifold
