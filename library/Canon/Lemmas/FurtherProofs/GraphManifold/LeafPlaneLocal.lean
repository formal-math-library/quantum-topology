/-
Local estimates in the universal covers of the leaves of a foliated three-manifold.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafPlane
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible

/-!
# Local estimates in leaf planes

In a compact foliated space every ball of a certain size lies in a box.  Inside such balls the leaf
planes look like the horizontal planes of a box.

## Main definitions

* `IsBoxSize S ε`: every ball of radius `ε` lies in a box.

## Main results

* `IsLeafPlane.eq_of_isNear`: nearby points of a leaf plane with the same image are equal.
* `exists_isNear_of_dist_lt`: nearby points of a leaf plane with close images are closer.
* `exists_path_of_tendsto`: the limits of the ends of short paths in leaves are joined by such
  paths.
* `exists_log_of_isBoxSize`: logarithms near a point of a leaf plane.
-/

open Set Filter Topology Topology.Pseudogroup Metric
open scoped unitInterval

noncomputable section

namespace FurtherProofs.GraphManifold

universe u

section Plaque

variable {Y : Type u} [TopologicalSpace Y] {F : CodimensionFoliation 3 1 Y}
  {S : Set (HeightChart Y)} {p : ℂ → Y}

/-- The plaque of a box through a point of a leaf plane lifts to the leaf plane, and paths in the
box run in it. -/
theorem IsLeafPlane.exists_plaque (hS : IsCoorientation F S) (hp : IsLeafPlane F p)
    {β : EuclideanSpace ℝ (Fin 2) × ℝ → Y} (hβ : IsBox S β) {a : ℂ}
    {v : EuclideanSpace ℝ (Fin 2)} {c : ℝ} (ha : β (v, c) = p a) :
    ∃ f : C(EuclideanSpace ℝ (Fin 2), ℂ), f v = a ∧ (∀ w, p (f w) = β (w, c)) ∧
      ∀ (b : ℂ) (δ : Path a b), (∀ t, p (δ t) ∈ range β) →
        ∃ g : C(I, EuclideanSpace ℝ (Fin 2)), g 0 = v ∧ ∀ t, f (g t) = δ t := by
  let P : C(EuclideanSpace ℝ (Fin 2), Leafwise F) := ⟨fun w => Leafwise.of F (β (w, c)),
    Leafwise.continuous_of_comp_iff.2 ⟨hβ.isOpenEmbedding.continuous.comp (by fun_prop),
      (hβ.isLeafMap_iff hS (by fun_prop)).2 fun _ => .of_forall fun _ => rfl⟩⟩
  obtain ⟨f, ⟨hfv, hf⟩, -⟩ := IsCoveringMap.existsUnique_continuousMap_lifts hp P v a
    (congrArg (Leafwise.of F) ha.symm)
  have hf' : ∀ w, p (f w) = β (w, c) := fun w => (Leafwise.of F).injective (congrFun hf w)
  refine ⟨f, hfv, hf', fun b δ hδ => ?_⟩
  obtain ⟨g, c', hg, he⟩ := hβ.exists_leaf_comp_eq hS (f := p ∘ δ)
    (hp.continuous.comp δ.continuous) (Leafwise.continuous_of_comp_iff.1
      (hp.continuous_of.comp δ.continuous)).2 hδ
  have h0 : (g 0, c') = (v, c) := hβ.isOpenEmbedding.injective
    ((he 0).trans ((congrArg p δ.source).trans ha.symm))
  obtain ⟨h1, rfl⟩ := Prod.mk.inj h0
  refine ⟨⟨g, hg⟩, h1, congrFun (IsCoveringMap.eq_of_comp_eq hp (f.continuous.comp hg) δ.continuous
    (funext fun t => congrArg (Leafwise.of F) ((hf' _).trans (he t))) 0 ?_)⟩
  simp [h1, hfv]

end Plaque

variable {Y : Type u} [MetricSpace Y] {F : CodimensionFoliation 3 1 Y} {S : Set (HeightChart Y)}
  {p : ℂ → Y} {ε r : ℝ}

/-- Every ball of radius `ε` lies in a box. -/
def IsBoxSize (S : Set (HeightChart Y)) (ε : ℝ) : Prop :=
  ∀ y : Y, ∃ β, IsBox S β ∧ ball y ε ⊆ range β

/-- Every ball of a certain radius lies in a box of a given size. -/
theorem IsCoorientation.exists_isBox_ball [CompactSpace Y] (hS : IsCoorientation F S) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ r > 0, ∀ y : Y, ∃ β, IsBox S β ∧ ball y r ⊆ range β ∧ range β ⊆ ball y ρ := by
  choose β hβ hy hβy using fun y : Y => hS.exists_isBox y (ball_mem_nhds y (half_pos hρ))
  obtain ⟨r, hr, h⟩ := lebesgue_number_lemma_of_metric (isCompact_univ (X := Y))
    (fun y => (hβ y).isOpenEmbedding.isOpen_range) fun y _ => mem_iUnion.2 ⟨y, hy y⟩
  refine ⟨r, hr, fun y => ?_⟩
  obtain ⟨z, hz⟩ := h y (mem_univ y)
  refine ⟨β z, hβ z, hz, (hβy z).trans fun w hw => ?_⟩
  have := hβy z (hz (mem_ball_self hr))
  rw [mem_ball] at hw this ⊢
  linarith [dist_triangle_right w y z]

/-- In a compact space some size is that of a box. -/
theorem IsCoorientation.exists_isBoxSize [CompactSpace Y] (hS : IsCoorientation F S) :
    ∃ ε > 0, IsBoxSize S ε :=
  let ⟨r, hr, h⟩ := hS.exists_isBox_ball zero_lt_one
  ⟨r, hr, fun y => let ⟨β, hβ, h, _⟩ := h y; ⟨β, hβ, h⟩⟩

/-- Nearby points of a leaf plane with the same image are equal. -/
theorem IsLeafPlane.eq_of_isNear (hS : IsCoorientation F S) (hp : IsLeafPlane F p)
    (hε : IsBoxSize S ε) {a b : ℂ} (h : IsNear p ε a b) (hab : p a = p b) : a = b := by
  obtain ⟨δ, hδ⟩ := h
  obtain ⟨β, hβ, hβa⟩ := hε (p a)
  have hδβ : ∀ t, p (δ t) ∈ range β := fun t => hβa (by simpa using hδ t 0)
  obtain ⟨⟨v, c⟩, hv⟩ : p a ∈ range β := by simpa using hδβ 0
  obtain ⟨f, hfv, hf, h⟩ := hp.exists_plaque hS hβ hv
  obtain ⟨g, hg, hgδ⟩ := h b δ hδβ
  have h1 : f (g 1) = b := by simpa using hgδ 1
  have : (g 1, c) = (v, c) := hβ.isOpenEmbedding.injective (by rw [← hf, h1, hv, hab])
  rw [← h1, (Prod.mk.inj this).1, hfv]

/-- **Close images.**  Nearby points of leaf planes with close images are closer to each other. -/
theorem exists_isNear_of_dist_lt [CompactSpace Y] (hS : IsCoorientation F S) (hε : IsBoxSize S ε)
    (hr : r < ε) {ρ : ℝ} (hρ : 0 < ρ) : ∃ ω > 0, ∀ p : ℂ → Y, IsLeafPlane F p → ∀ a b,
      IsNear p r a b → dist (p a) (p b) < ω → IsNear p ρ a b := by
  by_contra! h
  choose p hp a b hab hd hn using fun n : ℕ => h (1 / (n + 1)) Nat.one_div_pos_of_nat
  obtain ⟨y, -, hy⟩ := isCompact_univ.ultrafilter_le_nhds ((hyperfilter ℕ).map fun n => p n (a n))
    (by simp)
  have ha : Tendsto (fun n => p n (a n)) (hyperfilter ℕ) (𝓝 y) := hy
  have hb : Tendsto (fun n => p n (b n)) (hyperfilter ℕ) (𝓝 y) := by
    refine ha.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => (hd n).le) ?_)
    exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop
  obtain ⟨β, hβ, hβy⟩ := hε y
  obtain ⟨z, hz⟩ := hβy (mem_ball_self ((dist_nonneg.trans_lt (hab 0).dist_lt).trans hr))
  obtain ⟨κ, hκ, hκβ⟩ := Metric.mem_nhds_iff.1
    (hβ.isOpenEmbedding.continuous.continuousAt.preimage_mem_nhds
      (show ball y (ρ / 2) ∈ 𝓝 (β z) by rw [hz]; exact ball_mem_nhds _ (half_pos hρ)))
  have hB : β '' ball z κ ∈ 𝓝 y := by
    rw [← hz]
    exact hβ.isOpenEmbedding.isOpenMap.image_mem_nhds (ball_mem_nhds _ hκ)
  obtain ⟨n, h1, h2, h3⟩ := ((ha.eventually hB).and ((hb.eventually hB).and
    (ha.eventually (ball_mem_nhds y (sub_pos.2 hr))))).exists
  obtain ⟨δ, hδ⟩ := hab n
  have hδβ : ∀ t, p n (δ t) ∈ range β := fun t => hβy <| by
    have h4 : dist (p n (δ t)) (p n (a n)) < r := by simpa using hδ t 0
    rw [mem_ball]
    linarith [dist_triangle (p n (δ t)) (p n (a n)) y]
  obtain ⟨⟨v, c⟩, hv, hva⟩ := h1
  obtain ⟨f, hfv, hf, h⟩ := (hp n).exists_plaque hS hβ hva
  obtain ⟨g, hg, hgδ⟩ := h _ δ hδβ
  have h1 : f (g 1) = b n := by simpa using hgδ 1
  obtain ⟨w, hw, hwb⟩ := h2
  have hwg : w = (g 1, c) := hβ.isOpenEmbedding.injective (by rw [← hf, h1, hwb])
  refine hn n ⟨((Path.segment v (g 1)).map f.continuous).cast hfv.symm h1.symm, fun s t => ?_⟩
  have key : ∀ t : I, dist (p n (f (Path.segment v (g 1) t))) y < ρ / 2 := fun t => by
    rw [hf]
    refine hκβ ?_
    have := (convex_ball z κ).lineMap_mem hv (hwg ▸ hw) t.2
    rwa [show ((Path.segment v (g 1) t, c) : EuclideanSpace ℝ (Fin 2) × ℝ) =
      AffineMap.lineMap (v, c) (g 1, c) (t : ℝ) from Prod.ext
        (by simp [AffineMap.lineMap_apply]) (by simp [AffineMap.lineMap_apply])]
  have := dist_triangle_right (p n (f (Path.segment v (g 1) s)))
    (p n (f (Path.segment v (g 1) t))) y
  exact this.trans_lt (by linarith [key s, key t])

/-- **Limits of short paths in leaves.**  If short paths in leaves join points that tend to `y` and
to `z`, then `y` and `z` are joined by paths in a leaf close to them. -/
theorem exists_path_of_tendsto [CompactSpace Y] (hS : IsCoorientation F S) (hε : IsBoxSize S ε)
    (hr : r < ε) {J : Type*} {l : Filter J} {u v : J → Y} {y z : Y} (hu : Tendsto u l (𝓝 y))
    (hv : Tendsto v l (𝓝 z)) {δ : ∀ j, Path (u j) (v j)} (hl : ∀ j, IsLeafMap F (δ j))
    (hδ : ∀ j s t, dist (δ j s) (δ j t) < r) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ j in l, ∃ d : Path y z, IsLeafMap F d ∧ ∀ t, dist (d t) (δ j t) < ρ := by
  rcases l.eq_or_neBot with rfl | hl'
  · simp
  obtain ⟨j₀⟩ := l.nonempty_of_neBot
  have hr0 : 0 < r := dist_nonneg.trans_lt (hδ j₀ 0 0)
  obtain ⟨β, hβ, hβy⟩ := hε y
  have hz : dist z y ≤ r := le_of_tendsto (hv.dist hu) (.of_forall fun j => by
    simpa using (hδ j 1 0).le)
  obtain ⟨⟨v₀, c⟩, hv₀⟩ := hβy (mem_ball_self (hr0.trans hr))
  obtain ⟨⟨w₀, c'⟩, hw₀⟩ := hβy (show z ∈ ball y ε from hz.trans_lt hr)
  -- the paths in the coordinates of the box
  have key : ∀ κ > 0, ∀ᶠ j in l, ∃ (g : I → EuclideanSpace ℝ (Fin 2)) (a : ℝ), Continuous g ∧
      (∀ t, β (g t, a) = δ j t) ∧ dist (g 0) v₀ < κ ∧ dist a c < κ ∧ dist (g 1) w₀ < κ ∧
      dist a c' < κ := fun κ hκ => by
    have hB : ∀ z : EuclideanSpace ℝ (Fin 2) × ℝ, β '' ball z κ ∈ 𝓝 (β z) := fun z =>
      hβ.isOpenEmbedding.isOpenMap.image_mem_nhds (ball_mem_nhds _ hκ)
    filter_upwards [hu.eventually (hv₀ ▸ hB _), hv.eventually (hw₀ ▸ hB _),
      hu.eventually (ball_mem_nhds y (sub_pos.2 hr))] with j h1 h2 h3
    obtain ⟨g, a, hg, he⟩ := hβ.exists_leaf_comp_eq hS (δ j).continuous (hl j) fun t => hβy <| by
      have h4 : dist (δ j t) (u j) < r := by simpa using hδ j t 0
      rw [mem_ball]
      linarith [dist_triangle (δ j t) (u j) y]
    obtain ⟨x, hx, hxu⟩ := h1
    obtain ⟨x', hx', hxv⟩ := h2
    obtain rfl : x = (g 0, a) := hβ.isOpenEmbedding.injective (by rw [hxu, he, (δ j).source])
    obtain rfl : x' = (g 1, a) := hβ.isOpenEmbedding.injective (by rw [hxv, he, (δ j).target])
    rw [mem_ball, Prod.dist_eq, max_lt_iff] at hx hx'
    exact ⟨g, a, hg, he, hx.1, hx.2, hx'.1, hx'.2⟩
  obtain rfl : c = c' := eq_of_forall_dist_le fun κ hκ => by
    obtain ⟨j, g, a, -, -, -, h1, -, h2⟩ := (key (κ / 2) (half_pos hκ)).exists
    linarith [dist_triangle_left c c' a]
  have hK : IsCompact (β ⁻¹' closedBall y ((r + ε) / 2)) :=
    hβ.isOpenEmbedding.isInducing.isCompact_preimage'
      isClosed_closedBall.isCompact ((closedBall_subset_ball (by linarith)).trans hβy)
  obtain ⟨κ, hκ, hκβ⟩ := Metric.mem_uniformity_dist.1 (hK.uniformContinuousAt_of_continuousAt β
    (fun z _ => hβ.isOpenEmbedding.continuous.continuousAt) (Metric.dist_mem_uniformity hρ))
  filter_upwards [key κ hκ, hu.eventually (ball_mem_nhds y (half_pos (sub_pos.2 hr)))]
    with j ⟨g, a, hg, he, h1, h2, h3, h4⟩ h5
  have hc : Continuous fun t : I =>
      (g t + ((1 - (t : ℝ)) • (v₀ - g 0) + (t : ℝ) • (w₀ - g 1)), c) := by fun_prop
  refine ⟨⟨⟨_, hβ.isOpenEmbedding.continuous.comp hc⟩, by simpa using hv₀, by simpa using hw₀⟩,
    (hβ.isLeafMap_iff hS hc).2 fun _ => .of_forall fun _ => rfl, fun t => ?_⟩
  rw [← he, dist_comm]
  refine hκβ (a := (g t, a)) (b := (_, c)) ?_ ?_
  · rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, h2⟩
    rw [dist_comm, dist_self_add_left]
    refine mem_ball_zero_iff.1 ((convex_ball (0 : EuclideanSpace ℝ (Fin 2)) κ)
      (by rwa [mem_ball_zero_iff, ← dist_eq_norm, dist_comm])
      (by rwa [mem_ball_zero_iff, ← dist_eq_norm, dist_comm])
      (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel 1 _))
  · have h6 : dist (δ j t) (u j) < r := by simpa using hδ j t 0
    rw [mem_preimage, he, mem_closedBall]
    linarith [dist_triangle (δ j t) (u j) y]

/-- **Logarithms.**  On the part of a leaf plane near a point `w` there is a logarithm of `v - z`,
if the point `z` is not so near to `w`. -/
theorem exists_log_of_isBoxSize [CompactSpace Y] (hS : IsCoorientation F S) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ s > 0, ∀ p : ℂ → Y, IsLeafPlane F p → ∀ w z, ¬ IsNear p ρ w z →
      ∃ L : ℂ → ℂ, ContinuousOn L {v | IsNear p s w v} ∧
        ∀ v, IsNear p s w v → Complex.exp (L v) = v - z := by
  obtain ⟨s, hs, h⟩ := hS.exists_isBox_ball (half_pos hρ)
  refine ⟨s, hs, fun p hp w z hwz => ?_⟩
  obtain ⟨β, hβ, hβs, hβρ⟩ := h (p w)
  obtain ⟨⟨x, c⟩, hx⟩ := hβs (mem_ball_self hs)
  obtain ⟨f, hfx, hf, hfδ⟩ := hp.exists_plaque hS hβ hx
  have hz : ∀ y, f y ≠ z := by
    rintro y rfl
    refine hwz ⟨((Path.segment x y).map f.continuous).cast hfx.symm rfl, fun s t => ?_⟩
    have key : ∀ t : I, dist (p (f (Path.segment x y t))) (p w) < ρ / 2 := fun t => by
      rw [hf]
      exact hβρ ⟨_, rfl⟩
    exact (dist_triangle_right _ _ (p w)).trans_lt ((add_lt_add (key s) (key t)).trans_eq
      (add_halves ρ))
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨fun y => f y - z, by fun_prop⟩ (Complex.exp_log (sub_ne_zero.2 (hz x)))
    (fun y => sub_ne_zero.2 (hz y))
  let e := hβ.isOpenEmbedding.toOpenPartialHomeomorph β
  have hδβ : ∀ (v : ℂ) (δ : Path w v), (∀ s' t, dist (p (δ s')) (p (δ t)) < s) →
      ∀ t, p (δ t) ∈ range β := fun v δ hδ t => hβs (by simpa using hδ t 0)
  refine ⟨fun v => L (e.symm (p v)).1, L.continuous.comp_continuousOn
    (ContinuousOn.fst (e.continuousOn_symm.comp hp.continuous.continuousOn ?_)),
    fun v ⟨δ, hδ⟩ => ?_⟩
  · rintro v ⟨δ, hδ⟩
    simpa [e] using hδβ v δ hδ 1
  · obtain ⟨g, -, hg⟩ := hfδ v δ (hδβ v δ hδ)
    have h1 : f (g 1) = v := by simpa using hg 1
    have h2 : e.symm (p v) = (g 1, c) := by
      rw [← h1, hf]
      exact e.left_inv (mem_univ _)
    beta_reduce
    rw [h2]
    exact (congrFun hL (g 1)).trans (congrArg (· - z) h1)

end FurtherProofs.GraphManifold
