/-
Limits of loops that bound in the leaves of a taut foliation.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.ClearPath
import Canon.Lemmas.FurtherProofs.GraphManifold.CompactLeaf
import Canon.Lemmas.FurtherProofs.GraphManifold.NoVanishingCycles

/-!
# Limits of loops that bound in their leaves

A taut foliation of a closed three-manifold whose maps to the circle have logarithms has no
vanishing cycles.  So a loop in a leaf bounds in this leaf if it is a limit of loops that bound in
their leaves.

## Main results

* `nullLoopsClosed_of_isTopologicallyTaut`: the loops that bound in their leaves form a closed set.
-/

open Set Filter Topology Topology.Pseudogroup
open scoped unitInterval

noncomputable section

namespace FurtherProofs.GraphManifold

universe u

section

variable {Y : Type u} [MetricSpace Y] {F : CodimensionFoliation 3 1 Y} {S : Set (HeightChart Y)}
  {T : Type*} [MetricSpace T] {γ : C(T, Y)} {E r ρ s θ : ℝ} {J : Type*} {l : Filter J} {p : ℂ → Y}
  {q : J → ℂ → Y} {a b : ℂ}

/-- Short parts of paths that tend to a path are short. -/
theorem Leafwise.TendstoPath.eventually_isNear {D : J → C(I, ℂ)} {e : I → Y}
    (hD : Leafwise.TendstoPath l (fun j t => q j (D j t)) e) (hθ : 0 < θ) (t : I) :
    ∀ᶠ t' in 𝓝 t, ∀ᶠ j in l, IsNear (q j) θ (D j t) (D j t') := by
  obtain ⟨U, hU, V, hV, h⟩ := mem_prod_iff.1
    ((hD t).eventually (Metric.ball_mem_nhds _ (half_pos hθ)))
  obtain ⟨x, y, ht, hN, hNV⟩ := exists_Icc_mem_subset_of_mem_nhds hV
  filter_upwards [hN] with t' ht'
  filter_upwards [hU] with j hj
  let c : Path (D j 0) (D j 1) := ⟨D j, rfl, rfl⟩
  have hc : ∀ u, dist (q j (c.subpath t t' u)) (e t) < θ / 2 := fun u => by
    obtain ⟨v, hv, hvu⟩ := c.range_subpath t t' ▸ mem_range_self u
    have hjv : (j, v) ∈ U ×ˢ V := ⟨hj, hNV (uIcc_subset_Icc ht ht' hv)⟩
    exact hvu ▸ h hjv
  exact ⟨c.subpath t t', fun u v =>
    (dist_triangle_right _ _ (e t)).trans_lt ((add_lt_add (hc u) (hc v)).trans_eq (add_halves θ))⟩

/-- If paths in leaf planes come close to a path in a leaf plane, and if the beginning of this path
slides to points near those of the paths nearby, then so does its end. -/
theorem eventually_isNear_of_tendstoPath [CompactSpace Y] (hS : IsCoorientation F S)
    (hE : IsBoxSize S E) (hθ : 0 < θ) (hθE : 3 * θ < E) (hp : IsLeafPlane F p)
    (hq : ∀ j, IsLeafPlane F (q j)) {X : ℂ → J → ℂ}
    (hX : ∀ b, Tendsto (fun j => q j (X b j)) l (𝓝 (p b)))
    (hXn : ∀ r b c, IsNear p r b c → ∀ᶠ j in l, IsNear (q j) r (X b j) (X c j)) (δ : Path a b)
    {D : J → C(I, ℂ)} (hD : Leafwise.TendstoPath l (fun j t => q j (D j t)) fun t => p (δ t))
    (h0 : ∀ᶠ j in l, IsNear (q j) θ (X a j) (D j 0)) :
    ∀ᶠ j in l, IsNear (q j) θ (X b j) (D j 1) := by
  obtain ⟨ω, hω, hωθ⟩ := exists_isNear_of_dist_lt hS hE hθE hθ
  have step : ∀ t t', IsNear p θ (δ t) (δ t') → (∀ᶠ j in l, IsNear (q j) θ (D j t) (D j t')) →
      (∀ᶠ j in l, IsNear (q j) θ (X (δ t) j) (D j t)) →
        ∀ᶠ j in l, IsNear (q j) θ (X (δ t') j) (D j t') := fun t t' h1 h2 h3 => by
    filter_upwards [hXn _ _ _ h1, h2, h3,
      (hX (δ t')).eventually (Metric.ball_mem_nhds _ (half_pos hω)),
      (hD.apply t').eventually (Metric.ball_mem_nhds _ (half_pos hω))] with j h1 h2 h3 h4 h5
    exact hωθ _ (hq j) _ _ (((h1.symm.trans h3).trans h2).mono (by linarith))
      ((dist_triangle_right _ _ (p (δ t'))).trans_lt ((add_lt_add h4 h5).trans_eq (add_halves ω)))
  have key := PreconnectedSpace.induction₂' (fun t t' : I =>
    (∀ᶠ j in l, IsNear (q j) θ (X (δ t) j) (D j t)) →
      ∀ᶠ j in l, IsNear (q j) θ (X (δ t') j) (D j t')) (fun t => by
        filter_upwards [hD.eventually_isNear hθ t, δ.continuous.continuousAt.eventually
          (eventually_isNear hp.continuous hθ (δ t))] with t' h1 h2
        exact ⟨step t t' h2 h1, step t' t h2.symm (h1.mono fun _ h => h.symm)⟩)
    ⟨fun _ _ _ h h' => h' ∘ h⟩ 0 1
  simpa using key (by simpa using h0)

/-- Loops that bound in a leaf lift to loops of the leaf plane. -/
theorem IsLeafPlane.exists_loop (hp : IsLeafPlane F p) {d : Path (p a) (p a)}
    (h : IsLeafHomotopic F d (.refl _)) : ∃ D : Path a a, ∀ t, p (D t) = d t := by
  have hd : IsLeafMap F d := by
    obtain ⟨H, hH⟩ := h
    simpa using hH.comp (g := fun t : I => ((0 : I), t)) (by fun_prop)
  have h' := (Leafwise.isLeafHomotopic_iff hd (.refl F _)).1 h
  obtain ⟨D, hD⟩ := IsCoveringMap.exists_path_of_homotopic hp (γ := .refl a) (δ := .refl a)
    (e := Leafwise.path d hd) (Path.Homotopic.trans ⟨Path.Homotopy.reflTrans _⟩ h')
  exact ⟨D, fun t => (Leafwise.of F).injective (hD t)⟩

/-- Along a path off the transversals a chain of steps slides to the leaf planes nearby. -/
theorem exists_hasChain_isLink (hr : 0 < r) (hrs : r ≤ s) (hρ : 0 < ρ) (hp : IsLeafPlane F p)
    {X : ℂ → J → ℂ} (hX : ∀ b, Tendsto (fun j => q j (X b j)) l (𝓝 (p b)))
    (hXn : ∀ r b c, IsNear p r b c → ∀ᶠ j in l, IsNear (q j) r (X b j) (X c j)) (δ : Path a b)
    (hδ : ∀ u t, 2 * ρ < dist (p (δ u)) (γ t)) :
    ∃ n, HasChain (IsLink γ r ρ s l p q) n (a, X a) (b, X b) := by
  have link : ∀ {c d}, IsStep γ r ρ p 1 c d → IsLink γ r ρ s l p q (c, X c) (d, X d) := fun h =>
    ⟨h, hXn _ _ _ ((h.isNear hr).mono (by linarith)), hX _⟩
  have key := PreconnectedSpace.induction₂' (fun t t' : I => ∃ n, HasChain (IsLink γ r ρ s l p q) n
    (δ t, X (δ t)) (δ t', X (δ t'))) (fun t => by
      have h : IsStep γ r ρ p 1 (δ t) (δ t) := ⟨1 / 2, by norm_num, .refl _, fun _ =>
        ⟨fun _ => by simpa using hr, fun u => by simpa using by linarith [hδ t u]⟩⟩
      filter_upwards [δ.continuous.continuousAt.eventually (h.eventually hr hρ hp.continuous)]
        with t' h'
      exact ⟨⟨1, .single (link h')⟩, ⟨1, .single (link h'.symm)⟩⟩)
    ⟨fun _ _ _ ⟨m, h⟩ ⟨n, h'⟩ => ⟨m + n, h.trans h'⟩⟩ 0 1
  simpa using key

/-- **Limits of loops that bound in their leaves.**  In a taut foliation without compact leaves the
loops that bound in their leaves form a closed set. -/
theorem nullLoopsClosed_of_forall_not_isCompact [CompactSpace Y] (hS : IsCoorientation F S)
    (hF : IsTopologicallyTaut F)
    (hC : ∀ C : Set (Leafwise F), IsOpen C → C.Nonempty → ¬ IsCompact C) : NullLoopsClosed F := by
  intro a b d e hd hde he
  obtain ⟨p, hp, rfl⟩ := exists_isLeafPlane hC b
  obtain ⟨g, δ, hδ⟩ := hp.exists_lift (Leafwise.path e he)
  have hδe : ∀ t, p (δ t) = e t := fun t => (Leafwise.of F).injective (hδ t)
  obtain rfl : g = 0 := by
    by_contra hne
    have hg : p 0 = p g := by simpa using (hδe 1).symm
    obtain ⟨E, hE0, hE⟩ := hS.exists_isBoxSize
    have hE16 : 0 < E / 16 := by positivity
    obtain ⟨T, _, _, γ, hγ⟩ := exists_isDenseTransversal hF hE16
    obtain ⟨c, c', δ', hc, hc', hcc, hne', ρ, hρ, hclear⟩ :=
      hp.exists_clear_path hS hγ hg (Ne.symm hne) hE16
    obtain ⟨r, hr, s, hrs, hsE, H⟩ := exists_noVanishing hC hS hE hE0 hγ (by linarith) (half_pos hρ)
    choose q hq hq0 using fun n => exists_isLeafPlane hC (a n)
    obtain rfl : (fun n => q n 0) = a := funext hq0
    choose D hD using fun n => (hq n).exists_loop (hd n)
    have hDe : Leafwise.TendstoPath atTop (fun n t => q n (D n t)) fun t => p (δ t) := fun t => by
      simp only [hD, hδe]
      exact (hde.comp tendsto_fst).eval tendsto_snd
    obtain ⟨X, hX0, hX, hXn⟩ := hp.exists_slides hS hq (by simpa using hDe.apply 0)
    have h1 := eventually_isNear_of_tendstoPath hS hE hE16 (by linarith) hp hq hX hXn δ
      (D := fun n => D n) hDe (.of_forall fun n => by simpa [hX0] using IsNear.refl _ hE16 _)
    obtain ⟨n, hn⟩ := exists_hasChain_isLink (γ := γ) hr hrs (half_pos hρ) hp hX hXn δ'
      fun u t => by linarith [hclear u t]
    obtain ⟨ω, hω, hωs⟩ := exists_isNear_of_dist_lt hS hE (r := 3 * (E / 16)) (by linarith)
      (hr.trans_le hrs)
    refine hne' (H n ℕ atTop p q hp hq (c, X c) (c', X c') (hX c) hn hcc ?_)
    filter_upwards [h1, hXn _ _ _ hc, hXn _ _ _ hc',
      (hX c).eventually (Metric.ball_mem_nhds _ (half_pos hω)),
      (hX c').eventually (Metric.ball_mem_nhds _ (half_pos hω))] with n h1 h2 h3 h4 h5
    simp only [hX0, ContinuousMap.coe_coe, Path.target] at h1 h2
    exact hωs _ (hq n) _ _ (((h2.symm.trans h1.symm).trans h3).mono (by linarith))
      ((dist_triangle_right _ _ (p c)).trans_lt
        ((add_lt_add h4 (hcc ▸ h5)).trans_eq (add_halves ω)))
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic δ (.refl 0)
  have h : IsLeafHomotopic F (δ.map hp.continuous) ((Path.refl 0).map hp.continuous) :=
    ⟨H.map ⟨p, hp.continuous⟩, hp.isLeafMap.comp H.continuous⟩
  rwa [show δ.map hp.continuous = e from Path.ext (funext hδe)] at h

end

/-- **Limits of loops that bound in their leaves.**  In a taut co-oriented foliation the loops that
bound in their leaves form a closed set, if the maps of the space to the circle have logarithms. -/
theorem nullLoopsClosed_of_isTopologicallyTaut {Y : Type u} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace.MetrizableSpace Y] {F : CodimensionFoliation 3 1 Y} {S : Set (HeightChart Y)}
    (hS : IsCoorientation F S) (hF : IsTopologicallyTaut F)
    (hY : ∀ u : C(Y, Circle), Bruschlinsky.IsNull u) : NullLoopsClosed F := by
  let := TopologicalSpace.metrizableSpaceMetric Y
  exact nullLoopsClosed_of_forall_not_isCompact hS hF fun _ =>
    not_isCompact_of_isTopologicallyTaut hS hF hY

end FurtherProofs.GraphManifold
