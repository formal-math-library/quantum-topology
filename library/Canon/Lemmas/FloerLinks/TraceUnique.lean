/-
All trace foams of one isotopy induce one map of state spaces.
-/
import Canon.Lemmas.FloerLinks.TraceFoamMap
import Canon.Lemmas.FloerLinks.TraceSheets

/-!
# Traces determine maps

Two foams with the points of one trace agree in their collars at the bottom in turns and
thicknesses.  Every facet reaches the bottom: a path over one point inside a segment meets neither
vertices nor bindings.  So they agree everywhere and have one map of state spaces.

## Main results

* `FloerLinks.Trace.exists_facet_eq_bottom`: every facet reaches the bottom collar.
* `FloerLinks.Trace.foamMap_eq_of_isTraceFoam`: **the map of a trace foam is unique**.
-/

open GlFoam GlFoam.Triangulation Set Filter Topology

namespace FloerLinks.Trace

variable {T : ℕ} {V : Fin T → Fin 3 → Space}

/-- The inside of a triangle contains a horizontal interval. -/
theorem exists_horizontal (h : IsSpatial V) (t : Fin T) : ∃ x d : Space, x ∈ inner V t ∧ d ≠ 0 ∧
    d.2 = 0 ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), x + r • d ∈ inner V t := by
  obtain ⟨x, hx⟩ := (inner_infinite h t).nonempty
  obtain ⟨w, hw⟩ := h.exists_turnOf_ne_zero t
  set u := V t 1 - V t 0 with hu
  set v := V t 2 - V t 0 with hv
  have hne : ∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0 := fun a b e => by
    have h1 : det3 (a • u + b • v) v w = a * turnOf V t w := by
      simp only [turnOf, det3, ← hu, ← hv, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]
      ring
    have h2 : det3 u (a • u + b • v) w = b * turnOf V t w := by
      simp only [turnOf, det3, ← hu, ← hv, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]
      ring
    rw [e] at h1 h2
    simp [det3] at h1 h2
    exact ⟨h1.resolve_right hw, h2.resolve_right hw⟩
  obtain ⟨a, b, hab, hhor⟩ : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (a • u + b • v).2 = 0 := by
    by_cases h0 : u.2 = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h0]⟩
    · exact ⟨v.2, -u.2, Or.inr (neg_ne_zero.2 h0), by simp; ring⟩
  exact ⟨x, a • u + b • v, hx, fun e => hab.elim (fun ha => ha (hne a b e).1)
    (fun hb => hb (hne a b e).2), hhor, IsSpatial.eventually_mem_inner hx ⟨a, b, rfl⟩⟩

/-- The turn of a renumbered triangle. -/
theorem turnOf_rotate {t : Fin T} {C : Fin 3 → Space} {r : Fin 3}
    (hr : ∀ k, V t (k + r) = C k) (w : Space) :
    turnOf V t w = det3 (C 1 - C 0) (C 2 - C 0) w := by
  rw [← hr 0, ← hr 1, ← hr 2]
  fin_cases r <;> simp [turnOf, det3] <;> ring

/-- A point inside a renumbered triangle. -/
theorem mem_inner_rotate {t : Fin T} {C : Fin 3 → Space} {r : Fin 3}
    (hr : ∀ k, V t (k + r) = C k) {w : Fin 3 → ℝ} (hw₀ : ∀ k, 0 < w k) (hw : ∑ k, w k = 1) :
    ∑ k, w k • C k ∈ inner V t := by
  refine ⟨fun i => w (i - r), fun k => hw₀ _, ?_, ?_⟩
  · exact (Equiv.sum_comp (Equiv.subRight r) w).trans hw
  · refine (Fintype.sum_equiv (Equiv.subRight r) _ _ fun i => ?_)
    simp [← hr]

/-- Two low triangles of collars over one segment meet and are turned the same way. -/
theorem meets_of_collarFan {T' : ℕ} {V' : Fin T' → Fin 3 → Space} {t : Fin T} {t' : Fin T'}
    {r r' : Fin 3} {a b : ℝ × ℝ} {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε')
    (hr : ∀ k, V t (k + r) = collarFan a b 0 ε 0 k)
    (hr' : ∀ k, V' t' (k + r') = collarFan a b 0 ε' 0 k) :
    Meets V V' t t' ∧ SameTurn V V' t t' := by
  refine ⟨?_, fun w => ?_⟩
  · obtain ⟨δ, hδ, hle, hle'⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε / 4 ∧ δ ≤ ε' / 4 :=
      ⟨min ε ε' / 4, by positivity, by linarith [min_le_left ε ε'],
        by linarith [min_le_right ε ε']⟩
    have pt : ∀ η, 0 < η → δ ≤ η / 4 → ∃ w : Fin 3 → ℝ, (∀ k, 0 < w k) ∧ ∑ k, w k = 1 ∧
        ∑ k, w k • collarFan a b 0 η 0 k = ((1 / 2 : ℝ) • (a + b), δ) := by
      intro η hη hd
      have h1 : 2 * δ / η ≤ 1 / 2 := by rw [div_le_iff₀ hη]; linarith
      refine ⟨![(1 - 2 * δ / η) / 2, (1 - 2 * δ / η) / 2, 2 * δ / η], fun k => ?_, ?_, ?_⟩
      · fin_cases k <;> simp <;> first | positivity | linarith
      · simp [Fin.sum_univ_three]
      · simp only [Fin.sum_univ_three, collarFan]
        refine Prod.ext ?_ ?_
        · simp
          module
        · simp
          field_simp
    obtain ⟨w, h₀, h₁, h₂⟩ := pt ε hε hle
    obtain ⟨w', h₀', h₁', h₂'⟩ := pt ε' hε' hle'
    exact ⟨_, h₂ ▸ mem_inner_rotate hr h₀ h₁, h₂' ▸ mem_inner_rotate hr' h₀' h₁'⟩
  · rw [turnOf_rotate hr, turnOf_rotate hr']
    have key : ∀ η : ℝ, det3 (collarFan a b 0 η 0 1 - collarFan a b 0 η 0 0)
        (collarFan a b 0 η 0 2 - collarFan a b 0 η 0 0) w =
          η / 2 * det3 (b - a, 0) ((0, 0), 1) w := by
      intro η
      simp [det3, collarFan]
      ring
    rw [key, key, mul_pos_iff_of_pos_left (by linarith : 0 < ε / 2),
      mul_pos_iff_of_pos_left (by linarith : 0 < ε' / 2)]

variable {Γ Γ' : PlaneWeb} (ψ : FoamCat.PlaneIsotopy)

/-- A trace foam has the points of the trace. -/
theorem polyhedron_of_isTraceFoam {W : FoamBetween Γ Γ'} (hW : FoamCat.IsTraceFoam ψ W) :
    polyhedron W.vertex = tracePoint ψ '' (FoamCat.webSupport Γ ×ˢ Icc (0 : ℝ) 1) := by
  refine hW.2.trans ?_
  ext ⟨q, z⟩
  constructor
  · rintro ⟨hz, p, hp, e⟩
    exact ⟨(p, z), ⟨hp, hz⟩, Prod.ext e rfl⟩
  · rintro ⟨⟨p, z'⟩, ⟨hp, hz⟩, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨hz, p, hp, rfl⟩

/-- **Facets reach the bottom.**  In a foam with the points of a trace every facet has a triangle
of the bottom collar with a side in the lower plane. -/
theorem exists_facet_eq_bottom {W : FoamBetween Γ Γ'}
    (hW : polyhedron W.vertex = tracePoint ψ '' (FoamCat.webSupport Γ ×ˢ Icc (0 : ℝ) 1))
    {ε : ℝ} (hε : 0 < ε) {fan : Fin Γ.numEdges × Fin 4 → Fin W.numTriangles}
    (hfan : ∀ e j, ∃ r, ∀ k, W.vertex (fan (e, j)) (k + r) =
      collarFan (Γ.head e) (Γ.tail e) 0 ε j k)
    (honly : ∀ t k, (W.vertex t k).2 = 0 → t ∈ Set.range fan) (t : Fin W.numTriangles) :
    ∃ e, W.toFoam.facet t = W.toFoam.facet (fan (e, 0)) := by
  classical
  have h := IsSpatial.of_isEmbedded W.embedded
  -- a point of the web whose path avoids the vertices and is no end
  obtain ⟨x, d, hx, hd, hd₂, hev⟩ := exists_horizontal h t
  let bad : Finset (ℝ × ℝ) :=
    (points W.vertex).image (fun v => (ψ.toFun v.2).symm v.1) ∪ Γ.points
  let at' : ℝ → ℝ × ℝ := fun r => (ψ.toFun x.2).symm (x + r • d).1
  have hat : Function.Injective at' := fun r r' e => by
    have := congrArg (fun p => p - x.1) ((ψ.toFun x.2).symm.injective e)
    simp only [Prod.fst_add, Prod.smul_fst, add_sub_cancel_left] at this
    exact smul_left_injective ℝ (fun e => hd (Prod.ext e hd₂)) this
  obtain ⟨R, hR, hRev⟩ : ∃ R, (0 : ℝ) < R ∧ ∀ r ∈ Ioo 0 R, x + r • d ∈ inner W.vertex t := by
    obtain ⟨R, hR, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
    exact ⟨R, hR, fun r hr => hsub hr⟩
  obtain ⟨_, ⟨r, hr, rfl⟩, hp⟩ :=
    ((Ioo_infinite hR).image hat.injOn).exists_notMem_finset bad
  rw [Finset.mem_union, not_or] at hp
  set y := x + r • d
  have hy : y ∈ polyhedron W.vertex := mem_iUnion.2 ⟨t, inner_subset_hull t (hRev r hr)⟩
  rw [hW] at hy
  obtain ⟨⟨p, z⟩, ⟨hpΓ, hz⟩, hpy⟩ := hy
  have hy₂ : z = x.2 := by
    have := congrArg Prod.snd hpy
    simpa [tracePoint, y, hd₂] using this
  have hpr : at' r = p := by
    show (ψ.toFun x.2).symm y.1 = p
    rw [← hpy, ← hy₂]
    exact (ψ.toFun z).symm_apply_apply p
  rw [hpr] at hp
  let path : ℝ → Space := fun s => tracePoint ψ (p, s)
  have hpath : Continuous path := (continuous_tracePoint ψ).comp (by fun_prop)
  have hmem : ∀ s ∈ Icc 0 z, ∃ t', path s ∈ convexHull ℝ (range (W.vertex t')) := fun s hs => by
    have : path s ∈ polyhedron W.vertex := by
      rw [hW]
      exact ⟨(p, s), ⟨hpΓ, hs.1, hs.2.trans hz.2⟩, rfl⟩
    exact mem_iUnion.1 this
  have hgood : ∀ s, path s ∉ points W.vertex ∧ ¬ IsBindingPoint W.vertex (path s) := fun s =>
    ⟨fun hm => hp.1 (Finset.mem_image.2 ⟨_, hm, (ψ.toFun s).symm_apply_apply p⟩),
      fun hb => hp.2 (mem_points_of_isBindingPoint hW hpΓ hb)⟩
  -- along the path the facet stays
  let cover : (Facet W.vertex → Prop) → Set ℝ := fun P => {s | ∃ t', P (W.toFoam.facet t') ∧
    path s ∈ convexHull ℝ (range (W.vertex t'))}
  have hcl : ∀ P, IsClosed (cover P) := fun P => by
    have : cover P = ⋃ t' ∈ {t' | P (W.toFoam.facet t')},
        path ⁻¹' convexHull ℝ (range (W.vertex t')) := by
      ext s
      simp [cover]
    rw [this]
    exact (Set.toFinite _).isClosed_biUnion fun t' _ => (isClosed_hull t').preimage hpath
  obtain ⟨t₀, hf, ht₀⟩ : 0 ∈ cover (· = W.toFoam.facet t) := by
    by_contra h0
    obtain ⟨t₁, ht₁⟩ := hmem 0 ⟨le_rfl, hz.1⟩
    obtain ⟨s, -, ⟨a, ha, has⟩, b, hb, hbs⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc
      (cover (· = W.toFoam.facet t)) (cover (· ≠ W.toFoam.facet t))
      (hcl (· = W.toFoam.facet t)) (hcl (· ≠ W.toFoam.facet t))
      (fun s hs => by
        obtain ⟨t', ht'⟩ := hmem s hs
        exact (em (W.toFoam.facet t' = W.toFoam.facet t)).imp (fun e => ⟨t', e, ht'⟩)
          fun e => ⟨t', e, ht'⟩)
      ⟨z, ⟨hz.1, le_rfl⟩, t, rfl, by
        show tracePoint ψ (p, z) ∈ _
        rw [hpy]
        exact inner_subset_hull t (hRev r hr)⟩
      ⟨0, ⟨le_rfl, hz.1⟩, t₁, fun e => h0 ⟨t₁, e, ht₁⟩, ht₁⟩
    exact hb ((facet_eq_at h (hgood s).1 (hgood s).2 hbs has).trans ha)
  -- the triangle at the bottom is one of the collar with a side there
  have h00 : path 0 = (p, 0) := Prod.ext (ψ.2.2 p) rfl
  obtain ⟨w, hw₀, hw, he⟩ := (mem_hull_iff t₀ _).1 ht₀
  rw [h00] at he
  have hzero : ∀ i, 0 < w i → (W.vertex t₀ i).2 = 0 := fun i hi => by
    have hs := congrArg Prod.snd he
    simp only [comb, Prod.snd_sum, Prod.smul_snd, smul_eq_mul] at hs
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (hw₀ i) (W.height_mem t₀ i).1).1 hs i (Finset.mem_univ _)
    exact (mul_eq_zero.1 this).resolve_left hi.ne'
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, (0 : ℝ) < w i := by
    by_contra hno
    push Not at hno
    linarith [Finset.sum_nonpos (s := Finset.univ) fun i _ => hno i (Finset.mem_univ _)]
  obtain ⟨⟨e, j⟩, rfl⟩ := honly t₀ i (hzero i hi)
  refine ⟨e, ?_⟩
  obtain ⟨r₀, hr₀⟩ := hfan e j
  suffices j = 0 by subst this; exact hf.symm
  by_contra hj
  have hends : ∀ k, 0 < w (k + r₀) → (collarFan (Γ.head e) (Γ.tail e) 0 ε j k).2 = 0 := fun k hk =>
    hr₀ k ▸ hzero _ hk
  have hwr : w r₀ + w (1 + r₀) + w (2 + r₀) = 1 := by
    rw [Fin.sum_univ_three] at hw
    fin_cases r₀ <;> simp <;> linarith
  have hsum : (p, (0 : ℝ)) = ∑ k, w (k + r₀) • collarFan (Γ.head e) (Γ.tail e) 0 ε j k := by
    rw [← he]
    refine (Fintype.sum_equiv (Equiv.addRight r₀) _ _ fun k => ?_).symm
    simp [hr₀]
  have h2 : w (2 + r₀) = 0 := by
    by_contra h
    have := hends 2 (lt_of_le_of_ne (hw₀ _) (Ne.symm h))
    fin_cases j <;> simp [collarFan] at this <;> linarith
  have hnope : ∀ v : ℝ × ℝ, p = v → (v = Γ.tail e ∨ v = Γ.head e) → False := by
    rintro v rfl (e' | e') <;> refine hp.2 ?_ <;> rw [e', PlaneWeb.points]
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  fin_cases j
  · exact hj rfl
  · have h1 : w (1 + r₀) = 0 := by
      by_contra h
      have := hends 1 (lt_of_le_of_ne (hw₀ _) (Ne.symm h))
      simp [collarFan] at this
      linarith
    rw [Fin.sum_univ_three, zero_add, h1, h2] at hsum
    simp only [h1, h2, add_zero] at hwr
    exact hnope _ (by simpa [collarFan, hwr] using congrArg Prod.fst hsum) (Or.inl rfl)
  · have h1 : w (1 + r₀) = 0 := by
      by_contra h
      have := hends 1 (lt_of_le_of_ne (hw₀ _) (Ne.symm h))
      simp [collarFan] at this
      linarith
    have h0 : w r₀ = 0 := by
      by_contra h
      have := hends 0 (lt_of_le_of_ne (hw₀ _) (by rw [zero_add]; exact Ne.symm h))
      simp [collarFan] at this
      linarith
    simp [h0, h1, h2] at hwr
  · have h0 : w r₀ = 0 := by
      by_contra h
      have := hends 0 (lt_of_le_of_ne (hw₀ _) (by rw [zero_add]; exact Ne.symm h))
      simp [collarFan] at this
      linarith
    rw [Fin.sum_univ_three, zero_add, h0, h2] at hsum
    simp only [h0, h2, zero_add, add_zero] at hwr
    exact hnope _ (by simpa [collarFan, hwr] using congrArg Prod.fst hsum) (Or.inr rfl)

variable {N : ℕ} {k : Type} [CommRing k]

/-- **The map of a trace is unique.**  Two trace foams of one isotopy with the same ends induce
one map of state spaces. -/
theorem foamMap_eq_of_isTraceFoam {W W' : FoamBetween Γ Γ'} (hW : FoamCat.IsTraceFoam ψ W)
    (hW' : FoamCat.IsTraceFoam ψ W') :
    StateSpace.foamMap N k W = StateSpace.foamMap N k W' := by
  have hP : polyhedron W.vertex = polyhedron W'.vertex :=
    (polyhedron_of_isTraceFoam ψ hW).trans (polyhedron_of_isTraceFoam ψ hW').symm
  have S : SamePolyhedron W.toFoam W'.toFoam :=
    ⟨.of_isEmbedded W.embedded, .of_isEmbedded W'.embedded, hP⟩
  obtain ⟨ε, hε, fan, hfan, honly⟩ := W.lower_collar
  obtain ⟨ε', hε', fan', hfan', -⟩ := W'.lower_collar
  have bottom : ∀ e, Meets W.vertex W'.vertex (fan (e, 0)) (fan' (e, 0)) ∧
      SameTurn W.vertex W'.vertex (fan (e, 0)) (fan' (e, 0)) := fun e => by
    obtain ⟨-, r, hr⟩ := hfan e 0
    obtain ⟨-, r', hr'⟩ := hfan' e 0
    exact meets_of_collarFan hε.1 hε'.1 hr hr'
  have reach := exists_facet_eq_bottom ψ (polyhedron_of_isTraceFoam ψ hW) hε.1
    (fun e j => (hfan e j).2) honly
  refine foamMap_eq_of_foamSupport_eq (hW.2.trans hW'.2.symm) (fun {t t'} m => ?_)
    fun {t t'} m => ?_
  · obtain ⟨e, he⟩ := reach t
    exact (S.sameTurn_iff_of_facet he m (bottom e).1).2 (bottom e).2
  · obtain ⟨e, he⟩ := reach t
    have e' : W'.toFoam.facet t' = W'.toFoam.facet (fan' (e, 0)) := by
      rw [← S.facetEquiv_facet m, he, S.facetEquiv_facet (bottom e).1]
    refine ⟨by rw [he, e', (hfan e 0).1, (hfan' e 0).1], ?_⟩
    rw [hW.1, hW'.1]
    simp

end FloerLinks.Trace
