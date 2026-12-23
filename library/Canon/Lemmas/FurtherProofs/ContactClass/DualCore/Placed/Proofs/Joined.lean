/-
The circles of two diagrams of a surgery are joined to the axes of the tube of the knot.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Placed.System
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Proofs.Joined

/-!
# The circles of two diagrams of a surgery are joined to the axes of the tube

Let diagrams of the manifold of a knot and of a surgered manifold lie on a common surface.  In the
upper body without the knot the framing circle is joined to a parallel of the knot, and its dual
circle to a meridian, by annuli with a common segment.  This is
`FurtherProofs.ContactClass.DualCore.IsCoreSystem.exists_isJoined` for diagrams of which it is not
yet known that they belong to a turned two-handle triple.

## Main results

* `FurtherProofs.ContactClass.DualCore.Placed.IsCoreSystem.exists_isJoined`: this.
-/

open scoped Manifold ContDiff Real
open Set Metric Topology Function HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherProofs.ContactClass.DualCore.Placed

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {D : AnalyticDiagram (-X.orientation)}
  {σ : PlacedPair T D₀ D} {n : ℕ} {b g : Fin (n + 1) → C(Circle, D₀.Surface)}

/-- A circle map on the surface of degree zero on the circles that are not dual to the knot
extends over the upper body without the knot. -/
theorem IsCoreSystem.exists_extension (hs : IsCoreSystem σ b g)
    {i : C(D₀.Surface, ↥(D.upperBody \ range (K 0)))}
    (hi : ∀ x, (i x : X.carrier) = surfaceMap σ x) (w : C(D₀.Surface, Circle))
    (hw : ∀ k : Fin n, Circle.degree (w.comp (b k.succ)) = 0) :
    ∃ V : C(↥(D.upperBody \ range (K 0)), Circle), V.comp i = w := by
  obtain ⟨E, hE, -, hEU⟩ := exists_dualTube σ
  obtain ⟨u, hu, hu1⟩ := exists_dualMap (hs.smooth 0).2
  have hoff : ∀ {γ : C(Circle, D₀.Surface)}, Disjoint (range γ) (range (g 0)) →
      Circle.degree (u.comp γ) = 0 := fun h' => degree_eq_zero_of_neg_one <| .inl fun z hz =>
    disjoint_left.1 h' ⟨z, rfl⟩ ((hu _).1 hz)
  -- the map `u` extends through the surgered manifold
  obtain ⟨V, hV⟩ : ∃ V : C(↥(D.upperBody \ range (K 0)), Circle), ∀ x, V (i x) = u x := by
    obtain ⟨r, hr⟩ := hs.range_snd
    have hc : ∀ j, Continuous (D₀.upper j) := fun j =>
      D₀.isDiagram.complexStructure.isEmbedding.continuous_iff.2
        (D₀.isDiagram.isPointed.upper_isEmbedding j).continuous
    obtain ⟨V₀, hV₀⟩ := DualCore.exists_extension D₀ u (b := fun j => ⟨D₀.upper j, hc j⟩)
      (fun _ => rfl) fun j => by
        have hj : ∀ z, D₀.upper j z ∈ range (g (r.symm j)) := fun z => by
          rw [hr, Equiv.apply_symm_apply]
          exact ⟨z, rfl⟩
        by_cases h0 : r.symm j = 0
        · exact degree_eq_zero_of_neg_one <| .inr fun z => (hu _).2 (h0 ▸ hj z)
        · refine hoff ((hs.disjoint _ _ h0).2.1.mono_left ?_)
          rintro _ ⟨z, rfl⟩
          exact hj z
    have hcont : Continuous fun y : ↥(D.upperBody \ range (K 0)) => E.toBase.symm y :=
      continuous_iff_continuousAt.2 fun y =>
        (DualTube.contMDiffAt_symm_of_isLocalDiffeomorphAt (E.isLocalDiffeomorphAt_toBase
          (by rw [← E.toBase_mem_core_iff, Equiv.apply_symm_apply]; exact y.2.2))).continuousAt.comp
            continuousAt_subtype_val
    refine ⟨V₀.comp ⟨fun y => ⟨E.toBase.symm y, (hEU _).2 (by
      rw [Equiv.apply_symm_apply]; exact y.2.1)⟩, hcont.subtype_mk _⟩, fun x => hV₀ x _ ?_⟩
    exact (Equiv.symm_apply_eq _).2 ((hi x).trans (hE x).symm)
  -- the correction of `w` by a power of `u`
  set m := Circle.degree (w.comp (b 0))
  set ε := Circle.degree (u.comp (b 0)) with hε
  have hε1 : ε * ε = 1 := by
    have := hu1 (b 0) (hs.smooth 0).1 (fun s t => by rw [eq_comm, hs.apply_eq_iff, and_comm])
      (by rw [Reflection.crossingSign_swap]; exact neg_ne_zero.2 hs.crossing)
    obtain h' | h' := Int.natAbs_eq ε <;> rw [h', hε, this] <;> rfl
  let w' : C(D₀.Surface, Circle) := ⟨fun x => w x ^ (1 : ℤ) * u x ^ (-(m * ε)), by fun_prop⟩
  have hw' : ∀ k, Circle.degree (w'.comp (b k)) = 0 := fun k => by
    refine (Circle.degree_zpow_mul_zpow (w.comp (b k)) (u.comp (b k)) 1 (-(m * ε))).trans ?_
    obtain rfl | ⟨k, rfl⟩ := k.eq_zero_or_eq_succ
    · linear_combination -m * hε1
    · rw [hw, hoff (hs.disjoint _ _ k.succ_ne_zero).2.2]
      simp
  -- the corrected map extends through the handlebody itself
  obtain ⟨V₁, hV₁⟩ : ∃ V : C(D.upperBody, Circle), ∀ x (y : D.upperBody),
      (y : X.carrier) = surfaceMap σ x → V y = w' x := by
    obtain ⟨r, hr⟩ := hs.range_fst
    set e := σ.surface
    have hι := D.isDiagram.complexStructure.isEmbedding
    have hc : ∀ j, Continuous (D.upper j) := fun j =>
      hι.continuous_iff.2 (D.isDiagram.isPointed.upper_isEmbedding j).continuous
    obtain ⟨V, hV⟩ := DualCore.exists_extension D (w'.comp (e.symm : C(D.Surface, D₀.Surface)))
      (b := fun j => ⟨D.upper j, hc j⟩) (fun _ => rfl) fun j => by
        obtain ⟨φ, hφ⟩ := exists_comp_eq_of_range_eq (β := b (r.symm j))
          (γ := (e.symm : C(D.Surface, D₀.Surface)).comp ⟨D.upper j, hc j⟩)
          (hs.smooth _).1.isEmbedding.injective (by
            rintro _ ⟨z, rfl⟩
            obtain ⟨t, ht⟩ := (hr (r.symm j)).superset ⟨z, by rw [Equiv.apply_symm_apply]⟩
            exact ⟨t, e.injective ((hι.injective ht).trans (e.apply_symm_apply _).symm)⟩)
        rw [ContinuousMap.comp_assoc, ← hφ, ← ContinuousMap.comp_assoc, Circle.degree_comp, hw',
          zero_mul]
    exact ⟨V, fun x y hy => (hV (e x) y hy).trans (congrArg w' (e.symm_apply_apply x))⟩
  refine ⟨⟨fun y => V₁ ⟨y, y.2.1⟩ * V y ^ (m * ε), by fun_prop⟩, ContinuousMap.ext fun x => ?_⟩
  change V₁ _ * V (i x) ^ (m * ε) = w x
  rw [hV₁ x _ (hi x), hV]
  change w x ^ (1 : ℤ) * u x ^ (-(m * ε)) * u x ^ (m * ε) = w x
  rw [zpow_one, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]

/-- **The surgery is the filling of the upper body along the parallels.** -/
theorem IsCoreSystem.isFilled (hs : IsCoreSystem σ b g) (hT : T.closedTube ⊆ D.upperBody)
    {i : C(D₀.Surface, ↥(D.upperBody \ range (K 0)))}
    (hi : ∀ x, (i x : X.carrier) = surfaceMap σ x) :
    IsFilled (puncturedTube T hT) i (curveLoop (g 0)) := by
  intro G _ ψ hψ hpar
  obtain ⟨E, hE, -, hEu⟩ := exists_dualTube σ
  have hET : E.tube.closedTube ⊆ D₀.upperBody := fun y hy =>
    (hEu y).2 (hT ((E.toBase_mem_closedTube_iff y).2 hy))
  -- the identification of the complements
  let e₀ : ↥(D₀.upperBody \ range (E.knot 0)) → ↥(D.upperBody \ range (K 0)) := fun y =>
    ⟨E.toBase y, (hEu _).1 y.2.1, fun h => y.2.2 ((E.toBase_mem_core_iff _).1 h)⟩
  have he₀ : Continuous e₀ := Continuous.subtype_mk (continuous_iff_continuousAt.2
    fun y : ↥(D₀.upperBody \ range (E.knot 0)) => ContinuousAt.comp (g := E.toBase)
      (E.contMDiffAt_toBase y y.2.2).continuousAt continuous_subtype_val.continuousAt) _
  have hsymm : ∀ x : ↥(D.upperBody \ range (K 0)),
      E.toBase.symm x ∈ D₀.upperBody \ range (E.knot 0) := fun x => by
    rw [mem_sdiff, hEu, ← E.toBase_mem_core_iff, E.toBase.apply_symm_apply]
    exact x.2
  let f : ↥(D.upperBody \ range (K 0)) → D₀.upperBody := fun x => ⟨E.toBase.symm x, (hsymm x).1⟩
  have hf : Continuous f := Continuous.subtype_mk (continuous_iff_continuousAt.2 fun x =>
    ContinuousAt.comp (g := E.toBase.symm) (DualTube.contMDiffAt_symm_of_isLocalDiffeomorphAt
      (E.isLocalDiffeomorphAt_toBase (hsymm x).2)).continuousAt
        continuous_subtype_val.continuousAt) _
  obtain ⟨φ, hφ, hφψ⟩ := exists_extension_of_meridian E.tube hET
    (isLocalCocycle_comap hψ he₀) (p := (0, .ofCircle 1)) (by
      rw [← hψ.holonomy_map he₀, ← hpar (0, .ofCircle 1)]
      refine holonomy_congr hψ fun t => Subtype.ext ?_
      have hz : (⟨0, 2 * π * t⟩ : ℂ) = (2 * π * t : ℝ) * Complex.I := by
        apply Complex.ext <;> simp
      have h := E.toBase_dualPolarMap (0, ⟨0, 2 * π * t⟩)
      simp only [Knot.Tube.dualPolarMap, Knot.Tube.dualTurn_apply] at h
      change E.toBase (E.tube 0 (0, Circle.exp (2 * π * t) * (1 : Circle))) =
        T 0 (0 + 2 * π * t, (1 : Circle))
      rw [Circle.coe_exp, Circle.coe_one, mul_one, ← hz, h]
      simp [show (⟨0, 0⟩ : ℂ) = 0 from rfl])
  have hfψ : ∀ x z, φ (f x) (f z) = ψ x z := fun x z =>
    (hφψ ⟨_, hsymm x⟩ ⟨_, hsymm z⟩).trans (by simp [e₀])
  have key : ∀ {x} (l : Path x x), hφ.holonomy (f x) (Path.Homotopic.Quotient.mk (l.map hf)) =
      hψ.holonomy x (Path.Homotopic.Quotient.mk l) := fun {x} l => by
    have h := hφ.holonomy_map'_of_gauge hψ (f := f) (u := 1) (c := l) hf.continuousOn fun t =>
      Filter.Eventually.of_forall fun z => by simpa using hfψ _ _
    rwa [Pi.one_apply, inv_one, one_mul, mul_one] at h
  have hcs := D₀.isDiagram.complexStructure
  have hi₀ : ∀ x, (f (i x) : X₀.carrier) = D₀.inclusion x := fun x => by
    rw [Equiv.symm_apply_eq, hE, hi]
  refine ⟨?_, fun H hH l => ?_⟩ <;> rw [← key]
  · -- the framing circle bounds a disc
    obtain ⟨r, hr⟩ := hs.range_snd
    obtain ⟨F, hF, hFU, -, hFu⟩ := D₀.isDiagram.isPointed.upper_bounds (r 0)
    choose τ hτ using fun u => (hr 0).subset (mem_range_self u)
    have hτc : Continuous τ := by
      rw [(D₀.isDiagram.isPointed.upper_isEmbedding (r 0)).continuous_iff]
      have : (D₀.inclusion ∘ D₀.upper (r 0)) ∘ τ = D₀.inclusion ∘ g 0 := by
        funext u
        simp [hτ]
      rw [this]
      exact hcs.isEmbedding.continuous.comp (g 0).continuous
    have := (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    have hm : ∀ u, (τ u : ℂ) ∈ closedBall (0 : ℂ) 1 := fun u => by
      rw [mem_closedBall_zero_iff, Circle.norm_coe]
    let l : Path (⟨τ 1, hm 1⟩ : closedBall (0 : ℂ) 1) ⟨τ 1, hm 1⟩ :=
      ⟨⟨fun t => ⟨τ (Circle.exp (2 * π * t)), hm _⟩, by fun_prop⟩, by simp, by simp⟩
    refine holonomy_eq_one_of_factor hφ (F := fun z => ⟨F z, hFU (mem_range_self z)⟩)
      (hF.continuous.subtype_mk _) _ l fun t => Subtype.ext ?_
    change (f (i (g 0 (Circle.exp (2 * π * t)))) : X₀.carrier) = F (l t)
    rw [hi₀, hFu (l t) _ rfl, comp_apply, hτ]
  · -- the loops of the body come from its boundary surface
    have hmem : ∀ x, D₀.inclusion x ∈ D₀.lowerBody ∩ D₀.upperBody := fun x =>
      hcs.range_eq ▸ mem_range_self x
    let a : D₀.Surface ≃ₜ ↥(D₀.lowerBody ∩ D₀.upperBody) :=
      hcs.isEmbedding.toHomeomorph.trans (.setCongr hcs.range_eq)
    have hfa : ∀ x, f (i x) = inclusion inter_subset_right (a x) := fun x => Subtype.ext (hi₀ x)
    obtain ⟨γ, hγ⟩ : ∃ γ : Path (a (g 0 1)) (a (g 0 1)), Path.Homotopic.Quotient.mk
        (γ.map (continuous_inclusion inter_subset_right)) = Path.Homotopic.Quotient.mk
          ((l.map hf).cast (hfa _).symm (hfa _).symm) := by
      obtain ⟨q, hq⟩ := FarTopology.SkeinFloer.Splitting.surjective_map_surface_snd
        D₀.isDiagram.isPointed.isHeegaardSplitting (a (g 0 1)) (Path.Homotopic.Quotient.mk
          ((l.map hf).cast (hfa _).symm (hfa _).symm))
      obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
      exact ⟨γ, hq⟩
    let γ' : Path (g 0 1) (g 0 1) := (γ.map a.symm.continuous).cast
      (a.symm_apply_apply _).symm (a.symm_apply_apply _).symm
    have h1 := holonomy_congr hφ (c := l.map hf) (d := (l.map hf).cast (hfa _).symm (hfa _).symm)
      fun _ => rfl
    have h2 := holonomy_congr hφ (c := γ.map (continuous_inclusion inter_subset_right))
      (d := (γ'.map i.continuous).map hf) fun t => by
        change _ = f (i (a.symm (γ t)))
        rw [hfa, a.apply_symm_apply]
        rfl
    rw [h1, ← hγ, h2, key]
    exact hH γ'

/-- The common surface lies in the manifold of the knot as an embedded surface. -/
theorem isEmbedding_surfaceMap : IsEmbedding (surfaceMap σ) :=
  D.isDiagram.complexStructure.isEmbedding.comp σ.surface.isEmbedding

/-- The common surface is the intersection of the two bodies. -/
theorem range_surfaceMap : range (surfaceMap σ) = D.lowerBody ∩ D.upperBody := by
  rw [← D.isDiagram.complexStructure.range_eq]
  exact σ.surface.surjective.range_comp _

/-- The disc of the circle dual to the knot is pushed off the surface. -/
theorem IsCoreSystem.exists_pushed_disc (hs : IsCoreSystem σ b g) :
    ∃ F : closedBall (0 : ℂ) 1 → X.carrier, IsEmbedding F ∧ range F ⊆ D.upperBody ∧
      (∀ z, F z ∈ D.lowerBody ↔ ‖(z : ℂ)‖ = 1) ∧
      (∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = surfaceMap σ (b 0 u)) ∧
      ∀ z, F z ∈ range (K 0) ↔ (z : ℂ) = 0 := by
  obtain ⟨F, hF, hFU, hFK, hFb⟩ := hs.exists_disc
  obtain ⟨e, he⟩ := D.isDiagram.isPointed.isHeegaardSplitting.exists_homeomorph_snd
  have hrim : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      ∃ u : Circle, (z : ℂ) = u ∧ F z = surfaceMap σ (b 0 u) := fun z hz =>
    ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl, hFb _ _ rfl⟩
  have hKS : Disjoint (range (K 0)) D.lowerBody := by
    refine disjoint_left.2 ?_
    rintro _ ⟨t, rfl⟩ hx
    exact (σ.tube_subset (mem_iUnion.2 ⟨0, (t, 0), ⟨mem_univ _, by simp⟩, T.core 0 t⟩)).2 hx
  obtain ⟨F', h1, h2, h3, h4, h5⟩ := DualCore.exists_pushed_disc e he
    (K.isCompact_range_component 0).isClosed hKS hF hFU fun z hz => by
      obtain ⟨u, -, hu⟩ := hrim z hz
      exact hu ▸ (range_surfaceMap.subset (mem_range_self _)).1
  refine ⟨F', h1, h2, h3, fun z u hzu => ?_, fun z => (h5 z).trans (hFK z)⟩
  rw [h4 z (hzu ▸ Circle.norm_coe u), hFb z u hzu]

/-- The dual map of the circle dual to the knot extends over the upper body and has a logarithm off
the disc. -/
theorem IsCoreSystem.exists_log (hs : IsCoreSystem σ b g) {F : closedBall (0 : ℂ) 1 → X.carrier}
    (hF : IsEmbedding F) (hFU : range F ⊆ D.upperBody)
    (hFb : ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = surfaceMap σ (b 0 u)) :
    ∃ V : C(D.upperBody, Circle),
      (∀ f : C(Circle, D.upperBody), (∀ t, (f t : X.carrier) = surfaceMap σ (g 0 t)) →
        (Circle.degree (V.comp f)).natAbs = 1) ∧
      ∃ L : D.upperBody → ℝ, ContinuousOn L {y | (y : X.carrier) ∉ range F} ∧
        ∀ y : D.upperBody, (y : X.carrier) ∉ range F → Circle.exp (L y) = V y := by
  have hι := D.isDiagram.complexStructure.isEmbedding
  obtain ⟨u, hu, hug⟩ := exists_dualMap (hs.smooth 0).1
  obtain ⟨r, hr⟩ := hs.range_fst
  -- the dual map extends over the upper body
  obtain ⟨V, hV⟩ := DualCore.exists_extension D (u.comp σ.surface.symm)
    (b := fun k => ⟨D.upper k, hι.continuous_iff.2
      (D.isDiagram.upper_isSmoothEmbedding k).contMDiff.continuous⟩) (fun _ => rfl) fun k => by
    have hk : ∀ t, ∃ s, σ.surface (b (r.symm k) s) = D.upper k t := fun t => by
      obtain ⟨s, hs⟩ := (hr (r.symm k)).symm.subset ⟨t, by rw [r.apply_symm_apply]⟩
      exact ⟨s, hι.injective hs⟩
    by_cases h0 : r.symm k = 0
    · convert Circle.degree_const (-1) using 2
      ext1 t
      obtain ⟨s, hs⟩ := hk t
      simp [← hs, h0, (hu _).2 (mem_range_self s)]
    · refine degree_eq_zero_of_neg_one (.inl fun t ht => ?_)
      obtain ⟨s, hs'⟩ := hk t
      refine disjoint_left.1 (hs.disjoint _ _ h0).1 (mem_range_self s) ((hu _).1 ?_)
      simpa [← hs'] using ht
  have hV' : ∀ (y : D.upperBody) x, (y : X.carrier) = surfaceMap σ x → V y = u x := fun y x hy => by
    simpa using hV (σ.surface x) y hy
  refine ⟨V, fun f hf => ?_, ?_⟩
  · convert hug (g 0) (hs.smooth 0).2 hs.apply_eq_iff hs.crossing using 3
    ext1 t
    exact hV' _ _ (hf t)
  -- it has a logarithm on the surface off the disc, so one off the disc
  obtain ⟨e, he⟩ := D.isDiagram.isPointed.isHeegaardSplitting.exists_homeomorph_snd
  have hP := Manifold3.isCompact_handlebody D.genus
  set F' : closedBall (0 : ℂ) 1 → ℂ × ℝ := fun z => e ⟨F z, hFU (mem_range_self z)⟩
  have hmem : ∀ y : D.upperBody, (e y : ℂ × ℝ) ∈ range F' ↔ (y : X.carrier) ∈ range F := fun y => by
    simp only [F', mem_range, Subtype.coe_inj, e.injective.eq_iff, Subtype.ext_iff]
  classical
  set θ : ℂ × ℝ → ℝ := fun p =>
    if hp : p ∈ Manifold3.handlebody D.genus then Complex.arg (V (e.symm ⟨p, hp⟩)) else 0
  have hfr : ∀ p : ↥(frontier (Manifold3.handlebody D.genus) \ range F'),
      (p : ℂ × ℝ) ∈ Manifold3.handlebody D.genus := fun p => hP.isClosed.frontier_subset p.2.1
  have hθ : ContinuousOn θ (frontier (Manifold3.handlebody D.genus) \ range F') := by
    rw [continuousOn_iff_continuous_domRestrict, show domRestrict _ θ =
      fun p : ↥(frontier (Manifold3.handlebody D.genus) \ range F') =>
        Complex.arg (V (e.symm ⟨p, hfr p⟩)) from funext fun p => dif_pos (hfr p)]
    have hc : Continuous fun p : ↥(frontier (Manifold3.handlebody D.genus) \ range F') =>
      V (e.symm ⟨p, hfr p⟩) := by fun_prop
    refine continuous_iff_continuousAt.2 fun p =>
      (continuousAt_arg_circle fun h1 => ?_).comp hc.continuousAt
    set y := e.symm ⟨p, hfr p⟩
    have hy : (e y : ℂ × ℝ) = p := by simp [y]
    obtain ⟨x, hx⟩ := range_surfaceMap.symm.subset ⟨(he y).2 (hy ▸ p.2.1), y.2⟩
    obtain ⟨t, rfl⟩ := (hu x).1 ((hV' y x hx.symm).symm.trans h1)
    exact p.2.2 (hy ▸ (hmem y).2
      ⟨⟨t, mem_closedBall_zero_iff.2 (Circle.norm_coe t).le⟩, (hFb _ t rfl).trans hx⟩)
  obtain ⟨L, hL, hLV⟩ := exists_log_off_disc hP (F := F')
    (IsEmbedding.subtypeVal.comp (e.isEmbedding.comp (hF.codRestrict _ _))) (V.comp e.symm) hθ
    fun x _ => by simp [θ, dif_pos x.2]
  refine ⟨fun y => L (e y), hL.comp (continuous_subtype_val.comp e.continuous).continuousOn
    fun y hy => ⟨(e y).2, fun h => hy ((hmem y).1 h)⟩, fun y hy => ?_⟩
  simpa using hLV (e y) fun h => hy ((hmem y).1 h)

/-- **The framing circle is joined to a parallel and its dual circle to a meridian.** -/
theorem IsCoreSystem.exists_isJoined (hs : IsCoreSystem σ b g) (hT : T.closedTube ⊆ D.upperBody)
    {i : C(D₀.Surface, ↥(D.upperBody \ range (K 0)))}
    (hi : ∀ x, (i x : X.carrier) = surfaceMap σ x) :
    (∃ d, IsJoined (i ∘ g 0) (fun t => (puncturedTube T hT).toFun (2 * π * t, .ofCircle 1)) d ∧
      IsJoined (i ∘ b 0)
        (fun t => (puncturedTube T hT).toFun (0, .ofCircle (Circle.exp (2 * π * t)))) d) ∧
    ∀ x, Surjective (FundamentalGroup.map i x) := by
  have hι := isEmbedding_surfaceMap (σ := σ)
  have hsp := D.isDiagram.isPointed.isHeegaardSplitting
  obtain ⟨F, hF, hFU, hFS, hFb, hFK⟩ := hs.exists_pushed_disc
  obtain ⟨V, hVg, L, hL, hLV⟩ := hs.exists_log hF hFU hFb
  obtain ⟨_, _, _, hX⟩ := good_complement T hsp.exists_homeomorph_snd.choose hT
  have hS : Surface.IsOfType D₀.Surface D.genus 0 0 := hsp.isOfType_inter.of_homeomorph
    (hι.toHomeomorph.trans (Homeomorph.setCongr range_surfaceMap)).symm
  have := hS.connectedSpace
  have : LocallyPathConnectedSpace D₀.Surface := ChartedSpace.locallyPathConnectedSpace ℂ _
  have : PathConnectedSpace D₀.Surface := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  -- the disc without its centre in the complement of the knot
  set f : PuncturedDisc → ↥(D.upperBody \ range (K 0)) := fun z =>
    ⟨F ⟨z, mem_closedBall_zero_iff.2 z.2.1⟩, hFU (mem_range_self _), fun hz => z.2.2 ((hFK _).1 hz)⟩
  obtain ⟨r, q, hf⟩ := exists_isCoreDisc T hT hF (f := f)
    (fun z z' h => congrArg F (Subtype.ext h.symm)) hFK
  have hfF : ∀ y : ↥(D.upperBody \ range (K 0)), (y : X.carrier) ∈ range F → y ∈ range f := by
    rintro y ⟨z, hz⟩
    exact ⟨⟨z, mem_closedBall_zero_iff.1 z.2, fun h0 => y.2.2 (hz ▸ (hFK z).2 h0)⟩, Subtype.ext hz⟩
  have hfu : ∀ u, i (b 0 u) = f (.ofCircle u) := fun u =>
    Subtype.ext ((hi _).trans (hFb _ u rfl).symm)
  have hfb : ∀ x, i x ∈ range f ↔ x ∈ range (b 0) := by
    refine fun x => ⟨?_, ?_⟩
    · rintro ⟨z, hz⟩
      have hz' : F ⟨z, _⟩ = surfaceMap σ x := (congrArg Subtype.val hz).trans (hi x)
      have h1 := (hFS _).1 (hz' ▸ (range_surfaceMap.subset (mem_range_self x)).1)
      exact ⟨⟨z, mem_sphere_zero_iff_norm.2 h1⟩, hι.injective ((hFb _ _ rfl).symm.trans hz')⟩
    · rintro ⟨u, rfl⟩
      exact ⟨_, (hfu u).symm⟩
  set v : C(↥(D.upperBody \ range (K 0)), D.upperBody) :=
    ⟨inclusion sdiff_subset, continuous_inclusion _⟩
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨Λ, hΛ⟩ := Bruschlinsky.isNull_of_contractibleSpace
    (V.comp ⟨fun z => ⟨F z, hFU (mem_range_self z)⟩, by fun_prop⟩)
  have hone : b 0 1 = g 0 1 := (hs.apply_eq_iff 1 1).2 ⟨rfl, rfl⟩
  obtain ⟨⟨s, hsr, hj⟩, hsurj⟩ := hf.exists_isJoined hX i (γ := g 0)
    (by
      rw [show i ⁻¹' range f = range (b 0) from Set.ext hfb]
      exact isPathConnected_range (b 0).continuous)
    (fun u => (hfb _).trans ⟨fun ⟨t, ht⟩ => ((hs.apply_eq_iff _ _).1 ht).2,
      fun hu => ⟨1, hu ▸ hone⟩⟩)
    (hone ▸ hfu 1) (hs.isFilled hT hi) (u := V.comp v) (L := L ∘ v)
    (Λ := fun z => Λ ⟨z, mem_closedBall_zero_iff.2 z.2.1⟩)
    (hL.comp v.continuous.continuousOn fun y hy h1 => hy (hfF y h1))
    (fun y hy => hLV (v y) fun h1 => hy (hfF y h1)) (by fun_prop) (fun z => (hΛ _).symm)
    (hVg ((v.comp i).comp (g 0)) fun t => hi _)
  refine ⟨?_, hsurj⟩
  obtain ⟨w, hw, hwb⟩ := exists_dualMap (hs.smooth 0).2
  obtain ⟨w', hw'⟩ := hs.exists_extension hi w fun k => degree_eq_zero_of_neg_one <| .inl
    fun t ht => disjoint_left.1 (hs.disjoint _ _ k.succ_ne_zero).2.2 (mem_range_self t)
      ((hw _).1 ht)
  exact hf.exists_isJoined_meridian (β := i.comp (b 0)) (v := w') hfu
    (by
      rw [← ContinuousMap.comp_assoc, hw']
      refine hwb _ (hs.smooth 0).1 (fun s t => eq_comm.trans ((hs.apply_eq_iff t s).trans and_comm))
        fun h0 => hs.crossing ?_
      rw [← neg_neg (crossingSign _ _ _ _), ← Reflection.crossingSign_swap, h0, neg_zero]) hsr hj

end FurtherProofs.ContactClass.DualCore.Placed

end
