/-
Two destabilisations to one link come from a common stabilisation.
-/
import Canon.Lemmas.Checks.Virtual.VerticalCut
import Canon.Lemmas.FurtherNotions.StableSurfaceLink.Glue
import Canon.Lemmas.FurtherNotions.StableSurfaceLink.Lift
import Canon.Lemmas.FurtherNotions.StableSurfaceLink.MovedDiscs
import Canon.Lemmas.Virtual.StablePairs

/-!
# Common stabilisations

Let destabilisations lead from two links in thickened surfaces to the same link.  Each of the two
surfaces is the surface of that link with a handle at two discs off the projection.  The discs are
moved apart, and the surface with both handles carries a link from which destabilisations lead to
the two links.

## Main results

* `isCutAlong_trans`: a cut followed by a diffeomorphism of the capped surface.
* `exists_surface_union`: the surface with both handles.
* `exists_common_stabilisation`: the common stabilisation.
-/

open scoped Manifold ContDiff Topology
open Set Function Virtual

noncomputable section

namespace FurtherNotions.StableSurfaceLink

/-- If a set off a connected closed cut meets every clopen set of the capped space, it meets every
clopen set of the space before the cut. -/
theorem nonempty_inter_of_cut {R S : Type*} [TopologicalSpace R] [CompactSpace R]
    [TopologicalSpace S] [T2Space S] (g : OpenPartialHomeomorph R S) {C : Set R}
    (hC : IsPreconnected C) (hs : g.source = Cᶜ) (ht : g.target ≠ univ) {A : Set R}
    (hA : A ⊆ g.source) (hS : ∀ U : Set S, IsClopen U → U.Nonempty → (g '' A ∩ U).Nonempty)
    {U : Set R} (hU : IsClopen U) (hne : U.Nonempty) : (A ∩ U).Nonempty := by
  have himg : ∀ V : Set R, IsClopen V → V ⊆ g.source → IsClopen (g '' V) := fun V hV hVs =>
    ⟨(hV.isClosed.isCompact.image_of_continuousOn (g.continuousOn.mono hVs)).isClosed,
      g.isOpen_image_of_subset_source hV.isOpen hVs⟩
  by_cases hCU : (C ∩ U).Nonempty
  · obtain ⟨c, hc, hcU⟩ := hCU
    have hCU : C ⊆ U := hC.subset_isClopen hU ⟨c, hc, hcU⟩
    have hUs : Uᶜ ⊆ g.source := hs ▸ compl_subset_compl.2 hCU
    obtain ⟨y, hy⟩ := (ne_univ_iff_exists_notMem _).1 ht
    obtain ⟨_, ⟨a, ha, rfl⟩, hn⟩ := hS (g '' Uᶜ)ᶜ (himg _ hU.compl hUs).compl
      ⟨y, fun ⟨x, hx, he⟩ => hy (he ▸ g.map_source (hUs hx))⟩
    exact ⟨a, ha, by_contra fun h => hn ⟨a, h, rfl⟩⟩
  · have hUs : U ⊆ g.source := hs ▸ fun x hx hc => hCU ⟨x, hc, hx⟩
    obtain ⟨_, ⟨a, ha, rfl⟩, u, hu, he⟩ := hS _ (himg _ hU hUs) (hne.image g)
    exact ⟨a, ha, g.injOn (hUs hu) (hA ha) he ▸ hu⟩

/-- A diffeomorphism of the capped surface followed by a cut has the images of the points of the
cut surface as its points. -/
theorem target_trans_diffeomorph {E F G H H' H'' M N N' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'} {K : ModelWithCorners ℝ G H''}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
    [TopologicalSpace N'] [ChartedSpace H'' N'] (g : PartialDiffeomorph I J M N ∞)
    (f : N ≃ₘ⟮J, K⟯ N') : (g.trans f.toPartialDiffeomorph).target = f '' g.target := by
  show univ ∩ f.symm ⁻¹' g.target = _
  rw [univ_inter, f.image_eq_preimage_symm]

/-- A cut followed by a diffeomorphism of the capped surface is a cut. -/
theorem isCutAlong_trans {P Q Q' : SurfaceLink} {c : Knot.Link P.model P.S 1}
    {g : PartialDiffeomorph P.model Q.model P.S Q.S ∞} (h : SurfaceLink.IsCutAlong P Q c g)
    (f : Q.S ≃ₘ⟮Q.model, Q'.model⟯ Q'.S) (hf : Q.orientation.Preserves Q'.orientation f) :
    SurfaceLink.IsCutAlong P Q' c (g.trans f.toPartialDiffeomorph) := by
  obtain ⟨hs, ⟨D₁, D₂, h₁, h₂, hd, ht⟩, ho⟩ := h
  have hfs : (g.trans f.toPartialDiffeomorph).source = g.source := by
    show g.source ∩ g ⁻¹' univ = _
    rw [preimage_univ, inter_univ]
  refine ⟨hfs.trans hs, ⟨f '' D₁, f '' D₂,
    isSmoothDisc_image f.toPartialDiffeomorph h₁ (subset_univ _),
    isSmoothDisc_image f.toPartialDiffeomorph h₂ (subset_univ _),
    disjoint_image_of_injective f.injective hd, ?_⟩, fun x hx => ?_⟩
  · rw [target_trans_diffeomorph, ht, image_compl_eq (f := f) f.bijective, image_union]
  · have hx' : x ∈ g.source := hfs ▸ hx
    exact (hf (g x)).comp (ho x hx') (f.mdifferentiable (by simp) _)
      (g.mdifferentiableAt (by simp) hx')

/-! ### The surface with both handles -/

open BordismB in
/-- The surfaces of two surgeries on a surface at disjoint places are parts of one surface. -/
theorem exists_surface_union {P₁ P₂ Q : SurfaceLink}
    {g₁ : PartialDiffeomorph P₁.model Q.model P₁.S Q.S ∞}
    {g₂ : PartialDiffeomorph P₂.model Q.model P₂.S Q.S ∞} (h : g₁.target ∪ g₂.target = univ)
    (h₁ : g₁.source ≠ univ) (h₂ : g₂.source ≠ univ)
    (ho₁ : ∀ x ∈ g₁.source, P₁.orientation.PreservesAt Q.orientation g₁ x)
    (ho₂ : ∀ x ∈ g₂.source, P₂.orientation.PreservesAt Q.orientation g₂ x) :
    ∃ (R : ClosedOrientedManifold 2) (a₁ : PartialDiffeomorph (𝓡 2) P₁.model R.carrier P₁.S ∞)
      (a₂ : PartialDiffeomorph (𝓡 2) P₂.model R.carrier P₂.S ∞),
      a₁.target = (g₁.symm '' g₂.targetᶜ)ᶜ ∧ a₂.target = (g₂.symm '' g₁.targetᶜ)ᶜ ∧
      a₁.source = (a₂.symm '' g₂.sourceᶜ)ᶜ ∧ a₂.source = (a₁.symm '' g₁.sourceᶜ)ᶜ ∧
      (∀ p ∈ a₁.source, p ∈ a₂.source → g₁ (a₁ p) = g₂ (a₂ p)) ∧
      (∀ p ∈ a₁.source, R.orientation.PreservesAt P₁.orientation a₁ p) ∧
      ∀ p ∈ a₂.source, R.orientation.PreservesAt P₂.orientation a₂ p := by
  obtain ⟨X₁, e₁, he₁⟩ :=
    Checks.VerticalCut.exists_closedOrientedManifold P₁.finrank_eq P₁.orientation
  obtain ⟨X₂, e₂, he₂⟩ :=
    Checks.VerticalCut.exists_closedOrientedManifold P₂.finrank_eq P₂.orientation
  let k₁ := e₁.symm.toPartialDiffeomorph.trans g₁
  let k₂ := e₂.symm.toPartialDiffeomorph.trans g₂
  have hs₁ : k₁.source = e₁.symm ⁻¹' g₁.source := univ_inter _
  have hs₂ : k₂.source = e₂.symm ⁻¹' g₂.source := univ_inter _
  have ht₁ : k₁.target = g₁.target := inter_univ _
  have ht₂ : k₂.target = g₂.target := inter_univ _
  have hne : ∀ {A B : Type} (f : A → B) (hf : Surjective f) (s : Set B), s ≠ univ →
      f ⁻¹' s ≠ univ := fun f hf s hs h => hs (eq_univ_of_forall fun b => by
        obtain ⟨a, rfl⟩ := hf b
        exact h.ge (mem_univ a))
  obtain ⟨R, _, _, _, oR, i₁, i₂, _, _, hi₁, hi₂, hj₁, hj₂, hk, hR₁, hR₂⟩ := exists_union k₁ k₂
    (by rw [ht₁, ht₂, h]) (hs₁ ▸ hne _ e₁.symm.surjective _ h₁)
    (hs₂ ▸ hne _ e₂.symm.surjective _ h₂) (o₁ := X₁.orientation) (o₂ := X₂.orientation)
    (o := Q.orientation)
    (fun x hx => (ho₁ _ (hs₁.le hx)).comp (he₁.diffeomorph_symm x)
      (g₁.mdifferentiableAt (by simp) (hs₁.le hx)) (e₁.symm.mdifferentiable (by simp) _))
    (fun x hx => (ho₂ _ (hs₂.le hx)).comp (he₂.diffeomorph_symm x)
      (g₂.mdifferentiableAt (by simp) (hs₂.le hx)) (e₂.symm.mdifferentiable (by simp) _))
  refine ⟨{ carrier := R, orientation := oR }, i₁.trans e₁.symm.toPartialDiffeomorph,
    i₂.trans e₂.symm.toPartialDiffeomorph, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show univ ∩ e₁ ⁻¹' i₁.target = _
    rw [univ_inter, hi₁, ht₂, preimage_compl,
      show k₁.symm '' g₂.targetᶜ = e₁ '' (g₁.symm '' g₂.targetᶜ) from image_comp e₁ g₁.symm _,
      preimage_image_eq (f := e₁) _ e₁.injective]
  · show univ ∩ e₂ ⁻¹' i₂.target = _
    rw [univ_inter, hi₂, ht₁, preimage_compl,
      show k₂.symm '' g₁.targetᶜ = e₂ '' (g₂.symm '' g₁.targetᶜ) from image_comp e₂ g₂.symm _,
      preimage_image_eq (f := e₂) _ e₂.injective]
  · show i₁.source ∩ i₁ ⁻¹' univ = _
    rw [preimage_univ, inter_univ, hj₁, hs₂, ← preimage_compl, ← e₂.image_eq_preimage_symm,
      ← image_comp]
    rfl
  · show i₂.source ∩ i₂ ⁻¹' univ = _
    rw [preimage_univ, inter_univ, hj₂, hs₁, ← preimage_compl, ← e₁.image_eq_preimage_symm,
      ← image_comp]
    rfl
  · exact fun p hp₁ hp₂ => hk p hp₁.1 hp₂.1
  · exact fun p hp => (he₁.diffeomorph_symm _).comp (hR₁ p hp.1)
      (e₁.symm.mdifferentiable (by simp) _) (i₁.mdifferentiableAt (by simp) hp.1)
  · exact fun p hp => (he₂.diffeomorph_symm _).comp (hR₂ p hp.1)
      (e₂.symm.mdifferentiable (by simp) _) (i₂.mdifferentiableAt (by simp) hp.1)

/-- In the surface of two surgeries at disjoint places, cutting along the curve of the one gives
back the surface of the other. -/
theorem isVerticalDestabilisation_of_parts {R P₁ P₂ Q : SurfaceLink}
    {a₁ : PartialDiffeomorph R.model P₁.model R.S P₁.S ∞}
    {a₂ : PartialDiffeomorph R.model P₂.model R.S P₂.S ∞} {c₂ : Knot.Link P₂.model P₂.S 1}
    {g₁ : PartialDiffeomorph P₁.model Q.model P₁.S Q.S ∞}
    {g₂ : PartialDiffeomorph P₂.model Q.model P₂.S Q.S ∞} (hcut : SurfaceLink.IsCutAlong P₂ Q c₂ g₂)
    (h : g₁.target ∪ g₂.target = univ) (ht₁ : a₁.target = (g₁.symm '' g₂.targetᶜ)ᶜ)
    (hc₂ : c₂.carrier ⊆ a₂.target) (hs : a₁.source = (a₂.symm '' g₂.sourceᶜ)ᶜ)
    (ho : ∀ p ∈ a₁.source, R.orientation.PreservesAt P₁.orientation a₁ p) (hn : R.n = P₁.n)
    (hl : ∀ i t, (R.link i t).1 ∈ a₁.source)
    (hlink : ∀ i t, P₁.link (Fin.cast hn i) t = (a₁ (R.link i t).1, (R.link i t).2)) :
    R.IsVerticalDestabilisation P₁ := by
  obtain ⟨hs₂, ⟨E₁, E₂, hE₁, hE₂, hE, htE⟩, -⟩ := hcut
  have hsub : E₁ ∪ E₂ ⊆ g₁.target := by
    rw [← compl_compl (E₁ ∪ E₂), ← htE]
    exact compl_subset_iff_union.2 (union_comm _ _ ▸ h)
  let c : Knot.Link R.model R.S 1 := linkImage c₂ a₂.symm
    (fun i t => ⟨a₂.symm, hc₂ (c₂.apply_mem_carrier i t), fun _ _ => rfl⟩)
    (a₂.symm.injOn.mono hc₂)
  have hc : c.carrier = a₂.symm '' c₂.carrier := by
    simp only [Knot.Link.carrier, image_iUnion, ← range_comp]
    rfl
  have hsc : a₁.source = c.carrierᶜ := by rw [hs, hc, hs₂, compl_compl]
  refine ⟨c, a₁, hn, ⟨hsc, ⟨g₁.symm '' E₁, g₁.symm '' E₂,
    isSmoothDisc_image g₁.symm hE₁ (subset_union_left.trans hsub),
    isSmoothDisc_image g₁.symm hE₂ (subset_union_right.trans hsub), ?_, ?_⟩, ho⟩,
    fun i t => hsc.le (hl i t), hlink⟩
  · rw [disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hz, he⟩
    exact disjoint_left.1 hE hy (g₁.symm.injOn (hsub (.inr hz)) (hsub (.inl hy)) he ▸ hz)
  · rw [ht₁, htE, compl_compl, image_union]

/-- The caps of a destabilisation miss the projection of the link. -/
theorem disjoint_caps {P Q : SurfaceLink} {c : Knot.Link P.model P.S 1}
    {g : PartialDiffeomorph P.model Q.model P.S Q.S ∞} (h : P.n = Q.n)
    (hcut : SurfaceLink.IsCutAlong P Q c g) (hmiss : ∀ i t, (P.link i t).1 ∉ c.carrier)
    (hlink : ∀ i t, Q.link (Fin.cast h i) t = (g (P.link i t).1, (P.link i t).2)) :
    Disjoint g.targetᶜ (Prod.fst '' Q.link.carrier) := by
  rw [disjoint_compl_left_iff_subset]
  rintro _ ⟨_, hp, rfl⟩
  obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hp
  have h1 := hlink (Fin.cast h.symm i) t
  rw [Fin.cast_cast, Fin.cast_eq_self] at h1
  rw [h1]
  exact g.map_source (hcut.1 ▸ hmiss _ t)

/-- **Common stabilisations.**  Two links from which a destabilisation leads to the same link are
destabilisations of one link. -/
theorem exists_common_stabilisation {P₁ P₂ Q : SurfaceLink} (h₁ : P₁.IsVerticalDestabilisation Q)
    (h₂ : P₂.IsVerticalDestabilisation Q) :
    ∃ R : SurfaceLink, R.IsVerticalDestabilisation P₁ ∧ R.IsVerticalDestabilisation P₂ := by
  obtain ⟨c₁, f₁, n₁, hcut₁, hm₁, hl₁⟩ := h₁
  obtain ⟨c₂, f₂, n₂, hcut₂, hm₂, hl₂⟩ := h₂
  obtain ⟨D₁, D₂, hD₁, hD₂, hD, htD⟩ := hcut₁.2.1
  obtain ⟨E₁, E₂, hE₁, hE₂, hE, htE⟩ := hcut₂.2.1
  -- the discs of the two surgeries are made disjoint
  have hK : IsClosed (Prod.fst '' Q.link.carrier) := ((isCompact_iUnion fun i =>
    (Q.link.periodic i).compact_of_continuous (by positivity)
      (Q.link.contMDiff i).continuous).image continuous_fst).isClosed
  obtain ⟨φ, ψ, hφo, hψo, hφ, hψ, hdisj⟩ := exists_separate Q.finrank_eq hD₁ hD₂ hD hE₁ hE₂ hE hK
    (by
      rw [← compl_compl (D₁ ∪ D₂), ← htD]
      exact disjoint_caps n₁ hcut₁ hm₁ hl₁)
    (by
      rw [← compl_compl (E₁ ∪ E₂), ← htE]
      exact disjoint_caps n₂ hcut₂ hm₂ hl₂)
  let g₁ := f₁.trans φ.toPartialDiffeomorph
  let g₂ := f₂.trans ψ.toPartialDiffeomorph
  have hg₁ : SurfaceLink.IsCutAlong P₁ Q c₁ g₁ := isCutAlong_trans hcut₁ φ (hφo _)
  have hg₂ : SurfaceLink.IsCutAlong P₂ Q c₂ g₂ := isCutAlong_trans hcut₂ ψ (hψo _)
  have hcov : g₁.target ∪ g₂.target = univ := by
    rw [target_trans_diffeomorph, target_trans_diffeomorph, htD, htE,
      image_compl_eq (f := φ) φ.bijective, image_compl_eq (f := ψ) ψ.bijective, ← compl_inter,
      hdisj.inter_eq, compl_empty]
  have hlink₁ : ∀ i t, Q.link (Fin.cast n₁ i) t = (g₁ (P₁.link i t).1, (P₁.link i t).2) :=
    fun i t => Prod.ext ((hφ _ ⟨_, Q.link.apply_mem_carrier _ t, rfl⟩).symm.trans
      (congrArg (fun p => φ p.1) (hl₁ i t))) (congrArg Prod.snd (hl₁ i t) :)
  have hlink₂ : ∀ i t, Q.link (Fin.cast n₂ i) t = (g₂ (P₂.link i t).1, (P₂.link i t).2) :=
    fun i t => Prod.ext ((hψ _ ⟨_, Q.link.apply_mem_carrier _ t, rfl⟩).symm.trans
      (congrArg (fun p => ψ p.1) (hl₂ i t))) (congrArg Prod.snd (hl₂ i t) :)
  have hlink : ∀ i t, g₁ (P₁.link i t).1 = g₂ (P₂.link (Fin.cast (n₁.trans n₂.symm) i) t).1 ∧
      (P₁.link i t).2 = (P₂.link (Fin.cast (n₁.trans n₂.symm) i) t).2 := fun i t =>
    Prod.ext_iff.1 ((hlink₁ i t).symm.trans (hlink₂ (Fin.cast (n₁.trans n₂.symm) i) t))
  have hP₁ : ∀ i t, (P₁.link i t).1 ∈ g₁.source := fun i t => hg₁.1 ▸ hm₁ i t
  have hP₂ : ∀ i t, (P₂.link i t).1 ∈ g₂.source := fun i t => hg₂.1 ▸ hm₂ i t
  have hne : ∀ {P : SurfaceLink} {c : Knot.Link P.model P.S 1}
      {g : PartialDiffeomorph P.model Q.model P.S Q.S ∞}, SurfaceLink.IsCutAlong P Q c g →
        g.source ≠ univ := fun hcut h => (hcut.1.symm.trans h).ge (mem_univ _)
          (Knot.Link.apply_mem_carrier _ 0 0)
  obtain ⟨R, a₁, a₂, ht₁, ht₂, hs₁, hs₂, hk, ho₁, ho₂⟩ := exists_surface_union hcov
    (hne hg₁) (hne hg₂) hg₁.2.2 hg₂.2.2
  have hcar : ∀ {P : SurfaceLink} {c : Knot.Link P.model P.S 1}
      {g : PartialDiffeomorph P.model Q.model P.S Q.S ∞}, SurfaceLink.IsCutAlong P Q c g →
        ∀ T ⊆ g.target, c.carrier ⊆ (g.symm '' T)ᶜ := by
    rintro P c g hcut T hT x hx ⟨y, hy, rfl⟩
    have h1 : g.symm y ∈ g.source := g.symm.map_source (hT hy)
    exact (hcut.1 ▸ h1) hx
  have hg : g₂.targetᶜ ⊆ g₁.target := compl_subset_iff_union.2 (union_comm _ _ ▸ hcov)
  have hc₂ : c₂.carrier ⊆ a₂.target := ht₂ ▸ hcar hg₂ _ (compl_subset_iff_union.2 hcov)
  have hc₁ : c₁.carrier ⊆ a₁.target := ht₁ ▸ hcar hg₁ _ hg
  have hsrc : ∀ i t, P₁.proj i t ∈ a₁.symm.source := fun i t => by
    show (P₁.link i t).1 ∈ a₁.target
    rw [ht₁]
    rintro ⟨y, hy, he⟩
    have h1 : g₁ (g₁.symm y) = y := g₁.right_inv (hg hy)
    rw [he, (hlink i t).1] at h1
    exact hy (h1 ▸ g₂.map_source (hP₂ _ t))
  have hs : a₁.source = (a₂.symm '' c₂.carrier)ᶜ := by rw [hs₁, hg₂.1, compl_compl]
  have ht : a₁.target ≠ univ := fun h => by
    obtain ⟨_, _, ⟨d, _, _, _, rfl⟩, _, _, ht⟩ := hg₂.2.1
    rw [ht₁, compl_univ_iff, image_eq_empty, ht, compl_compl] at h
    exact h.le (.inl ⟨0, by simp, rfl⟩)
  -- the link on the surface with both handles
  let R₀ : SurfaceLink := lift P₁ R.orientation a₁.symm hsrc fun U hU hne => by
    obtain ⟨_, ⟨i, t, rfl⟩, hp⟩ := nonempty_inter_of_cut a₁.toOpenPartialHomeomorph
      ((isPreconnected_carrier_of_one c₂).image _ (a₂.symm.contMDiffOn.continuousOn.mono hc₂))
      hs ht (A := {p | ∃ i t, a₁.symm (P₁.proj i t) = p})
      (by
        rintro _ ⟨i, t, rfl⟩
        exact a₁.symm.map_source (hsrc i t)) (fun V hV hne => by
          obtain ⟨i, t, hit⟩ := exists_proj_mem P₁ hV hne
          exact ⟨_, ⟨_, ⟨i, t, rfl⟩, a₁.right_inv (hsrc i t)⟩, hit⟩) hU hne
    exact ⟨i, t, hp⟩
  have hR₁ : ∀ i t, (R₀.link i t).1 ∈ a₁.source := fun i t => a₁.symm.map_source (hsrc i t)
  have ha₁ : ∀ i t, a₁ (R₀.link i t).1 = (P₁.link i t).1 := fun i t => a₁.right_inv (hsrc i t)
  have hR₂ : ∀ i t, (R₀.link i t).1 ∈ a₂.source := fun i t => by
    rw [hs₂]
    rintro ⟨y, hy, he⟩
    exact hy (a₁.symm.injOn (hc₁ (by rwa [hg₁.1, compl_compl] at hy)) (hsrc i t) he ▸ hP₁ i t)
  have ha₂ : ∀ i t, a₂ (R₀.link i t).1 ∈ g₂.source := fun i t => by
    by_contra hn
    exact (hs₁ ▸ hR₁ i t) ⟨_, hn, a₂.left_inv (hR₂ i t)⟩
  refine ⟨R₀, isVerticalDestabilisation_of_parts (R := R₀) hg₂ hcov ht₁ hc₂ hs₁ ho₁ rfl hR₁
    fun i t => Prod.ext (ha₁ i t).symm rfl, isVerticalDestabilisation_of_parts (R := R₀) hg₁
    (union_comm _ _ ▸ hcov) ht₂ hc₁ hs₂ ho₂ (n₁.trans n₂.symm) hR₂ fun i t =>
      Prod.ext (g₂.injOn (hP₂ _ t) (ha₂ i t) ?_) (hlink i t).2.symm⟩
  exact (hlink i t).1.symm.trans ((congrArg g₁ (ha₁ i t)).symm.trans (hk _ (hR₁ i t) (hR₂ i t)))

end FurtherNotions.StableSurfaceLink
