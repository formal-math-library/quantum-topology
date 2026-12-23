/-
The curve bundle of the regular differentials after joining two marks.
-/
import Canon.Lemmas.GromovWitten.Hodge.Bundle
import Canon.Lemmas.GromovWitten.Hodge.JoinForms
import Canon.Lemmas.GromovWitten.Hodge.MarkResidue

/-!
# The differentials of the glued curves as a bundle

The regular differentials of the curves in which the last two marks are joined form a curve bundle:
coordinates are the coefficients at the test points of the frame of the Hodge bundle and the residue
at the new node.

## Main definitions

* `GromovWitten.joinFrame`: the frame.
* `GromovWitten.joinBundle`: the bundle.

## Main results

* `GromovWitten.IsNearLimit.exists_tendsToForm`: every differential is a limit of differentials.
* `GromovWitten.tendsto_joinFrame`, `GromovWitten.tendsToForm_joinFrame`: convergence of coordinates
  is convergence of differentials.
-/

open Filter Set Topology Metric StableMappingClass.Moduli Module
open scoped Manifold ContDiff

noncomputable section

namespace RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {α : Type*} {Y : α → Type*}
  [∀ a, TopologicalSpace (Y a)] [∀ a, ChartedSpace ℂ (Y a)] {l : Filter α} {h : ∀ a, X → Y a}
  {B : Set X} {θ η : ∀ a, atlas ℂ (Y a) → ℂ → ℂ} {θ₀ η₀ : atlas ℂ X → ℂ → ℂ}

/-- Sums of converging differentials converge. -/
theorem TendsToForm.add (hθ : TendsToForm l h B θ θ₀) (hη : TendsToForm l h B η η₀) :
    TendsToForm l h B (fun a => θ a + η a) (θ₀ + η₀) := fun x hx z r φ hxz hz y hy => by
  simp only [map_add]
  exact (hθ x hx z r φ hxz hz y hy).add (hη x hx z r φ hxz hz y hy)

/-- Finitely many of the converging differentials do not matter. -/
theorem TendsToForm.congr' (hθ : TendsToForm l h B θ θ₀) (he : ∀ᶠ a in l, θ a = η a) :
    TendsToForm l h B η θ₀ := fun x hx z r φ hxz hz y hy =>
  (hθ x hx z r φ hxz hz y hy).congr' (he.mono fun a ha => by rw [ha])

/-- Multiples of converging differentials converge. -/
theorem TendsToForm.smul (hθ : TendsToForm l h B θ θ₀) {c : α → ℂ} {c₀ : ℂ}
    (hc : Tendsto c l (𝓝 c₀)) : TendsToForm l h B (fun a => c a • θ a) (c₀ • θ₀) :=
  fun x hx z r φ hxz hz y hy => by
    simp only [map_smul]
    exact hc.smul (hθ x hx z r φ hxz hz y hy)

end RiemannSurface

namespace GromovWitten

open RiemannSurface

variable {g n : ℕ}

/-- **Every regular differential is a limit** of regular differentials on converging curves. -/
theorem IsNearLimit.exists_tendsToForm {C : StableNodalCurve g n} {D : ℕ → StableNodalCurve g n}
    {h : ∀ k, C.carrier → (D k).carrier} (H : IsNearLimit C D h) (θ₀ : regularOneForms C.node) :
    ∃ θ : ∀ k, regularOneForms (D k).node, TendsToForm atTop h (range (specialPoint C))
      (fun k => (θ k : atlas ℂ (D k).carrier → ℂ → ℂ)) θ₀ := by
  classical
  have := C.compactSpace
  have HC := H.isCurveLimit
  obtain ⟨p, hp, hpU, hreg⟩ := exists_regularValues_bijective (node := C.node)
    HC.finite_special.isClosed.isOpen_compl fun w => by
      obtain ⟨v, hv, hvU⟩ := exists_mem_connectedComponent_notMem HC.finite_special w
      exact ⟨v, hvU, hv⟩
  obtain ⟨P⟩ := HC.nonempty_poleCoordinates hp fun j => (hpU j).1
  have hev : ∀ᶠ k in atTop, ∃ θ : regularOneForms (D k).node, ∀ j,
      coefficient (P.coord j k) (h k (p j)) (θ : atlas ℂ (D k).carrier → ℂ → ℂ) =
        coefficient (P.chart j) (p j) (θ₀ : atlas ℂ C.carrier → ℂ → ℂ) := by
    filter_upwards [eventually_regularValues_injective P HC isPoleFamily_comp hp hreg.1,
      P.eventually_pole HC isPoleFamily_comp] with k hk hpole
    have := (D k).compactSpace
    have hinj : Function.Injective (LinearMap.pi fun j => (coefficient (P.coord j k)
        (h k (p j))).comp (Submodule.subtype (regularOneForms (D k).node))) := fun θ η he =>
      eq_of_coefficient_eq hk (fun j => ⟨(hpole j).1, (hpole j).2.2.1⟩) (congrFun he)
    obtain ⟨θ, hθ⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [finrank_regularOneForms, Module.finrank_pi, Fintype.card_fin,
        finrank_regularOneForms])).1 hinj
        fun j => coefficient (P.chart j) (p j) (θ₀ : atlas ℂ C.carrier → ℂ → ℂ)
    exact ⟨θ, congrFun hθ⟩
  refine ⟨fun k => if hk : _ then (hk : ∃ θ : regularOneForms (D k).node, ∀ j,
      coefficient (P.coord j k) (h k (p j)) (θ : atlas ℂ (D k).carrier → ℂ → ℂ) =
        coefficient (P.chart j) (p j) (θ₀ : atlas ℂ C.carrier → ℂ → ℂ)).choose else 0,
    tendsToForm_of_tendsto P HC isPoleFamily_comp hp hreg.1 fun j =>
      tendsto_const_nhds.congr' ?_⟩
  filter_upwards [hev] with k hk
  rw [dif_pos hk]
  exact (hk.choose_spec j).symm

/-- Differentials that converge on curves do so on the glued curves. -/
theorem tendsToForm_joinForm {C : StableNodalCurve g (n + 2)}
    {D : ℕ → StableNodalCurve g (n + 2)} {h : ∀ k, C.carrier → (D k).carrier}
    (H : IsNearLimit C D h) {θ : ∀ k, regularOneForms (D k).node} {θ₀ : regularOneForms C.node}
    (hθ : TendsToForm atTop h (range (specialPoint C))
      (fun k => (θ k : atlas ℂ (D k).carrier → ℂ → ℂ)) θ₀) :
    TendsToForm atTop h (range (specialPoint (joinMarks C)))
      (fun k => (joinForm (D k) (θ k) : atlas ℂ (D k).carrier → ℂ → ℂ)) (joinForm C θ₀) := by
  intro x hx z r φ hxz hz y hy
  have hS := (finite_range (specialPoint (joinMarks C))).isClosed.isOpen_compl
  have hb : x ∉ branches (joinMarks C).node := fun hb => hx (by
    rw [range_specialPoint]
    exact Or.inl hb)
  rw [coefficient_joinForm θ₀ hz.mem_atlas hxz hb]
  refine (hθ x (by rwa [range_specialPoint_joinMarks] at hx) z r φ hxz hz y hy).congr' ?_
  -- a smaller disc off the special points
  obtain ⟨ρ, hρ, hρS⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((z.continuousAt_symm (z.map_source hxz)).preimage_mem_nhds (by
      rw [z.left_inv hxz]
      exact hS.mem_nhds hx))
  have hz₁ := hz.mono (lt_min hz.pos hρ) (min_le_left r ρ)
  have hK : IsCompact (z.symm '' closedBall (z x) (min r ρ)) :=
    (isCompact_closedBall _ _).image_of_continuousOn (z.continuousOn_symm.mono hz₁.subset_target)
  filter_upwards [hz₁.eventually_chart, H.joinMarks.isCurveLimit.eventually_injOn _ hK
      (disjoint_left.2 (by
        rintro _ ⟨v, hv, rfl⟩
        exact hρS (closedBall_subset_closedBall (min_le_right _ _) hv))),
    hy _ ((z.isOpen_image_symm_of_subset_target isOpen_ball
      (ball_subset_closedBall.trans hz₁.subset_target)).mem_nhds
        ⟨z x, mem_ball_self hz₁.pos, z.left_inv hxz⟩)] with k hchart hfr hyk
  obtain ⟨_, ⟨v, hv, rfl⟩, hvy⟩ := hyk
  refine (coefficient_joinForm (θ k) hchart.1 (hvy ▸ hchart.2.1 hv) ?_).symm
  have hmem : y k ∈ h k '' (z.symm '' closedBall (z x) (min r ρ)) :=
    ⟨_, mem_image_of_mem _ (ball_subset_closedBall hv), hvy⟩
  rintro (⟨j, hj⟩ | ⟨j, hj⟩)
  exacts [(hfr.2 j).1 (mem_of_eq_of_mem hj hmem), (hfr.2 j).2 (mem_of_eq_of_mem hj hmem)]

variable {C : StableNodalCurve g (n + 2)} {F : CoverDiscs C}
  {hN : ∃ f P r, F.Normalises f P r} {a : Fin F.paramDim → ℂ} {p : ℕ → Fin F.paramDim → ℂ}
  {h : ∀ k, (F.curveFamily hN a).carrier → (F.curveFamily hN (p k)).carrier}

variable (F hN a) in
/-- The coefficients at the test points of the frame of the Hodge bundle, and the residue. -/
def joinValues :
    regularOneForms (joinMarks (F.curveFamily hN a)).node →ₗ[ℂ] (Fin g ⊕ Unit → ℂ) :=
  LinearMap.pi (Sum.elim (fun i => (coefficient (coreCoordinate F hN a
    (chartAt ℂ (framePoint F hN i))) (familyPoint F hN a (framePoint F hN i))).comp
      (Submodule.subtype _)) fun _ => joinResidue (F.curveFamily hN a))

/-- The coordinates of a differential of the curve. -/
theorem joinValues_joinForm (θ : regularOneForms (F.curveFamily hN a).node) :
    joinValues F hN a (joinForm _ θ) = Sum.elim (frameValues F hN a θ) 0 := by
  funext i
  obtain i | i := i
  · refine coefficient_joinForm θ (coreCoordinate_mem F hN a (IsManifold.chart_mem_maximalAtlas _))
      (coreCoordinate_familyPoint hN a (framePoint_mem_core F hN i) (mem_chart_source ℂ _)).1
      fun hb => corePoint_notMem_special F hN a ((exists_framePoint F hN).choose_spec.2.1 i) ?_
    rw [← special_joinMarks]
    exact Or.inl hb
  · exact LinearMap.mem_ker.1 (ker_joinResidue.ge (LinearMap.mem_range_self _ θ))

/-- Over the domain of the frame of the Hodge bundle these are coordinates. -/
theorem joinValues_bijective (ha : a ∈ frameDomain F hN) :
    Function.Bijective (joinValues F hN a) := by
  have := (F.curveFamily hN a).compactSpace
  have hinj : Function.Injective (joinValues F hN a) :=
    (injective_iff_map_eq_zero _).2 fun θ hθ => by
      obtain ⟨η, rfl⟩ := ker_joinResidue.le (LinearMap.mem_ker.2 (congrFun hθ (.inr ())))
      rw [joinValues_joinForm] at hθ
      rw [(injective_iff_map_eq_zero _).1 (frameValues_bijective ha).1 η
        (funext fun i => congrFun hθ (.inl i)), map_zero]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [finrank_regularOneForms, Module.finrank_pi, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_unit])).1 hinj⟩

open scoped Classical in
variable (F hN a) in
/-- **The frame** of the differentials of the glued curves over a model family, any coordinates off
the domain of the frame of the Hodge bundle. -/
def joinFrame :
    regularOneForms (joinMarks (F.curveFamily hN a)).node ≃ₗ[ℂ] (Fin g ⊕ Unit → ℂ) :=
  if ha : a ∈ frameDomain F hN then .ofBijective (joinValues F hN a) (joinValues_bijective ha)
  else
    have := (F.curveFamily hN a).compactSpace
    .ofFinrankEq _ _ (by
      rw [finrank_regularOneForms, Module.finrank_pi, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_unit])

/-- Over the domain the frame gives the coefficients and the residue. -/
theorem joinFrame_apply (ha : a ∈ frameDomain F hN)
    (θ : regularOneForms (joinMarks (F.curveFamily hN a)).node) :
    joinFrame F hN a θ = joinValues F hN a θ := by
  rw [joinFrame, dif_pos ha]
  rfl

/-- **The coordinates of converging differentials converge.** -/
theorem tendsto_joinFrame (H : IsModelLimit F hN a p h) (ha : a ∈ frameDomain F hN)
    {θ : ∀ k, regularOneForms (joinMarks (F.curveFamily hN (p k))).node}
    {θ₀ : regularOneForms (joinMarks (F.curveFamily hN a)).node}
    (hθ : TendsToForm atTop h (range (specialPoint (joinMarks (F.curveFamily hN a))))
      (fun k => (θ k : atlas ℂ (F.curveFamily hN (p k)).carrier → ℂ → ℂ)) θ₀) :
    Tendsto (fun k => joinFrame F hN (p k) (θ k)) atTop (𝓝 (joinFrame F hN a θ₀)) := by
  have h1 : Tendsto (fun k => joinValues F hN (p k) (θ k)) atTop (𝓝 (joinValues F hN a θ₀)) := by
    obtain ⟨P, hchart, hcoord⟩ := H.exists_poleCoordinates
    refine tendsto_pi_nhds.2 fun i => ?_
    obtain i | i := i
    · have h1 := hθ _ (by
        rw [range_specialPoint_joinMarks]
        exact P.notMem_special i) _ _ _ (P.mem_source i) (P.isLimit i)
        (fun k => familyPoint F hN (p k) (framePoint F hN i)) (H.isPoleFamily i)
      rwa [hchart, hcoord] at h1
    · exact H.tendsto_residue ha.1 hθ _ (fun k => hasSimpleResidue_joinResidue (θ k))
        (hasSimpleResidue_joinResidue θ₀)
  rw [joinFrame_apply ha]
  refine h1.congr' ?_
  filter_upwards [H.tendsto.eventually (isOpen_frameDomain.mem_nhds ha)] with k hk
  exact (joinFrame_apply hk (θ k)).symm

/-- **Differentials with converging coordinates converge.** -/
theorem tendsToForm_joinFrame (H : IsModelLimit F hN a p h) (ha : a ∈ frameDomain F hN)
    {y : ℕ → Fin g ⊕ Unit → ℂ} {y₀ : Fin g ⊕ Unit → ℂ} (hy : Tendsto y atTop (𝓝 y₀)) :
    TendsToForm atTop h (range (specialPoint (joinMarks (F.curveFamily hN a))))
      (fun k => ((joinFrame F hN (p k)).symm (y k) :
        atlas ℂ (F.curveFamily hN (p k)).carrier → ℂ → ℂ))
      ((joinFrame F hN a).symm y₀ : atlas ℂ (F.curveFamily hN a).carrier → ℂ → ℂ) := by
  -- differentials that converge to one with residue `1`
  obtain ⟨η₀, hη₀⟩ := joinResidue_surjective (C := F.curveFamily hN a) 1
  obtain ⟨η, hη⟩ := H.isNearLimit.joinMarks.exists_tendsToForm η₀
  have h0 : joinResidue (F.curveFamily hN a) η₀ ≠ 0 := hη₀ ▸ one_ne_zero
  have hr := H.tendsto_residue ha.1 hη _ (fun k => hasSimpleResidue_joinResidue (η k))
    (hasSimpleResidue_joinResidue η₀)
  have ht := ((tendsto_pi_nhds.1 hy) (.inr ())).div hr h0
  -- the rest comes from differentials of the curves
  have hres : ∀ b ∈ frameDomain F hN, ∀ v, joinResidue (F.curveFamily hN b)
      ((joinFrame F hN b).symm v) = v (.inr ()) := fun b hb v =>
    congrFun ((joinFrame_apply hb _).symm.trans ((joinFrame F hN b).apply_symm_apply v)) (.inr ())
  have hex : ∀ b (η : regularOneForms (joinMarks (F.curveFamily hN b)).node) v, ∃ θ,
      b ∈ frameDomain F hN → joinResidue _ η ≠ 0 → joinForm (F.curveFamily hN b) θ =
        (joinFrame F hN b).symm v - (v (.inr ()) / joinResidue _ η) • η := fun b η v => by
    by_cases hb : b ∈ frameDomain F hN ∧ joinResidue _ η ≠ 0
    · obtain ⟨θ, hθ⟩ := ker_joinResidue.le (LinearMap.mem_ker.2
        (show joinResidue _ ((joinFrame F hN b).symm v - (v (.inr ()) / joinResidue _ η) • η) = 0 by
          rw [map_sub, map_smul, hres b hb.1, smul_eq_mul, div_mul_cancel₀ _ hb.2, sub_self]))
      exact ⟨θ, fun _ _ => hθ⟩
    · exact ⟨0, fun h1 h2 => (hb ⟨h1, h2⟩).elim⟩
  choose θ hθ using fun k => hex (p k) (η k) (y k)
  obtain ⟨θ₀, hθ₀⟩ := hex a η₀ y₀
  replace hθ₀ := hθ₀ ha h0
  have hev : ∀ᶠ k in atTop, p k ∈ frameDomain F hN ∧ joinForm (F.curveFamily hN (p k)) (θ k) =
      (joinFrame F hN (p k)).symm (y k) - (y k (.inr ()) / joinResidue _ (η k)) • η k := by
    filter_upwards [H.tendsto.eventually (isOpen_frameDomain.mem_nhds ha), hr.eventually_ne h0]
      with k h1 h2 using ⟨h1, hθ k h1 h2⟩
  have hval : ∀ b ∈ frameDomain F hN, ∀ θ η v (t : ℂ), joinForm (F.curveFamily hN b) θ =
      (joinFrame F hN b).symm v - t • η → hodgeFrame F hN b θ =
        fun i => v (.inl i) - t * joinFrame F hN b η (.inl i) := fun b hb θ η v t he => by
    have h1 := joinValues_joinForm θ
    rw [he, map_sub, map_smul, ← joinFrame_apply hb, ← joinFrame_apply hb,
      LinearEquiv.apply_symm_apply] at h1
    rw [hodgeFrame_apply hb]
    exact funext fun i => (congrFun h1 (.inl i)).symm
  have h1 : Tendsto (fun k => hodgeFrame F hN (p k) (θ k)) atTop (𝓝 (hodgeFrame F hN a θ₀)) := by
    rw [hval a ha _ _ _ _ hθ₀]
    refine Tendsto.congr' (hev.mono fun k hk => (hval _ hk.1 _ _ _ _ hk.2).symm) ?_
    exact tendsto_pi_nhds.2 fun i => ((tendsto_pi_nhds.1 hy) (.inl i)).sub
      (ht.mul ((tendsto_pi_nhds.1 (tendsto_joinFrame H ha hη)) (.inl i)))
  have h2 := tendsToForm_hodgeFrame H ha h1
  simp only [LinearEquiv.symm_apply_apply] at h2
  have h3 := (tendsToForm_joinForm H.isNearLimit h2).add (hη.smul ht)
  rw [← eq_sub_iff_add_eq.1 hθ₀]
  refine h3.congr' (hev.mono fun k hk => ?_)
  rw [← eq_sub_iff_add_eq.1 hk.2]
  rfl

/-- Converging isomorphisms of curves are such of the glued curves. -/
theorem TendsToIsoBy.joinMarks {C C' : StableNodalCurve g (n + 2)}
    {D D' : ℕ → StableNodalCurve g (n + 2)} {h : ∀ k, C.carrier → (D k).carrier}
    {h' : ∀ k, C'.carrier → (D' k).carrier} {e : ∀ k, (D k).carrier → (D' k).carrier}
    {γ : C.carrier → C'.carrier} (H : TendsToIsoBy h h' e γ) :
    TendsToIsoBy (C := joinMarks C) (C' := joinMarks C') (D := fun k => joinMarks (D k))
      (D' := fun k => joinMarks (D' k)) h h' e γ := fun x hx =>
  H x (by rwa [special_joinMarks] at hx)

variable {C' : StableNodalCurve g (n + 2)} {F' : CoverDiscs C'}
  {hN' : ∃ f P r, F'.Normalises f P r} {a' : Fin F'.paramDim → ℂ} {p' : ℕ → Fin F'.paramDim → ℂ}
  {h' : ∀ k, (F'.curveFamily hN' a').carrier → (F'.curveFamily hN' (p' k)).carrier}

/-- **Converging isomorphisms have converging matrices** in the frames. -/
theorem tendsto_joinFrame_joinMap (H : IsModelLimit F hN a p h)
    (H' : IsModelLimit F' hN' a' p' h') (ha : a ∈ frameDomain F hN) (ha' : a' ∈ frameDomain F' hN')
    {e : ∀ k, Biholomorph (F.curveFamily hN (p k)).carrier (F'.curveFamily hN' (p' k)).carrier}
    (he : ∀ k, IsNodalIso _ _ (e k)) {γ : Biholomorph
      (F.curveFamily hN a).carrier (F'.curveFamily hN' a').carrier} (hγ : IsNodalIso _ _ γ)
    (hl : TendsToIsoBy h h' (fun k => ⇑(e k).toEquiv) ⇑γ.toEquiv) (y : Fin g ⊕ Unit → ℂ) :
    Tendsto (fun k => joinFrame F' hN' (p' k) (joinMap (e k) (he k)
      ((joinFrame F hN (p k)).symm y))) atTop
        (𝓝 (joinFrame F' hN' a' (joinMap γ hγ ((joinFrame F hN a).symm y)))) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ψ, hψ, hnψ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨φ, hφ, hsymm⟩ := (H.comp hnψ).isNearLimit.exists_subseq_symm (H'.comp hnψ).isNearLimit
    (fun k => he _) hγ (hl.comp_strictMono hnψ)
  have hm : StrictMono fun k => ns (ψ (φ k)) := hnψ.comp hφ
  exact ⟨ψ ∘ φ, tendsto_joinFrame (H'.comp hm) ha' <|
    (H'.comp hm).isNearLimit.joinMarks.tendsToForm_regularMap (fun k => (he _).joinMarks)
      hγ.joinMarks (hl.comp_strictMono hm).joinMarks hsymm.joinMarks
        (tendsToForm_joinFrame (H.comp hm) ha tendsto_const_nhds)⟩

variable (g n) in
/-- **The regular differentials after joining the last two marks** as a curve bundle. -/
def joinBundle : CurveBundle g (n + 2) fun _ : Fin g ⊕ Unit => 1 where
  fibre C := regularOneForms (joinMarks C).node
  dilate _ t := t • LinearMap.id
  map e he := joinMap e he
  map_trans _ _ he he' v := regularMap_trans he.joinMarks he'.joinMarks v
  map_dilate _ _ _ _ := by simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul]
  domain F hN := frameDomain F hN
  isOpen_domain _ _ := isOpen_frameDomain
  zero_mem_domain _ _ := zero_mem_frameDomain
  frame F hN a := joinFrame F hN a
  frame_dilate F hN a t v i := by
    rw [pow_one, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
    rfl
  tendsto_frame F hN F' hN' a ha a' ha' p p' h h' H H' e he γ hγ hl y :=
    tendsto_joinFrame_joinMap H H' ha ha' he hγ hl y

end GromovWitten
