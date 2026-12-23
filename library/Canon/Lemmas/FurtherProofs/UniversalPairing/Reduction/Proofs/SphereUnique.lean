/-
Two manifolds cut along equally many spheres and capped by the same manifold are homeomorphic.
-/
import Canon.Bridge.Proofs.KneserMilnor.TopSigns
import Canon.Lemmas.FurtherProofs.UniversalPairing.Reduction.Proofs.Necks

/-!
# Gluing back along spheres

Let `M` and `M'` be connected oriented three-manifolds, each cut along a family of disjoint spheres
and capped by the same manifold `Y`.  If the numbers of spheres are equal, then `M` and `M'` are
homeomorphic, by a map which preserves the orientation and is the identity on the boundary as a part
of `Y`.  Away from balls in the components of `Y` the map is given by the cappings.  Near the balls
both manifolds become trivial pieces when all but a tree of the spheres are removed, and these
pieces are homeomorphic so that their ends correspond.  The orientations show that the two sides of
a removed sphere are matched in the same way.

* `UniversalPairing.exists_homeomorph_of_isPuncturing`
-/

open Set Metric Filter Function Topology KneserMilnor TopManifold

noncomputable section

namespace UniversalPairing

universe u

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := ↥(sphere (0 : E3) 1)

/-- The three-sphere. -/
private abbrev S3 := ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

namespace SphereGluing

section Twist

variable {M M' : OrientedManifold.{u} 3} {c : S2 × ℝ → M.carrier} {c' : S2 × ℝ → M'.carrier}

private theorem mem_interior_of_polarChart {M : OrientedManifold.{u} 3} {κ : E3 → M.carrier}
    (hκ : IsOpenEmbedding (({0}ᶜ : Set E3).domRestrict κ)) {x : E3} (hx : x ≠ 0) :
    κ x ∈ manifoldInterior 3 M.carrier := by
  have hV : IsOpen (ULift.down ⁻¹' ({0}ᶜ : Set E3) : Set Space3.{u}) :=
    isOpen_compl_singleton.preimage continuous_uliftDown
  exact fun {_} => mem_manifoldInterior_iff.1 ((mem_manifoldInterior_iff_of_embedding hV
    (isOpenEmbedding_domRestrict_down hκ) (x := (⟨x⟩ : Space3.{u})) hx).2 fun {_} hb =>
      notMem_boundary_of_mem_source Homeomorph.ulift.toOpenPartialHomeomorph (mem_univ _) hb)

/-- Orientations decide whether a map of collars is antipodal on the spheres. -/
theorem eq_of_preservesOn_collar (hc : IsOpenEmbedding c) (hc' : IsOpenEmbedding c')
    {τ₁ τ₂ : OpenPartialHomeomorph M.carrier M'.carrier}
    (h₁ : M.orientation.PreservesOn M'.orientation τ₁ τ₁.source)
    (h₂ : M.orientation.PreservesOn M'.orientation τ₂ τ₂.source) {s₁ s₂ : S2 → S2}
    (hs₁ : s₁ = id ∨ s₁ = fun u => -u) (hs₂ : s₂ = id ∨ s₂ = fun u => -u) {I₁ I₂ : Set ℝ}
    (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂) (hn₁ : I₁.Nonempty) (hn₂ : I₂.Nonempty)
    (hτ₁ : ∀ u, ∀ t ∈ I₁, c (u, t) ∈ τ₁.source ∧ τ₁ (c (u, t)) = c' (s₁ u, t))
    (hτ₂ : ∀ u, ∀ t ∈ I₂, c (u, t) ∈ τ₂.source ∧ τ₂ (c (u, t)) = c' (s₂ u, t)) : s₁ = s₂ := by
  have hM := M.isTopologicalManifold
  have hM' := M'.isTopologicalManifold
  have := hM.t2Space
  have := hM'.t2Space
  have := regularSpace_of_manifold hM
  have := regularSpace_of_manifold hM'
  obtain ⟨κ, hκ, hκc⟩ := exists_polarChart hc
  obtain ⟨κ', hκ', hκc'⟩ := exists_polarChart hc'
  let V : Set Space3.{u} := ULift.down ⁻¹' ({0}ᶜ : Set E3)
  have hV : IsOpen V := isOpen_compl_singleton.preimage continuous_uliftDown
  have hfam := isFamilyOn_localClass M'.orientation hM'
  -- the family which all orientation-preserving maps carry along the first chart
  obtain ⟨ν, hν, hντ⟩ : ∃ ν : ClassFamily 3 M'.carrier,
      IsFamilyOn ν (manifoldInterior 3 M'.carrier) ∧
        ∀ τ : OpenPartialHomeomorph M.carrier M'.carrier,
          M.orientation.PreservesOn M'.orientation τ τ.source → ∀ x ∈ V, κ x.down ∈ τ.source →
            Carries stdClass ν (τ ∘ κ ∘ ULift.down) x := by
    have hτ : ∀ τ : OpenPartialHomeomorph M.carrier M'.carrier,
        M.orientation.PreservesOn M'.orientation τ τ.source → ∀ x ∈ V, κ x.down ∈ τ.source →
          Carries (localClass M.orientation) (localClass M'.orientation) τ (κ x.down) :=
      fun τ hτ x hx hxs => (preservesOn_iff hM hM' τ.open_source τ.isOpenEmbedding_restrict).1 hτ _
        hxs (mem_interior_of_polarChart hκ hx)
    rcases carries_or_carries_neg (isFamilyOn_stdClass_of_isOpen hV)
      (isFamilyOn_localClass M.orientation hM) (isPreconnected_compl_point 0)
      (isOpenEmbedding_domRestrict_down hκ) (fun x hx => mem_interior_of_polarChart hκ hx)
      with h | h
    · exact ⟨_, hfam, fun τ hτp x hx hxs => (h x hx).comp (hτ τ hτp x hx hxs)⟩
    · exact ⟨_, hfam.neg, fun τ hτp x hx hxs => (h x hx).comp (hτ τ hτp x hx hxs).neg⟩
  -- the sign of a map is that of the second chart
  have key : ∀ {τ : OpenPartialHomeomorph M.carrier M'.carrier},
      M.orientation.PreservesOn M'.orientation τ τ.source → ∀ {s : S2 → S2},
      (s = id ∨ s = fun u => -u) → ∀ {I : Set ℝ}, IsOpen I → I.Nonempty →
      (∀ u, ∀ t ∈ I, c (u, t) ∈ τ.source ∧ τ (c (u, t)) = c' (s u, t)) →
      (s = id ↔ ∀ x ∈ V, Carries stdClass ν (κ' ∘ ULift.down) x) := by
    intro τ hτ s hs I hI ⟨t₀, ht₀⟩ hτs
    obtain ⟨u₀⟩ : Nonempty S2 := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
    set x₀ : E3 := Real.exp t₀ • (u₀ : E3)
    have hx₀ : x₀ ≠ 0 := exp_smul_ne_zero u₀ t₀
    have hcar : Carries stdClass ν (τ ∘ κ ∘ ULift.down) (⟨x₀⟩ : Space3.{u}) :=
      hντ τ hτ ⟨x₀⟩ hx₀ (by rw [hκc]; exact (hτs u₀ t₀ ht₀).1)
    have hnear : ∀ᶠ y in 𝓝 x₀, ∃ (v : S2) (t : ℝ), t ∈ I ∧ y = Real.exp t • (v : E3) := by
      have h0 : ContinuousAt (fun y : E3 => Real.log ‖y‖) x₀ :=
        continuous_norm.continuousAt.log (norm_ne_zero_iff.2 hx₀)
      filter_upwards [h0.preimage_mem_nhds (hI.mem_nhds
        (by rwa [norm_exp_smul, Real.log_exp])), isOpen_compl_singleton.mem_nhds hx₀] with y hy hy0
      obtain ⟨v, hv⟩ := Schoenflies.exists_eq_exp_log_norm_smul hy0
      exact ⟨v, _, hy, hv⟩
    have hnear' := (continuous_uliftDown.tendsto (⟨x₀⟩ : Space3.{u})).eventually hnear
    have hint : ∀ x ∈ V, κ' x.down ∈ manifoldInterior 3 M'.carrier := fun x hx =>
      mem_interior_of_polarChart hκ' hx
    have hdich := carries_or_carries_neg (isFamilyOn_stdClass_of_isOpen hV) hν
      (isPreconnected_compl_point 0) (isOpenEmbedding_domRestrict_down hκ') hint
    rcases hs with rfl | rfl
    · refine iff_of_true rfl (hdich.resolve_right fun h => ?_)
      have hev : τ ∘ κ ∘ ULift.down =ᶠ[𝓝 (⟨x₀⟩ : Space3.{u})] κ' ∘ ULift.down := by
        filter_upwards [hnear'] with y ⟨v, t, ht, hy⟩
        simp only [comp_apply, hy, hκc, hκc', (hτs v t ht).2, id_eq]
      exact hν.ne_neg (hint ⟨x₀⟩ hx₀) ((hcar.congr hev).unique (h _ hx₀))
    · refine iff_of_false (fun h => ?_) fun h => ?_
      · exact ne_neg_of_mem_unit_sphere ℝ u₀ (congrFun h u₀).symm
      · have hev : τ ∘ κ ∘ ULift.down =ᶠ[𝓝 (⟨x₀⟩ : Space3.{u})]
            (κ' ∘ ULift.down) ∘ liftMap fun v => -v := by
          filter_upwards [hnear'] with y ⟨v, t, ht, hy⟩
          have : -(Real.exp t • (v : E3)) = Real.exp t • ((-v : S2) : E3) := by simp
          simp only [comp_apply, hy, hκc, liftMap, this, hκc', (hτs v t ht).2]
        have hneg := (carries_neg_id (⟨x₀⟩ : Space3.{u})).comp
          ((h (liftMap (fun v => -v) ⟨x₀⟩) (neg_ne_zero.2 hx₀)).neg)
        refine hν.ne_neg (x := (κ' ∘ ULift.down) (liftMap (fun v => -v) (⟨x₀⟩ : Space3.{u})))
          (hint _ (neg_ne_zero.2 hx₀)) ?_
        exact (hcar.congr hev).unique hneg
  have e₁ := key h₁ hs₁ hI₁ hn₁ hτ₁
  have e₂ := key h₂ hs₂ hI₂ hn₂ hτ₂
  rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
  · rfl
  · exact (e₂.2 (e₁.1 rfl)).symm
  · exact e₁.2 (e₂.1 rfl)
  · rfl

end Twist

section Match

variable {X X' Y : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]

/-- The middle parts of two collars are homeomorphic, also by a map which is antipodal on the
spheres. -/
theorem exists_collar_match {d : S2 × ℝ → X} {d' : S2 × ℝ → X'} (hd : IsOpenEmbedding d)
    (hd' : IsOpenEmbedding d') {s : S2 → S2} (hs : s = id ∨ s = fun u => -u) :
    ∃ γ : OpenPartialHomeomorph X X', γ.source = d '' univ ×ˢ Ioo (-1) 1 ∧
      γ.target = d' '' univ ×ˢ Ioo (-1) 1 ∧
      ∀ u, ∀ t ∈ Ioo (-1 : ℝ) 1, γ (d (u, t)) = d' (s u, t) := by
  obtain ⟨u₀⟩ : Nonempty S2 := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  obtain ⟨σ, hσ⟩ : ∃ σ : S2 ≃ₜ S2, ⇑σ = s := by
    rcases hs with rfl | rfl
    exacts [⟨.refl S2, rfl⟩, ⟨.neg S2, rfl⟩]
  let I : Set (S2 × ℝ) := univ ×ˢ Ioo (-1) 1
  have hI : IsOpen I := isOpen_univ.prod isOpen_Ioo
  let A := hd.toOpenPartialHomeomorph d
  let B := hd'.toOpenPartialHomeomorph d'
  let S := (σ.prodCongr (.refl ℝ)).toOpenPartialHomeomorph.restrOpen I hI
  have hSs : S.source = I := by simp [S]
  have hSt : S.target = I := by
    rw [← S.image_source_eq_target, hSs]
    ext ⟨u, t⟩
    constructor
    · rintro ⟨⟨v, t'⟩, h, hv⟩
      obtain ⟨-, rfl⟩ := Prod.ext_iff.1 hv
      exact ⟨trivial, h.2⟩
    · exact fun h => ⟨(σ.symm u, t), ⟨trivial, h.2⟩, Prod.ext (σ.apply_symm_apply u) rfl⟩
  have hA : ∀ q, A.symm (d q) = q := fun q => hd.toOpenPartialHomeomorph_left_inv d
  have hB : ∀ q, B.symm (d' q) = q := fun q => hd'.toOpenPartialHomeomorph_left_inv d'
  refine ⟨(A.symm.trans S).trans B, ?_, ?_, fun u t ht => ?_⟩
  · ext x
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, hSs, A, B,
      IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ, inter_univ,
      IsOpenEmbedding.toOpenPartialHomeomorph_target]
    constructor
    · rintro ⟨⟨q, rfl⟩, hq⟩
      exact ⟨q, hA q ▸ hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, rfl⟩, show A.symm (d q) ∈ I by rwa [hA]⟩
  · ext y
    simp only [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target, hSt, A, B,
      IsOpenEmbedding.toOpenPartialHomeomorph_source, preimage_univ, inter_univ,
      IsOpenEmbedding.toOpenPartialHomeomorph_target]
    constructor
    · rintro ⟨⟨q, rfl⟩, hq⟩
      exact ⟨q, hB q ▸ hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, rfl⟩, show B.symm (d' q) ∈ I by rwa [hB]⟩
  · show d' (σ (A.symm (d (u, t))).1, (A.symm (d (u, t))).2) = d' (s u, t)
    rw [hA, hσ]

end Match

section Assembly

variable {X X' Y : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
  {η : OpenPartialHomeomorph X Y} {η' : OpenPartialHomeomorph X' Y}
  {D : ConnectedComponents Y → E3 → Y} {r : S2 × ℝ → E3}

theorem far_subset_target (h : IsCentral D η.targetᶜ) (hr : IsShell r) : far D r ⊆ η.target := by
  intro y hy
  by_contra hn
  obtain ⟨v, z, hz, rfl⟩ := mem_iUnion.1 (h.subset hn)
  refine hy (h.apply_mem_iff.2 ⟨closedBall_subset_closedBall (by norm_num) hz, ?_⟩)
  rintro ⟨q, -, rfl⟩
  linarith [hr.lt_norm q, mem_closedBall_zero_iff.1 hz]

/-- Over the outside of the balls the two spaces are the same. -/
theorem exists_far_match (h : IsCentral D η.targetᶜ) (h' : IsCentral D η'.targetᶜ) (hr : IsShell r)
    (hfar : IsOpen (far D r)) :
    ∃ α : OpenPartialHomeomorph X X', α.source = η.source ∩ η ⁻¹' far D r ∧
      α.target = η'.source ∩ η' ⁻¹' far D r ∧ ∀ x, α x = η'.symm (η x) := by
  refine ⟨(η.trans (.ofSet (far D r) hfar)).trans η'.symm, ?_, ?_, fun x => rfl⟩
  · ext x
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.ofSet_source,
      OpenPartialHomeomorph.symm_source, mem_inter_iff, mem_preimage]
    exact and_iff_left_of_imp fun hx => far_subset_target h' hr hx.2
  · ext x
    simp only [OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.ofSet_target,
      OpenPartialHomeomorph.symm_target, mem_inter_iff, mem_preimage,
      OpenPartialHomeomorph.ofSet_symm, OpenPartialHomeomorph.symm_symm]
    exact and_congr_right fun _ => and_iff_left_of_imp fun hx => far_subset_target h hr hx

theorem near_inter_far (h : IsCentral D η.targetᶜ) (hr : IsShell r) :
    Disjoint (near η D (3 / 4)) (η.source ∩ η ⁻¹' far D r) := by
  refine disjoint_left.2 fun x hx hxf => ?_
  obtain ⟨v, u, t, -, rfl⟩ := exists_neck_eq h hr hxf.1 hxf.2
    (near_mono (by norm_num) hx)
  exact neck_notMem_near h hr v _ hx

variable {ι : Type*} {d : ι → S2 × ℝ → X}

theorem mem_far_or_near (hr : IsShell r) (d : ι → S2 × ℝ → X) (x : X) :
    x ∈ η.source ∩ η ⁻¹' far D r ∨ x ∈ near η D 1 \ (⋃ l, range fun u => d l (u, 0)) ∨
      ∃ l, x ∈ d l '' univ ×ˢ Ioo (-1) 1 := by
  by_cases hx : x ∈ η.source ∩ η ⁻¹' far D r
  · exact .inl hx
  by_cases hxd : x ∈ ⋃ l, range fun u => d l (u, 0)
  · obtain ⟨l, u, rfl⟩ := mem_iUnion.1 hxd
    exact .inr (.inr ⟨l, (u, 0), ⟨trivial, by norm_num⟩, rfl⟩)
  · exact .inr (.inl ⟨mem_near_of_notMem_far hr fun hxs hxf => hx ⟨hxs, hxf⟩, hxd⟩)

theorem neck_mem_near_sdiff (h : IsCentral D η.targetᶜ) (hr : IsShell r)
    (hdn : ∀ l, range (d l) ⊆ near η D (3 / 4)) (v : ConnectedComponents Y) (u : S2) {t : ℝ}
    (ht : 0 < t) : neck η D r v (u, t) ∈ near η D 1 \ ⋃ l, range fun u => d l (u, 0) := by
  refine ⟨fun _ => ?_, fun hn => ?_⟩
  · rw [apply_neck h hr, h.apply_mem_iff, mem_ball_zero_iff]
    exact (hr.norm_lt_one_iff u t).2 ht
  · obtain ⟨l, w, hw⟩ := mem_iUnion.1 hn
    exact neck_notMem_near h hr v _ (hdn l ⟨(w, 0), hw⟩)

theorem collar_mem_near_sdiff (hdn : ∀ l, range (d l) ⊆ near η D (3 / 4))
    (hd : ∀ l, IsOpenEmbedding (d l))
    (hdd : Pairwise fun l k => Disjoint (range (d l)) (range (d k))) (l : ι) (u : S2) {t : ℝ}
    (ht : t ≠ 0) : d l (u, t) ∈ near η D 1 \ ⋃ l, range fun u => d l (u, 0) := by
  refine ⟨near_mono (by norm_num) (hdn l ⟨_, rfl⟩), fun hn => ?_⟩
  obtain ⟨k, w, hw⟩ := mem_iUnion.1 hn
  obtain rfl | hne := eq_or_ne k l
  · exact ht (congrArg Prod.snd ((hd k).injective hw)).symm
  · exact disjoint_left.1 (hdd hne) ⟨_, hw⟩ ⟨_, rfl⟩

/-- Two spaces over the same one are homeomorphic if their parts near the balls are, so that the
necks correspond and the spheres which are removed have corresponding collars. -/
theorem exists_homeomorph_of_core (h : IsCentral D η.targetᶜ) (h' : IsCentral D η'.targetᶜ)
    (hr : IsShell r) (hfar : IsOpen (far D r)) {d' : ι → S2 × ℝ → X'}
    (hd : ∀ l, IsOpenEmbedding (d l)) (hd' : ∀ l, IsOpenEmbedding (d' l))
    (hdn : ∀ l, range (d l) ⊆ near η D (3 / 4)) (hdn' : ∀ l, range (d' l) ⊆ near η' D (3 / 4))
    (hdd : Pairwise fun l k => Disjoint (range (d l)) (range (d k)))
    (hdd' : Pairwise fun l k => Disjoint (range (d' l)) (range (d' k)))
    {β : OpenPartialHomeomorph X X'}
    (hβs : β.source = near η D 1 \ ⋃ l, range fun u => d l (u, 0))
    (hβt : β.target = near η' D 1 \ ⋃ l, range fun u => d' l (u, 0))
    (hβ : ∀ v u, ∀ t ∈ Ioo (0 : ℝ) 1, β (neck η D r v (u, t)) = neck η' D r v (u, t))
    {s : ι → S2 → S2} (hs : ∀ l, s l = id ∨ s l = fun u => -u)
    (hβd : ∀ l u, ∀ t ∈ Ioo (-1 : ℝ) 1, t ≠ 0 → β (d l (u, t)) = d' l (s l u, t)) :
    ∃ Φ : X ≃ₜ X', ∀ x ∈ η.source, η x ∈ far D r → Φ x = η'.symm (η x) := by
  obtain ⟨α, hαs, hαt, hα⟩ := exists_far_match h h' hr hfar
  choose γ hγs hγt hγ using fun l => exists_collar_match (hd l) (hd' l) (hs l)
  have hss : ∀ l u, s l (s l u) = u := fun l u => by
    rcases hs l with h | h <;> simp [h]
  have hαβ : Agree α β := by
    refine ⟨?_, ?_⟩
    · rw [hαs, hβs]
      rintro x ⟨⟨hx, hxf⟩, hxn, -⟩
      obtain ⟨v, u, t, ht, rfl⟩ := exists_neck_eq h hr hx hxf hxn
      rw [hα, apply_neck h hr, hβ v u t ht, neck]
    · rw [hαs, hβs, hαt, hβt]
      rintro y ⟨⟨hy, hyf⟩, hyn, -⟩
      obtain ⟨v, u, t, ht, rfl⟩ := exists_neck_eq h' hr hy hyf hyn
      exact ⟨neck η D r v (u, t), ⟨⟨neck_mem_source h hr v _, neck_mem_far h hr v u
        ⟨neg_one_lt_zero.trans ht.1, ht.2⟩⟩, neck_mem_near_sdiff h hr hdn v u ht.1⟩, by
        rw [hα, apply_neck h hr, neck]⟩
  have hαγ : ∀ l, Agree α (γ l) := fun l => by
    refine .of_disjoint ?_ ?_
    · rw [hαs, hγs]
      exact (near_inter_far h hr).symm.mono_right ((image_subset_range _ _).trans (hdn l))
    · rw [hαt, hγt]
      exact (near_inter_far h' hr).symm.mono_right ((image_subset_range _ _).trans (hdn' l))
  have hβγ : ∀ l, Agree β (γ l) := fun l => by
    refine ⟨?_, ?_⟩
    · rw [hβs, hγs]
      rintro _ ⟨hx, ⟨u, t⟩, ⟨-, ht⟩, rfl⟩
      rw [hγ l u t ht, hβd l u t ht]
      rintro rfl
      exact hx.2 (mem_iUnion.2 ⟨l, u, rfl⟩)
    · rw [hβs, hγs, hβt, hγt]
      rintro _ ⟨hy, ⟨u, t⟩, ⟨-, ht⟩, rfl⟩
      have ht0 : t ≠ 0 := by
        rintro rfl
        exact hy.2 (mem_iUnion.2 ⟨l, u, rfl⟩)
      exact ⟨d l (s l u, t), ⟨collar_mem_near_sdiff hdn hd hdd l _ ht0, (s l u, t), ⟨trivial, ht⟩,
        rfl⟩, by rw [hβd l _ t ht ht0, hss]⟩
  have hγγ : ∀ l k, Agree (γ l) (γ k) := fun l k => by
    obtain rfl | hne := eq_or_ne l k
    · exact .refl _
    · refine .of_disjoint ?_ ?_
      · rw [hγs, hγs]
        exact (hdd hne).mono (image_subset_range _ _) (image_subset_range _ _)
      · rw [hγt, hγt]
        exact (hdd' hne).mono (image_subset_range _ _) (image_subset_range _ _)
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_of_agree (Sum.elim (fun b : Bool => bif b then α else β) γ)
    (fun x => by
      rcases mem_far_or_near (η := η) (D := D) hr d x with hx | hx | ⟨l, hx⟩
      · exact ⟨.inl true, hαs.superset hx⟩
      · exact ⟨.inl false, hβs.superset hx⟩
      · exact ⟨.inr l, (hγs l).superset hx⟩)
    (fun y => by
      rcases mem_far_or_near (η := η') (D := D) hr d' y with hy | hy | ⟨l, hy⟩
      · exact ⟨.inl true, hαt.superset hy⟩
      · exact ⟨.inl false, hβt.superset hy⟩
      · exact ⟨.inr l, (hγt l).superset hy⟩)
    (by
      rintro ((_ | _) | l) ((_ | _) | k)
      exacts [.refl _, hαβ.symm, hβγ k, hαβ, .refl _, hαγ k, (hβγ l).symm, (hαγ l).symm, hγγ l k])
  exact ⟨Φ, fun x hx hxf => (hΦ (.inl true) (hαs.superset ⟨hx, hxf⟩)).trans (hα x)⟩

end Assembly

section Main

/-- The space itself has no ends. -/
theorem hasEnds_univ (X : Type*) [TopologicalSpace X] [CompactSpace X] :
    HasEnds (univ : Set X) (Empty.elim : Empty → S2 × ℝ → X) where
  isOpen := isOpen_univ
  isOpenEmbedding j := j.elim
  mem j := j.elim
  notMem j := j.elim
  disjoint j := j.elim
  isCompact := by simpa using isCompact_univ

/-- When a compact space is cut along spheres, the ends are capped by interior points. -/
theorem compl_image_subset_interior {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space X] [CompactSpace Y] (hY : IsTopologicalManifold 3 Y)
    {F : Set (Set X)} (hF : IsSphereFamily F) {e : X → Y} (he : IsPuncturing (cut F) e) :
    (e '' cut F)ᶜ ⊆ manifoldInterior 3 Y := by
  obtain ⟨d, hd, hdS, -, hdd⟩ := exists_disjoint_collars hF isOpen_univ (subset_univ _)
  have : Finite F := hF.finite.to_subtype
  have h := (hasEnds_univ X).sdiff hd (fun _ => subset_univ _) (fun _ j => j.elim) hdd
  have hcut : univ \ ⋃ l, range (fun u => d l (u, 0)) = cut F := by
    rw [← compl_eq_univ_sdiff, cut, sUnion_eq_iUnion]
    exact congrArg _ (iUnion_congr hdS)
  rw [hcut] at h
  obtain ⟨i, hi, -, -, hie⟩ := h.exists_charts hY he
  rw [hie]
  rintro _ ⟨j, rfl⟩
  exact mem_manifoldInterior_of_chart (hi j) 0

/-- A trivial piece is preconnected. -/
theorem isPreconnected_of_isTrivialPiece {X : Type*} [TopologicalSpace X] {T : Set X}
    (hT : IsTrivialPiece T) : IsPreconnected T := by
  obtain ⟨f, hf⟩ := hT
  have : PreconnectedSpace S3 := Subtype.preconnectedSpace
    (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 1)
  refine hf.isPreconnected_of_image Subset.rfl ?_
  rw [← compl_compl (f '' T), compl_eq_univ_sdiff]
  exact isPreconnected_diff_finite .of_chartedSpace_euclideanSpace isOpen_univ isPreconnected_univ
    hf.2

end Main

end SphereGluing

open SphereGluing

variable {M M' Y : OrientedManifold.{u} 3}

/-- **Gluing back spheres.**  Two connected manifolds which are cut along equally many spheres and
capped by the same manifold are homeomorphic over it, as oriented manifolds with boundary. -/
theorem exists_homeomorph_of_isPuncturing [CompactSpace M.carrier] [CompactSpace M'.carrier]
    [CompactSpace Y.carrier] [ConnectedSpace M.carrier] [ConnectedSpace M'.carrier]
    {F : Set (Set M.carrier)} {F' : Set (Set M'.carrier)} (hF : IsSphereFamily F)
    (hF' : IsSphereFamily F') (hcard : F.ncard = F'.ncard) {e : M.carrier → Y.carrier}
    {e' : M'.carrier → Y.carrier} (he : IsPuncturing (cut F) e) (he' : IsPuncturing (cut F') e')
    (ho : M.orientation.PreservesOn Y.orientation e (cut F))
    (ho' : M'.orientation.PreservesOn Y.orientation e' (cut F')) :
    ∃ Φ : M.carrier ≃ₜ M'.carrier, M.orientation.PreservesOn M'.orientation Φ univ ∧
      ∀ x ∈ boundary 3 M.carrier, e' (Φ x) = e x := by
  obtain ⟨u₀⟩ : Nonempty S2 := (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype
  have hM := M.isTopologicalManifold
  have hM' := M'.isTopologicalManifold
  have hY := Y.isTopologicalManifold
  have := hM.t2Space
  have := hM'.t2Space
  have := hY.t2Space
  have := hY.locallyPathConnectedSpace
  have : Nonempty Y.carrier := .map e inferInstance
  obtain ⟨η, hηs, hηt, hη⟩ := exists_openPartialHomeomorph hF.isOpen_cut he
  obtain ⟨η', hηs', hηt', hη'⟩ := exists_openPartialHomeomorph hF'.isOpen_cut he'
  have hZ : η.targetᶜ.Finite := hηt ▸ he.2
  have hZ' : η'.targetᶜ.Finite := hηt' ▸ he'.2
  obtain ⟨D, hD⟩ := exists_isCentral hY (hZ.union hZ') (union_subset
    (hηt ▸ compl_image_subset_interior hY hF he) (hηt' ▸ compl_image_subset_interior hY hF' he'))
  have h : IsCentral D η.targetᶜ := hD.mono subset_union_left
  have h' : IsCentral D η'.targetᶜ := hD.mono subset_union_right
  obtain ⟨r, hr⟩ := exists_isShell
  have hfar := isOpen_far h hr
  -- the parts near the balls, cut to trivial pieces, and a homeomorphism between them
  obtain ⟨m, hm, d, hd, hdn, hdd, hT⟩ := exists_isTrivialPiece_near hY h hZ hF hηs
  obtain ⟨m', hm', d', hd', hdn', hdd', hT'⟩ := exists_isTrivialPiece_near hY h' hZ' hF' hηs'
  obtain rfl : m' = m := by omega
  have hE := (hasEnds_near h hr).sdiff hd (fun l => (hdn l).trans (near_mono (by norm_num)))
    (fun l v => disjoint_left.2 (by
      rintro _ hx ⟨q, -, rfl⟩
      exact neck_notMem_near h hr v q (hdn l hx))) hdd
  have hE' := (hasEnds_near h' hr).sdiff hd' (fun l => (hdn' l).trans (near_mono (by norm_num)))
    (fun l v => disjoint_left.2 (by
      rintro _ hx ⟨q, -, rfl⟩
      exact neck_notMem_near h' hr v q (hdn' l hx))) hdd'
  let v₀ : ConnectedComponents Y.carrier := (Classical.arbitrary Y.carrier : Y.carrier)
  obtain ⟨β, hβs, hβt, hβ⟩ := hE.exists_match hT hE' hT' (.inl v₀)
  choose s hs hβ using hβ
  have hs' : ∀ j, s j = id ∨ s j = fun u => -u := fun j => (hs j).imp_right And.right
  have hs₀ : s (.inl v₀) = id := (hs _).resolve_right fun h => h.1 rfl
  -- orientations
  obtain ⟨α, hαs, hαt, hα⟩ := exists_far_match h h' hr hfar
  have hαn : ∀ v u, ∀ t ∈ Ioo (0 : ℝ) 1, neck η D r v (u, t) ∈ α.source ∧
      α (neck η D r v (u, t)) = neck η' D r v (u, t) := fun v u t ht => by
    rw [hαs, hα, apply_neck h hr]
    exact ⟨⟨neck_mem_source h hr v _, neck_mem_far h hr v u ⟨neg_one_lt_zero.trans ht.1, ht.2⟩⟩,
      rfl⟩
  have hβn : ∀ v u, ∀ t ∈ Ioo (0 : ℝ) 1, neck η D r v (u, t) ∈ β.source ∧
      β (neck η D r v (u, t)) = neck η' D r v (s (.inl v) u, t) := fun v u t ht =>
    ⟨hβs.superset (hE.mem (.inl v) u t ht.1), hβ (.inl v) u t ⟨ht.1, ht.2.le⟩⟩
  have hαo : M.orientation.PreservesOn M'.orientation α α.source := by
    have h1 := preservesOn_leftInverse hF'.isOpen_cut he'.1 ho' (g := η'.symm) fun x hx => by
      rw [← hη', η'.left_inv (hηs'.superset hx)]
    rw [← hηt'] at h1
    refine preservesOn_congr (preservesOn_comp hY η'.open_target (preservesOn_mono hM ho
      hF.isOpen_cut α.open_source fun x hx => ?_) h1 fun x hx _ => ?_) fun x _ => ?_
    · exact hηs.subset (hαs.subset hx).1
    · exact hη x ▸ far_subset_target h' hr (hαs.subset hx).2
    · rw [hα, hη, comp_apply]
  have hβo : M.orientation.PreservesOn M'.orientation β β.source := by
    have hV : IsOpen (neck η D r v₀ '' univ ×ˢ Ioo 0 1) :=
      (isOpenEmbedding_neck h hr v₀).isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
    refine preservesOn_of_isPreconnected hM hM' β.open_source
      (hβs ▸ isPreconnected_of_isTrivialPiece hT) β.isOpenEmbedding_restrict hV
      ⟨_, (u₀, 1 / 2), ⟨trivial, by norm_num⟩, rfl⟩ ?_ (preservesOn_congr
        (preservesOn_mono hM hαo α.open_source hV ?_) ?_)
    · rintro _ ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩
      exact (hβn v₀ u t ht).1
    · rintro _ ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩
      exact (hαn v₀ u t ht).1
    · rintro _ ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩
      rw [(hαn v₀ u t ht).2, (hβn v₀ u t ht).2, hs₀, id]
  have hsv : ∀ v, s (.inl v) = id := fun v =>
    eq_of_preservesOn_collar (isOpenEmbedding_neck h hr v) (isOpenEmbedding_neck h' hr v) hβo hαo
      (hs' _) (.inl rfl) isOpen_Ioo isOpen_Ioo (nonempty_Ioo.2 one_pos) (nonempty_Ioo.2 one_pos)
      (hβn v) (hαn v)
  have hβd : ∀ l u, ∀ t ∈ Ioo (0 : ℝ) 1, d l (u, t) ∈ β.source ∧
      β (d l (u, t)) = d' l (s (.inr (l, true)) u, t) := fun l u t ht =>
    ⟨hβs.superset (hE.mem (.inr (l, true)) u t ht.1), hβ (.inr (l, true)) u t ⟨ht.1, ht.2.le⟩⟩
  have hβd' : ∀ l u, ∀ t ∈ Ioo (-1 : ℝ) 0, d l (u, t) ∈ β.source ∧
      β (d l (u, t)) = d' l (s (.inr (l, false)) u, t) := fun l u t ht => by
    have h1 := hE.mem (.inr (l, false)) u (-t) (neg_pos.2 ht.2)
    have h2 := hβ (.inr (l, false)) u (-t) ⟨neg_pos.2 ht.2, neg_le.1 ht.1.le⟩
    simp only [Sum.elim_inr, side, cond_false, neg_neg] at h1 h2
    exact ⟨hβs.superset h1, h2⟩
  have hsd : ∀ l, s (.inr (l, true)) = s (.inr (l, false)) := fun l =>
    eq_of_preservesOn_collar (hd l) (hd' l) hβo hβo (hs' _) (hs' _) isOpen_Ioo isOpen_Ioo
      (nonempty_Ioo.2 one_pos) (nonempty_Ioo.2 neg_one_lt_zero) (hβd l) (hβd' l)
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_of_core h h' hr hfar hd hd' hdn hdn' hdd hdd' hβs hβt
    (fun v u t ht => by rw [(hβn v u t ht).2, hsv, id]) (fun l => hs' (.inr (l, true)))
    fun l u t ht ht0 => by
      rcases ht0.lt_or_gt with h | h
      · rw [(hβd' l u t ⟨ht.1, h⟩).2, hsd]
      · exact (hβd l u t ⟨h, ht.2⟩).2
  refine ⟨Φ, preservesOn_of_isPreconnected hM hM' isOpen_univ isPreconnected_univ
    (Φ.isOpenEmbedding.comp isOpen_univ.isOpenEmbedding_subtypeVal) α.open_source
    ⟨_, (hαn v₀ u₀ (1 / 2) (by norm_num)).1⟩ (subset_univ _) (preservesOn_congr hαo fun x hx => ?_),
    fun x hx => ?_⟩
  · obtain ⟨h1, h2⟩ := hαs.subset hx
    rw [hΦ x h1 h2, hα]
  · have hxs : x ∈ η.source ∩ η ⁻¹' far D r := by
      by_contra hn
      have hxn : x ∈ near η D 1 := mem_near_of_notMem_far hr fun hxs hxf => hn ⟨hxs, hxf⟩
      by_cases hxs : x ∈ η.source
      · obtain ⟨v, z, -, hz⟩ := mem_iUnion.1 (hxn hxs)
        refine notMem_boundary_of_mem_source
          (η.trans ((h.isOpenEmbedding v).toOpenPartialHomeomorph (D v)).symm) ?_ hx
        simpa using ⟨hxs, z, hz⟩
      · obtain ⟨S, hS, hxS⟩ := not_not.1 (hηs ▸ hxs)
        obtain ⟨c, hc, rfl⟩ := hF.isBicollared S hS
        obtain ⟨w, rfl⟩ := hxS
        refine notMem_boundary_of_mem_source ((hc.toOpenPartialHomeomorph c).symm.trans
          (Schoenflies.isOpenEmbedding_exp_smul.toOpenPartialHomeomorph _)) ?_ hx
        simp
    rw [hΦ x hxs.1 hxs.2, ← hη', η'.right_inv (far_subset_target h' hr hxs.2), hη]

end UniversalPairing
