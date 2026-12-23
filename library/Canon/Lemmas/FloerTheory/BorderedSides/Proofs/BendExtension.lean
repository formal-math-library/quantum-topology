/-
Cocycles extend to the body of a bend when they extend to that of the side.
-/
import Canon.Lemmas.FloerTheory.BorderedSides.Exact
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.BendModelCocycles

/-!
# Extensions across a bend

In a chart of a bend a body `A` reads as the body above the flat level and a body `B` as the body
above the bent level, and off the chart they are equal.  If every cocycle of the surface in `A`
with potentials on some sets extends to `A`, then every cocycle of the surface in `B` with
potentials on the carried sets and on the negative oval extends to `B`: in the chart by the
retraction of the model, outside from `A`, glued along a half shell on which both are trivial.

## Main results

* `FloerTheory.BorderedSides.extendsKilled_bend`: the extension.
-/

open scoped Topology
open Set Filter Metric Function Canon Canon.BirthModel FloerAnalysis IsLocalCocycle

noncomputable section

namespace FloerTheory.BorderedSides

/-- What holds near a point of a subset holds near every point over it of a map. -/
theorem eventually_mem_of_subtype {S X : Type*} [TopologicalSpace S] [TopologicalSpace X]
    {M : Set X} {p : M} {P : M → Prop} (h : ∀ᶠ q in 𝓝 p, P q) {g : S → X} {s : S}
    (hg : ContinuousAt g s) (hgs : g s = p) : ∀ᶠ y in 𝓝 s, ∀ hy : g y ∈ M, P ⟨g y, hy⟩ := by
  rw [nhds_subtype_eq_comap, eventually_comap] at h
  exact (hg.eventually (hgs ▸ h)).mono fun y hy hyM => hy ⟨g y, hyM⟩ rfl

/-- A glued cocycle is trivial at a point where each piece is. -/
theorem eventually_eq_one_of_pieces {X G : Type*} [TopologicalSpace X] [Group G] {A B : Set X}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∪ B = univ) {α β γ : X → X → G}
    (hγA : ∀ x ∈ A, ∀ y ∈ A, γ x y = α x y)
    (hγB : ∀ x ∈ B, ∀ᶠ y in 𝓝[B] x, γ x y = β x y) {x : X}
    (hα : x ∈ A → ∀ᶠ y in 𝓝[A] x, α x y = 1) (hβ : x ∈ B → ∀ᶠ y in 𝓝[B] x, β x y = 1) :
    ∀ᶠ y in 𝓝 x, γ x y = 1 := by
  have h1 : ∀ᶠ y in 𝓝 x, y ∈ A → γ x y = 1 := by
    by_cases hx : x ∈ A
    · exact (eventually_nhdsWithin_iff.1 (hα hx)).mono fun y hy hyA =>
        (hγA x hx y hyA).trans (hy hyA)
    · exact (hA.isOpen_compl.eventually_mem hx).mono fun y hy hyA => absurd hyA hy
  have h2 : ∀ᶠ y in 𝓝 x, y ∈ B → γ x y = 1 := by
    by_cases hx : x ∈ B
    · exact eventually_nhdsWithin_iff.1 (((hγB x hx).and (hβ hx)).mono fun y hy => hy.1.trans hy.2)
    · exact (hB.isOpen_compl.eventually_mem hx).mono fun y hy hyB => absurd hyB hy
  filter_upwards [h1, h2] with y hy hy'
  exact (hAB.symm.subset (mem_univ y)).elim hy hy'

variable {T S X : Type*} [TopologicalSpace T] [TopologicalSpace S] [TopologicalSpace X] [T2Space X]
  {χ : OpenPartialHomeomorph X Space} {A B : Set X} {e : T → X} {e' : S → X} {f : T → S}
  {κ κ' : Type*} {C : κ → Set T} {C' : κ' → Set S} {b : Circle → S}

/-- **Extensions across a bend.** -/
theorem extendsKilled_bend (hball : closedBall 0 128 ⊆ χ.target)
    (hA : ∀ x ∈ χ.source, x ∈ A ↔ 0 ≤ flat 1 (-1) (χ x))
    (hB : ∀ x ∈ χ.source, x ∈ B ↔ 0 ≤ height 1 (-1) 0 (χ x))
    (hAB : ∀ x ∉ χ.source, x ∈ B ↔ x ∈ A)
    (he : Topology.IsEmbedding e) (he' : Topology.IsEmbedding e')
    (hre : ∀ x ∈ χ.source, x ∈ range e ↔ flat 1 (-1) (χ x) = 0)
    (hre' : ∀ x ∈ χ.source, x ∈ range e' ↔ height 1 (-1) 0 (χ x) = 0)
    (hrr : ∀ x ∉ χ.source, x ∈ range e' ↔ x ∈ range e)
    (hf : ∀ t, (e t ∈ χ.source → 71 ≤ ‖χ (e t)‖) → e' (f t) = e t)
    (hC : ∀ j, ∀ t ∈ C j, e t ∉ χ.source) (hold : ∀ j, ∃ i, f '' C j ⊆ C' i)
    (hb : ∀ u, e' (b u) = χ.symm (BendLevel.ovalLoop (-1) 2 u)) (hnew : ∃ i, range b ⊆ C' i)
    (hx : ExtendsKilled e A C) : ExtendsKilled e' B C' := by
  classical
  obtain ⟨heA, hext⟩ := hx
  have hB' : ∀ s, e' s ∈ B := fun s => by
    by_cases hs : e' s ∈ χ.source
    · exact (hB _ hs).2 ((hre' _ hs).1 (mem_range_self s)).ge
    · obtain ⟨t, ht⟩ := (hrr _ hs).1 (mem_range_self s)
      exact (hAB _ hs).2 (ht ▸ heA t)
  refine ⟨hB', fun G _ φ hφ hφC => ?_⟩
  -- the regions of the chart
  have ht128 : ∀ p : Space, ‖p‖ ≤ 128 → p ∈ χ.target := fun p hp =>
    hball (mem_closedBall_zero_iff.2 hp)
  have ht90 : ∀ p : Space, ‖levelCoords p‖ ≤ 90 → p ∈ χ.target := fun p hp =>
    ht128 p (((norm_of_levelCoords p).1 hp).trans (by norm_num))
  set O : Set X := χ.source ∩ χ ⁻¹' (levelCoords ⁻¹' ball 0 86)
  set I : Set X := χ.symm '' (levelCoords ⁻¹' closedBall 0 86)
  set Sh : Set X := χ.source ∩ χ ⁻¹' (levelCoords ⁻¹' (ball 0 90 \ closedBall 0 82))
  have hOo : IsOpen O := χ.isOpen_inter_preimage (isOpen_ball.preimage levelCoords.continuous)
  have hSho : IsOpen Sh := χ.isOpen_inter_preimage
    ((isOpen_ball.sdiff isClosed_closedBall).preimage levelCoords.continuous)
  have hIc : IsClosed I := by
    refine ((levelCoords.isCompact_preimage.2 (isCompact_closedBall 0 86)).image_of_continuousOn
      (χ.continuousOn_symm.mono fun p (hp : p ∈ levelCoords ⁻¹' closedBall 0 86) =>
        ht90 p ?_)).isClosed
    have := mem_closedBall_zero_iff.1 hp
    linarith
  have hI : ∀ x, x ∈ I ↔ x ∈ χ.source ∧ ‖levelCoords (χ x)‖ ≤ 86 := fun x => by
    refine ⟨?_, fun h => ⟨χ x, mem_closedBall_zero_iff.2 h.2, χ.left_inv h.1⟩⟩
    rintro ⟨p, hp, rfl⟩
    have hp' := mem_closedBall_zero_iff.1 hp
    have ht := ht90 p (by linarith)
    exact ⟨χ.map_target ht, by rwa [χ.right_inv ht]⟩
  have hShI : ∀ {x}, x ∈ Sh → x ∈ χ.source ∧ 82 < ‖levelCoords (χ x)‖ ∧
      ‖levelCoords (χ x)‖ < 90 := fun {x} h => ⟨h.1, by simpa using h.2.2, by simpa using h.2.1⟩
  have hOI : ∀ x, x ∉ O → x ∈ I → x ∈ Sh := fun x hx hxI => by
    obtain ⟨hs, hle⟩ := (hI x).1 hxI
    have hge : 86 ≤ ‖levelCoords (χ x)‖ := le_of_not_gt fun h => hx ⟨hs, by simpa using h⟩
    exact ⟨hs, by simpa using (by linarith : ‖levelCoords (χ x)‖ < 90),
      by simpa using (by linarith : 82 < ‖levelCoords (χ x)‖)⟩
  -- off the core the two bodies and the two surfaces agree
  let Far : X → Prop := fun x => x ∈ χ.source → 82 < ‖levelCoords (χ x)‖
  have hFar : ∀ x, x ∉ O → Far x := fun x hx hs => by
    have : 86 ≤ ‖levelCoords (χ x)‖ := le_of_not_gt fun h => hx ⟨hs, by simpa using h⟩
    linarith
  have hflat : ∀ x, x ∈ χ.source → Far x →
      height 1 (-1) 0 (χ x) = flat 1 (-1) (χ x) := fun x hs hx =>
    height_zero_eq_flat 1 (-1) (by nlinarith [(norm_of_levelCoords (χ x)).2.1 (hx hs).le])
  have hABf : ∀ x, Far x → (x ∈ B ↔ x ∈ A) := fun x hx => by
    by_cases hs : x ∈ χ.source
    · rw [hA x hs, hB x hs, hflat x hs hx]
    · exact hAB x hs
  have hrrf : ∀ x, Far x → (x ∈ range e' ↔ x ∈ range e) := fun x hx => by
    by_cases hs : x ∈ χ.source
    · rw [hre x hs, hre' x hs, hflat x hs hx]
    · exact hrr x hs
  have hfix : ∀ t, Far (e t) → e' (f t) = e t := fun t ht => hf t fun hs => by
    have h0 := (flat_eq_zero_iff_levelCoords _).1 ((hre _ hs).1 (mem_range_self t))
    linarith [ht hs, (norm_of_levelCoords (χ (e t))).2.2 h0]
  have hShFar : ∀ {x}, x ∈ Sh → Far x := fun h _ => (hShI h).2.1
  -- the cocycle of the model level
  have hlv : ∀ p : modelLevel, ∃ s, e' s = χ.symm p := fun p =>
    (hre' _ (χ.map_target (ht128 _ p.2.1))).2 (by rw [χ.right_inv (ht128 _ p.2.1)]; exact p.2.2)
  choose pt hpt using hlv
  have hptc : Continuous pt := he'.isInducing.continuous_iff.2
    ((χ.continuousOn_symm.comp_continuous continuous_subtype_val fun p => ht128 _ p.2.1).congr
      fun p => (hpt p).symm)
  obtain ⟨i₁, hi₁⟩ := hnew
  obtain ⟨ψ₁, u₁, hψ₁, hψ₁φ⟩ := exists_bodyExtension (isLocalCocycle_comap hφ hptc)
    ((((hφC i₁).mono hi₁).mono (T := pt '' (Subtype.val ⁻¹' range (BendLevel.ovalLoop (-1) 2)))
      (by
        rintro _ ⟨p, ⟨u, hu⟩, rfl⟩
        exact ⟨u, he'.injective ((hb u).trans (by rw [hpt, hu]))⟩)).comap hptc)
  let incl : halfShell → upperBody := fun p => ⟨p, (halfShell_spec p.2).1⟩
  have hincl : Continuous incl := continuous_subtype_val.subtype_mk _
  obtain ⟨k₁, hk₁⟩ := exists_follows_halfShell hψ₁ hincl
  let w₁ : upperBody → G := fun p => if h : (p : Space) ∈ halfShell then k₁ ⟨p, h⟩ else 1
  set ψ₁' : upperBody → upperBody → G := fun p q => (w₁ p)⁻¹ * ψ₁ p q * w₁ q with hψ₁'def
  have hψ₁' : IsLocalCocycle ψ₁' := isLocalCocycle_gauge hψ₁ w₁
  have hψ₁t : ∀ p : halfShell, ∀ᶠ q in 𝓝 p, ψ₁' (incl p) (incl q) = 1 := fun p =>
    (hk₁ p).mono fun q hq => by
      simp only [smul_eq_mul] at hq
      simp only [hψ₁'def, w₁, incl, p.2, q.2, dif_pos, Subtype.coe_eta] at hq ⊢
      rw [hq]
      group
  -- the gauge of the cocycle in the chart
  let v : S → G := fun s => if h : e' s ∈ χ.source ∧ ‖χ (e' s)‖ ≤ 120 then
    u₁ ⟨χ (e' s), by linarith [h.2], (hre' _ h.1).1 (mem_range_self s)⟩ *
      w₁ ⟨χ (e' s), h.2, ((hre' _ h.1).1 (mem_range_self s)).ge⟩ else 1
  set φ' : S → S → G := fun s y => (v s)⁻¹ * φ s y * v y with hφ'def
  have hφ' : IsLocalCocycle φ' := isLocalCocycle_gauge hφ v
  set In : Set X := χ.source ∩ χ ⁻¹' (levelCoords ⁻¹' ball 0 90)
  have hIno : IsOpen In := χ.isOpen_inter_preimage (isOpen_ball.preimage levelCoords.continuous)
  have hIn : ∀ {x}, x ∈ In → x ∈ χ.source ∧ ‖χ x‖ ≤ 120 := fun {x} h =>
    ⟨h.1, (norm_of_levelCoords _).1 (le_of_lt (mem_ball_zero_iff.1 h.2))⟩
  have key₁ : ∀ s, e' s ∈ In → ∀ᶠ y in 𝓝 s, ∀ (h : χ (e' s) ∈ upperBody)
      (h' : χ (e' y) ∈ upperBody), ψ₁' ⟨_, h⟩ ⟨_, h'⟩ = φ' s y := fun s hs => by
    obtain ⟨hss, hsn⟩ := hIn hs
    have hh := (hre' _ hss).1 (mem_range_self s)
    have hp : χ (e' s) ∈ modelLevel := ⟨by linarith, hh⟩
    filter_upwards [eventually_mem_of_subtype (hψ₁φ ⟨_, hp⟩ ⟨hsn, hh.ge⟩) (g := fun y => χ (e' y))
        ((χ.continuousAt hss).comp he'.continuous.continuousAt) rfl,
      he'.continuous.continuousAt.eventually (hIno.eventually_mem hs)] with y hy hys h h'
    obtain ⟨hys, hyn⟩ := hIn hys
    have hq : χ (e' y) ∈ modelLevel :=
      ⟨by linarith, (hre' _ hys).1 (mem_range_self y)⟩
    have hval : ∀ z (hz : χ (e' z) ∈ modelLevel), e' z ∈ χ.source → pt ⟨_, hz⟩ = z :=
      fun z hz hzs => he'.injective ((hpt _).trans (χ.left_inv hzs))
    simp only [hψ₁'def, hφ'def, v, dif_pos (And.intro hss hsn), dif_pos (And.intro hys hyn),
      hy hq h', hval s hp hss, hval y hq hys]
    group
  have hShell : ∀ {x}, x ∈ Sh → x ∈ B → χ x ∈ halfShell := fun {x} hx hxB => by
    refine ⟨(flat_nonneg_iff_levelCoords _).1 ?_, (hShI hx).2⟩
    rw [← hflat x hx.1 (hShFar hx)]
    exact (hB x hx.1).1 hxB
  have hShIn : ∀ {x}, x ∈ Sh → x ∈ In := fun h => ⟨h.1, h.2.1⟩
  have key₂ : ∀ s, e' s ∈ Sh → ∀ᶠ y in 𝓝 s, φ' s y = 1 := fun s hs => by
    have hp := hShell hs (hB' s)
    filter_upwards [key₁ s (hShIn hs), eventually_mem_of_subtype (hψ₁t ⟨_, hp⟩)
        (g := fun y => χ (e' y)) ((χ.continuousAt hs.1).comp he'.continuous.continuousAt) rfl,
      he'.continuous.continuousAt.eventually (hSho.eventually_mem hs)] with y h1 h2 hys
    have hq := hShell hys (hB' y)
    exact (h1 (halfShell_spec hp).1 (halfShell_spec hq).1).symm.trans (h2 hq)
  -- the cocycle of the old surface
  set TA : Set T := {t | e t ∉ O}
  set TB : Set T := {t | e t ∈ I}
  have hTA : IsClosed TA := hOo.isClosed_compl.preimage he.continuous
  have hTB : IsClosed TB := hIc.preimage he.continuous
  have hOI' : ∀ x, x ∈ O → x ∈ I := fun x hx =>
    (hI x).2 ⟨hx.1, le_of_lt (mem_ball_zero_iff.1 hx.2)⟩
  have hTU : TA ∪ TB = univ := eq_univ_of_forall fun t =>
    (em (e t ∈ O)).symm.imp id (hOI' (e t))
  have hfc : ContinuousOn f {t | Far (e t)} :=
    he'.isInducing.continuousOn_iff.2 (he.continuous.continuousOn.congr fun t ht => hfix t ht)
  have hfA : ContinuousOn f TA := hfc.mono fun t ht => hFar _ ht
  have hfSh : ∀ {t}, e t ∈ Sh → e' (f t) ∈ Sh ∧ ∀ᶠ y in 𝓝 t, φ' (f t) (f y) = 1 := fun {t} ht => by
    have h1 : e' (f t) ∈ Sh := (hfix t (hShFar ht)).symm ▸ ht
    have h2 : {t | Far (e t)} ∈ 𝓝 t :=
      (he.continuous.continuousAt.eventually (hSho.eventually_mem ht)).mono fun y hy => hShFar hy
    exact ⟨h1, (hfc.continuousAt h2).eventually (key₂ _ h1)⟩
  obtain ⟨φ₀, hφ₀, hφ₀A, hφ₀B⟩ := exists_gluedCocycle (α := fun t y => φ' (f t) (f y))
    (β := fun _ _ => (1 : G)) hTA hTB hTU (fun t _ => hφ'.self _) (fun _ _ => rfl)
    (fun t ht => by
      filter_upwards [(hfA t ht).eventually (hφ'.trans (f t)), self_mem_nhdsWithin] with y hy hyA
      exact (hfA y hyA).eventually hy)
    (fun t _ => Eventually.of_forall fun y => Eventually.of_forall fun z => (one_mul 1).symm)
    (fun t ht => by
      filter_upwards [he.continuous.continuousAt.eventually
        (hSho.eventually_mem (hOI _ ht.1 ht.2))] with y hy _
      exact nhdsWithin_le_nhds (hfSh hy).2)
    fun t _ => Eventually.of_forall fun y _ => Eventually.of_forall fun z => rfl
  have hφ₀t : ∀ t, e t ∈ Sh → ∀ᶠ y in 𝓝 t, φ₀ t y = 1 := fun t ht =>
    eventually_eq_one_of_pieces hTA hTB hTU hφ₀A hφ₀B
      (fun _ => nhdsWithin_le_nhds (hfSh ht).2) fun _ => Eventually.of_forall fun _ => rfl
  obtain ⟨ψ₀, u₀, hψ₀, hψ₀φ⟩ := hext G φ₀ hφ₀ fun j => by
    obtain ⟨i, hi⟩ := hold j
    obtain ⟨k, hk⟩ := hφC i
    refine ⟨fun t => (v (f t))⁻¹ * k (f t), fun t ht => ?_⟩
    have htA : ∀ y ∈ C j, y ∈ TA := fun y hy hyO => hC j y hy hyO.1
    have hft : Tendsto f (𝓝[C j] t) (𝓝[C' i] f t) := tendsto_nhdsWithin_iff.2
      ⟨((hfA t (htA t ht)).mono htA).tendsto,
        eventually_nhdsWithin_of_forall fun y hy => hi (mem_image_of_mem f hy)⟩
    filter_upwards [hft.eventually (hk (f t) (hi (mem_image_of_mem f ht))), self_mem_nhdsWithin]
      with y hy hyC
    rw [hφ₀A t (htA t ht) y (htA y hyC), hy]
    simp only [hφ'def]
    group
  -- the half shell in the old body
  have hcA : ∀ p : halfShell, χ.symm p ∈ A ∧ χ.symm p ∈ χ.source ∧ χ (χ.symm p) = p := fun p => by
    have ht := ht90 p p.2.2.2.le
    refine ⟨(hA _ (χ.map_target ht)).2 ?_, χ.map_target ht, χ.right_inv ht⟩
    rw [χ.right_inv ht, flat_nonneg_iff_levelCoords]
    exact p.2.1
  have hcSh : ∀ p : halfShell, χ.symm p ∈ Sh := fun p => by
    refine ⟨(hcA p).2.1, ?_⟩
    rw [mem_preimage, mem_preimage, (hcA p).2.2]
    exact ⟨mem_ball_zero_iff.2 p.2.2.2, fun h => (mem_closedBall_zero_iff.1 h).not_gt p.2.2.1⟩
  have hcs : Continuous fun p : halfShell => χ.symm p :=
    χ.continuousOn_symm.comp_continuous continuous_subtype_val fun p => ht90 _ p.2.2.2.le
  let cA : halfShell → A := fun p => ⟨χ.symm p, (hcA p).1⟩
  obtain ⟨k₀, hk₀⟩ := exists_follows_halfShell hψ₀ (c := cA) (hcs.subtype_mk _)
  set R : Set halfShell := {p | levelCoords (p : Space) 0 = 0}
  have hring : ∀ p : R, ∃ t, e t = χ.symm (p : halfShell) := fun p => (hre _ (hcA p).2.1).2
    (by rw [(hcA _).2.2, flat_eq_zero_iff_levelCoords]; exact p.2)
  choose tr htr using hring
  have htrc : Continuous tr := he.isInducing.continuous_iff.2
    ((hcs.comp continuous_subtype_val).congr fun p => (htr p).symm)
  have hconst : IsLocallyConstant fun p : R => u₀ (tr p) * k₀ p :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun p => by
      filter_upwards [htrc.continuousAt.eventually (hψ₀φ (tr p)),
        htrc.continuousAt.eventually (hφ₀t _ ((htr p).symm ▸ hcSh p)),
        continuous_subtype_val.continuousAt.eventually (hk₀ p)] with q h1 h2 h3
      rw [show (⟨e (tr p), heA _⟩ : A) = cA p from Subtype.ext (htr p),
        show (⟨e (tr q), heA _⟩ : A) = cA q from Subtype.ext (htr q), h2] at h1
      simp only [smul_eq_mul] at h3
      rw [h3, h1]
      group
  have p₀ : R := ⟨⟨levelCoords.symm !₂[0, 86, 0], by
    simp only [halfShell, mem_ofPred_eq, levelCoords.apply_symm_apply]
    have h86 : ‖(!₂[0, 86, 0] : Space)‖ = 86 := by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]
    rw [h86]
    norm_num⟩, by simp [R]⟩
  have : Nonempty T := ⟨tr p₀⟩
  have hone : ∀ p : R, u₀ (tr p) * k₀ p = u₀ (tr p₀) * k₀ p₀ := fun p => by
    have : PreconnectedSpace R := Subtype.preconnectedSpace isPreconnected_ring
    exact hconst.apply_eq_of_preconnectedSpace p p₀
  set c₀ := u₀ (tr p₀) * k₀ p₀
  let w₀ : X → G := fun x =>
    if h : x ∈ Sh ∧ χ x ∈ halfShell then k₀ ⟨χ x, h.2⟩ * c₀⁻¹ else 1
  have hw₀ : ∀ p : halfShell, w₀ (χ.symm p) = k₀ p * c₀⁻¹ := fun p => by
    have h : χ.symm p ∈ Sh ∧ χ (χ.symm p) ∈ halfShell := ⟨hcSh p, (hcA p).2.2.symm ▸ p.2⟩
    simp only [w₀, dif_pos h, (hcA p).2.2]
  set ψ₀' : A → A → G := fun x y => (w₀ x)⁻¹ * ψ₀ x y * w₀ y with hψ₀'def
  have hψ₀' : IsLocalCocycle ψ₀' := isLocalCocycle_gauge hψ₀ fun x => w₀ x
  have hψ₀t : ∀ p : halfShell, ∀ᶠ q in 𝓝 p, ψ₀' (cA p) (cA q) = 1 := fun p =>
    (hk₀ p).mono fun q hq => by
      simp only [smul_eq_mul] at hq
      simp only [hψ₀'def, cA, hw₀] at hq ⊢
      rw [hq]
      group
  have hv₀ : ∀ t, e t ∈ Sh → u₀ t * w₀ (e t) = 1 := fun t ht => by
    have hp : χ (e t) ∈ halfShell := hShell ht ((hABf _ (hShFar ht)).2 (heA t))
    have hR : (⟨_, hp⟩ : halfShell) ∈ R :=
      (flat_eq_zero_iff_levelCoords _).1 ((hre _ ht.1).1 (mem_range_self t))
    have htt : tr ⟨_, hR⟩ = t := he.injective ((htr _).trans (χ.left_inv ht.1))
    have hone' := hone ⟨_, hR⟩
    rw [htt] at hone'
    simp only [w₀, dif_pos (And.intro ht hp)]
    rw [← mul_assoc, hone', mul_inv_cancel]
  -- the cocycle on the body of the bend
  set BA : Set B := {x | (x : X) ∉ O}
  set BB : Set B := {x | (x : X) ∈ I}
  let ρA : B → A := fun x => if h : (x : X) ∈ A then ⟨x, h⟩ else cA p₀
  let ρB : B → upperBody := fun x => if h : χ x ∈ upperBody then ⟨χ x, h⟩ else incl p₀
  have hBA : ∀ x ∈ BA, (x : X) ∈ A := fun x hx => (hABf _ (hFar _ hx)).1 x.2
  have hBB : ∀ x ∈ BB, (x : X) ∈ χ.source ∧ χ x ∈ upperBody := fun x hx => by
    obtain ⟨hs, hle⟩ := (hI _).1 hx
    exact ⟨hs, (norm_of_levelCoords _).1 (by linarith), (hB _ hs).1 x.2⟩
  have hρA : ContinuousOn ρA BA := Topology.IsInducing.subtypeVal.continuousOn_iff.2
    (continuous_subtype_val.continuousOn.congr fun x hx => by
      simp only [comp_apply, ρA, dif_pos (hBA x hx)])
  have hρB : ContinuousOn ρB BB := Topology.IsInducing.subtypeVal.continuousOn_iff.2
    ((χ.continuousOn.comp continuous_subtype_val.continuousOn fun x hx => (hBB x hx).1).congr
      fun x hx => by simp only [comp_apply, ρB, dif_pos (hBB x hx).2])
  have hBAc : IsClosed BA := hOo.isClosed_compl.preimage continuous_subtype_val
  have hBBc : IsClosed BB := hIc.preimage continuous_subtype_val
  have hBU : BA ∪ BB = univ := eq_univ_of_forall fun x =>
    (em ((x : X) ∈ O)).symm.imp id (hOI' x)
  have htrivA : ∀ x : B, (x : X) ∈ Sh → ∀ᶠ y in 𝓝 x, ψ₀' (ρA x) (ρA y) = 1 := fun x hx => by
    have hp := hShell hx x.2
    filter_upwards [eventually_mem_of_subtype (hψ₀t ⟨_, hp⟩) (g := fun y : B => χ y)
        ((χ.continuousAt hx.1).comp continuous_subtype_val.continuousAt) rfl,
      continuous_subtype_val.continuousAt.eventually (hSho.eventually_mem hx)] with y hy hys
    have h : ∀ z : B, (z : X) ∈ Sh → ∀ hz : χ z ∈ halfShell, ρA z = cA ⟨_, hz⟩ := fun z hz hzp => by
      have hzA : (z : X) ∈ A := (hABf _ (hShFar hz)).1 z.2
      simp only [ρA, dif_pos hzA]
      exact Subtype.ext (χ.left_inv hz.1).symm
    rw [h x hx hp, h y hys (hShell hys y.2)]
    exact hy _
  have htrivB : ∀ x : B, (x : X) ∈ Sh → ∀ᶠ y in 𝓝 x, ψ₁' (ρB x) (ρB y) = 1 := fun x hx => by
    have hp := hShell hx x.2
    filter_upwards [eventually_mem_of_subtype (hψ₁t ⟨_, hp⟩) (g := fun y : B => χ y)
        ((χ.continuousAt hx.1).comp continuous_subtype_val.continuousAt) rfl,
      continuous_subtype_val.continuousAt.eventually (hSho.eventually_mem hx)] with y hy hys
    simp only [ρB, dif_pos (halfShell_spec hp).1, dif_pos (halfShell_spec (hShell hys y.2)).1]
    exact hy (hShell hys y.2)
  obtain ⟨ψ, hψ, hψA, hψB⟩ := exists_gluedCocycle (α := fun x y => ψ₀' (ρA x) (ρA y))
    (β := fun x y => ψ₁' (ρB x) (ρB y)) hBAc hBBc hBU (fun x _ => hψ₀'.self _)
    (fun x _ => hψ₁'.self _)
    (fun x hx => by
      filter_upwards [(hρA x hx).eventually (hψ₀'.trans (ρA x)), self_mem_nhdsWithin] with y hy hyA
      exact (hρA y hyA).eventually hy)
    (fun x hx => by
      filter_upwards [(hρB x hx).eventually (hψ₁'.trans (ρB x)), self_mem_nhdsWithin] with y hy hyB
      exact (hρB y hyB).eventually hy)
    (fun x hx => by
      filter_upwards [continuous_subtype_val.continuousAt.eventually
        (hSho.eventually_mem (hOI _ hx.1 hx.2))] with y hy _
      exact nhdsWithin_le_nhds (htrivA y hy))
    fun x hx => by
      filter_upwards [continuous_subtype_val.continuousAt.eventually
        (hSho.eventually_mem (hOI _ hx.1 hx.2))] with y hy _
      exact nhdsWithin_le_nhds (htrivB y hy)
  let tOf : S → T := fun s => invFun e (e' s)
  let u : S → G := fun s => v s * if e' s ∈ O then 1 else u₀ (tOf s) * w₀ (e (tOf s))
  have htOf : ∀ s, Far (e' s) → e (tOf s) = e' s ∧ f (tOf s) = s := fun s hs => by
    have h1 : e (tOf s) = e' s := invFun_eq ((hrrf _ hs).1 (mem_range_self s))
    exact ⟨h1, he'.injective ((hfix _ (h1.symm ▸ hs)).trans h1)⟩
  have hu : ∀ s, e' s ∈ Sh → u s = v s := fun s hs => by
    simp only [u]
    split_ifs
    · rw [mul_one]
    · rw [hv₀ _ ((htOf s (hShFar hs)).1.symm ▸ hs), mul_one]
  refine ⟨ψ, u, hψ, fun s => ?_⟩
  set ξ : S → B := fun y => ⟨e' y, hB' y⟩
  have hξ : Continuous ξ := he'.continuous.subtype_mk _
  by_cases hsh : e' s ∈ Sh
  · filter_upwards [hξ.continuousAt.eventually (eventually_eq_one_of_pieces hBAc hBBc hBU hψA hψB
        (fun _ => nhdsWithin_le_nhds (htrivA (ξ s) hsh))
        fun _ => nhdsWithin_le_nhds (htrivB (ξ s) hsh)), key₂ s hsh,
      he'.continuous.continuousAt.eventually (hSho.eventually_mem hsh)] with y h1 h2 hys
    rw [h1, hu s hsh, hu y hys]
    exact h2.symm
  by_cases hsI : e' s ∈ I
  · -- inside
    have hsO : e' s ∈ O := by_contra fun h => hsh (hOI _ h hsI)
    filter_upwards [hξ.continuousAt.eventually (eventually_nhdsWithin_iff.1 (hψB (ξ s) hsI)),
      key₁ s ⟨hsO.1, mem_ball_zero_iff.2 (lt_trans (mem_ball_zero_iff.1 hsO.2) (by norm_num))⟩,
      he'.continuous.continuousAt.eventually (hOo.eventually_mem hsO)] with y h1 h2 hyO
    obtain ⟨-, hsU⟩ := hBB (ξ s) hsI
    obtain ⟨-, hyU⟩ := hBB (ξ y) (hOI' _ hyO)
    simp only [u, if_pos hsO, if_pos hyO, mul_one]
    rw [h1 (hOI' _ hyO)]
    simp only [ρB, ξ, dif_pos hsU, dif_pos hyU]
    exact h2 hsU hyU
  · -- outside
    have hsO : e' s ∉ O := fun h => hsI (hOI' _ h)
    have hev : ∀ᶠ y in 𝓝 s, e' y ∉ O ∧ e (tOf y) = e' y ∧ f (tOf y) = y :=
      (he'.continuous.continuousAt.eventually (hIc.isOpen_compl.eventually_mem hsI)).mono
        fun y hy => by
          have hyO : e' y ∉ O := fun h => hy (hOI' _ h)
          exact ⟨hyO, htOf y (hFar _ hyO)⟩
    have htc : ContinuousAt tOf s := he.isInducing.continuousAt_iff.2
      (he'.continuous.continuousAt.congr (hev.mono fun y hy => hy.2.1.symm))
    filter_upwards [htc.eventually (hψ₀φ (tOf s)), hev] with y h1 ⟨hyO, hy1, hy2⟩
    obtain ⟨hs1, hs2⟩ := htOf s (hFar _ hsO)
    have hid : ∀ z (hzO : e' z ∉ O), e (tOf z) = e' z →
        ρA ⟨e' z, hB' z⟩ = ⟨e (tOf z), heA _⟩ := fun z hzO hz => by
      have hzA : e' z ∈ A := hBA (ξ z) hzO
      simp only [ρA, dif_pos hzA]
      exact Subtype.ext hz.symm
    rw [hψA _ hsO _ hyO]
    simp only [u, if_neg hsO, if_neg hyO, hψ₀'def, hid s hsO hs1, hid y hyO hy1, h1,
      hφ₀A _ (hs1.symm ▸ hsO : e (tOf s) ∉ O) _ (hy1.symm ▸ hyO : e (tOf y) ∉ O), hs2, hy2, hφ'def]
    group

end FloerTheory.BorderedSides

end
