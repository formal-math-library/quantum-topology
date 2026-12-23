import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Laws
import Canon.Published3.Braid.SurfaceBraidGroup
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Homotopy classes of tracks are pure braids

The elements of `Canon.PlaneMotion.TrackGroup` are the smooth motions of the points of a set `S` in
a region `C` of the plane that bring every point back to its own place, up to smooth homotopy. Such
a motion is a pure braid of `C` based at the points of `S`. For a finite set `S` in an open region
the group is the official pure braid group, whose braids and homotopies need only be continuous.

## Main definitions and results

* `Published3.Links.PureMotions.toBraidGroup`: the homomorphism to the braid group of the region.
* `Published3.Links.PureMotions.equivPure`: the isomorphism with the pure braid group of an open
  region.
-/

noncomputable section

open Set unitInterval
open Canon.PlaneMotion (IsTracks IsHomotopyStep Homotopic TrackGroup)
open Real (smoothTransition)
open scoped ContDiff Topology

namespace Published3.Links.PureMotions

variable {C S : Set ℂ} {γ δ : ℂ → ℝ → ℂ} (hS : S ⊆ C)

/-- The pure braid of tracks. -/
def braid (hγ : IsTracks C S γ) : SurfaceBraid (embeddingOfSubset S C hS) where
  perm := 1
  strand q :=
    { toFun := fun t => ⟨γ q t, hγ.mem q q.2 t⟩
      continuous_toFun :=
        ((hγ.contDiff q q.2).continuous.comp continuous_subtype_val).subtype_mk _
      source' := Subtype.ext (hγ.ends q q.2 _ fun h => lt_irrefl _ h.1)
      target' := Subtype.ext (hγ.ends q q.2 _ fun h => lt_irrefl _ h.2) }
  injective t q q' h :=
    Subtype.ext (hγ.injective q q.2 q' q'.2 t (congrArg Subtype.val h))

/-- Homotopic tracks have homotopic braids. -/
theorem homotopic_braid (h : Homotopic C S γ δ) (hγ : IsTracks C S γ) (hδ : IsTracks C S δ) :
    (braid hS hγ).Homotopic (braid hS hδ) := by
  have step : ∀ {γ δ : ℂ → ℝ → ℂ}, IsHomotopyStep C S γ δ → ∀ (hγ : IsTracks C S γ)
      (hδ : IsTracks C S δ), (braid hS hγ).Homotopic (braid hS hδ) := by
    rintro γ δ ⟨Γ, hsm, hΓ, h₀, h₁⟩ hγ hδ
    refine ⟨fun s => braid hS (hΓ s), fun q => ?_, SurfaceBraid.ext fun q t => ?_,
      SurfaceBraid.ext fun q t => ?_⟩
    · exact ((hsm q q.2).continuous.comp (by fun_prop :
        Continuous fun p : I × I => ((p.1 : ℝ), (p.2 : ℝ)))).subtype_mk _
    · exact Subtype.ext (congrFun (h₀ q q.2) t)
    · exact Subtype.ext (congrFun (h₁ q q.2) t)
  induction h with
  | single h => exact step h hγ hδ
  | tail h h' ih => exact (ih h'.left).trans (step h' _ _)

variable [Finite S]

/-- **The braid of a class of tracks.** -/
def toBraidGroup : TrackGroup hS →* SurfaceBraidGroup (embeddingOfSubset S C hS) where
  toFun := Quotient.lift (fun γ => SurfaceBraidGroup.mk (braid hS γ.2)) fun γ δ h =>
    Quotient.sound (homotopic_braid hS h γ.2 δ.2)
  map_one' := congrArg SurfaceBraidGroup.mk (SurfaceBraid.ext fun _ _ => rfl)
  map_mul' x y := by
    obtain ⟨γ, hγ, rfl⟩ := TrackGroup.exists_mk x
    obtain ⟨δ, hδ, rfl⟩ := TrackGroup.exists_mk y
    refine congrArg SurfaceBraidGroup.mk (SurfaceBraid.ext fun q t => Subtype.ext ?_)
    have ha : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    refine Eq.trans ?_ (congrArg Subtype.val (Path.trans_apply ((braid hS hγ).strand q)
      ((braid hS hδ).strand q) t).symm)
    split_ifs with ht
    · exact (hδ.concat_of_le ha q.2 ht).trans (congrArg (γ q) (by simp; ring))
    · exact (hγ.concat_of_ge ha q.2 (not_le.1 ht).le).trans (congrArg (δ q) (by simp; ring))

/-- The braid of tracks is pure. -/
theorem toBraidGroup_mem (x : TrackGroup hS) :
    toBraidGroup hS x ∈ SurfaceBraidGroup.pure (embeddingOfSubset S C hS) := by
  obtain ⟨γ, hγ, rfl⟩ := TrackGroup.exists_mk x
  rfl

/-- A change of the time that rests near both ends. -/
def rest (z : ℝ) : I :=
  ⟨smoothTransition (3 * z - 1), smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- The change of the time is smooth. -/
theorem contDiff_rest : ContDiff ℝ ∞ fun z => (rest z : ℝ) :=
  smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The rest at the start. -/
theorem rest_of_le {z : ℝ} (h : z ≤ 1 / 3) : rest z = 0 :=
  Subtype.ext (smoothTransition.zero_of_nonpos (by linarith))

/-- The rest at the end. -/
theorem rest_of_ge {z : ℝ} (h : 2 / 3 ≤ z) : rest z = 1 :=
  Subtype.ext (smoothTransition.one_of_one_le (by linarith))

/-- The change of the time is continuous. -/
theorem continuous_rest : Continuous rest :=
  contDiff_rest.continuous.subtype_mk _

/-- A continuous map with values in a compact part of an open set may be made smooth there. -/
theorem exists_smooth {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {V T : Set F} (hV : IsOpen V)
    (hT : IsCompact T) (hTV : T ⊆ V) {f : E → F} (hf : Continuous f) (hfT : ∀ x, f x ∈ T)
    {A U : Set E} (hA : IsClosed A) (hU : U ∈ 𝓝ˢ A) (hfU : ContDiffOn ℝ ∞ f U) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ EqOn g f A ∧ ∀ x, segment ℝ (f x) (g x) ⊆ V := by
  obtain ⟨ε, hε, h⟩ := hT.exists_thickening_subset_open hV hTV
  obtain ⟨g, hg, hgf, hgA, -⟩ := hf.exists_contDiff_approx_and_eqOn ⊤ continuous_const
    (fun _ => hε) hA hU hfU
  exact ⟨g, hg, hgA, fun x => ((convex_ball (f x) ε).segment_subset (Metric.mem_ball_self hε)
    (hgf x)).trans ((Metric.ball_subset_thickening (hfT x) ε).trans h)⟩

variable (C S) in
/-- The positions of the points of `S` at distinct places of `C`. -/
def places : Set (S → ℂ) := {c | (∀ q, c q ∈ C) ∧ Function.Injective c}

/-- The positions form an open set. -/
theorem isOpen_places (hC : IsOpen C) : IsOpen (places C S) := by
  have e : places C S = (⋂ q, {c | c q ∈ C}) ∩ ⋂ q, ⋂ q', {c | c q = c q' → q = q'} := by
    ext c
    simp [places, Function.Injective]
  rw [e]
  refine (isOpen_iInter_of_finite fun q => hC.preimage (continuous_apply q)).inter
    (isOpen_iInter_of_finite fun q => isOpen_iInter_of_finite fun q' => ?_)
  by_cases h : q = q'
  · simp [h]
  · simpa [h] using isOpen_ne_fun (continuous_apply q) (continuous_apply q')

/-- The tracks given by a motion of the points. -/
def tracks (g : ℝ → S → ℂ) (q : ℂ) (z : ℝ) : ℂ :=
  open Classical in if hq : q ∈ S then g z ⟨q, hq⟩ else q

omit [Finite S] in
/-- The track of a point. -/
theorem tracks_coe (g : ℝ → S → ℂ) (q : S) : tracks g q = fun z => g z q :=
  funext fun _ => dif_pos q.2

omit [Finite S] in
/-- A smooth motion that brings the points back gives tracks. -/
theorem isTracks_tracks {g : ℝ → S → ℂ} (hg : ∀ q, ContDiff ℝ ∞ fun z => g z q)
    (hV : ∀ z, g z ∈ places C S) (h : ∀ z ∉ Ioo (0 : ℝ) 1, ∀ q, g z q = q) :
    IsTracks C S (tracks g) where
  contDiff q hq := tracks_coe g ⟨q, hq⟩ ▸ hg _
  ends q hq z hz := tracks_coe g ⟨q, hq⟩ ▸ h z hz _
  mem q hq z := tracks_coe g ⟨q, hq⟩ ▸ (hV z).1 _
  injective q hq q' hq' z e := congrArg Subtype.val ((hV z).2
    ((congrFun (tracks_coe g ⟨q, hq⟩) z).symm.trans
      (e.trans (congrFun (tracks_coe g ⟨q', hq'⟩) z))))

variable (hC : IsOpen C)

include hC in
/-- Tracks with homotopic braids are homotopic. -/
theorem homotopic_of_braid {hγ : IsTracks C S γ} {hδ : IsTracks C S δ}
    (h : (braid hS hγ).Homotopic (braid hS hδ)) : Homotopic C S γ δ := by
  have := Fintype.ofFinite S
  obtain ⟨β, hβ, h₀, h₁⟩ := h
  have hp : ∀ s, (β s).perm = 1 := fun s =>
    (SurfaceBraid.perm_eq_of_continuous hβ s 0).trans (congrArg SurfaceBraid.perm h₀)
  set f : I × I → S → ℂ := fun p q => (β p.1).strand q p.2 with hfdef
  have hf : Continuous f := continuous_pi fun q => continuous_subtype_val.comp (hβ q)
  have hfV : range f ⊆ places C S := by
    rintro _ ⟨p, rfl⟩
    exact ⟨fun q => ((β p.1).strand q p.2).2,
      fun q q' e => (β p.1).injective p.2 (Subtype.ext e)⟩
  have e₀ : ∀ s q, f (s, 0) q = q := fun s q => congrArg Subtype.val ((β s).strand q).source
  have e₁ : ∀ s q, f (s, 1) q = q := fun s q => by
    refine (congrArg Subtype.val ((β s).strand q).target).trans ?_
    rw [hp]
    rfl
  have e₂ : ∀ t q, f (0, t) q = γ q t := fun t q =>
    congrArg (fun b : SurfaceBraid (embeddingOfSubset S C hS) => (b.strand q t : ℂ)) h₀
  have e₃ : ∀ t q, f (1, t) q = δ q t := fun t q =>
    congrArg (fun b : SurfaceBraid (embeddingOfSubset S C hS) => (b.strand q t : ℂ)) h₁
  set F : ℝ × ℝ → S → ℂ := fun x => f (rest x.1, rest x.2)
  have hF : Continuous F :=
    hf.comp ((continuous_rest.comp continuous_fst).prodMk (continuous_rest.comp continuous_snd))
  have hA : IsClosed {x : ℝ × ℝ | x.1 ≤ 0 ∨ 1 ≤ x.1 ∨ x.2 ≤ 0 ∨ 1 ≤ x.2} :=
    (isClosed_le continuous_fst continuous_const).union
      ((isClosed_le continuous_const continuous_fst).union
        ((isClosed_le continuous_snd continuous_const).union
          (isClosed_le continuous_const continuous_snd)))
  have hU₁ : IsOpen {x : ℝ × ℝ | x.1 < 1 / 3} := isOpen_lt continuous_fst continuous_const
  have hU₂ : IsOpen {x : ℝ × ℝ | 2 / 3 < x.1} := isOpen_lt continuous_const continuous_fst
  have hU₃ : IsOpen {x : ℝ × ℝ | x.2 < 1 / 3} := isOpen_lt continuous_snd continuous_const
  have hU₄ : IsOpen {x : ℝ × ℝ | 2 / 3 < x.2} := isOpen_lt continuous_const continuous_snd
  have hAU : {x : ℝ × ℝ | x.1 < 1 / 3} ∪ {x | 2 / 3 < x.1} ∪ {x | x.2 < 1 / 3} ∪ {x | 2 / 3 < x.2} ∈
      𝓝ˢ {x : ℝ × ℝ | x.1 ≤ 0 ∨ 1 ≤ x.1 ∨ x.2 ≤ 0 ∨ 1 ≤ x.2} := by
    refine (((hU₁.union hU₂).union hU₃).union hU₄).mem_nhdsSet.2 ?_
    rintro x (h | h | h | h)
    · exact .inl (.inl (.inl (h.trans_lt (by norm_num))))
    · exact .inl (.inl (.inr (lt_of_lt_of_le (by norm_num) h)))
    · exact .inl (.inr (h.trans_lt (by norm_num)))
    · exact .inr (lt_of_lt_of_le (by norm_num) h)
  have hsm : ∀ (q : S) {γ : ℂ → ℝ → ℂ}, IsTracks C S γ →
      ContDiff ℝ ∞ fun x : ℝ × ℝ => γ q (rest x.2) := fun q _ h =>
    (h.contDiff q q.2).comp (contDiff_rest.comp contDiff_snd)
  have hFU : ContDiffOn ℝ ∞ F
      ({x : ℝ × ℝ | x.1 < 1 / 3} ∪ {x | 2 / 3 < x.1} ∪ {x | x.2 < 1 / 3} ∪ {x | 2 / 3 < x.2}) := by
    refine contDiffOn_pi.2 fun q => (((ContDiffOn.union_of_isOpen ?_ ?_ hU₁ hU₂).union_of_isOpen ?_
      (hU₁.union hU₂) hU₃).union_of_isOpen ?_ ((hU₁.union hU₂).union hU₃) hU₄)
    · exact (hsm q hγ).contDiffOn.congr fun x hx => by
        simp only [F, rest_of_le (le_of_lt hx), e₂]
    · exact (hsm q hδ).contDiffOn.congr fun x hx => by
        simp only [F, rest_of_ge (le_of_lt hx), e₃]
    · exact (contDiffOn_const (c := (q : ℂ))).congr fun x hx => by
        simp only [F, rest_of_le (le_of_lt hx), e₀]
    · exact (contDiffOn_const (c := (q : ℂ))).congr fun x hx => by
        simp only [F, rest_of_ge (le_of_lt hx), e₁]
  obtain ⟨G, hG, hGA, hGV⟩ := exists_smooth (isOpen_places hC) (isCompact_range hf) hfV hF
    (fun _ => mem_range_self _) hA hAU hFU
  have hrest : ∀ {γ : ℂ → ℝ → ℂ}, IsTracks C S γ →
      Homotopic C S (Canon.PlaneMotion.retime (fun z => (rest z : ℝ)) γ) γ := fun h =>
    h.homotopic_retime_id contDiff_rest (fun z hz => by simp [rest_of_le (hz.trans (by norm_num))])
      fun z hz => by simp [rest_of_ge (le_trans (by norm_num) hz)]
  refine (hrest hγ).symm.trans (.trans (.single (IsHomotopyStep.of_family
    (Γ := fun s => tracks fun z => G (s, z)) (fun q hq => ?_) (fun s _ => isTracks_tracks
      (fun q => ?_) (fun z => hGV _ (right_mem_segment ℝ _ _)) fun z hz q => ?_)
      (fun q hq => ?_) fun q hq => ?_)) (hrest hδ))
  · rw [show (fun x : ℝ × ℝ => tracks (fun z => G (x.1, z)) q x.2) = fun x => G x ⟨q, hq⟩ from
      funext fun x => congrFun (tracks_coe _ ⟨q, hq⟩) x.2]
    exact contDiff_pi.1 hG ⟨q, hq⟩
  · exact (contDiff_pi.1 hG q).comp (contDiff_const.prodMk contDiff_id)
  · rcases not_and_or.1 hz with h | h <;> rw [not_lt] at h
    · rw [hGA (.inr (.inr (.inl h)))]
      simp only [F, rest_of_le (h.trans (by norm_num : (0 : ℝ) ≤ 1 / 3)), e₀]
    · rw [hGA (.inr (.inr (.inr h)))]
      simp only [F, rest_of_ge (le_trans (by norm_num : (2 / 3 : ℝ) ≤ 1) h), e₁]
  · refine (tracks_coe _ ⟨q, hq⟩).trans (funext fun z => ?_)
    rw [hGA (.inl le_rfl)]
    simp only [F, rest_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3), e₂, Canon.PlaneMotion.retime]
  · refine (tracks_coe _ ⟨q, hq⟩).trans (funext fun z => ?_)
    rw [hGA (.inr (.inl le_rfl))]
    simp only [F, rest_of_ge (by norm_num : (2 / 3 : ℝ) ≤ 1), e₃, Canon.PlaneMotion.retime]

include hC in
/-- A pure braid is homotopic to the braid of tracks. -/
theorem exists_homotopic (β : SurfaceBraid (embeddingOfSubset S C hS)) (hβ : β.perm = 1) :
    ∃ γ, ∃ hγ : IsTracks C S γ, (braid hS hγ).Homotopic β := by
  have := Fintype.ofFinite S
  set f : I → S → ℂ := fun t q => β.strand q t with hfdef
  have hf : Continuous f :=
    continuous_pi fun q => continuous_subtype_val.comp (β.strand q).continuous
  have hfV : range f ⊆ places C S := by
    rintro _ ⟨t, rfl⟩
    exact ⟨fun q => (β.strand q t).2, fun q q' e => β.injective t (Subtype.ext e)⟩
  have e₀ : ∀ q, f 0 q = q := fun q => congrArg Subtype.val (β.strand q).source
  have e₁ : ∀ q, f 1 q = q := fun q => by
    refine (congrArg Subtype.val (β.strand q).target).trans ?_
    rw [hβ]
    rfl
  have hU₁ : IsOpen {z : ℝ | z < 1 / 3} := isOpen_lt continuous_id continuous_const
  have hU₂ : IsOpen {z : ℝ | 2 / 3 < z} := isOpen_lt continuous_const continuous_id
  have hAU : {z : ℝ | z < 1 / 3} ∪ {z | 2 / 3 < z} ∈ 𝓝ˢ (Ioo (0 : ℝ) 1)ᶜ := by
    refine (hU₁.union hU₂).mem_nhdsSet.2 fun z hz => ?_
    rcases not_and_or.1 hz with h | h <;> rw [not_lt] at h
    · exact .inl (h.trans_lt (by norm_num))
    · exact .inr (lt_of_lt_of_le (by norm_num) h)
  have hfU : ContDiffOn ℝ ∞ (f ∘ rest) ({z : ℝ | z < 1 / 3} ∪ {z | 2 / 3 < z}) := by
    refine contDiffOn_pi.2 fun q => ContDiffOn.union_of_isOpen ?_ ?_ hU₁ hU₂
    · exact (contDiffOn_const (c := (q : ℂ))).congr fun z hz => by
        simp only [Function.comp_apply, rest_of_le (le_of_lt hz), e₀]
    · exact (contDiffOn_const (c := (q : ℂ))).congr fun z hz => by
        simp only [Function.comp_apply, rest_of_ge (le_of_lt hz), e₁]
  obtain ⟨g, hg, hgA, hgV⟩ := exists_smooth (isOpen_places hC) (isCompact_range hf) hfV
    (hf.comp continuous_rest) (fun _ => mem_range_self _)
    (isOpen_Ioo (a := (0 : ℝ)) (b := 1)).isClosed_compl hAU hfU
  have hends : ∀ z ∉ Ioo (0 : ℝ) 1, f (rest z) = fun q : S => (q : ℂ) := fun z hz => by
    rcases not_and_or.1 hz with h | h <;> rw [not_lt] at h
    · rw [rest_of_le (h.trans (by norm_num))]
      exact funext e₀
    · rw [rest_of_ge (le_trans (by norm_num) h)]
      exact funext e₁
  have hγ : IsTracks C S (tracks g) := isTracks_tracks (fun q => contDiff_pi.1 hg q)
    (fun z => hgV _ (right_mem_segment ℝ _ _)) fun z hz q =>
      (congrFun (hgA hz) q).trans (congrFun (hends z hz) q)
  let c : I × I → S → ℂ := fun p => AffineMap.lineMap (f (rest p.2)) (g p.2) (p.1 : ℝ)
  have hcV : ∀ p, c p ∈ places C S := fun p => hgV _ (by
    rw [segment_eq_image_lineMap]
    exact mem_image_of_mem _ p.1.2)
  have hc : Continuous c := by
    have h₁ : Continuous fun p : I × I => f (rest p.2) :=
      hf.comp (continuous_rest.comp (continuous_subtype_val.comp continuous_snd))
    have h₂ : Continuous fun p : I × I => g p.2 :=
      hg.continuous.comp (continuous_subtype_val.comp continuous_snd)
    have h₃ : Continuous fun p : I × I => (p.1 : ℝ) := by fun_prop
    simp only [c, AffineMap.lineMap_apply_module]
    exact ((continuous_const.sub h₃).smul h₁).add (h₃.smul h₂)
  have hc₁ : ∀ s, ∀ t : I, (t : ℝ) ∉ Ioo (0 : ℝ) 1 → ∀ q, c (s, t) q = q := fun s t ht q => by
    simp only [c, hgA ht, Function.comp_apply, hends t ht, AffineMap.lineMap_same_apply]
  let b : I → SurfaceBraid (embeddingOfSubset S C hS) := fun s =>
    { perm := 1
      strand := fun q =>
        { toFun := fun t => ⟨c (s, t) q, (hcV _).1 q⟩
          continuous_toFun := ((continuous_apply q).comp (hc.comp (by fun_prop))).subtype_mk _
          source' := Subtype.ext (hc₁ s 0 (by simp) q)
          target' := Subtype.ext (hc₁ s 1 (by simp) q) }
      injective := fun t q q' e => (hcV (s, t)).2 (congrArg Subtype.val e) }
  refine ⟨tracks g, hγ, SurfaceBraid.Homotopic.trans (β := b 0) (.symm ⟨b, fun q => ?_, rfl, ?_⟩)
    (SurfaceBraid.homotopic_of_reparam (fun t => rest t)
      (continuous_rest.comp continuous_subtype_val) ?_ ?_ fun q t => ?_)⟩
  · exact ((continuous_apply q).comp hc).subtype_mk _
  · refine SurfaceBraid.ext fun q t => Subtype.ext ?_
    show c (1, t) q = tracks g q t
    simp [c, tracks_coe]
  · exact rest_of_le (by simp)
  · exact rest_of_ge (by simp; norm_num)
  · refine Subtype.ext ?_
    show c (0, t) q = f (rest t) q
    simp [c]

/-- **Smooth motions are pure braids.** For finitely many points of an open region of the plane the
homotopy classes of tracks are the pure braids. -/
def equivPure : TrackGroup hS ≃* SurfaceBraidGroup.pure (embeddingOfSubset S C hS) :=
  .ofBijective ((toBraidGroup hS).codRestrict _ (toBraidGroup_mem hS)) <| by
    constructor
    · intro x y h
      obtain ⟨γ, hγ, rfl⟩ := TrackGroup.exists_mk x
      obtain ⟨δ, hδ, rfl⟩ := TrackGroup.exists_mk y
      exact (TrackGroup.mk_eq_mk _ _).2 (homotopic_of_braid hS hC
        (Quotient.exact (congrArg Subtype.val h)))
    · rintro ⟨⟨β⟩, hβ⟩
      obtain ⟨γ, hγ, h⟩ := exists_homotopic hS hC β hβ
      exact ⟨TrackGroup.mk hγ, Subtype.ext (Quotient.sound h)⟩

/-- The isomorphism takes the class of tracks to the class of their braid. -/
theorem equivPure_mk (hγ : IsTracks C S γ) :
    (equivPure hS hC (TrackGroup.mk hγ) : SurfaceBraidGroup (embeddingOfSubset S C hS)) =
      SurfaceBraidGroup.mk (braid hS hγ) :=
  rfl

end Published3.Links.PureMotions
