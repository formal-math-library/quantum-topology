/-
The product of a coloured surface with an interval, as a coloured cobordism.
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Cobordism
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.PostColours

/-!
# The cylinder over a coloured surface

## Main definitions

* `ColouredSurface.cylinder`: the product of a coloured surface with `[0, 1]`, with a segment over
  every marked point.

## Main results

* `ColouredSurface.Projects.colour_eq`, `ColouredSurface.Projects.iso_heq`: its colours are those of
  the projections to the surface.
* `ColouredSurface.cylinder_arc_eq`, `ColouredSurface.cylinder_framing_eq`,
  `ColouredSurface.cylinder_mapClass_eq`: its arcs, their framing and its homotopy class.
-/

open Set Filter CategoryTheory TensorCat HQFT
open scoped Manifold ContDiff Topology

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

theorem eqToIso_trans_of_heq {C : Type*} [Category* C] {F : C ⥤ C} {A A' B B' : C}
    (hA : A = A') (hB : B = B') {f : A' ≅ F.obj B'} {g : A ≅ F.obj B} (h : f ≍ g) :
    eqToIso hA ≪≫ f = g ≪≫ F.mapIso (eqToIso hB) := by
  subst hA hB
  obtain rfl := eq_of_heq h
  ext
  simp

namespace MarkedSurface

variable {M : MarkedSurface X x} {p : M.Point} {a : M.marks}

section Track

variable {s ε : ℝ} (hs : IsSmall a s) (hε : ε ∈ Ioo 0 s)

/-- A path that arrives in a marked point has the track of a path to the pushed point, if both run
together until they are close to the marked point, on the side of its direction. -/
theorem ofPath_eq_track {γ : M.Arrival p a} {ρ : Path p.1 (pushed hs hε)} {t₀ : unitInterval}
    (ht₀ : t₀ < 1) (h : ∀ t ≤ t₀, (ρ t : M.M) = γ.1 t)
    (hρ : ∀ t ≥ t₀, (ρ t : M.M) ∈ sector (M.direction a) 0 s)
    (hγ : ∀ t ≥ t₀, t < 1 → γ.1 t ∈ sector (M.direction a) 0 s) :
    Track.ofPath hs hε (.mk ρ) = γ.track := by
  have h₀ : 0 ≤ (t₀ : ℝ) := t₀.2.1
  have h₁ : (t₀ : ℝ) < 1 := ht₀
  let c : ℝ := 2 * (1 - t₀) / (2 - t₀)
  have hc : c * (2 - t₀) = 2 * (1 - t₀) := div_mul_cancel₀ _ (by linarith)
  have hc₀ : 0 < c := div_pos (by linarith) (by linarith)
  have hc₁ : c ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  -- `γ` is run through so that it keeps pace with the path to the pushed point
  let θ : C(unitInterval, unitInterval) := ⟨fun t => ⟨min (2 * t) (1 - c * (1 - t)),
    le_min (by linarith [t.2.1]) (by nlinarith [t.2.1, t.2.2]),
    (min_le_right _ _).trans (by nlinarith [t.2.1, t.2.2])⟩, by fun_prop⟩
  have hθ : ∀ t : unitInterval, (θ t : ℝ) = min (2 * (t : ℝ)) (1 - c * (1 - t)) :=
    fun _ => rfl
  have hθ₁ : ∀ t : unitInterval, (t : ℝ) ≤ t₀ / 2 → (θ t : ℝ) = 2 * t := fun t ht =>
    (hθ t).trans (min_eq_left (by nlinarith))
  have hθ₂ : ∀ t : unitInterval, (t₀ / 2 : ℝ) ≤ t → (θ t : ℝ) = 1 - c * (1 - t) := fun t ht =>
    (hθ t).trans (min_eq_right (by nlinarith))
  have half : ((t₀ : ℝ) / 2) ∈ unitInterval := ⟨by linarith, by linarith⟩
  have e₀ : θ 0 = 0 := Subtype.ext ((hθ₁ 0 half.1).trans (mul_zero 2))
  have e₁ : ∀ t, θ t = 1 ↔ t = 1 := fun t => by
    refine ⟨fun ht => Subtype.ext (le_antisymm t.2.2 ?_), ?_⟩
    · have ht' : (1 : ℝ) ≤ 1 - c * (1 - t) :=
        (congrArg Subtype.val ht).symm.le.trans (min_le_right _ _)
      change (1 : ℝ) ≤ t
      nlinarith
    · rintro rfl
      refine Subtype.ext ((hθ₂ 1 (by change (t₀ / 2 : ℝ) ≤ 1; linarith)).trans ?_)
      simp
  refine (Quot.sound ?_).trans (Quot.sound (γ.homotopic_reparam θ e₀ e₁)).symm
  refine Arrival.homotopic_of_mem_sector hs (κ := 0) le_rfl (u := ⟨_, half⟩) (fun t ht => ?_)
    (fun t ht ht' => ?_) fun t ht ht' => ?_
  · have h₂ : (t : ℝ) ≤ t₀ / 2 := ht
    refine (Path.trans_apply _ _ _).trans ((dif_pos (by linarith)).trans ?_)
    refine (h _ (Subtype.coe_le_coe.1 (by change 2 * (t : ℝ) ≤ t₀; linarith))).trans ?_
    exact congrArg γ.1 (Subtype.ext (hθ₁ t h₂).symm)
  · have h₂ : (t₀ / 2 : ℝ) ≤ t := ht
    have h₃ : (t : ℝ) < 1 := ht'
    refine (congrArg (· ∈ sector (M.direction a) 0 s) (Path.trans_apply _ _ _)).mpr ?_
    split_ifs with h₄
    · exact hρ _ (Subtype.coe_le_coe.1 (by change (t₀ : ℝ) ≤ 2 * t; linarith))
    · exact tail_mem hs hε one_pos (Subtype.coe_lt_coe.1 (by change 2 * (t : ℝ) - 1 < 1; linarith))
  · have h₂ : (t₀ / 2 : ℝ) ≤ t := ht
    have h₃ : (t : ℝ) < 1 := ht'
    refine hγ _ (Subtype.coe_le_coe.1 ?_) (Subtype.coe_lt_coe.1 ?_) <;> rw [hθ₂ t h₂]
    · nlinarith
    · change 1 - c * (1 - (t : ℝ)) < 1
      nlinarith

end Track

variable {r : M.marks → ℝ} (hr : M.AreSizes r) {n : ℕ} (e : M.marks ≃ Fin n)

theorem tile_mem_sector {s : ℝ} (hs : IsSmall a s) {q : ℝ × ℝ} (hq : q ∈ Icc 0 1 ×ˢ Icc (-1) 1)
    (hz : 0 < q.2) : tile a s q ∈ sector (M.direction a) 0 s := by
  have hq' := subset_patch (a := a) hs.1 hq
  have h := extChartAt_tile hs hq'
  refine ⟨(extChartAt (𝓡 2) (a : M.M)).map_target (tile_mem hs hq'), ?_⟩
  rw [h, add_sub_cancel_left]
  refine ⟨hq', ?_⟩
  have hu : inner ℝ (axis (M.direction a)) (rot (Real.pi / 2) (axis (M.direction a))) = 0 := by
    simp [rot, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  rw [place_apply, inner_sub_right, inner_smul_right, inner_smul_right, inner_smul_right,
    inner_smul_right, real_inner_self_eq_norm_sq, norm_axis, hu]
  have := mul_pos hz (half_pos hs.1)
  simpa using this

/-- Above a segment are points over the part of its square on the side of the direction. -/
theorem above_subset {i : Fin n} {w : M.bare.cylinderCobordism.W}
    (hw : w ∈ (posts hr e).above (.inl i)) :
    (pair (M := M.bare) w).2 ∈ sector (M.direction (e.symm i)) 0 (r (e.symm i)) := by
  obtain ⟨p, ⟨hp, hz⟩, rfl⟩ := hw
  exact tile_mem_sector (hr.1 _) (q := (p.1, p.2.2)) ⟨hp.1, hp.2.2⟩ hz

theorem hasMFDerivAt_tile_half {s : ℝ} (hs : IsSmall a s) :
    MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (fun z => tile a s (1 / 2, z)) 0 ∧
    (show EuclideanSpace ℝ (Fin 2) from
      mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun z => tile a s (1 / 2, z)) 0 1) = (s / 2) • axis (M.direction a) := by
  have hc : ((1 / 2 : ℝ), (0 : ℝ)) ∈ patch a s := subset_patch hs.1 ⟨by norm_num, by norm_num⟩
  have hj : HasFDerivAt (fun z : ℝ => ((1 / 2 : ℝ), z)) (ContinuousLinearMap.inr ℝ ℝ ℝ) 0 :=
    (hasFDerivAt_const (1 / 2 : ℝ) (0 : ℝ)).prodMk (hasFDerivAt_id 0)
  have ht : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (tile a s) (1 / 2, 0) :=
    ((contMDiffOn_tile hs).contMDiffAt (isOpen_patch.mem_nhds hc)).mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply (f := fun z : ℝ => ((1 / 2 : ℝ), z)) (0 : ℝ) ht
    hj.hasMFDerivAt.mdifferentiableAt (1 : ℝ)
  refine ⟨ht.comp (f := fun z : ℝ => ((1 / 2 : ℝ), z)) (0 : ℝ) hj.hasMFDerivAt.mdifferentiableAt,
    h.trans ((DFunLike.congr_fun (mfderiv_tile_centre hs) _).trans
      ((congrArg (place a s) (DFunLike.congr_fun hj.hasMFDerivAt.mfderiv (1 : ℝ))).trans ?_))⟩
  change place a s (0, 1) = _
  simp [place_apply]

theorem axis_eq {s : ℝ} (hs : 0 < s) : ∃ c > (0 : ℝ), (s / 2) • axis (M.direction a) =
    c • (show EuclideanSpace ℝ (Fin 2) from (M.direction a).someVector) :=
  ⟨s / 2 * ‖(show EuclideanSpace ℝ (Fin 2) from (M.direction a).someVector)‖⁻¹,
    mul_pos (half_pos hs) (inv_pos.2 (norm_pos_iff.2 (M.direction a).someVector_ne_zero)),
    smul_smul _ _ _⟩

theorem sameRay_axis {s : ℝ} (hs : 0 < s) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E) :
    SameRay ℝ (L (M.direction a).someVector) (L ((s / 2) • axis (M.direction a))) := by
  obtain ⟨c, hc, h⟩ := axis_eq (a := a) hs
  rw [h, map_smul]
  exact SameRay.sameRay_pos_smul_right _ hc

theorem velocity_slice {s : ℝ} (hs : IsSmall a s) (t : Icc (0 : ℝ) 1) :
    velocity (W := M.bare.cylinderCobordism.toCobordism)
      (fun z => M.bare.slice t (tile a s (1 / 2, z))) =
      (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) from
        mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (M.bare.slice t) (a : M.M)) ((s / 2) • axis (M.direction a)) := by
  obtain ⟨hd, hv⟩ := hasMFDerivAt_tile_half hs
  have h := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2) (I'' := 𝓡∂ (2 + 1)) (M' := M.bare.M)
    (f := fun z => tile a s (1 / 2, z)) (g := M.bare.slice t) (0 : ℝ)
    ((M.bare.contMDiff_slice t).mdifferentiableAt (by simp)) hd (1 : ℝ)
  exact h.trans ((DFunLike.congr_fun (M.bare.mfderiv_slice t _) _).trans ((congrArg _ hv).trans
    (DFunLike.congr_fun (M.bare.mfderiv_slice t (a : M.M)) _).symm))

variable (M)

/-- The identification of a surface with an end of its cylinder. -/
def endDiffeomorph : ∀ o : Bool,
    M.M ≃ₘ⟮𝓡 2, 𝓡 2⟯ (endSurface M.bare.cylinderCobordism.toCobordism o).M
  | false => .refl (𝓡 2) M.M ∞
  | true => .refl (𝓡 2) M.M ∞

theorem endIncl_endDiffeomorph (o : Bool) :
    (fun m => endIncl M.bare.cylinderCobordism.toCobordism o (M.endDiffeomorph o m)) =
      M.bare.slice (bif o then ⊤ else ⊥) := by
  cases o <;> rfl

end MarkedSurface

open MarkedSurface

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredSurface

variable (M : ColouredSurface S φ) {r : M.marks → ℝ} (hr : M.AreSizes r) {n : ℕ}
  (e : M.marks ≃ Fin n)

/-- The cylinder over a coloured surface, as a coloured `G`-graph. -/
def cylinderGraph : ColouredXGraph S φ where
  toXGraph := postGraph hr e
  colouring := M.postColouring hr e

/-- `γ` is the projection of the track `τ` of a segment: it runs along the projection until `τ` is
above the segment, and both stay above the segment from then on. -/
def Projects {i : Fin n} {q : (M.cylinderGraph hr e).Point}
    (τ : (M.cylinderGraph hr e).Track q (.inl i)) {p : M.Point} {a : M.marks} (γ : M.Track p a) :
    Prop :=
  ∃ (δ' : Path q.1 ((M.cylinderGraph hr e).graph.copy (.inl i))) (δ : M.Arrival p a), ∃ t₀ < 1,
    .mk δ' = τ ∧ δ.track = γ ∧ (∀ t ≤ t₀, (pair (M := M.bare) (δ' t).1).2 = δ.1 t) ∧
    ∀ t ≥ t₀, (δ' t).1 ∈ (M.cylinderGraph hr e).graph.above (.inl i) ∧
      (t < 1 → ∃ w ∈ (M.cylinderGraph hr e).graph.above (.inl i),
        (pair (M := M.bare) w).2 = δ.1 t)

variable {M hr e}

theorem Projects.eq {i : Fin n} {q : (M.cylinderGraph hr e).Point}
    {τ : (M.cylinderGraph hr e).Track q (.inl i)} {p : M.Point} {γ : M.Track p (e.symm i)}
    (h : M.Projects hr e τ γ) : ∃ hp : postPoint hr e q = p,
      hp ▸ Track.ofPath (hr.1 _) (half_mem hr _) (postPath hr e τ) = γ := by
  obtain ⟨δ', δ, t₀, ht₀, rfl, rfl, h, h'⟩ := h
  obtain rfl : postPoint hr e q = p := by
    refine Subtype.ext (Subtype.ext ?_)
    have := h 0 t₀.2.1
    rw [δ'.source, δ.1.source] at this
    exact this
  refine ⟨rfl, ofPath_eq_track (hr.1 _) (half_mem hr _) ht₀ h (fun t ht => ?_) fun t ht ht₁ => ?_⟩
  · exact above_subset hr e (h' t ht).1
  · obtain ⟨w, hw, hw'⟩ := (h' t ht).2 ht₁
    exact hw' ▸ above_subset hr e hw

/-- A track of a segment has the colour of its projection. -/
theorem Projects.colour_eq {i : Fin n} {a : M.marks} (hi : e.symm i = a)
    {q : (M.cylinderGraph hr e).Point} {τ : (M.cylinderGraph hr e).Track q (.inl i)} {p : M.Point}
    {γ : M.Track p a} (h : M.Projects hr e τ γ) :
    (M.cylinderGraph hr e).colouring.colour τ = M.colour γ := by
  subst hi
  obtain ⟨rfl, rfl⟩ := h.eq
  rfl

omit [RightRigidCategory C] in
theorem isoAlong_heq {a : M.marks} {s ε : ℝ} (hs : IsSmall a s) (hε : ε ∈ Ioo 0 s)
    {p₁ p₂ p : M.Point} (e₁ : p₁ = p) (e₂ : p₂ = p) {β' : Path.Homotopic.Quotient p₁.1 p₂.1}
    {δ : Path.Homotopic.Quotient p₂.1 (pushed hs hε)}
    {δ' : Path.Homotopic.Quotient p₁.1 (pushed hs hε)} {β : M.Loop p} (hβ : β' ≍ β)
    {γ γ' : M.Track p a} (hγ : e₂ ▸ Track.ofPath hs hε δ = γ) (hγ' : e₁ ▸ Track.ofPath hs hε δ' = γ')
    {b : G} (h hb h' hb') : isoAlong hs hε β' δ δ' h b hb ≍ M.iso β γ γ' h' b hb' := by
  subst e₁ e₂
  obtain rfl := eq_of_heq hβ
  subst hγ hγ'
  rfl

/-- The isomorphisms of the colours of tracks of segments are those of their projections. -/
theorem Projects.iso_heq {i : Fin n} {a : M.marks} (hi : e.symm i = a)
    {q q' : (M.cylinderGraph hr e).Point} {p : M.Point} {δ' : Path q.1 q'.1} {δ : Path p.1 p.1}
    (hδ : ∀ t, (pair (M := M.bare) (δ' t).1).2 = (δ t : M.M))
    {τ : (M.cylinderGraph hr e).Track q' (.inl i)} {γ : M.Track p a} (h : M.Projects hr e τ γ)
    {τ' : (M.cylinderGraph hr e).Track q (.inl i)} {γ' : M.Track p a}
    (h' : M.Projects hr e τ' γ') {b : G} (hτ hb hγ hb') :
    (M.cylinderGraph hr e).colouring.iso (.mk δ') τ τ' hτ b hb ≍ M.iso (.mk δ) γ γ' hγ b hb' := by
  subst hi
  obtain ⟨h₁, h₂⟩ := h.eq
  obtain ⟨h₁', h₂'⟩ := h'.eq
  exact isoAlong_heq (hr.1 _) (half_mem hr _) h₁' h₁
    (Path.Homotopic.hpath_hext (p₁ := δ'.map (postProj hr e).continuous) fun t => Subtype.ext (hδ t))
    h₂ h₂' _ _ _ _

variable (M hr e)

theorem rise_cylinderGraph (a : M.marks) (q : ℝ × ℝ) (z : ℝ) :
    (M.cylinderGraph hr e).graph.rise (.inl (e a)) q z =
      M.bare.slice (projIcc 0 1 zero_le_one (turned (M.sign a) q.2)) (tile a (r a) (q.1, z)) :=
  congrArg (fun a => boxOver M.bare (M.sign a) (tile a (r a)) (q.1, q.2, z)) (e.symm_apply_apply a)

theorem rise_end (o : Bool) (a : M.marks) (z : ℝ) :
    (M.cylinderGraph hr e).graph.rise (.inl (e a)) (1 / 2, RibbonGraphB.level (M.sign a == o)) z =
      M.bare.slice (bif o then ⊤ else ⊥) (tile a (r a) (1 / 2, z)) := by
  rw [rise_cylinderGraph, turned_level]
  refine congrArg (M.bare.slice · _) ?_
  cases o <;> cases M.sign a
  exacts [projIcc_left zero_le_one, projIcc_left zero_le_one, projIcc_right zero_le_one,
    projIcc_right zero_le_one]

variable {M hr e}

/-- A track in an end of the cylinder is a projection of the track that it determines. -/
theorem projects_of_mapsTrack {o : Bool} {i : Fin n} {q : (M.cylinderGraph hr e).Point}
    {τ : (M.cylinderGraph hr e).Track q (.inl i)} {p : M.Point} {a : M.marks} {γ : M.Track p a}
    (h : MapsTrack (P := (M.cylinderGraph hr e).toXGraph)
      (fun m => endIncl M.bare.cylinderCobordism.toCobordism o (M.endDiffeomorph o m)) γ τ) :
    M.Projects hr e τ γ := by
  obtain ⟨δ, δ', t₀, ht₀, hδ, hδ', h, h'⟩ := h
  rw [endIncl_endDiffeomorph] at h h'
  refine ⟨δ', δ, t₀, ht₀, hδ', hδ, fun t ht => ?_,
    fun t ht => ⟨(h' t ht).1, fun ht₁ => ⟨_, (h' t ht).2 ht₁, rfl⟩⟩⟩
  rw [h t ht]
  rfl

variable (M hr e)

/-- The identification of a coloured surface with an end of its cylinder. -/
def cylinderEnd (o : Bool) : M.EndIso (M.cylinderGraph hr e) o where
  toDiffeomorph := M.endDiffeomorph o
  isPreserving := by cases o <;> exact M.orientation.isPreserving_id
  image_basepoints := by cases o <;> exact image_id _
  mem_marks m := by cases o <;> exact mem_support_posts hr e
  tip a := (e a, M.sign a == o)
  apply_mark a := (congrFun (M.endIncl_endDiffeomorph o) a).trans
    ((congrArg (M.bare.slice _) tile_centre.symm).trans (M.rise_end hr e o a 0).symm)
  direction_eq a := by
    have h := (congrArg (velocity (W := M.bare.cylinderCobordism.toCobordism))
      (funext (M.rise_end hr e o a))).trans (velocity_slice (hr.1 a) (bif o then ⊤ else ⊥))
    have h' := congrArg (fun f : M.M → M.bare.cylinderCobordism.W =>
      (show EuclideanSpace ℝ (Fin (2 + 1)) from mfderiv (𝓡 2) (𝓡∂ (2 + 1)) f (a : M.M)
        (M.direction a).someVector)) (M.endIncl_endDiffeomorph o)
    have key : ∀ {v w v' w' : EuclideanSpace ℝ (Fin (2 + 1))}, v = v' → w = w' → SameRay ℝ v' w' →
        SameRay ℝ v w := by
      rintro _ _ _ _ rfl rfl h
      exact h
    exact key h' h (sameRay_axis (hr.1 a).1 _)
  sign_eq a := by cases o <;> cases M.sign a <;> rfl
  mapClass_eq := by
    obtain ⟨g, hg⟩ : ∃ g, BasedMap.HomotopyClass.mk g = M.mapClass := Quotient.exists_rep _
    refine ⟨⟨g, hg⟩, .comap (postProj hr e) (fun w hw => postProj_mem hr e w hw) ⟨g, hg⟩,
      fun m w hw => congrArg g.1 (Subtype.ext ?_)⟩
    have := hw.trans (congrFun (M.endIncl_endDiffeomorph o) m)
    exact (congrArg (fun w => (pair (M := M.bare) w).2) this).symm
  colourIso {_ _ a} γ τ h :=
    eqToIso ((projects_of_mapsTrack h).colour_eq (e.symm_apply_apply a)).symm
  colourIso_comp {p q a} β β' hβ γ γ' τ τ' hγ hτ h h' b hb hb' := by
    obtain ⟨δ, δ', rfl, rfl, hδ⟩ := hβ
    have hδ' : ∀ t, (pair (M := M.bare) (δ' t).1).2 = (δ t : M.M) := fun t => congrArg
      (fun w => (pair (M := M.bare) w).2) ((hδ t).trans (congrFun (M.endIncl_endDiffeomorph o) _))
    exact eqToIso_trans_of_heq _ _ (Projects.iso_heq (e.symm_apply_apply a) hδ'
      (projects_of_mapsTrack h) (projects_of_mapsTrack h') hτ hb' hγ hb)

/-- The cylinder over a coloured surface. -/
def cylinder : ColouredCobordism M M where
  toColouredXGraph := M.cylinderGraph hr e
  source := M.cylinderEnd hr e false
  target := M.cylinderEnd hr e true

/-- The product structure. -/
def product : (M.M × unitInterval) ≃ₘ⟮(𝓡 2).prod (𝓡∂ 1), 𝓡∂ (2 + 1)⟯ (M.cylinder hr e).space.W :=
  M.bare.cylinderData.toDiffeomorph

theorem cylinder_arc_eq (a : M.marks) (t : unitInterval) :
    (M.cylinder hr e).graph.rise (.inl (e a)) (1 / 2, t) 0 =
      M.product hr e (a, if M.sign a then t else unitInterval.symm t) := by
  refine (M.rise_cylinderGraph hr e a (1 / 2, t) 0).trans
    (congrArg₂ M.bare.slice (Subtype.ext ?_) tile_centre)
  refine (congrArg Subtype.val (projIcc_of_mem _ (turned_mem t.2))).trans ?_
  cases M.sign a <;> rfl

theorem cylinder_framing_eq (a : M.marks) (t : ℝ) : ∃ c > (0 : ℝ), mfderiv 𝓘(ℝ, ℝ) (𝓡 2)
    (fun z => ((M.product hr e).symm ((M.cylinder hr e).graph.rise (.inl (e a)) (1 / 2, t) z)).1)
      0 1 = c • (M.direction a).someVector := by
  obtain ⟨c, hc, h⟩ := axis_eq (a := a) (hr.1 a).1
  have h' := congrArg (fun f : ℝ → M.M =>
    (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ, ℝ) (𝓡 2) f 0 (1 : ℝ)))
      (funext fun z => congrArg (fun w => ((M.product hr e).symm w).1)
        (M.rise_cylinderGraph hr e a (1 / 2, t) z))
  exact ⟨c, hc, h'.trans ((hasMFDerivAt_tile_half (hr.1 a)).2.trans h)⟩

theorem cylinder_mapClass_eq : ∃ (g : M.mapClass.Rep) (h : (M.cylinder hr e).mapClass.Rep),
    ∀ (m : ↥M.marksᶜ) t (w : ↥(M.cylinder hr e).graph.supportᶜ),
      (w : (M.cylinder hr e).space.W) = M.product hr e (m.1, t) → h.1.1 w = g.1.1 m := by
  obtain ⟨g, hg⟩ : ∃ g, BasedMap.HomotopyClass.mk g = M.mapClass := Quotient.exists_rep _
  refine ⟨⟨g, hg⟩, .comap (postProj hr e) (fun w hw => postProj_mem hr e w hw) ⟨g, hg⟩,
    fun m t w hw => congrArg g.1 (Subtype.ext ?_)⟩
  exact congrArg (fun w => (pair (M := M.bare) w).2) hw

end ColouredSurface

end FurtherTheory.GraphHQFT
