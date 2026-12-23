/-
Charts of a framed surface of four-space, and the motions that they give.
-/
import Canon.Lemmas.Lasagna.DotSlide.SheetMove
import Canon.Lemmas.Lasagna.GlTwo.Coned.Coordinates
import Canon.Lemmas.Lasagna.TwoHandle.FramesAt
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.SupportedFamilyConj

/-!
# Sheet charts

Near each of its interior points a framed surface of `ℝ⁴` is, in suitable positive coordinates,
the plane `x₂ = x₃ = 0` with its orientation and a field which is a positive multiple of `e₂`
modulo the plane.  A sheet family in such coordinates gives a slide: a diffeomorphism supported
away from the boundary which keeps points and positive bases of the surface and carries its field
to a positive multiple of itself modulo the tangent planes.

## Main definitions and results

* `Lasagna.DotSlide.tangentPlane`, `Lasagna.DotSlide.IsPositiveNormal`: vectors along a surface.
* `Lasagna.DotSlide.IsSheetChart`: the charts; `Lasagna.DotSlide.exists_sheetChart`: they exist.
* `Lasagna.DotSlide.IsSlide`: slides; `Lasagna.DotSlide.IsSheetChart.exists_slide`: they exist.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Metric

noncomputable section

namespace Lasagna.DotSlide

/-- A surface of `ℝ⁴`. -/
abbrev SurfaceInSpace : Type _ := Surface (𝓡 4) Space

/-- The span of the positive bases of a surface at a point: its tangent plane. -/
def tangentPlane (S : SurfaceInSpace) (x : Space) : Submodule ℝ Space :=
  Submodule.span ℝ {v | ∃ q ∈ S.frames, q.1.proj = x ∧ ((q.1.2 : Space) = v ∨ (q.2.2 : Space) = v)}

/-- The vector `v` at `x` is a positive multiple of the framing modulo the tangent plane. -/
def IsPositiveNormal (S : SurfaceInSpace) (x v : Space) : Prop :=
  ∀ w : Space, (⟨x, w⟩ : TangentBundle (𝓡 4) Space) ∈ S.normal →
    ∃ c : ℝ, 0 < c ∧ v - c • w ∈ tangentPlane S x

/-- The two vectors of a positive basis have one foot. -/
theorem proj_snd_of_mem_frames {S : SurfaceInSpace}
    {q : TangentBundle (𝓡 4) Space × TangentBundle (𝓡 4) Space} (hq : q ∈ S.frames) :
    q.2.proj = q.1.proj := by
  obtain ⟨X, _, _, _, _, _, oX, j, ν, -, -, -, -, -, -, -, -, hf, -⟩ := S.exists_parametrization'
  rw [hf] at hq
  obtain ⟨s, b, -, rfl⟩ := hq
  rfl

/-- The framing has one vector at each point. -/
theorem normal_unique {S : SurfaceInSpace} {v w : TangentBundle (𝓡 4) Space} (hv : v ∈ S.normal)
    (hw : w ∈ S.normal) (h : v.proj = w.proj) : v = w := by
  obtain ⟨X, _, _, _, _, _, oX, j, ν, -, hj, -, -, hνp, -, -, -, -, hn⟩ :=
    S.exists_parametrization'
  rw [hn] at hv hw
  obtain ⟨s, rfl⟩ := hv
  obtain ⟨s', rfl⟩ := hw
  rw [hνp, hνp] at h
  rw [hj h]

/-- The framing at a point of the surface. -/
theorem exists_normal_at {S : SurfaceInSpace} {x : Space} (hx : x ∈ S.carrier) :
    ∃ w : Space, (⟨x, w⟩ : TangentBundle (𝓡 4) Space) ∈ S.normal := by
  obtain ⟨X, _, _, _, _, _, oX, j, ν, -, -, -, -, hνp, -, hc, -, -, hn⟩ :=
    S.exists_parametrization'
  rw [hc] at hx
  obtain ⟨s, rfl⟩ := hx
  exact ⟨(ν s).2, hn ▸ ⟨s, Bundle.TotalSpace.ext (hνp s) HEq.rfl⟩⟩

/-- At a point with a positive basis the tangent plane is the span of its two vectors. -/
theorem tangentPlane_eq_span {S : SurfaceInSpace}
    {q : TangentBundle (𝓡 4) Space × TangentBundle (𝓡 4) Space} (hq : q ∈ S.frames) :
    tangentPlane S q.1.proj =
      Submodule.span ℝ ({(q.1.2 : Space), (q.2.2 : Space)} : Set Space) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro v ⟨p, hp, hpq, hv⟩
    obtain ⟨X, _, _, _, _, _, oX, j, ν, -, hj, -, -, -, -, -, -, hf, -⟩ :=
      S.exists_parametrization'
    rw [hf] at hp hq
    obtain ⟨s, b, -, rfl⟩ := hq
    obtain ⟨s', b', -, rfl⟩ := hp
    obtain rfl : s' = s := hj hpq
    set D : TangentSpace (𝓡∂ 2) s' →ₗ[ℝ] Space := (mfderiv (𝓡∂ 2) (𝓡 4) j s').toLinearMap
    have hD : ∀ u, D u ∈ Submodule.span ℝ ({D (b 0), D (b 1)} : Set Space) := fun u => by
      refine Submodule.mem_span_pair.2 ⟨b.repr u 0, b.repr u 1, ?_⟩
      conv_rhs => rw [← b.sum_repr u]
      rw [Fin.sum_univ_two, map_add, map_smul, map_smul]
    rcases hv with rfl | rfl
    · exact hD (b' 0)
    · exact hD (b' 1)
  · rintro v (rfl | rfl)
    · exact Submodule.subset_span ⟨q, hq, rfl, Or.inl rfl⟩
    · exact Submodule.subset_span ⟨q, hq, rfl, Or.inr rfl⟩

/-- A **sheet chart**: positive coordinates inside `O` in which the surface is the plane, with
its orientation and with a field which is positive in them. -/
structure IsSheetChart (S : SurfaceInSpace) (O : Set Space) (Ψ : Space → Space) (W : Set Space) :
    Prop where
  /-- The domain is open. -/
  isOpen : IsOpen W
  /-- The chart is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ Ψ W
  /-- The chart is injective. -/
  injOn : InjOn Ψ W
  /-- The differentials are bijective. -/
  bijective_fderiv : ∀ x ∈ W, Bijective (fderiv ℝ Ψ x)
  /-- The chart is positive. -/
  det_pos : ∀ x ∈ W, 0 < (fderiv ℝ Ψ x).det
  /-- The chart lies in `O`. -/
  mapsTo : MapsTo Ψ W O
  /-- The points of the surface. -/
  mem_iff : ∀ x ∈ W, Ψ x ∈ S.carrier ↔ x ∈ flatPlane
  /-- Its positive bases. -/
  frames_iff : ∀ x ∈ W, x ∈ flatPlane → ∀ v w : Space,
    ((⟨Ψ x, v⟩, ⟨Ψ x, w⟩) : TangentBundle (𝓡 4) Space × TangentBundle (𝓡 4) Space) ∈ S.frames ↔
      ∃ a ∈ flatPlane, ∃ b ∈ flatPlane,
        fderiv ℝ Ψ x a = v ∧ fderiv ℝ Ψ x b = w ∧ 0 < planeDet a b
  /-- Its framing. -/
  normal : ∀ x ∈ W, x ∈ flatPlane → ∃ u : Space, u 3 = 0 ∧ 0 < u 2 ∧
    (⟨Ψ x, fderiv ℝ Ψ x u⟩ : TangentBundle (𝓡 4) Space) ∈ S.normal

namespace IsSheetChart

variable {S : SurfaceInSpace} {O : Set Space} {Ψ : Space → Space} {W : Set Space}

/-- A smaller open domain. -/
theorem mono (h : IsSheetChart S O Ψ W) {W' : Set Space} (hW' : IsOpen W') (hsub : W' ⊆ W) :
    IsSheetChart S O Ψ W' :=
  ⟨hW', h.contDiffOn.mono hsub, h.injOn.mono hsub, fun x hx => h.bijective_fderiv x (hsub hx),
    fun x hx => h.det_pos x (hsub hx), h.mapsTo.mono_left hsub, fun x hx => h.mem_iff x (hsub hx),
    fun x hx => h.frames_iff x (hsub hx), fun x hx => h.normal x (hsub hx)⟩

/-- The chart is differentiable. -/
theorem differentiableAt (h : IsSheetChart S O Ψ W) {x : Space} (hx : x ∈ W) :
    DifferentiableAt ℝ Ψ x :=
  (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hx)).differentiableAt (by simp)

/-- The chart seen from a shifted centre. -/
theorem shift (h : IsSheetChart S O Ψ W) {w : Space} (hw : w ∈ flatPlane) :
    IsSheetChart S O (fun x => Ψ (x + w)) ((fun x => x + w) ⁻¹' W) := by
  have hd : ∀ x, fderiv ℝ (fun y => Ψ (y + w)) x = fderiv ℝ Ψ (x + w) := fun x =>
    fderiv_comp_add_right w
  have hP : ∀ x, x + w ∈ flatPlane ↔ x ∈ flatPlane := fun x => flatPlane.add_mem_iff_left hw
  refine ⟨h.isOpen.preimage (by fun_prop), h.contDiffOn.comp (by fun_prop) (mapsTo_preimage _ _),
    fun a ha b hb e => add_right_cancel (h.injOn ha hb e), fun x hx => ?_, fun x hx => ?_,
    fun x hx => h.mapsTo hx, fun x hx => (h.mem_iff _ hx).trans (hP x), fun x hx hxP => ?_,
    fun x hx hxP => ?_⟩
  · rw [hd]; exact h.bijective_fderiv _ hx
  · rw [hd]; exact h.det_pos _ hx
  · rw [hd]; exact h.frames_iff _ hx ((hP x).2 hxP)
  · rw [hd]; exact h.normal _ hx ((hP x).2 hxP)

/-- The tangent plane in the chart. -/
theorem mem_tangentPlane (h : IsSheetChart S O Ψ W) {x a : Space} (hx : x ∈ W) (hxP : x ∈ flatPlane)
    (ha : a ∈ flatPlane) : fderiv ℝ Ψ x a ∈ tangentPlane S (Ψ x) := by
  have h0 : EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ flatPlane := by simp [mem_flatPlane]
  have h1 : EuclideanSpace.single (1 : Fin 4) (1 : ℝ) ∈ flatPlane := by simp [mem_flatPlane]
  have hq := (h.frames_iff x hx hxP _ _).2 ⟨_, h0, _, h1, rfl, rfl, by simp [planeDet]⟩
  have e := tangentPlane_eq_span hq
  rw [show tangentPlane S (Ψ x) = _ from e, eq_combination_of_mem ha, map_add, map_smul, map_smul]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (mem_insert _ _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (mem_insert_of_mem _ rfl)))

/-- Positive multiples of `e₂` modulo the plane are positive normals. -/
theorem isPositiveNormal (h : IsSheetChart S O Ψ W) {x v : Space} (hx : x ∈ W)
    (hxP : x ∈ flatPlane) (hv3 : v 3 = 0) (hv2 : 0 < v 2) :
    IsPositiveNormal S (Ψ x) (fderiv ℝ Ψ x v) := by
  intro w hw
  obtain ⟨u, hu3, hu2, hu⟩ := h.normal x hx hxP
  have e : fderiv ℝ Ψ x u = w :=
    eq_of_heq (Bundle.TotalSpace.mk.inj (normal_unique hu hw rfl)).2
  subst e
  refine ⟨v 2 / u 2, div_pos hv2 hu2, ?_⟩
  rw [← map_smul, ← map_sub]
  refine h.mem_tangentPlane hx hxP ⟨?_, ?_⟩
  · simp [div_mul_cancel₀ _ hu2.ne']
  · simp [hu3, hv3]

end IsSheetChart

/-- A **slide** of a surface inside `O`: an orientation-preserving diffeomorphism, the identity
off a compact subset of `O`, which keeps the points and positive bases of the surface and carries
its field to a positive normal. -/
structure IsSlide (S : SurfaceInSpace) (O : Set Space)
    (f : Space ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ Space) : Prop where
  /-- Support. -/
  supported : ∃ C : Set Space, IsCompact C ∧ C ⊆ O ∧ ∀ x ∉ C, f x = x
  /-- Orientation. -/
  preserves : (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) f
  /-- The points. -/
  carrier : f '' S.carrier = S.carrier
  /-- The positive bases. -/
  frames : Prod.map (tangentMap (𝓡 4) (𝓡 4) f) (tangentMap (𝓡 4) (𝓡 4) f) '' S.frames = S.frames
  /-- The field. -/
  normal : ∀ x ∈ S.carrier, ∀ v, IsPositiveNormal S x v →
    IsPositiveNormal S (f x) (fderiv ℝ f x v)

/-- The tangent map of a map of `ℝ⁴`. -/
theorem tangentMap_space (f : Space → Space) (v : TangentBundle (𝓡 4) Space) :
    tangentMap (𝓡 4) (𝓡 4) f v = ⟨f v.proj, fderiv ℝ f v.proj v.2⟩ := by
  simp only [tangentMap, mfderiv_eq_fderiv]
  rfl

/-- If a diffeomorphism keeps the points of a surface and carries positive bases to positive
bases, it carries them onto the positive bases. -/
theorem image_frames_eq {S : SurfaceInSpace} {f : Space ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ Space}
    (hc : f '' S.carrier = S.carrier)
    (h : Prod.map (tangentMap (𝓡 4) (𝓡 4) f) (tangentMap (𝓡 4) (𝓡 4) f) '' S.frames ⊆ S.frames) :
    Prod.map (tangentMap (𝓡 4) (𝓡 4) f) (tangentMap (𝓡 4) (𝓡 4) f) '' S.frames = S.frames :=
  h.antisymm fun _ hq => Surface.mem_frames_of_subset (T := S.push f) h hq
    (by show _ ∈ f '' S.carrier
        rw [hc]
        exact (S.proj_mem_carrier_of_mem_frames hq).1)

/-- Differentials of a diffeomorphism which keeps positive bases keep the tangent planes. -/
theorem map_tangentPlane_le {S : SurfaceInSpace} {f : Space ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ Space}
    (h : Prod.map (tangentMap (𝓡 4) (𝓡 4) f) (tangentMap (𝓡 4) (𝓡 4) f) '' S.frames ⊆ S.frames)
    {x v : Space} (hv : v ∈ tangentPlane S x) : fderiv ℝ f x v ∈ tangentPlane S (f x) := by
  suffices tangentPlane S x ≤ (tangentPlane S (f x)).comap (fderiv ℝ f x : Space →ₗ[ℝ] Space) from
    this hv
  refine Submodule.span_le.2 ?_
  rintro v ⟨q, hq, rfl, hqv⟩
  have hp := proj_snd_of_mem_frames hq
  have hq' := h (mem_image_of_mem _ hq)
  rw [Prod.map, tangentMap_space, tangentMap_space, hp] at hq'
  refine Submodule.subset_span ⟨_, hq', rfl, ?_⟩
  rcases hqv with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

namespace IsSlide

variable {S : SurfaceInSpace} {O : Set Space}

/-- The identity is a slide. -/
theorem refl : IsSlide S O (Diffeomorph.refl (𝓡 4) Space ∞) := by
  refine ⟨⟨∅, isCompact_empty, empty_subset _, fun _ _ => rfl⟩,
    Manifold.Orientation.preserves_diffeomorph_refl _, by simp [Diffeomorph.coe_refl],
    by simp [Diffeomorph.coe_refl, tangentMap_id, Prod.map], fun x _ v hv => ?_⟩
  simpa [Diffeomorph.coe_refl] using hv

/-- Slides compose. -/
theorem trans {f g : Space ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ Space} (hf : IsSlide S O f) (hg : IsSlide S O g) :
    IsSlide S O (f.trans g) := by
  obtain ⟨C, hC, hCO, hfC⟩ := hf.supported
  obtain ⟨C', hC', hC'O, hgC⟩ := hg.supported
  have hd : ∀ x, fderiv ℝ (f.trans g) x = (fderiv ℝ g (f x)).comp (fderiv ℝ f x) := fun x =>
    fderiv_comp x (mdifferentiableAt_iff_differentiableAt.1 (g.mdifferentiable (by simp) _))
      (mdifferentiableAt_iff_differentiableAt.1 (f.mdifferentiable (by simp) _))
  have ht : ∀ v, tangentMap (𝓡 4) (𝓡 4) (f.trans g) v =
      tangentMap (𝓡 4) (𝓡 4) g (tangentMap (𝓡 4) (𝓡 4) f v) := fun v =>
    tangentMap_comp_at v (g.mdifferentiable (by simp) _) (f.mdifferentiable (by simp) _)
  refine ⟨⟨C ∪ C', hC.union hC', union_subset hCO hC'O, fun x hx => ?_⟩,
    hf.preserves.diffeomorph_trans hg.preserves, ?_, ?_, fun x hx v hv => ?_⟩
  · show g (f x) = x
    rw [hfC x fun h => hx (Or.inl h), hgC x fun h => hx (Or.inr h)]
  · show (g ∘ f) '' S.carrier = S.carrier
    rw [image_comp, hf.carrier, hg.carrier]
  · conv_rhs => rw [← hg.frames, ← hf.frames, image_image]
    exact image_congr fun q _ => Prod.ext (ht q.1) (ht q.2)
  · rw [hd]
    exact hg.normal _ (hf.carrier ▸ mem_image_of_mem f hx) _ (hf.normal x hx v hv)

end IsSlide

namespace IsSheetChart

variable {S : SurfaceInSpace} {O : Set Space} {Ψ : Space → Space} {W : Set Space}

/-- **The slide of a sheet family.** -/
theorem exists_slide (h : IsSheetChart S O Ψ W) {Θ : ℝ → Space → Space}
    (hΘ : IsSheetFamily W Θ) :
    ∃ f : Space ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ Space, IsSlide S O f ∧ ∀ x ∈ W, f (Ψ x) = Ψ (Θ 1 x) := by
  obtain ⟨R, hR, hRΨ⟩ :=
    hΘ.supported.exists_conj h.isOpen h.contDiffOn h.injOn h.bijective_fderiv
  obtain ⟨R', hR', hinv⟩ := hR.exists_inverse
  let f : Space ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ Space :=
    { toFun := R 1
      invFun := R' 1
      left_inv := fun x => (hinv 1 x).1
      right_inv := fun x => (hinv 1 x).2
      contMDiff_toFun := (hR.contDiff 1).contMDiff
      contMDiff_invFun := (hR'.contDiff 1).contMDiff }
  have hf : ∀ x, f x = R 1 x := fun _ => rfl
  have hfΨ : ∀ x ∈ W, f (Ψ x) = Ψ (Θ 1 x) := hRΨ 1
  obtain ⟨-, -, -, C, hC, hCW, hid⟩ := id hR
  have hCO : C ⊆ O := hCW.trans h.mapsTo.image_subset
  have hfix : ∀ y ∉ C, f y = y := hid 1
  have hfd : ∀ y ∉ C, fderiv ℝ f y = ContinuousLinearMap.id ℝ Space := fun y hy => by
    rw [EventuallyEq.fderiv_eq (f := id) ?_, fderiv_id]
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hy] with z hz using hfix z hz
  have hdd : ∀ x ∈ W, ∀ v, fderiv ℝ f (Ψ x) (fderiv ℝ Ψ x v) =
      fderiv ℝ Ψ (Θ 1 x) (fderiv ℝ (Θ 1) x v) := fun x hx v => by
    have h1 : fderiv ℝ (f ∘ Ψ) x = fderiv ℝ (Ψ ∘ Θ 1) x := by
      refine EventuallyEq.fderiv_eq ?_
      filter_upwards [h.isOpen.mem_nhds hx] with z hz using hfΨ z hz
    rw [fderiv_comp x (show DifferentiableAt ℝ f (Ψ x) from
        (hR.contDiff 1).differentiable (by simp) _) (h.differentiableAt hx),
      fderiv_comp x (h.differentiableAt (hΘ.supported.mapsTo 1 hx)) (hΘ.differentiableAt 1 x)] at h1
    exact congrArg (fun L : Space →L[ℝ] Space => L v) h1
  have hcases : ∀ y : Space, (∃ x ∈ W, Ψ x = y) ∨ y ∉ C := fun y => by
    by_cases hy : y ∈ C
    · obtain ⟨x, hx, e⟩ := hCW hy
      exact Or.inl ⟨x, hx, e⟩
    · exact Or.inr hy
  have hmem : ∀ y, f y ∈ S.carrier ↔ y ∈ S.carrier := fun y => by
    rcases hcases y with ⟨x, hx, rfl⟩ | hy
    · rw [hfΨ x hx, h.mem_iff _ (hΘ.supported.mapsTo 1 hx), hΘ.mem_iff, h.mem_iff x hx]
    · rw [hfix y hy]
  have hcar : f '' S.carrier = S.carrier := by
    ext y
    refine ⟨fun ⟨z, hz, e⟩ => e ▸ (hmem z).2 hz, fun hy => ⟨f.symm y, ?_, f.apply_symm_apply y⟩⟩
    exact (hmem _).1 ((f.apply_symm_apply y).symm ▸ hy)
  have hsub : Prod.map (tangentMap (𝓡 4) (𝓡 4) f) (tangentMap (𝓡 4) (𝓡 4) f) '' S.frames ⊆
      S.frames := by
    rintro _ ⟨⟨⟨y, v⟩, ⟨y', w⟩⟩, hq, rfl⟩
    obtain rfl : y' = y := proj_snd_of_mem_frames hq
    rw [Prod.map, tangentMap_space, tangentMap_space]
    have hyS := (S.proj_mem_carrier_of_mem_frames hq).1
    rcases hcases y' with ⟨x, hx, rfl⟩ | hy
    · have hxP : x ∈ flatPlane := (h.mem_iff x hx).1 hyS
      obtain ⟨a, ha, b, hb, rfl, rfl, hab⟩ := (h.frames_iff x hx hxP v w).1 hq
      dsimp only
      rw [hdd x hx, hdd x hx, hfΨ x hx]
      exact (h.frames_iff _ (hΘ.supported.mapsTo 1 hx) ((hΘ.mem_iff 1 x).2 hxP) _ _).2
        ⟨_, hΘ.fderiv_mem 1 hxP ha, _, hΘ.fderiv_mem 1 hxP hb, rfl, rfl,
          hΘ.planeDet_pos 1 hxP ha hb hab⟩
    · dsimp only
      rw [hfd _ hy, hfix _ hy]
      exact hq
  refine ⟨f, ⟨⟨C, hC, hCO, hfix⟩, ?_, hcar, image_frames_eq hcar hsub, fun y hy v hv => ?_⟩, hfΨ⟩
  · intro y
    exact Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (hR.det_fderiv_pos 1 y)
  · rcases hcases y with ⟨x, hx, rfl⟩ | hyC
    · have hxP : x ∈ flatPlane := (h.mem_iff x hx).1 hy
      obtain ⟨u, hu3, hu2, hu⟩ := h.normal x hx hxP
      obtain ⟨c, hc, hvc⟩ := hv _ hu
      have hx' := hΘ.supported.mapsTo 1 hx
      have hxP' := (hΘ.mem_iff 1 x).2 hxP
      intro w hw
      set u' := fderiv ℝ (Θ 1) x u
      have hsplit : u - u 2 • planeNormal ∈ flatPlane := by
        simp [mem_flatPlane, planeNormal, hu3]
      have hres := hΘ.fderiv_mem 1 hxP hsplit
      rw [map_sub, map_smul] at hres
      have hu'3 : u' 3 = 0 := by simpa [hΘ.normal 1 x hxP] using hres.2
      have hu'2 : 0 < u' 2 := by
        have e := hres.1
        simp at e
        have := mul_pos hu2 (hΘ.normal_pos 1 hxP)
        simp only [u']
        exact e.symm.trans_lt (sub_lt_self _ this)
      obtain ⟨c', hc', hc'w⟩ := h.isPositiveNormal hx' hxP' hu'3 hu'2 w (hfΨ x hx ▸ hw)
      refine ⟨c * c', mul_pos hc hc', ?_⟩
      have h1 := map_tangentPlane_le hsub hvc
      rw [map_sub, map_smul, hdd x hx] at h1
      rw [hfΨ x hx] at h1 ⊢
      convert add_mem h1 ((tangentPlane S (Ψ (Θ 1 x))).smul_mem c hc'w) using 1
      rw [smul_sub, smul_smul]
      abel
    · rw [hfd y hyC, hfix y hyC]
      exact hv

end IsSheetChart

end Lasagna.DotSlide

end
