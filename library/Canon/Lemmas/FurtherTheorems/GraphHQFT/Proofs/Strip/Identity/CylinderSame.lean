/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Cylinder
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Carries
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.ExistsCylinder
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Entry
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Identity.Straight

/-!
# Cylinders are unique

All cylinders over a coloured `G`-surface are isomorphic as coloured `G`-cobordisms, even if their
colours are only isomorphic to those of the surface.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.WeakCylinder.same`,
  `FurtherTheory.GraphHQFT.ColouredCobordism.Cylinder.same`
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- A product structure carries curves in the same direction to curves in the same direction. -/
theorem sameRay_velocity_product {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] {W : HQFT.Cobordism.{0} 2}
    (F : (N × I) ≃ₘ⟮(𝓡 2).prod (𝓡∂ 1), 𝓡∂ (2 + 1)⟯ W.W) {c c' : ℝ → N × I}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 2).prod (𝓡∂ 1)) c 0)
    (hc' : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 2).prod (𝓡∂ 1)) c' 0) (h₀ : c 0 = c' 0)
    {v v' : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)}
    (hv : mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod (𝓡∂ 1)) c 0 1 = v)
    (hv' : mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod (𝓡∂ 1)) c' 0 1 = v') (h : SameRay ℝ v v') :
    SameRay ℝ (velocity fun z => F (c z)) (velocity fun z => F (c' z)) := by
  let D : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →L[ℝ]
      EuclideanSpace ℝ (Fin (2 + 1)) := mfderiv ((𝓡 2).prod (𝓡∂ 1)) (𝓡∂ (2 + 1)) F (c 0)
  have key : ∀ {c₁ : ℝ → N × I}, MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 2).prod (𝓡∂ 1)) c₁ 0 →
      c 0 = c₁ 0 → ∀ {w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)},
        mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod (𝓡∂ 1)) c₁ 0 1 = w → velocity (fun z => F (c₁ z)) = D w := by
    intro c₁ h₁ h₂ w hw
    have hD : HasMFDerivAt ((𝓡 2).prod (𝓡∂ 1)) (𝓡∂ (2 + 1)) F (c₁ 0) D := by
      rw [← h₂]
      exact (F.mdifferentiable (by simp) _).hasMFDerivAt
    exact (congrArg (fun D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => D 1)
      (HasMFDerivAt.comp (0 : ℝ) hD h₁.hasMFDerivAt).mfderiv).trans (congrArg D hw)
  rw [key hc rfl hv, key hc' h₀ hv']
  exact h.map D.toLinearMap

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {M : ColouredSurface S φ}

/-- There is a cylinder in which the projections of tracks are unique. -/
theorem ColouredSurface.exists_cylinder_unique (M : ColouredSurface S φ) :
    ∃ (W : ColouredCobordism M M) (K : W.Cylinder), ∀ {p : M.Point} {q : W.Point}
      {r : Fin W.graph.arcs} {a : M.marks} {τ : W.Track q (.inl r)} {γ γ' : M.Track p a},
        r = K.arc a → ProjectsTrack K.toDiffeomorph τ γ → ProjectsTrack K.toDiffeomorph τ γ' →
          γ = γ' := by
  obtain ⟨s, hs⟩ := M.exists_areSizes
  have := M.finite_marks.to_subtype
  let e := Finite.equivFin M.marks
  refine ⟨_, M.cylinderData hs e, fun {p q r a τ γ γ'} hr h h' => ?_⟩
  obtain rfl : e.symm r = a := e.symm_apply_eq.2 hr
  obtain ⟨_, h₁⟩ := (projects_of_projectsTrack h).eq
  obtain ⟨_, h₂⟩ := (projects_of_projectsTrack h').eq
  exact h₁.symm.trans h₂

namespace ColouredCobordism.WeakCylinder

variable {W W' : ColouredCobordism M M} (K : W.WeakCylinder) (K' : W'.WeakCylinder)

/-- The `G`-graphs of two cylinders are isomorphic, along the projections to the surface. -/
theorem exists_graphIso : ∃ f : W.toXGraph.Iso W'.toXGraph,
    (∀ w, (K'.toDiffeomorph.symm (f.toDiffeomorph w)).1 = (K.toDiffeomorph.symm w).1) ∧
    (∀ m, W'.source.toFun m = f.toDiffeomorph (W.source.toFun m)) ∧
    ∀ m, W'.target.toFun m = f.toDiffeomorph (W.target.toFun m) := by
  have : IsEmpty (Fin W.graph.coupons) := K.coupons_eq ▸ Fin.isEmpty
  have : IsEmpty (Fin W'.graph.coupons) := K'.coupons_eq ▸ Fin.isEmpty
  obtain ⟨F, h₁, h₂, h₃, h₄, h₅⟩ := K.exists_straight
  obtain ⟨F', h₁', h₂', h₃', h₄', h₅'⟩ := K'.exists_straight
  let f := F.symm.trans F'
  have hf : ∀ q, f (F q) = F' q := fun q => congrArg F' (F.symm_apply_apply q)
  have hs : ∀ m, f (W.source.toFun m) = W'.source.toFun m := fun m => by
    rw [K.source_eq, K'.source_eq, ← h₂, ← h₂', hf]
  have ht : ∀ m, f (W.target.toFun m) = W'.target.toFun m := fun m => by
    rw [K.target_eq, K'.target_eq, ← h₃, ← h₃', hf]
  have ha : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, f (W.graph.rise (.inl (K.arc a)) (1 / 2, t) 0) =
      W'.graph.rise (.inl (K'.arc a)) (1 / 2, t) 0 := fun a t ht =>
    (congrArg f ((K.arc_eq a ⟨t, ht⟩).trans (h₄ a _).symm)).trans
      ((hf _).trans ((h₄' a _).trans (K'.arc_eq a ⟨t, ht⟩).symm))
  let arc := K.arc.symm.trans K'.arc
  have harc (a) : arc (K.arc a) = K'.arc a := congrArg K'.arc (K.arc.symm_apply_apply a)
  have hw (w) : (K'.toDiffeomorph.symm (f w)).1 = (K.toDiffeomorph.symm w).1 :=
    (h₁' _).symm.trans ((congrArg Prod.fst (F'.symm_apply_apply _)).trans (h₁ w))
  refine ⟨{
    toDiffeomorph := f
    isPreserving := K.isPreserving f hs
    image_boundaryPoints := ?_
    image_points := by rw [K.points_eq, K'.points_eq, image_empty]
    arc := arc
    coupon := Equiv.equivOfIsEmpty _ _
    legs_eq := isEmptyElim
    image_face := ?_
    framing_eq := ?_
    mapClass_eq := ?_ }, hw, fun m => (hs m).symm, fun m => (ht m).symm⟩
  · rw [W.boundaryPoints_eq, W'.boundaryPoints_eq, image_union, ← image_comp, ← image_comp]
    exact congrArg₂ _ (image_congr' hs) (image_congr' ht)
  · rintro (r | c)
    · obtain ⟨a, rfl⟩ := K.arc.surjective r
      change _ = (W'.graph.rise (.inl (arc (K.arc a))) · 0) '' _
      rw [harc, ← image_comp]
      refine image_congr ?_
      rintro ⟨_, t⟩ ⟨rfl, ht⟩
      exact ha a t ht
    · exact isEmptyElim c
  · rintro (r | c)
    · obtain ⟨a, rfl⟩ := K.arc.surjective r
      rintro ⟨_, t⟩ ⟨rfl : _ = (1 / 2 : ℝ), ht : t ∈ Icc (0 : ℝ) 1⟩
      change ∀ q ∈ W'.graph.face (.inl (arc (K.arc a))), f _ =
        W'.graph.rise (.inl (arc (K.arc a))) q 0 → _ ∧ SameRay ℝ _
          (velocity (W'.graph.rise (.inl (arc (K.arc a))) q))
      rw [harc]
      rintro ⟨_, t'⟩ ⟨rfl : _ = (1 / 2 : ℝ), ht' : t' ∈ Icc (0 : ℝ) 1⟩ h
      obtain rfl : t = t' := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1)
        (W'.graph.injOn_thick (.inl (K'.arc a)) ⟨by norm_num, ht, by norm_num⟩
          ⟨by norm_num, ht', by norm_num⟩ ((ha a t ht).symm.trans h))
      refine ⟨fun _ => Iff.rfl, ?_⟩
      obtain ⟨c, hc, hv⟩ := h₅ a t ht
      obtain ⟨c', hc', hv'⟩ := h₅' a t ht
      have h₆ := sameRay_velocity_product F' ((F.symm.mdifferentiable (by simp) _).comp (0 : ℝ)
        (W.graph.mdifferentiableAt_rise (.inl (K.arc a)) (a := (1 / 2, t)) ⟨rfl, ht⟩))
          ((F'.symm.mdifferentiable (by simp) _).comp (0 : ℝ)
            (W'.graph.mdifferentiableAt_rise (.inl (K'.arc a)) (a := (1 / 2, t)) ⟨rfl, ht⟩))
              ?_ hv hv' ?_
      · refine (congrArg (fun c : ℝ → W'.space.W => SameRay ℝ _ (velocity c))
          (funext fun z => F'.apply_symm_apply _)).mp h₆
      · exact (F'.symm_apply_eq.2 (ha a t ht).symm).symm
      · let v : EuclideanSpace ℝ (Fin 2) := (M.direction a).someVector
        have h₇ := ((SameRay.refl (R := ℝ) ((v, 0) : EuclideanSpace ℝ (Fin 2) ×
          EuclideanSpace ℝ (Fin 1))).pos_smul_left hc).pos_smul_right hc'
        rw [Prod.smul_mk, Prod.smul_mk, smul_zero, smul_zero] at h₇
        exact h₇
    · exact isEmptyElim c
  · obtain ⟨g, hg⟩ : ∃ g, BasedMap.HomotopyClass.mk g = M.mapClass := Quotient.exists_rep _
    refine ⟨⟨g.comap K.proj K.proj_mem, by rw [K.mapClass_eq_comap, ← hg]; rfl⟩,
      ⟨g.comap K'.proj K'.proj_mem, by rw [K'.mapClass_eq_comap, ← hg]; rfl⟩, fun w w' h =>
        congrArg g.1 (Subtype.ext ?_)⟩
    change (K'.toDiffeomorph.symm w').1 = (K.toDiffeomorph.symm w).1
    rw [h]
    exact hw w

section Colours

variable {K K'} {f : W.toXGraph.Iso W'.toXGraph}
  (hf : ∀ w, (K'.toDiffeomorph.symm (f.toDiffeomorph w)).1 = (K.toDiffeomorph.symm w).1)

include hf

/-- Corresponding detours have the same projections to the surface. -/
theorem exists_projectsDetour {p : M.Point} {q₁ q₂ : W.Point} {q₁' q₂' : W'.Point}
    {β : W.Detour q₁ q₂} {β' : W'.Detour q₁' q₂'} (hβ : f.MapsDetour β β')
    (h : K.proj q₂.1 = p.1) : ∃ b : M.Loop p, ProjectsDetour K.toDiffeomorph β b ∧
      ProjectsDetour K'.toDiffeomorph β' b := by
  obtain ⟨δ, δ', rfl, rfl, hδ⟩ := hβ
  refine ⟨.mk ((δ.map K.proj.continuous).cast (K.proj_eq_of_path h δ).symm h.symm),
    ⟨δ, _, rfl, rfl, fun _ => rfl⟩, ⟨δ', _, rfl, rfl, fun t => ?_⟩⟩
  rw [hδ, hf]
  rfl

variable (ht : ∀ m, W'.target.toFun m = f.toDiffeomorph (W.target.toFun m))

include ht

/-- Corresponding tracks of arcs have the same projections to the surface. -/
theorem exists_projectsTrack {q : W.Point} {q' : W'.Point} {r : Fin W.graph.arcs}
    {r' : Fin W'.graph.arcs} {τ : W.Track q (.inl r)} {τ' : W'.Track q' (.inl r')}
    (h : f.MapsTrack τ τ') : ∃ (p : M.Point) (a : M.marks) (γ : M.Track p a), r = K.arc a ∧
      r' = K'.arc a ∧ ProjectsTrack K.toDiffeomorph τ γ ∧ ProjectsTrack K'.toDiffeomorph τ' γ := by
  obtain ⟨a, rfl⟩ := K.arc.surjective r
  obtain ⟨p₀, ⟨hp, hpa⟩, -⟩ := M.existsUnique_basepoint a
  let p : M.Point := ⟨⟨p₀, fun h => disjoint_left.1 M.disjoint_marks h hp⟩, hp⟩
  obtain ⟨γ₀⟩ : Nonempty (M.Arrival p a) :=
    MarkedSurface.nonempty_arrival (connectedComponent_eq hpa ▸ mem_connectedComponent)
  let γ := γ₀.track
  -- the tracks that `γ` determines at the outgoing ends
  obtain ⟨τ₀, τ₀', h₀, h₁, h₂⟩ : ∃ (τ₀ : W.Track (W.target.point p) (.inl (K.arc a)))
      (τ₀' : W'.Track (W'.target.point p) (.inl (K'.arc a))), f.MapsTrack τ₀ τ₀' ∧
        ProjectsTrack K.toDiffeomorph τ₀ γ ∧ ProjectsTrack K'.toDiffeomorph τ₀' γ := by
    have h₀ := W.target.mapsTrack_track W'.target f ht γ
    have h₁ := K.projectsTrack_of_mapsTrack K.target_eq
      (W.target.mapsTrack_iff.2 (rfl : W.target.track γ = _))
    have h₂ := K'.projectsTrack_of_mapsTrack K'.target_eq
      (W'.target.mapsTrack_iff.2 (rfl : W'.target.track γ = _))
    revert h₀ h₁ h₂
    generalize W.target.track γ = τ₀
    generalize W'.target.track γ = τ₀'
    revert τ₀ τ₀'
    rw [K.target_tip, K'.target_tip]
    exact fun τ₀ τ₀' h₀ h₁ h₂ => ⟨τ₀, τ₀', h₀, h₁, h₂⟩
  obtain rfl : K'.arc a = r' :=
    Sum.inl_injective ((f.map_eq_of_mapsTrack h₀).symm.trans (f.map_eq_of_mapsTrack h))
  obtain ⟨δ, hδ⟩ := Path.Homotopic.Quotient.mk_surjective (τ.trans τ₀.symm)
  let δ' : Path q'.1 (W'.target.point p).1 :=
    (δ.map f.mapCompl.continuous).cast (f.eq_of_mapsTrack h) (f.eq_of_mapsTrack h₀)
  have hβ : f.MapsDetour (.mk δ) (.mk δ') := ⟨δ, δ', rfl, rfl, fun _ => rfl⟩
  obtain ⟨b, hb, hb'⟩ := exists_projectsDetour hf hβ (K.proj_eq_of_projectsTrack h₁)
  have e : Path.Homotopic.Quotient.trans (.mk δ) τ₀ = τ := by
    rw [hδ]
    simp
  have h₃ := f.mapsTrack_of_mapsDetour hβ h₀
  rw [e] at h₃
  refine ⟨p, a, γ.comp b, rfl, rfl, e ▸ K.projectsTrack_trans hb h₁, ?_⟩
  rw [f.mapsTrack_unique h h₃]
  exact K'.projectsTrack_trans hb' h₂

end Colours

/-- Inverses of squares. -/
theorem symm_trans_eq {C : Type u} [Category.{v} C] {T : C ⥤ C} {A B A' B' : C} {f : A ≅ B}
    {i : A ≅ T.obj A'} {j : B ≅ T.obj B'} {f' : A' ≅ B'} (h : f ≪≫ j = i ≪≫ T.mapIso f') :
    f.symm ≪≫ i = j ≪≫ T.mapIso f'.symm := by
  ext
  have h := congrArg Iso.hom h
  simp only [Iso.trans_hom, Functor.mapIso_hom] at h
  simp [Iso.inv_comp_eq, reassoc_of% h, ← Functor.map_comp]

include K in
/-- Cylinders are isomorphic, if the projections of tracks are unique in one of them. -/
theorem exists_carriesEnds_of_unique (H : ∀ {p : M.Point} {q : W'.Point} {r : Fin W'.graph.arcs}
      {a : M.marks} {τ : W'.Track q (.inl r)} {γ γ' : M.Track p a}, r = K'.arc a →
        ProjectsTrack K'.toDiffeomorph τ γ → ProjectsTrack K'.toDiffeomorph τ γ' → γ = γ') :
    ∃ F : W.toColouredXGraph.Iso W'.toColouredXGraph, W.CarriesEnds W' F.toDiffeomorph
      fun _ _ _ _ τ τ' g => ∃ hr h, g = F.colourIso hr τ τ' h := by
  have : IsEmpty (Fin W.graph.coupons) := K.coupons_eq ▸ Fin.isEmpty
  obtain ⟨f, hf, hs, ht⟩ := K.exists_graphIso K'
  have hw {q : W.Point} {q' : W'.Point} {r : Fin W.graph.arcs} {r' : Fin W'.graph.arcs}
      (τ : W.Track q (.inl r)) (τ' : W'.Track q' (.inl r')) (h : f.MapsTrack τ τ') :
      ∃ w : W.colouring.colour τ ≅ W'.colouring.colour τ', ∀ {p : M.Point} {a : M.marks}
        (γ : M.Track p a) (hr : r = K.arc a) (hr' : r' = K'.arc a) (h₁ h₂),
          w = K.colourIso τ γ h₁ hr ≪≫ (K'.colourIso τ' γ h₂ hr').symm := by
    obtain ⟨p, a, γ, hr, hr', h₁, h₂⟩ := exists_projectsTrack hf ht h
    refine ⟨K.colourIso τ γ h₁ hr ≪≫ (K'.colourIso τ' γ h₂ hr').symm,
      fun {p₁ a₁} γ₁ hr₁ _ h₃ h₄ => ?_⟩
    obtain rfl : a = a₁ := K.arc.injective (hr.symm.trans hr₁)
    obtain rfl : p = p₁ := Subtype.ext
      ((K.proj_eq_of_projectsTrack h₁).symm.trans (K.proj_eq_of_projectsTrack h₃))
    obtain rfl := H hr' h₂ h₄
    rfl
  choose w hw using @hw
  let F : W.toColouredXGraph.Iso W'.toColouredXGraph :=
    { toGraphIso := f
      colourIso := fun _ τ τ' h => w τ τ' h
      colourIso_detour := fun hr β β' hβ γ γ' h ρ ρ' hρ hρ' h' b hb hb' => by
        obtain ⟨p, a, g, rfl, rfl, h₁, h₂⟩ := exists_projectsTrack hf ht h
        obtain ⟨b₀, h₃, h₄⟩ := exists_projectsDetour hf hβ (K.proj_eq_of_projectsTrack h₁)
        have hb₀ := (K.elem_eq h₃).symm.trans hb
        have h₅ := hρ ▸ K.projectsTrack_trans h₃ h₁
        have h₆ := hρ' ▸ K'.projectsTrack_trans h₄ h₂
        rw [hw γ γ' h g rfl rfl h₁ h₂, hw ρ ρ' h' _ rfl rfl h₅ h₆]
        exact ColouredXGraph.Iso.trans_eq_trans_mapIso
          (K.colourIso_detour β b₀ h₃ γ g h₁ ρ _ h₅ hρ rfl rfl b hb hb₀)
            (symm_trans_eq (K'.colourIso_detour β' b₀ h₄ γ' g h₂ ρ' _ h₆ hρ' rfl rfl b hb' hb₀))
      hom_comp := fun {_ _ c} => isEmptyElim c }
  have key {o : Bool} {r : M.EndIso W.toColouredXGraph o} {r' : M.EndIso W'.toColouredXGraph o}
      {l l' : I} (h₁ : ∀ m, r.toFun m = K.toDiffeomorph (m, l))
      (h₂ : ∀ m, r'.toFun m = K'.toDiffeomorph (m, l')) (e₁ : ∀ a, (r.tip a).1 = K.arc a)
      (e₂ : ∀ a, (r'.tip a).1 = K'.arc a) (H₁ : ∀ {p : M.Point} {q : W.Point} {a : M.marks}
        (γ : M.Track p a) (τ : W.Track q (.inl (r.tip a).1)) (h h' hr),
          K.colourIso τ γ h' hr = (r.colourIso γ τ h).symm)
      (H₂ : ∀ {p : M.Point} {q : W'.Point} {a : M.marks} (γ : M.Track p a)
        (τ : W'.Track q (.inl (r'.tip a).1)) (h h' hr),
          K'.colourIso τ γ h' hr = (r'.colourIso γ τ h).symm) {p : M.Point} {a : M.marks}
      (γ : M.Track p a) (hr h) : r'.colourIso γ (r'.track γ) (r'.mapsTrack_iff.2 rfl) =
        r.colourIso γ (r.track γ) (r.mapsTrack_iff.2 rfl) ≪≫ F.colourIso hr _ _ h := by
    have h₃ := r.mapsTrack_iff.2 (rfl : r.track γ = _)
    have h₄ := r'.mapsTrack_iff.2 (rfl : r'.track γ = _)
    have e := hw _ _ h γ (e₁ a) (e₂ a) (K.projectsTrack_of_mapsTrack h₁ h₃)
      (K'.projectsTrack_of_mapsTrack h₂ h₄)
    rw [H₁ γ _ h₃, H₂ γ _ h₄] at e
    refine Eq.trans ?_ (congrArg (r.colourIso γ _ h₃ ≪≫ ·) e.symm)
    simp
  exact ⟨F, ColouredSurface.EndIso.carries_iff.2 ⟨hs, key K.source_eq K'.source_eq
    (fun a => congrArg Prod.fst (K.source_tip a)) (fun a => congrArg Prod.fst (K'.source_tip a))
      K.source_colourIso K'.source_colourIso⟩, ColouredSurface.EndIso.carries_iff.2 ⟨ht,
        key K.target_eq K'.target_eq (fun a => congrArg Prod.fst (K.target_tip a))
          (fun a => congrArg Prod.fst (K'.target_tip a)) K.target_colourIso K'.target_colourIso⟩⟩

include K K' in
/-- **Cylinders are unique**: an isomorphism between them carries the identifications of their
ends. -/
theorem exists_carriesEnds : ∃ F : W.toColouredXGraph.Iso W'.toColouredXGraph,
    W.CarriesEnds W' F.toDiffeomorph fun _ _ _ _ τ τ' g => ∃ hr h, g = F.colourIso hr τ τ' h := by
  obtain ⟨W₀, K₀, H⟩ := M.exists_cylinder_unique
  obtain ⟨F, hF⟩ := K.exists_carriesEnds_of_unique K₀.weak H
  obtain ⟨F', hF'⟩ := K'.exists_carriesEnds_of_unique K₀.weak H
  exact ⟨_, carriesEnds_trans hF (carriesEnds_symm hF')⟩

end ColouredCobordism.WeakCylinder

namespace ColouredCobordism

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  {S : BraidedGCrossed k G γ.GCentre} {φ : FundamentalGroup.Concat X x ≃* G}
  {M : ColouredSurface S φ} {W W' : ColouredCobordism M M}

/-- All weak cylinders over a coloured surface are the same. -/
theorem WeakCylinder.same (K : W.WeakCylinder) (K' : W'.WeakCylinder) : W.Same W' :=
  K.exists_carriesEnds K'

/-- **All cylinders over a coloured surface are the same.** -/
theorem Cylinder.same (K : W.Cylinder) (K' : W'.Cylinder) : W.Same W' :=
  WeakCylinder.same K.weak K'.weak

end ColouredCobordism

end FurtherTheory.GraphHQFT
