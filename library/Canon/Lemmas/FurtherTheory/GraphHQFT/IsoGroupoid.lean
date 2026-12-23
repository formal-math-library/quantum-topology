/-
Inverses and composites of isomorphisms of G-graphs.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.GraphIso
import Canon.Lemmas.FurtherTheory.GraphHQFT.IsoWedge

/-!
# Inverses and composites of isomorphisms of `G`-graphs

Isomorphisms of `G`-graphs can be inverted and composed, and their action on tracks is compatible
with this.

## Main definitions

* `FurtherTheory.GraphHQFT.GGraph.Iso.symm`: the inverse of an isomorphism.
* `FurtherTheory.GraphHQFT.GGraph.Iso.trans`: the composite of two isomorphisms.

## Main results

* `FurtherTheory.GraphHQFT.GGraph.Iso.mapsTrack_symm`: the inverse carries images of tracks back.
* `FurtherTheory.GraphHQFT.GGraph.Iso.mapsTrack_comp`: images of images are images under the
  composite.
-/

open Set Filter Topology RibbonGraphB HQFT
open scoped Manifold ContDiff unitInterval

universe v'

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X} {P Q : GGraph X x}

/-- Composites of paths that agree in their points agree. -/
theorem trans_congr {Y : Type*} [TopologicalSpace Y] {u v v' w : Y} {α : Path u v} {α' : Path u v'}
    {β : Path v w} {β' : Path v' w} (hα : ∀ s, α s = α' s) (hβ : ∀ s, β s = β' s) :
    α.trans β = α'.trans β' := by
  obtain rfl : v = v' := α.target.symm.trans ((hα 1).trans α'.target)
  rw [Path.ext (funext hα), Path.ext (funext hβ)]

/-- The line along the framing is differentiable. -/
theorem RibbonGraph.mdifferentiableAt_rise {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)
    (e : Γ.Stratum) {a : ℝ × ℝ} (ha : a ∈ Γ.face e) :
    MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (Γ.rise e a) 0 := by
  obtain ⟨F, hF⟩ := Γ.exists_isThick e
  exact hF.mdifferentiableAt_line (Γ.face_subset e ha (by norm_num))

/-- The line along the framing is in motion. -/
theorem RibbonGraph.velocity_rise_ne_zero {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)
    (e : Γ.Stratum) {a : ℝ × ℝ} (ha : a ∈ Γ.face e) : velocity (Γ.rise e a) ≠ 0 := by
  obtain ⟨F, hF⟩ := Γ.exists_isThick e
  exact hF.velocity_ne_zero (Γ.face_subset e ha (by norm_num))

variable {R : GGraph X x}

namespace GGraph.Iso

/-- The image of the line along the framing is differentiable. -/
theorem mdifferentiableAt_comp (f : P.Iso Q) (e : P.graph.Stratum) {a : ℝ × ℝ}
    (ha : a ∈ P.graph.face e) :
    MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun z => f.toDiffeomorph (P.graph.rise e a z)) 0 :=
  MDifferentiableAt.comp (0 : ℝ) (g := f.toDiffeomorph)
    (f.toDiffeomorph.mdifferentiable (by simp) _) (P.graph.mdifferentiableAt_rise e ha)

/-- The inverse of an isomorphism. -/
def symm (f : P.Iso Q) : Q.Iso P where
  toDiffeomorph := f.toDiffeomorph.symm
  isPreserving := f.isPreserving.symm (by simp) _
  image_boundaryPoints := by
    rw [← f.image_boundaryPoints, ← image_comp]
    simp
  image_points := by
    rw [← f.image_points, ← image_comp]
    simp
  arc := f.arc.symm
  coupon := f.coupon.symm
  legs_eq c top := by
    obtain ⟨c, rfl⟩ := f.coupon.surjective c
    have h : Prod.map f.arc.symm id ∘ Prod.map f.arc id = (id : Fin P.graph.arcs × Bool → _) := by
      ext1 ⟨r, e⟩
      simp
    rw [Equiv.symm_apply_apply, f.legs_eq, List.map_map, h, List.map_id]
  image_face e := by
    obtain ⟨e, rfl⟩ := (Equiv.sumCongr f.arc f.coupon).surjective e
    have h : (Equiv.sumCongr f.arc f.coupon e).map f.arc.symm f.coupon.symm = e := by
      cases e <;> simp
    rw [h]
    refine (congrArg (f.toDiffeomorph.symm '' ·) (f.image_face e).symm).trans ?_
    rw [← image_comp]
    simp
  framing_eq e p hp q hq h := by
    obtain ⟨e, rfl⟩ := (Equiv.sumCongr f.arc f.coupon).surjective e
    have he : (Equiv.sumCongr f.arc f.coupon e).map f.arc.symm f.coupon.symm = e := by
      cases e <;> simp
    rw [he] at hq h ⊢
    have h' : f.toDiffeomorph (P.graph.rise e q 0) = Q.graph.rise (e.map f.arc f.coupon) p 0 :=
      (f.toDiffeomorph.symm_apply_eq.1 h).symm
    obtain ⟨h₁, h₂⟩ := f.framing_eq e q hq p hp h'
    refine ⟨fun b => (h₁ b).symm, ?_⟩
    have h₃ := sameRay_velocity_comp f.toDiffeomorph.symm (f.mdifferentiableAt_comp e hq)
      (Q.graph.mdifferentiableAt_rise _ hp) h' h₂
    simp only [Diffeomorph.symm_apply_apply] at h₃
    exact h₃.symm
  mapClass_eq := by
    obtain ⟨g, h, H⟩ := f.mapClass_eq
    exact ⟨h, g, fun w w' hw => (H w' w (by rw [hw, Diffeomorph.apply_symm_apply])).symm⟩

/-- An isomorphism carries base points to base points. -/
theorem mapsTo_mapCompl (f : P.Iso Q) : MapsTo f.mapCompl
    (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points))
      (Subtype.val ⁻¹' (boundaryPoints Q.space ∪ Q.points)) := fun p hp => by
  obtain ⟨q, hq⟩ := f.exists_point ⟨p, hp⟩
  exact hq ▸ q.2

/-- An isomorphism carries the class of maps to `X` to that of its image. -/
theorem comap_mapClass (f : P.Iso Q) :
    Q.mapClass.comap f.mapCompl f.mapsTo_mapCompl = P.mapClass := by
  obtain ⟨g, h, H⟩ := f.mapClass_eq
  rw [← g.2, ← h.2]
  exact congrArg BasedMap.HomotopyClass.mk (Subtype.ext (ContinuousMap.ext fun w => H w _ rfl))

/-- The composite of two isomorphisms. -/
def trans (f : P.Iso Q) (g : Q.Iso R) : P.Iso R where
  toDiffeomorph := f.toDiffeomorph.trans g.toDiffeomorph
  isPreserving := g.isPreserving.comp f.isPreserving
    (g.toDiffeomorph.mdifferentiable (by simp)) (f.toDiffeomorph.mdifferentiable (by simp))
  image_boundaryPoints := by
    rw [← g.image_boundaryPoints, ← f.image_boundaryPoints, ← image_comp]
    rfl
  image_points := by
    rw [← g.image_points, ← f.image_points, ← image_comp]
    rfl
  arc := f.arc.trans g.arc
  coupon := f.coupon.trans g.coupon
  legs_eq c top := by
    rw [Equiv.trans_apply, g.legs_eq, f.legs_eq, List.map_map]
    rfl
  image_face e := by
    have h : e.map (f.arc.trans g.arc) (f.coupon.trans g.coupon) =
        (e.map f.arc f.coupon).map g.arc g.coupon := by cases e <;> rfl
    rw [h, ← g.image_face, ← f.image_face]
    exact image_comp g.toDiffeomorph f.toDiffeomorph _
  framing_eq e p hp r hr h := by
    have he : e.map (f.arc.trans g.arc) (f.coupon.trans g.coupon) =
        (e.map f.arc f.coupon).map g.arc g.coupon := by cases e <;> rfl
    rw [he] at hr h ⊢
    obtain ⟨q, hq, hpq⟩ := (f.image_face e).subset ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨h₁, h₂⟩ := f.framing_eq e p hp q hq hpq.symm
    obtain ⟨h₃, h₄⟩ := g.framing_eq _ q hq r hr ((congrArg g.toDiffeomorph hpq).trans h)
    refine ⟨fun b => (h₁ b).trans (h₃ b), ?_⟩
    have h₅ := sameRay_velocity_comp g.toDiffeomorph (f.mdifferentiableAt_comp e hp)
      (Q.graph.mdifferentiableAt_rise _ hq) hpq.symm h₂
    exact h₅.trans h₄ fun h₀ => absurd h₀ (velocity_comp_ne_zero _
      (Q.graph.mdifferentiableAt_rise _ hq) (Q.graph.velocity_rise_ne_zero _ hq))
  mapClass_eq := by
    obtain ⟨h, k, H⟩ := g.mapClass_eq
    exact ⟨⟨h.1.comap f.mapCompl f.mapsTo_mapCompl, (congrArg (BasedMap.HomotopyClass.comap
      f.mapCompl f.mapsTo_mapCompl) h.2).trans f.comap_mapClass⟩, k, fun w w' hw => H _ _ hw⟩

/-- Only the image of a stratum has images of its tracks. -/
theorem map_eq_of_mapsTrack (f : P.Iso Q) {p : P.Point} {q : Q.Point} {e : P.graph.Stratum}
    {e' : Q.graph.Stratum} {γ : P.Track p e} {γ' : Q.Track q e'} (h : f.MapsTrack γ γ') :
    e.map f.arc f.coupon = e' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, a, ha, -, -, h, -⟩ := h
  obtain ⟨b, hb, h'⟩ := f.exists_place rfl ha
  exact Q.graph.eq_of_rise_eq hb (Q.graph.centre_mem_face e') (by norm_num) (h'.symm.trans h)

/-- The inverse carries the image of a stratum back. -/
theorem map_symm (f : P.Iso Q) {e : P.graph.Stratum} {e' : Q.graph.Stratum}
    (he : e.map f.arc f.coupon = e') : e'.map f.symm.arc f.symm.coupon = e := by
  subst he
  cases e
  exacts [congrArg Sum.inl (f.arc.symm_apply_apply _),
    congrArg Sum.inr (f.coupon.symm_apply_apply _)]

/-- The image of a track can be read off in thin wedges above the middle of its stratum. -/
theorem exists_eq_trans (f : P.Iso Q) {p : P.Point} {q : Q.Point} {e : P.graph.Stratum}
    {e' : Q.graph.Stratum} {γ : P.Track p e} {γ' : Q.Track q e'} (h : f.MapsTrack γ γ')
    (hpq : q.1 = f.mapCompl p.1) {b : ℝ × ℝ} (hb : b ∈ Q.graph.face e')
    (hab : f.toDiffeomorph (P.graph.rise e (1 / 2, 1 / 2) 0) = Q.graph.rise e' b 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ η > 0, (∀ p ∈ P.graph.wedge e (1 / 2, 1 / 2) η,
        f.toDiffeomorph (P.graph.thick e p) ∈ Q.graph.thick e' '' Q.graph.wedge e' b ε) ∧
      ∃ (w : ↥P.graph.supportᶜ) (δ : Path p.1 w) (ρ : Path w (P.graph.copy e))
        (ρ' : Path (f.mapCompl w) (Q.graph.copy e')),
        (w : P.space.W) ∈ P.graph.thick e '' P.graph.wedge e (1 / 2, 1 / 2) η ∧
        (∀ s, (ρ s : P.space.W) ∈ P.graph.above e) ∧
        (∀ s, (ρ' s : Q.space.W) ∈ Q.graph.above e') ∧ γ = .mk (δ.trans ρ) ∧
        γ' = .mk (((δ.map f.mapCompl.continuous).cast hpq rfl).trans ρ') := by
  have he := f.map_eq_of_mapsTrack h
  have ha := P.graph.centre_mem_face e
  have hI : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨hb₁, hb₂⟩ := f.place_mem_Ioo he ha hb hab hI hI
  obtain ⟨η, hη, H⟩ :=
    f.exists_wedge he ha hb hab (Q.graph.image_box_mem_nhds e' hb hb₁ hb₂) hε
  have hη' : dist ((1 / 2, 1 / 2) : ℝ × ℝ) (1 / 2, 1 / 2) < η := by rwa [dist_self]
  have hz := P.graph.mk_mem_wedge e ha hη' (z := min 1 (η / 2)) (by positivity)
    ((min_le_right _ _).trans_lt (half_lt_self hη)) (min_le_left _ _)
  let w : ↥P.graph.supportᶜ := ⟨_, P.graph.thick_notMem e hz.1 hz.2.1.ne'⟩
  have hw : (w : P.space.W) ∈ P.graph.thick e '' P.graph.wedge e (1 / 2, 1 / 2) η := ⟨_, hz, rfl⟩
  obtain ⟨ρ, hρ⟩ := P.graph.exists_path_above e (x := w)
    (image_mono (P.graph.wedge_subset_upper e _ η) hw) (P.graph.copy_mem_above e)
  obtain ⟨ρ', hρ'⟩ := Q.graph.exists_path_above e' (x := f.mapCompl w)
    (image_mono (Q.graph.wedge_subset_upper e' b ε) (H _ hz)) (Q.graph.copy_mem_above e')
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
  have hγ : Path.Homotopic.Quotient.mk γ = .mk ((γ.trans ρ.symm).trans ρ) := by
    simp [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_assoc]
  refine ⟨η, hη, H, w, γ.trans ρ.symm, ρ, ρ', hw, hρ, hρ', hγ, f.mapsTrack_unique (hγ ▸ h) ?_⟩
  exact f.mapsTrack_of_wedge
    (fun p hp => image_mono (Q.graph.wedge_subset_upper e' b ε) (H p hp)) ha hη' hb hb₁ hb₂ hab hpq
    hw _ hρ hρ'

/-- The inverse of an isomorphism carries the image of a track back. -/
theorem mapsTrack_symm (f : P.Iso Q) {p : P.Point} {q : Q.Point} {e : P.graph.Stratum}
    {e' : Q.graph.Stratum} {γ : P.Track p e} {γ' : Q.Track q e'} (h : f.MapsTrack γ γ') :
    f.symm.MapsTrack γ' γ := by
  have he := f.map_eq_of_mapsTrack h
  have hpq := f.eq_of_mapsTrack h
  have hpq' : p.1 = f.symm.mapCompl q.1 := Subtype.ext (by
    rw [hpq]
    exact (f.toDiffeomorph.symm_apply_apply _).symm)
  have ha := P.graph.centre_mem_face e
  have hI : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨b, hb, hab⟩ := f.exists_place he ha
  have hba : f.symm.toDiffeomorph (Q.graph.rise e' b 0) = P.graph.rise e (1 / 2, 1 / 2) 0 :=
    f.toDiffeomorph.symm_apply_eq.2 hab.symm
  obtain ⟨ε, hε, H⟩ := f.symm.exists_wedge (f.map_symm he) hb ha hba
    (P.graph.image_box_mem_nhds e ha hI hI) one_pos
  obtain ⟨η, -, H', w, δ, ρ, ρ', ⟨z, hz, hzw⟩, hρ, hρ', rfl, rfl⟩ :=
    f.exists_eq_trans h hpq hb hab hε
  have hww : f.symm.mapCompl (f.mapCompl w) = w :=
    Subtype.ext (f.toDiffeomorph.symm_apply_apply _)
  have key := f.symm.mapsTrack_of_wedge
    (fun p hp => image_mono (P.graph.wedge_subset_upper e _ 1) (H p hp))
    hb (by rwa [dist_self]) ha hI hI hba hpq' (w := f.mapCompl w)
    ((congrArg (fun w => f.toDiffeomorph w ∈ _) hzw).mp (H' z hz))
    ((δ.map f.mapCompl.continuous).cast hpq rfl) hρ' (ρ' := ρ.cast hww rfl) hρ
  have hδ : ∀ s, δ s = f.symm.mapCompl (f.mapCompl (δ s)) := fun s =>
    Subtype.ext (f.toDiffeomorph.symm_apply_apply _).symm
  have h₁ : δ.trans ρ = ((((δ.map f.mapCompl.continuous).cast hpq rfl).map
      f.symm.mapCompl.continuous).cast hpq' rfl).trans (ρ.cast hww rfl) :=
    trans_congr hδ fun _ => rfl
  rw [h₁]
  exact key

/-- The image of the image of a track is its image under the composite. -/
theorem mapsTrack_comp (f : P.Iso Q) (g : Q.Iso R) {p : P.Point} {q : Q.Point} {r : R.Point}
    {e : P.graph.Stratum} {e' : Q.graph.Stratum} {e'' : R.graph.Stratum} {γ : P.Track p e}
    {γ' : Q.Track q e'} {γ'' : R.Track r e''} (h : f.MapsTrack γ γ') (h' : g.MapsTrack γ' γ'') :
    (f.trans g).MapsTrack γ γ'' := by
  have he := f.map_eq_of_mapsTrack h
  have he' := g.map_eq_of_mapsTrack h'
  have hpq := f.eq_of_mapsTrack h
  have hqr := g.eq_of_mapsTrack h'
  have ha := P.graph.centre_mem_face e
  have hI : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  obtain ⟨b, hb, hab⟩ := f.exists_place he ha
  obtain ⟨hb₁, hb₂⟩ := f.place_mem_Ioo he ha hb hab hI hI
  obtain ⟨c, hc, hbc⟩ := g.exists_place he' hb
  obtain ⟨hc₁, hc₂⟩ := g.place_mem_Ioo he' hb hc hbc hb₁ hb₂
  obtain ⟨ε, hε, H⟩ := g.exists_wedge he' hb hc hbc
    (R.graph.image_box_mem_nhds e'' hc hc₁ hc₂) one_pos
  obtain ⟨η, hη, H', w, δ, ρ, ρ', hw, hρ, hρ', rfl, rfl⟩ := f.exists_eq_trans h hpq hb hab hε
  have H'' : ∀ p ∈ P.graph.wedge e (1 / 2, 1 / 2) η,
      (f.trans g).toDiffeomorph (P.graph.thick e p) ∈ R.graph.above e'' := fun p hp => by
    obtain ⟨q, hq, hqp⟩ := H' p hp
    exact image_mono (R.graph.wedge_subset_upper e'' c 1)
      ((congrArg (fun w => g.toDiffeomorph w ∈ _) hqp).mp (H q hq))
  obtain ⟨z, hz, hzw⟩ := id hw
  obtain ⟨ρ'', hρ''⟩ := R.graph.exists_path_above e'' (x := (f.trans g).mapCompl w)
    ((congrArg (fun w => (f.trans g).toDiffeomorph w ∈ _) hzw).mp (H'' z hz))
    (R.graph.copy_mem_above e'')
  have key := g.mapsTrack_of_wedge
    (fun p hp => image_mono (R.graph.wedge_subset_upper e'' c 1) (H p hp)) hb (by rwa [dist_self])
    hc hc₁ hc₂ hbc hqr (w := f.mapCompl w)
    ((congrArg (fun w => f.toDiffeomorph w ∈ _) hzw).mp (H' z hz))
    ((δ.map f.mapCompl.continuous).cast hpq rfl) hρ' (ρ' := ρ'') hρ''
  rw [g.mapsTrack_unique h' key]
  exact (f.trans g).mapsTrack_of_wedge H'' ha (by rwa [dist_self]) hc hc₁ hc₂
    ((congrArg g.toDiffeomorph hab).trans hbc) (hqr.trans (congrArg g.mapCompl hpq)) hw δ hρ hρ''

end GGraph.Iso

end FurtherTheory.GraphHQFT
