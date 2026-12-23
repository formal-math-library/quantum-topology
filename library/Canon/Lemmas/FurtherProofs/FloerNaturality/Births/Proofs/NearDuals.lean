/-
Dual circles whose arcs form a closed curve that dies in a handlebody.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.Arrows
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BodySystems
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CappingTwist
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ChangeOfCoordinates
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.FootPush
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.GoodDuals
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ImageArc
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.TrackedPushes
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.TrivialCuts

/-!
# Dual circles that differ by a loop that dies

The arcs of two dual circles on the capped surface form a closed curve. If it dies in a handlebody,
one arc is carried to the other by pushes of the second new point round circles that bound there, a
twist about the circle of the cut, and an isotopy.

## Main definitions

* `FurtherProofs.FloerNaturality.Cut.IsInvariantRel`: relations between dual circles that see
  neither isotopies nor twists about the circle of the cut;
* `FurtherProofs.FloerNaturality.BendTheory.PushesAgree`: births do not see pushes of a new point
  round circles that bound.

## Main results

* `FurtherProofs.FloerNaturality.Cut.IsInvariantRel.of_near`: dual circles whose arcs form a
  closed curve that dies;
* `FurtherProofs.FloerNaturality.BendTheory.PushesAgree.birthsAgree`: births see only the class of
  the dual circle.
-/

noncomputable section

open CategoryTheory Set Filter Topology TopologicalSpace Canon
open scoped Manifold ContDiff unitInterval
open Homeomorph (fixing IsotopicThrough)

universe u v

namespace FurtherProofs.FloerNaturality

section Paths

variable {X : Type*} [TopologicalSpace X] {w x y : X}

/-- An isotopy that rests at the first end of a path carries the path to the path followed by the
track of the other end. -/
theorem homotopic_trans_track {L : I → X ≃ₜ X} (hL : Continuous fun p : I × X => L p.1 p.2)
    (hL0 : L 0 = 1) (hx : ∀ t, L t x = x) {b b' : Path x y} {τ : Path y y} (hτ : ∀ t, τ t = L t y)
    (hb : ∀ t, b' t = L 1 (b t)) : (b.trans τ).Homotopic b' := by
  let H : (ContinuousMap.id X).Homotopy ⟨L 1, (L 1).continuous⟩ :=
    { toFun := fun z => L z.1 z.2
      continuous_toFun := hL
      map_zero_left := fun y => congrArg (fun f : X ≃ₜ X => f y) hL0
      map_one_left := fun _ => rfl }
  refine (Path.Homotopic.of_forall_eq (fun t => ?_) (fun t => ?_)
    (Path.Homotopic.map_trans_evalAt H b)).trans (Path.Homotopic.refl_trans b')
  · rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    exacts [rfl, hτ _]
  · rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    exacts [(hx _).symm, hb _]

/-- If two paths form a closed curve that dies and one is homotopic to the other followed by a loop,
then the loop dies. -/
theorem fromPath_track_mem {V : Subgroup (FundamentalGroup X w)} {u : Path w x}
    {a a' b b' : Path x y} {τ : Path y y}
    (hV : FundamentalGroup.fromPath (.mk (((u.trans a).trans a'.symm).trans u.symm)) ∈ V)
    (hb : a.Homotopic b) (hb' : a'.Homotopic b') (hτ : (b.trans τ).Homotopic b') :
    FundamentalGroup.fromPath (.mk (((u.trans b).trans τ).trans (u.trans b).symm)) ∈ V := by
  have key : arrow (((u.trans b).trans τ).trans (u.trans b).symm) =
      inv (arrow (((u.trans a).trans a'.symm).trans u.symm)) := by
    simp only [arrow_trans, arrow_symm, arrow_eq hb, arrow_eq hb', ← arrow_eq hτ]
    simp
  rw [← Groupoid.inv_eq_inv] at key
  exact (congrArg (· ∈ V) key).mpr (V.inv_mem hV)

end Paths

open BasedSurface

variable {F : BasedSurface} {K : Cut F}

/-- The inverse of a diffeomorphism rests where the diffeomorphism does. -/
theorem BasedSurface.Diffeo.symm_apply_eq {g : Diffeo F F} {x : F} (h : g x = x) : g.symm x = x :=
  (congrArg g.symm h.symm).trans (g.toDiffeomorph.symm_apply_apply x)

/-- A diffeomorphism that is isotopic to the identity with both new points at rest moves the paths
between them by homotopies. -/
theorem Cut.exists_moved_path {h : Diffeo K.base K.base}
    (hh : IsSmoothlyIsotopicToId (𝓡 2) (insert K.base.point K.cap.centres) h)
    (a : Path (K.cap.disc₁ 0 : K.base) (K.cap.disc₂ 0)) :
    ∃ b : Path (K.cap.disc₁ 0 : K.base) (K.cap.disc₂ 0), (∀ t, b t = h (a t)) ∧ a.Homotopic b := by
  obtain ⟨A, -, hA, -, -, -, hP, h0, h1⟩ := hh
  have hfix : ∀ t, ∀ z ∈ K.cap.centres, A (t, z) = z := fun t z hz => hP t z (.inr hz)
  refine ⟨⟨⟨fun t => h (a t), h.toDiffeomorph.continuous.comp a.continuous⟩, ?_, ?_⟩, fun _ => rfl,
    ⟨{ toFun := fun z => A (z.1, a z.2)
       continuous_toFun := hA.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
         (a.continuous.comp continuous_snd))
       map_zero_left := fun t => h0 _
       map_one_left := fun t => h1 _
       prop' := ?_ }⟩⟩
  · exact (congrArg h a.source).trans ((h1 _).symm.trans (hfix 1 _ (.inl rfl)))
  · exact (congrArg h a.target).trans ((h1 _).symm.trans (hfix 1 _ (.inr rfl)))
  · rintro t x (rfl | rfl)
    · exact (congrArg (fun y => A (t, y)) a.source).trans
        ((hfix t _ (.inl rfl)).trans a.source.symm)
    · exact (congrArg (fun y => A (t, y)) a.target).trans
        ((hfix t _ (.inr rfl)).trans a.target.symm)

namespace Cut

/-- A diffeomorphism that is the identity near the new points after surgery is the identity near the
circle before it. -/
theorem Induces.eventually_eq {g : Diffeo F F} {h : Diffeo K.base K.base} (hK : K.Induces K g h)
    (hh : ∀ z ∈ K.cap.centres, ∀ᶠ y in 𝓝 z, h y = y) {x : F} (hx : x ∈ K.curve.range) :
    ∀ᶠ y in 𝓝 x, g y = y := by
  have h1 : ∀ᶠ y in 𝓝 x, y ∉ K.curve.range → g y = y := by
    filter_upwards [eventually_toFun_mem hh hx] with y hy hyc
    exact K.cap.leftInvOn.injOn (hK.apply_notMem hyc) hyc
      ((hK.apply_toFun y hyc).symm.trans (hy hyc))
  filter_upwards [h1.eventually_nhds] with y hy
  refine (isClosed_eq g.toDiffeomorph.continuous continuous_id).closure_subset
    (mem_closure_iff_nhds.2 fun O hO => ?_)
  obtain ⟨z, hz, hzc⟩ := mem_closure_iff_nhds.1 (dense_compl_range_curve K.curve y) _
    (inter_mem hO hy)
  exact ⟨z, hz.1, hz.2 hzc⟩

/-- The image of a straight dual circle under a diffeomorphism that is the identity near the circle
is straight. -/
theorem Dual.IsStraight.image {e e' : K.Dual} (he : e.IsStraight) {g : Diffeo F F}
    (hg : ∀ x ∈ K.curve.range, ∀ᶠ y in 𝓝 x, g y = y) (h : g '' e.curve.range = e'.curve.range) :
    e'.IsStraight := by
  obtain ⟨ε, hε, hs⟩ := he
  have hb : Continuous fun s : ℝ => K.cap.band (0, s) :=
    K.cap.isAnnularBand_band.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1
    ((hb.tendsto' 0 (K.curve 0) (K.cap.band_core 0)).eventually (hg _ ⟨0, rfl⟩))
  refine ⟨min ε δ, lt_min hε hδ, fun s h' => ?_⟩
  rw [← h]
  exact ⟨_, hs s (h'.trans_le (min_le_left _ _)),
    hδs (by simpa using h'.trans_le (min_le_right _ _))⟩

/-- The second new point is neither the basepoint nor the first new point. -/
theorem mem_offFoot : (K.cap.disc₂ 0 : K.base) ∈ K.offFoot :=
  ⟨fun h => K.cap.mapsTo_toFun K.notMem (.inr h.symm),
    fun h => disjoint_left.1 K.cap.disjoint_discs ⟨0, rfl⟩ ⟨0, h⟩⟩

variable (K) in
/-- The points at rest in a push. -/
theorem compl_offFoot : (K.offFoot : Set K.base)ᶜ = {K.base.point, K.cap.disc₁ 0} := by
  ext y
  show ¬(_ ∧ _) ↔ y = _ ∨ y = _
  tauto

variable (K) in
/-- The points at rest in a push, and the point that is pushed. -/
theorem insert_compl_offFoot : insert (K.cap.disc₂ 0 : K.base) (K.offFoot : Set K.base)ᶜ =
    insert K.base.point K.cap.centres := by
  ext y
  show y = _ ∨ ¬(_ ∧ _) ↔ y = _ ∨ y = _ ∨ y = _
  tauto

/-- Two points are at rest in a push. -/
theorem finite_compl_offFoot : (K.offFoot : Set K.base)ᶜ.Finite :=
  K.compl_offFoot ▸ (finite_singleton _).insert _

/-- **Pushes along one loop** are isotopic, the new points at rest. -/
theorem IsFootPush.isotopicThrough {γ : Path (K.cap.disc₂ 0 : K.base) (K.cap.disc₂ 0)}
    {h h' : Diffeo K.base K.base} (hh : K.IsFootPush γ h) (hh' : K.IsFootPush γ h') :
    IsotopicThrough (fixing (insert K.base.point K.cap.centres))
      h.toDiffeomorph.toHomeomorph h'.toDiffeomorph.toHomeomorph := by
  obtain ⟨G, τ, H, hG, hGU, hG0, hG1, hτ, hH⟩ := hh.exists_isotopy
  obtain ⟨G', τ', H', hG', hGU', hG0', hG1', hτ', hH'⟩ := hh'.exists_isotopy
  have h1 : ∀ {p p' : Path (K.cap.disc₂ 0 : K.base) (K.cap.disc₂ 0)} (H : p.Homotopy p'),
      (∀ z, H z ∈ K.offFoot) → (∀ t, p t ∈ K.offFoot) ∧ ∀ t, p' t ∈ K.offFoot := fun H hH =>
    ⟨fun t => H.apply_zero t ▸ hH (0, t), fun t => H.apply_one t ▸ hH (1, t)⟩
  let lift : ∀ p : Path (K.cap.disc₂ 0 : K.base) (K.cap.disc₂ 0), (∀ t, p t ∈ K.offFoot) →
      Path (⟨K.cap.disc₂ 0, mem_offFoot⟩ : K.offFoot) ⟨K.cap.disc₂ 0, mem_offFoot⟩ := fun p hp =>
    ⟨⟨fun t => ⟨p t, hp t⟩, p.continuous.subtype_mk hp⟩, Subtype.ext p.source,
      Subtype.ext p.target⟩
  have key : IsotopicThrough (fixing (insert (K.cap.disc₂ 0 : K.base) (K.offFoot : Set K.base)ᶜ))
      (G 1) (G' 1) := isotopicThrough_of_homotopic_tracks finite_compl_offFoot hG hGU hG0
    (G := fun t => onOpens K.offFoot ⟨G' t, hGU' t⟩) (continuous_onOpens hG' hGU')
    (onOpens_eq_one _ hG0') (g := ⟨G' 1, hGU' 1⟩) rfl (τ := lift τ (h1 H hH).1)
    (τ' := lift τ' (h1 H' hH').1) hτ (fun t => Subtype.ext (hτ' t))
    ((homotopic_of_mem H hH (p' := lift γ (h1 H hH).2) (fun _ => rfl) fun _ => rfl).trans
      (homotopic_of_mem H' hH' (fun _ => rfl) fun _ => rfl).symm)
  rwa [insert_compl_offFoot, show G 1 = h.toDiffeomorph.toHomeomorph from Homeomorph.ext hG1,
    show G' 1 = h'.toDiffeomorph.toHomeomorph from Homeomorph.ext hG1'] at key

/-- A relation between the dual circles of a cut that sees neither isotopies nor twists about the
circle of the cut. -/
structure IsInvariantRel (K : Cut F) (r : K.Dual → K.Dual → Prop) : Prop where
  equivalence : Equivalence r
  of_isTrivial {g : Diffeo F F} {h : Diffeo K.base K.base} (hK : K.Induces K g h)
    (hg : g.IsTrivial) {e e' : K.Dual} (he : g '' e.curve.range = e'.curve.range) : r e e'
  of_isTwist {g : Diffeo F F} (hg : K.IsTwist g) {e e' : K.Dual}
    (he : g '' e.curve.range = e'.curve.range) : r e e'

namespace IsInvariantRel

variable {r : K.Dual → K.Dual → Prop}

/-- Diffeomorphisms that are isotopic after surgery, the new points at rest, carry a dual circle to
related ones. -/
theorem of_isotopicThrough (hr : K.IsInvariantRel r) {g g' : Diffeo F F}
    {h h' : Diffeo K.base K.base} (hK : K.Induces K g h) (hK' : K.Induces K g' h')
    (hh : ∀ z ∈ K.cap.centres, ∀ᶠ y in 𝓝 z, h y = y)
    (hh' : ∀ z ∈ K.cap.centres, ∀ᶠ y in 𝓝 z, h' y = y)
    (hi : IsotopicThrough (fixing (insert K.base.point K.cap.centres))
      h.toDiffeomorph.toHomeomorph h'.toDiffeomorph.toHomeomorph)
    {e e₁ e₂ : K.Dual} (h₁ : g '' e.curve.range = e₁.curve.range)
    (h₂ : g' '' e.curve.range = e₂.curve.range) : r e₁ e₂ := by
  have hk := hK.symm.trans hK'
  have hkh : ∀ z ∈ K.cap.centres, ∀ᶠ y in 𝓝 z, h.symm.trans h' y = y := fun z hz => by
    filter_upwards [hh z hz, hh' z hz] with y hy hy'
    exact (congrArg h' (Diffeo.symm_apply_eq hy)).trans hy'
  have hki : IsotopicThrough (fixing (insert K.base.point K.cap.centres))
      (h.symm.trans h').toDiffeomorph.toHomeomorph 1 :=
    (congrArg (IsotopicThrough _ _) (mul_inv_cancel h.toDiffeomorph.toHomeomorph)).mp
      (hi.symm.mul (.refl (inv_mem hi.mem_left)))
  obtain ⟨t, k, htK, htw, ht⟩ := exists_twist_isTrivial hk (fun x => hk.eventually_eq hkh) hki
  obtain ⟨e₃, h₃⟩ := e₂.exists_image_of_image_curve htK.image_curve
  have h₁₂ : g.symm.trans g' '' e₁.curve.range = e₂.curve.range := by
    rw [← h₁, ← h₂, image_image]
    exact image_congr fun x _ => congrArg g' (g.toDiffeomorph.symm_apply_apply x)
  refine hr.equivalence.trans (hr.of_isTrivial (hk.trans htK) ht (e' := e₃) ?_)
    (hr.equivalence.symm (hr.of_isTwist htw h₃))
  rw [← h₃, ← h₁₂, image_image]
  rfl

/-- The maps of the capped surface that keep straight dual circles related. -/
def group (hr : K.IsInvariantRel r) : Subgroup (K.base ≃ₜ K.base) where
  carrier := {φ | ∃ (g : Diffeo F F) (h : Diffeo K.base K.base), K.Induces K g h ∧
    (∀ z ∈ K.cap.centres, ∀ᶠ y in 𝓝 z, h y = y) ∧ φ = h.toDiffeomorph.toHomeomorph ∧
      ∀ {e e' : K.Dual}, e.IsStraight → g '' e.curve.range = e'.curve.range → r e e'}
  one_mem' := by
    have hK : K.Induces K (.refl F) (.refl K.base) := ⟨image_id _, fun _ _ => rfl⟩
    exact ⟨_, _, hK, fun _ _ => .of_forall fun _ => rfl, rfl, fun _ =>
      hr.of_isTrivial hK (Diffeo.isTrivial_of_apply_eq _ fun _ => rfl)⟩
  mul_mem' := by
    rintro _ _ ⟨g, h, hK, hh, rfl, hg⟩ ⟨g', h', hK', hh', rfl, hg'⟩
    refine ⟨g'.trans g, h'.trans h, hK'.trans hK, fun z hz => ?_, rfl, fun {e e'} he h₁ => ?_⟩
    · filter_upwards [hh z hz, hh' z hz] with y hy hy'
      exact (congrArg h hy').trans hy
    · obtain ⟨e₂, h₂⟩ := e.exists_image_of_image_curve hK'.image_curve
      refine hr.equivalence.trans (hg' he h₂)
        (hg (he.image (fun x => hK'.eventually_eq hh') h₂) ?_)
      rw [← h₁, ← h₂, image_image]
      rfl
  inv_mem' := by
    rintro _ ⟨g, h, hK, hh, rfl, hg⟩
    have hh' : ∀ z ∈ K.cap.centres, ∀ᶠ y in 𝓝 z, h.symm y = y := fun z hz =>
      (hh z hz).mono fun y => Diffeo.symm_apply_eq
    refine ⟨g.symm, h.symm, hK.symm, hh', rfl, fun {e e'} he h₁ => hr.equivalence.symm
      (hg (he.image (fun x => hK.symm.eventually_eq hh') h₁) ?_)⟩
    rw [← h₁, image_image]
    exact (image_congr fun x _ => g.toDiffeomorph.apply_symm_apply x).trans (image_id' _)

/-- **Dual circles whose closed curve dies.** A relation between dual circles that sees neither
isotopies nor twists about the circle of the cut, nor suitable pushes of the second new point round
the circles that bound in a handlebody, holds for any two dual circles whose arcs form a closed
curve that dies there. -/
theorem of_near (hr : K.IsInvariantRel r) {X : Body K.base} {n : ℕ}
    {s : Fin n → SimpleClosedCurve (𝓡 2) K.base} (hX : X.IsOfSystem s)
    (hpush : ∀ (d : SimpleClosedCurve (𝓡 2) K.base)
      (γ : Path (K.cap.disc₂ 0 : K.base) (K.cap.disc₂ 0)), (∀ t, γ t = d t) → X.Bounds d →
        d.range ⊆ K.offFoot → ∀ e : K.Dual, e.IsStraight →
          ∃ (g : Diffeo F F) (h : Diffeo K.base K.base) (e' : K.Dual), K.IsFootPush γ h ∧
            K.Induces K g h ∧ g '' e.curve.range = e'.curve.range ∧ r e e')
    {e e' : K.Dual} (h : e.Near X e') : r e e' := by
  obtain ⟨u, a, a', ha, ha', haX⟩ := h
  -- the dual circles made straight
  obtain ⟨g₁, h₁, e₁, hK₁, hg₁, hh₁, he₁, hs₁⟩ := e.exists_isStraight
  obtain ⟨g₂, h₂, e₂, hK₂, hg₂, hh₂, he₂, hs₂⟩ := e'.exists_isStraight
  refine hr.equivalence.trans (hr.of_isTrivial hK₁ hg₁ he₁)
    (hr.equivalence.trans ?_ (hr.equivalence.symm (hr.of_isTrivial hK₂ hg₂ he₂)))
  have hc : ∀ {h : Diffeo K.base K.base},
      IsSmoothlyIsotopicToId (𝓡 2) (insert K.base.point K.cap.centres) h →
        ∀ z ∈ K.cap.centres, h z = z := fun ⟨A, _, _, _, _, _, hP, _, h1⟩ z hz =>
    (h1 z).symm.trans (hP 1 z (.inr hz))
  obtain ⟨b₁, hb₁, hab₁⟩ := exists_moved_path hh₁ a
  obtain ⟨b₂, hb₂, hab₂⟩ := exists_moved_path hh₂ a'
  have hb₁e : ∀ t, b₁ t ∈ e₁.arc := fun t => by
    rw [hb₁, ← Dual.image_arc hK₁ (hc hh₁) he₁]
    exact mem_image_of_mem _ (ha t)
  have hb₂e : ∀ t, b₂ t ∈ e₂.arc := fun t => by
    rw [hb₂, ← Dual.image_arc hK₂ (hc hh₂) he₂]
    exact mem_image_of_mem _ (ha' t)
  -- one arc is carried to the other, and the second new point runs through a loop
  obtain ⟨h₀, hh₀, ha₀, hi₀⟩ := Dual.exists_image_arc hs₁ hs₂
  obtain ⟨g₀, hK₀, hg₀⟩ := K.exists_induces_of_eventually_eq h₀ hh₀
  have he₀ := Dual.image_curve_of_image_arc hs₁ hs₂ hK₀ (fun x hx => (hg₀ x hx).self_of_nhds) ha₀
  obtain ⟨L, hL, hLU, hL0, hL1, τ, hτ⟩ := Surface.exists_track_of_isotopicThrough_one
    (G := fixing (K.offFoot : Set K.base)ᶜ) (x := (K.cap.disc₂ 0 : K.base))
    (f := h₀.toDiffeomorph.toHomeomorph) (by rw [compl_offFoot]; exact hi₀)
    (hh₀ _ (.inr rfl)).self_of_nhds
  have hbτ : (b₁.trans τ).Homotopic b₂ := by
    let b : Path (K.cap.disc₁ 0 : K.base) (K.cap.disc₂ 0) :=
      ⟨⟨fun t => h₀ (b₁ t), h₀.toDiffeomorph.continuous.comp b₁.continuous⟩,
        (congrArg h₀ b₁.source).trans (hh₀ _ (.inl rfl)).self_of_nhds,
        (congrArg h₀ b₁.target).trans (hh₀ _ (.inr rfl)).self_of_nhds⟩
    refine (homotopic_trans_track hL hL0 (fun t => hLU t _ fun h => h.2 rfl) hτ (b' := b)
      fun t => ?_).trans (e₂.homotopic_of_mem_arc b b₂ (fun t => ?_) hb₂e)
    · rw [hL1]
      rfl
    · rw [← ha₀]
      exact mem_image_of_mem _ (hb₁e t)
  -- the loop is a product of pushes
  refine Exists.elim (hX.exists_isotopicThrough finite_compl_offFoot
    (q := ⟨K.cap.disc₂ 0, mem_offFoot⟩) (Γ := hr.group) (fun d γ hγ hXd hdU => ?_) hL hLU hL0 hτ
    (u.trans b₁) (fromPath_track_mem haX hab₁ hab₂ hbτ)) ?_
  · obtain ⟨g, h, e₃, hp, hK, he₃, -⟩ := hpush d γ hγ hXd hdU e₁ hs₁
    obtain ⟨G, ρ, H, hG, hGU, hG0, hG1, hρ, hH⟩ := hp.exists_isotopy
    refine ⟨G, ρ, H, hG, hGU, hG0, ⟨g, h, hK, hp.eventually_eq, Homeomorph.ext hG1,
      fun {e e'} hs he => ?_⟩, hρ, hH⟩
    obtain ⟨g', h', e₄, hp', hK', he₄, hr₄⟩ := hpush d γ hγ hXd hdU e hs
    exact hr.equivalence.trans hr₄ (hr.of_isotopicThrough hK' hK hp'.eventually_eq
      hp.eventually_eq (hp'.isotopicThrough hp) he₄ he)
  · rintro _ ⟨⟨g, h, hK, hh, rfl, hg⟩, hi⟩
    obtain ⟨e₃, he₃⟩ := e₁.exists_image_of_image_curve hK.image_curve
    refine hr.equivalence.trans (hg hs₁ he₃) (hr.of_isotopicThrough hK hK₀ hh hh₀ ?_ he₃ he₀)
    rw [← insert_compl_offFoot, ← hL1]
    exact hi.symm

end IsInvariantRel

end Cut

namespace BendTheory

variable {C : Type u} [Category.{v} C] {T : BendTheory C}

/-- Births see neither isotopies nor twists about the circle. -/
theorem isInvariantRel_birth (P : T.Pair K.base) :
    K.IsInvariantRel fun e e' => T.birth K e P = T.birth K e' P where
  equivalence := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  of_isTrivial hK hg e e' he := by
    have h1 := Arrow.move_handle hK he (⟨P, 𝟙 _⟩ : T.Arrow P K.base)
    rw [Arrow.move_of_isTrivial hg, Arrow.move_of_isTrivial (hK.isTrivial hg)] at h1
    obtain ⟨_, h2⟩ := Arrow.exists_comp_eqToHom h1
    simpa [Arrow.handle] using h2
  of_isTwist hg _ _ he := T.birth_twist hg he P

variable (T) in
/-- **Births do not see pushes** of the second new point round circles that bound in the second
handlebody: for every straight dual circle there is a push that keeps the birth. -/
def PushesAgree : Prop :=
  ∀ {F : BasedSurface} {K : Cut F} (P : T.Pair K.base) (d : SimpleClosedCurve (𝓡 2) K.base)
    (γ : Path (K.cap.disc₂ 0 : K.base) (K.cap.disc₂ 0)), (∀ t, γ t = d t) →
      (T.upper P).Bounds d → d.range ⊆ K.offFoot → ∀ e : K.Dual, e.IsStraight →
        ∃ (g : Diffeo F F) (h : Diffeo K.base K.base) (e' : K.Dual), K.IsFootPush γ h ∧
          K.Induces K g h ∧ g '' e.curve.range = e'.curve.range ∧ T.birth K e P = T.birth K e' P

/-- **Births see only the class of the dual circle** in the second handlebody, if they do not see
pushes. -/
theorem PushesAgree.birthsAgree (hT : T.PushesAgree) : T.BirthsAgree := fun _ _ _ P h => by
  obtain ⟨_, _, hs⟩ := T.exists_system P
  exact (isInvariantRel_birth P).of_near hs (hT P) h

end BendTheory

end FurtherProofs.FloerNaturality

end
