import Canon.Lemmas.Links2.Proofs.SurfaceKnot.EventJet
import Canon.Lemmas.Links2.Proofs.SurfaceKnot.ModelJet
import Canon.Lemmas.Links2.Proofs.SurfaceKnot.Singularities
import Canon.Lemmas.SurfaceKnot.OfKnot
import Canon.Lemmas.SurfaceKnot.Perturb.Generic
import Canon.Lemmas.SurfaceKnot.TwoSpheres
import Canon.Published2.SurfaceDiagram.GenericFamily

/-!
# Generic one-parameter families of surfaces

The proof of the invariance of the state sum moves a surface through a family in general position, a
condition on the derivatives of the projection. In the official notion a family is generic at a time
when its projection is so, or when it is so but for one of the seven Roseman moves over one point.
The official notion implies that of the proof. The converse fails: the proof asks nothing of points
where only two sheets meet, and allows events over several points at the same time.

## Main definitions

* `Published2.Links.SurfaceKnot.EventJet`: the sheets over a Roseman move to second order.
* `Published2.Links.SurfaceKnot.coveredSphere`: two spheres with the same projection.

## Main results

* `Published2.Links.SurfaceKnot.isGenericAt`: an officially generic time is in general position.
* `Published2.Links.SurfaceKnot.isGenericAt_coveredSphere`: the converse fails.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff RealInnerProductSpace

namespace Published2.Links.SurfaceKnot

open _root_.SurfaceKnot (Atlas Family E2 E3 E4 RosemanMoveType HasEvent)

variable {M : Type*} [TopologicalSpace M] {A : Atlas M}

/-- The sheets of a family over a point of three-space where a Roseman move happens, to second
order. -/
structure EventJet (e : Family A) (t : ℝ) (T : RosemanMoveType) (x : E3) where
  /-- The points over `x`. -/
  point : Fin T.numSheets → M
  /-- They are different. -/
  point_injective : Function.Injective point
  /-- They are all points over `x`. -/
  shadow_eq_iff : ∀ b, e.shadow t b = x ↔ ∃ i, point i = b
  /-- The differential of the change of coordinates on a sheet. -/
  source : Fin T.numSheets → E2 →L[ℝ] E2
  /-- It is bijective. -/
  source_bijective : ∀ i, Function.Bijective (source i)
  /-- The differential of the change of coordinates of three-space. -/
  target : E3 →L[ℝ] E3
  /-- It is bijective. -/
  target_bijective : Function.Bijective target
  /-- The second derivative of the change of coordinates of three-space along a vector. -/
  second : E3 → E3
  /-- The second derivative vanishes at zero. -/
  second_zero : second 0 = 0
  /-- The velocity of the change of coordinates of three-space. -/
  velocity : E3
  /-- The speed of the change of time. -/
  speed : ℝ
  /-- The speed is not zero. -/
  speed_ne_zero : speed ≠ 0
  /-- The differentials of the sheets. -/
  shadowDeriv_eq : ∀ i w, e.shadowDeriv t (point i) (source i w) = target (modelDiff T i w)
  /-- The second derivatives of the sheets. -/
  exists_shadowSecond_eq : ∀ i w, ∃ u,
    e.shadowSecond t (point i) (source i w) + e.shadowDeriv t (point i) u =
      second (modelDiff T i w) + target ((2 : ℝ) • modelQuad T i w)
  /-- The velocities of the sheets. -/
  exists_shadowVelocity_eq : ∀ i, ∃ u,
    e.shadowVelocity t (point i) + e.shadowDeriv t (point i) u =
      velocity + speed • target (modelVelocity T i)

/-- The sheets over an event. -/
theorem nonempty_eventJet [CompactSpace M] [T2Space M] {e : Family A} {t : ℝ} {T : RosemanMoveType}
    {x : E3} (h : HasEvent (fun s => member e (s + (t - 1 / 2))) T x) :
    Nonempty (EventJet e t T x) := by
  obtain ⟨a, τ, φ, Φ, ha, hx, hτ0, hτ, hτ', -, hΦ, hΦ', hφ⟩ := h
  choose T' hT' hT'' using fun i => exists_jet_eq (e := e) (t := t) (hφ i).1 (hφ i).2.1 (hφ i).2.2.1
    hΦ hτ0 (hφ i).2.2.2 (model_smul T i)
  exact ⟨{
    point := a
    point_injective := ha
    shadow_eq_iff := fun b => by
      have := hx b
      simp only [add_sub_cancel] at this
      exact this
    source := T'
    source_bijective := hT'
    target := fderiv ℝ (fun q => Φ (1 / 2, q)) 0
    target_bijective := hΦ'
    second := fun l => fderiv ℝ (fderiv ℝ fun z => Φ (1 / 2, z)) 0 l l
    second_zero := by simp
    velocity := fderiv ℝ Φ (1 / 2, 0) (1, 0)
    speed := deriv τ (1 / 2)
    speed_ne_zero := hτ'
    shadowDeriv_eq := fun i w => (hT'' i w).1
    exists_shadowSecond_eq := fun i w => (hT'' i w).2
    exists_shadowVelocity_eq := fun i => exists_velocity_eq (hφ i).1 (hφ i).2.1 hΦ hτ0 hτ
      (hφ i).2.2.2 (model_zero T i) }⟩

namespace EventJet

variable {e : Family A} {t : ℝ} {T : RosemanMoveType} {x : E3} (J : EventJet e t T x)

include J

/-- Tangent vectors of a sheet in the coordinates of the model. -/
theorem exists_source_eq (i : Fin T.numSheets) (v : E2) :
    ∃ w, J.source i w = v ∧ e.shadowDeriv t (J.point i) v = J.target (modelDiff T i w) := by
  obtain ⟨w, rfl⟩ := (J.source_bijective i).2 v
  exact ⟨w, rfl, J.shadowDeriv_eq i w⟩

/-- Points over the event are points of different sheets. -/
theorem exists_eq_point {n : ℕ} {p : Fin n → M} (hp : e.IsMultiple t p)
    (hx : ∀ i, e.shadow t (p i) = x) :
    ∃ σ : Fin n → Fin T.numSheets, Function.Injective σ ∧ (fun i => J.point (σ i)) = p := by
  choose σ hσ using fun i => (J.shadow_eq_iff (p i)).1 (hx i)
  exact ⟨σ, fun i j hij => hp.1 (by rw [← hσ i, ← hσ j, hij]), funext hσ⟩

/-- The kernel of the differential of a sheet. -/
theorem exists_ker {i : Fin T.numSheets} {v : E2} (hv : v ≠ 0)
    (h : e.shadowDeriv t (J.point i) v = 0) :
    ∃ w, w ≠ 0 ∧ J.source i w = v ∧ modelDiff T i w = 0 := by
  obtain ⟨w, rfl, hw⟩ := J.exists_source_eq i v
  exact ⟨w, fun h0 => hv (by rw [h0, map_zero]), rfl,
    J.target_bijective.1 ((hw.symm.trans h).trans (map_zero _).symm)⟩

/-- Where at least three sheets meet they are immersed. -/
theorem isImmersedAt (h : 3 ≤ T.numSheets) (i : Fin T.numSheets) :
    e.IsImmersedAt t (J.point i) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  by_contra hv0
  obtain ⟨w, hw0, -, hw⟩ := J.exists_ker hv0 hv
  exact absurd (of_modelDiff_eq_zero T i w hw0 hw).2.1 (by omega)

/-- A point that is not immersed has a kernel. -/
theorem exists_branch {i : Fin T.numSheets} (h : ¬ e.IsImmersedAt t (J.point i)) :
    ∃ w, w ≠ 0 ∧ modelDiff T i w = 0 := by
  by_contra! h'
  refine h ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
  by_contra hv0
  obtain ⟨w, hw0, -, hw⟩ := J.exists_ker hv0 hv
  exact h' w hw0 hw

/-- Branch points over the event are nondegenerate. -/
theorem branch (i : Fin T.numSheets) : e.shadowDeriv t (J.point i) ≠ 0 ∧
    ∀ v, v ≠ 0 → e.shadowDeriv t (J.point i) v = 0 →
      ∀ z, e.shadowDeriv t (J.point i) z ≠ e.shadowSecond t (J.point i) v := by
  constructor
  · intro h0
    obtain ⟨w, hw⟩ := exists_modelDiff_ne_zero T i
    refine hw (J.target_bijective.1 ?_)
    rw [← J.shadowDeriv_eq, h0, map_zero]
    rfl
  · intro v hv0 hv z hz
    obtain ⟨w, hw0, rfl, hw⟩ := J.exists_ker hv0 hv
    obtain ⟨u, hu⟩ := J.exists_shadowSecond_eq i w
    rw [← hz, ← map_add, hw, J.second_zero, zero_add] at hu
    obtain ⟨w', -, hw'⟩ := J.exists_source_eq i (z + u)
    exact (of_modelDiff_eq_zero T i w hw0 hw).2.2 w' (J.target_bijective.1 (hw'.symm.trans hu))

/-- Two of at least three sheets over the event are transverse. -/
theorem cross₃_ne_zero (h : 3 ≤ T.numSheets) {i j : Fin T.numSheets} (hij : i ≠ j) :
    _root_.SurfaceKnot.cross₃ (e.normal t (J.point i)) (e.normal t (J.point j)) ≠ 0 := by
  intro h0
  have hi := J.isImmersedAt h i
  have h1 := _root_.SurfaceKnot.inner_eq_zero_of_cross₃_eq_zero h0
    ((e.isImmersedAt_iff t _).1 (J.isImmersedAt h j))
    (e.inner_normal_shadowDeriv t (J.point j) (J.source j !₂[1, 1]))
  rw [Family.normal, Family.shadowTangent_eq, Family.shadowTangent_eq] at h1
  obtain ⟨v, hv⟩ := _root_.SurfaceKnot.exists_eq_of_inner_cross₃_eq_zero hi h1
  obtain ⟨w, -, hw⟩ := J.exists_source_eq i v
  rw [J.shadowDeriv_eq, hw] at hv
  exact modelDiff_ne h hij.symm w (J.target_bijective.1 hv).symm

/-- A common tangent vector of sheets over the event is one of the sheets of the model. -/
theorem exists_tangent {n : ℕ} [NeZero n] {σ : Fin n → Fin T.numSheets} {w : Fin n → E2}
    (hw : ∀ i j, e.shadowDeriv t (J.point (σ i)) (w i) = e.shadowDeriv t (J.point (σ j)) (w j)) :
    ∃ (d : E3) (z : Fin n → E2), ∀ i, J.source (σ i) (z i) = w i ∧ modelDiff T (σ i) (z i) = d := by
  choose z hz hz' using fun i => J.exists_source_eq (σ i) (w i)
  refine ⟨modelDiff T (σ 0) (z 0), z, fun i => ⟨hz i, J.target_bijective.1 ?_⟩⟩
  rw [← hz' i, ← hz' 0, hw]

/-- All sheets over the event do not move on with one point in common. -/
theorem velocity_ne (h : 3 ≤ T.numSheets) {n : ℕ} [NeZero n] {σ : Fin n → Fin T.numSheets}
    (hσ : Function.Surjective σ) (z : Fin n → E2) :
    ¬ ∀ i j, e.shadowDeriv t (J.point (σ i)) (z i) + e.shadowVelocity t (J.point (σ i)) =
      e.shadowDeriv t (J.point (σ j)) (z j) + e.shadowVelocity t (J.point (σ j)) := by
  intro hz
  choose y hy using J.exists_shadowVelocity_eq
  choose w hw hw' using fun i => J.exists_source_eq (σ i) (z i - y (σ i))
  have key : ∀ i, J.target (modelDiff T (σ i) (w i) + J.speed • modelVelocity T (σ i)) =
      e.shadowDeriv t (J.point (σ i)) (z i) + e.shadowVelocity t (J.point (σ i)) - J.velocity := by
    intro i
    rw [map_add, map_smul, ← hw', map_sub, ← sub_eq_iff_eq_add'.2 (hy (σ i))]
    abel
  refine not_forall_modelVelocity h J.speed_ne_zero
    (modelDiff T (σ 0) (w 0) + J.speed • modelVelocity T (σ 0)) fun k => ?_
  obtain ⟨i, rfl⟩ := hσ k
  exact ⟨w i, J.target_bijective.1 (by rw [key, key, hz i 0])⟩

/-- At least three sheets over the event contain no non-zero vector of zero image. -/
theorem eq_zero_of_source (h : 3 ≤ T.numSheets) {n : ℕ} {σ : Fin n → Fin T.numSheets}
    {w z : Fin n → E2} (hz : ∀ i, J.source (σ i) (z i) = w i ∧ modelDiff T (σ i) (z i) = 0) :
    w = 0 := by
  funext i
  refine J.isImmersedAt h (σ i) ?_
  rw [← (hz i).1, J.shadowDeriv_eq, (hz i).2, map_zero, Pi.zero_apply, map_zero]

/-- Three of four sheets over the event have no tangent vector in common. -/
theorem eq_zero_of_four (h : 4 ≤ T.numSheets) {σ : Fin 3 → Fin T.numSheets}
    (hσ : Function.Injective σ) {w : Fin 3 → E2}
    (hw : ∀ i j, e.shadowDeriv t (J.point (σ i)) (w i) = e.shadowDeriv t (J.point (σ j)) (w j)) :
    w = 0 := by
  obtain ⟨d, z, hz⟩ := J.exists_tangent hw
  have hcard : (Finset.univ.image σ)ᶜ.card = 1 := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ hσ, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fin]
    have := numSheets_le T
    omega
  obtain ⟨j, hj⟩ := Finset.card_eq_one.1 hcard
  obtain rfl : d = 0 := eq_zero_of_modelDiff h j fun i hi => by
    have hi' : i ∈ Finset.univ.image σ := by
      by_contra hi'
      exact hi (Finset.mem_singleton.1 (hj ▸ Finset.mem_compl.2 hi'))
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hi'
    exact ⟨z k, (hz k).2⟩
  exact J.eq_zero_of_source (by omega) hz

/-- Three sheets over the event have no curve in common up to second order. -/
theorem second_ne {σ : Fin 3 → Fin T.numSheets} (hσ : Function.Injective σ) {w : Fin 3 → E2}
    (hw0 : w ≠ 0)
    (hw : ∀ i j, e.shadowDeriv t (J.point (σ i)) (w i) = e.shadowDeriv t (J.point (σ j)) (w j))
    (z : Fin 3 → E2) :
    ¬ ∀ i j, e.shadowDeriv t (J.point (σ i)) (z i) + e.shadowSecond t (J.point (σ i)) (w i) =
      e.shadowDeriv t (J.point (σ j)) (z j) + e.shadowSecond t (J.point (σ j)) (w j) := by
  intro hz
  have h3 : 3 ≤ T.numSheets := by simpa using Fintype.card_le_of_injective σ hσ
  rcases h3.eq_or_lt with h | h
  swap
  · exact hw0 (J.eq_zero_of_four h hσ hw)
  have hσ' : Function.Surjective σ :=
    ((Fintype.bijective_iff_injective_and_card σ).2 ⟨hσ, by simpa using h⟩).2
  obtain ⟨d, y, hy⟩ := J.exists_tangent hw
  choose u hu using fun i => J.exists_shadowSecond_eq (σ i) (y i)
  choose v _ hv using fun i => J.exists_source_eq (σ i) (z i - u i)
  have key : ∀ i, J.target (modelDiff T (σ i) (v i) + (2 : ℝ) • modelQuad T (σ i) (y i)) =
      e.shadowDeriv t (J.point (σ i)) (z i) + e.shadowSecond t (J.point (σ i)) (w i) -
        J.second d := by
    intro i
    have := hu i
    rw [(hy i).1, (hy i).2] at this
    rw [map_add, ← hv, map_sub, ← sub_eq_iff_eq_add'.2 this]
    abel
  obtain rfl : d = 0 := eq_zero_of_modelQuad h3
    (e := modelDiff T (σ 0) (v 0) + (2 : ℝ) • modelQuad T (σ 0) (y 0)) fun k => by
      obtain ⟨i, rfl⟩ := hσ' k
      exact ⟨y i, (hy i).2, v i, J.target_bijective.1 (by rw [key, key, hz i 0])⟩
  exact hw0 (J.eq_zero_of_source h3 hy)

end EventJet

variable [CompactSpace M] [T2Space M] {e : Family A} {t : ℝ}

/-- **Generic one-parameter families.** At a time at which a family is generic in the official
sense, that is regular but for a Roseman move over one point, it is in general position in the sense
of the proof. -/
theorem isGenericAt (h : Published2.SurfaceDiagram.IsGenericAt (member e) t) : e.IsGenericAt t := by
  rcases h with h | ⟨T, x, hT, hx⟩
  · exact (isRegularAt h).isGenericAt
  obtain ⟨J⟩ := nonempty_eventJet hT
  -- away from the event the projection is regular
  have hbranch : ∀ a b, ¬ e.IsImmersedAt t a → e.shadow t b = e.shadow t a → b ≠ a →
      e.shadow t a = x := fun a b ha hb hba => by
    by_contra hne
    exact hba ((hx _ hne).branch_alone a b rfl hb ha)
  have hdouble : ∀ a b, a ≠ b → e.shadow t b = e.shadow t a →
      _root_.SurfaceKnot.cross₃ (e.normal t a) (e.normal t b) = 0 → e.shadow t a = x :=
    fun a b hab hb h0 => by
      by_contra hne
      have := (hx _ hne).double a b hab rfl hb
      rw [normal_member, normal_member,
        ← _root_.SurfaceKnot.cross₃_ne_zero_iff_linearIndependent] at this
      exact this h0
  have htriple : ∀ p : Fin 3 → M, e.IsMultiple t p →
      _root_.SurfaceKnot.det₃ (e.normal t (p 0)) (e.normal t (p 1)) (e.normal t (p 2)) = 0 →
      ∀ i, e.shadow t (p i) = x := fun p hp h0 i => by
    by_contra hne
    have := (hx _ hne).triple (p 0) (p 1) (p 2) (hp.1.ne (by decide)) (hp.1.ne (by decide))
      (hp.1.ne (by decide)) (hp.2 0 i) (hp.2 1 i) (hp.2 2 i)
    rw [normal_member, normal_member, normal_member,
      ← _root_.SurfaceKnot.det₃_ne_zero_iff_linearIndependent] at this
    exact this h0
  have hfour : ∀ p : Fin 4 → M, e.IsMultiple t p → ∀ i, e.shadow t (p i) = x := fun p hp i => by
    by_contra hne
    exact (hx _ hne).no_quadruple p hp.1 fun j => hp.2 j i
  have hσ3 : ∀ {σ : Fin 3 → Fin T.numSheets}, Function.Injective σ → 3 ≤ T.numSheets :=
    fun hσ => by simpa using Fintype.card_le_of_injective _ hσ
  have hσ4 : ∀ {σ : Fin 4 → Fin T.numSheets}, Function.Injective σ → 4 = T.numSheets :=
    fun hσ => le_antisymm (by simpa using Fintype.card_le_of_injective _ hσ) (numSheets_le T)
  refine ⟨fun a ha => ?_, fun a b c ha hb hc hba hca => ?_, fun a b ha hb hba => ?_,
    fun p hp h0 => ?_, fun p hp h0 z hz => ?_, fun p hp w hw0 hw z => ?_, fun p hp h0 => ?_,
    fun p hp z => ?_, fun p hp => ?_⟩
  · by_cases hax : e.shadow t a = x
    · obtain ⟨i, rfl⟩ := (J.shadow_eq_iff a).1 hax
      exact J.branch i
    · exact of_isWhitneyUmbrella (((hx _ hax).immersed_or_umbrella a rfl).resolve_left ha)
  · have hax := hbranch a b ha hb hba
    obtain ⟨i, rfl⟩ := (J.shadow_eq_iff a).1 hax
    obtain ⟨j, rfl⟩ := (J.shadow_eq_iff b).1 (hb.trans hax)
    obtain ⟨k, rfl⟩ := (J.shadow_eq_iff c).1 (hc.trans hax)
    obtain ⟨w, hw0, hw⟩ := J.exists_branch ha
    obtain ⟨hi, hT, -⟩ := of_modelDiff_eq_zero T i w hw0 hw
    have hji : (j : ℕ) ≠ i := fun h => hba (congrArg _ (Fin.ext h))
    have hki : (k : ℕ) ≠ i := fun h => hca (congrArg _ (Fin.ext h))
    exact congrArg _ (Fin.ext (by omega))
  · have hax := hbranch a b ha hb hba
    obtain ⟨i, rfl⟩ := (J.shadow_eq_iff a).1 hax
    obtain ⟨j, rfl⟩ := (J.shadow_eq_iff b).1 (hb.trans hax)
    by_contra hb'
    obtain ⟨w, hw0, hw⟩ := J.exists_branch ha
    obtain ⟨w', hw0', hw'⟩ := J.exists_branch hb'
    exact hba (congrArg _ (Fin.ext ((of_modelDiff_eq_zero T j w' hw0' hw').1.trans
      (of_modelDiff_eq_zero T i w hw0 hw).1.symm)))
  · have hx0 := hdouble (p 0) (p 1) (hp.1.ne (by decide)) (hp.2 1 0) h0
    obtain ⟨σ, hσ, rfl⟩ := J.exists_eq_point hp fun i => (hp.2 i 0).trans hx0
    exact J.cross₃_ne_zero (hσ3 hσ) (hσ.ne (by decide)) h0
  · obtain ⟨σ, hσ, rfl⟩ := J.exists_eq_point hp (htriple p hp h0)
    have h3 := hσ3 hσ
    obtain ⟨w, hw0, hw⟩ := _root_.SurfaceKnot.Family.exists_dependent_of_det₃_eq_zero
      (fun i => J.isImmersedAt h3 (σ i)) h0
    rcases h3.eq_or_lt with h | h
    · exact J.velocity_ne h3 ((Fintype.bijective_iff_injective_and_card σ).2
        ⟨hσ, by simpa using h⟩).2 z hz
    · exact hw0 0 (congrFun (J.eq_zero_of_four h hσ hw) 0)
  · have hover : ∀ i, e.shadow t (p i) = x := by
      by_contra! ⟨i, hi⟩
      refine hw0 (_root_.SurfaceKnot.Family.eq_zero_of_det₃_normal_ne_zero
        (fun h0 => hi (htriple p hp h0 i)) (fun j => ?_) hw)
      by_contra hj
      obtain ⟨k, hk⟩ := exists_ne j
      exact hi ((hp.2 i j).trans (hbranch _ _ hj (hp.2 k j) (hp.1.ne hk)))
    obtain ⟨σ, hσ, rfl⟩ := J.exists_eq_point hp hover
    exact J.second_ne hσ hw0 hw z
  · obtain ⟨σ, hσ, rfl⟩ := J.exists_eq_point hp (hfour p hp)
    have h4 := hσ4 hσ
    obtain ⟨w, hw0, hw⟩ := _root_.SurfaceKnot.Family.exists_dependent_of_det₃_eq_zero
      (p := fun i => J.point (σ (Fin.castSucc i)))
      (fun i => J.isImmersedAt (by omega) (σ (Fin.castSucc i))) h0
    exact hw0 0 (congrFun (J.eq_zero_of_four h4.le (hσ.comp (Fin.castSucc_injective 3)) hw) 0)
  · obtain ⟨σ, hσ, rfl⟩ := J.exists_eq_point hp (hfour p hp)
    have h4 := hσ4 hσ
    exact J.velocity_ne (by omega) ((Fintype.bijective_iff_injective_and_card σ).2
      ⟨hσ, by simpa using h4⟩).2 z
  · have h0 := hfour (p ∘ Fin.castSucc) (hp.comp (Fin.castSucc_injective 4)) 0
    obtain ⟨σ, hσ, rfl⟩ := J.exists_eq_point hp fun i => (hp.2 i 0).trans h0
    have h5 : 5 ≤ T.numSheets := by simpa using Fintype.card_le_of_injective _ hσ
    exact absurd (numSheets_le T) (by omega)

/-! ### A family that is in general position for the proof only -/

open _root_.SurfaceKnot.TwoSpheres

/-- Two unit spheres at rest that have the same projection. -/
def coveredSphere : Family (_root_.SurfaceKnot.atlas (pair 1).orientation) :=
  (pair 1).movingFamily (ψ := fun _ => .refl _ _ _) contDiff_snd

/-- Both spheres are the unit sphere about one point. -/
theorem shadow_coveredSphere (t : ℝ) (a : Two) :
    coveredSphere.shadow t a = EuclideanSpace.single 2 1 + (pt a).1 := by
  refine (shadow_pair 1 a).trans ?_
  rcases a with a | a <;> simp [centre]

/-- Over its sphere the projection is nowhere in general position. -/
theorem not_isGenericOver_coveredSphere (t : ℝ) (p : _root_.SurfaceKnot.ThreeSpheres.S) :
    ¬ (member coveredSphere t).IsGenericOver (EuclideanSpace.single 2 1 + p.1) := fun h => by
  have h1 := h.double (Sum.inl p : Two) (Sum.inr p : Two) Sum.inl_ne_inr
    (shadow_coveredSphere t (.inl p)) (shadow_coveredSphere t (.inr p))
  have hn (a : Two) : (member coveredSphere t).normal a = (pair 1).normal a :=
    (normal_member _ t a).trans ((pair 1).normal_movingFamily contDiff_snd t a)
  obtain ⟨l, hl, hl'⟩ := exists_normal_pair 1 (.inl p)
  obtain ⟨m, hm, hm'⟩ := exists_normal_pair 1 (.inr p)
  rw [hn, hn, hl', hm'] at h1
  exact hm (LinearIndependent.pair_iff.1 h1 m (-l) (by simp [pt, smul_smul, mul_comm])).1

/-- **The converse fails.** A sphere at rest over another one with the same projection is in general
position in the sense of the proof, which asks nothing of two sheets that touch, but not in the
official sense. -/
theorem isGenericAt_coveredSphere (t : ℝ) : coveredSphere.IsGenericAt t ∧
    ¬ Published2.SurfaceDiagram.IsGenericAt (member coveredSphere) t := by
  constructor
  · have himm (a : Two) : coveredSphere.IsImmersedAt t a :=
      ((pair 1).isImmersedAt_movingFamily contDiff_snd t a).2 (injective_shadowDeriv_pair 1 a)
    have hthree (p : Fin 3 → Two) : ¬ coveredSphere.IsMultiple t p := fun hp => by
      have hne {i j : Fin 3} (hij : i ≠ j) : (p i).isLeft ≠ (p j).isLeft :=
        isLeft_ne 1 (hp.2 i j) (hp.1.ne hij)
      have h01 := hne (i := 0) (j := 1) (by decide)
      have h02 := hne (i := 0) (j := 2) (by decide)
      have h12 := hne (i := 1) (j := 2) (by decide)
      revert h01 h02 h12
      cases (p 0).isLeft <;> cases (p 1).isLeft <;> cases (p 2).isLeft <;> simp
    have hfour (p : Fin 4 → Two) (hp : coveredSphere.IsMultiple t p) : False :=
      hthree _ (hp.comp (Fin.castSucc_injective 3))
    exact ⟨fun a h => absurd (himm a) h, fun a _ _ h => absurd (himm a) h,
      fun a _ h => absurd (himm a) h, fun p h => absurd h (hthree p),
      fun p h => absurd h (hthree p), fun p h => absurd h (hthree p), fun p h => (hfour p h).elim,
      fun p h => (hfour p h).elim, fun p hp => hfour _ (hp.comp (Fin.castSucc_injective 4))⟩
  · let p : _root_.SurfaceKnot.ThreeSpheres.S := ⟨EuclideanSpace.single 2 1, by simp⟩
    rintro (h | ⟨-, x, -, h⟩)
    · exact not_isGenericOver_coveredSphere t p (h _)
    · refine not_isGenericOver_coveredSphere t p (h _ fun h1 => ?_)
      refine not_isGenericOver_coveredSphere t (-p) (h _ fun h2 => ?_)
      have h3 := congrArg (fun y : E3 => y 2) (h1.trans h2.symm)
      norm_num [p] at h3

end Published2.Links.SurfaceKnot
