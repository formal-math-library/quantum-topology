/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Attach.Union
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.PushPart
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Tube
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Under

/-!
# Thirds of an annulus

An annulus of four triangles among those of a region is divided in three.  The collar of a slot is
attached to the region along the old annulus and has the three new annuli as its other free faces.
The old annulus may be folded along its upper circle.

## Main definitions

* `FurtherTheorems.GraphHQFT.third`: the thirds of the standard annulus.

## Main results

* `FurtherTheorems.GraphHQFT.isSeries_third`: they are three annuli in place of one.
* `FurtherTheorems.GraphHQFT.Region.exists_attachment`: the attached collar.
-/

open Function Set DefectTQFT HQFT FieldTheoryResults.PinchCollar
open FieldTheoryResults.CutExterior (wholeSegment)
open FieldTheoryResults.Orbifold (faceMapping)
open scoped unitInterval

universe w' v'

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- The height in the standard annulus of a height in one of its thirds, or in itself. -/
def thirdHeight (o e : Bool) (u : ℝ) : ℝ :=
  bif o then (bif e then u else 2 - u) / 3 else bif e then u else (2 + u) / 3

theorem thirdHeight_mem (o e : Bool) {u : ℝ} (hu : u ∈ I) : thirdHeight o e u ∈ I := by
  have h₀ := hu.1
  have h₁ := hu.2
  cases o <;> cases e <;> constructor <;> dsimp [thirdHeight] <;> linarith

/-- **The thirds of the standard annulus**, and the annulus itself for `false` and `true`. -/
def third (o e : Bool) : C(Circle × I, Circle × I) where
  toFun z := (z.1, ⟨thirdHeight o e z.2, thirdHeight_mem o e z.2.2⟩)
  continuous_toFun := by
    refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
    unfold thirdHeight
    cases o <;> cases e <;> dsimp <;> fun_prop

/-- Where the thirds meet, and where they meet the border of the annulus. -/
theorem third_eq_iff {o e o' e' : Bool} {m m' : Fin 4} {q q' : stdSimplex ℝ (Fin 3)}
    (h : (o, e) = (false, true) → ringHeight m q = 0 ∨ ringHeight m q = 1)
    (h' : (o', e') ≠ (false, true)) : third o e (ring m q) = third o' e' (ring m' q') ↔
      wedgeFace o e m q = wedgeFace o' e' m' q' := by
  have key : thirdHeight o e (ringHeight m q) = thirdHeight o' e' (ringHeight m' q') ↔
      ringHeight m q = ringHeight m' q' ∧ (e = e' ∨ ringHeight m q = 1) ∧
        (o = o' ∨ ringHeight m q = 0) := by
    obtain ⟨h₀, h₁⟩ := ringHeight_mem m q
    obtain ⟨h₀', h₁'⟩ := ringHeight_mem m' q'
    cases o <;> cases e <;> cases o' <;> cases e' <;> simp [thirdHeight] at h h' ⊢ <;> grind
  refine Prod.ext_iff.trans (Iff.trans (and_congr_right' (Subtype.ext_iff.trans key)) ?_)
  rw [wedgeFace_eq_iff, Prod.ext_iff, Subtype.ext_iff, and_assoc]
  rfl

/-- **The thirds are three annuli in place of one.** -/
theorem isSeries_third : IsSeries true fun o e m => (third o e).comp (ring m) where
  meets o e m o' e' m' h h' q q' := third_eq_iff (fun e => absurd e h) h'
  isRing m m' q q' := Iff.rfl
  border m q o e m' q' h hq := third_eq_iff (fun _ => hq) h
  cover := by
    rintro ⟨θ, u, h₀, h₁⟩
    refine iff_of_true (exists_ring_eq _) ?_
    have key : ∀ o e v, (o, e) ≠ (false, true) → v ∈ I → thirdHeight o e v = u →
        ∃ o e m q, (o, e) ≠ (false, true) ∧ third o e (ring m q) = (θ, ⟨u, h₀, h₁⟩) := by
      rintro o e v ho hv rfl
      obtain ⟨m, q, h⟩ := exists_ring_eq (θ, ⟨v, hv⟩)
      exact ⟨o, e, m, q, ho, by rw [h]; rfl⟩
    rcases le_total u (1 / 3) with h | h
    · exact key true true (3 * u) (by simp) ⟨by linarith, by linarith⟩ (by simp [thirdHeight])
    rcases le_total u (2 / 3) with h' | h'
    · exact key true false (2 - 3 * u) (by simp) ⟨by linarith, by linarith⟩
        (by simp [thirdHeight])
    · exact key false false (3 * u - 2) (by simp) ⟨by linarith, by linarith⟩
        (by simp [thirdHeight])
  apart o e m q m' q' _ h h' e' := by
    have h₁ : (ring m q).1 = (ring m' q').1 := (Prod.ext_iff.1 e').1
    rw [h, h'] at h₁
    have h₂ := congrArg (fun z : Circle => (z : ℂ)) h₁
    norm_num at h₂

/-- An embedding of the annuli. -/
theorem IsSeries.comp {W W' : Type*} [TopologicalSpace W] [TopologicalSpace W'] {a : Bool}
    {G : Bool → Bool → Fin 4 → C(stdSimplex ℝ (Fin 3), W)} (h : IsSeries a G) {g : C(W, W')}
    (hg : Injective g) : IsSeries a fun o e m => g.comp (G o e m) where
  meets o e m o' e' m' ho ho' q q' := hg.eq_iff.trans (h.meets o e m o' e' m' ho ho' q q')
  isRing m m' q q' := hg.eq_iff.trans (h.isRing m m' q q')
  border m q o e m' q' ho hq := hg.eq_iff.trans (h.border m q o e m' q' ho hq)
  cover w := by
    constructor
    · rintro ⟨m, q, rfl⟩
      obtain ⟨o, e, m', q', ho, h'⟩ := (h.cover _).1 ⟨m, q, rfl⟩
      exact ⟨o, e, m', q', ho, congrArg g h'⟩
    · rintro ⟨o, e, m, q, ho, rfl⟩
      obtain ⟨m', q', h'⟩ := (h.cover _).2 ⟨o, e, m, q, ho, rfl⟩
      exact ⟨m', q', congrArg g h'⟩
  apart o e m q m' q' ho hq hq' e' := h.apart o e m q m' q' ho hq hq' (hg e')

/-- **The collar of a slot is the solid torus under an annulus**, with one annulus on its roof and
the thirds of its floor. -/
theorem exists_slot_torus : ∃ Θ : C(slotPattern.Space, wedge × Circle), Bijective Θ ∧
    (∀ m q, Θ (slotFace false true m q) = roofMap (ring m q)) ∧
      ∀ o e m q, (o, e) ≠ (false, true) →
        Θ (slotFace o e m q) = floorMap (third o e (ring m q)) := by
  obtain ⟨Θ, hΘ, hr, hf⟩ := (isSeries_third.comp floorMap_injective).exists_collar
    (s := wholeSegment Nat.one_pos) [] rfl ⟨0, Nat.one_pos⟩ (ν := .id _) injective_id
      fun m q => rfl
  refine ⟨Θ, ⟨hΘ, range_eq_univ.1 (hr.trans range_id)⟩, fun m q => ?_, fun o e m q ho => ?_⟩
  · refine (hf true m q).1.trans ?_
    rw [seriesFace, if_pos rfl]
    rfl
  · cases o
    · refine (hf e m q).1.trans ?_
      rw [seriesFace, if_neg ho]
      rfl
    · exact (hf e m q).2

namespace Region

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x} {G : Type w'} [Group G]

/-- **The collar of a slot attached to a region** along an annulus of four triangles, which may be
folded along its upper circle.  The other free faces are those on the thirds of the annulus. -/
theorem exists_attachment (hP : P.IsRegular) (φ : FundamentalGroup.Concat X x ≃* G)
    {β : C(Circle × I, P.around.W)} {first : Fin 4 → P.Index}
    (hβ : ∀ m q, β (ring m q) = P.face (first m) q)
    (hfold : ∀ z z', β z = β z' → z = z' ∨ (z.2 : ℝ) = 1 ∧ (z'.2 : ℝ) = 1)
    (hother : ∀ i ∉ range first, ∀ q z, P.face i q = β z → (z.2 : ℝ) = 0 ∨ (z.2 : ℝ) = 1)
    {ι : Type} {f : ι → C(stdSimplex ℝ (Fin 3), P.around.W)}
    (hold : ∀ i ∉ range first, ∃ j, f j = P.face i)
    (hnew : ∀ o e m, (o, e) ≠ (false, true) → ∃ j, ∀ q, f j q = β (third o e (ring m q)))
    (hcases : ∀ j, (∃ i ∉ range first, f j = P.face i) ∨
      ∃ o e m, (o, e) ≠ (false, true) ∧ ∀ q, f j q = β (third o e (ring m q))) :
    ∃ h : P.Attachment f φ (slotPattern.collarSystem id) (Fin 4), h.first = first ∧
      (∀ m q, faceMapping (slotPattern.collarSystem id) (h.second m) q = slotFace false true m q) ∧
      ∀ o e m q, (o, e) ≠ (false, true) →
        h.place (slotFace o e m q) = β (third o e (ring m q)) := by
  obtain ⟨D⟩ := hP.nonempty_model
  have hrim : ∀ z, β z ∈ P.rim := fun z => by
    obtain ⟨m, q, rfl⟩ := exists_ring_eq z
    exact mem_iUnion.2 ⟨_, q, (hβ m q).symm⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : C(Circle × I, P.rim), ∀ z, (γ z : P.around.W) = β z :=
    ⟨⟨fun z => ⟨β z, hrim z⟩, β.continuous.subtype_mk hrim⟩, fun z => rfl⟩
  obtain ⟨δ, hδ⟩ := exists_isDepth (β := γ) (index := first) hP
    (fun m q => Subtype.ext ((hγ _).trans (hβ m q)))
    (fun z z' e => by
      rcases hfold z z' (by rw [← hγ, e, hγ]) with rfl | ⟨h, h'⟩
      · rfl
      · rw [h, h'])
    fun i hi q z e => hother i hi q z ((congrArg Subtype.val e).trans (hγ z))
  obtain ⟨Θ, hΘ, hroof, hfloor⟩ := exists_slot_torus
  choose second hmate hsecond using fun m =>
    mem_freeFaces_collarSystem.2 ⟨false, true, m, rfl⟩
  have hsecond : ∀ m q, faceMapping (slotPattern.collarSystem id) (second m) q =
      slotFace false true m q := fun m q => congrFun (hsecond m) q
  have hplace : ∀ o e m q, (o, e) ≠ (false, true) →
      D.under γ (Θ (slotFace o e m q)) = β (third o e (ring m q)) := fun o e m q ho => by
    rw [hfloor o e m q ho, D.under_floorMap, hγ]
  have hface : ∀ v, (∃ z, roofMap z = Θ v) →
      ∃ m q, faceMapping (slotPattern.collarSystem id) (second m) q = v := by
    rintro v ⟨z, hz⟩
    obtain ⟨m, q, rfl⟩ := exists_ring_eq z
    exact ⟨m, q, hΘ.1 (by rw [hsecond, hroof, hz])⟩
  have hb : ∀ m, _ := fun m => ringHeight_ne (m := m) barycenter_ne_zero
  refine ⟨{
    move := D.pushPart δ hδ.nonneg hδ.lt_one φ hP hδ.apply_vertex f
    place := (D.under γ).comp Θ
    place_mem := fun v => D.under_mem _
    first := first
    second := second
    injective_first := fun m m' e => eq_of_ring_eq barycenter_ne_zero
      ((hfold _ _ ((hβ m _).trans (e ▸ (hβ m' stdSimplex.barycenter).symm))).resolve_right
        fun h => (hb m).2 h.1)
    mate_second := hmate
    face_eq := fun m q => by
      show D.under γ (Θ (faceMapping _ (second m) q)) = D.push δ (P.face (first m) q)
      rw [hsecond, hroof, D.under_roofMap hδ, hγ, hβ]
    carrier_subset := by
      rw [ContinuousMap.coe_comp, hΘ.2.range_comp]
      exact D.carrier_subset_under hδ
    exists_of_map_eq := fun p hp v e => hface v ((D.under_mem_image_push_iff hδ).1 ⟨p, hp, e⟩)
    eq_or_of_place_eq := fun v v' e => by
      obtain ⟨h₁, h₂⟩ := D.under_eq_iff.1 e
      rcases hfold (wedgeProj (Θ v)) (wedgeProj (Θ v')) (by rw [← hγ, h₂, hγ]) with h | ⟨h, -⟩
      · exact .inl (hΘ.1 (eq_of_wedgeProj_eq h h₁))
      · refine .inr (hface v (exists_roofMap_eq_iff.2 ?_))
        have h₃ := ringDip_wedgeProj (Θ v)
        rw [ringDip_eq_zero (.inr h)] at h₃
        linarith [(Θ v).1.2.1]
    map_face := fun i hi q => D.push_eq_self δ (hδ.apply_other i hi q)
    exists_old := hold
    exists_new := fun a ha ha' => by
      obtain ⟨o, e, m, h⟩ := mem_freeFaces_collarSystem.1 ⟨a, ha, rfl⟩
      have ho : (o, e) ≠ (false, true) := fun ho => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj ho
        exact ha' ⟨m, eq_of_inner_eq ha barycenter_ne_zero
          ((hsecond m _).trans (congrFun h _).symm)⟩
      obtain ⟨j, hj⟩ := hnew o e m ho
      exact ⟨j, fun q => (hj q).trans ((hplace o e m q ho).symm.trans
        (congrArg (fun v => D.under γ (Θ v)) (congrFun h q).symm))⟩
    face_cases := fun j => (hcases j).imp_right fun ⟨o, e, m, ho, hj⟩ => by
      obtain ⟨a, ha, h⟩ := mem_freeFaces_collarSystem.2 ⟨o, e, m, rfl⟩
      refine ⟨a, ha, ?_, fun q => (hj q).trans ((hplace o e m q ho).symm.trans
        (congrArg (fun v => D.under γ (Θ v)) (congrFun h q).symm))⟩
      rintro ⟨m', rfl⟩
      obtain ⟨-, h₁, h₂⟩ := slotFace_eq_iff.1
        ((congrFun h stdSimplex.barycenter).symm.trans (hsecond m' _))
      exact ho (Prod.ext (h₂.resolve_right (hb m).1) (h₁.resolve_right (hb m).2))
    exists_mem := by
      rintro w ⟨hw, hw'⟩
      rcases D.carrier_subset_under hδ hw with ⟨p, hp, rfl⟩ | ⟨v, rfl⟩
      · exact ⟨p, hp, mem_connectedComponentIn ⟨hw, hw'⟩⟩
      refine D.exists_push_mem hδ (sdiff_subset_sdiff_right ?_) fun hv => hw' ?_
      · refine iUnion_subset fun j => ?_
        rintro - ⟨q, rfl⟩
        rcases hcases j with ⟨i, -, hj⟩ | ⟨o, e, m, -, hj⟩
        · exact mem_iUnion.2 ⟨i, q, (DFunLike.congr_fun hj q).symm⟩
        · exact (hj q).symm ▸ hrim _
      · obtain ⟨o, e, m, q, ho, h⟩ := (isSeries_third.cover (wedgeProj v)).1 (exists_ring_eq _)
        obtain ⟨j, hj⟩ := hnew o e m ho
        refine mem_iUnion.2 ⟨j, q, (hj q).trans ?_⟩
        have hv' : floorMap (wedgeProj v) = v :=
          eq_of_wedgeProj_eq (wedgeProj_floorMap _) (D.under_mem_rim_iff.1 hv).symm
        conv_rhs => rw [← hv', D.under_floorMap, hγ]
        exact congrArg β h }, rfl, hsecond, hplace⟩

end Region

end FurtherTheorems.GraphHQFT

end
