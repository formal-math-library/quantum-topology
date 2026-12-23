import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.ConjugatePush
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.CircleTurns
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Symmetry.Data

/-!
# Data carried by a symmetry

A symmetry `s` carries data for the orientations `pullOrient s ε` and the symmetries `Y` to data
for `ε` and the products `s * a`.  The number of a change of tether read in the carried data is
that of the carried tethers.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.Symmetry.pullOrient`: the
  orientations pulled back.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.Symmetry.pullOrient_bijective`:
  it permutes them.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.Symmetry.exists_carriedData`:
  **the carried data**. -/

open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.IND
  FloerAnalysis.Increment FloerAnalysis.TransverseField HeegaardFloer.ModelDisk

open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

section

variable {S : Type*} {n : ℕ}

/-- The oriented circles at any angle. -/
theorem orient_exp (ε : Fin n → Bool) (g : Fin n → Circle → S) (k : Fin n) (x : ℝ) :
    orient ε g k (Circle.exp x) = g k (Circle.exp ((signOf (ε k) : ℝ) * x)) := by
  cases h : ε k <;> simp [orient, signOf, h, Circle.exp_neg]

/-- The signed angles as multiples. -/
theorem signAngle_eq_mul (ε : Fin n → Bool) (θ : Fin n → ℝ) (k : Fin n) :
    signAngle ε θ k = (signOf (ε k) : ℝ) * θ k := by
  cases h : ε k <;> simp [signAngle, signOf, h]

/-- The sign as a real number squares to one. -/
theorem signOf_mul_self_real (b : Bool) : (signOf b : ℝ) * (signOf b : ℝ) = 1 :=
  mod_cast signOf_mul_self b

/-- A push carried by an injective map keeps the images of sets apart. -/
theorem pushApart_image {T : Type*} {Φ : ℝ → S → S} {Φ' : ℝ → T → T} {f : S → T}
    (hf : Injective f) {A B : Set S} {u : ℝ} (h : PushApart Φ A B u)
    (hΦ : ∀ t, |t| ≤ |u| → ∀ p, Φ' t (f p) = f (Φ t p)) :
    PushApart Φ' (f '' A) (f '' B) u := by
  rintro t t' ht ht' hts h0 _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ e
  rw [hΦ t ht, hΦ t' ht'] at e
  exact h t t' ht ht' hts h0 p hp q hq (hf e)

variable [TopologicalSpace S] [ChartedSpace ℂ S]

/-- Smooth circles, reversed or not, are smooth. -/
theorem contMDiff_orient {g : Fin n → Circle → S}
    (hg : ∀ k, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (g k)) (ε : Fin n → Bool) (k : Fin n) :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (orient ε g k) := by
  cases h : ε k
  · rw [show orient ε g k = g k ∘ fun t => t⁻¹ from funext fun t => by simp [orient, h]]
    exact (hg k).comp (contMDiff_inv (𝓡 1) ∞)
  · rw [show orient ε g k = g k from funext fun t => by simp [orient, h]]
    exact hg k

/-- Smooth curves moved by a diffeomorphism are a family again. -/
theorem isCurveFamily_comp (φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) {g : Fin n → Circle → S}
    (hg : IsCurveFamily g) (hsm : ∀ k, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (g k)) :
    IsCurveFamily fun k => φ ∘ g k := by
  refine ⟨fun k => φ.injective.comp (hg.injective k), fun i j hij => ?_,
    fun k => ((φ.contMDiff.comp (hsm k)).comp contMDiff_circleExp).of_le (by simp), fun k t => ?_⟩
  · simp only [onFun, comp_apply, range_comp]
    exact (disjoint_image_iff φ.injective).2 (hg.disjoint hij)
  · rw [MOV.velocity_comp (hsm k) φ.contMDiff]
    exact fun e => hg.velocity_ne_zero k t
      (MOV.injective_mfderiv φ _ (e.trans (map_zero _).symm))

end

namespace GradingModel

namespace Symmetry

variable {n : ℕ} {M : GradingModel n} (s : Symmetry M)

/-- The orientation of each circle that the symmetry carries to the given one of its image. -/
def pullOrient (ε : Fin n → Bool) : Fin n → Bool := fun k =>
  if 0 < deriv (s.lift k) 0 then ε (s.perm k) else !ε (s.perm k)

/-- The pulled orientations are all orientations, each once. -/
theorem pullOrient_bijective : Bijective s.pullOrient := by
  refine Finite.injective_iff_bijective.1 fun ε ε' h => funext fun j => ?_
  obtain ⟨k, rfl⟩ := s.perm.surjective j
  have hk := congrFun h k
  simp only [pullOrient] at hk
  split_ifs at hk with hp
  · exact hk
  · simpa using hk

/-- The lifts for the oriented circles. -/
def orientLift (ε : Fin n → Bool) (k : Fin n) (x : ℝ) : ℝ :=
  (signOf (ε (s.perm k)) : ℝ) * s.lift k ((signOf (s.pullOrient ε k) : ℝ) * x)

/-- Their derivative. -/
theorem deriv_orientLift (ε : Fin n → Bool) (k : Fin n) (x : ℝ) :
    deriv (s.orientLift ε k) x = (signOf (ε (s.perm k)) : ℝ) * (signOf (s.pullOrient ε k) : ℝ) *
      deriv (s.lift k) ((signOf (s.pullOrient ε k) : ℝ) * x) := by
  have h := (((s.isReparametrised.contDiff k).differentiable one_ne_zero
    ((signOf (s.pullOrient ε k) : ℝ) * x)).hasDerivAt.comp x
      ((hasDerivAt_id x).const_mul (signOf (s.pullOrient ε k) : ℝ))).const_mul
        (signOf (ε (s.perm k)) : ℝ)
  refine (h.deriv : deriv (s.orientLift ε k) x = _).trans ?_
  ring

/-- They increase. -/
theorem deriv_orientLift_pos (ε : Fin n → Bool) (k : Fin n) (x : ℝ) :
    0 < deriv (s.orientLift ε k) x := by
  rw [deriv_orientLift]
  have hc : Continuous (deriv (s.lift k)) := (s.isReparametrised.contDiff k).continuous_deriv le_rfl
  have h0 := s.isReparametrised.deriv_ne_zero k
  have hiff : ∀ y, (0 < deriv (s.lift k) y ↔ 0 < deriv (s.lift k) 0) := fun y => by
    by_contra hne
    rcases (h0 y).lt_or_gt with hy | hy <;> rcases (h0 0).lt_or_gt with hz | hz
    · exact hne (iff_of_false hy.not_gt hz.not_gt)
    · obtain ⟨w, -, hw⟩ := intermediate_value_uIcc (a := y) (b := 0) hc.continuousOn
        (show (0 : ℝ) ∈ uIcc (deriv (s.lift k) y) (deriv (s.lift k) 0) from
          mem_uIcc.2 (Or.inl ⟨hy.le, hz.le⟩))
      exact h0 w hw
    · obtain ⟨w, -, hw⟩ := intermediate_value_uIcc (a := y) (b := 0) hc.continuousOn
        (show (0 : ℝ) ∈ uIcc (deriv (s.lift k) y) (deriv (s.lift k) 0) from
          mem_uIcc.2 (Or.inr ⟨hz.le, hy.le⟩))
      exact h0 w hw
    · exact hne (iff_of_true hy hz)
  set y := (signOf (s.pullOrient ε k) : ℝ) * x
  by_cases hp : 0 < deriv (s.lift k) 0
  · have hy := (hiff y).2 hp
    simp only [pullOrient, if_pos hp]
    rw [signOf_mul_self_real, one_mul]
    exact hy
  · have hy : deriv (s.lift k) y < 0 :=
      (h0 y).lt_or_gt.resolve_right fun h => hp ((hiff y).1 h)
    simp only [pullOrient, if_neg hp]
    cases ε (s.perm k) <;> simp [signOf] <;> linarith

/-- The oriented circles, moved, are the oriented circles reparametrised. -/
theorem isReparametrised_orient (ε : Fin n → Bool) :
    IsReparametrised (orient ε M.circle)
      (fun k => s.map ∘ orient (s.pullOrient ε) M.circle k) s.perm (s.orientLift ε) where
  contDiff k := contDiff_const.mul
    ((s.isReparametrised.contDiff k).comp (contDiff_const.mul contDiff_id))
  deriv_ne_zero k x := (s.deriv_orientLift_pos ε k x).ne'
  curve k x := by
    simp only [Function.comp_apply, orient_exp, orientLift, ← mul_assoc, signOf_mul_self_real,
      one_mul]
    exact s.isReparametrised.curve k _

/-- The moved angles of a product at the signed angles. -/
theorem reparamAngles_orient (ε : Fin n → Bool) (a : Symmetry M) :
    reparamAngles s.perm (s.orientLift ε) (orientTether (s.pullOrient ε) a).base =
      (orientTether ε (s * a)).base := by
  funext j
  obtain ⟨k, rfl⟩ := s.perm.surjective j
  simp only [orientTether, base_mul, reparamAngles, Equiv.symm_apply_apply, orientLift,
    signAngle_eq_mul, ← mul_assoc, signOf_mul_self_real, one_mul]

/-- The carried tether is that of the product. -/
theorem map_orientTether_chain (ε ε' : Fin n → Bool) (a : Symmetry M) :
    (Tether.map s.map (orientTether ε' a)).chain = (orientTether ε (s * a)).chain := by
  simp only [Tether.map, orientTether, tether, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]
  rfl

/-- The images of corners are the corners of the products. -/
theorem image_corners (Y : Set (Symmetry M)) : s.map '' corners Y = corners ((s * ·) '' Y) := by
  rw [corners, corners, image_insert_eq,
    show s.map M.base = M.base from s.mem.2 (mem_of_mem_nhds M.disc_mem), image_iUnion₂,
    biUnion_image]
  congr 1
  exact iUnion₂_congr fun a _ => by rw [← range_comp]; rfl

variable {ε : Fin n → Bool} {Y : Set (Symmetry M)} {J : IndexData M.Surface}

/-- Data keep at shorter times. -/
theorem IsChangeData.setTime (h : IsChangeData ε Y J) {u : ℝ} (hu0 : u ≠ 0)
    (hu : |u| ≤ |J.time|) : IsChangeData ε Y { J with time := u } where
  index := ⟨h.index.push, h.index.field, hu0, h.index.sect, h.index.zero_iff, h.index.sign,
    h.index.basepoint_mem⟩
  sect_eq := h.sect_eq
  system := ⟨h.system.family, h.system.pointsTo, h.system.sect_ne_zero,
    h.system.basepoint_notMem, fun t t' ht ht' => h.system.self t t' (ht.trans hu) (ht'.trans hu),
    fun t t' ht ht' => h.system.points t t' (ht.trans hu) (ht'.trans hu)⟩
  tether a ha := ⟨(h.tether a ha).boundary, (h.tether a ha).pushable.mono hu,
    (h.tether a ha).base_mem⟩
  stem_side := h.stem_side

/-- **The carried data**, with the moved circles as a second system. -/
theorem exists_carriedData (hJ : IsChangeData (s.pullOrient ε) Y J) :
    ∃ J' I', IsChangeData (s.pullOrient ε) Y J' ∧ IsChangeData ε ((s * ·) '' Y) I' ∧
      IsSystemData I' (corners ((s * ·) '' Y)) M.base
        (fun k => s.map ∘ orient (s.pullOrient ε) M.circle k) ∧
      (∀ a ∈ Y, IsTether I'.push I'.time (corners ((s * ·) '' Y))
        (fun k => s.map ∘ orient (s.pullOrient ε) M.circle k) M.base
        (Tether.map s.map (orientTether (s.pullOrient ε) a))) ∧
      I'.time = J'.time ∧ ∀ u, |u| = |J'.time| → ∀ x, I'.push u (s.map x) = s.map (J'.push u x) := by
  classical
  have hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) s.map p : ℂ →L[ℝ] ℂ).det :=
    fun p => s.mem.1 p (mem_univ p)
  set ε' := s.pullOrient ε
  obtain ⟨Φ', V', hΦ', ⟨δ, hδ, hconj⟩, hV'⟩ := exists_carriedPush
    s.map.toHomeomorph.toOpenPartialHomeomorph (s.map.contMDiff.of_le (by simp)).contMDiffOn
    hJ.index.push isCompact_univ (subset_univ _)
  set u := min δ |J.time| with hudef
  have hu0 : 0 < u := lt_min hδ (abs_pos.2 hJ.index.ne_zero)
  have huJ : |u| ≤ |J.time| := (abs_of_pos hu0).le.trans (min_le_right _ _)
  have huδ : ∀ t, |t| ≤ |u| → |t| ≤ δ := fun t ht =>
    ht.trans ((abs_of_pos hu0).le.trans (min_le_left _ _))
  have hJ' := hJ.setTime hu0.ne' huJ
  set J' : IndexData M.Surface := { J with time := u }
  set I' : IndexData M.Surface := ⟨Φ', u, V', J.sect, J.zeros, J.sign⟩
  have hpush : ∀ t, |t| ≤ |u| → ∀ p, Φ' t (s.map p) = s.map (J.push t p) := fun t ht p =>
    (hconj t (huδ t ht) p (mem_univ p)).2
  have hfield : ∀ p, V' (s.map p) =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) s.map p : ℂ →L[ℝ] ℂ) (J.field p) := fun p => hV' p (mem_univ p)
  set W' := corners ((s * ·) '' Y)
  have hW' : W' = s.map '' corners Y := (s.image_corners Y).symm
  have hI' : IsIndexData I' W' M.base := ⟨hΦ', isContinuousField_of_isPush hΦ', hu0.ne',
    hJ.index.sect, hJ.index.zero_iff, hJ.index.sign, Or.inl rfl⟩
  have hg := M.circle_attaching.isCurveFamily
  set g' : Fin n → Circle → M.Surface := fun k => s.map ∘ orient ε' M.circle k
  have hsm := contMDiff_orient (fun k => (M.circle_attaching.1 k).contMDiff) ε'
  have hfam : IsCurveFamily g' := isCurveFamily_comp s.map (isCurveFamily_orient hg ε') hsm
  have hrange : ∀ k, range (g' k) = range (M.circle (s.perm k)) := fun k => by
    rw [show g' k = s.map ∘ orient ε' M.circle k from rfl, range_comp, range_orient,
      image_range_circle]
  have hunion : (⋃ k, range (g' k)) = ⋃ k, range (orient ε M.circle k) := by
    simp only [hrange, range_orient]
    exact s.perm.surjective.iUnion_comp fun k => range (M.circle k)
  have hunion' : (⋃ k, range (g' k)) = s.map '' ⋃ k, range (orient ε' M.circle k) := by
    simp only [image_iUnion, g', range_comp]
  have hsys' : IsSystemData I' W' M.base g' := by
    refine ⟨hfam, fun k t => ?_, fun k t => ?_, ?_, ?_, ?_⟩
    · rw [one_mul, show g' k = s.map ∘ orient ε' M.circle k from rfl,
        MOV.velocity_comp (hsm k) s.map.contMDiff, Function.comp_apply,
        show I'.field = V' from rfl, hfield]
      exact lt_of_lt_of_eq (mul_pos (hdet _) (by simpa using hJ.system.pointsTo k t))
        (MOV.im_conj_mul_apply _ _ _).symm
    · obtain ⟨v, hv⟩ := (hrange k).le (mem_range_self t)
      rw [← hv, show I'.sect = J.sect from rfl, hJ.sect_eq]
      exact M.sect_circle_ne_zero _ _
    · rw [hunion]
      simp only [range_orient]
      exact fun h => by
        obtain ⟨k, hk⟩ := mem_iUnion.1 h
        exact disjoint_left.1 (M.disc_off k).1 (mem_of_mem_nhds M.disc_mem) hk
    · rw [hunion']
      exact pushApart_image s.map.injective hJ'.system.self hpush
    · rw [hunion', hW']
      exact pushApart_image s.map.injective hJ'.system.points hpush
  -- the field is then to the left of the oriented circles
  have hR := s.isReparametrised_orient ε
  have hsys : IsSystemData I' W' M.base (orient ε M.circle) := by
    refine ⟨isCurveFamily_orient hg ε, fun j t => ?_, fun j t => ?_, hunion ▸ hsys'.basepoint_notMem,
      hunion ▸ hsys'.self, hunion ▸ hsys'.points⟩
    · obtain ⟨k, rfl⟩ := s.perm.surjective j
      obtain ⟨v, hv⟩ : orient ε M.circle (s.perm k) t ∈ range (g' k) := by
        rw [hrange, ← range_orient ε M.circle (s.perm k)]
        exact mem_range_self t
      obtain ⟨x, rfl⟩ := Circle.exp_surjective v
      replace hv := (hR.curve k x).symm.trans hv
      obtain rfl := (isCurveFamily_orient hg ε).injective _ hv
      have h := hsys'.pointsTo k (Circle.exp x)
      rw [one_mul, hR.velocity_eq (isCurveFamily_orient hg ε) hfam,
        show g' k (Circle.exp x) = _ from hR.curve k x, Complex.real_smul,
        map_mul, Complex.conj_ofReal, mul_assoc, Complex.im_ofReal_mul] at h
      rw [one_mul]
      exact (mul_pos_iff_of_pos_left (s.deriv_orientLift_pos ε k x)).1 h
    · obtain ⟨v, hv⟩ := (range_orient ε M.circle j).le (mem_range_self t)
      rw [← hv, show I'.sect = J.sect from rfl, hJ.sect_eq]
      exact M.sect_circle_ne_zero _ _
  have hz : s.map M.base = M.base := s.mem.2 (mem_of_mem_nhds M.disc_mem)
  have htether' : ∀ a ∈ Y, IsTether I'.push I'.time W' g' M.base
      (Tether.map s.map (orientTether ε' a)) := fun a ha => by
    refine ⟨fun f => ?_, fun γ hγ => ?_, fun k => hW' ▸ ⟨_, (hJ.tether a ha).base_mem k, rfl⟩⟩
    · have e := (hJ.tether a ha).boundary (f ∘ s.map)
      simp only [Function.comp_apply, hz] at e
      refine Eq.trans ?_ e
      simp [Tether.map, chainBoundary, Finsupp.linearCombination_mapDomain, Function.comp_def]
    · obtain ⟨γ₀, hγ₀, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hγ)
      have h := (hJ'.tether a ha).pushable γ₀ hγ₀
      refine ⟨s.map.continuous.comp h.continuous, hW' ▸ ⟨_, h.start_mem, rfl⟩,
        hW' ▸ ⟨_, h.end_mem, rfl⟩, ?_⟩
      rw [range_comp, hW']
      exact pushApart_image s.map.injective h.apart hpush
  refine ⟨J', I', hJ', ⟨hI', hJ.sect_eq, hsys, ?_, ?_⟩, hsys', htether', rfl,
    fun t ht x => hpush t ht.le x⟩
  · rintro _ ⟨a, ha, rfl⟩
    have h := htether' a ha
    refine ⟨fun f => ?_, s.map_orientTether_chain ε ε' a ▸ h.pushable, fun j => ?_⟩
    · rw [← s.map_orientTether_chain ε ε' a, h.boundary,
        ← Equiv.sum_comp s.perm fun j =>
          f (orient ε M.circle j (Circle.exp ((orientTether ε (s * a)).base j)))]
      congr 1
      refine Finset.sum_congr rfl fun k _ => congrArg f ?_
      rw [← s.reparamAngles_orient ε a]
      exact (hR.apply_angles _ k).symm
    · obtain ⟨k, rfl⟩ := s.perm.surjective j
      rw [← s.reparamAngles_orient ε a, hR.apply_angles]
      exact h.base_mem k
  · have hnear : (s.map : M.Surface → M.Surface) =ᶠ[𝓝 M.base] id :=
      Filter.mem_of_superset M.disc_mem s.mem.2
    have h1 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) s.map M.base : ℂ →L[ℝ] ℂ) = ContinuousLinearMap.id ℝ ℂ := by
      rw [hnear.mfderiv_eq, mfderiv_id]
      rfl
    have := hfield M.base
    rw [hz, h1] at this
    rw [show I'.field M.base = J.field M.base from this]
    exact hJ.stem_side

end Symmetry

end GradingModel

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
