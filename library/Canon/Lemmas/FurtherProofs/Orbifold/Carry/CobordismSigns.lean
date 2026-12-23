/-
Coherent orientations for two bundles with isomorphic ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Numbers
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FieldCorners

/-!
# Coherent orientations for two bundles with isomorphic ends

Let an isomorphism of two bundles over a four-orbifold be on each end an isomorphism of the bundles
of the slice, and let orientations over the cylinders correspond. Then families of equations which
correspond have coherent orientations which correspond, too. So both families have the same numbers
of solutions.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.CarriesSigns.exists_isPullback`: orientations
  over the cylinders.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.isMatching_carry`: the linearised equations
  correspond, also where the ends are cut.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.exists_isCoherent_carry`: **coherent
  orientations which count the same solutions**.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set Function Manifold MeasureTheory Filter
open FurtherProofs.InstantonKnot (ImaginaryForm Orientation carried map_inv_of_map_mul pushFun
  pushFun_apply toForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace SliceDatum

section Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {B : QuaternionBundle N.frame}
  {U : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {h : B.IsTurn N.bundle U b} {P : SliceTerm B}
  {hP : ∀ A, N.bundle.IsConnection A → P.function (h.carry A) = N.term.function A}

/-- Over the cylinder connections near critical ones correspond. -/
private theorem IsTurn.carry_mem_near_cylinder (X Y : {A // N.term.IsCritical A})
    {A : ℝ × N.Slice → FormSpace} (hA : A ∈ N.cylinder.near fun | .inl _ => X | .inr _ => Y) :
    h.cylinder.carry A ∈ (N.withBundle B P).cylinder.near fun
      | .inl _ => h.critical hP X
      | .inr _ => h.critical hP Y := by
  obtain ⟨A₀, R, h1, h2, h3⟩ := hA
  refine ⟨h.cylinder.carry A₀, R, h.cylinder.isConnection_carry.2 h1,
    h.cylinder.isNear_carry.2 h2, fun k t y ht => ?_⟩
  rcases k with k | k
  · exact h.carry_eq_liftForm_iff.2 (h3 (.inl k) t y ht)
  · exact h.carry_eq_liftForm_iff.2 (h3 (.inr k) t y ht)

private theorem near_subset_limits {X Y : {A // N.term.IsCritical A}}
    {A : ℝ × N.Slice → FormSpace} (hA : A ∈ N.cylinder.near fun | .inl _ => X | .inr _ => Y) :
    A ∈ N.cylinder.withLimits (limits ⟦X⟧ ⟦Y⟧) := by
  have h1 := N.cylinder.near_subset _ hA
  convert h1 using 2
  exact funext (Sum.rec (fun _ => rfl) fun _ => rfl)

/-- The orientations near given limits. -/
private theorem sign_nearSigns {o : N.Signs} {X Y : {A // N.term.IsCritical A}}
    (z : N.frame.cylinder.FieldSpace {z : Unit × (ℝ × N.Slice → FormSpace) |
      z.1 ∈ univ ∧ z.2 ∈ N.cylinder.near fun | .inl _ => X | .inr _ => Y})
    (hz : z.1.2 ∈ N.cylinder.withLimits (limits ⟦X⟧ ⟦Y⟧)) {p q : ℕ}
    (S : N.bundle.cylinder.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × (Fin q → ℝ)) :
    (N.cylinder.nearSigns o univ fun | .inl _ => X | .inr _ => Y).sign z S =
      (o (limits ⟦X⟧ ⟦Y⟧)).sign ⟨z.1, hz⟩ S := by
  have key {x y : ∀ k : Fin 1 ⊕ Fin 1, (Sum.elim (fun _ => N) (fun _ => N) k).CriticalClass}
      (hxy : x = y) (hx : z.1.2 ∈ N.cylinder.withLimits x) (hy : z.1.2 ∈ N.cylinder.withLimits y) :
      (o x).sign ⟨z.1, hx⟩ S = (o y).sign ⟨z.1, hy⟩ S := by
    subst hxy
    rfl
  exact key (funext (Sum.rec (fun _ => rfl) fun _ => rfl)) (N.cylinder.near_subset _ z.2.2) hz

/-- **Orientations over the cylinders** which correspond, near given limits. -/
theorem IsTurn.CarriesSigns.exists_isPullback {o : N.Signs} {o' : (N.withBundle B P).Signs}
    (ho : h.CarriesSigns hP o o') (X Y : {A // N.term.IsCritical A}) :
    ∃ e, Orientation.IsPullback
      (N.cylinder.nearSigns o univ fun | .inl _ => X | .inr _ => Y)
      ((N.withBundle B P).cylinder.nearSigns o' univ fun
        | .inl _ => h.critical hP X
        | .inr _ => h.critical hP Y) e
      (h.isImage_family hP (Λ := Unit) (f := fun _ _ => ()) (f' := fun _ _ => ())
        fun _ _ => rfl).transfer.jets
      ((h.isImage_family hP (Λ := Unit) (f := fun _ _ => ()) (f' := fun _ _ => ())
        fun _ _ => rfl).transfer.values ()) := by
  have h1 := h.isImage_family hP (Λ := Unit) (f := fun _ _ => ()) (f' := fun _ _ => ())
    fun _ _ => rfl
  refine ⟨fun z => ⟨(z.1.1, h.cylinder.carry z.1.2), trivial,
    IsTurn.carry_mem_near_cylinder X Y z.2.2⟩, fun z x => ?_, fun {z p q S} hS hi => ?_⟩
  · exact h1.fieldOperator_carry z.1 x
  · have h2 : z.1.2 ∈ N.cylinder.withLimits (limits ⟦X⟧ ⟦Y⟧) := near_subset_limits z.2.2
    have h3 := (h.carry_mem_withLimits_limits hP).2 h2
    have h4 := ho ⟦X⟧ ⟦Y⟧ ⟨z.1, h2⟩ ⟨(z.1.1, h.cylinder.carry z.1.2), h3⟩
      ((N.family Unit).isField_of_isInvertible hS hi) rfl hS hi
    refine (sign_nearSigns z h2 S).trans ((h4.trans (one_mul _)).symm.trans ?_)
    exact (sign_nearSigns (N := N.withBundle B P) (o := o') (X := h.critical hP X)
      (Y := h.critical hP Y) ⟨(z.1.1, h.cylinder.carry z.1.2), trivial,
        IsTurn.carry_mem_near_cylinder X Y z.2.2⟩ h3
          (carried h1.transfer.jets (h1.transfer.values ()) S)).symm

end Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {F F' : QuaternionBundle T} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → FormSpace} {E₀ : Type*}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀] [MeasurableSpace E₀]
  [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀] {J : ModelWithCorners ℝ E₀ H₀}
  [J.Boundaryless] {κ : Type*} {S : κ → SliceDatum J} {ε : κ → ℝ}
  {B : ∀ k, QuaternionBundle (S k).frame} {P₀ : ∀ k, SliceTerm (B k)}
  {V : ∀ k, (S k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c : ∀ k, (S k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {W' : F'.Ends (fun k => (S k).withBundle (B k) (P₀ k)) ε} {W : F.Ends S ε} {R : ℝ}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {P' : Family F' Λ}
  {h : F'.IsTurn F U b}

omit [SigmaCompactSpace M] [J.Boundaryless] in
/-- Almost everywhere one-forms are carried by linear maps which on an end are those of the
slice. -/
private theorem exists_isCarriedAlong (hW : W'.IsCarried W U V R)
    (hP : h.IsImage (P.problem fun _ _ => ()) (P'.problem fun _ _ => ())) (l : Λ) {k : κ}
    (hV : (B k).IsTurn (S k).bundle (V k) (c k)) :
    ∃ Y : M → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4,
      IsCarriedAlong hP.transfer.jets (hP.transfer.values l) id Y Y ∧
        ∀ p, R < ε k * p.1 → Y ((W'.endAt k).map p) = hV.cylinder.variation (0, p.2) := by
  classical
  let Y (x : M) : ImaginaryForm 4 →L[ℝ] ImaginaryForm 4 :=
    if lift x ∈ (regular : Set (Cover I M)) then h.variation x else
      pushFun (W'.endAt k).map 0 (fun p => (hV.cylinder.variation (0, p.2) :
        ImaginaryForm 4 →L[ℝ] ImaginaryForm 4)) x
  have h1 : ∀ᵐ x ∂T.volume, Y x = h.variation x :=
    (T.quasiMeasurePreserving_lift.ae (measure_eq_zero_iff_ae_notMem.1
      T.volume_cover_compl_regular)).mono fun x hx => if_pos (not_not.1 hx)
  refine ⟨Y, ⟨tendsto_id, fun J => ?_, fun f => ?_⟩, fun p hp => ?_⟩
  · filter_upwards [h.exists_jetEquiv.choose_spec.2 J, h1] with x h2 h3
    rw [h3]
    exact h2
  · filter_upwards [h.exists_lpEquiv.choose_spec f, h1] with x h2 h3
    rw [h3]
    exact h2
  · by_cases hr : lift ((W'.endAt k).map p) ∈ (regular : Set (Cover I M))
    · refine (if_pos hr).trans (ContinuousLinearMap.ext fun a => toForm.injective ?_)
      have h2 := hW.map_eq k (hW.nonneg.trans_lt hp)
      rw [h2] at hr ⊢
      exact (h.toForm_variation _ a).trans ((hW.apply_eq k hp hr) ▸
        (hV.cylinder.toForm_variation (0, p.2) a).symm)
    · exact (if_neg hr).trans
        (pushFun_apply _ _ (((W'.endAt k).mem_source_map p).2 (hW.nonneg.trans_lt hp)))

variable (hV : ∀ k, (B k).IsTurn (S k).bundle (V k) (c k)) (hP₀ : ∀ k A,
  (S k).bundle.IsConnection A → (P₀ k).function ((hV k).carry A) = (S k).term.function A)

/-- **The families correspond**, also their linearised equations. -/
theorem IsTurn.isMatching_carry (hW : W'.IsCarried W U V R)
    (hP : h.IsImage (P.problem fun _ _ => ()) (P'.problem fun _ _ => ())) (l : Λ) :
    Ends.IsMatching W W' P P' h.carry hP.transfer.jets (hP.transfer.values l)
      (fun k => (hV k).classes (hP₀ k)) (fun k => (hV k).critical (hP₀ k))
      (fun k => ((hV k).isImage_family (hP₀ k) (Λ := Unit) (f := fun _ _ => ())
        (f' := fun _ _ => ()) fun _ _ => rfl).transfer.jets)
      fun k => ((hV k).isImage_family (hP₀ k) (Λ := Unit) (f := fun _ _ => ())
        (f' := fun _ _ => ()) fun _ _ => rfl).transfer.values () where
  exists_sectionDist_le := ⟨1, fun A B => by rw [h.sectionDist_carry, ENNReal.coe_one, one_mul]⟩
  isField := h.isField_carry.2
  mem_withLimits := (IsTurn.carry_mem_withLimits_iff h hW hV hP₀).2
  mem_near := (IsTurn.carry_mem_near_iff h hW hV hP₀).2
  mk_apply k _ := rfl
  fieldOperator_apply := hP.fieldOperator_carry
  exists_boundedGaugeGroup g := by
    obtain ⟨g', hg⟩ := h.exists_boundedGaugeGroup g
    exact ⟨g', fun A => (h.gaugeTransform_carry (inv_mem_gaugeGroup g.1.2)
      (v := fun x => (g'.1.1 x)⁻¹) (fun x => by rw [hg, map_inv_of_map_mul (h.symm_mul x)]) A).symm,
        hP.transfer.conjugateJets_jets h.symm_mul hg h.toForm_variation,
          hP.transfer.conjugateLp_values h.symm_mul hg fun _ _ => rfl⟩
  eventually_isCarried k := by
    obtain ⟨Y, h1, h2⟩ := exists_isCarriedAlong hW hP l (hV k)
    have h3 := (hV k).cylinder
    refine W.isEndSystem.eventually_isCarried_along (k := k) W'.isEndSystem (k₁ := k) _ _ _ _ rfl
      injective_id (show Surjective (id : (S k).Slice → (S k).Slice) from surjective_id)
      (fun p hp => hW.map_eq k (hW.nonneg.trans_lt hp)) h1
      (A₀ := fun y => h3.variation (0, y)) (B₀ := fun y => h3.variation (0, y)) 
        ⟨tendsto_id, h3.exists_jetEquiv.choose_spec.2, h3.exists_lpEquiv.choose_spec⟩ h2 h2

variable [FiniteDimensional ℝ Λ] {r : κ → ℕ} {d : ∀ k, (S k).CriticalClass → ZMod 2}
  {o : ∀ k, (S k).Signs} {o' : ∀ k, ((S k).withBundle (B k) (P₀ k)).Signs}

/-- **Coherent orientations** of the one family come from coherent orientations of the other one,
which count the same solutions. -/
theorem IsTurn.exists_isCoherent_carry (hW : W'.IsCarried W U V R)
    (hP : h.IsImage (P.problem fun _ _ => ()) (P'.problem fun _ _ => ()))
    (ho : ∀ k, (hV k).CarriesSigns (hP₀ k) (o k) (o' k)) {σ' : ∀ x, P'.Signs (W'.withLimits x)}
    (hσ' : W'.IsCoherent r (fun k s => d k (((hV k).classes (hP₀ k)).symm s)) o' P' σ') :
    ∃ σ : ∀ x, P.Signs (W.withLimits x), W.IsCoherent r d o P σ ∧ ∀ x (Y : Set Λ),
      (P'.problem fun _ _ => ()).number
          {z | z.2 ∈ W'.withLimits (fun k => (hV k).classes (hP₀ k) (x k)) ∧ z.1 ∈ Y}
          (σ' fun k => (hV k).classes (hP₀ k) (x k)).sgn =
        (P.problem fun _ _ => ()).number {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ Y} (σ x).sgn := by
  have hm := IsTurn.isMatching_carry hV hP₀ hW hP 0
  refine ⟨_, hm.isCoherent_signs_of_isPullback
    (fun k s => congrArg (d k) (((hV k).classes (hP₀ k)).symm_apply_apply s))
    (fun k X Y => (ho k).exists_isPullback X Y) hσ', fun x Y => ?_⟩
  set x' : ∀ k, ((S k).withBundle (B k) (P₀ k)).CriticalClass :=
    fun k => (hV k).classes (hP₀ k) (x k)
  have h1 : hP.transfer.isomorphism.IsTurned (hm.signs σ' x) (σ' x') 1 := by
    intro z z' hz hzz' p q L hL hi
    refine Eq.trans ?_ (one_mul _).symm
    exact congrArg (fun z => (σ' x').sign z _) (Subtype.ext hzz')
  have h2 := F'.theory.isCondition_of_contDiff (f := fun _ : Λ => ()) contDiff_const
  exact (h1.number_eq (C := {z | z.2 ∈ W.withLimits x ∧ z.1 ∈ Y})
    (C' := {z | z.2 ∈ W'.withLimits x' ∧ z.1 ∈ Y}) (fun z hz => hz.2.1) (fun z hz => hz.2.1)
      (fun z hz => and_congr_left' (IsTurn.carry_mem_withLimits_iff h hW hV hP₀)) fun z hz w hw =>
        (hσ'.isInvariant x').sgn_eq h2 hz.1.isField hw.1.isField hz.2.1 hw.2.1).trans (one_mul _)

end FurtherProofs.Orbifold.QuaternionBundle
