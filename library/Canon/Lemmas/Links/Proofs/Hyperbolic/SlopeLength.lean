import Canon.Bridge.Proofs.Hyperbolic.EndSlope
import Canon.Bridge.Proofs.Hyperbolic.Structures
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Hyperbolic.CurveLength
import Canon.Lemmas.Hyperbolic.HoroballNest
import Canon.Lemmas.Hyperbolic.SlopeGeodesic
import Canon.Lemmas.Links.Proofs.Hyperbolic.InvariantHoroball
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.SlopeLengthUnique

/-!
# Lengths of slopes on cusps

`Canon.IsSlopeLength` measures a slope of a boundary torus on the horosphere of an embedded cusp
neighbourhood: the length is the distance by which the element of the group that the slope
represents moves the points of the horosphere. `Hyperbolic.CompleteStructure.IsSlopeLength` measures
a closed curve on the boundary of a cusp of a complete hyperbolic structure.

For each circle that represents the slope the two agree when the translates of the closed horoball
are equal or disjoint. When two different translates touch, as they do for a maximal cusp, the image
of the closed horoball is not a cusp of the structure: the first notion still gives the slope a
length, and the second one gives the circle none. The maximal cusp of the figure-eight knot is an
example, `Published.Links.SlopeLength.exists_isSlopeLength_forall_not`.

## Main definitions

* `Published.Links.SlopeLength.completeStructure`: the complete hyperbolic structure of a
  uniformizing group.
* `Published.Links.SlopeLength.closedCusp`: the part of the interior that a closed horoball covers.
* `Published.Links.SlopeLength.TranslatesApart`: the translates of a closed horoball do not touch.

## Main results

* `Published.Links.SlopeLength.isCuspHoroball_iff`: which horoballs cover cusps of the structure.
* `Published.Links.SlopeLength.isSlopeLength_iff`: the lengths of slopes agree.
-/

noncomputable section

open Set Matrix Topology
open scoped MatrixGroups Manifold unitInterval

namespace Published.Links.SlopeLength

open Hyperbolic Hyperbolic.UpperHalfSpace

section Structure

variable {X : Type*} [TopologicalSpace X]
  {Γ : Subgroup (Canon.UpperHalfSpace3 ≃ᵢ Canon.UpperHalfSpace3)}

/-- The group of isometries of `Hyperbolic.UpperHalfSpace` that corresponds to a group of isometries
of `Canon.UpperHalfSpace3`. -/
def officialGroup (Γ : Subgroup (Canon.UpperHalfSpace3 ≃ᵢ Canon.UpperHalfSpace3)) :
    Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
  Γ.comap isometryGroupEquiv.toMonoidHom

/-- The homeomorphism of the orbit spaces. -/
def quotientHomeomorph (Γ : Subgroup (Canon.UpperHalfSpace3 ≃ᵢ Canon.UpperHalfSpace3)) :
    MulAction.orbitRel.Quotient (officialGroup Γ) UpperHalfSpace ≃ₜ
      MulAction.orbitRel.Quotient Γ Canon.UpperHalfSpace3 where
  toFun := Quotient.map toOther (by
    rintro p q ⟨γ, rfl⟩
    exact ⟨⟨isometryGroupEquiv γ.1, γ.2⟩, isometryGroupEquiv_apply γ.1 q⟩)
  invFun := Quotient.map toOther.symm (by
    rintro p q ⟨δ, rfl⟩
    refine ⟨⟨isometryGroupEquiv.symm δ.1, ?_⟩, toOther.injective ?_⟩
    · show isometryGroupEquiv (isometryGroupEquiv.symm δ.1) ∈ Γ
      rw [MulEquiv.apply_symm_apply]
      exact δ.2
    · show toOther (isometryGroupEquiv.symm δ.1 (toOther.symm q)) = _
      rw [← isometryGroupEquiv_apply, MulEquiv.apply_symm_apply, toOther.apply_symm_apply,
        toOther.apply_symm_apply]
      rfl)
  left_inv := by
    rintro ⟨p⟩
    exact congrArg (Quotient.mk _) (toOther.symm_apply_apply p)
  right_inv := by
    rintro ⟨q⟩
    exact congrArg (Quotient.mk _) (toOther.apply_symm_apply q)
  continuous_toFun := toOther.continuous.quotient_map' _
  continuous_invFun := toOther.symm.continuous.quotient_map' _

/-- The complete hyperbolic structure given by a uniformizing group and a homeomorphism with its
orbit space. -/
def completeStructure (h : Canon.IsUniformizingGroup Γ X)
    (φ : X ≃ₜ MulAction.orbitRel.Quotient Γ Canon.UpperHalfSpace3) : CompleteStructure X where
  Γ := officialGroup Γ
  free := by
    obtain ⟨S, hS⟩ := CompleteStructure.exists_otherGroup_eq h
    rw [officialGroup, ← hS, otherGroup, Subgroup.comap_map_eq_self_of_injective
      isometryGroupEquiv.injective]
    exact S.free
  properlyDiscontinuous := by
    obtain ⟨S, hS⟩ := CompleteStructure.exists_otherGroup_eq h
    rw [officialGroup, ← hS, otherGroup, Subgroup.comap_map_eq_self_of_injective
      isometryGroupEquiv.injective]
    exact S.properlyDiscontinuous
  homeomorph := φ.trans (quotientHomeomorph Γ).symm

/-- The projection of the structure, read in the orbit space. -/
theorem apply_completeStructure_proj (h : Canon.IsUniformizingGroup Γ X)
    (φ : X ≃ₜ MulAction.orbitRel.Quotient Γ Canon.UpperHalfSpace3) (p : UpperHalfSpace) :
    φ ((completeStructure h φ).proj p) =
      Quotient.mk (MulAction.orbitRel Γ Canon.UpperHalfSpace3) (toOther p) :=
  φ.apply_symm_apply _

end Structure

section Curves

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {S : CompleteStructure X}
  {g : SL(2, ℂ)}

/-- A homotopy of period one in the parameter of the curves is a homotopy of closed curves. -/
theorem exists_circle_homotopy (G : C(ℝ × I, X)) (hG : ∀ s t, G (s + 1, t) = G (s, t)) :
    ∃ H : C(Circle × I, X), ∀ s t, H (Circle.exp (2 * Real.pi * s), t) = G (s, t) := by
  have hper : Function.Periodic G.curry 1 := fun s => ContinuousMap.ext fun t => hG s t
  exact ⟨(⟨circleLoop G.curry, continuous_circleLoop G.curry.continuous hper⟩ :
    C(Circle, C(I, X))).uncurry, fun s t => DFunLike.congr_fun (circleLoop_exp hper s) t⟩

/-- A closed curve of the circle lifts to the line. -/
theorem exists_line_lift (f : C(Circle, Circle)) : ∃ (v : C(ℝ, ℝ)) (p : ℤ),
    (∀ s : ℝ, f (Circle.exp (2 * Real.pi * s)) = Circle.exp (2 * Real.pi * v s)) ∧
      ∀ s, v (s + 1) = v s + p := by
  have hpi := Real.two_pi_pos.ne'
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (f (Circle.exp (2 * Real.pi * 0)))
  obtain ⟨l, ⟨-, hl⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun s : ℝ => f (Circle.exp (2 * Real.pi * s)), by fun_prop⟩ : C(ℝ, Circle)) 0 θ hθ
  have hl' : ∀ s, Circle.exp (l s) = f (Circle.exp (2 * Real.pi * s)) := fun s => congrFun hl s
  have hper : ∀ s : ℝ, Circle.exp (2 * Real.pi * (s + 1)) = Circle.exp (2 * Real.pi * s) := by
    intro s
    rw [mul_add, mul_one]
    exact Circle.periodic_exp _
  obtain ⟨p, hp⟩ := Circle.exp_eq_exp.1 (show Circle.exp (l (0 + 1)) = Circle.exp (l 0) by
    rw [hl', hl', hper])
  have heq : (fun s => l (s + 1)) = fun s => l s + p * (2 * Real.pi) :=
    Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop) (funext fun s => by
      show Circle.exp (l (s + 1)) = Circle.exp (l s + p * (2 * Real.pi))
      rw [hl', hper, ← hl']
      exact (Circle.exp_eq_exp.2 ⟨p, rfl⟩).symm) 0 hp
  refine ⟨⟨fun s => l s / (2 * Real.pi), by fun_prop⟩, p, fun s => ?_, fun s => ?_⟩
  · show _ = Circle.exp (2 * Real.pi * (l s / (2 * Real.pi)))
    rw [mul_div_cancel₀ _ hpi, hl']
  · simp only [ContinuousMap.coe_mk, congrFun heq s]
    field_simp

/-- A closed curve of the circle squared lifts to a curve of the plane that advances by two
integers, which vanish only if the curve is contractible. -/
theorem exists_torus_lift (κ : C(Circle, Circle × Circle)) : ∃ (v : C(ℝ, ℝ × ℝ)) (p q : ℤ),
    (∀ s : ℝ, κ (Circle.exp (2 * Real.pi * s)) =
      (Circle.exp (2 * Real.pi * (v s).1), Circle.exp (2 * Real.pi * (v s).2))) ∧
      (∀ s, v (s + 1) = ((v s).1 + p, (v s).2 + q)) ∧ (p = 0 → q = 0 → κ.Nullhomotopic) := by
  obtain ⟨v₁, p, h₁, hp⟩ := exists_line_lift ⟨fun u => (κ u).1, by fun_prop⟩
  obtain ⟨v₂, q, h₂, hq⟩ := exists_line_lift ⟨fun u => (κ u).2, by fun_prop⟩
  refine ⟨⟨fun s => (v₁ s, v₂ s), by fun_prop⟩, p, q, fun s => Prod.ext (h₁ s) (h₂ s),
    fun s => Prod.ext (hp s) (hq s), ?_⟩
  rintro rfl rfl
  obtain ⟨H, hH⟩ := exists_circle_homotopy (X := Circle × Circle)
    ⟨fun x => (Circle.exp ((1 - (x.2 : ℝ)) * (2 * Real.pi * v₁ x.1)),
      Circle.exp ((1 - (x.2 : ℝ)) * (2 * Real.pi * v₂ x.1))), by fun_prop⟩
    fun s t => by simp [hp, hq]
  refine ⟨(1, 1), ⟨⟨⟨fun x => H (x.2, x.1), by fun_prop⟩, fun u => ?_, fun u => ?_⟩⟩⟩
  · obtain ⟨s, rfl⟩ := CompleteStructure.SlopeGeodesic.exists_eq_exp u
    show H (_, 0) = _
    rw [hH]
    refine Prod.ext ((h₁ s).trans ?_).symm ((h₂ s).trans ?_).symm <;> simp
  · obtain ⟨s, rfl⟩ := CompleteStructure.SlopeGeodesic.exists_eq_exp u
    show H (_, 1) = _
    rw [hH]
    simp

/-- A curve that represents a translation of the group of a cusp has the length of the vector of the
translation. -/
theorem isCurveLength_of_represents (hg : S.IsCuspHoroball g) {γ : S.Γ} {w : ℂ}
    (hγw : ∀ p, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p) = g • UpperHalfSpace.shift w p)
    (hw : w ≠ 0) {ι : X → M} (hι : Continuous ι) {c : Circle → M} (hc : S.Represents ι c γ) :
    S.IsCurveLength (S.proj '' closedHoroball g) ι c ‖w‖ := by
  obtain ⟨f, H, hf, hfγ, hH0, hH1⟩ := S.represents_iff_exists_equivariant.1 hc
  set k : ℝ → UpperHalfSpace := fun s => g⁻¹ • f s with hk
  have hkc : Continuous k := (continuous_const_smul _).comp hf
  have hk1 : ∀ s, k (s + 1) = UpperHalfSpace.shift w (k s) := fun s => by
    rw [hk]
    simp only
    rw [hfγ, ← smul_inv_smul g (f s), hγw, inv_smul_smul, inv_smul_smul]
  let kz : C(ℝ, ℂ) := ⟨fun s => (k s).z, (continuous_fst.comp continuous_coords).comp hkc⟩
  let kl : C(ℝ, ℝ) := ⟨fun s => Real.log (k s).t,
    ((continuous_snd.comp continuous_coords).comp hkc).log fun s => (k s).t_pos.ne'⟩
  let v : C(ℝ × I, ℂ × ℝ) := ⟨fun x => ((1 - (x.2 : ℝ)) * (x.1 * w) + (x.2 : ℝ) * kz x.1,
    x.2 * kl x.1), by fun_prop⟩
  have hv1 : ∀ s t, point (v (s + 1, t)) = UpperHalfSpace.shift w (point (v (s, t))) :=
      fun s t => by
    have h1 : kz (s + 1) = kz s + w := congrArg UpperHalfSpace.z (hk1 s)
    have h2 : kl (s + 1) = kl s := congrArg (fun p => Real.log p.t) (hk1 s)
    refine UpperHalfSpace.ext ?_ ?_
    · show (1 - ((t : ℝ) : ℂ)) * (((s + 1 : ℝ) : ℂ) * w) + ((t : ℝ) : ℂ) * kz (s + 1) =
        (1 - ((t : ℝ) : ℂ)) * ((s : ℂ) * w) + ((t : ℝ) : ℂ) * kz s + w
      rw [h1]
      push_cast
      ring
    · show Real.exp (t * kl (s + 1)) = Real.exp (t * kl s)
      rw [h2]
  obtain ⟨G, hG⟩ := exists_circle_homotopy (X := X) ⟨fun x => S.proj (g • point (v x)),
    S.proj_continuous.comp ((continuous_const_smul g).comp (continuous_point.comp v.continuous))⟩
    fun s t => by
      show S.proj (g • point (v (s + 1, t))) = S.proj (g • point (v (s, t)))
      rw [hv1, ← hγw, S.proj_apply_of_mem γ.2]
  have h0 := S.isCurveLength_of_translation hg γ.2 hγw hw 0 (fun u => G (u, 0)) fun s => by
    rw [hG]
    have : point (v (s, 0)) = mk (0 + s * w) 1 one_pos :=
      UpperHalfSpace.ext (by simp [v, point]) (by simp [v, point])
    exact congrArg (fun p => S.proj (g • p)) this
  have h1 := S.isCurveLength_comp (S.isCurveLength_of_homotopy h0 G (fun u => rfl) fun u => rfl)
    ⟨ι, hι⟩
  refine S.isCurveLength_of_homotopy h1 ⟨fun x => H (x.1, unitInterval.symm x.2), by fun_prop⟩
    (fun u => ?_) fun u => ?_
  · obtain ⟨s, rfl⟩ := CompleteStructure.SlopeGeodesic.exists_eq_exp u
    have : point (v (s, 1)) = k s := by
      refine UpperHalfSpace.ext ?_ ?_
      · show (1 - ((1 : ℝ) : ℂ)) * (s * w) + ((1 : ℝ) : ℂ) * (k s).z = (k s).z
        simp
      · show Real.exp (1 * Real.log (k s).t) = (k s).t
        rw [one_mul, Real.exp_log (k s).t_pos]
    have h2 : g • point (v (s, 1)) = f s := by rw [this, hk, smul_inv_smul]
    show H (_, unitInterval.symm 0) = ι (G (_, 1))
    rw [unitInterval.symm_zero, hH1, hG]
    exact congrArg (fun p => ι (S.proj p)) h2.symm
  · show H (u, unitInterval.symm 1) = c u
    rw [unitInterval.symm_one, hH0]

end Curves

section ClosedHoroballs

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {g g' : SL(2, ℂ)}

/-- The closure of a horoball. -/
theorem closure_horoball (g : SL(2, ℂ)) : closure (horoball g) = closedHoroball g :=
  closure_image_smul_setOf_one_lt_t g

/-- The interior of a closed horoball. -/
theorem interior_closedHoroball (g : SL(2, ℂ)) : interior (closedHoroball g) = horoball g := by
  have ht : IsOpenMap UpperHalfSpace.t := isOpenMap_snd.comp isOpenEmbedding_coords.isOpenMap
  have hc : Continuous UpperHalfSpace.t := continuous_snd.comp continuous_coords
  have h1 : interior {p : UpperHalfSpace | 1 ≤ p.t} = {p | 1 < p.t} := by
    rw [show {p : UpperHalfSpace | 1 ≤ p.t} = UpperHalfSpace.t ⁻¹' Ici 1 from rfl,
      ← ht.preimage_interior_eq_interior_preimage hc, interior_Ici]
    rfl
  rw [horoball, ← h1]
  exact ((moebius g).toHomeomorph.image_interior _).symm

/-- An isometry preserves a horoball exactly when it preserves the closed horoball. -/
theorem image_closedHoroball_eq_iff {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} :
    γ '' closedHoroball g = closedHoroball g ↔ γ '' horoball g = horoball g := by
  constructor
  · intro h
    rw [← interior_closedHoroball]
    nth_rw 2 [← h]
    exact γ.toHomeomorph.image_interior _
  · intro h
    rw [← closure_horoball]
    nth_rw 2 [← h]
    exact γ.toHomeomorph.image_closure _

/-- Only finitely many translates of the closed horoball of a cusp meet a compact set. -/
theorem finite_translates (hg : S.IsCuspHoroball g) {K : Set UpperHalfSpace} (hK : IsCompact K) :
    {A : Set UpperHalfSpace |
      (∃ γ ∈ S.Γ, γ '' closedHoroball g = A) ∧ (A ∩ K).Nonempty}.Finite := by
  obtain ⟨-, γ₁, γ₂, w₁, w₂, h₁, h₂, hli, hstab⟩ := hg
  have hγ₁ : γ₁ ∈ S.Γ := ((hstab γ₁).2 (Subgroup.subset_closure (mem_insert γ₁ {γ₂}))).1
  obtain ⟨T, hT1, hT⟩ := S.exists_forall_lt_t_apply_notMem (m := ⟨γ₁, hγ₁⟩)
    (by simpa using hli.ne_zero 0) h₁ hK
  set K' : Set UpperHalfSpace := (fun v => g • point v) ''
    (Metric.closedBall (0 : ℂ) (‖w₁‖ + ‖w₂‖) ×ˢ Icc 0 (Real.log T))
  have hK' : IsCompact K' := ((isCompact_closedBall _ _).prod isCompact_Icc).image
    ((continuous_const_smul g).comp continuous_point)
  obtain ⟨r, hr⟩ := (hK.union hK').isBounded.subset_closedBall (mk 0 1 one_pos)
  refine ((S.properlyDiscontinuous (mk 0 1 one_pos) r).image
    fun γ : UpperHalfSpace ≃ᵢ UpperHalfSpace => γ '' closedHoroball g).subset ?_
  rintro _ ⟨⟨γ, hγ, rfl⟩, _, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, hqK⟩
  have hqT : q.t ≤ T := not_lt.1 fun hlt => hT q hlt γ hγ hqK
  obtain ⟨m, n, hmn⟩ := exists_int_norm_sub_le hli q.z
  have hδ := (hstab _).2 (zpow_mul_zpow_mem_closure γ₁ γ₂ m n)
  set δ := γ₁ ^ m * γ₂ ^ n with hδdef
  refine ⟨γ * δ, ⟨S.Γ.mul_mem hγ hδ.1, γ (g • q), ?_, hr (Or.inl hqK)⟩, ?_⟩
  · refine ⟨g • point (q.z - (m * w₁ + n * w₂), Real.log q.t), hr (Or.inr ⟨_, ⟨?_, ?_⟩, rfl⟩), ?_⟩
    · exact mem_closedBall_zero_iff.2 hmn
    · exact ⟨Real.log_nonneg hq, Real.log_le_log q.t_pos hqT⟩
    · rw [IsometryEquiv.mul_apply, hδdef, zpow_mul_zpow_apply_smul h₁ h₂]
      congr 2
      exact UpperHalfSpace.ext (sub_add_cancel _ _) (Real.exp_log q.t_pos)
  · show (γ * δ) '' closedHoroball g = γ '' closedHoroball g
    rw [IsometryEquiv.coe_mul, image_comp, hδ.2]

/-- The translates of the closed horoball of a cusp are equal or disjoint. -/
theorem image_eq_or_disjoint (hg : S.IsCuspHoroball g) {γ δ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hγ : γ ∈ S.Γ) (hδ : δ ∈ S.Γ) : γ '' closedHoroball g = δ '' closedHoroball g ∨
      Disjoint (γ '' closedHoroball g) (δ '' closedHoroball g) := by
  have key : ∀ A : Set UpperHalfSpace, δ '' ((δ⁻¹ * γ) '' A) = γ '' A := fun A => by
    rw [← image_comp, ← IsometryEquiv.coe_mul, mul_inv_cancel_left]
  refine (hg.1 _ (S.Γ.mul_mem (S.Γ.inv_mem hδ) hγ)).imp (fun h => ?_) fun h => ?_
  · rw [← key, h]
  · rw [← key]
    exact (disjoint_image_iff δ.injective).2 h

/-- A closed horoball in the preimage of a cusp neighbourhood lies in one horoball of the cusp. -/
theorem exists_closedHoroball_subset (hg' : S.IsCuspHoroball g')
    (hgg : S.proj '' closedHoroball g ⊆ S.proj '' closedHoroball g') :
    ∃ η ∈ S.Γ, closedHoroball g ⊆ η '' closedHoroball g' := by
  have hcov : ∀ x ∈ closedHoroball g, ∃ η ∈ S.Γ, x ∈ η '' closedHoroball g' := fun x hx => by
    obtain ⟨y, hy, hyx⟩ := hgg ⟨x, hx, rfl⟩
    obtain ⟨η, hη, hηy⟩ := S.proj_eq_iff_exists_mem.1 hyx
    exact ⟨η, hη, y, hy, hηy⟩
  have hx₀ : g • mk 0 1 one_pos ∈ closedHoroball g := ⟨_, (mk_t _ _ _).ge, rfl⟩
  obtain ⟨η, hη, hηx⟩ := hcov _ hx₀
  refine ⟨η, hη, ?_⟩
  have hclosed : ∀ γ : UpperHalfSpace ≃ᵢ UpperHalfSpace, IsClosed (γ '' closedHoroball g') :=
    fun γ => γ.toHomeomorph.isClosedMap _ (by rw [← closure_horoball]; exact isClosed_closure)
  let 𝒜 : Set (Set UpperHalfSpace) :=
    {A | (∃ γ ∈ S.Γ, γ '' closedHoroball g' = A) ∧ A ≠ η '' closedHoroball g'}
  have hV : IsClosed (⋃ A : 𝒜, (A : Set UpperHalfSpace)) := by
    refine LocallyFinite.isClosed_iUnion (fun x => ?_) ?_
    · obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
      refine ⟨K, hKx, ((finite_translates hg' hK).preimage Subtype.val_injective.injOn).subset ?_⟩
      exact fun A hA => ⟨A.2.1, hA⟩
    · rintro ⟨_, ⟨γ, -, rfl⟩, -⟩
      exact hclosed γ
  have hD : IsPreconnected (closedHoroball g) := by
    rw [← closure_horoball]
    exact (isPreconnected_image_smul_setOf_lt_t g zero_le_one).closure
  have hsub : closedHoroball g ⊆ η '' closedHoroball g' ∪ ⋃ A : 𝒜, (A : Set UpperHalfSpace) := by
    intro x hx
    obtain ⟨γ, hγ, hγx⟩ := hcov x hx
    by_cases h : γ '' closedHoroball g' = η '' closedHoroball g'
    · exact Or.inl (h ▸ hγx)
    · exact Or.inr (mem_iUnion.2 ⟨⟨_, ⟨γ, hγ, rfl⟩, h⟩, hγx⟩)
  intro x hx
  refine (hsub hx).resolve_right fun hx' => ?_
  obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 hD _ _ (hclosed η) hV hsub
    ⟨_, hx₀, hηx⟩ ⟨x, hx, hx'⟩
  obtain ⟨⟨_, ⟨γ, hγ, rfl⟩, hne⟩, hyA⟩ := mem_iUnion.1 hy'
  exact disjoint_left.1 ((image_eq_or_disjoint hg' hγ hη).resolve_left hne) hyA hy

/-- A closed horoball with the image of a cusp neighbourhood is a horoball of the cusp. -/
theorem exists_image_closedHoroball_eq (hg' : S.IsCuspHoroball g')
    (hgg : S.proj '' closedHoroball g = S.proj '' closedHoroball g') :
    ∃ η ∈ S.Γ, η '' closedHoroball g' = closedHoroball g := by
  obtain ⟨η, hη, hsub⟩ := exists_closedHoroball_subset hg' hgg.subset
  refine ⟨η, hη, ?_⟩
  obtain ⟨g₁, hg₁⟩ := exists_image_horoball η g'
  have hcl : η '' closedHoroball g' = closedHoroball g₁ := by
    rw [← closure_horoball, ← closure_horoball, ← hg₁]
    exact η.toHomeomorph.image_closure _
  rw [hcl] at hsub ⊢
  have hk := lower_left_eq_zero_of_horoball_subset (g := g) (g' := g₁) (by
    rw [← interior_closedHoroball, ← interior_closedHoroball]
    exact interior_mono hsub)
  set k := g₁⁻¹ * g with hkdef
  have hgk : ∀ p : UpperHalfSpace, g • p = g₁ • (k • p) := fun p => by
    rw [← mul_smul, hkdef, mul_inv_cancel_left]
  have hkt := smul_t_of_lower_left_eq_zero k hk
  set c := Complex.normSq (k 0 0) with hc
  -- the horoballs have the same height
  have hc1 : c ≤ 1 := by
    have hx : g₁ • mk 0 1 one_pos ∈ closedHoroball g₁ := ⟨_, (mk_t _ _ _).ge, rfl⟩
    obtain ⟨z, hz, hzx⟩ := hcl.superset hx
    obtain ⟨_, ⟨q, hq, rfl⟩, hqz⟩ := hgg.superset ⟨z, hz, rfl⟩
    obtain ⟨γ, hγ, hγq⟩ := S.proj_eq_iff_exists_mem.1 hqz
    have hηγ : η (γ (g • q)) = g₁ • mk 0 1 one_pos := by rw [hγq, hzx]
    have hqmem : g • q ∈ closedHoroball g₁ := hsub ⟨q, hq, rfl⟩
    have hstab : (η * γ) '' closedHoroball g₁ = closedHoroball g₁ := by
      have h1 := (image_eq_or_disjoint hg' (S.Γ.mul_mem (S.Γ.mul_mem hη hγ) hη) hη).resolve_right
        fun hd => by
          rw [IsometryEquiv.coe_mul, image_comp, hcl] at hd
          exact disjoint_left.1 hd ⟨g • q, hqmem, hηγ⟩ hx
      rwa [IsometryEquiv.coe_mul, image_comp, hcl] at h1
    obtain ⟨A, b, hA⟩ := exists_plane_isometry (image_closedHoroball_eq_iff.1 hstab)
    have h2 := hA (k • q)
    rw [← hgk, IsometryEquiv.mul_apply, hηγ] at h2
    have h3 : 1 = (k • q).t := congrArg UpperHalfSpace.t (MulAction.injective g₁ h2)
    rw [hkt] at h3
    have hq1 : 1 ≤ q.t := hq
    nlinarith [Complex.normSq_nonneg (k 0 0)]
  have hc1' : 1 ≤ c := by
    obtain ⟨q, hq, hqx⟩ := hsub ⟨mk 0 1 one_pos, (mk_t _ _ _).ge, rfl⟩
    have h1 : q = k • mk 0 1 one_pos := MulAction.injective g₁ (hqx.trans (hgk _))
    have hq1 : 1 ≤ q.t := hq
    rwa [h1, hkt, mk_t, mul_one] at hq1
  refine Subset.antisymm ?_ hsub
  rintro _ ⟨p, hp, rfl⟩
  refine ⟨k⁻¹ • p, ?_, (hgk _).trans (by rw [smul_inv_smul])⟩
  have h1 := hkt (k⁻¹ • p)
  rw [smul_inv_smul, le_antisymm hc1 hc1', one_mul] at h1
  exact (show 1 ≤ p.t from hp).trans_eq h1

end ClosedHoroballs

section Unique

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]

/-- A curve of a topological 3-manifold has at most one length on the boundary of a cusp
neighbourhood of a structure on the interior. -/
theorem isSlopeLength_unique [ChartedSpace (EuclideanHalfSpace 3) M]
    (hM : Canon.IsTopologicalManifoldWithBoundary 3 M) {S : CompleteStructure X} {C : Set X}
    {ι : X → M} {c : Circle → M} {ℓ ℓ' : ℝ} (h : S.IsSlopeLength C ι c ℓ)
    (h' : S.IsSlopeLength C ι c ℓ') : ℓ = ℓ' := by
  obtain ⟨hι, hr, -, hℓ⟩ := h
  obtain ⟨-, -, -, hℓ'⟩ := h'
  rw [← TopManifold.other_manifoldInterior_eq_modelInterior] at hr
  obtain ⟨f, H, hfc, hf, hH0, hH1⟩ := S.exists_isCurveLength_id_of_isCurveLength hℓ
  obtain ⟨f', H', hfc', hf', hH0', hH1'⟩ := S.exists_isCurveLength_id_of_isCurveLength hℓ'
  obtain ⟨F, hF0, -, hFint, hFK⟩ := hM.exists_push_into_interior isOpen_univ
    ((isCompact_range H.continuous).union (isCompact_range H'.continuous)) (subset_univ _)
  have lift : ∀ G : C(Circle × I, M), (∀ w, G w ∈ Canon.manifoldInterior 3 M) →
      ∃ G' : C(Circle × I, X), ∀ w, ι (G' w) = G w := fun G hGi => by
    choose G' hG' using fun w => hr.superset (hGi w)
    exact ⟨⟨G', hι.isInducing.continuous_iff.2 (by
      rw [show ι ∘ G' = G from funext hG']; exact G.continuous)⟩, hG'⟩
  have hιr : ∀ x, ι x ∈ Canon.manifoldInterior 3 M := fun x => hr.subset (mem_range_self x)
  obtain ⟨A, hA⟩ := lift ⟨fun w => F (w.2, ι (f w.1)), F.continuous.comp
    (continuous_snd.prodMk (hι.continuous.comp (hfc.comp continuous_fst)))⟩
    fun w => hFint _ _ (hιr _)
  obtain ⟨B, hB⟩ := lift ⟨fun w => F (1, H (w.1, unitInterval.symm w.2)), by fun_prop⟩
    fun w => hFK _ (Or.inl (mem_range_self _))
  obtain ⟨B', hB'⟩ := lift ⟨fun w => F (1, H' w), by fun_prop⟩
    fun w => hFK _ (Or.inr (mem_range_self _))
  obtain ⟨A', hA'⟩ := lift ⟨fun w => F (unitInterval.symm w.2, ι (f' w.1)), F.continuous.comp
    ((unitInterval.continuous_symm.comp continuous_snd).prodMk
      (hι.continuous.comp (hfc'.comp continuous_fst)))⟩ fun w => hFint _ _ (hιr _)
  have h1 := S.isCurveLength_of_homotopy hf A (fun u => hι.injective (by simp [hA, hF0]))
    fun u => rfl
  have h2 := S.isCurveLength_of_homotopy h1 B
    (fun u => hι.injective (by simp [hA, hB, hH1])) fun u => rfl
  have h3 := S.isCurveLength_of_homotopy h2 B'
    (fun u => hι.injective (by simp [hB', hB, hH0, hH0'])) fun u => rfl
  have h4 := S.isCurveLength_of_homotopy h3 A' (c' := f')
    (fun u => hι.injective (by simp [hB', hA', hH1'])) fun u => hι.injective (by simp [hA', hF0])
  exact S.isCurveLength_unique h4 hf'

end Unique

section Neighbourhoods

open Canon (Torus Slope cuspRegion IsEmbeddedCuspNeighborhoods)

/-- The horoballs of the two models correspond. -/
theorem exists_image_horoball_eq {B : Set Canon.UpperHalfSpace3}
    (hB : Canon.UpperHalfSpace3.IsHoroball B) : ∃ g : SL(2, ℂ), toOther '' horoball g = B := by
  obtain ⟨g, c, hc, rfl⟩ := hB
  refine ⟨g * dilationMatrix c hc, ?_⟩
  rw [horoball_mul_dilationMatrix, image_image]
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨toOther p, hp, (toOther_smul g p).symm⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨p, rfl⟩ := toOther.surjective q
    exact ⟨p, hq, toOther_smul g p⟩

variable {ι M : Type*} [TopologicalSpace M] {U : Set M}
  {Γ : Subgroup (Canon.UpperHalfSpace3 ≃ᵢ Canon.UpperHalfSpace3)} {e : ι → Torus → M}
  {φ : U ≃ₜ MulAction.orbitRel.Quotient Γ Canon.UpperHalfSpace3}
  {B : ι → Set Canon.UpperHalfSpace3} (h : IsEmbeddedCuspNeighborhoods e φ B) {i : ι}
  {g : SL(2, ℂ)}

/-- An element of the group maps corresponding sets to corresponding sets. -/
theorem image_toOther_image (γ : Γ) (δ : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (hδ : isometryGroupEquiv δ = γ) (A : Set UpperHalfSpace) :
    (fun p => γ • p) '' (toOther '' A) = toOther '' (δ '' A) := by
  rw [image_image, image_image]
  refine image_congr fun p _ => ?_
  rw [← isometryGroupEquiv_apply, hδ]
  rfl

include h in
/-- The horoballs of embedded cusp neighbourhoods are invariant. -/
theorem isInvariantHoroball (hg : toOther '' horoball g = B i) :
    IsInvariantHoroball (completeStructure h.isUniformizingGroup φ) g := by
  intro γ hγ hne
  have h1 := h.eq_of_inter_nonempty i i ⟨isometryGroupEquiv γ, hγ⟩ (by
    rw [← hg, image_toOther_image _ γ rfl, ← image_inter toOther.injective]
    exact hne.image _)
  rw [← hg, image_toOther_image _ γ rfl] at h1
  exact toOther.injective.image_injective h1.2

/-- The image of the horoball. -/
theorem mem_proj_image_horoball_iff (hΓ : Canon.IsUniformizingGroup Γ U) {A : Set UpperHalfSpace}
    (x : U) : x ∈ (completeStructure hΓ φ).proj '' A ↔
      φ x ∈ Quotient.mk (MulAction.orbitRel Γ Canon.UpperHalfSpace3) '' (toOther '' A) := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨toOther p, ⟨p, hp, rfl⟩, (apply_completeStructure_proj hΓ φ p).symm⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, hpx⟩
    exact ⟨p, hp, φ.injective ((apply_completeStructure_proj hΓ φ p).trans hpx)⟩

include h in
/-- The tori are embedded in the boundary. -/
theorem isEmbedding_torus (i : ι) :
    IsEmbedding (e i) ∧ range (e i) ⊆ TopManifold.boundary 3 M := by
  refine ⟨h.isEmbedding.comp IsEmbedding.sigmaMk, ?_⟩
  rw [TopManifold.boundary_eq_other_of_other h.isManifold, ← h.iUnion_range]
  exact subset_iUnion (fun i => range (e i)) i

include h in
/-- A collar of a torus gives an end in the neighbourhood of its cusp. -/
theorem exists_torusEnd (hg : toOther '' horoball g = B i) :
    ∃ (c : Torus × Ico (0 : ℝ) 1 → M) (E : Torus × ℝ → U) (t₀ : ℝ), Continuous c ∧
      (∀ x, c (x, ⟨0, le_rfl, one_pos⟩) = e i x) ∧ Manifold3.IsTorusEnd E ∧
      (∀ q, (E q : M) = c (q.1, Manifold3.collarHeight q.2)) ∧
      E '' {q | t₀ < q.2} ⊆
        (completeStructure h.isUniformizingGroup φ).proj '' horoball g := by
  have := h.isManifold.t2Space
  obtain ⟨hτ, hsub⟩ := isEmbedding_torus h i
  obtain ⟨c, hc, hc0, hcb⟩ := Manifold3.exists_collar_of_torus
    (TopManifold.IsTopologicalManifold.ofOther h.isManifold) hτ hsub
  have hU : range (Subtype.val : U → M) = (TopManifold.boundary 3 M)ᶜ := by
    rw [Subtype.range_coe, TopManifold.boundary_eq_other_of_other h.isManifold,
      Canon.manifoldBoundary, compl_compl, h.eq_manifoldInterior]
  obtain ⟨E, hE, hEc⟩ := Manifold3.exists_isTorusEnd_of_collar IsEmbedding.subtypeVal hU hc hcb
  -- a part of the collar lies in the neighbourhood of the cusp
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (⟨0, le_rfl, one_pos⟩ : Ico (0 : ℝ) 1)))
    ((h.isOpen_cuspRegion i).preimage hc.continuous) (by
      rintro ⟨x, r⟩ ⟨-, rfl⟩
      exact Or.inl ⟨x, (hc0 x).symm⟩)
  have hlim : Filter.Tendsto Manifold3.collarHeight Filter.atTop
      (𝓝 (⟨0, le_rfl, one_pos⟩ : Ico (0 : ℝ) 1)) := by
    rw [tendsto_subtype_rng]
    exact (Filter.tendsto_atTop_add_const_left _ 1 Real.tendsto_exp_atTop).inv_tendsto_atTop
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.1 (hlim (hv.mem_nhds (h0v rfl)))
  refine ⟨c, E, t₀, hc.continuous, hc0, hE, hEc, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  have hmem : (E q : M) ∈ cuspRegion e φ B i := by
    rw [hEc]
    exact huv ⟨hu (mem_univ _), ht₀ q.2 (le_of_lt hq)⟩
  rw [mem_proj_image_horoball_iff, hg]
  rcases hmem with hr | ⟨y, hy, hyq⟩
  · exact absurd (hsub hr) (hU.subset ⟨E q, rfl⟩)
  · rwa [← Subtype.ext hyq]

include h in
/-- The group of a cusp with a torus is generated by two independent translations along its
horoball, and each closed curve of the torus, unless it is contractible, represents a nontrivial
element. -/
theorem exists_cusp_data (hg : toOther '' horoball g = B i) :
    ∃ (M₀ L₀ : (completeStructure h.isUniformizingGroup φ).Γ) (a b : ℂ),
      LinearIndependent ℝ ![a, b] ∧
      (∀ p, (M₀ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p) = g • UpperHalfSpace.shift a p) ∧
      (∀ p, (L₀ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p) = g • UpperHalfSpace.shift b p) ∧
      (∀ γ : UpperHalfSpace ≃ᵢ UpperHalfSpace,
        γ ∈ (completeStructure h.isUniformizingGroup φ).Γ ∧ γ '' horoball g = horoball g ↔
        γ ∈ Subgroup.closure
          {(M₀ : UpperHalfSpace ≃ᵢ UpperHalfSpace), (L₀ : UpperHalfSpace ≃ᵢ UpperHalfSpace)}) ∧
      ∀ κ : C(Circle, Torus), ¬ κ.Nullhomotopic →
        ∃ (γ : (completeStructure h.isUniformizingGroup φ).Γ) (w : ℂ), w ≠ 0 ∧
          (∀ p, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g • p) = g • UpperHalfSpace.shift w p) ∧
          (completeStructure h.isUniformizingGroup φ).Represents Subtype.val
            (fun u => e i (κ u)) γ ∧
          ∀ s : Slope, IsEmbedding κ → s.IsRepresentedBy (range κ) →
            Canon.RepresentsSlope e φ B i s ⟨isometryGroupEquiv γ.1, γ.2⟩ := by
  set S := completeStructure h.isUniformizingGroup φ with hS
  obtain ⟨c, E, t₀, hc, hc0, hE, hEc, hEg⟩ := exists_torusEnd h hg
  obtain ⟨F, M₀, L₀, a, b, hproj, hequiv, hball, hli, ha, hb, hK⟩ :=
    (isInvariantHoroball h hg).exists_lift (hE.tail t₀) (by rw [hE.range_tail t₀]; exact hEg)
  refine ⟨M₀, L₀, a, b, hli, ha, hb, hK, fun κ hκ => ?_⟩
  obtain ⟨v, p, q, hv, hv1, hpq⟩ := exists_torus_lift κ
  have hmemΓ : (M₀ ^ p * L₀ ^ q : S.Γ).1 = (M₀ : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ p *
      (L₀ : UpperHalfSpace ≃ᵢ UpperHalfSpace) ^ q := by simp
  -- the collar from the torus to the level `T₁` of the end
  set T₁ : ℝ := t₀ + Real.exp (0 + Real.exp 0) with hT₁
  have hht : ∀ u : I, (u : ℝ) * (Manifold3.collarHeight T₁ : ℝ) ∈ Ico (0 : ℝ) 1 := fun u =>
    ⟨mul_nonneg u.2.1 (Manifold3.collarHeight_pos _).le,
      (mul_le_of_le_one_left (Manifold3.collarHeight_pos _).le u.2.2).trans_lt
        (Manifold3.collarHeight T₁).2.2⟩
  let P : C(Circle × I, M) := ⟨fun x => c (κ x.1, ⟨(x.2 : ℝ) * Manifold3.collarHeight T₁,
    hht x.2⟩), hc.comp (by fun_prop)⟩
  let w : C(I, UpperHalfSpace) := ⟨fun s => F ((v s).1, (v s).2, 0), by fun_prop⟩
  have hP0 : ∀ z, P (z, 0) = e i (κ z) := fun z => by
    rw [← hc0]
    exact congrArg (fun r => c (κ z, r)) (Subtype.ext (zero_mul _))
  have hP1 : ∀ s : ℝ, P (Circle.exp (2 * Real.pi * s), 1) =
      S.proj (F ((v s).1, (v s).2, 0)) := fun s => by
    rw [hproj, hEc, ← hv]
    exact congrArg (fun r => c (κ _, r)) (Subtype.ext (one_mul _))
  have hPreg : ∀ x, P x ∈ cuspRegion e φ B i := by
    rintro ⟨z, u⟩
    set r : Ico (0 : ℝ) 1 := ⟨(u : ℝ) * Manifold3.collarHeight T₁, hht u⟩ with hr
    rcases eq_or_lt_of_le r.2.1 with h0 | h0
    · refine Or.inl ⟨κ z, ?_⟩
      rw [← hc0]
      exact congrArg (fun r => c (κ z, r)) (Subtype.ext h0)
    · have hlog := Manifold3.collarHeight_log h0
      have hle : T₁ ≤ Real.log ((r : ℝ)⁻¹ - 1) := by
        rw [← Manifold3.collarHeight_le_iff, hlog]
        exact mul_le_of_le_one_left (Manifold3.collarHeight_pos _).le u.2.2
      have hlt : t₀ < Real.log ((r : ℝ)⁻¹ - 1) :=
        (lt_add_of_pos_right t₀ (Real.exp_pos _)).trans_le hle
      refine Or.inr ⟨E (κ z, Real.log ((r : ℝ)⁻¹ - 1)), ?_, ?_⟩
      · have := hEg ⟨(κ z, Real.log ((r : ℝ)⁻¹ - 1)), hlt, rfl⟩
        rwa [mem_proj_image_horoball_iff, hg] at this
      · rw [hEc, hlog]
        rfl
  have hw1 : w 1 = (M₀ ^ p * L₀ ^ q : S.Γ).1 (w 0) := by
    rw [hmemΓ]
    have := hv1 0
    rw [zero_add] at this
    show F ((v 1).1, (v 1).2, 0) = _
    rw [this]
    exact hequiv p q _ _ _
  refine ⟨M₀ ^ p * L₀ ^ q, p * a + q * b, fun h0 => ?_, fun x => ?_,
    ⟨w, P, hw1, hP0, fun s => hP1 s⟩, fun s hκe hs => ⟨κ, ⟨fun t => toOther (w t), by fun_prop⟩,
      ⟨fun x => P (Circle.exp (2 * Real.pi * x.2), x.1), by fun_prop⟩, hκe, hs, fun t => ?_, ?_,
      fun x => hPreg _, fun u => ?_, fun t => hP0 _, fun t => ?_⟩⟩
  · have h1 : ((p : ℤ) : ℝ) • a + ((q : ℤ) : ℝ) • b = 0 := by simpa using h0
    obtain ⟨hp, hq⟩ := LinearIndependent.pair_iff.1 hli _ _ h1
    exact hκ (hpq (by exact_mod_cast hp) (by exact_mod_cast hq))
  · rw [hmemΓ]
    exact zpow_mul_zpow_apply_smul ha hb p q x
  · exact hg.subset ⟨_, hball _, rfl⟩
  · show toOther (w 1) = isometryGroupEquiv (M₀ ^ p * L₀ ^ q : S.Γ).1 (toOther (w 0))
    rw [isometryGroupEquiv_apply, hw1]
  · show P (Circle.exp (2 * Real.pi * (0 : ℝ)), u) = P (Circle.exp (2 * Real.pi * (1 : ℝ)), u)
    simp
  · refine (hP1 t).trans (congrArg Subtype.val (φ.injective ?_))
    rw [apply_completeStructure_proj, φ.apply_symm_apply]
    rfl

/-- A translation along a horosphere moves its points by the length of the vector. -/
theorem horosphericalDist_eq {γ : Γ} {δ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hδ : isometryGroupEquiv δ = γ) {w : ℂ}
    (hw : ∀ p, δ (g • p) = g • UpperHalfSpace.shift w p) {p : Canon.UpperHalfSpace3}
    (hp : p ∈ frontier (toOther '' horoball g)) :
    Canon.UpperHalfSpace3.horosphericalDist p (γ • p) = ‖w‖ := by
  rw [show toOther '' horoball g = toOther.toHomeomorph '' horoball g from rfl,
    ← toOther.toHomeomorph.image_frontier, (isOpen_horoball g).frontier_eq, closure_horoball] at hp
  obtain ⟨_, ⟨⟨q, hq, rfl⟩, hq'⟩, rfl⟩ := hp
  have hq1 : q.t = 1 := le_antisymm (not_lt.1 fun h => hq' ⟨q, h, rfl⟩) hq
  have h1 : γ • toOther (g • q) = toOther (g • UpperHalfSpace.shift w q) := by
    rw [← hw, ← isometryGroupEquiv_apply, hδ]
    rfl
  show Canon.UpperHalfSpace3.horosphericalDist (toOther (g • q)) (γ • toOther (g • q)) = _
  rw [h1, Canon.UpperHalfSpace3.horosphericalDist, toOther.dist_eq, dist_smul]
  have h2 : Real.cosh (dist q (UpperHalfSpace.shift w q)) = 1 + Complex.normSq w / 2 := by
    refine (cosh_dist_mk_add q w).trans ?_
    rw [hq1, one_pow, mul_one]
  set d := dist q (UpperHalfSpace.shift w q)
  have h3 := Real.cosh_two_mul (d / 2)
  rw [mul_div_cancel₀ d two_ne_zero, h2, Real.cosh_sq, Complex.normSq_eq_norm_sq] at h3
  have h4 : 0 ≤ Real.sinh (d / 2) := Real.sinh_nonneg_iff.2 (by positivity)
  refine (pow_left_inj₀ (mul_nonneg two_pos.le h4) (norm_nonneg w) two_ne_zero).1 ?_
  linarith [mul_pow 2 (Real.sinh (d / 2)) 2]

/-- The part of the interior `U` that corresponds to a closed horoball, the closure of `A`. -/
def closedCusp (φ : U ≃ₜ MulAction.orbitRel.Quotient Γ Canon.UpperHalfSpace3)
    (A : Set Canon.UpperHalfSpace3) : Set U :=
  φ ⁻¹' (Quotient.mk (MulAction.orbitRel Γ Canon.UpperHalfSpace3) '' closure A)

/-- The closures of corresponding horoballs correspond. -/
theorem closure_image_horoball (g : SL(2, ℂ)) :
    closure (toOther '' horoball g) = toOther '' closedHoroball g := by
  rw [← closure_horoball]
  exact (toOther.toHomeomorph.image_closure _).symm

/-- The closed cusp is the image of the closed horoball. -/
theorem closedCusp_eq (hΓ : Canon.IsUniformizingGroup Γ U) (g : SL(2, ℂ)) :
    closedCusp φ (toOther '' horoball g) = (completeStructure hΓ φ).proj '' closedHoroball g := by
  ext x
  rw [mem_proj_image_horoball_iff, closedCusp, closure_image_horoball]
  rfl

/-- The translates of the closed horoball that `A` fills do not touch: each of them is the closed
horoball itself or disjoint from it. -/
def TranslatesApart (Γ : Subgroup (Canon.UpperHalfSpace3 ≃ᵢ Canon.UpperHalfSpace3))
    (A : Set Canon.UpperHalfSpace3) : Prop :=
  ∀ γ : Γ, (fun p => γ • p) '' closure A = closure A ∨
    Disjoint ((fun p => γ • p) '' closure A) (closure A)

/-- The condition in the other model. -/
theorem translatesApart_iff (g : SL(2, ℂ)) : TranslatesApart Γ (toOther '' horoball g) ↔
    ∀ γ ∈ officialGroup Γ, γ '' closedHoroball g = closedHoroball g ∨
      Disjoint (γ '' closedHoroball g) (closedHoroball g) := by
  rw [TranslatesApart, closure_image_horoball]
  constructor
  · intro h γ hγ
    refine (h ⟨isometryGroupEquiv γ, hγ⟩).imp (fun h => ?_) fun h => ?_
    · rw [image_toOther_image _ γ rfl] at h
      exact toOther.injective.image_injective h
    · rw [image_toOther_image _ γ rfl] at h
      exact (disjoint_image_iff toOther.injective).1 h
  · intro h γ
    have hγ : isometryGroupEquiv (isometryGroupEquiv.symm γ.1) = γ :=
      MulEquiv.apply_symm_apply _ _
    rw [image_toOther_image γ _ hγ]
    refine (h (isometryGroupEquiv.symm γ.1) (by
      show isometryGroupEquiv (isometryGroupEquiv.symm γ.1) ∈ Γ
      rw [hγ]
      exact γ.2)).imp (fun h => by rw [h]) fun h => (disjoint_image_iff toOther.injective).2 h

include h in
/-- A horoball of embedded cusp neighbourhoods covers a cusp of rank two exactly when the translates
of its closure do not touch. -/
theorem isCuspHoroball_iff (hg : toOther '' horoball g = B i) :
    (completeStructure h.isUniformizingGroup φ).IsCuspHoroball g ↔ TranslatesApart Γ (B i) := by
  rw [← hg, translatesApart_iff]
  refine ⟨fun hc => hc.1, fun hc => ⟨hc, ?_⟩⟩
  obtain ⟨M₀, L₀, a, b, hli, ha, hb, hK, -⟩ := exists_cusp_data h hg
  refine ⟨M₀, L₀, a, b, ha, hb, hli, fun γ => ?_⟩
  rw [image_closedHoroball_eq_iff]
  exact hK γ

/-- A circle that represents a slope is not contractible. -/
theorem not_nullhomotopic_of_isRepresentedBy {s : Slope} {c : C(Circle, Torus)} (hc : IsEmbedding c)
    (hs : s.IsRepresentedBy (range c)) : ¬ c.Nullhomotopic := by
  obtain ⟨⟨c', hc', hr, hn⟩, -⟩ := hs
  intro h
  have hmem : ∀ z, c' z ∈ range c := fun z => hr.subset ⟨z, rfl⟩
  let ν : C(Circle, Circle) := ⟨fun z => hc.toHomeomorph.symm ⟨c' z, hmem z⟩, by fun_prop⟩
  have hν : c.comp ν = c' := ContinuousMap.ext fun z =>
    congrArg Subtype.val (hc.toHomeomorph.apply_symm_apply ⟨c' z, hmem z⟩)
  exact hn (hν ▸ h.comp_left ν)

include h in
/-- A slope has a length on every cusp. If the translates of the closed horoball do not touch, the
circles that represent the slope have this length too. -/
theorem exists_isSlopeLength [ChartedSpace (EuclideanHalfSpace 3) M] (i : ι) {s : Slope}
    {c : C(Circle, Torus)} (hc : IsEmbedding c) (hs : s.IsRepresentedBy (range c)) :
    ∃ ℓ, Canon.IsSlopeLength e φ B i s ℓ ∧ (TranslatesApart Γ (B i) →
      (completeStructure h.isUniformizingGroup φ).IsSlopeLength (closedCusp φ (B i)) Subtype.val
        (fun u => e i (c u)) ℓ) := by
  obtain ⟨g, hg⟩ := exists_image_horoball_eq (h.isHoroball i)
  obtain ⟨-, -, -, -, -, -, -, -, hcurve⟩ := exists_cusp_data h hg
  obtain ⟨γ, w, hw, hγw, hrep, hslope⟩ := hcurve c (not_nullhomotopic_of_isRepresentedBy hc hs)
  refine ⟨‖w‖, ⟨h, ⟨isometryGroupEquiv γ.1, γ.2⟩, hslope s hc hs, fun p hp =>
    horosphericalDist_eq rfl hγw (hg.symm ▸ hp)⟩, fun hap => ?_⟩
  have hg' := (isCuspHoroball_iff h hg).2 hap
  rw [← hg, closedCusp_eq h.isUniformizingGroup]
  refine ⟨IsEmbedding.subtypeVal, ?_, ⟨g, hg', rfl⟩,
    isCurveLength_of_represents hg' hγw hw continuous_subtype_val hrep⟩
  rw [Subtype.range_coe, h.eq_manifoldInterior,
    TopManifold.other_manifoldInterior_eq_modelInterior]

include h in
/-- **The lengths of slopes agree.** Let the horoballs `B` give embedded cusp neighbourhoods of `M`,
and let the circle `c` of the torus represent the slope `s`. Then `ℓ` is the length of the image of
`c` on the closed cusp of `B i` in the sense of `Hyperbolic.CompleteStructure.IsSlopeLength` exactly
when it is the length of `s` in the sense of `Canon.IsSlopeLength` and the translates of the closed
horoball do not touch. The charts on `M`, which exist by `h.isManifold`, enter only through the
interior of `M`. -/
theorem isSlopeLength_iff [ChartedSpace (EuclideanHalfSpace 3) M] (i : ι) {s : Slope}
    {c : C(Circle, Torus)} (hc : IsEmbedding c) (hs : s.IsRepresentedBy (range c)) (ℓ : ℝ) :
    (completeStructure h.isUniformizingGroup φ).IsSlopeLength (closedCusp φ (B i)) Subtype.val
        (fun u => e i (c u)) ℓ ↔
      Canon.IsSlopeLength e φ B i s ℓ ∧ TranslatesApart Γ (B i) := by
  obtain ⟨ℓ₀, h1, h2⟩ := exists_isSlopeLength h i hc hs
  constructor
  · intro hℓ
    have hap : TranslatesApart Γ (B i) := by
      obtain ⟨g, hg⟩ := exists_image_horoball_eq (h.isHoroball i)
      obtain ⟨-, -, ⟨g', hg', hgg⟩, -⟩ := hℓ
      rw [← hg, closedCusp_eq h.isUniformizingGroup] at hgg
      obtain ⟨η, hη, hηg⟩ := exists_image_closedHoroball_eq hg' hgg
      rw [← hg, translatesApart_iff]
      intro δ hδ
      have := image_eq_or_disjoint hg'
        ((completeStructure h.isUniformizingGroup φ).Γ.mul_mem hδ hη) hη
      rwa [IsometryEquiv.coe_mul, image_comp, hηg] at this
    exact ⟨isSlopeLength_unique h.isManifold (h2 hap) hℓ ▸ h1, hap⟩
  · rintro ⟨hℓ, hap⟩
    exact h1.eq hℓ ▸ h2 hap

end Neighbourhoods

end Published.Links.SlopeLength
