/-
Automorphisms of a slice keep the differential.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.RegularCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.RegularVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CarriedLabels
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CarriedTrajectories
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.MovedLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Orbits

/-!
# Automorphisms of a slice keep the differential

A group of automorphisms acts on the generators of a slice.  It keeps the degrees and the numbers of
trajectories with their signs.

## Main results

* `FurtherProofs.Orbifold.FloerSlice.Symmetry.differential_eq_of_carries`: **the differential**.
* `FurtherProofs.Orbifold.FloerSlice.Symmetry.degree_eq_of_carries`: the degrees.
-/

open scoped Manifold Quaternion
open Set MeasureTheory Module
open FurtherProofs.InstantonKnot (ImaginaryForm IsOperatorClass carried corner corner_carried
  endSigns_one formMap formMap_one_apply hull imaginaryPart isInvertible_carried pathForm
  pathVelocity subset_hull toForm toForm_imaginaryPart)
open FurtherProofs.PropertyP (comp_mem_approximable mem_approximable_comp)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

namespace SliceDatum

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} {u : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {c X Y : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {h : N.bundle.IsTurn N.bundle u c}
  {a : N.bundle.cylinder.imaginaryForms.jets ≃L[ℝ] N.bundle.cylinder.imaginaryForms.jets}
  {b : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume ≃L[ℝ]
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume}
  {z : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **The signs of all operators** with given limits are kept. -/
private theorem signs_carried (hN : N.term.IsRegular) {D : N.NormalSigns}
    {g : Label D.unitForm → Label D.unitForm} (hA : D.IsAction h a b g) (s t : Label D.unitForm)
    {p q : ℕ} {V : N.bundle.cylinder.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × (Fin q → ℝ)}
    (hV : corner V ∈ hull (N.lines 1 s.term t.term)) (i : V.IsInvertible) :
    D.signs (g t) (g s) (carried a b V) = D.signs t s V := by
  have h0 (s t : Label D.unitForm) : IsOperatorClass (N.lines 1 s.term t.term) :=
    (isGlueing_lines (one_mul 1) (Label.isInvertible_line hN) 0 s s t).second
  obtain ⟨m, n, V₀, h₀, i₀⟩ := (h0 s t).exists_isInvertible
  have h1 := hA.isMultiple (one_mul 1) s t V₀ h₀ i₀
  rw [endSigns_one, endSigns_one, one_mul] at h1
  have h2 {T : N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume} (hT : T ∈ hull (N.lines 1 s.term t.term)) :
      b.toContinuousLinearMap ∘L T ∘L a.symm.toContinuousLinearMap ∈
        hull (N.lines 1 (g s).term (g t).term) := by
    obtain ⟨T₀, hT₀, h3⟩ := hT
    refine ⟨_, hA.mem_lines hT₀, ?_⟩
    have h4 := comp_mem_approximable b.toContinuousLinearMap
      (mem_approximable_comp h3 a.symm.toContinuousLinearMap)
    rwa [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub] at h4
  have h3 := (D.areNormalSigns.orients (g s) (g t)).carried (a := a.symm) (b := b.symm)
    (h0 (g s) (g t)).hull
  exact (h3.eq_mul_sign (h2 (subset_hull _ h₀)) (h2 hV) i₀ i).trans ((congrArg (· * _) h1).trans
    ((D.areNormalSigns.orients s t).eq_mul_sign (subset_hull _ h₀) hV i₀ i).symm)

/-- **The velocities** of trajectories which correspond. -/
private theorem isVelocityOperator_carry (hE : finrank ℝ E = 3) (hu : h.Keeps N.term.toFun)
    (hab : N.IsCylinderAction u a b) (hz : N.term.IsTrajectory X Y z) {j V}
    (hV : N.IsVelocityOperator z j V) :
    N.IsVelocityOperator (fun t => h.carry (z t)) (a j) (carried a b V) := by
  have h0 := hz.isFlowLine.isConnectionPath
  have h1 : (fun p : ℝ × N.Slice => h.cylinder.variation (0, p.2)
      (imaginaryPart (pathForm (pathVelocity z) p))) = fun p =>
        imaginaryPart (pathForm (pathVelocity fun t => h.carry (z t)) p) := by
    have h2 (p : ℝ × N.Slice) : pathVelocity (fun t => h.carry (z t)) p.1 p.2 =
        formMap 1 ((u p.2).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (pathVelocity z p.1 p.2) :=
      (((formMap 1 _).hasFDerivAt.comp_hasDerivAt p.1 (MetricBundle.hasDerivAt_cylinder
        (h0.isSmooth.isDiffAt p)).differentiableAt.hasDerivAt).add_const _).deriv
    refine funext fun p => toForm.injective ?_
    rw [h.cylinder.toForm_variation, toForm_imaginaryPart (h0.velocity.isConnection_pathForm.2 p),
      toForm_imaginaryPart
        ((isTrajectory_carry hu hz).isFlowLine.isConnectionPath.velocity.isConnection_pathForm.2 p)]
    refine PiLp.ext fun i => (formMap_one_apply _ _ i).trans ?_
    exact Fin.cases (map_zero _) (fun i => (formMap_one_apply _ _ i).symm.trans
      (congrArg (fun v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => v i) (h2 p).symm)) i
  have h2 : carried a b V (a j, 0) = (b (V (j, 0)).1, (V (j, 0)).2) :=
    congrArg (fun x => (b (V (x, 0)).1, (V (x, 0)).2)) (a.symm_apply_apply j)
  refine ⟨h1 ▸ hab.isJet_apply h j _ hV.isJet, ?_, isInvertible_carried hV.isInvertible, ?_, ?_⟩
  · rw [corner_carried, hV.corner_eq, ← carry_pathForm]
    exact (hab.operator_carry hu (isField_pathForm hE hz)).symm
  · exact (congrArg Prod.fst h2).trans ((congrArg b hV.apply_eq_zero).trans (map_zero b))
  · exact hV.pos.trans_eq (congrFun (congrArg Prod.snd h2) 0).symm

/-- Gauge transforms correspond. -/
private theorem exists_carry_gaugeTransform (h : N.bundle.IsTurn N.bundle u c) {g : N.Slice → ℍ[ℝ]}
    (hg : g ∈ N.bundle.gaugeGroup) : ∃ g' ∈ N.bundle.gaugeGroup,
      ∀ A, h.carry (N.bundle.gaugeTransform g A) = N.bundle.gaugeTransform g' (h.carry A) :=
  ⟨fun x => (u x).symm (g x), ⟨MetricBundle.isSmooth_iff.2 fun x =>
    h.isBundleMap.isSmoothAt_comp (x := x) trivial (hg.1.isSmoothAt _), fun x => by simp [hg.2]⟩,
      fun A => funext fun x => (h.isBundleMap.gaugeTransform_eq (x := x) trivial (hg.1.isDiffAt _)
        (QuaternionBundle.ne_zero_of_mem_gaugeGroup hg _)).symm⟩

/-- The inverse automorphism carries the classes back. -/
private theorem Carries.symm {x y : N.CriticalClass} (hx : Carries h x y) :
    Carries h.symm y x := by
  obtain ⟨A, B, hA, hB, hAB⟩ := hx
  exact ⟨B, A, hB, hA, h.carry.injective (h.carry_symm_carry.trans hAB.symm)⟩

private theorem Carries.eq {x y y' : N.CriticalClass} (hy : Carries h x y) (hy' : Carries h x y') :
    y = y' := by
  obtain ⟨A, rfl⟩ := x.exists_rep
  obtain ⟨B, rfl, hB⟩ := hy.exists_eq rfl
  obtain ⟨B', rfl, hB'⟩ := hy'.exists_eq rfl
  exact congrArg _ (Subtype.ext (hB.symm.trans hB'))

/-- Paths of connections correspond. -/
private theorem isConnectionPath_carry (h : N.bundle.IsTurn N.bundle u c)
    (hz : N.bundle.IsConnectionPath z) : N.bundle.IsConnectionPath fun t => h.carry (z t) :=
  h.isBundleMap.isConnectionPath rfl hz

/-- **The orbits** of trajectories correspond. -/
private theorem IsOrbitMap.comp_carry {β : Type*}
    {e : (ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) → β} (he : N.IsOrbitMap e)
    (h : N.bundle.IsTurn N.bundle u c) : N.IsOrbitMap fun z => e fun t => h.carry (z t) := by
  intro z z' hz hz'
  refine (he _ _ (isConnectionPath_carry h hz) (isConnectionPath_carry h hz')).trans ⟨?_, ?_⟩
  · rintro ⟨g, hg, r, h1⟩
    obtain ⟨g', hg', h2⟩ := exists_carry_gaugeTransform h.symm hg
    refine ⟨g', hg', r, funext fun t => ?_⟩
    have h3 (A : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : h.symm.carry (h.carry A) = A :=
      h.carry.injective h.carry_symm_carry
    have h4 := congrArg h.symm.carry (congrFun h1 t)
    rwa [h2, h3, h3] at h4
  · rintro ⟨g, hg, r, rfl⟩
    obtain ⟨g', hg', h2⟩ := exists_carry_gaugeTransform h hg
    exact ⟨g', hg', r, funext fun t => h2 _⟩

end SliceDatum

namespace FloerSlice.Symmetry

open SliceDatum

variable {N : FloerSlice} (S : N.Symmetry) {u : N.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {c : N.Space → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : N.bundle.IsTurn N.bundle u c)
include S

omit S in
/-- **The numbers of trajectories** are determined by the slice. -/
theorem eq_of_isCount {n : N.Generator → N.Generator → ℤ} (hn : IsCount N.signs n)
    {s t : N.Generator} (hst : s ≠ t) : N.differential s t = n s t := by
  obtain ⟨T, -, hT⟩ := N.exists_isSmoothTerm_isClock t
  obtain ⟨ρ, h1, h2⟩ := ((N.isCount.outgoing hT.isIndicator).and
    (hn.outgoing hT.isIndicator)).exists
  have hρ : ρ ∈ Icc (ρ - 1) (ρ + 1) := ⟨by simp, by simp⟩
  simpa [hst] using (h1 ρ hρ _ (lt_add_one ρ) s t).2.symm.trans (h2 ρ hρ _ (lt_add_one ρ) s t).2

omit h in
/-- The signs along a trajectory are those of its limits. -/
theorem sign_eq {X Y : {B // N.datum.term.IsCritical B}}
    {z : ℝ → N.Space → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hz : N.datum.term.IsTrajectory X.1 Y.1 z)
    (hK : pathForm z ∈ N.datum.cylinder.withLimits (limits ⟦X⟧ ⟦Y⟧)) {p q : ℕ}
    {V : N.bundle.cylinder.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × (Fin q → ℝ)}
    (hV : corner V = N.datum.operator (pathForm z)) (i : V.IsInvertible) :
    corner V ∈ hull (N.datum.lines 1 (N.datum.term.limitTerm X.2.1)
      (N.datum.term.limitTerm Y.2.1)) ∧
        (N.signs (limits ⟦X⟧ ⟦Y⟧)).sign ⟨((), pathForm z), hK⟩ V =
          S.signs.signs (.inl Y) (.inl X) V := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  let x : ∀ j, {B // (Sum.elim (fun _ : Fin 1 => N.datum)
      (fun _ : Fin 1 => N.datum) j).term.IsCritical B}
    | .inl _ => X
    | .inr _ => Y
  have h1 := S.isGivenBy x
  have h2 : pathForm z ∈ N.datum.cylinder.near x := pathForm_mem_near hE hz
  have h3 : limits ⟦X⟧ ⟦Y⟧ = fun k => ⟦x k⟧ := funext fun k => by rcases k with k | k <;> rfl
  have h4 : ∀ (y) (hy : y = fun k => ⟦x k⟧) (hK : pathForm z ∈ N.datum.cylinder.withLimits y),
      (N.signs y).sign ⟨((), pathForm z), hK⟩ V = S.signs.signs (.inl Y) (.inl X) V := by
    rintro _ rfl hK
    exact h1.sign_eq (y := ⟨⟨((), pathForm z), mem_univ _, h2⟩, isField_pathForm hE hz⟩) hV i
  exact ⟨hV ▸ h1.mem ⟨⟨((), pathForm z), mem_univ _, h2⟩, isField_pathForm hE hz⟩, h4 _ h3 hK⟩

/-- **The signs of trajectories** are kept. -/
private theorem isVelocitySign_carry (hu : u ∈ S.group)
    {X Y X' Y' : {B // N.datum.term.IsCritical B}} (hX : h.carry X.1 = X'.1)
    (hY : h.carry Y.1 = Y'.1) {z : ℝ → N.Space → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hz : N.datum.term.IsTrajectory X.1 Y.1 z) {σ : ℤ}
    (hσ : IsVelocitySign (N.signs (limits ⟦X⟧ ⟦Y⟧)) z σ) :
    IsVelocitySign (N.signs (limits ⟦X'⟧ ⟦Y'⟧)) (fun t => h.carry (z t)) σ := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hs := S.isSymmetryGroup.isFreeSymmetry h hu
  obtain ⟨a, b, g, hg⟩ := hs.exists_isAction h N.isRegular (S.isKeptBy hu)
  intro r
  obtain ⟨j, V, hV, hK, rfl⟩ := hσ r
  have hr := hz.comp_add r
  have h1 := isTrajectory_carry hs.keeps hr
  have hV' := isVelocityOperator_carry hE hs.keeps hg.toIsCylinderAction hr hV
  rw [hX, hY] at h1
  refine ⟨a j, carried a b V, hV', pathForm_mem_withLimits hE h1, ?_⟩
  have h2 := sign_eq S hr hK hV.corner_eq hV.isInvertible
  have h3 := sign_eq S h1 (pathForm_mem_withLimits hE h1) hV'.corner_eq hV'.isInvertible
  refine h3.2.trans (Eq.trans ?_ h2.2.symm)
  have h4 := signs_carried N.isRegular hg (.inl X) (.inl Y) h2.1 hV.isInvertible
  have h5 {X X' : {B // N.datum.term.IsCritical B}} (hX : h.carry X.1 = X'.1) :
      g (.inl X) = .inl X' := by
    obtain ⟨hB, h5⟩ := hg.apply_inl X
    exact h5.trans (congrArg Sum.inl (Subtype.ext hX))
  rwa [h5 hX, h5 hY] at h4

/-- **The trajectories** correspond. -/
private theorem image_isolatedTrajectories (hu : u ∈ S.group) {x x' y y' : N.Generator}
    (hx : Carries (N := N.datum) h x x') (hy : Carries (N := N.datum) h y y') :
    (fun z t => h.carry (z t)) '' N.datum.isolatedTrajectories x y =
      N.datum.isolatedTrajectories x' y' := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hs := S.isSymmetryGroup.isFreeSymmetry h hu
  have key {u c} (h : N.bundle.IsTurn N.bundle u c) (hu : h.Keeps N.datum.term.toFun)
      {x x' y y' : N.Generator} (hx : Carries (N := N.datum) h x x')
      (hy : Carries (N := N.datum) h y y') {z} (hz : z ∈ N.datum.isolatedTrajectories x y) :
      (fun t => h.carry (z t)) ∈ N.datum.isolatedTrajectories x' y' := by
    obtain ⟨h1, X, Y, hX, hY, hz⟩ := hz
    obtain ⟨X', hX', h2⟩ := hx.exists_eq hX
    obtain ⟨Y', hY', h3⟩ := hy.exists_eq hY
    have h4 := isTrajectory_carry hu hz
    rw [h2, h3] at h4
    exact ⟨(index_operator_carry hu hE N.isRegular hz).trans h1, X', Y', hX', hY', h4⟩
  refine Subset.antisymm (image_subset_iff.2 fun z hz => key h hs.keeps hx hy hz) fun z hz => ?_
  have h1 := S.isSymmetryGroup.isFreeSymmetry h.symm (inv_mem hu)
  exact ⟨fun t => h.symm.carry (z t), key h.symm h1.keeps hx.symm hy.symm hz,
    funext fun t => h.carry_symm_carry⟩

/-- **The differential is kept** by the automorphisms in the group. -/
theorem differential_eq_of_carries (hu : u ∈ S.group) {x x' y y' : N.Generator}
    (hx : Carries (N := N.datum) h x x') (hy : Carries (N := N.datum) h y y') :
    N.differential x y = N.differential x' y' := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hN := N.isRegularUpTo.mono (d' := 1) (by norm_num)
  have hc (t : N.Generator) : ∃ T, N.datum.IsClock T t :=
    (N.exists_isSmoothTerm_isClock t).imp fun _ h => h.2
  have he := isOrbitMap N.datum
  obtain ⟨ε, -, h1, h2⟩ := he.exists_isCount hE hN hc N.hasParity_cylinder N.isCoherent.isInvariant
  obtain ⟨ε', -, h3, h4⟩ := (he.comp_carry h).exists_isCount hE hN hc N.hasParity_cylinder
    N.isCoherent.isInvariant
  have h5 := image_isolatedTrajectories S h hu hx hy
  by_cases hxy : x = y
  · subst hxy
    rw [hx.eq hy, N.differential_self, N.differential_self]
  have hxy' : x' ≠ y' := fun h0 => hxy (hx.symm.eq (h0 ▸ hy.symm))
  rw [eq_of_isCount h4 hxy, eq_of_isCount h2 hxy', ← h5, ← image_comp]
  refine finsum_mem_congr rfl ?_
  rintro _ ⟨z, hz, rfl⟩
  have h6 := h5.subset ⟨z, hz, rfl⟩
  obtain ⟨X, Y, rfl, rfl, hz'⟩ := hz.2
  obtain ⟨X', hX', h7⟩ := hx.exists_eq rfl
  obtain ⟨Y', hY', h8⟩ := hy.exists_eq rfl
  subst hX' hY'
  obtain ⟨σ, hσ⟩ := exists_isVelocitySign_of_mem hE hN ⟨hz.1, Y, rfl, hz'⟩ N.signs
  exact (h3 _ _ z hz σ hσ).trans (h1 _ _ _ h6 σ (isVelocitySign_carry S h hu h7 h8 hz' hσ)).symm

/-- The degrees are kept. -/
theorem degree_eq_of_carries (hu : u ∈ S.group) {x x' : N.Generator}
    (hx : SliceDatum.Carries (N := N.datum) h x x') : N.degree x = N.degree x' := by
  obtain ⟨A, B, rfl, rfl, h1⟩ := hx
  obtain ⟨a, b, g, hg⟩ := (S.isSymmetryGroup.isFreeSymmetry h hu).exists_isAction h
    N.isRegular (S.isKeptBy hu)
  obtain ⟨hB, h2⟩ := hg.apply_inl A
  have h3 := hg.degree_eq (.inl A)
  rw [h2, S.degree_inl, S.degree_inl] at h3
  exact h3.symm.trans (congrArg (fun B => N.degree ⟦B⟧) (Subtype.ext h1))

end FloerSlice.Symmetry

end FurtherProofs.Orbifold
