/-
The numbers of constant solutions on cylinders over orbifolds, modulo automorphisms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CylinderModel
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ConstantFormSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ReindexedForms
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.RoughTwoForms
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.FormFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.InnerLines
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.KeptSigns

/-!
# The equation which is the same at all times

On the cylinder over a slice of Floer's theory the equation may be the one of the slice at all
times.  It commutes with the automorphisms, and its isolated solutions are the critical connections.
For the two-form which does not depend on the time all of them have the sign one.  So the numbers of
solutions modulo automorphisms are the unit matrix.

## Main result

* `FurtherProofs.Orbifold.FloerSlice.Symmetry.exists_isFormFamily`
-/

open scoped Manifold Quaternion
open Set Function Manifold MeasureTheory
open FurtherProofs.InstantonKnot (formMap_one_apply headForm pathForm timeSlice)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open Bordism QuaternionBundle QuaternionBundle.Ends

variable {N : FloerSlice}

variable (N) in
/-- The ends of the cylinder. -/
private abbrev lineEnds :
    N.bundle.cylinder.Ends (slice (fun _ : Unit => N) fun _ : Unit => N) (endSign Unit Unit) :=
  ofCobordism N.datum.cylinder

variable (S : N.Symmetry)

/-- The groups at both ends. -/
private abbrev lineGroups : ∀ e : Unit ⊕ Unit,
    Subgroup ((slice (fun _ : Unit => N) (fun _ : Unit => N) e).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) :=
  groups (fun _ => S) fun _ => S

variable {S}

/-- The automorphisms do not depend on the time, up to gauge transformations. -/
private theorem exists_eq_conj_static {U : ℝ × N.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hU : U ∈ (lineEnds N).symmetries (lineGroups S)) :
    ∃ g ∈ N.bundle.cylinder.gaugeGroup, ∃ u ∈ S.group, ∀ p q,
      U p q = g p * u p.2 q * (g p)⁻¹ := by
  obtain ⟨hU, R, hR⟩ := hU
  obtain ⟨g, hg, h1⟩ := exists_eq_conj_zero hU
  refine ⟨g, hg, fun y => U (0, y), ?_, fun p q => h1 p.1 p.2 q⟩
  have h2 : (fun y => U (|R| + 1 + 1, y)) * (fun y => U (0, y))⁻¹ ∈ N.bundle.innerAutomorphisms :=
    slice_mul_inv_mem_innerAutomorphisms
      (MetricBundle.AgreesAlong.refl N.bundle.cylinder.toMetricBundle) hU isOpen_univ
      ordConnected_univ (subset_univ _) (mem_univ (|R| + 1 + 1)) (mem_univ 0)
  have h3 : (fun y => U (|R| + 1 + 1, y)) ∈ S.group := hR (.inr ()) (|R| + 1)
    (((le_abs_self R).trans_lt (lt_add_one _)).trans_eq (one_mul _).symm)
  have h4 := mul_mem (inv_mem (S.isSymmetryGroup.innerAutomorphisms_le h2)) h3
  rwa [mul_inv_rev, inv_inv, inv_mul_cancel_right] at h4

private theorem mem_symmetries_of_mem {u : N.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hu : u ∈ S.group) :
    (fun p => u p.2) ∈ (lineEnds N).symmetries (lineGroups S) := by
  obtain ⟨c, hc⟩ := N.bundle.exists_isTurn (S.isSymmetryGroup.le_automorphisms hu)
  exact ⟨⟨_, hc.cylinder.isBundleMap⟩, 0, Sum.rec (fun _ _ _ => hu) fun _ _ _ => hu⟩

/-- The equation which is the same at all times commutes with the automorphisms. -/
private theorem mem_commutingData (G : N.frame.cylinder.Stretch) :
    (G, (N.datum.family Unit).term ()) ∈
      N.bundle.cylinder.commutingData ((lineEnds N).symmetries (lineGroups S)) := by
  intro U hU b h
  obtain ⟨g, hg, u, hu, h1⟩ := exists_eq_conj_static hU
  obtain ⟨c, hc⟩ := N.bundle.exists_isTurn (S.isSymmetryGroup.le_automorphisms hu)
  let s : N.datum.Symmetries Unit := ⟨fun _ => u, fun _ => c, fun _ => hc,
    fun _ => S.isSymmetryGroup.isFreeSymmetry hc hu⟩
  exact h.keeps_of_conj hc.cylinder hg h1 (fun _ hA => Family.term_gaugeTransform hA hg)
    (s.keeps_family ())

/-- The limits at both ends. -/
private theorem withLimits_eq (x : ∀ e, (slice (fun _ : Unit => N) (fun _ => N) e).CriticalClass) :
    (lineEnds N).withLimits x =
      N.datum.cylinder.withLimits (SliceDatum.limits (x (.inl ())) (x (.inr ()))) :=
  (isReindexed_ofCobordism (K := N) (K' := N) N.datum.cylinder).withLimits_eq fun k => by
    rcases k with k | k <;> rfl

/-- **Solutions with given orbits** are constant. -/
private theorem exists_constant {A : ℝ × N.Space → FormSpace} {s t : Unit → S.Orbit}
    (h : ((N.datum.family Unit).problem fun _ _ => ()).IsSolution ((), A))
    (hr : ((N.datum.family Unit).problem fun _ _ => ()).IsRegular ((), A))
    (hA : A ∈ (lineEnds N).withOrbits (lineGroups S) (orbits s t)) :
    ∃ b : {b // N.datum.term.IsCritical b}, SliceDatum.orbit S.group ⟦b⟧ = s () ∧
      SliceDatum.orbit S.group ⟦b⟧ = t () ∧
        N.bundle.cylinder.IsGaugeEquivalent A (pathForm fun _ => b.1) := by
  obtain ⟨x, hx, hA⟩ := hA
  rw [withLimits_eq] at hA
  obtain ⟨b, hb, h1⟩ := SliceDatum.exists_constant h hA hr
  exact ⟨b, congrArg (SliceDatum.orbit S.group) (congrFun hb (.inl 0)).symm |>.trans (hx (.inl ())),
    congrArg (SliceDatum.orbit S.group) (congrFun hb (.inr 0)).symm |>.trans (hx (.inr ())), h1⟩

/-- Constant solutions in one orbit correspond. -/
private theorem isGaugeEquivalent_coarsen {b b' : {b // N.datum.term.IsCritical b}}
    (h : SliceDatum.orbit S.group ⟦b⟧ = SliceDatum.orbit S.group ⟦b'⟧) :
    (N.bundle.cylinder.theory.coarsen
      (N.bundle.cylinder.AreSymmetric ((lineEnds N).symmetries (lineGroups S)))).IsGaugeEquivalent
        (pathForm fun _ => b.1) (pathForm fun _ => b'.1) := by
  obtain ⟨p, ⟨u, hu, c, h, hp⟩, h1⟩ := S.isSymmetryGroup.orbit_eq_iff.1 h
  obtain ⟨B, hB, h2⟩ := (hp ⟦b⟧).exists_eq rfl
  have h3 : h.cylinder.carry (pathForm fun _ => b.1) = pathForm fun _ => h.carry b.1 :=
    funext fun p => PiLp.ext fun i => by
      rw [h.cylinder.carry_apply, PiLp.add_apply, formMap_one_apply]
      refine Fin.cases ?_ (fun i => ?_) i
      · show (u p.2).symm 0 + 0 = (0 : ℍ[ℝ])
        simp
      · exact congrArg (· + c p.2 i) (formMap_one_apply (u p.2).symm (b.1 p.2) i).symm
  exact .trans _ _ _ (.rel _ _ (.inr ⟨_, mem_symmetries_of_mem hu, _, h.cylinder, h3.trans
    (congrArg (fun b => pathForm fun _ => b) h2)⟩)) (.rel _ _ (.inl
      (SliceDatum.isGaugeEquivalent_constant (Quotient.exact (hB.trans h1)))))

variable (S) in
private theorem isSymmetryGroup (e : Unit ⊕ Unit) :
    (slice (fun _ : Unit => N) (fun _ => N) e).IsSymmetryGroup (lineGroups S e) :=
  Sum.rec (fun _ => S.isSymmetryGroup) (fun _ => S.isSymmetryGroup) e

/-- **The numbers of constant solutions** modulo automorphisms. -/
private theorem orbitNumber_eq {σ : Unit × (ℝ × N.Space → FormSpace) → ℤ}
    (hσ : ∀ A B, ((N.datum.family Unit).problem fun _ _ => ()).IsSolution ((), A) →
      ((N.datum.family Unit).problem fun _ _ => ()).IsRegular ((), A) →
      (∃ x, A ∈ (lineEnds N).withLimits x) →
      N.bundle.cylinder.AreSymmetric ((lineEnds N).symmetries (lineGroups S)) A B →
        σ ((), A) = σ ((), B))
    (h1 : ∀ b : {b // N.datum.term.IsCritical b}, σ ((), pathForm fun _ => b.1) = 1)
    (s t : Unit → S.Orbit) :
    N.bundle.cylinder.orbitNumber ((lineEnds N).symmetries (lineGroups S))
      ((N.datum.family Unit).problem fun _ _ => ())
      {z | z.2 ∈ (lineEnds N).withOrbits (lineGroups S) (orbits s t)} σ =
        if s = t then 1 else 0 := by
  have h0 := innerAutomorphisms_le_symmetries (W := lineEnds N)
    fun e => (isSymmetryGroup S e).innerAutomorphisms_le
  split_ifs with h
  · subst h
    obtain ⟨b, hb⟩ : ∃ b : {b // N.datum.term.IsCritical b},
        SliceDatum.orbit S.group ⟦b⟧ = s () := by
      obtain ⟨x, hx⟩ := Quot.exists_rep (s ())
      obtain ⟨b, rfl⟩ := x.exists_rep
      exact ⟨b, hx⟩
    refine (Problem.count_eq_sum _ (R := {((), pathForm fun _ => b.1)}) ?_ ?_ ?_).trans
      ((Finset.sum_singleton _ _).trans (h1 b))
    · rw [Problem.solutions_coarsen]
      rintro ⟨⟨⟩, A⟩ hA ⟨⟨⟩, B⟩ hB - h hr
      obtain ⟨U, hU, c, h, h2⟩ :=
        (isGaugeEquivalent_coarsen_iff h0 hA.1.isField hB.1.isField).1 h
      have hI : h.IsImage ((N.datum.family Unit).problem fun _ _ => ())
          ((N.datum.family Unit).problem fun _ _ => ()) :=
        ⟨fun _ _ => rfl, fun _ A x hA => mem_commutingData (S := S) 1 U hU c h _ hA x,
          fun _ _ => rfl⟩
      refine ⟨?_, hσ A B hA.1 hr (hA.2.imp fun _ h => h.2) ⟨U, hU, c, h, h2⟩⟩
      obtain rfl : h.carry A = B := h2
      exact (hI.transfer.isomorphism.isRegular_iff hA.1).2 hr
    · rw [Problem.solutions_coarsen]
      intro z hz
      obtain rfl := Finset.mem_singleton.1 hz
      refine ⟨⟨SliceDatum.isSolution_constant b.2 (), fun e =>
        Sum.rec (fun _ => ⟦b⟧) (fun _ => ⟦b⟧) e, Sum.rec (fun _ => hb) fun _ => hb, ?_⟩,
          SliceDatum.isRegular_constant b.2 (fun v => N.isRegular b.1 b.2 v) ()⟩
      rw [withLimits_eq]
      exact SliceDatum.constant_mem_withLimits b
    · rw [Problem.solutions_coarsen]
      rintro ⟨⟨⟩, A⟩ hA hr
      refine ⟨_, ⟨Finset.mem_singleton_self _, rfl, ?_⟩, fun r hr => Finset.mem_singleton.1 hr.1⟩
      obtain ⟨b', hb', -, h⟩ := exists_constant hA.1 hr hA.2
      exact .trans _ _ _ (isGaugeEquivalent_coarsen (hb.trans hb'.symm)) (.rel _ _ (.inl h.symm))
  · refine (finsum_congr fun c => if_neg fun hr => h ?_).trans finsum_zero
    have h2 := (Problem.solutions_coarsen _).subset c.out.2
    obtain ⟨b, hb, hb', -⟩ := exists_constant h2.1 hr h2.2
    exact funext fun _ => hb.symm.trans hb'

open FurtherProofs.Orbifold.LongNeck (bothSigns)

/-- Signs over the cylinder which belong to the static two-form. -/
private theorem exists_signs (S : N.Symmetry) (r : Fin 1 ⊕ Fin 1 → ℕ) : ∃ o : N.datum.Signs,
    N.datum.cylinder.IsCoherent r (fun | .inl _ => N.degree | .inr _ => N.degree)
      (fun | .inl _ => N.signs | .inr _ => N.signs) (N.datum.family Unit) o ∧
    N.datum.cylinder.IsOrientedBy (bothSigns (fun _ => S.signs) fun _ => S.signs) r
      S.signs.unitForm.twoForm o ∧
    ∀ b : {b // N.datum.term.IsCritical b}, (o (SliceDatum.limits ⟦b⟧ ⟦b⟧)).sgn
      ((), pathForm fun _ => b.1) (((N.datum.family Unit).problem fun _ _ => ()).linearization
        ((), pathForm fun _ => b.1)) = 1 := by
  have hw : N.datum.cylinder.IsAtEnds
      (fun k => (bothSigns (fun _ : Fin 1 => S.signs) (fun _ : Fin 1 => S.signs) k).unitForm)
        S.signs.unitForm.twoForm :=
    ⟨0, Sum.rec (fun _ _ _ => rfl) fun _ _ _ => rfl⟩
  have h0 : Injective (Sum.elim (fun _ => -1) fun _ => 1 : Fin 1 ⊕ Fin 1 → ℝ) := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (Subsingleton.elim i j)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact congrArg Sum.inr (Subsingleton.elim i j)
  obtain ⟨o, ho, ho'⟩ := hw.exists_isOrientedBy (r := r)
    (Sum.rec (fun _ => N.isRegular) fun _ => N.isRegular) (fun _ _ h _ => h0 h)
    (N.datum.isCylindrical_family Unit) (d := fun | .inl _ => N.degree | .inr _ => N.degree)
    (Sum.rec (fun _ => S.degree_inl) fun _ => S.degree_inl)
    (o₀ := fun | .inl _ => N.signs | .inr _ => N.signs)
    (Sum.rec (fun _ => S.isGivenBy) fun _ => S.isGivenBy)
  exact ⟨o, ho, ho', fun b =>
    SliceDatum.NormalSigns.sgn_constant b N.isRegular N.isCoherent S.isGivenBy ho'⟩

/-- The ends of the cylinder move in time. -/
private theorem endAt_eq (k : Unit ⊕ Unit) :
    (∀ p, (((lineEnds N).endAt k).map p).1 = p.1 + endSign Unit Unit k) ∧
      ∀ x, 0 < endSign Unit Unit k * (x.1 - endSign Unit Unit k) →
        x ∈ ((lineEnds N).endAt k).map.target := by
  rcases k with k | k
  · exact ⟨fun _ => rfl, fun _ hx => ⟨mem_univ _, hx⟩⟩
  · exact ⟨fun _ => rfl, fun _ hx => ⟨mem_univ _, hx⟩⟩

/-- Signs and numbers of solutions for the equation which is the same at all times. -/
private theorem exists_count [mM : MeasurableSpace (ℝ × N.datum.Slice)]
    [hM : BorelSpace (ℝ × N.datum.Slice)] (S : N.Symmetry) (r r' : Unit → ℕ)
    {w : N.bundle.cylinder.TwoForm} (hw : w.toFun = fun p => S.signs.unitForm.toFun p.2) :
    ∃ (P : Family N.bundle.cylinder Unit) (o : ∀ x, P.Signs ((lineEnds N).withLimits x)),
      P.metric () = 1 ∧ P.IsRegularOver (lineEnds N) (fun _ _ => ()) univ 0 ∧
      (∃ R, (1, P.term ()) ∈ (lineEnds N).continuationData R) ∧
      (1, P.term ()) ∈ N.bundle.cylinder.commutingData ((lineEnds N).symmetries (lineGroups S)) ∧
      IsCoherent r r' P o ∧
      (lineEnds N).IsOrientedBy (normalSigns (fun _ => S) fun _ => S) (Sum.elim r r') w o ∧
      ∀ σ : Unit × (ℝ × N.Space → FormSpace) → ℤ, (∀ x A, A ∈ (lineEnds N).withLimits x →
        σ ((), A) = (o x).sgn ((), A) ((P.problem fun _ _ => ()).linearization ((), A))) →
        ∀ s t : Unit → S.Orbit, N.bundle.cylinder.orbitNumber
          ((lineEnds N).symmetries (lineGroups S)) (P.problem fun _ _ => ())
            {z | z.2 ∈ (lineEnds N).withOrbits (lineGroups S) (orbits s t)} σ =
              if s = t then 1 else 0 := by
  have hW := isReindexed_ofCobordism (K := N) (K' := N) N.datum.cylinder
  obtain rfl : mM = Prod.instMeasurableSpace := hM.measurable_eq.trans BorelSpace.measurable_eq.symm
  obtain rfl : w = S.signs.unitForm.twoForm := QuaternionBundle.TwoForm.ext_toFun hw
  obtain ⟨o, ho, ho', h1⟩ := exists_signs S (Sum.elim (fun _ => r ()) fun _ => r' ())
  have hO : (lineEnds N).IsOrientedBy (normalSigns (fun _ => S) fun _ => S) (Sum.elim r r')
      S.signs.unitForm.twoForm (hW.signs o) :=
    hW.isOrientedBy (Sum.rec (fun _ => .rfl) fun _ => .rfl)
      (Sum.rec (fun _ => rfl) fun _ => rfl) ho'
  have hC : IsCoherent r r' (N.datum.family Unit) (hW.signs o) :=
    hW.isCoherent (Sum.rec (fun _ => rfl) fun _ => rfl) (Sum.rec (fun _ => .rfl) fun _ => .rfl)
      (Sum.rec (fun _ => .rfl) fun _ => .rfl) ho
  have hP := hW.isCylindrical (N.datum.isCylindrical_family Unit)
  refine ⟨N.datum.family Unit, hW.signs o, rfl, hP.isRegularOver fun x => ?_,
    ⟨1, QuaternionBundle.Ends.mem_continuationData_of_dependsOn (.inr ()) endAt_eq le_rfl one_pos
        (fun _ _ => rfl) fun A B x _ _ hAB => ?_⟩, mem_commutingData 1, hC, hO,
    fun σ hσ s t => orbitNumber_eq (fun A B hA hr hAx hAB => ?_) (fun b => ?_) s t⟩
  · rw [hW.withLimits_eq (hW.heq_limits x)]
    exact fun z hz L hL hF hk => N.isRegularUpTo.isRegularTo _ z hz L hL hF (hk.trans (by norm_num))
  · have h1 (A : ℝ × N.datum.Slice → FormSpace) : (N.datum.family Unit).term () A x =
        headForm 3 ℍ[ℝ] (N.datum.term.toFun (timeSlice A x.1) x.2) :=
      (congrFun (congrFun (N.datum.perturbation.family_term ()) A) x).trans (one_smul ℝ _)
    have h2 : timeSlice A x.1 = timeSlice B x.1 := funext fun y => by
      rw [timeSlice, timeSlice, hAB (x.1, y) rfl]
    exact (h1 A).trans ((congrArg (fun b => headForm 3 ℍ[ℝ] (N.datum.term.toFun b x.2)) h2).trans
      (h1 B).symm)
  · obtain ⟨x, hx⟩ := hAx
    have hG := isSymmetryGroup S
    obtain ⟨y, hy⟩ : ∃ y, B ∈ (lineEnds N).withLimits y := by
      obtain ⟨U, hU, b, h, rfl⟩ := hAB
      obtain ⟨p, -, hp⟩ := QuaternionBundle.Ends.exists_permutations
        (fun e => (hG e).isUniformGroup) hU
      exact ⟨_, hp b h x A hx⟩
    rw [hσ x A hx, hσ y B hy]
    exact hO.sgn_eq_of_areSymmetric hC.isInvariant hP ⟨(), rfl⟩ (fun _ => mem_commutingData 1)
      (Sum.rec (fun _ => N.isRegular) fun _ => N.isRegular) hG
      (Sum.rec (fun _ _ => S.isKeptBy) fun _ _ => S.isKeptBy) hA hr hx hy hAB
  · have h2 := hW.limits_eq (x := SliceDatum.limits ⟦b⟧ ⟦b⟧) (x' := limits (fun _ => ⟦b⟧)
      fun _ => ⟦b⟧) (Sum.rec (fun _ => .rfl) fun _ => .rfl)
    have h3 : (pathForm fun _ => b.1) ∈ (lineEnds N).withLimits
        (limits (fun _ => ⟦b⟧) fun _ => ⟦b⟧) := by
      rw [withLimits_eq]
      exact SliceDatum.constant_mem_withLimits b
    refine (hσ _ _ h3).trans ((Problem.Signs.sgn_mono _ _ (by exact h3) _).trans ?_)
    rw [h2]
    exact h1 b

/-- **The equation which is the same at all times** on a cylinder: the numbers of solutions modulo
automorphisms are the unit matrix. -/
theorem FloerSlice.Symmetry.exists_isFormFamily (S : N.Symmetry) (r r' : Unit → ℕ)
    {hN : HasIndexStep (SliceType.indexStep FloerSlice) (𝓡 3) N.datum.Slice}
    {w : (SliceType.lineModel N hN).bundle.TwoForm}
    (hw : w.toFun = fun p => S.signs.unitForm.toFun p.2) :
    let m := SliceType.lineModel N hN
    ∃ (P : Family m.bundle Unit) (o : ∀ x, P.Signs (m.ends.withLimits x)),
      m.IsFormFamily (fun _ => S) (fun _ => S) r r' w P o univ ∧ P.metric () = 1 ∧
      (∃ R, (P.metric (), P.term ()) ∈ m.ends.continuationData R) ∧
      (fun s t => QuaternionBundle.orbitNumber
        (m.ends.symmetries (groups (fun _ => S) fun _ => S)) (P.problem fun _ _ => ())
          {z | z.2 ∈ m.ends.withOrbits (groups (fun _ => S) fun _ => S) (orbits s t)}
            (solutionSign o)) = fun s t => if s = t then 1 else 0 := by
  intro m
  have hM : @BorelSpace (ℝ × N.datum.Slice) _ (borel _) := @BorelSpace.mk _ _ (borel _) rfl
  obtain ⟨P, o, h1, h2, h3, h4, h5, h6, h7⟩ := @exists_count N (borel _) hM S r r' w hw
  exact ⟨P, o, ⟨h2, fun _ => h1.symm ▸ h4, h5, h6⟩, h1, h1.symm ▸ h3,
    funext₂ fun s t => h7 (solutionSign (m := m) o) (fun x A hA => solutionSign_eq (m := m) hA) s t⟩

end FurtherProofs.Orbifold
