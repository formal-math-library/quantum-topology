import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Lambda.Glued
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Lambda.Value
import Mathlib.Data.Num.Lemmas

/-!
# The band over a loop of the exterior

The whole orbits over a loop of the exterior of a trace make a band from `M` to `N`.  A field
along it which is read from `M` nowhere parallel to the homotopy of glued data makes with `T` a
section by independent pairs.  When the loop bounds a disc in `N`, the value of a primitive by
pairs on the section at `M` is given by the primitive of `N`, the cocycle on the band and the
turns at the top against a lift over the disc.

## Main definitions

* `FloerTheory.NegativeDefinite.SpinC.TraceModel.band D hacross l hl`: the band.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel.lowerSection`: `T` with a
  field read from `M`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel.loopValue_band_eq`: the
  value at `M`. -/

open Module Set Function Metric AlgebraicTopology FloerAnalysis FloerAnalysis.SpinClass EulerVect
  PoleDegree Bundle

open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel

open _root_.FloerTheory.NegativeDefinite _root_.FloerTheory.NegativeDefinite.SpinC
  _root_.FloerTheory.NegativeDefinite.SpinC.TraceModel

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {g : Metric4 X}
  {M N : Type} [TopologicalSpace M] [TopologicalSpace N] (D : TraceModel X M N)

/-- **The band of whole orbits over a loop.** -/
def band (l : C(Circle, M)) (hl : ∀ z, l z ∉ D.core) : C(unitInterval × Circle, X) :=
  ⟨fun q => D.lower.point ((q.1 : ℝ) * D.length (l q.2)) (l q.2), by
    refine D.lower.continuousOn_point.comp_continuous
      (f := fun q : unitInterval × Circle => ((q.1 : ℝ) * D.length (l q.2), l q.2)) ?_ fun q => ?_
    · exact ((continuous_subtype_val.comp continuous_fst).mul
        (D.continuousOn_length.comp_continuous (l.continuous.comp continuous_snd)
          fun q => hl q.2)).prodMk (l.continuous.comp continuous_snd)
    · have hL := D.length_pos _ (hl q.2)
      obtain ⟨h1, h2, h3⟩ := D.point_length _ (hl q.2) (D.length (l q.2)) ⟨hL.le, le_rfl⟩
      exact ⟨_, h1, h2, by rw [h3]; exact ⟨mul_nonneg q.1.2.1 hL.le,
        mul_le_of_le_one_left hL.le q.1.2.2⟩⟩⟩

variable {D} {l : C(Circle, M)} {hl : ∀ z, l z ∉ D.core}

/-- The points of the band. -/
theorem band_spec (q : unitInterval × Circle) :
    (D.band l hl q ∈ D.lower.domain ∧ D.band l hl q ∈ D.upper.domain) ∧
      D.lower.base (D.band l hl q) = l q.2 ∧
      D.phase (D.band l hl q) = max 0 (min 1 (3 * (q.1 : ℝ) - 1)) := by
  have hL := D.length_pos _ (hl q.2)
  obtain ⟨h1, h2, h3⟩ := D.point_length _ (hl q.2) ((q.1 : ℝ) * D.length (l q.2))
    ⟨mul_nonneg q.1.2.1 hL.le, mul_le_of_le_one_left hL.le q.1.2.2⟩
  have h2' : D.lower.base (D.band l hl q) = l q.2 := h2
  refine ⟨⟨h1, (D.mem_upper_iff _ h1).2 (h2'.symm ▸ hl q.2)⟩, h2', ?_⟩
  show max 0 (min 1 (3 * D.lower.time (D.lower.point _ _) /
    D.length (D.lower.base (D.lower.point _ _)) - 1)) = _
  rw [h3, h2]
  congr 2
  field_simp

variable [T1Space M] {P : Finset (ℝ × M)} {F : D.JoinData (P : Set (ℝ × M))}
  {hP : ∀ q ∈ P, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q)}

/-- A band over feet without singular points misses them. -/
theorem band_notMem (F : D.JoinData (P : Set (ℝ × M)))
    (hP : ∀ q ∈ P, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q))
    (hlP : ∀ z σ, (σ, l z) ∉ P) (q : unitInterval × Circle) :
    D.band l hl q ∉ (gluedFields F hP).points := by
  intro h
  simp only [gluedFields, Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at h
  rcases h with h | ⟨p, ⟨hp, hpc⟩, h⟩
  · exact D.centre_notMem.1 (h ▸ (band_spec q).1.1)
  · obtain ⟨hdom, hbase, -⟩ := D.phase_phasePoint (Ioo_subset_Icc_self (F.mem_Ioo p hp)) hpc
    rw [h, (band_spec q).2.1] at hbase
    exact hlP q.2 p.1 (hbase ▸ hp)

omit [T1Space M] in
/-- A point seen from `M` is not the centre. -/
theorem ne_centre {x : X} (hx : x ∈ D.lower.domain) : x ≠ D.centre := fun h =>
  D.centre_notMem.1 (h ▸ hx)

variable (D) in
/-- The section of `T` and a field read from `M`, along a map to the points seen from `M`. -/
def lowerSection (S : AlmostComplexPair oX) {A : Type} [TopologicalSpace A] (p : C(A, X))
    (hdom : ∀ a, p a ∈ D.lower.domain) (hp : ∀ a, p a ∉ S.punctures) (u : C(A, ℝ × ℂ)) :
    C(A, S.Pairs) :=
  pairSection S (p := p) (u := fun a => D.T (p a)) (w := fun a => D.lower.push (p a) (u a))
    (D.continuousOn_T.comp_continuous p.continuous fun a => ne_centre (hdom a))
    (D.lower.continuousOn_push.comp_continuous (f := fun a => (p a, u a))
      (p.continuous.prodMk u.continuous) fun a => ⟨hdom a, mem_univ _⟩) hp

/-- **The value at `M` of a section along the band.**  The loop bounds a disc in `N` with a lift
`s` of the upper map; the field `Y` is nowhere parallel to the homotopy, and `m` counts the turns
of its image by the change of frame against `s`. -/
theorem loopValue_band_eq {ψ : singularCochain X ℚ 2}
    {η : singularCochain (pairOfFields oX g (gluedFields F hP)).Pairs ℚ 1}
    (h : IsPairPrimitive (pairOfFields oX g (gluedFields F hP)) ψ η)
    (hup : D.upper.IsPositive oX) (hlP : ∀ z σ, (σ, l z) ∉ P)
    {Y : C(unitInterval × Circle, ℝ × ℂ)}
    (hY : ∀ q (r : ℝ), Y q ≠ r • F.joining (D.phase (D.band l hl q)) (l q.2))
    {jN : C(N, X)} {ξ : singularCochain N ℚ 1}
    (hξ : singularCoboundary ℚ N ℚ 1 ξ = singularCochainMap ℚ ℚ 2 jN ψ)
    {d : C(closedBall (0 : ℂ) 1, N)}
    (hdN : ∀ a, jN (d a) ∈ D.upper.domain ∧ D.upper.time (jN (d a)) = 0 ∧
      D.upper.base (jN (d a)) = d a)
    (htop : ∀ z, jN (d (discRim z)) = D.band l hl (1, z))
    (hout : ∀ a, jN (d a) ∉ (gluedFields F hP).points)
    {s : closedBall (0 : ℂ) 1 → ℂ × ℂ} (hs : Continuous s)
    (hsn : ∀ a, IsSpinor (F.upperMap (d a)) (s a) ∧ s a ≠ 0) {m : ℤ}
    (hm : Winds (fun θ => normal (s (discRim (Circle.exp θ)))
      (D.transfer (l (Circle.exp θ)) (Y (1, Circle.exp θ)))) m)
    {C : singularChain (unitInterval × Circle) 2}
    (hC : singularChainBoundary _ 2 C =
      Finsupp.single (SingularSimplex.ofPath
        (loopPath ⟨fun z => ((1 : unitInterval), z), by fun_prop⟩)) 1 -
      Finsupp.single (SingularSimplex.ofPath
        (loopPath ⟨fun z => ((0 : unitInterval), z), by fun_prop⟩)) 1)
    (z₀ : ℚ) :
    loopValue η ((D.lowerSection (pairOfFields oX g (gluedFields F hP)) (D.band l hl)
        (fun q => (band_spec q).1.1) (band_notMem F hP hlP) Y).comp
          ⟨fun z => ((0 : unitInterval), z), by fun_prop⟩) - z₀ =
      loopValue ξ (d.comp discRim) - z₀ -
        Finsupp.linearCombination ℤ ψ (singularChainPush 2 (D.band l hl) C) - (m : ℚ) := by
  set S := pairOfFields oX g (gluedFields F hP)
  set sec := D.lowerSection S (D.band l hl) (fun q => (band_spec q).1.1) (band_notMem F hP hlP) Y
  have hpairs : ∀ q, sec q ∈ S.independentPairs := fun q => by
    obtain ⟨⟨hlow, hu⟩, hbase, -⟩ := band_spec (D := D) (hl := hl) q
    have hn : D.lower.read _ (S.J (D.band l hl q) (D.T (D.band l hl q))) =
        F.joining (D.phase (D.band l hl q)) (l q.2) := by
      rw [read_J_gluedFields_lower F hP hlow (band_notMem F hP hlP q), if_pos hu, hbase]
    obtain ⟨σ, -, hσ⟩ := exists_hasPoleDegree_lift
      (f := fun _ : ℂ => D.lower.read _ (S.J (D.band l hl q) (D.T (D.band l hl q))))
      continuousOn_const fun _ _ =>
        read_J_ne_zero hlow (band_notMem F hP hlP q) (D.T_ne_zero _ (ne_centre hlow))
    obtain ⟨hσp, hσ0⟩ := hσ 0 (mem_closedBall_self zero_le_one)
    refine linearIndependent_of_normal_ne_zero hlow (band_notMem F hP hlP q)
      (D.T_ne_zero _ (ne_centre hlow)) hσp ?_
    show normal (σ 0) (D.lower.read _ (D.lower.push (D.band l hl q) (Y q))) ≠ 0
    rw [D.lower.read_push _ hlow]
    refine normal_ne_zero (read_J_ne_zero hlow (band_notMem F hP hlP q)
      (D.T_ne_zero _ (ne_centre hlow))) hσp hσ0 fun r => ?_
    rw [hn]
    exact hY q r
  have hlowN : ∀ z, jN (d (discRim z)) ∈ D.lower.domain := fun z =>
    htop z ▸ (band_spec (D := D) (hl := hl) (1, z)).1.1
  have hreadN : ∀ a, D.upper.read (jN (d a)) (S.J (jN (d a)) (D.T (jN (d a)))) =
      F.upperMap (d a) := fun a => by
    obtain ⟨hu, ht, hb⟩ := hdN a
    rw [read_J_gluedFields_upper F hP hu (fun hlow => ?_) (hout a), hb]
    have hc := (D.mem_upper_iff _ hlow).1 hu
    have hsum := D.time_add _ ⟨hlow, hu⟩
    rw [ht, add_zero] at hsum
    rw [phase, hsum, mul_div_assoc, div_self (D.length_pos _ hc).ne']
    norm_num
  have hne : ∀ a, jN (d a) ≠ D.centre := fun a e => D.centre_notMem.2 (e ▸ (hdN a).1)
  have hTd : Continuous fun a => (⟨jN (d a), D.T (jN (d a))⟩ : TangentBundle (𝓡∂ 4) X) :=
    D.continuousOn_T.comp_continuous (jN.continuous.comp d.continuous) hne
  have hu : Continuous fun z : Circle => (⟨jN (d (discRim z)),
      D.lower.push (jN (d (discRim z))) (Y (1, z))⟩ : TangentBundle (𝓡∂ 4) X) :=
    D.lower.continuousOn_push.comp_continuous
      (f := fun z : Circle => (jN (d (discRim z)), Y ((1 : unitInterval), z)))
      ((jN.continuous.comp (d.continuous.comp discRim.continuous)).prodMk
        (Y.continuous.comp (continuous_const.prodMk continuous_id))) fun z => ⟨hlowN z, mem_univ _⟩
  have hdisc := h.loopValue_sub_primitive_eq_neg_turns hup (p := fun a => jN (d a))
    (fun a => (hdN a).1) hout (fun a => D.T_ne_zero _ (hne a)) hTd hξ (i := d) (fun a => rfl) hs
    (fun a => by rw [hreadN a]; exact hsn a)
    (u := fun z => D.lower.push (jN (d (discRim z))) (Y (1, z))) hu (m := m) (by
      refine (funext fun θ => ?_ : (fun θ => normal (s (discRim (Circle.exp θ)))
        (D.upper.read (jN (d (discRim (Circle.exp θ))))
          (D.lower.push (jN (d (discRim (Circle.exp θ)))) (Y (1, Circle.exp θ))))) = _) ▸ hm
      have hlowz := hlowN (Circle.exp θ)
      rw [D.read_eq _ ⟨hlowz, (hdN _).1⟩, D.lower.read_push _ hlowz, htop,
        (band_spec (D := D) (hl := hl) (1, Circle.exp θ)).2.1])
  have e : sec.comp ⟨fun z => ((1 : unitInterval), z), by fun_prop⟩ =
      pairSection S (p := fun z => jN (d (discRim z)))
        (u := fun z => D.T (jN (d (discRim z))))
        (w := fun z => D.lower.push (jN (d (discRim z))) (Y (1, z)))
        (hTd.comp discRim.continuous) hu fun z => hout _ :=
    ContinuousMap.ext fun z => Subtype.ext
      (congrArg (fun x => (⟨x, (D.T x, D.lower.push x (Y (1, z)))⟩ :
        Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
          ((TangentSpace (𝓡∂ 4) : X → Type) ×ᵇ (TangentSpace (𝓡∂ 4) : X → Type)))) (htop z).symm)
  rw [← e] at hdisc
  exact h.defect_eq_across sec hpairs hC hdisc

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel

end
