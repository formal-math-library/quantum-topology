import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Index.TripleArrangement
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Match.Squash
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Dictionary.Annulus
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Lambda.Value

/-!
# The cocycle of a squashed surface

Let a surface lie in an end, with a field of vectors read there nowhere parallel to the reading of
`J T` off finitely many open discs and points.  Squashed off the discs from one centre in each, the
surface without centres and points carries a section by independent pairs, and the difference of
the primitive by pairs and the primitive of the end is a closed cochain there.  On a loop that
bounds in the end its value is minus the turns of the field.  A closed cochain of the punctured
surface of a triple takes on the circles, weighted by a periodic domain, its values round the
points weighted by those of the domain.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.IsPairPrimitive.exists_defectCochain`: the
  cocycle.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.sum_periodic_loopValue_eq`: the relation.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.loopValue_eq_of_homotopy`: loops joined by
  an annulus. -/

open Module Set Function Metric Filter AlgebraicTopology FloerAnalysis FloerAnalysis.SpinClass
  EulerVect PoleDegree Bundle HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk

open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open _root_.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

/-- **A closed cochain on joined loops.** -/
theorem loopValue_eq_of_homotopy {Z : Type} [TopologicalSpace Z] {φ : singularCochain Z ℚ 1}
    (hφ : singularCoboundary ℚ Z ℚ 1 φ = 0) (G : C(unitInterval × Circle, Z)) :
    loopValue φ (G.comp (SpinC.annulusRim 0)) = loopValue φ (G.comp (SpinC.annulusRim 1)) := by
  obtain ⟨C, hC⟩ := SpinC.exists_annulusChain
  have h := SpinC.linearCombination_coboundary_annulus hC (singularCochainMap ℚ ℚ 1 G φ)
  rw [← singularCochainMap_singularCoboundary ℚ ℚ 1 G, hφ, map_zero,
    Finsupp.linearCombination_zero_apply, loopValue_map, loopValue_map] at h
  exact (sub_eq_zero.1 h.symm).symm

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ} {a b c : Fin d → Circle → S} {z : S} {P : S → ℤ} {ja jb jc : Fin d → ℤ}

open scoped Classical in
/-- **The relation of a periodic domain.** -/
theorem sum_periodic_loopValue_eq (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hac : Crosses a c) (hbc : Crosses b c)
    (hP : HasPeriodicBoundary a b c z P ja jb jc) {E : Finset S} {r : S → ℝ}
    (hr : ∀ q ∈ E, 0 < r q ∧ closedBall (chartAt ℂ q q) (r q) ⊆ (chartAt ℂ q).target)
    (hdisj : (E : Set S).PairwiseDisjoint
      fun q => (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q))
    (hdc : ∀ q ∈ E, (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q) ⊆ offTriple a b c)
    {φ : singularCochain ↥(E : Set S)ᶜ ℚ 1} (hφ : singularCoboundary ℚ ↥(E : Set S)ᶜ ℚ 1 φ = 0)
    {γa γb γc : Fin d → C(Circle, ↥(E : Set S)ᶜ)} (hγa : ∀ i z, (γa i z : S) = a i z)
    (hγb : ∀ i z, (γb i z : S) = b i z) (hγc : ∀ i z, (γc i z : S) = c i z)
    {ρ : E → C(Circle, ↥(E : Set S)ᶜ)}
    (hρ : ∀ (q : E) z, (ρ q z : S) = coordCircle (q : S) (r q) z) :
    ∑ i, (ja i : ℚ) * loopValue φ (γa i) + ∑ i, (jb i : ℚ) * loopValue φ (γb i) +
        ∑ i, (jc i : ℚ) * loopValue φ (γc i) =
      ∑ q : E, (P q : ℚ) * loopValue φ (ρ q) := by
  have hrel := sum_jump_loopValue_eq (isArrangement_triple ha hb hc hab hac hbc)
    (fun p hp => eventually_eq_triple ha hb hc hP hp)
    (fun i θ hi => hasJump_triple hP i θ hi) hr hdisj
    (fun q hq i => disjoint_left.2 fun p hp hi =>
      notMem_iUnion_triple_iff.2 (hdc q hq hp) (mem_iUnion.2 ⟨i, hi⟩))
    hφ (γ := Sum.elim (Sum.elim γa γb) γc) (by
      rintro ((i | i) | i) z
      exacts [hγa i z, hγb i z, hγc i z]) hρ
  simpa [Fintype.sum_sum_type, zsmul_eq_mul] using hrel

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {J : AlmostComplexPair oX}
  {ψ : singularCochain X ℚ 2} {η : singularCochain J.Pairs ℚ 1}
  {Y : Type} [TopologicalSpace Y] {T : ∀ x : X, TangentSpace (𝓡∂ 4) x}
  {R : SpinC.OrbitReading X Y T}

omit [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] in
/-- **The cocycle of the squashed surface.** -/
theorem IsPairPrimitive.exists_defectCochain [T2Space S] (h : IsPairPrimitive J ψ η)
    (hR : R.IsPositive oX) {M : Type} [TopologicalSpace M] {j : C(M, X)}
    (hdom : ∀ y, j y ∈ R.domain) (hp : ∀ y, j y ∉ J.punctures) (hT0 : ∀ y, T (j y) ≠ 0)
    (hT : Continuous fun y => (⟨j y, T (j y)⟩ : TangentBundle (𝓡∂ 4) X))
    {ζ : singularCochain M ℚ 1}
    (hζ : singularCoboundary ℚ M ℚ 1 ζ = singularCochainMap ℚ ℚ 2 j ψ) (ι : C(S, M))
    {κ : Type} [Finite κ] {e : κ → OpenPartialHomeomorph S ℂ}
    (he : ∀ k, closedBall (0 : ℂ) 1 ⊆ (e k).target)
    (hd : Pairwise fun k l => Disjoint (closedDisc e k) (closedDisc e l))
    {c : κ → ℂ} (hc : ∀ k, ‖c k‖ < 1) {Z E : Set S} (hZ : ∀ k, Disjoint (closedDisc e k) Z)
    (hcE : ∀ k, (e k).symm (c k) ∈ E) (hZE : Z ⊆ E) {y : S → ℝ × ℂ} (hy : ContinuousOn y Zᶜ)
    (hny : ∀ p ∉ Z, (∀ k, p ∉ openDisc e k) → ∀ r : ℝ,
      y p ≠ r • R.read (j (ι p)) (J.J (j (ι p)) (T (j (ι p))))) :
    ∃ φ : singularCochain ↥Eᶜ ℚ 1, singularCoboundary ℚ ↥Eᶜ ℚ 1 φ = 0 ∧
      (∀ f : C(Circle, ↥Eᶜ),
        ∃ hw : Continuous fun z => (⟨j (ι (squash e c (f z))),
          R.push (j (ι (squash e c (f z)))) (y (squash e c (f z)))⟩ : TangentBundle (𝓡∂ 4) X),
        ∃ hsq : Continuous fun z => ι (squash e c (f z)),
        loopValue φ f =
          loopValue η (pairSection J (p := fun z => j (ι (squash e c (f z))))
            (u := fun z => T (j (ι (squash e c (f z)))))
            (w := fun z => R.push (j (ι (squash e c (f z)))) (y (squash e c (f z))))
            (hT.comp hsq) hw fun _ => hp _) - loopValue ζ ⟨_, hsq⟩) ∧
      ∀ (f : C(Circle, ↥Eᶜ)) (i : C(closedBall (0 : ℂ) 1, M)),
        (∀ z, i (discRim z) = ι (squash e c (f z))) → ∀ (s : closedBall (0 : ℂ) 1 → ℂ × ℂ),
        Continuous s →
        (∀ a, IsSpinor (R.read (j (i a)) (J.J (j (i a)) (T (j (i a))))) (s a) ∧ s a ≠ 0) →
        ∀ m : ℤ, Winds (fun θ => normal (s (discRim (Circle.exp θ)))
          (y (squash e c (f (Circle.exp θ))))) m →
        loopValue φ f = -(m : ℚ) := by
  have hmem : ∀ (p : ↥Eᶜ) k, (p : S) ≠ (e k).symm (c k) := fun p k e' => p.2 (e' ▸ hcE k)
  have hsq : Continuous fun p : ↥Eᶜ => squash e c p := by
    have h' := (continuousOn_squash he hd (A := Unit) (c := fun _ => c) continuous_const
      fun _ => hc).comp_continuous (f := fun p : ↥Eᶜ => ((), (p : S))) (by fun_prop)
      fun p => hmem p
    exact h'
  have hsqZ : ∀ p : ↥Eᶜ, squash e c p ∉ Z := fun p hp' => by
    by_cases hin : ∃ k, (p : S) ∈ closedDisc e k
    · obtain ⟨k, hk⟩ := hin
      refine disjoint_left.1 (hZ k) ?_ hp'
      rw [squash_of_mem hd hk]
      obtain ⟨u, hu, hpu⟩ := hk
      refine ⟨_, mem_closedBall_zero_iff.2 (norm_rayExit (hc k) ?_).le, rfl⟩
      intro hcu
      refine hmem p k ?_
      rw [← hcu, (e k).left_inv (hpu ▸ (e k).map_target (he k hu))]
    · rw [squash, discMap_of_forall_notMem fun k hk => hin ⟨k, hk⟩] at hp'
      exact p.2 (hZE hp')
  have hw : Continuous fun p : ↥Eᶜ => (⟨j (ι (squash e c p)),
      R.push (j (ι (squash e c p))) (y (squash e c p))⟩ : TangentBundle (𝓡∂ 4) X) :=
    R.continuousOn_push.comp_continuous
      (f := fun p : ↥Eᶜ => (j (ι (squash e c p)), y (squash e c p)))
      ((j.continuous.comp (ι.continuous.comp hsq)).prodMk (hy.comp_continuous hsq hsqZ))
      fun p => ⟨hdom _, mem_univ _⟩
  set σ : C(↥Eᶜ, J.Pairs) := pairSection J (p := fun p : ↥Eᶜ => j (ι (squash e c p)))
    (u := fun p => T (j (ι (squash e c p))))
    (w := fun p => R.push (j (ι (squash e c p))) (y (squash e c p)))
    (hT.comp (ι.continuous.comp hsq)) hw fun _ => hp _
  set i₀ : C(↥Eᶜ, M) := ⟨fun p => ι (squash e c p), ι.continuous.comp hsq⟩
  have hσ : ∀ p, σ p ∈ J.independentPairs := fun p => by
    set x := j (ι (squash e c p))
    have hn := read_J_ne_zero (hdom (ι (squash e c p))) (hp _) (hT0 _)
    obtain ⟨s', -, hs'⟩ := exists_hasPoleDegree_lift
      (f := fun _ : ℂ => R.read x (J.J x (T x))) continuousOn_const fun _ _ => hn
    obtain ⟨hsp, hs0⟩ := hs' 0 (mem_closedBall_self zero_le_one)
    refine linearIndependent_of_normal_ne_zero (hdom _) (hp _) (hT0 _) hsp ?_
    show normal (s' 0) (R.read x (R.push x (y (squash e c p)))) ≠ 0
    rw [R.read_push _ (hdom _)]
    exact normal_ne_zero hn hsp hs0 (hny _ (hsqZ p) fun k =>
      squash_notMem_openDisc he hd hc (hmem p) k)
  refine ⟨singularCochainMap ℚ ℚ 1 σ η - singularCochainMap ℚ ℚ 1 i₀ ζ, ?_, ?_, ?_⟩
  · rw [map_sub, h.coboundary σ hσ, ← singularCochainMap_singularCoboundary, hζ,
      show (pairPoint J).comp σ = j.comp i₀ from ContinuousMap.ext fun p => rfl,
      singularCochainMap_comp, LinearMap.comp_apply, sub_self]
  · intro f
    refine ⟨hw.comp f.continuous, (ι.continuous.comp hsq).comp f.continuous, ?_⟩
    show loopValue (singularCochainMap ℚ ℚ 1 σ η) f -
      loopValue (singularCochainMap ℚ ℚ 1 i₀ ζ) f = _
    rw [loopValue_map, loopValue_map]
    rfl
  · intro f i hi s hs hsn m hm
    show loopValue (singularCochainMap ℚ ℚ 1 σ η) f -
      loopValue (singularCochainMap ℚ ℚ 1 i₀ ζ) f = _
    rw [loopValue_map, loopValue_map]
    have hu : Continuous fun z => (⟨j (i (discRim z)),
        R.push (j (i (discRim z))) (y (squash e c (f z)))⟩ : TangentBundle (𝓡∂ 4) X) := by
      refine (funext fun z => ?_ : _ = fun z => (⟨j (i (discRim z)),
        R.push (j (i (discRim z))) (y (squash e c (f z)))⟩ : TangentBundle (𝓡∂ 4) X)) ▸
        hw.comp f.continuous
      rw [comp_apply, hi]
    have hdisc := h.loopValue_sub_primitive_eq_neg_turns hR (p := fun a => j (i a))
      (fun a => hdom _) (fun a => hp _) (fun a => hT0 _) (hT.comp i.continuous) hζ (i := i)
      (fun a => rfl) hs hsn
      (u := fun z => R.push (j (i (discRim z))) (y (squash e c (f z)))) hu (m := m) (by
        simpa only [R.read_push _ (hdom _)] using hm)
    have e₁ : σ.comp f = pairSection J (p := fun z => j (i (discRim z)))
        (u := fun z => T (j (i (discRim z))))
        (w := fun z => R.push (j (i (discRim z))) (y (squash e c (f z))))
        ((hT.comp i.continuous).comp discRim.continuous) hu fun _ => hp _ :=
      ContinuousMap.ext fun z => Subtype.ext
        (congrArg (fun x : M => (⟨j x, (T (j x), R.push (j x) (y (squash e c (f z))))⟩ :
          Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))
            ((TangentSpace (𝓡∂ 4) : X → Type) ×ᵇ (TangentSpace (𝓡∂ 4) : X → Type)))) (hi z).symm)
    have e₂ : i₀.comp f = i.comp discRim := ContinuousMap.ext fun z => (hi z).symm
    rw [e₁, e₂]
    exact hdisc

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
