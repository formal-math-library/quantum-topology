/-
The relation of the circles of a domain in the punctured surface.
-/
import Canon.Lemmas.FloerAnalysis.CLS.SurfaceWindings
import Canon.Lemmas.RelativeCohomology.IntegralDetection
import Canon.Lemmas.SingularCohomology.One

/-!
# Cocycles of a punctured surface along the boundary of a domain

An integer function on a closed surface with jumps along closed curves makes these curves, weighted
by the jumps, homologous in the surface without finitely many points to the small circles round
the points, weighted by the values there.  So the value of a one-cocycle of the punctured surface
on the curves is its value on the small circles.

## Main definitions

* `FloerTheory.NegativeDefinite.loopValue φ f`: the value of a cochain on a loop.

## Main results

* `FloerTheory.NegativeDefinite.sum_jump_loopValue_eq`: the relation.
-/

open Set Filter Topology Metric AlgebraicTopology HeegaardFloer HeegaardFloer.CurveFamily
  HeegaardFloer.ModelDisk FloerAnalysis
open scoped Manifold Real

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- The once round parametrisation of a loop. -/
def loopPath {A : Type*} [TopologicalSpace A] (f : C(Circle, A)) :
    Path (f (Circle.exp 0)) (f (Circle.exp (2 * π))) :=
  curvePath f f.continuous 0 (2 * π)

/-- The value of a cochain on a loop. -/
def loopValue {A : Type} [TopologicalSpace A] {G : Type*} (φ : singularCochain A G 1)
    (f : C(Circle, A)) : G :=
  φ (SingularSimplex.ofPath (loopPath f))

/-- A loop of a composite is the image of the loop. -/
theorem loopValue_map {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {R G : Type*}
    [CommRing R] [AddCommGroup G] [Module R G] (φ : singularCochain B G 1) (h : C(A, B))
    (f : C(Circle, A)) :
    loopValue (singularCochainMap R G 1 h φ) f = loopValue φ (h.comp f) := by
  rw [loopValue, singularCochainMap_apply, SingularSimplex.toSSet_map_ofPath]
  rfl

/-- A cocycle is an additive invariant of paths. -/
theorem isPathInvariant_ofPath {A : Type} [TopologicalSpace A] {R G : Type*} [CommRing R]
    [AddCommGroup G] [Module R G] {φ : singularCochain A G 1}
    (hφ : singularCoboundary R A G 1 φ = 0) :
    IsPathInvariant fun ⦃x y : A⦄ (γ : Path x y) => φ (SingularSimplex.ofPath γ) := by
  have h : φ ∈ SingularCochain.oneCocycles A G :=
    (SingularCochain.mem_oneCocyclesSubmodule R).1
      ((singularCocycles_one_eq R A G).le (LinearMap.mem_ker.2 hφ))
  exact ⟨fun p q => SingularCochain.map_ofPath_trans h p q,
    fun hpq => SingularCochain.map_ofPath_eq_of_homotopic h hpq⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

open scoped Classical in
/-- **The relation of the curves and the small circles.**  A cocycle of a closed surface without
finitely many points takes on closed curves weighted by the jumps of an integer function the sum
of its values on small circles round the points weighted by the values of the function. -/
theorem sum_jump_loopValue_eq [CompactSpace S] {ι : Type*} [Fintype ι]
    {c : ι → Circle → S} (hc : IsArrangement c) {g : S → ℤ}
    (hg : ∀ p ∉ ⋃ i, range (c i), ∀ᶠ z in 𝓝 p, g z = g p) {A : ι → ℤ}
    (hA : ∀ i θ, (∀ j, j ≠ i → c i (Circle.exp θ) ∉ range (c j)) → HasJump g (c i) θ (A i))
    {P : Finset S} {r : S → ℝ}
    (hr : ∀ q ∈ P, 0 < r q ∧ closedBall (chartAt ℂ q q) (r q) ⊆ (chartAt ℂ q).target)
    (hdisj : (P : Set S).PairwiseDisjoint
      fun q => (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q))
    (hdc : ∀ q ∈ P, ∀ i,
      Disjoint ((chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q)) (range (c i)))
    {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
    {φ : singularCochain ↥(P : Set S)ᶜ G 1}
    (hφ : singularCoboundary R ↥(P : Set S)ᶜ G 1 φ = 0)
    {γ : ι → C(Circle, ↥(P : Set S)ᶜ)} (hγ : ∀ i z, (γ i z : S) = c i z)
    {ρ : P → C(Circle, ↥(P : Set S)ᶜ)}
    (hρ : ∀ (q : P) z, (ρ q z : S) = coordCircle (q : S) (r q) z) :
    ∑ i, A i • loopValue φ (γ i) = ∑ q : P, g q • loopValue φ (ρ q) := by
  set U : TopologicalSpace.Opens S := ⟨(P : Set S)ᶜ, P.finite_toSet.isClosed.isOpen_compl⟩
  set K : S → Set S := fun q => (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q) with hK
  have hqK : ∀ q ∈ P, q ∈ K q := fun q hq => ⟨_, mem_closedBall_self (hr q hq).1.le,
    (chartAt ℂ q).left_inv (mem_chart_source ℂ q)⟩
  have hKc : ∀ q ∈ P, IsClosed (K q) := fun q hq =>
    ((isCompact_closedBall _ _).image_of_continuousOn
      ((chartAt ℂ q).continuousOn_symm.mono (hr q hq).2)).isClosed
  have hB : ∀ q ∈ P, IsOpen ((chartAt ℂ q).symm '' ball (chartAt ℂ q q) (r q)) := fun q hq =>
    (chartAt ℂ q).isOpen_image_symm_of_subset_target isOpen_ball
      (ball_subset_closedBall.trans (hr q hq).2)
  have hcU : ∀ i z, c i z ∈ U := fun i z (hz : c i z ∈ P) =>
    Set.disjoint_left.1 (hdc _ hz i) (hqK _ hz) (mem_range_self z)
  have hne : ∀ q ∈ P, ∀ z, coordCircle q (r q) z ∈ U := by
    intro q hq z (hz : coordCircle q (r q) z ∈ P)
    have hzK : coordCircle q (r q) z ∈ K q :=
      ⟨_, coordCircle_mem_closedBall q (hr q hq).1.le z, rfl⟩
    have he : coordCircle q (r q) z = q := by
      by_contra hne
      exact Set.disjoint_left.1 (hdisj hz hq hne) (hqK _ hz) hzK
    have := ((mem_range_coordCircle_iff (hr q hq).1 (hr q hq).2).1 ⟨z, he⟩).2
    rw [sub_self, norm_zero] at this
    exact (hr q hq).1.ne this
  set e : ι ⊕ P → Circle → U := Sum.elim (fun i z => ⟨c i z, hcU i z⟩)
    (fun q z => ⟨coordCircle q (r q) z, hne q q.2 z⟩) with he
  have hcK : ∀ (q : P) z, (e (Sum.inr q) z : S) ∈ K q := fun q z =>
    ⟨_, coordCircle_mem_closedBall _ (hr q q.2).1.le z, rfl⟩
  have hlift : ∀ k : ι ⊕ P, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => (e k (Circle.exp θ) : S) := by
    rintro (i | q)
    exacts [hc.contMDiff i, contMDiff_coordCircle (hr q q.2).1.le (hr q q.2).2]
  have harr : IsArrangement e := by
    refine ⟨?_, fun k x => (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (U := U)
      (fun θ : ℝ => e k (Circle.exp θ)) univ x).1 (hlift k x), ?_, fun k k' hkk => ?_⟩
    · rintro (i | q) z z' e'
      exacts [hc.injective i (congrArg Subtype.val e'),
        injective_coordCircle (hr q q.2).1 (hr q q.2).2 (congrArg Subtype.val e')]
    · rintro (i | q) z
      exacts [hc.velocity_ne_zero i z, velocity_coordCircle_ne_zero (hr q q.2).1 (hr q q.2).2 z]
    · suffices ((fun z => (e k z : S)) '' univ ∩ (fun z => (e k' z : S)) '' univ).Finite by
        refine (this.preimage Subtype.val_injective.injOn).subset ?_
        rintro _ ⟨⟨z, rfl⟩, z', e'⟩
        exact ⟨⟨z, trivial, rfl⟩, z', trivial, congrArg Subtype.val e'⟩
      simp only [image_univ]
      rcases k with i | q <;> rcases k' with i' | q'
      · exact hc.finite_inter fun e' => hkk (congrArg Sum.inl e')
      · refine finite_empty.subset ?_
        rintro _ ⟨hi, ⟨z, rfl⟩⟩
        exact Set.disjoint_left.1 (hdc _ q'.2 i) (hcK q' z) hi
      · refine finite_empty.subset ?_
        rintro _ ⟨⟨z, rfl⟩, hi⟩
        exact Set.disjoint_left.1 (hdc _ q.2 i') (hcK q z) hi
      · refine finite_empty.subset ?_
        rintro _ ⟨⟨z, rfl⟩, z', e'⟩
        refine Set.disjoint_left.1 (hdisj q'.2 q.2 fun e'' => hkk ?_) (hcK q' z') 
          ((show (e (Sum.inr q') z' : S) = e (Sum.inr q) z from e') ▸ hcK q z)
        exact congrArg Sum.inr (Subtype.ext e''.symm)
  have hgK : ∀ q ∈ P, ∀ p ∈ K q, g p = g q := by
    refine fun q hq p hp => ((convex_closedBall _ (r q)).isPreconnected.image _
      ((chartAt ℂ q).continuousOn_symm.mono (hr q hq).2)).constant (fun z hz => ?_) hp (hqK q hq)
    refine (continuousAt_const.congr (f := fun _ => g z) ?_).continuousWithinAt
    refine (hg z fun hu => ?_).mono fun w hw => hw.symm
    obtain ⟨i, hi⟩ := mem_iUnion.1 hu
    exact Set.disjoint_left.1 (hdc q hq i) hz hi
  set f : U → ℤ := fun p => if ∃ q ∈ P, (p : S) ∈ K q then 0 else g p with hf
  have hloc : ∀ p : U, (p ∉ ⋃ k, range (e k)) → ∀ᶠ z in 𝓝 p, f z = f p := by
    intro p hp
    have hev : ∀ q ∈ P, ∀ᶠ z : U in 𝓝 p, ((z : S) ∈ K q ↔ (p : S) ∈ K q) := fun q hq => by
      refine continuous_subtype_val.continuousAt.eventually
        (eventually_mem_coordDisc (hr q hq).1 (hr q hq).2 fun h' => hp ?_)
      obtain ⟨z, hz⟩ := h'
      exact mem_iUnion.2 ⟨Sum.inr ⟨q, hq⟩, z, Subtype.ext hz⟩
    have hgp : ∀ᶠ z : U in 𝓝 p, g z = g p :=
      continuous_subtype_val.continuousAt.eventually (hg p fun h' => hp <| by
        obtain ⟨i, z, hz⟩ := mem_iUnion.1 h'
        exact mem_iUnion.2 ⟨Sum.inl i, z, Subtype.ext hz⟩)
    filter_upwards [P.eventually_all.2 hev, hgp] with z hz hz'
    simp only [hf]
    exact if_congr (exists_congr fun q => and_congr_right fun hq => hz q hq) rfl hz'
  have hsupp : IsCompact (closure {p : U | (p ∉ ⋃ k, range (e k)) ∧ f p ≠ 0}) := by
    set C : Set S := (⋃ q ∈ P, (chartAt ℂ q).symm '' ball (chartAt ℂ q q) (r q))ᶜ with hC
    have hCU : C ⊆ U := fun p hp (hpP : p ∈ P) => hp (mem_iUnion₂.2 ⟨p, hpP, _,
      mem_ball_self (hr p hpP).1, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)⟩)
    have hCc : IsClosed C := (isOpen_biUnion fun q hq => hB q hq).isClosed_compl
    refine IsCompact.of_isClosed_subset (s := (Subtype.val : U → S) ⁻¹' C) ?_ isClosed_closure
      (closure_minimal (fun p hp hmem => hp.2 ?_) (hCc.preimage continuous_subtype_val))
    · refine Subtype.isCompact_iff.2 ?_
      rw [image_preimage_eq_of_subset fun z hz => ⟨⟨z, hCU hz⟩, rfl⟩]
      exact hCc.isCompact
    · obtain ⟨q, hq, hqm⟩ := mem_iUnion₂.1 hmem
      exact if_pos ⟨q, hq, image_mono ball_subset_closedBall hqm⟩
  have hcount : ∀ (θ : ℝ) (m : ℤ), crossCount θ 0 (2 * π * m) = m := by
    intro θ m
    rw [crossCount, show (2 * π * m - θ) / (2 * π) = (0 - θ) / (2 * π) + m by
      field_simp; ring, Int.floor_add_intCast]
    ring
  have hneg : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝 0) :=
    (continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds
  set m : ι ⊕ P → ℤ := Sum.elim A fun q => -g q with hm
  have hjump : ∀ k θ, (∀ k', k' ≠ k → e k (Circle.exp θ) ∉ range (e k')) →
      HasJump f (e k) θ (m k) := by
    intro k θ hoth
    have hco := eventually_coe_sidePoint U (e k) θ
    rcases k with i | q
    · have hout : ∀ᶠ z in 𝓝 (c i (Circle.exp θ)), ∀ q ∈ P, z ∉ K q :=
        P.eventually_all.2 fun q hq => (hKc q hq).isOpen_compl.eventually_mem
          fun hz => Set.disjoint_left.1 (hdc q hq i) hz (mem_range_self _)
      have hval : ∀ᶠ ε : ℝ in 𝓝 0,
          f (sidePoint (e (Sum.inl i)) θ ε) = g (sidePoint (c i) θ ε) := by
        filter_upwards [(tendsto_sidePoint (c i) θ).eventually hout, hco] with ε h1 h2
        simp only [hf, h2]
        exact if_neg fun ⟨q, hq, hz⟩ => h1 q hq hz
      filter_upwards [hA i θ fun j hj ⟨z, hz⟩ =>
          hoth (Sum.inl j) (fun e' => hj (Sum.inl.inj e')) ⟨z, Subtype.ext hz⟩,
        hval.filter_mono nhdsWithin_le_nhds, hneg.eventually hval] with ε e0 e1 e2
      rw [e1, e2]
      exact e0
    · have hmem : (e (Sum.inr q) (Circle.exp θ) : S) ∈ K q := hcK q _
      have hnc : (e (Sum.inr q) (Circle.exp θ) : S) ∉ ⋃ i, range (c i) := fun hu => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 hu
        exact Set.disjoint_left.1 (hdc _ q.2 i) hmem hi
      have hopen : (⋃ q' ∈ P.erase q, K q')ᶜ ∈ 𝓝 (e (Sum.inr q) (Circle.exp θ) : S) := by
        refine (isClosed_biUnion_finset fun q' hq' => hKc q'
          (Finset.mem_of_mem_erase hq')).isOpen_compl.mem_nhds fun hmem' => ?_
        obtain ⟨q', hq', hm'⟩ := mem_iUnion₂.1 hmem'
        exact Set.disjoint_left.1 (hdisj (Finset.mem_of_mem_erase hq') q.2
          (Finset.ne_of_mem_erase hq')) hm' hmem
      have hside := (tendsto_sidePoint (coordCircle (q : S) (r q)) θ).eventually hopen
      have hgs : ∀ᶠ ε : ℝ in 𝓝 0, g (sidePoint (coordCircle (q : S) (r q)) θ ε) = g q :=
        ((tendsto_sidePoint (coordCircle (q : S) (r q)) θ).eventually (hg _ hnc)).mono
          fun ε hε => hε.trans (hgK q q.2 _ hmem)
      have hval : ∀ᶠ ε : ℝ in 𝓝 0, f (sidePoint (e (Sum.inr q)) θ ε) =
          g q * outside (q : S) (r q) (sidePoint (coordCircle (q : S) (r q)) θ ε) := by
        filter_upwards [hside, hgs, hco] with ε h1 h2 h3
        simp only [hf, outside, h3, mul_ite, mul_zero, mul_one]
        refine if_congr ⟨fun ⟨q', hq', hm'⟩ => ?_, fun hm' => ⟨q, q.2, hm'⟩⟩ rfl h2
        by_cases e' : q' = q
        · rw [e'] at hm'
          exact hm'
        · exact absurd (mem_iUnion₂.2 ⟨q', Finset.mem_erase.2 ⟨e', hq'⟩, hm'⟩) h1
      filter_upwards [hasJump_outside (hr q q.2).1 (hr q q.2).2 θ,
        hval.filter_mono nhdsWithin_le_nhds, hneg.eventually hval] with ε e0 e1 e2
      rw [e1, e2, ← mul_sub, e0, hm, Sum.elim_inr, mul_neg_one]
  set Θ : ∀ ⦃x y : U⦄, Path x y → G := fun x y p => φ (SingularSimplex.ofPath p) with hΘdef
  have hΘ : IsPathInvariant Θ := isPathInvariant_ofPath hφ
  have hturn : ∀ k, Θ (curvePath (e k) (harr.continuous k) 0 (2 * π)) =
      Sum.elim (fun i => loopValue φ (γ i)) (fun q : P => loopValue φ (ρ q)) k := by
    rintro (i | q)
    · exact IsPathInvariant.congr Θ _ (loopPath (γ i)) fun t => Subtype.ext (hγ i _).symm
    · exact IsPathInvariant.congr Θ _ (loopPath (ρ q)) fun t => Subtype.ext (hρ q _).symm
  have hzero := harr.sum_curvePath_eq_zero hΘ hloc hsupp (s := fun _ => 0)
    (t := fun k => 2 * π * m k) fun k θ hoth _ _ => by
      rw [hcount θ (m k)]
      exact hjump k θ hoth
  simp only [hΘ.curvePath_two_pi_mul, hturn, Fintype.sum_sum_type, hm, Sum.elim_inl,
    Sum.elim_inr, neg_zsmul, Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero] at hzero
  exact hzero

end FloerTheory.NegativeDefinite

end
