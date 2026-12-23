/-
Seifert decompositions as Seifert fibrations of Euler number zero.
-/
import Canon.Bridge.Proofs.Casson.ReciprocalSurgery
import Canon.Bridge.Proofs.Surface.CutSystem.Transport
import Canon.Lemmas.FurtherTheory.KeyChainInvariants.Fibration
import Canon.Lemmas.FurtherTheory.KeyChainInvariants.Positive
import Canon.Lemmas.FurtherTheory.SeifertInvariants.Sections
import Canon.Lemmas.Manifold3.SeifertIsotopy.ExceptionalTube
import Canon.Other.Proofs.Lemmas.Manifold.SeifertDecomposition.DiscChart
import Canon.Published3.Seifert.EulerNumber

/-!
# Seifert decompositions

The proofs cut some closed oriented 3-manifolds into the product of the circle with a punctured
surface and the cores of finitely many tubes, with a numerical condition on the slopes.  The circles
of the product and the cores are the fibres of a Seifert fibration in the official sense, the slopes
are its Seifert invariants, and the condition says that its Euler number is zero.  That all such
fibrations over orientable surfaces arise in this way is shown in
`Published2.Links.Seifert.exists_decomposition_iff`.

## Main results

* `Published2.Links.Seifert.exists_hasInvariants_decomposition`.
-/

open Set Metric Topology Filter Manifold3 Canon
open Manifold3.KeyChainSurgery (root root_injective)
open FurtherTheory.KeyChainInvariants (root_zero tendsto_root isPositiveAt_of_preservesAt)
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.Seifert

/-- An oriented tube, read with the disc first, is positive at the centre of its core. -/
private theorem isPositiveAt_of_isOrientedTube {M : ClosedOrientedManifold 3} {K : Set M.carrier}
    {τ : Circle × ℂ → M.carrier} (hτ : IsOrientedTube M.orientation K τ) :
    IsPositiveAt (Manifold.Orientation.ofOther M.orientation) (fun a => τ (a.2, a.1)) (0, 1) := by
  refine isPositiveAt_of_preservesAt (h := hτ.tube 0) (hτ.tube.contMDiff 0).continuous
    (hτ.preservesOrientation_tube 0 _) ((hτ.tube.contMDiff_self 0).mdifferentiableAt (by simp))
    fun t w => ?_
  exact (congrFun (hτ.circleTube_tube 0) _).symm.trans (hτ.tube.circleTube_exp 0 t w)

variable {M : ClosedOrientedManifold 3} (D : SeifertDecomposition M)

/-- The projection of a decomposed manifold onto the base. -/
private theorem exists_projection :
    ∃ Ψ : M.carrier → (StandardCollar.surface D.genus).carrier,
      (∀ x ∉ range fun i => D.chart i 0, ∀ z, Ψ (D.trivialisation (x, z)) = x) ∧
        ∀ i z, Ψ (D.tube i (z, 0)) = D.chart i 0 := by
  have h : ∀ m : M.carrier, ∃ b,
      (∀ x ∉ range fun i => D.chart i 0, ∀ z, D.trivialisation (x, z) = m → b = x) ∧
        ∀ i z, D.tube i (z, 0) = m → b = D.chart i 0 := by
    intro m
    rcases D.cover.superset (mem_univ m) with ⟨⟨x, z⟩, hx, rfl⟩ | hm
    · refine ⟨x, fun y hy w h =>
        (congrArg Prod.fst (D.injOn (mk_mem_prod hy (mem_univ w)) hx h)).symm, fun i w h => ?_⟩
      exact absurd ⟨(x, z), hx, h.symm⟩ (D.core_notMem i w)
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hm
      refine ⟨D.chart i 0, fun y hy w h => absurd ⟨(y, w), ⟨hy, mem_univ w⟩, h⟩
        (D.core_notMem i z), fun k w h => ?_⟩
      by_contra hne
      exact disjoint_left.1 (D.disjoint_core (i := k) (j := i) fun e => hne (e ▸ rfl)) ⟨w, rfl⟩
        ⟨z, h.symm⟩
  choose Ψ h1 h2 using h
  exact ⟨Ψ, fun x hx z => h1 _ x hx z rfl, fun i z => h2 _ i z rfl⟩

/-- The radial root of a power. -/
private theorem root_pow_mul {n : ℕ} (hn : n ≠ 0) {r : ℝ} (hr : 0 < r) (c : Circle) :
    root n ((r : ℂ) ^ n * c) = r * c := by
  have h : ‖(r : ℂ) ^ n * c‖ = r ^ n := by
    rw [norm_mul, Circle.norm_coe, mul_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have h0 : (r : ℂ) ^ n ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 hr.ne')
  rw [root, h, one_div, Real.pow_rpow_inv_natCast hr.le hn, WeightedAction.dir, h]
  push_cast
  rw [mul_div_cancel_left₀ _ h0]

section Tubes

variable {D} {Ψ : M.carrier → (StandardCollar.surface D.genus).carrier}
  (h1 : ∀ x ∉ range fun i => D.chart i 0, ∀ z, Ψ (D.trivialisation (x, z)) = x)
  (h2 : ∀ i z, Ψ (D.tube i (z, 0)) = D.chart i 0)

/-- A point of a chart off its centre is not removed. -/
private theorem chart_notMem (i : Fin D.count) {v : ℂ} (hv : v ≠ 0) :
    D.chart i v ∉ range fun i => D.chart i 0 := by
  rintro ⟨k, hk⟩
  by_cases h : k = i
  · subst h
    exact hv ((D.isPositiveDiscChart k).injective hk).symm
  · exact disjoint_left.1 (D.disjoint_chart h) ⟨0, rfl⟩ ⟨v, hk.symm⟩

include h1 h2

/-- The tubes about the cores lie over the discs of the base. -/
private theorem isTubeOver_tube (i : Fin D.count) :
    IsTubeOver Ψ (-D.b i) (D.p i) (fun a => D.tube i (a.2, a.1))
      fun v => D.chart i (root (D.p i) v) := by
  have hp := (D.p_pos i).ne'
  have hdet := D.det_eq_one i
  have hval : ∀ (z w : Circle) (r : ℝ), 0 < r → Ψ (D.tube i (z, r * w)) =
      D.chart i (r * ((w ^ D.p i * z ^ D.b i : Circle) : ℂ)) := fun z w r hr => by
    rw [D.tube_eq i z w r hr]
    exact h1 _ (chart_notMem i (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne')
      (Circle.coe_ne_zero _))) _
  refine ⟨(D.isOrientedTube i).isOpenEmbedding.comp (Homeomorph.prodComm ℂ Circle).isOpenEmbedding,
    ⟨D.q i, D.a i, by linear_combination hdet⟩, hp, fun v w h => root_injective hp
      ((D.isPositiveDiscChart i).injective h), ?_, fun x v hx => ?_⟩
  · rintro ⟨u, z⟩
    rcases eq_or_ne u 0 with rfl | hu
    · rw [(tubeProj_eq_zero_iff hp).2 rfl, root_zero]
      exact h2 i z
    · have hr := norm_pos_iff.2 hu
      have e := hval z (Jordan.dir u) ‖u‖ hr
      rw [Jordan.norm_mul_dir hu] at e
      rw [e]
      refine congrArg (D.chart i) ?_
      rw [← root_pow_mul hp hr, tubeProj, neg_neg]
      conv_rhs => rw [← Jordan.norm_mul_dir hu]
      push_cast
      rw [mul_pow, mul_assoc]
  · rcases D.cover.superset (mem_univ x) with ⟨⟨y, ζ⟩, hy, rfl⟩ | hm
    · rw [h1 y hy.1] at hx
      subst hx
      have hu : root (D.p i) v ≠ 0 := fun h => hy.1 ⟨i, by rw [h]⟩
      set δ := Jordan.dir (root (D.p i) v)
      refine ⟨(‖root (D.p i) v‖ * ((δ ^ D.a i * ζ ^ (-D.b i) : Circle) : ℂ),
        δ ^ (-D.q i) * ζ ^ (D.p i : ℤ)), ?_⟩
      refine (D.tube_eq i _ _ _ (norm_pos_iff.2 hu)).trans ?_
      have e1 : (δ ^ D.a i * ζ ^ (-D.b i)) ^ D.p i * (δ ^ (-D.q i) * ζ ^ (D.p i : ℤ)) ^ D.b i =
          δ := by
        rw [← zpow_natCast, mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul,
          mul_mul_mul_comm, ← zpow_add, ← zpow_add,
          show D.a i * D.p i + -D.q i * D.b i = 1 by linear_combination hdet,
          show -D.b i * D.p i + D.p i * D.b i = 0 by ring, zpow_one, zpow_zero, mul_one]
      have e2 : (δ ^ D.a i * ζ ^ (-D.b i)) ^ D.q i * (δ ^ (-D.q i) * ζ ^ (D.p i : ℤ)) ^ D.a i =
          ζ := by
        rw [mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul,
          mul_mul_mul_comm, ← zpow_add, ← zpow_add,
          show D.a i * D.q i + -D.q i * D.a i = 0 by ring,
          show -D.b i * D.q i + D.p i * D.a i = 1 by linear_combination hdet, zpow_one, zpow_zero,
          one_mul]
      rw [e1, e2, Jordan.norm_mul_dir hu]
    · obtain ⟨k, z, rfl⟩ := mem_iUnion.1 hm
      refine ⟨(0, z), ?_⟩
      obtain rfl : k = i := by
        by_contra h
        exact disjoint_left.1 (D.disjoint_chart h) ⟨0, rfl⟩ ⟨_, hx.symm.trans (h2 k z)⟩
      rfl

/-- The product over a disc of the punctured base. -/
private theorem isTubeOver_trivialisation {c : ℂ → (StandardCollar.surface D.genus).carrier}
    (hc : IsPositiveDiscChart (StandardCollar.surface D.genus) c)
    (hD : ∀ i, D.chart i 0 ∉ range c) :
    IsTubeOver Ψ 0 1 (fun a => D.trivialisation (c a.1, a.2)) c := by
  have hmem : ∀ v, c v ∉ range fun i => D.chart i 0 := fun v ⟨i, hi⟩ => hD i ⟨v, hi.symm⟩
  refine ⟨(D.isOrientedTube_trivialisation c hc hD).isOpenEmbedding.comp
    (Homeomorph.prodComm ℂ Circle).isOpenEmbedding, isCoprime_one_right, one_ne_zero, hc.injective,
    fun a => by simp [tubeProj, h1 _ (hmem a.1)], fun x v hx => ?_⟩
  rcases D.cover.superset (mem_univ x) with ⟨⟨y, ζ⟩, hy, rfl⟩ | hm
  · rw [h1 y hy.1] at hx
    subst hx
    exact ⟨(v, ζ), rfl⟩
  · obtain ⟨k, z, rfl⟩ := mem_iUnion.1 hm
    rw [h2] at hx
    exact absurd ⟨v, hx.symm⟩ (hD k)

omit h1 h2 in
/-- Around every point of the punctured base there is a disc of it. -/
private theorem exists_disc {y : (StandardCollar.surface D.genus).carrier}
    (hy : y ∉ range fun i => D.chart i 0) :
    ∃ c, IsPositiveDiscChart (StandardCollar.surface D.genus) c ∧ c 0 = y ∧
      ∀ i, D.chart i 0 ∉ range c := by
  obtain ⟨c, hc, h0, hr⟩ := exists_isPositiveDiscChart _ y
    ((finite_range fun i => D.chart i 0).isClosed.isOpen_compl.mem_nhds hy)
  exact ⟨c, hc, h0, fun i hi => hr hi ⟨i, rfl⟩⟩

/-- The projection is continuous. -/
private theorem continuous_projection : Continuous Ψ := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases D.cover.superset (mem_univ x) with ⟨⟨y, z⟩, hy, rfl⟩ | hm
  · obtain ⟨c, hc, rfl, hD⟩ := exists_disc hy.1
    have h := isTubeOver_trivialisation h1 h2 hc hD
    refine (h.isOpenEmbedding.continuousAt_iff (x := (0, z))).1 ?_
    rw [show Ψ ∘ _ = _ from funext h.apply_eq]
    exact (hc.contMDiff.continuous.comp continuous_tubeProj).continuousAt
  · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hm
    have h := isTubeOver_tube h1 h2 i
    have hp := (D.p_pos i).ne'
    refine (h.isOpenEmbedding.continuousAt_iff (x := (0, z))).1 ?_
    have h0 : tubeProj (-D.b i) (D.p i) (0, z) = 0 := (tubeProj_eq_zero_iff hp).2 rfl
    rw [show Ψ ∘ _ = _ from funext h.apply_eq, ContinuousAt, h0, root_zero]
    exact ((D.isPositiveDiscChart i).contMDiff.continuous.tendsto 0).comp
      ((tendsto_root hp).comp (continuous_tubeProj.tendsto' _ _ h0))

end Tubes

/-- The fibration by the point inverses of the projection. -/
private theorem exists_seifertFibration :
    ∃ (Ψ : M.carrier → (StandardCollar.surface D.genus).carrier) (S : SeifertFibration M.carrier),
      (∀ x ∉ range fun i => D.chart i 0, ∀ z, Ψ (D.trivialisation (x, z)) = x) ∧
        (∀ i z, Ψ (D.tube i (z, 0)) = D.chart i 0) ∧ S.fibres = Setoid.ker Ψ ∧
          Nonempty (Quotient S.fibres ≃ₜ (StandardCollar.surface D.genus).carrier) := by
  obtain ⟨Ψ, h1, h2⟩ := exists_projection D
  have hM : IsOrientableManifold M.carrier := by
    have hsc : SecondCountableTopology M.carrier :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M.carrier
    let d := Manifold.OverHalfSpace.diffeomorph 3 M.carrier 1
    have : T2Space (Manifold.OverHalfSpace 3 M.carrier) :=
      d.toHomeomorph.symm.isEmbedding.t2Space
    have : SecondCountableTopology (Manifold.OverHalfSpace 3 M.carrier) :=
      d.toHomeomorph.symm.isEmbedding.secondCountableTopology
    exact (IsOrientableManifold.of_isOrientable ⟨Manifold.OverHalfSpace.orientation 3
      (Manifold.Orientation.ofOther M.orientation)⟩).of_homeomorph d.toHomeomorph.symm
  obtain ⟨S, hS, hB⟩ := exists_seifertFibration_of_isTubeOver hM (continuous_projection h1 h2)
    (fun y => by
      by_cases hy : y ∈ range fun i => D.chart i 0
      · obtain ⟨i, rfl⟩ := hy
        exact ⟨_, h2 i 1⟩
      · exact ⟨_, h1 y hy 1⟩) fun x => by
      rcases D.cover.superset (mem_univ x) with ⟨⟨y, z⟩, hy, rfl⟩ | hm
      · obtain ⟨c, hc, rfl, hD⟩ := exists_disc hy.1
        exact ⟨0, 1, _, c, isTubeOver_trivialisation h1 h2 hc hD, h1 _ hy.1 z⟩
      · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hm
        exact ⟨_, _, _, _, isTubeOver_tube h1 h2 i, by rw [h2, root_zero]⟩
  exact ⟨Ψ, S, h1, h2, hS, hB⟩

include D in
/-- A manifold with a Seifert decomposition is connected. -/
theorem connectedSpace_of_decomposition : ConnectedSpace M.carrier := by
  obtain ⟨Ψ, S, h1, h2, hS, -⟩ := exists_seifertFibration D
  have hconn : ConnectedSpace (StandardCollar.surface D.genus).carrier :=
    inferInstanceAs (ConnectedSpace (HandlebodyProfile.Surface D.genus))
  have hΨ := continuous_projection h1 h2
  have hsurj : Function.Surjective Ψ := fun y => by
    by_cases hy : y ∈ range fun i => D.chart i 0
    · obtain ⟨i, rfl⟩ := hy
      exact ⟨_, h2 i 1⟩
    · exact ⟨_, h1 y hy 1⟩
  obtain ⟨x, -⟩ := hsurj (Classical.arbitrary _)
  refine connectedSpace_iff_connectedComponent.2 ⟨x, ?_⟩
  rw [← (hΨ.isClosedMap.isQuotientMap hΨ hsurj).isCoinducing.preimage_connectedComponent
    fun y => ?_, PreconnectedSpace.connectedComponent_eq_univ, preimage_univ]
  obtain ⟨x, rfl⟩ := hsurj y
  obtain ⟨f⟩ := S.isCircle _ (S.fibres.mem_classes x)
  have : IsConnected {m | S.fibres m x} :=
    isConnected_iff_connectedSpace.2 (f.symm.surjective.connectedSpace f.symm.continuous)
  exact (congrArg IsConnected (ext fun m => by rw [hS]; rfl)).mp this

/-- The centres of the charts are different. -/
private theorem injective_chart_zero : Function.Injective fun i => D.chart i 0 := fun i k h => by
  by_contra hne
  exact disjoint_left.1 (D.disjoint_chart hne) ⟨0, rfl⟩ ⟨0, h.symm⟩

/-- Two points lie on one circle of the product of a decomposition, or on one of its cores. -/
def OnOneCircle (x y : M.carrier) : Prop :=
  (∃ b ∉ range fun i => D.chart i 0, ∃ z w,
    x = D.trivialisation (b, z) ∧ y = D.trivialisation (b, w)) ∨
      ∃ i z w, x = D.tube i (z, 0) ∧ y = D.tube i (w, 0)

/-- **Seifert decompositions.**  Every Seifert decomposition of a closed oriented 3-manifold is a
Seifert fibration in the official sense, whose fibres are the circles of the product and the cores.
Its Seifert invariants are the slopes of the tubes of multiplicity at least two, with `b` the sum of
the others, over the orientable surface of the given genus; its Euler number is zero. -/
theorem exists_hasInvariants_decomposition :
    ∃ (S : SeifertFibration M.carrier) (I : SeifertSymbol),
      (∀ x y, S.fibres x y ↔ OnOneCircle D x y) ∧
      I = ⟨∑ i with D.p i = 1, D.q i, true, D.genus,
        ({i | D.p i ≠ 1} : Finset (Fin D.count)).val.map fun i => (D.p i, D.q i)⟩ ∧
      S.HasInvariants (Manifold.Orientation.ofOther M.orientation) I ∧
      Published3.Seifert.symbolEulerNumber I = 0 := by
  classical
  obtain ⟨Ψ, S, h1, h2, hS, ⟨B⟩⟩ := exists_seifertFibration D
  have hrel : ∀ x y, S.fibres x y ↔ Ψ x = Ψ y := fun x y => by rw [hS, Setoid.ker_def]
  have hF : ∀ x y, S.fibres x y ↔ OnOneCircle D x y := fun x y => by
    rw [hrel]
    refine ⟨fun h => ?_, ?_⟩
    · rcases D.cover.superset (mem_univ x) with ⟨⟨b, z⟩, hb, rfl⟩ | hx
      · rw [h1 b hb.1] at h
        rcases D.cover.superset (mem_univ y) with ⟨⟨b', w⟩, hb', rfl⟩ | hy
        · rw [h1 b' hb'.1] at h
          exact .inl ⟨b, hb.1, z, w, rfl, by rw [h]⟩
        · obtain ⟨i, w, rfl⟩ := mem_iUnion.1 hy
          exact absurd ⟨i, (h.trans (h2 i w)).symm⟩ hb.1
      · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hx
        rw [h2] at h
        rcases D.cover.superset (mem_univ y) with ⟨⟨b, w⟩, hb, rfl⟩ | hy
        · exact absurd ⟨i, h.trans (h1 b hb.1 w)⟩ hb.1
        · obtain ⟨k, w, rfl⟩ := mem_iUnion.1 hy
          exact .inr ⟨i, z, w, rfl, by rw [injective_chart_zero D (h.trans (h2 k w))]⟩
    · rintro (⟨b, hb, z, w, rfl, rfl⟩ | ⟨i, z, w, rfl, rfl⟩)
      · rw [h1 b hb, h1 b hb]
      · rw [h2, h2]
  have := connectedSpace_of_decomposition D
  have hΨ := continuous_projection h1 h2
  let o := Manifold.Orientation.ofOther M.orientation
  have hT := fun i => (isTubeOver_tube h1 h2 i).isTube hS
  have hpos : ∀ i, IsPositiveAt o (fun a => D.tube i (a.2, a.1)) (0, 1) := fun i =>
    isPositiveAt_of_isOrientedTube (D.isOrientedTube i)
  -- the section
  let Ψ' : Quotient S.fibres → (StandardCollar.surface D.genus).carrier :=
    Quotient.lift Ψ fun x y h => (hrel x y).1 h
  have hΨ' : Function.Injective Ψ' := fun a b => Quotient.inductionOn₂ a b fun x y h =>
    Quotient.sound ((hrel x y).2 h)
  have hΨc : Continuous Ψ' := hΨ.quotient_lift _
  let s : Quotient S.fibres → M.carrier := fun b => D.trivialisation (Ψ' b, 1)
  have hs : S.IsSectionOn univ (Ψ' ⁻¹' range fun i => D.chart i 0) s := by
    refine ⟨(finite_range _).preimage hΨ'.injOn, fun b hb => ?_, fun b hb => ?_⟩
    · obtain ⟨c, hc, hc0, hD⟩ := exists_disc hb.2
      have hg : ContinuousAt (fun y => D.trivialisation (y, 1)) (Ψ' b) := by
        rw [← hc0, ← hc.isOpenEmbedding.continuousAt_iff]
        exact ((isTubeOver_trivialisation h1 h2 hc hD).isOpenEmbedding.continuous.comp
          (Continuous.prodMk_left (1 : Circle))).continuousAt
      exact (hg.comp hΨc.continuousAt).continuousWithinAt
    · revert hb
      refine Quotient.inductionOn b fun x hx => Quotient.sound ((hrel _ _).2 (h1 _ hx.2 1))
  let e : Fin D.count ↪ Quotient S.fibres := ⟨fun i => S.fibreMk (D.tube i (1, 0)), fun i k h =>
    injective_chart_zero D ((h2 i 1).symm.trans ((congrArg Ψ' h).trans (h2 k 1)))⟩
  have hidx : ∀ i, S.sectionIndex o s (e i) = -D.q i := fun i => by
    obtain ⟨j, hj, hjφ, -⟩ := (hT i).exists_chart
    have hp := (D.p_pos i).ne'
    have hdet : D.a i * D.p i - -D.q i * -D.b i = 1 := by linear_combination D.det_eq_one i
    have hj0 : j 0 = e i := by
      rw [← (tubeProj_eq_zero_iff (p := -D.b i) hp (a := ((0 : ℂ), (1 : Circle)))).2 rfl, hjφ]
      rfl
    rw [← hj0]
    refine (SeifertFibration.IsTubeChart.hasIndex_of_model ⟨hT i, hj, hjφ⟩ (hpos i) hdet
      (eventually_nhdsWithin_of_forall fun v hv => ?_)).sectionIndex_eq
    have hv0 : v ≠ 0 := hv
    have hr : 0 < ‖v‖ ^ ((D.p i : ℝ)⁻¹) := Real.rpow_pos_of_pos (norm_pos_iff.2 hv0) _
    set δ := Jordan.dir v
    have hφ := D.tube_eq i (δ ^ (-D.q i)) (δ ^ D.a i) _ hr
    have hw : (δ ^ D.a i) ^ D.q i * (δ ^ (-D.q i)) ^ D.a i = 1 := by
      rw [← zpow_mul, ← zpow_mul, ← zpow_add, show D.a i * D.q i + -D.q i * D.a i = 0 by ring,
        zpow_zero]
    rw [hw] at hφ
    have hjv : j v = S.fibreMk (D.tube i (δ ^ (-D.q i), (‖v‖ ^ ((D.p i : ℝ)⁻¹) : ℝ) *
        ((δ ^ D.a i : Circle) : ℂ))) := by
      conv_lhs => rw [← tubeProj_tubeSectionPoint hp hdet hv0, hjφ]
      rfl
    rw [hjv]
    refine Eq.trans ?_ hφ.symm
    rw [hφ]
    exact congrArg (fun y => D.trivialisation (y, 1)) (h1 _ (chart_notMem i (mul_ne_zero
      (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _))) 1)
  -- the exceptional fibres
  have hreg : ∀ i, e i ∈ S.regularPart ↔ D.p i = 1 := fun i => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hne
      have := D.p_pos i
      refine ((hT i).toFibredTube one_pos).not_mem_regularPart (show 2 ≤ D.p i by omega) ?_
      convert h using 1
      exact congrArg S.fibreMk (congrArg (D.tube i) (Prod.ext rfl (by simp)))
    · have := hT i
      rw [h] at this
      exact this.mem_regularPart (0, 1)
  have hE : ∀ b, b ∈ S.regularPart ↔ b ∉ ({i | D.p i ≠ 1} : Finset (Fin D.count)).map e := by
    intro b
    obtain ⟨x, rfl⟩ := S.fibreMk_surjective b
    rcases D.cover.superset (mem_univ x) with ⟨⟨y, z⟩, hy, rfl⟩ | hm
    · obtain ⟨c, hc, rfl, hD⟩ := exists_disc hy.1
      refine iff_of_true (((isTubeOver_trivialisation h1 h2 hc hD).isTube hS).mem_regularPart
        (0, z)) fun h => ?_
      obtain ⟨i, -, hi⟩ := Finset.mem_map.1 h
      exact hy.1 ⟨i, (h2 i 1).symm.trans ((congrArg Ψ' hi).trans (h1 _ hy.1 z))⟩
    · obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hm
      have : S.fibreMk (D.tube i (z, 0)) = e i :=
        S.fibreMk_eq_iff.2 ((hF _ _).2 (.inr ⟨i, z, 1, rfl, rfl⟩))
      rw [this, hreg, Finset.mem_map' e]
      simp
  have hm : ∀ b ∈ ({i | D.p i ≠ 1} : Finset (Fin D.count)).map e, ∃ (p : ℤ)
      (φ : ℂ × Circle → M.carrier) (j : ℂ → Quotient S.fibres),
        S.IsTubeChart p (Function.extend e D.p 1 b) φ j ∧ j 0 = b := fun b hb => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hb
    obtain ⟨j, hj, hjφ, -⟩ := (hT i).exists_chart
    rw [e.injective.extend_apply]
    refine ⟨_, _, j, ⟨hT i, hj, hjφ⟩, ?_⟩
    rw [← (tubeProj_eq_zero_iff (p := -D.b i) (D.p_pos i).ne' (a := ((0 : ℂ), (1 : Circle)))).2 rfl,
      hjφ]
    rfl
  have hI := SeifertFibration.hasInvariants_of_isSectionOn (o := o) hE hm hs (ε := true)
    (g := D.genus) (by
      obtain ⟨f⟩ := Surface.nonempty_homeomorph_closedModel_standard D.genus
      exact Surface.isOfType_of_homeomorph_standard (B.trans f))
  have hsum : ∑ᶠ b ∈ S.regularPart, S.sectionIndex o s b = -∑ i with D.p i = 1, D.q i := by
    have hsupp : Function.support (indicator S.regularPart (S.sectionIndex o s)) ⊆
        (Finset.univ.map e : Finset (Quotient S.fibres)) := fun b hb => by
      have hb' : S.sectionIndex o s b ≠ 0 := fun h => hb (by simp [indicator_apply, h])
      obtain ⟨i, hi⟩ := SeifertFibration.support_sectionIndex_subset hs hb'
      exact Finset.mem_coe.2 (Finset.mem_map.2 ⟨i, Finset.mem_univ i, hΨ' ((h2 i 1).trans hi)⟩)
    rw [finsum_mem_def, finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_map, Finset.sum_filter,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [indicator_apply, hidx]
    simp only [hreg]
    split_ifs <;> simp
  refine ⟨S, _, hF, rfl, ?_, ?_⟩
  · convert hI using 1
    refine SeifertSymbol.ext ?_ rfl rfl ?_
    · exact (neg_eq_iff_eq_neg.2 hsum).symm
    · dsimp only
      rw [Finset.map_val, Multiset.map_map]
      refine Multiset.map_congr rfl fun i _ => ?_
      simp [hidx, e.injective.extend_apply]
  · have h0 := D.eulerNumber_eq_zero
    rw [← Finset.sum_filter_add_sum_filter_not _ fun i => D.p i = 1] at h0
    rw [Published3.Seifert.symbolEulerNumber, neg_eq_zero, ← h0, Multiset.map_map]
    push_cast
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => ?_) rfl
    rw [(Finset.mem_filter.1 hi).2, Nat.cast_one, div_one]

end Published2.Links.Seifert
