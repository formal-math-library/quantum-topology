/-
Good perturbations of a closed three-dimensional bifold.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Good
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Carry
import Canon.Lemmas.FurtherProofs.Orbifold.Official.BundleIso
import Canon.Lemmas.FurtherProofs.Orbifold.Official.GoodTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PerturbationTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TermBound
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TwinBundles
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Vertices
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Components
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Map

/-!
# Good perturbations of a bifold

Let the flat connections on all marked bundles over a closed bifold be irreducible over a region
where the lifts are defined, connected in each component.  Then there are good perturbations whose
marked loops lie in this region, and the critical connections are irreducible there too.

## Main results

* `FurtherProofs.Orbifold.Official.exists_isGoodUpTo_of_components`
* `FurtherProofs.Orbifold.Official.exists_isGoodUpTo`
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb GaugeAnalysis
open FurtherProofs.InstantonKnot (formMap)

noncomputable section

namespace FurtherProofs.Orbifold

/-- The curvature of a critical connection is the gradient of the perturbation, up to the sign. -/
private theorem SliceTerm.IsCritical.norm_curvatureForm_le {X : Type*} [TopologicalSpace X]
    [OrbifoldSpace (𝓡 3) X] [MeasurableSpace X] [BorelSpace X] {T : MetricFrame (𝓡 3) X 3}
    {F : QuaternionBundle T} {S : SliceTerm F} {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : S.IsCritical a) {x : X} (h : ‖S.toFun a x‖ ≤ 1 / 2) : ‖F.curvatureForm a x‖ ≤ 1 := by
  have h1 (i : Fin 3) : ‖F.curvature a (i + 1) (i + 2) x‖ = ‖S.toFun a x i‖ := by
    rw [eq_neg_of_add_eq_zero_left (ha.2 i x), norm_neg]
  have h2 (i j : Fin 3) : ‖F.curvature a i j x‖ = ‖F.curvature a j i x‖ := by
    rw [F.curvature_swap, norm_neg]
  have h3 (i : Fin 3) : ‖F.curvature a i i x‖ = 0 := by
    have h4 := eq_neg_iff_add_eq_zero.1 (F.curvature_swap a i i x)
    rwa [← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero, ← norm_eq_zero] at h4
  have h4 : ‖F.curvatureForm a x‖ ^ 2 = 2 * ‖S.toFun a x‖ ^ 2 := by
    have h5 : ‖F.curvature a 1 2 x‖ = _ := h1 0
    have h6 : ‖F.curvature a 2 0 x‖ = _ := h1 1
    have h7 : ‖F.curvature a 0 1 x‖ = _ := h1 2
    simp only [PiLp.norm_sq_eq_of_L2, QuaternionBundle.curvatureForm, Fin.sum_univ_three, h3,
      h2 1 0, h2 2 1, h2 0 2, h5, h6, h7]
    ring
  nlinarith [norm_nonneg (S.toFun a x), norm_nonneg (F.curvatureForm a x)]

namespace Official

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [CompactSpace M] [T2Space M] {K U w : Set M} {A : BifoldAtlas 3 (𝓡 3) M K} (g : BifoldMetric A)
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {R : Set M}

section Terms

variable {P : BifoldBundle A} {B : FrameOneForm A} (hB : P.IsConnection B)

/-- A connection as the reference connection. -/
private theorem exists_isBundleMap_add {a : Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : (quaternionBundle g ho hA hB).IsConnection a) :
    ∃ Φ, (quaternionBundle g ho hA hB).IsBundleMap (quaternionBundle g ho hA
      (isConnection_add_ofForm g ho hA hB ha)) (.refl (Bifold A)) Φ 1 a := by
  have h1 := isBundleMap_turn g ho hA hB (isConnection_add_ofForm g ho hA hB ha)
    (BifoldConnection.isBundleIso_refl P) (isConnection_add_ofForm g ho hA hB ha)
      (BifoldConnection.carries_refl _)
  rw [toForm_add_ofForm_sub g ho hA hB ha] at h1
  exact ⟨_, h1⟩

variable [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] (L : SpinLift P (U \ (K ∪ w)))

/-- Slice terms of perturbations which are small if the weights are. -/
private theorem exists_sliceTerm_le {N : CylinderDatum A U w → ℝ}
    (hN : ∀ D (Q : SliceTerm (quaternionBundle g ho hA hB)),
      (∀ a, (quaternionBundle g ho hA hB).IsConnection a →
        Q.function a = D.eval L (B + ofForm g hA P a)) →
          ∀ a, (quaternionBundle g ho hA hB).IsConnection a → ∀ x, ‖Q.toFun a x‖ ≤ N D)
    (π : List (ℝ × CylinderDatum A U w)) : ∃ Q : SliceTerm (quaternionBundle g ho hA hB),
      (∀ a, (quaternionBundle g ho hA hB).IsConnection a →
        Q.function a = Perturbation.eval π L (B + ofForm g hA P a)) ∧
          ∀ a, (quaternionBundle g ho hA hB).IsConnection a → ∀ x,
            ‖Q.toFun a x‖ ≤ (π.map fun t => |t.1| * N t.2).sum := by
  induction π with
  | nil => exact ⟨0, fun _ _ => rfl, fun a _ x => (norm_zero).le⟩
  | cons t π ih =>
    obtain ⟨S, -, hS⟩ := exists_sliceTerm_cylinder g ho hA hB L t.2
    obtain ⟨Q, hQ, hQ'⟩ := ih
    refine ⟨t.1 • S + Q, fun a ha => ?_, fun a ha x => ?_⟩
    · rw [SliceTerm.add_function, SliceTerm.smul_function, hS a ha, hQ a ha]
      exact (List.sum_cons ..).symm
    · rw [List.map_cons, List.sum_cons]
      refine (norm_add_le (t.1 • S.toFun a x) _).trans (add_le_add ?_ (hQ' a ha x))
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hN _ S hS a ha x) (abs_nonneg _)

end Terms

variable [MeasurableSpace M] [BorelSpace M] (hirr : ∀ c : MarkedConnection A U w,
  (0 : SliceTerm (quaternionBundle g ho hA c.isConnection)).IsCritical 0 →
    (quaternionBundle g ho hA c.isConnection).IsIrreducibleOver R 0)
include hirr

/-- The flat connections on all marked bundles. -/
private theorem isIrreducibleOver_of_isCritical (c : MarkedConnection A U w)
    {a : Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : (0 : SliceTerm (quaternionBundle g ho hA c.isConnection)).IsCritical a) :
    (quaternionBundle g ho hA c.isConnection).IsIrreducibleOver R a := by
  obtain ⟨Φ, h⟩ := exists_isBundleMap_add g ho hA c.isConnection ha.1
  have h1 (x : Bifold A) : a x = formMap 1 ((Φ x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      ((0 : Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) x) + a x := by
    rw [Pi.zero_apply, map_zero, zero_add]
  obtain ⟨G, hG, -, hc, -⟩ := h.exists_carry (S := 0) (S' := 0) fun _ _ _ _ _ => by rfl
  have h2 := isConnection_add_ofForm g ho hA c.isConnection ha.1
  have h3 : (0 : SliceTerm (quaternionBundle g ho hA h2)).IsCritical 0 :=
    (hG a 0).2 h1 ▸ (hc a).2 ha
  exact (h.isIrreducibleOver_iff h1).2 (hirr ⟨c.bundle, _, h2, c.spin, c.isMarking⟩ h3)

variable [IsManifold (𝓡 3) ∞ M]

/-- **Good perturbations exist** if the flat connections are irreducible over the region `R`, which
is connected in each component. -/
theorem exists_isGoodUpTo_of_components [Nonempty M] (hR : IsOpen R)
    (hR' : ∀ x, IsPreconnected (R ∩ connectedComponent x))
    (hR0 : ∀ x, (R ∩ connectedComponent x).Nonempty) (hRU : closure R ⊆ U \ (K ∪ w)) (k : ℤ) :
    ∃ π : List (ℝ × CylinderDatum A U w), IsGoodUpTo g π k ∧
      (∀ t ∈ π, ∀ j, t.2.marked j = true → ∀ τ y, ‖y‖ ≤ 1 → t.2.q j τ y ∈ R) ∧
        ∀ c : MarkedConnection A U w, c.form ∈ criticalForms g π c.spin →
          (quaternionBundle g ho hA c.isConnection).IsIrreducibleOver R 0 := by
  rcases isEmpty_or_nonempty (MarkedConnection A U w) with h0 | _
  · exact ⟨[], (Supplements.isGoodUpTo_iff_isGoodOver ho hA).2 h0.elim, by simp, h0.elim⟩
  have : SecondCountableTopology (Bifold A) := (OrbifoldSpace.isOpenQuotientMap_proj (𝓡 3)
    (Bifold A)).isQuotientMap.secondCountableTopology OrbifoldSpace.isOpenMap_proj
  let F (c : MarkedConnection A U w) := quaternionBundle g ho hA c.isConnection
  obtain ⟨O, o, e, s, hO, hs, hsF, hY⟩ := exists_twinBundle g ho hA hRU 1
  have hRO : ∀ z ∈ {y : O | y.1.1 ∈ R}, ((toRegular A).symm z.1 : M) ∈ U \ w := fun z hz =>
    ⟨(hRU (subset_closure hz)).1, fun h => (hRU (subset_closure hz)).2 (.inr h)⟩
  choose N hN using exists_norm_toFun_le (U := U) (w := w) g ho hA
  obtain ⟨C, hC⟩ := (metricFrame g ho hA).exists_isSobolevPiece_cylinder
  have hflat (Y : s) : ∀ a, (0 : SliceTerm Y.1.bundle).IsCritical a →
      Y.1.bundle.IsIrreducibleOver R a := by
    obtain ⟨c, hc⟩ := hsF Y.1 Y.2
    rw [hc]
    exact fun a => isIrreducibleOver_of_isCritical g ho hA hirr c
  have := hs.to_subtype
  obtain ⟨π₀, hπ, hgood⟩ := TwinBundle.exists_isGood_of_components hO hR hR' hR0 hflat
    (half_pos one_pos) (fun D => N (D.datum g ho hA hRO))
      (fun F => F.cylinder.imaginaryForms.isEmbedded hC) k
  let π : List (ℝ × CylinderDatum A U w) := π₀.map fun t => (4 * t.1, t.2.datum g ho hA hRO)
  have key (c : MarkedConnection A U w) (hc : c.form ∈ criticalForms g π c.spin) :
      ∃ S : SliceTerm (F c), IsTermOf g ho hA π c.spin c.isConnection S ∧ S.IsRegular ∧
        (∀ D ∈ S.smallInstantons ((F c).cylinder.imaginaryForms.isEmbedded hC) k,
          S.IsRegularWith ∅ D) ∧ (F c).IsIrreducibleOver R 0 := by
    obtain ⟨Q, hQ, hQ'⟩ := exists_sliceTerm_le g ho hA c.isConnection c.spin
      (fun D => hN D c.isConnection c.spin) π
    have hS := isTermOf_smul g ho hA π c.spin c.isConnection hQ
    have h1 : ((1 / 4 : ℝ) • Q).IsCritical 0 := by
      have h1 : toForm g hA (c.form - c.form) = 0 := by
        rw [sub_self]
        simpa using toForm_add g hA (0 : FrameOneForm A) 0
      exact h1 ▸ (isCritical_toForm_iff g ho hA c.isConnection hS c.isConnection).2 hc
    have h2 (x : Bifold A) : ‖((1 / 4 : ℝ) • Q).toFun 0 x‖ ≤ 1 / 2 := by
      have h2 : (π.map fun t => |t.1| * N t.2).sum =
          4 * (π₀.map fun t => |t.1| * N (t.2.datum g ho hA hRO)).sum := by
        rw [← List.sum_map_mul_left, List.map_map]
        exact congrArg List.sum (List.map_congr_left fun t _ => by simp [abs_mul, mul_assoc])
      have h3 := hQ' 0 QuaternionBundle.isConnection_zero x
      refine (norm_smul (1 / 4 : ℝ) (Q.toFun 0 x)).trans_le ?_
      rw [Real.norm_of_nonneg (by norm_num)]
      linarith
    obtain ⟨Y, hYs, Φ, b, h3, h4⟩ := hY c fun x => h1.norm_curvatureForm_le (h2 x)
    obtain ⟨S, hS'⟩ := Y.exists_isTerm π₀
    have h5 (a a') (ha : Y.bundle.IsConnection a) (ha' : (F c).IsConnection a')
        (h : ∀ x, a x = formMap 1 ((Φ x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a' x) + b x) :
        S.function a = ((1 / 4 : ℝ) • Q).function a' := by
      have h6 : Perturbation.eval π c.spin (c.form + ofForm g hA c.bundle a') =
          4 * (π₀.map fun t => t.1 * (t.2.datum g ho hA hRO).eval c.spin
            (c.form + ofForm g hA c.bundle a')).sum := by
        rw [← List.sum_map_mul_left]
        exact (congrArg List.sum List.map_map).trans
          (congrArg List.sum (List.map_congr_left fun t _ => mul_assoc _ _ _))
      rw [SliceTerm.smul_function, hQ a' ha', h6, ← mul_assoc, one_div, inv_mul_cancel₀ (by simp),
        one_mul]
      exact (hS'.function_eq ha).trans (congrArg List.sum (List.map_congr_left fun t _ =>
        congrArg (t.1 * ·) (h4 hRO t.2 a a' ha ha' h)))
    obtain ⟨h6, h7, h8⟩ := hgood ⟨Y, hYs⟩ S hS'
    refine ⟨_, hS, h3.isRegular h5 h6, h3.isRegularWith_empty h5 _ _ h8, ?_⟩
    have h9 (x : Bifold A) : b x = formMap 1 ((Φ x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
        ((0 : Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) x) + b x := by
      rw [Pi.zero_apply, map_zero, zero_add]
    obtain ⟨G, hG, -, hc', -⟩ := h3.exists_carry h5
    exact (h3.isIrreducibleOver_iff h9).1 (h7 b ((hc' b).1 (by rwa [(hG b 0).2 h9])))
  refine ⟨π, (Supplements.isGoodUpTo_iff_isGoodOver ho hA).2 fun c hc => ?_,
    fun t ht j hj τ y hy => ?_, fun c hc => ?_⟩
  · obtain ⟨S, h1, h2, h3, -⟩ := key c hc
    exact isNondegenerate_and_regularUpTo g ho hA c.isConnection h1 h2 _ h3 hc
  · obtain ⟨t, -, rfl⟩ := List.mem_map.1 ht
    obtain ⟨⟨l, i⟩, rfl⟩ := t.2.pair.surjective j
    obtain rfl : i = 1 := by simpa [TwinData.datum] using hj
    exact t.2.mem_q l τ y hy
  · obtain ⟨S, -, -, -, h⟩ := key c hc
    exact h

/-- **Good perturbations exist** if the flat connections are irreducible over the region `R`. -/
theorem exists_isGoodUpTo [ConnectedSpace M] (hR : IsOpen R) (hR' : IsPreconnected R)
    (hR0 : R.Nonempty) (hRU : closure R ⊆ U \ (K ∪ w)) (k : ℤ) :
    ∃ π : List (ℝ × CylinderDatum A U w), IsGoodUpTo g π k ∧
      (∀ t ∈ π, ∀ j, t.2.marked j = true → ∀ τ y, ‖y‖ ≤ 1 → t.2.q j τ y ∈ R) ∧
        ∀ c : MarkedConnection A U w, c.form ∈ criticalForms g π c.spin →
          (quaternionBundle g ho hA c.isConnection).IsIrreducibleOver R 0 :=
  have h (x : M) : R ∩ connectedComponent x = R := by
    rw [PreconnectedSpace.connectedComponent_eq_univ, inter_univ]
  exists_isGoodUpTo_of_components g ho hA hirr hR (fun x => (h x).symm ▸ hR')
    (fun x => (h x).symm ▸ hR0) hRU k

end Official

end FurtherProofs.Orbifold
