/-
The fibre of a map to the circle that turns at unit speed along a flow.
-/
import Canon.Lemmas.FurtherTheorems.FibredClass.Time
import Canon.Lemmas.CircleFibration.SmoothForward
import Canon.Lemmas.Manifold.FibreOrientation
import Canon.Lemmas.TwistedAlexander.Detection.KnotCondition
import Canon.Manifold3.ThurstonNorm.Proofs.FibreEuler
import Canon.Manifold3.ThurstonNorm.Proofs.SmoothFibration

/-!
# The fibre of a flow over the circle

Let a map from a compact oriented 3-manifold to the circle turn at unit speed along a smooth flow.
Its fibres are smooth orientable surfaces with boundary, and the flow at time one is a
diffeomorphism of each.  If the class of the map is onto the integers, the fibres are connected, and
if its norm is not zero, they have negative Euler characteristic.

## Main results

* `FurtherTheorems.FibredClass.exists_smooth_fibre`: the smooth fibre and its return map.
* `FurtherTheorems.FibredClass.exists_isOfType_fibre`: the topological type of the fibre.
-/

open Set Function Manifold3
open scoped Manifold ContDiff Real Topology

namespace FurtherTheorems.FibredClass

attribute [local instance] finrank_real_complex_fact'

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]

omit [T2Space N] [CompactSpace N] [IsManifold (𝓡∂ 3) ∞ N] in
/-- A map that turns at unit speed along a flow has a forward vector everywhere. -/
theorem exists_forward_of_flow {f : N → Circle}
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (f y : ℂ)) {Θ : ℝ → N → N}
    (hΘ : ContMDiff (𝓘(ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ fun p : ℝ × N => Θ p.1 p.2)
    (hΘ0 : ∀ x, Θ 0 x = x) (hΘf : ∀ t x, f (Θ t x) = f x * Circle.exp (2 * π * t)) (x : N) :
    ∃ X : EuclideanSpace ℝ (Fin 3), ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧
      0 < Circle.angularSpeed (𝓡∂ 3) f x X := by
  obtain ⟨X, h0, h1⟩ := Circle.angularSpeed_of_unit_curve (x := x) (hf.of_le (by simp))
    (c := fun t => Θ (t / (2 * π)) x) (by simp [hΘ0])
    ((hΘ.comp ((contDiff_id.div_const _).contMDiff.prodMk contMDiff_const)).mdifferentiableAt
      (by simp))
    (Filter.Eventually.of_forall fun t => by
      rw [hΘf, mul_div_cancel₀ _ Real.two_pi_pos.ne', mul_comm])
  exact ⟨X, h0, h1 ▸ one_pos⟩

omit [T2Space N] [CompactSpace N] in
/-- **Coordinates along the flow.**  Off the fibre opposite to the one over `b`, the time from that
fibre and its point on the same orbit are smooth. -/
theorem exists_flow_coordinates {f : N → Circle}
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (f y : ℂ)) {Θ : ℝ → N → N}
    (hΘ : ContMDiff (𝓘(ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ fun p : ℝ × N => Θ p.1 p.2)
    (hΘf : ∀ t x, f (Θ t x) = f x * Circle.exp (2 * π * t)) (b : Circle)
    [ChartedSpace (EuclideanHalfSpace 2) ↥(f ⁻¹' {b})]
    (hfac : ∀ (g : N → ↥(f ⁻¹' {b})) (O : Set N), IsOpen O →
      ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ (fun x => (g x : N)) O → ContMDiffOn (𝓡∂ 3) (𝓡∂ 2) ∞ g O) :
    ∃ (s : Circle → ℝ) (prj : N → ↥(f ⁻¹' {b})), ContMDiffOn (𝓡 1) 𝓘(ℝ) ∞ s {z | z ≠ -b} ∧
      ContMDiffOn (𝓡∂ 3) (𝓡∂ 2) ∞ prj (f ⁻¹' {z | z ≠ -b}) ∧
      (∀ z, b * Circle.exp (2 * π * s z) = z) ∧ (∀ x, (prj x : N) = Θ (-s (f x)) x) ∧
      ∀ t, |t| < 1 / 2 → s (b * Circle.exp (2 * π * t)) = t := by
  have hfs : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ f :=
    ContMDiff.codRestrict_sphere (n := 1) hf fun x => (f x).2
  have hid : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun z : Circle => (z : ℂ) := contMDiff_coe_sphere (n := 1)
  obtain ⟨τ, hτ, htime, hτs⟩ := exists_time hid (-b)
  have hexp : Circle.exp π = -1 := Circle.ext (by simp [Circle.coe_exp])
  obtain ⟨s, hs⟩ : ∃ s : Circle → ℝ, ∀ z, s z = τ z - 1 / 2 := ⟨_, fun _ => rfl⟩
  have hturn : ∀ t : ℝ, b * Circle.exp (2 * π * t) = -b * Circle.exp (2 * π * (t + 1 / 2)) :=
    fun t => by
      rw [show 2 * π * (t + 1 / 2) = 2 * π * t + π by ring, Circle.exp_add, hexp]
      simp
  have hsb : ∀ z, b * Circle.exp (2 * π * s z) = z := fun z => by
    rw [hturn, hs, sub_add_cancel]
    exact (hτ z).2.2.symm
  have hss : ContMDiffOn (𝓡 1) 𝓘(ℝ) ∞ s {z | z ≠ -b} :=
    (hτs.sub contMDiffOn_const).congr fun z _ => hs z
  refine ⟨s, fun x => ⟨Θ (-s (f x)) x, ?_⟩, hss,
    hfac _ _ (isOpen_ne.preimage hfs.continuous) (hΘ.comp_contMDiffOn
      ((hss.comp hfs.contMDiffOn fun _ h => h).neg.prodMk contMDiffOn_id)), hsb, fun _ => rfl,
    fun t ht => ?_⟩
  · rw [mem_preimage, hΘf, mem_singleton_iff]
    nth_rw 1 [← hsb (f x)]
    rw [mul_assoc, ← Circle.exp_add]
    simp
  · obtain ⟨h1, h2⟩ := abs_lt.1 ht
    rw [hs, htime _ (t + 1 / 2) (by linarith) (by linarith) (hturn t), add_sub_cancel_right]

omit [T2Space N] [CompactSpace N] in
/-- **The smooth fibre.**  If a map to the circle turns at unit speed along a smooth flow, each of
its fibres is a smooth orientable surface, on which the flow at time one is a diffeomorphism. -/
theorem exists_smooth_fibre (o : Manifold.Orientation (𝓡∂ 3) N) {f : N → Circle}
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (f y : ℂ)) {Θ : ℝ → N → N}
    (hΘ : ContMDiff (𝓘(ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ fun p : ℝ × N => Θ p.1 p.2)
    (hΘ0 : ∀ x, Θ 0 x = x) (hΘadd : ∀ s t x, Θ (s + t) x = Θ s (Θ t x))
    (hΘf : ∀ t x, f (Θ t x) = f x * Circle.exp (2 * π * t)) (b : Circle) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 2) ↥(f ⁻¹' {b}))
      (_ : IsManifold (𝓡∂ 2) ∞ ↥(f ⁻¹' {b})),
      ContMDiff (𝓡∂ 2) (𝓡∂ 3) ∞ (Subtype.val : ↥(f ⁻¹' {b}) → N) ∧
      (∀ (g : N → ↥(f ⁻¹' {b})) (O : Set N), IsOpen O →
        ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ (fun x => (g x : N)) O → ContMDiffOn (𝓡∂ 3) (𝓡∂ 2) ∞ g O) ∧
      Nonempty (Manifold.Orientation (𝓡∂ 2) ↥(f ⁻¹' {b})) ∧
      ∃ h : ↥(f ⁻¹' {b}) ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ ↥(f ⁻¹' {b}), ∀ z, (h z : N) = Θ 1 z := by
  have hfs : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ f :=
    ContMDiff.codRestrict_sphere (n := 1) hf fun x => (f x).2
  obtain ⟨cs, hM, hι, hfac⟩ := (Circle.isSmoothTwoSidedSurface_fibre hf b fun x _ =>
    (exists_forward_of_flow hf hΘ hΘ0 hΘf x).imp fun X h => ⟨h.1, h.2.ne'⟩).exists_smoothAtlas
  obtain ⟨s, prj, hss, hprj, hsb, hprjΘ, hs⟩ := exists_flow_coordinates hf hΘ hΘf b hfac
  have hs0 : s b = 0 := by simpa using hs 0 (by norm_num)
  have hprjS : ∀ x, f x = b → (prj x : N) = x := fun x hx => by
    rw [hprjΘ, hx, hs0, neg_zero, hΘ0]
  have hb : b ≠ -b := fun h => Circle.coe_ne_zero b (self_eq_neg.1 (Circle.ext_iff.1 h))
  refine ⟨cs, hM, hι, hfac, ?_, ?_⟩
  · have hfp : ∀ p : Circle × ↥(f ⁻¹' {b}), f (Θ (s p.1) p.2) = p.1 := fun p => by
      rw [hΘf, p.2.2, hsb]
    have hinv : ContMDiffOn ((𝓡 1).prod (𝓡∂ 2)) (𝓡∂ 3) ∞
        (fun p : Circle × ↥(f ⁻¹' {b}) => Θ (s p.1) p.2) ({z | z ≠ -b} ×ˢ univ) :=
      hΘ.comp_contMDiffOn ((hss.comp contMDiffOn_fst fun p hp => hp.1).prodMk
        (hι.comp contMDiff_snd).contMDiffOn)
    let e : Bundle.Trivialization ↥(f ⁻¹' {b}) f :=
      { toFun := fun x => (f x, prj x)
        invFun := fun p => Θ (s p.1) p.2
        source := f ⁻¹' {z | z ≠ -b}
        target := {z | z ≠ -b} ×ˢ univ
        map_source' := fun x hx => ⟨hx, mem_univ _⟩
        map_target' := fun p hp => show f _ ≠ -b from (hfp p).symm ▸ hp.1
        left_inv' := fun x _ => by rw [hprjΘ, ← hΘadd, add_neg_cancel, hΘ0]
        right_inv' := fun p _ => Prod.ext (hfp p) <| Subtype.ext <| by
          rw [hprjΘ, hfp, ← hΘadd, neg_add_cancel, hΘ0]
        open_source := isOpen_ne.preimage hfs.continuous
        open_target := isOpen_ne.prod isOpen_univ
        continuousOn_toFun := hfs.continuous.continuousOn.prodMk hprj.continuousOn
        continuousOn_invFun := hinv.continuousOn
        baseSet := {z | z ≠ -b}
        open_baseSet := isOpen_ne
        source_eq := rfl
        target_eq := rfl
        proj_toFun := fun _ _ => rfl }
    exact Manifold.nonempty_orientation_fibre_of_trivialization o e ⟨b, hb⟩
      ((hfs.contMDiffOn.prodMk hprj).of_le (by simp)) (hinv.of_le (by simp))
  · have hcoe : ∀ (t : ℝ) (z : ↥(f ⁻¹' {b})), Circle.exp (2 * π * t) = 1 →
        (prj (Θ t z) : N) = Θ t z := fun t z ht => hprjS _ (by rw [hΘf, z.2, ht, mul_one])
    have hsm : ∀ t : ℝ, Circle.exp (2 * π * t) = 1 →
        ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ fun z : ↥(f ⁻¹' {b}) => prj (Θ t z) := fun t ht =>
      hprj.comp_contMDiff (hΘ.comp (contMDiff_const.prodMk hι)) fun z => by
        rw [mem_preimage, hΘf, z.2, ht, mul_one]
        exact hb
    have h1 : Circle.exp (2 * π * 1) = 1 := by simp
    have h2 : Circle.exp (2 * π * -1) = 1 := by simp
    exact ⟨⟨⟨fun z => prj (Θ 1 z), fun z => prj (Θ (-1) z), fun z => Subtype.ext (by
      rw [hcoe _ _ h2, hcoe _ _ h1, ← hΘadd, neg_add_cancel, hΘ0]), fun z => Subtype.ext (by
      rw [hcoe _ _ h1, hcoe _ _ h2, ← hΘadd, add_neg_cancel, hΘ0])⟩, hsm 1 h1, hsm _ h2⟩,
      fun z => hcoe 1 z h1⟩

/-- **The type of the fibre.**  If a map that turns at unit speed along a smooth flow induces a
surjective class whose norm is not zero, its fibres are connected surfaces of one type, of negative
Euler characteristic. -/
theorem exists_isOfType_fibre [ConnectedSpace N] (o : Manifold.Orientation (𝓡∂ 3) N)
    {f : C(N, Circle)} (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (f y : ℂ)) {Θ : ℝ → N → N}
    (hΘ : ContMDiff (𝓘(ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ fun p : ℝ × N => Θ p.1 p.2)
    (hΘ0 : ∀ x, Θ 0 x = x) (hΘf : ∀ t x, f (Θ t x) = f x * Circle.exp (2 * π * t)) {x₀ : N}
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} (hφ : Surjective φ)
    (hfφ : ∀ γ, Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ)
    (hnorm : thurstonNormOfHom φ ≠ 0) (b : Circle) :
    ConnectedSpace ↥(f ⁻¹' {b}) ∧
      ∃ g n, Surface.IsOfType ↥(f ⁻¹' {b}) g n 0 ∧ 2 < 2 * g + n := by
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) N
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨v, hv, htan, hpos⟩ := Circle.exists_field_angularSpeed_pos hf
    (exists_forward_of_flow hf hΘ hΘ0 hΘf)
  have htriv := Circle.exists_trivialization_of_angularSpeed_pos hf hv htan hpos
  obtain ⟨Φ, h, hΦ⟩ := Topology.CircleBundle.exists_isUnwrapping f htriv x₀
  obtain ⟨hcard, -, -⟩ := Topology.CircleBundle.card_connectedComponents_fibre f hΦ hfφ
    (Circle.ne_one_of_trivializations f htriv hfφ)
  rw [TwistedAlexanderB.divisibility_eq_one_of_surjective φ hφ] at hcard
  have hsub : Subsingleton (ConnectedComponents ↥(f ⁻¹' {f x₀})) :=
    (Nat.card_eq_one_iff_unique.1 hcard).1
  have hconn : connectedComponentIn (f ⁻¹' {f x₀}) x₀ = f ⁻¹' {f x₀} := by
    refine (connectedComponentIn_subset _ _).antisymm fun y hy => ?_
    rw [connectedComponentIn_eq_image (F := f ⁻¹' {f x₀}) (x := x₀) rfl]
    exact ⟨⟨y, hy⟩, ConnectedComponents.coe_eq_coe'.1 (Subsingleton.elim _ _), rfl⟩
  have : ConnectedSpace ↥(f ⁻¹' {f x₀}) :=
    isConnected_iff_connectedSpace.1 (hconn ▸ isConnected_connectedComponentIn_iff.2 rfl)
  obtain ⟨d, g, n, C, -, -, -, -, hC, hd⟩ := exists_fibre_pieces o hf hv htan hpos hfφ
  obtain ⟨e⟩ := Circle.nonempty_homeomorph_fibre_of_angularSpeed_pos hf hv htan hpos (f x₀) b
  refine ⟨e.surjective.connectedSpace e.continuous, g, n,
    hC.of_homeomorph ((Homeomorph.setCongr hconn).trans e), ?_⟩
  by_contra! h
  exact hnorm (by rw [hd, Surface.chiMinusOfType, Nat.sub_eq_zero_of_le h, mul_zero, Nat.cast_zero])

end FurtherTheorems.FibredClass
