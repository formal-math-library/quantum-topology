/-
Integration over spaces glued from orbifolds.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.ComponentIntegral
import Canon.Lemmas.GromovWitten.FixedMaps.QuotientIntegral

/-!
# Integration over a space glued from orbifolds

A compact Hausdorff space `F` is covered by the images of open maps `q i : M i → F` from finitely
many compact connected orbifolds.  Two points of `M i` have the same image exactly when an element
of a finite group `G i` carries one to the other.  Then the images are the components of `F`, and
these are the quotients of the `M i` by the groups.  So `F` is an orbifold whose components may have
different dimensions, and the integral over `F` is a sum of integrals over the `M i`.

## Main definitions

* `GromovWitten.FixedMaps.IsGluedIntegral`: integration over `F`.

## Main results

* `GromovWitten.FixedMaps.existsUnique_isGluedIntegral`
* `GromovWitten.FixedMaps.IsGluedIntegral.apply_eq`: the integral as a sum.
-/

open Filter Function MulAction Set StableMappingClass.Moduli Topology

universe u

noncomputable section

namespace GromovWitten.FixedMaps

variable {I : Type} {F : Type u} [TopologicalSpace F] [T2Space F] {M : I → Type u}
  [∀ i, TopologicalSpace (M i)] {D : I → ℕ} {q : ∀ i, C(M i, F)}

/-- The functional `J` is **integration over the orbifold `F`**, which is glued from the orbifolds
`M i` by the maps `q i` and whose points have the weights `a`.  The components of `F` have atlases
with these weights.  Their charts at the point `q i x` are the chart of `M i` at `x` in holomorphic
coordinates, followed by `q i`.  And `J` is the sum of the integrals over the components. -/
def IsGluedIntegral [CompactSpace F] (chart : ∀ i, M i → OrbifoldChart (D i) (M i))
    (q : ∀ i, C(M i, F)) (a : F → ℕ) (J : ComplexCohomology F →ₗ[ℂ] ℂ) : Prop :=
  ∃ (d : ConnectedComponents F → ℕ) (chart' : ∀ c, {p : F // ConnectedComponents.mk p = c} →
      OrbifoldChart (d c) {p : F // ConnectedComponents.mk p = c})
    (h : ∀ c, IsOrbifoldAtlas (fun p => a p.1) (chart' c)),
    (∀ c i x (hx : .mk (q i x) = c), d c = D i ∧ ∃ φ : (Fin (d c) → ℂ) → Fin (D i) → ℂ, φ 0 = 0 ∧
      (∀ᶠ v in 𝓝 0, DifferentiableAt ℂ φ v) ∧
        ∀ᶠ v in 𝓝 0, ((chart' c ⟨q i x, hx⟩).toFun v).1 = q i ((chart i x).toFun (φ v))) ∧
    J = ∑ᶠ c, (h c).integral ∘ₗ
      (ComplexCohomology.pullback ⟨Subtype.val, continuous_subtype_val⟩).toLinearMap

/-- It is an integral of an orbifold with these weights. -/
theorem IsGluedIntegral.isOrbifoldIntegral [CompactSpace F]
    {chart : ∀ i, M i → OrbifoldChart (D i) (M i)} {a : F → ℕ} {J : ComplexCohomology F →ₗ[ℂ] ℂ}
    (hJ : IsGluedIntegral chart q a J) : IsOrbifoldIntegral a J := by
  obtain ⟨d, chart', h, -, hJ⟩ := hJ
  exact ⟨d, chart', h, hJ⟩

variable [∀ i, CompactSpace (M i)] [∀ i, ConnectedSpace (M i)]

/-- The images of the maps are the components of the glued space. -/
theorem mk_eq_mk_apply_iff (hqo : ∀ i, IsOpenMap (q i)) {i : I} {x : M i} {p : F} :
    ConnectedComponents.mk p = .mk (q i x) ↔ p ∈ range (q i) :=
  ⟨fun hp => IsClopen.connectedComponent_subset ⟨(isCompact_range (q i).continuous).isClosed,
    (hqo i).isOpen_range⟩ (mem_range_self x) (ConnectedComponents.coe_eq_coe'.1 hp), by
    rintro ⟨y, rfl⟩
    exact ConnectedComponents.coe_eq_coe'.2 ((isPreconnected_range (q i).continuous
      ).subset_connectedComponent (mem_range_self x) (mem_range_self y))⟩

variable [Finite I] [CompactSpace F] [∀ i, T2Space (M i)] {weight : ∀ i, M i → ℕ}
  {chart : ∀ i, M i → OrbifoldChart (D i) (M i)} {G : I → Type} [∀ i, Group (G i)]
  [∀ i, Finite (G i)] [∀ i, MulAction (G i) (M i)]

/-- The integral over the component of `q i x` is that over `M i`, divided by the order of the
group. -/
theorem integral_component_eq {X Y : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    {d d' : ℕ} (hd : d' = d) {weight : X → ℕ} {chart : X → OrbifoldChart d X}
    (h : IsOrbifoldAtlas weight chart) {S : Type} [Group S] [Finite S] [MulAction S X]
    {weight' : Y → ℕ} {chart' : Y → OrbifoldChart d' Y} (h' : IsOrbifoldAtlas weight' chart')
    {q : C(X, Y)} (hq : ∀ a b, q a = q b ↔ ∃ s : S, s • a = b) (hq' : Surjective q)
    (hw : ∀ x, weight' (q x) = Nat.card (stabilizer S x) * weight x)
    (hlift : ∀ x, ∃ φ : (Fin d' → ℂ) → Fin d → ℂ, φ 0 = 0 ∧ (∀ᶠ v in 𝓝 0, DifferentiableAt ℂ φ v) ∧
      ∀ᶠ v in 𝓝 0, (chart' (q x)).toFun v = q ((chart x).toFun (φ v))) :
    h'.integral =
      (Nat.card S : ℂ)⁻¹ • h.integral ∘ₗ (ComplexCohomology.pullback q).toLinearMap := by
  subst hd
  exact h.integral_eq_smul_pullback h' hq hq' hw hlift

/-- **The integral over a glued space as a sum.**  Every component counts once: `M i` is divided by
the order of its group and by the number of the `M j` with the same image. -/
theorem IsGluedIntegral.apply_eq {a : F → ℕ} {J : ComplexCohomology F →ₗ[ℂ] ℂ}
    (hJ : IsGluedIntegral chart q a J) (h : ∀ i, IsOrbifoldAtlas (weight i) (chart i))
    (hqo : ∀ i, IsOpenMap (q i)) (hsurj : ∀ p, ∃ i x, q i x = p)
    (hq : ∀ i x y, q i x = q i y ↔ ∃ s : G i, s • x = y)
    (ha : ∀ i x, a (q i x) = Nat.card (stabilizer (G i) x) * weight i x)
    (z : ComplexCohomology F) : J z =
      ∑ᶠ i, (Nat.card {j // ∃ x y, q i x = q j y} * Nat.card (G i) : ℂ)⁻¹ *
        (h i).integral (ComplexCohomology.pullback (q i) z) := by
  classical
  obtain ⟨d, chart', h', hl, rfl⟩ := hJ
  have x₀ i : M i := Classical.arbitrary _
  let c (i : I) : ConnectedComponents F := .mk (q i (x₀ i))
  have hc {i} (y : M i) : ConnectedComponents.mk (q i y) = c i :=
    (mk_eq_mk_apply_iff hqo).2 (mem_range_self y)
  have key {i k} (hi : c i = k) : (h' k).integral
      (ComplexCohomology.pullback ⟨Subtype.val, continuous_subtype_val⟩ z) =
        (Nat.card (G i) : ℂ)⁻¹ * (h i).integral (ComplexCohomology.pullback (q i) z) := by
    subst hi
    let r : C(M i, {p : F // ConnectedComponents.mk p = c i}) :=
      ⟨fun y => ⟨q i y, hc y⟩, (q i).continuous.subtype_mk _⟩
    rw [integral_component_eq (hl _ i (x₀ i) rfl).1 (h i) (h' (c i)) (q := r)
      (fun y z => Subtype.ext_iff.trans (hq i y z))
      (fun p => ((mk_eq_mk_apply_iff hqo).1 p.2).imp fun _ => Subtype.ext) (fun y => ha i y)
      fun y => (hl _ i y (hc y)).2.imp fun φ hφ =>
        ⟨hφ.1, hφ.2.1, hφ.2.2.mono fun _ hv => Subtype.ext hv⟩]
    exact congrArg (fun t => _ * (h i).integral t)
      (AlgebraicTopology.singularCohomologyRingMap_map ℂ _ _ _)
  have hcc {i j} : (∃ x y, q i x = q j y) ↔ c j = c i := by
    refine ⟨fun ⟨x, y, hxy⟩ => ?_, fun hij => ?_⟩
    · exact (hc y).symm.trans ((congrArg ConnectedComponents.mk hxy.symm).trans (hc x))
    · obtain ⟨x, hx⟩ := (mk_eq_mk_apply_iff hqo).1 hij
      exact ⟨x, _, hx⟩
  have hcs : Surjective c := fun k => by
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe k
    obtain ⟨i, x, rfl⟩ := hsurj p
    exact ⟨i, (hc x).symm⟩
  have := Finite.of_surjective c hcs
  have := Fintype.ofFinite I
  have := Fintype.ofFinite (ConnectedComponents F)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, LinearMap.sum_apply,
    ← Fintype.sum_fiberwise c]
  refine Finset.sum_congr rfl fun k _ => ?_
  obtain ⟨i, rfl⟩ := hcs k
  have h1 (j : {j // c j = c i}) :
      (Nat.card {j' // ∃ x y, q j.1 x = q j' y} * Nat.card (G j) : ℂ)⁻¹ *
        (h j).integral (ComplexCohomology.pullback (q j) z) =
      (Nat.card {j // c j = c i} : ℂ)⁻¹ * (h' (c i)).integral
        (ComplexCohomology.pullback ⟨Subtype.val, continuous_subtype_val⟩ z) := by
    rw [key j.2, mul_inv, mul_assoc]
    refine congrArg (fun n : ℕ => (n : ℂ)⁻¹ * _)
      (Nat.card_congr (Equiv.subtypeEquivRight fun j' => ?_))
    rw [hcc, j.2]
  have : Nonempty {j // c j = c i} := ⟨⟨i, rfl⟩⟩
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2
      Nat.card_pos.ne')]
  rfl

/-- **Integration over a glued space** exists and is unique, if the `M i` with the same image are
isomorphic. -/
theorem existsUnique_isGluedIntegral [∀ i, ContinuousConstSMul (G i) (M i)] {a : F → ℕ}
    (h : ∀ i, IsOrbifoldAtlas (weight i) (chart i))
    (hlift : ∀ i (s : G i) x, ∃ φ, (chart i x).IsLift (chart i (s • x)) (s • ·) φ)
    (hqo : ∀ i, IsOpenMap (q i)) (hsurj : ∀ p, ∃ i x, q i x = p)
    (hq : ∀ i x y, q i x = q i y ↔ ∃ s : G i, s • x = y)
    (ha : ∀ i x, a (q i x) = Nat.card (stabilizer (G i) x) * weight i x)
    (hij : ∀ i j x y, q i x = q j y → D i = D j ∧ ∃ f : M i → M j, Surjective f ∧
      ∀ x, q j (f x) = q i x ∧ ∃ φ, (chart i x).IsLift (chart j (f x)) f φ) :
    ∃! J : ComplexCohomology F →ₗ[ℂ] ℂ, IsGluedIntegral chart q a J := by
  have hw i (s : G i) x : weight i (s • x) = weight i x := by
    have h1 := ha i (s • x)
    rw [← (hq i x _).2 ⟨s, rfl⟩, ha,
      Nat.card_congr (stabilizerEquivStabilizer (rfl : s • x = s • x)).toEquiv] at h1
    exact (Nat.eq_of_mul_eq_mul_left Nat.card_pos h1).symm
  have key (c : ConnectedComponents F) : ∃ (d : ℕ) (chart' : {p : F // .mk p = c} →
      OrbifoldChart d {p : F // .mk p = c}), IsOrbifoldAtlas (fun p => a p.1) chart' ∧
      ∀ i x (hx : .mk (q i x) = c), d = D i ∧ ∃ φ : (Fin d → ℂ) → Fin (D i) → ℂ, φ 0 = 0 ∧
        (∀ᶠ v in 𝓝 0, DifferentiableAt ℂ φ v) ∧
          ∀ᶠ v in 𝓝 0, ((chart' ⟨q i x, hx⟩).toFun v).1 = q i ((chart i x).toFun (φ v)) := by
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨i, x, rfl⟩ := hsurj p
    let r : M i → {p : F // ConnectedComponents.mk p = .mk (q i x)} :=
      fun y => ⟨q i y, (mk_eq_mk_apply_iff hqo).2 (mem_range_self y)⟩
    have hr : Surjective r := fun p => ((mk_eq_mk_apply_iff hqo).1 p.2).imp fun _ => Subtype.ext
    obtain ⟨weight', chart', h', hw', hc⟩ := (h i).exists_quotient (hw i) (hlift i) (q := r)
      ((q i).continuous.subtype_mk _) ((hqo i).subtype_mk _) hr
      fun y z => Subtype.ext_iff.trans (hq i y z)
    obtain rfl : weight' = fun p => a p.1 :=
      funext (hr.forall.2 fun y => (hw' y).trans (ha i y).symm)
    refine ⟨_, chart', h', fun j y hy => ?_⟩
    obtain ⟨x', hx'⟩ := (mk_eq_mk_apply_iff hqo).1 hy
    obtain ⟨hD, f, hf, hfq⟩ := hij i j x' y hx'
    obtain ⟨x', rfl⟩ := hf y
    obtain ⟨hx', φ, hφ⟩ := hfq x'
    obtain ⟨c₁, -, ⟨ψ, hψ⟩, -, -, hcq⟩ := hc x'
    refine ⟨hD, φ ∘ ψ, (congrArg φ hψ.map_zero).trans hφ.map_zero, ?_, ?_⟩
    · filter_upwards [hψ.tendsto.eventually hφ.differentiableAt, hψ.differentiableAt] with v h1 h2
      exact h1.comp v h2
    · filter_upwards [hψ.tendsto.eventually hφ.apply_eq, hψ.apply_eq] with v h1 h2
      have h3 : (⟨q j (f x'), hy⟩ : {p : F // ConnectedComponents.mk p = .mk (q i x)}) = r x' :=
        Subtype.ext hx'
      rw [h3, hcq]
      change q i (c₁.toFun v) = _
      rw [comp_apply, h1, (hfq _).1, h2]
      rfl
  choose d chart' h' hl using key
  have hJ : IsGluedIntegral chart q a _ := ⟨d, chart', h', hl, rfl⟩
  exact ⟨_, hJ, fun J' hJ' => LinearMap.ext fun z => (hJ'.apply_eq h hqo hsurj hq ha z).trans
    (hJ.apply_eq h hqo hsurj hq ha z).symm⟩

end GromovWitten.FixedMaps
