/-
Products of finitely many orbifolds, and orbifolds with a finite group that acts trivially.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Multiplicity.OrientationIntegral

/-!
# The orbifold class of a finite product

The products of the charts of finitely many orbifolds are an atlas of the product of the spaces.  A
point of the product has the product of the weights, and the integral of the product takes on cross
products of classes the product of their integrals.

Every group of an orbifold can be enlarged by a finite group `K` that acts trivially.  Then all
weights are multiplied by the order of `K`, and the integral is divided by it.

## Main definitions

* `StableMappingClass.Moduli.OrbifoldChart.pi`: the product of charts.
* `StableMappingClass.Moduli.OrbifoldChart.enlarge`: the chart with a larger group.

## Main results

* `StableMappingClass.Moduli.IsOrbifoldAtlas.pi`, `IsOrbifoldAtlas.enlarge`: the atlases.
* `StableMappingClass.Moduli.IsOrbifoldAtlas.integral_mapHomeomorph_enlarge`: the integral for
  larger groups.
* `StableMappingClass.Moduli.IsOrbifoldAtlas.integratesCrossProducts_integral_pi`: the integral over
  a product.
-/

open AlgebraicTopology Set Metric
open StableMappingClass.Recon
open ModuliIntersectionData (IntegratesCrossProducts)

universe u

noncomputable section

namespace StableMappingClass.Moduli

section Pi

variable {N : ℕ} {e : Fin N → ℕ} {Z : Fin N → Type u} [∀ i, TopologicalSpace (Z i)]

/-- Coordinates of a sum as families of coordinates. -/
def piCoord (e : Fin N → ℕ) : (Fin (∑ i, e i) → ℂ) ≃L[ℂ] ∀ i, Fin (e i) → ℂ :=
  ((LinearEquiv.funCongrLeft ℂ ℂ finSigmaFinEquiv).trans
    (LinearEquiv.piCurry ℂ fun _ _ => ℂ)).toContinuousLinearEquiv

/-- The product of finitely many charts. -/
def OrbifoldChart.pi (c : ∀ i, OrbifoldChart (e i) (Z i)) :
    OrbifoldChart (∑ i, e i) (∀ i, Z i) where
  G := ∀ i, (c i).G
  act :=
    { toFun := fun γ => ((piCoord e).trans
        (ContinuousLinearEquiv.piCongrRight fun i => (c i).act (γ i))).trans (piCoord e).symm
      map_one' := ContinuousLinearEquiv.ext (funext fun v => by
        simp only [Pi.one_apply, map_one]
        exact (piCoord e).symm_apply_apply v)
      map_mul' := fun γ γ' => ContinuousLinearEquiv.ext (funext fun v => by
        simp only [Pi.mul_apply, map_mul]
        exact congrArg (piCoord e).symm (funext fun i => congrArg ((c i).act (γ i))
          (congrFun ((piCoord e).apply_symm_apply fun i => (c i).act (γ' i) (piCoord e v i))
            i).symm)) }
  source := piCoord e ⁻¹' univ.pi fun i => (c i).source
  isOpen_source := (isOpen_set_pi finite_univ fun i _ => (c i).isOpen_source).preimage
    (piCoord e).continuous
  convex_source := (convex_pi fun i _ => (c i).convex_source).linear_preimage
    ((piCoord e).toLinearEquiv.toLinearMap.restrictScalars ℝ)
  zero_mem i _ := by simpa using (c i).zero_mem
  act_mem γ v hv i _ := by simpa using (c i).act_mem (γ i) _ (hv i trivial)
  toFun v i := (c i).toFun (piCoord e v i)
  continuousOn := continuousOn_pi.2 fun i => (c i).continuousOn.comp
    ((continuous_apply i).comp (piCoord e).continuous).continuousOn fun _ hv => hv i trivial
  isOpen_image U hU hUo := by
    refine isOpen_iff_forall_mem_open.2 ?_
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨A, hA, hAU⟩ := isOpen_pi_iff'.1 (hUo.preimage (piCoord e).symm.continuous)
      (piCoord e v) (by rwa [mem_preimage, ContinuousLinearEquiv.symm_apply_apply])
    refine ⟨univ.pi fun i => (c i).toFun '' (A i ∩ (c i).source), fun x hx => ?_,
      isOpen_set_pi finite_univ fun i _ => (c i).isOpen_image _ inter_subset_right
        ((hA i).1.inter (c i).isOpen_source),
      fun i _ => mem_image_of_mem _ ⟨(hA i).2, hU hv i trivial⟩⟩
    choose a ha hax using fun i => hx i trivial
    exact ⟨(piCoord e).symm a, hAU fun i _ => (ha i).1, funext fun i => by simpa using hax i⟩
  eq_iff v hv w hw := by
    rw [funext_iff]
    simp only [(c _).eq_iff _ (hv _ trivial) _ (hw _ trivial), Classical.skolem]
    refine exists_congr fun γ => ?_
    exact (funext_iff (f := fun i => (c i).act (γ i) (piCoord e v i))).symm.trans
      ((piCoord e).symm_apply_eq).symm

/-- The stabiliser in a product of charts. -/
theorem OrbifoldChart.stabilizerCard_pi (c : ∀ i, OrbifoldChart (e i) (Z i))
    (v : Fin (∑ i, e i) → ℂ) :
    (OrbifoldChart.pi c).stabilizerCard v = ∏ i, (c i).stabilizerCard (piCoord e v i) := by
  simp only [OrbifoldChart.stabilizerCard]
  rw [← Nat.card_pi]
  refine Nat.card_congr ((Equiv.subtypeEquivRight fun γ => ?_).trans
    (Equiv.subtypePiEquivPi (p := fun i (γ : (c i).G) => (c i).act γ (piCoord e v i) =
      piCoord e v i)))
  exact (piCoord e).symm_apply_eq.trans funext_iff

/-- Products of compatible charts are compatible. -/
theorem OrbifoldChart.IsCompatible.pi {c c' : ∀ i, OrbifoldChart (e i) (Z i)}
    (h : ∀ i, (c i).IsCompatible (c' i)) :
    (OrbifoldChart.pi c).IsCompatible (OrbifoldChart.pi c') := by
  classical
  intro U hU hUo hne hmap
  obtain ⟨v, hv⟩ := hne
  obtain ⟨A, hA, hAU⟩ := isOpen_pi_iff'.1 (hUo.preimage (piCoord e).symm.continuous)
    (piCoord e v) (by rwa [mem_preimage, ContinuousLinearEquiv.symm_apply_apply])
  have hsub : ∀ i, ∀ a ∈ A i, a ∈ (c i).source ∧ (c i).toFun a ∈ (c' i).target := by
    intro i a ha
    have hmem : (piCoord e).symm (Function.update (piCoord e v) i a) ∈ U := hAU fun j _ => by
      by_cases hj : j = i
      · subst hj
        simpa using ha
      · simpa [hj] using (hA j).2
    have h1 := hU hmem i trivial
    obtain ⟨w, hw, hwe⟩ := hmap hmem
    have h2 := congrFun hwe i
    simp only [OrbifoldChart.pi, ContinuousLinearEquiv.apply_symm_apply,
      Function.update_self] at h1 h2
    exact ⟨h1, _, hw i trivial, h2⟩
  choose W hWA hW hWn φ hφ hφi hφm hφe using fun i => h i (A i) (fun a ha => (hsub i a ha).1)
    (hA i).1 ⟨_, (hA i).2⟩ fun a ha => (hsub i a ha).2
  choose b hb using hWn
  refine ⟨piCoord e ⁻¹' univ.pi W, fun w hw => ?_,
    (isOpen_set_pi finite_univ fun i _ => hW i).preimage (piCoord e).continuous,
    ⟨(piCoord e).symm b, fun i _ => by simpa using hb i⟩,
    fun w => (piCoord e).symm fun i => φ i (piCoord e w i), ?_, fun w hw w' hw' he => ?_,
    fun w hw i _ => ?_, fun w hw => funext fun i => ?_⟩
  · have := hAU fun i _ => hWA i (hw i trivial)
    rwa [mem_preimage, ContinuousLinearEquiv.symm_apply_apply] at this
  · refine (piCoord e).symm.differentiable.comp_differentiableOn (differentiableOn_pi.2 fun i => ?_)
    exact (hφ i).comp (differentiable_pi.1 (piCoord e).differentiable i).differentiableOn
      fun _ hw => hw i trivial
  · exact (piCoord e).injective (funext fun i => hφi i (hw i trivial) (hw' i trivial)
      (congrFun ((piCoord e).symm.injective he) i))
  · simpa using hφm i (hw i trivial)
  · simpa [OrbifoldChart.pi] using hφe i (hw i trivial)

/-- **The product atlas.** -/
theorem IsOrbifoldAtlas.pi {weight : ∀ i, Z i → ℕ} {chart : ∀ i, Z i → OrbifoldChart (e i) (Z i)}
    (h : ∀ i, IsOrbifoldAtlas (weight i) (chart i)) :
    IsOrbifoldAtlas (fun x : ∀ i, Z i => ∏ i, weight i (x i))
      fun x => OrbifoldChart.pi fun i => chart i (x i) where
  apply_zero x := funext fun i => by simpa [OrbifoldChart.pi] using (h i).apply_zero (x i)
  weight_eq x v hv := by
    rw [OrbifoldChart.stabilizerCard_pi]
    exact Finset.prod_congr rfl fun i _ => (h i).weight_eq _ _ (hv i trivial)
  compatible x y := .pi fun i => (h i).compatible (x i) (y i)

end Pi

section Enlarge

variable {d : ℕ} {X : Type u} [TopologicalSpace X] (K : Type) [Group K] [Finite K]

/-- The chart whose group is enlarged by a finite group that acts trivially. -/
def OrbifoldChart.enlarge (c : OrbifoldChart d X) : OrbifoldChart d X where
  G := c.G × K
  act := c.act.comp (MonoidHom.fst c.G K)
  source := c.source
  isOpen_source := c.isOpen_source
  convex_source := c.convex_source
  zero_mem := c.zero_mem
  act_mem γ := c.act_mem γ.1
  toFun := c.toFun
  continuousOn := c.continuousOn
  isOpen_image := c.isOpen_image
  eq_iff v hv w hw := (c.eq_iff v hv w hw).trans
    ⟨fun ⟨γ, hγ⟩ => ⟨(γ, 1), hγ⟩, fun ⟨γ, hγ⟩ => ⟨γ.1, hγ⟩⟩

/-- The stabiliser in an enlarged chart. -/
theorem OrbifoldChart.stabilizerCard_enlarge (c : OrbifoldChart d X) (v : Fin d → ℂ) :
    (c.enlarge K).stabilizerCard v = Nat.card K * c.stabilizerCard v := by
  rw [mul_comm, OrbifoldChart.stabilizerCard, OrbifoldChart.stabilizerCard, ← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun γ => (⟨γ.1.1, γ.2⟩, γ.1.2)
      invFun := fun γ => ⟨(γ.1.1, γ.2), γ.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **The atlas with larger groups.** -/
theorem IsOrbifoldAtlas.enlarge {weight : X → ℕ} {chart : X → OrbifoldChart d X}
    (h : IsOrbifoldAtlas weight chart) :
    IsOrbifoldAtlas (fun x => Nat.card K * weight x) fun x => (chart x).enlarge K where
  apply_zero := h.apply_zero
  weight_eq x v hv := by
    rw [OrbifoldChart.stabilizerCard_enlarge]
    exact congrArg _ (h.weight_eq x v hv)
  compatible := h.compatible

end Enlarge

namespace IsOrbifoldAtlas

variable {X Y : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] {d d' : ℕ} {weight : X → ℕ}
  {chart : X → OrbifoldChart d X} {weight' : Y → ℕ} {chart' : Y → OrbifoldChart d' Y}

/-- On a point a functional is determined by its value at one. -/
theorem eq_integral_of_dim_zero {chart : X → OrbifoldChart 0 X} (h : IsOrbifoldAtlas weight chart)
    {J : ComplexCohomology X →ₗ[ℂ] ℂ}
    (hJ : ∀ k (a : singularCohomologyB ℂ X ℂ k), k ≠ 0 → J (ComplexCohomology.of k a) = 0)
    (x : X) (h1 : J 1 * weight x = 1) : J = h.integral := by
  refine DirectSum.linearMap_ext ℂ fun l => LinearMap.ext fun a => ?_
  change J (ComplexCohomology.of l a) = h.integral (ComplexCohomology.of l a)
  rcases eq_or_ne l 0 with rfl | hl
  · obtain ⟨t, ht⟩ := h.exists_eq_smul_one a
    rw [ht, map_smul, map_smul, mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h1)
      (h1.trans (h.integral_one_mul_weight x).symm)]
  · rw [hJ l a hl, h.integral_of_ne hl]

/-- **Linear changes of the charts and multiples of the weights.**  If the charts of an atlas of `Y`
are those of an atlas of a space `X ≅ Y` in other linear coordinates, and all weights are multiplied
by `m`, then the integral is divided by `m`. -/
theorem integral_eq_smul (h : IsOrbifoldAtlas weight chart) (h' : IsOrbifoldAtlas weight' chart')
    (E : X ≃ₜ Y) {m : ℕ} (hm : m ≠ 0) (hw : ∀ x, weight' (E x) = m * weight x)
    (A : (Fin d → ℂ) ≃L[ℂ] (Fin d' → ℂ)) (hs : ∀ x, A ⁻¹' (chart' (E x)).source = (chart x).source)
    (hA : ∀ x v, (chart' (E x)).toFun (A v) = E ((chart x).toFun v)) :
    h'.integral =
      (m : ℂ)⁻¹ • h.integral ∘ₗ (ComplexCohomology.pullback (E : C(X, Y))).toLinearMap := by
  obtain rfl : d = d' := by simpa using A.toLinearEquiv.finrank_eq
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
  rcases eq_or_ne d 0 with rfl | hd
  · have : ConnectedSpace Y := E.surjective.connectedSpace E.continuous
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    refine (h'.eq_integral_of_dim_zero (fun k a hk => ?_) (E x) ?_).symm
    · refine Eq.trans (congrArg (fun z => (m : ℂ)⁻¹ • h.integral z)
        (singularCohomologyRingMap_of ℂ (E : C(X, Y)) k a)) ?_
      exact (congrArg _ (h.integral_of_ne hk _)).trans (smul_zero _)
    · rw [hw, LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_one,
        smul_eq_mul, Nat.cast_mul, mul_mul_mul_comm, inv_mul_cancel₀ hm', one_mul,
        h.integral_one_mul_weight]
  · have hE : (h.mapHomeomorph E).integral =
        h.integral ∘ₗ (ComplexCohomology.pullback (E : C(X, Y))).toLinearMap := by
      rw [h.integral_mapHomeomorph hd, cohomologyRingTransport_eq_map]
    rw [← hE]
    refine (h'.eq_integral_of_forall_countsPoint hd (fun k a hk => ?_)
      fun φ hφ f hf hfs heq p hp s hs' u hu => ?_).symm
    · rw [LinearMap.smul_apply, (h.mapHomeomorph E).integral_of_ne hk, smul_zero]
    · have hs₁ y : A ⁻¹' (chart' y).source = (chart (E.symm y)).source := by
        simpa using hs (E.symm y)
      have hA₁ y v : (chart' y).toFun (A v) = E ((chart (E.symm y)).toFun v) := by
        simpa using hA (E.symm y) v
      have hw₁ y : weight' y = m * weight (E.symm y) := by simpa using hw (E.symm y)
      have hcount := (h.mapHomeomorph E).countsPoint_integral hφ isOpen_ball (mem_ball_self one_pos)
        Subset.rfl (f := A.symm ∘ f) (A.symm.differentiable.comp_differentiableOn hf)
        (fun b hb => (hs₁ _).subset (by simpa using hfs hb))
        (fun b hb => (hA₁ _ _).symm.trans (by simpa using heq b hb)) p hp s hs' u hu
      rw [LinearMap.smul_apply, hw₁, Nat.cast_mul, smul_eq_mul, mul_mul_mul_comm,
        inv_mul_cancel₀ hm', one_mul]
      exact hcount

/-- **The integral with larger groups** on a homeomorphic space is divided by the order of the group
that acts trivially. -/
theorem integral_mapHomeomorph_enlarge {K : Type} [Group K] [Finite K]
    (h : IsOrbifoldAtlas weight chart) (E : X ≃ₜ Y) {weight' : Y → ℕ}
    (h' : IsOrbifoldAtlas weight' fun y => ((chart (E.symm y)).enlarge K).mapHomeomorph E) :
    h'.integral = (Nat.card K : ℂ)⁻¹ •
      h.integral ∘ₗ (ComplexCohomology.pullback (E : C(X, Y))).toLinearMap := by
  refine h.integral_eq_smul h' E Nat.card_pos.ne' (fun x => ?_) (.refl ℂ _) (fun x => ?_)
    fun x v => ?_
  · have h0 := (h'.weight_eq (E x) 0 (OrbifoldChart.zero_mem _)).trans
      (((h.enlarge K).mapHomeomorph E).weight_eq (E x) 0 (OrbifoldChart.zero_mem _)).symm
    rwa [h'.apply_zero, Function.comp_apply, E.symm_apply_apply] at h0
  · rw [E.symm_apply_apply]
    rfl
  · rw [E.symm_apply_apply]
    rfl

/-- On a point the integral of one is the inverse of the weight. -/
theorem integral_one_mul_weight_of_eq (h : IsOrbifoldAtlas weight chart) (hd : d = 0) (x : X) :
    h.integral 1 * weight x = 1 := by
  subst hd
  exact h.integral_one_mul_weight x

end IsOrbifoldAtlas

/-- A family as the pair of its first member and the others. -/
def consHomeomorph {N : ℕ} (Z : Fin (N + 1) → Type u) [∀ i, TopologicalSpace (Z i)] :
    Z 0 × (∀ i : Fin N, Z i.succ) ≃ₜ ∀ i, Z i where
  toEquiv := Fin.consEquiv Z
  continuous_toFun := continuous_fst.finCons continuous_snd
  continuous_invFun := (continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply i.succ)

/-- The cross product of a family of classes as the cross product of the first class with that of
the others. -/
theorem pullback_consHomeomorph_prod {N : ℕ} {Z : Fin (N + 1) → Type u}
    [∀ i, TopologicalSpace (Z i)] (a : ∀ i, ComplexCohomology (Z i)) :
    ComplexCohomology.pullback (consHomeomorph Z : C(Z 0 × (∀ i : Fin N, Z i.succ), ∀ i, Z i))
        (List.ofFn fun i => ComplexCohomology.pullback
          (⟨fun x => x i, continuous_apply i⟩ : C(∀ i, Z i, Z i)) (a i)).prod =
      pullFst (a 0) * pullSnd (List.ofFn fun i => ComplexCohomology.pullback
        (⟨fun x => x i, continuous_apply i⟩ : C(∀ i : Fin N, Z i.succ, Z i.succ))
          (a i.succ)).prod := by
  rw [List.ofFn_succ, List.prod_cons, map_mul, map_list_prod, map_list_prod, List.map_ofFn,
    List.map_ofFn]
  refine congrArg₂ (· * ·) (singularCohomologyRingMap_map ℂ _ _ _) ?_
  refine congrArg (fun l => (List.ofFn l).prod) (funext fun i => ?_)
  rw [Function.comp_apply, Function.comp_apply, ComplexCohomology.pullback,
    ComplexCohomology.pullback, singularCohomologyRingMap_map, pullSnd, ComplexCohomology.pullback,
    ComplexCohomology.pullback, singularCohomologyRingMap_map]
  rfl

/-- **The integral over a finite product** takes on cross products the product of the integrals. -/
theorem IsOrbifoldAtlas.integratesCrossProducts_integral_pi {N : ℕ} :
    ∀ {e : Fin N → ℕ} {Z : Fin N → Type u} [∀ i, TopologicalSpace (Z i)] [∀ i, T2Space (Z i)]
      [∀ i, CompactSpace (Z i)] [∀ i, ConnectedSpace (Z i)] {weight : ∀ i, Z i → ℕ}
      {chart : ∀ i, Z i → OrbifoldChart (e i) (Z i)}
      (h : ∀ i, IsOrbifoldAtlas (weight i) (chart i)),
      IntegratesCrossProducts (fun i => (h i).integral) (IsOrbifoldAtlas.pi h).integral := by
  induction N with
  | zero =>
    intro e Z _ _ _ _ weight chart h a
    have := (IsOrbifoldAtlas.pi h).integral_one_mul_weight_of_eq (Fin.sum_univ_zero e) fun i =>
      i.elim0
    simpa using this
  | succ N ih =>
    intro e Z _ _ _ _ weight chart h a
    let A : (Fin (e 0 + ∑ i : Fin N, e i.succ) → ℂ) ≃L[ℂ] (Fin (∑ i, e i) → ℂ) :=
      ((splitCoord _ _).trans ((ContinuousLinearEquiv.refl ℂ _).prodCongr (piCoord _))).trans
        ((Fin.consEquivL ℂ fun i => Fin (e i) → ℂ).trans (piCoord e).symm)
    have hA v : piCoord e (A v) = Fin.consEquivL ℂ (fun i => Fin (e i) → ℂ)
        ((splitCoord _ _ v).1, piCoord _ (splitCoord _ _ v).2) := by
      simp [A]
    let H := IsOrbifoldAtlas.pi fun i : Fin N => h i.succ
    rw [((h 0).prod H).integral_eq_smul (IsOrbifoldAtlas.pi h) (consHomeomorph Z) one_ne_zero
      (fun x => (Fin.prod_univ_succ _).trans (one_mul _).symm) A (fun x => ?_) fun x v => ?_]
    · rw [Fin.prod_univ_succ, Nat.cast_one, inv_one, one_smul, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, pullback_consHomeomorph_prod, (h 0).integral_prod_cross H,
        ih fun i => h i.succ]
    · ext v
      change (∀ i ∈ univ, piCoord e (A v) i ∈ _) ↔ (splitCoord _ _ v).1 ∈ _ ∧ ∀ i ∈ univ, _ ∈ _
      rw [hA]
      simp only [mem_univ, forall_const]
      exact Fin.forall_fin_succ
    · funext i
      change (chart i _).toFun (piCoord e (A v) i) = _
      rw [hA]
      exact i.cases rfl fun _ => rfl

end StableMappingClass.Moduli
