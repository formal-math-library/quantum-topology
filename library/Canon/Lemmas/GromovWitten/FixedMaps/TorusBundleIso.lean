/-
Isomorphisms of torus bundles over products of moduli spaces of stable curves.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.TorusBundleClasses

/-!
# Isomorphisms of torus bundles

The converging sequences of the total space of a torus bundle are those of converging vectors.  So
linear isomorphisms of the fibres of two torus bundles that respect the isomorphisms of the curves
and converging vectors are a homeomorphism of the total spaces.  If they respect the torus as well,
then the bundles have the same equivariant Euler class.

## Main definition

* `GromovWitten.FixedMaps.TorusBundle.IsIso`: isomorphisms of torus bundles.

## Main results

* `GromovWitten.FixedMaps.TorusBundle.TendsToVector.tendsto_mk`,
  `GromovWitten.FixedMaps.TorusBundle.exists_tendsToVector`: converging sequences.
* `GromovWitten.FixedMaps.TorusBundle.IsIso.eulerClass_eq`
-/

open Filter Finset StableMappingClass.Moduli Topology

noncomputable section

namespace GromovWitten.FixedMaps.TorusBundle

open StableNodalCurve (Moduli)

variable {V : Type} {g n : V → ℕ} {B B' : TorusBundle g n} {C : ∀ v, StableNodalCurve (g v) (n v)}
  {D : ℕ → ∀ v, StableNodalCurve (g v) (n v)} {h : ∀ v k, (C v).carrier → (D k v).carrier}

/-- **Converging vectors** give converging points of the total space. -/
theorem TendsToVector.tendsto_mk {x : ∀ k, B.fibre (D k)} {x₀ : B.fibre C}
    (hx : B.TendsToVector h x x₀) (H : ∀ v, IsNearLimit (C v) (fun k => D k v) (h v)) :
    Tendsto (fun k => Total.mk (x k)) atTop (𝓝 (Total.mk x₀)) := by
  refine B.partsHomeomorph.isInducing.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun v => ?_)
  refine CurveBundle.TendsToVector.tendsto_mk (V := B.part v) (H v)
    ((CurveBundle.tendsToVector_pi_iff (H v)).2 fun ⟨i, hi⟩ => ?_)
  subst hi
  exact hx i

/-- **A converging sequence of the total space** consists in the end of converging vectors. -/
theorem exists_tendsToVector [Finite V] {X : ℕ → B.Total} {X₀ : B.Total}
    (hX : Tendsto X atTop (𝓝 X₀)) :
    ∃ (C : ∀ v, StableNodalCurve (g v) (n v)) (D : ℕ → ∀ v, StableNodalCurve (g v) (n v))
      (h : ∀ v k, (C v).carrier → (D k v).carrier) (x : ∀ k, B.fibre (D k)) (x₀ : B.fibre C),
      (∀ v, IsNearLimit (C v) (fun k => D k v) (h v)) ∧ B.TendsToVector h x x₀ ∧
        (∀ᶠ k in atTop, Total.mk (x k) = X k) ∧ Total.mk x₀ = X₀ := by
  classical
  have h1 := tendsto_pi_nhds.1 ((B.partsHomeomorph.continuous.tendsto X₀).comp hX)
  choose C D h x x₀ H hx hk h0 using fun v =>
    CurveBundle.exists_tendsToVector (V := B.part v) (h1 v)
  exact ⟨C, fun k v => D v k, h, fun k i => x (B.vertex i) k ⟨i, rfl⟩,
    fun i => x₀ (B.vertex i) ⟨i, rfl⟩, H,
    fun i => (CurveBundle.tendsToVector_pi_iff (H _)).1 (hx (B.vertex i)) ⟨i, rfl⟩,
    (eventually_all.2 hk).mono fun k hk => B.bijective_parts.1 (funext fun v =>
      (B.parts_mk (fun v => x v k) v).trans (hk v)),
    B.bijective_parts.1 (funext fun v => (B.parts_mk x₀ v).trans (h0 v))⟩

/-- Linear isomorphisms `δ C` of the fibres are an **isomorphism of torus bundles**: they respect
the torus, the isomorphisms of the curves and converging vectors. -/
structure IsIso (δ : ∀ C, B.fibre C ≃ₗ[ℂ] B'.fibre C) : Prop where
  torusAction : ∀ C x, δ C (B.torusAction C x) = B'.torusAction C (δ C x)
  map : ∀ {C C'} (e : ∀ v, RiemannSurface.Biholomorph (C v).carrier (C' v).carrier)
    (he : ∀ v, IsNodalIso (C v) (C' v) (e v)) x, δ C' (B.map e he x) = B'.map e he (δ C x)
  tendsToVector_iff : ∀ {C} {D : ℕ → ∀ v, StableNodalCurve (g v) (n v)}
    {h : ∀ v k, (C v).carrier → (D k v).carrier},
    (∀ v, IsNearLimit (C v) (fun k => D k v) (h v)) → ∀ {x x₀},
      B'.TendsToVector h (fun k => δ (D k) (x k)) (δ C x₀) ↔ B.TendsToVector h x x₀

namespace IsIso

variable {δ : ∀ C, B.fibre C ≃ₗ[ℂ] B'.fibre C} (hδ : IsIso δ)
include hδ

theorem symm : IsIso fun C => (δ C).symm where
  torusAction C x := (δ C).symm_apply_eq.2 (by rw [hδ.torusAction, LinearEquiv.apply_symm_apply])
  map e he x := (δ _).symm_apply_eq.2 (by rw [hδ.map, LinearEquiv.apply_symm_apply])
  tendsToVector_iff H x x₀ := by
    rw [← hδ.tendsToVector_iff H]
    simp only [LinearEquiv.apply_symm_apply]

/-- Vectors of a weight go to vectors of this weight. -/
theorem extend_project (w : ℂ) (x : (B.restrict fun i => B.weight i = w).fibre C) :
    B'.extend C (fun i => B'.weight i = w) (B'.project C _ (δ C (B.extend C _ x))) =
      δ C (B.extend C _ x) := by
  refine TorusBundle.extend_project fun i hi => ?_
  have h1 : B.torusAction C (B.extend C _ x) = w • B.extend C _ x := funext fun j => by
    change B.weight j • B.extend C _ x j = w • B.extend C _ x j
    by_cases hj : B.weight j = w
    · rw [hj]
    · rw [extend_of_neg hj, smul_zero, smul_zero]
  have h2 := congrFun (hδ.torusAction C (B.extend C _ x)) i
  rw [h1, map_smul] at h2
  have h3 : (B'.weight i - w) • δ C (B.extend C _ x) i = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact h2.symm
  exact (smul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hi)

/-- The summands with one weight are isomorphic. -/
theorem exists_restrict (w : ℂ) : ∃ δ' : ∀ C, (B.restrict fun i => B.weight i = w).fibre C ≃ₗ[ℂ]
    (B'.restrict fun i => B'.weight i = w).fibre C, IsIso δ' := by
  have ha {B : TorusBundle g n} {C} (x : (B.restrict fun i => B.weight i = w).fibre C) :
      (B.restrict fun i => B.weight i = w).torusAction C x = w • x :=
    funext fun i => congrArg (· • x i) i.2
  refine ⟨fun C => .ofLinearMap (B'.project C _ ∘ₗ (δ C).toLinearMap ∘ₗ B.extend C _)
    (B.project C _ ∘ₗ (δ C).symm.toLinearMap ∘ₗ B'.extend C _) (LinearMap.ext fun y => ?_)
    (LinearMap.ext fun x => ?_), fun C x => ?_, fun e he x => ?_, fun {C D h} H x x₀ => ?_⟩
  · refine Eq.trans (congrArg (fun z => B'.project C _ (δ C z)) (hδ.symm.extend_project w y)) ?_
    rw [LinearEquiv.apply_symm_apply, project_extend]
    rfl
  · refine Eq.trans (congrArg (fun z => B.project C _ ((δ C).symm z)) (hδ.extend_project w x)) ?_
    rw [LinearEquiv.symm_apply_apply, project_extend]
    rfl
  · rw [ha, ha, map_smul]
  · refine (congrArg (fun z => B'.project _ _ (δ _ z)) (extend_map e he x)).trans ?_
    exact congrArg (B'.project _ _) (hδ.map e he _)
  · rw [← tendsToVector_extend_iff, ← tendsToVector_extend_iff, ← hδ.tendsToVector_iff H]
    have h1 {C} := hδ.extend_project (C := C) w
    exact iff_of_eq (congrArg₂ (B'.TendsToVector h) (funext fun k => h1 (x k)) (h1 x₀))

omit hδ in
/-- The map of the total spaces. -/
def totalMap (hδ : IsIso δ) : B.Total → B'.Total :=
  Quotient.map (fun x => ⟨x.1, δ x.1 x.2⟩) fun _ _ ⟨e, he, h⟩ => ⟨e, he, by rw [← h, hδ.map]⟩

theorem continuous_totalMap [Finite V] : Continuous hδ.totalMap := by
  classical
  have : FirstCountableTopology B.Total := B.partsHomeomorph.isInducing.firstCountableTopology
  refine continuous_iff_seqContinuous.2 fun X X₀ hX => ?_
  obtain ⟨C, D, h, x, x₀, H, hx, hk, rfl⟩ := exists_tendsToVector hX
  exact (((hδ.tendsToVector_iff H).2 hx).tendsto_mk H).congr'
    (hk.mono fun k hk => congrArg hδ.totalMap hk)

/-- The homeomorphism of the total spaces. -/
def totalHomeomorph [Finite V] : B.Total ≃ₜ B'.Total where
  toFun := hδ.totalMap
  invFun := hδ.symm.totalMap
  left_inv x := Quotient.inductionOn x fun x => congrArg (Quotient.mk _)
    (Sigma.ext rfl (heq_of_eq ((δ x.1).symm_apply_apply x.2)))
  right_inv x := Quotient.inductionOn x fun x => congrArg (Quotient.mk _)
    (Sigma.ext rfl (heq_of_eq ((δ x.1).apply_symm_apply x.2)))
  continuous_toFun := hδ.continuous_totalMap
  continuous_invFun := hδ.symm.continuous_totalMap

/-- **Isomorphic torus bundles have the same equivariant Euler class.** -/
theorem eulerClass_eq [Fintype V] (hg : ∀ v, 2 < 2 * g v + n v) :
    B.eulerClass hg = B'.eulerClass hg := by
  classical
  rw [B.eulerClass_eq_prod hg (S := univ.image B.weight ∪ univ.image B'.weight) (by simp),
    B'.eulerClass_eq_prod hg (S := univ.image B.weight ∪ univ.image B'.weight) (by simp)]
  refine prod_congr rfl fun w _ => ?_
  obtain ⟨δ', hδ'⟩ := hδ.exists_restrict w
  obtain ⟨c, hc, h⟩ := (B.restrict fun i => B.weight i = w).exists_isChernClasses_of_weight hg
    (w := w) fun i => i.2
  obtain ⟨c', hc', h'⟩ := (B'.restrict fun i => B'.weight i = w).exists_isChernClasses_of_weight hg
    (w := w) fun i => i.2
  have hr : (B.restrict fun i => B.weight i = w).rank =
      (B'.restrict fun i => B'.weight i = w).rank := by
    obtain ⟨C⟩ : Nonempty (∀ v, StableNodalCurve (g v) (n v)) :=
      ⟨fun v => (nonempty_moduli (hg v)).some.out⟩
    rw [← finrank_fibre _ C, (δ' C).finrank_eq, finrank_fibre]
  have h1 := isChernClasses_transport_of (p := (B.restrict fun i => B.weight i = w).proj) (.refl _)
    hδ'.totalHomeomorph (fun a x => Quotient.inductionOn x fun x => congrArg (Quotient.mk _)
      (Sigma.ext rfl (heq_of_eq ((δ' x.1).map_smul a x.2))))
    (fun x => Quotient.inductionOn x fun x => rfl) ((hc' _).2 fun _ => rfl)
  rw [← hr, hc] at h1
  rw [h, h', ← hr]
  refine sum_congr rfl fun j _ => congrArg _ (Subtype.ext ((h1 j).symm.trans ?_))
  rw [StableMappingClass.cohomologyRingTransport_eq_map]
  exact DFunLike.congr_fun (AlgebraicTopology.singularCohomologyRingMap_id ℂ) _

end IsIso

end GromovWitten.FixedMaps.TorusBundle
