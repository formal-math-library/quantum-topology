import Canon.Lemmas.DerivedGeometry.ArtinStack.QuasiSmooth
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SingularityFibreSupport
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.SupportCriterion
import Canon.Lemmas.LanglandsSpectral.LS.Proofs.FieldPointTransport
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpConical

/-!
# The sections whose singularities lie in the global nilpotent cone

A family of points over fields of the stack of local systems carries sections that pair with
deformations, and so points of the singularities.  Let these pairings follow changes of field and
let the charts of the stacks of parabolic local systems pass through their points over fields.  If
a section with a given property has, over some extension, a reduction to a parabolic on which it
pairs to zero, and a section restricting to zero on one has the property, then the points in the
global nilpotent cone are those of the sections with the property.

## Main results

* `LanglandsSpectral.exists_nil_of_annihilatesImage`: from an annihilated image to the property.
* `LanglandsSpectral.liesInCondition_nilpotentSupport_iff`: the criterion.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  DerivedGeometry.DG DerivedGeometry.DGModule DerivedGeometry.FreeGenerators
  DerivedGeometry.Prestack LanglandsStatement
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] FreeGenerators.order

variable {k : Type u} [Field k] [CharZero k] {C : Type (u + 1)} [Category.{u} C]
  {K : C → CommAlgCat.{u} k} {S : C → Type u} [∀ A, AddCommGroup (S A)] [∀ A, Module (K A) (S A)]

omit [CharZero k] in
/-- Composites of algebra maps from a commuting square. -/
theorem comp_eq_of_comp_eq {R R' A L B : Type u} [CommRing R] [CommRing R'] [CommRing A]
    [CommRing L] [CommRing B] [Algebra k R] [Algebra k R'] [Algebra k A] [Algebra k L]
    [Algebra k B] {κ : L →ₐ[k] B} {δ : A →ₐ[k] L} {g : A →ₐ[k] B} (hκ : κ.comp δ = g)
    {θ : R →ₐ[k] A} {θ' : R' →ₐ[k] L} {φ : R →ₐ[k] R'} (h : δ.comp θ = θ'.comp φ) :
    g.comp θ = (κ.comp θ').comp φ := by
  rw [← hκ, AlgHom.comp_assoc, h, AlgHom.comp_assoc]

omit [CharZero k] in
/-- A vanishing combination stays zero after a map of algebras. -/
theorem sum_mul_map_eq_zero {A L B : Type u} [CommRing A] [CommRing L] [CommRing B] [Algebra k A]
    [Algebra k L] [Algebra k B] {κ : L →ₐ[k] B} {δ : A →ₐ[k] L} {g : A →ₐ[k] B}
    (hκ : κ.comp δ = g) {n : ℕ} (u : Fin n → L) (v : Fin n → A) (h : ∑ l, u l * δ (v l) = 0) :
    ∑ l, κ (u l) * g (v l) = 0 := by
  subst hκ
  have := congrArg κ h
  rw [map_sum, map_zero] at this
  exact (Finset.sum_congr rfl fun l _ => (map_mul κ _ _).symm).trans this

section Generic

variable {Y Y' : Prestack k} {F : Y' ⟶ Y} {σ : C → Y.points _⦋0⦌}
  {μ : ∀ {A B : C}, (A ⟶ B) → (hoObj (σ A) ⟶ hoObj (σ B))}
  {γ : ∀ {A B : C}, (A ⟶ B) → (K A →ₐ[k] K B)}
  {β : ∀ (A : C) (n : ℕ), ShiftDeformation (K A) (Fin n → K A) (σ A) →
    S A →ₗ[K A] (Fin n → K A)}
  {nil : ∀ A, S A → Prop} {ext : ∀ {A B : C}, (A ⟶ B) → S A → S B}
  (hμ : ∀ {A B : C} (m : A ⟶ B) {v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {h : hoObj v.1.1 ⟶ hoObj (σ A)}
    {θ₀ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ v)).1 →ₐ[k] K A},
    dgPoints.IsEvaluationAlong h θ₀ → dgPoints.IsEvaluationAlong (h ≫ μ m) ((γ m).comp θ₀))
  (hval : ∀ {A B : C} (m : A ⟶ B) (s : S A) d d',
    ShiftDeformation.IsPushforward (x := resolvedDGPoint d.point) d' (d.map ≫ μ m)
      (resolutionProj _ ≫ shiftNat (γ m) (coordinatewiseMap (γ m))
        (coordinatewiseMap_smul (γ m)) 1) → β B 1 d' (ext m s) 0 = γ m (β A 1 d s 0))
  (hβ : ∀ A, IsDeformationPairing (β A))

include hμ hval hβ in
/-- **From an annihilated image to the property**, when restrictions are tested by pairings. -/
theorem exists_nil_of_annihilatesImage (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hfield : ∀ A, IsField (K A))
    (hnil : ∀ {A B : C} (m : A ⟶ B) (s : S A), nil B (ext m s) → nil A s)
    (hlift : ∀ (A : C) (L : CommAlgCat.{u} k), IsField L → ∀ δ : K A →ₐ[k] L,
      ∃ (B : C) (m : A ⟶ B) (κ : L →ₐ[k] K B), κ.comp δ = γ m)
    (hperf : ∀ (B : C) (τ : Y'.points _⦋0⦌)
      (n : hoObj ((Hom.points F).app _ τ) ⟶ hoObj (σ B)),
      Y'.proj.app _ τ = constantVertex (K B) →
      (∀ (v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) a θ₀,
        dgPoints.IsEvaluationAlong (w := v) a θ₀ →
          dgPoints.IsEvaluationAlong (K := K B) (a ≫ n) θ₀) →
      ∀ s : S B, ∃ (τ' : Y'.points _⦋0⦌) (a : hoObj τ ⟶ hoObj τ')
        (n' : hoObj ((Hom.points F).app _ τ') ⟶ hoObj (σ B)) (S' : Type u) (_ : AddCommGroup S')
        (_ : Module (K B) S') (_ : Module.IsReflexive (K B) S')
        (β' : ∀ i : ℕ, ShiftDeformation (K B) (Fin i → K B) τ' → S' →ₗ[K B] (Fin i → K B))
        (s' : S'),
        (∀ (v : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌) b θ₀,
          dgPoints.IsEvaluationAlong (w := v) b θ₀ →
            dgPoints.IsEvaluationAlong (K := K B) (b ≫ a) θ₀) ∧
        imageClass (Hom.points F) a ≫ n' = n ∧
        (∀ (v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) b θ₀,
          dgPoints.IsEvaluationAlong (w := v) b θ₀ →
            dgPoints.IsEvaluationAlong (K := K B) (b ≫ n') θ₀) ∧
        IsDeformationPairing β' ∧
          (∀ d' d, ShiftDeformation.IsImage F n' d' d → β B 1 d s = β' 1 d' s') ∧
          (s' = 0 → nil B s))
    {A : C} {x : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    [Algebra.FiniteType k (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x)).1)]
    (hqs : IsQuasiSmoothAlgebra (algebraOf ((dgPoints.algebra Y).app _ x)))
    {x' : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌}
    [Algebra.FiniteType k (zeroHomology (algebraOf ((dgPoints.algebra Y').app _ x')).1)]
    (hqs' : IsQuasiSmoothAlgebra (algebraOf ((dgPoints.algebra Y').app _ x')))
    (hx' : IsSmoothPoint Y' x'.1.1)
    {φ : (algebraOf ((dgPoints.algebra Y).app _ x)).1 ⟶
      (algebraOf ((dgPoints.algebra Y').app _ x')).1}
    (E : SSet.Edge (X := (dgPoints Y : SSet.{u + 1})) x ((dgPointsMap F).app _ x'))
    (hE : (dgPoints.algebra Y).app _ E.edge = (algebraEdge φ).edge)
    {h : hoObj x.1.1 ⟶ hoObj (σ A)}
    {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x)).1 →ₐ[k] K A}
    (hh : dgPoints.IsEvaluationAlong h θ)
    (G : FreeGenerators (algebraOf ((dgPoints.algebra Y).app _ x)).1) (s : S A)
    (Λ : singularityFunctionals (θ : _ →+* K A))
    (hΛ : ∀ f (d : ShiftDeformation (K A) (Fin 1 → K A) (σ A)),
      d.IsPushforward h (G.shiftMap θ (fun _ : Fin 1 => f) fun _ => (1 : Fin 1 → K A)) →
        Λ.1 (homClass f) = β A 1 d s 0)
    {q : PrimeSpectrum (zeroHomology (algebraOf ((dgPoints.algebra Y').app _ x')).1)}
    (hq : haveI : IsDomain (K A) := IsField.isDomain (hfield A)
      AnnihilatesImageAt φ (functionalPoint (θ : _ →+* K A) Λ) q) : nil A s := by
  obtain ⟨L, hL, δ, θ', -, -, -, hcomm, hsum⟩ :=
    exists_point_of_annihilatesImage (θ := θ) (hfield A) x' Λ hq
  obtain ⟨B, m, κ, hκ⟩ := hlift A L hL δ
  obtain ⟨τ, h', hh'⟩ := exists_point_of_eval x' (κ.comp θ')
  obtain ⟨hτ, -⟩ := id hh'
  have hcomm' : (γ m).comp θ = (κ.comp θ').comp (zeroHomologyMap φ) :=
    comp_eq_of_comp_eq hκ hcomm
  obtain ⟨n, hn, hzero⟩ := exists_map_restriction_eq_zero (γ m) (μ m) (hμ m) s (ext m s)
    (hval m s) hT (hβ B) hqs hqs' hx' (F := F) E hE hh G Λ hΛ hh' hcomm'
    (fun i b ξ ξ' hb => sum_mul_map_eq_zero hκ (fun l => θ' (CommDGAlgCat.toZeroHomology _ (b l)))
      (fun l => Λ.1 (ξ l)) (hsum i b ξ ξ' hb))
  obtain ⟨τ', a, n', S', _, _, _, β', s', ha, han, hn', hβ', hfun, hns⟩ :=
    hperf B τ n hτ hn (ext m s)
  exact hnil m s (hns (hzero a ha n' han hn' S' β' hβ' s' hfun))

end Generic

variable [IsAlgClosed k] {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} {H : Type u}
  [CommRing H] [HopfAlgebra k H] {Z : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}
  {σ : C → (localSystems X Z).points _⦋0⦌}
  {μ : ∀ {A B : C}, (A ⟶ B) → (hoObj (σ A) ⟶ hoObj (σ B))}
  {γ : ∀ {A B : C}, (A ⟶ B) → (K A →ₐ[k] K B)}
  {β : ∀ (A : C) (n : ℕ), ShiftDeformation (K A) (Fin n → K A) (σ A) →
    S A →ₗ[K A] (Fin n → K A)}
  {nil : ∀ A, S A → Prop} {ext : ∀ {A B : C}, (A ⟶ B) → S A → S B}
  (hμ : ∀ {A B : C} (m : A ⟶ B) {v : (dgPoints (localSystems X Z) : SSet.{u + 1}) _⦋0⦌}
    {h : hoObj v.1.1 ⟶ hoObj (σ A)}
    {θ₀ : zeroHomology (algebraOf ((dgPoints.algebra (localSystems X Z)).app _ v)).1 →ₐ[k] K A},
    dgPoints.IsEvaluationAlong h θ₀ → dgPoints.IsEvaluationAlong (h ≫ μ m) ((γ m).comp θ₀))
  (hval : ∀ {A B : C} (m : A ⟶ B) (s : S A) d d',
    ShiftDeformation.IsPushforward (x := resolvedDGPoint d.point) d' (d.map ≫ μ m)
      (resolutionProj _ ≫ shiftNat (γ m) (coordinatewiseMap (γ m))
        (coordinatewiseMap_smul (γ m)) 1) → β B 1 d' (ext m s) 0 = γ m (β A 1 d s 0))
  (hβ : ∀ A, IsDeformationPairing (β A))

include hμ hval hβ in
/-- **The points of the singularities in the global nilpotent cone** are those of the sections
with the property `nil`. -/
theorem liesInCondition_nilpotentSupport_iff (hfield : ∀ A, IsField (K A))
    (hLS : IsQuasiSmoothStack (localSystems X Z))
    (hP : ∀ (H' : Type u) [CommRing H'] [HopfAlgebra k H'] (π : H →ₐc[k] H') (Z' : Prestack k)
      (η' : classifyingPoints k H' ⟶ Z'.obj), HopfAlgebra.IsParabolic π →
        IsClassifyingStack k H' η' → IsQuasiSmoothStack (localSystems X Z'))
    (hchartP : ∀ (H' : Type u) [CommRing H'] [HopfAlgebra k H'] (π : H →ₐc[k] H') (Z' : Prestack k)
      (η' : classifyingPoints k H' ⟶ Z'.obj), HopfAlgebra.IsParabolic π →
        IsClassifyingStack k H' η' →
        ∀ (τ : (localSystems X Z').points _⦋0⦌) (L : CommAlgCat.{u} k), IsField L →
          (localSystems X Z').proj.app _ τ = constantVertex L →
          ∀ v : (dgPoints (localSystems X Z') : SSet.{u + 1}) _⦋0⦌,
            Nonempty (hoObj v.1.1 ≅ hoObj τ) → Nonempty (SmoothChartAt (localSystems X Z') v))
    (hnil : ∀ {A B : C} (m : A ⟶ B) (s : S A), nil B (ext m s) → nil A s)
    (hlift : ∀ (A : C) (L : CommAlgCat.{u} k), IsField L → ∀ δ : K A →ₐ[k] L,
      ∃ (B : C) (m : A ⟶ B) (κ : L →ₐ[k] K B), κ.comp δ = γ m)
    (hred : ∀ (A : C) (s : S A), nil A s → ∃ (B : C) (m : A ⟶ B) (H' : Type u) (_ : CommRing H')
      (_ : HopfAlgebra k H') (π : H →ₐc[k] H') (Z' : Prestack k)
      (η' : classifyingPoints k H' ⟶ Z'.obj) (f : Z' ⟶ Z), HopfAlgebra.IsParabolic π ∧
        IsClassifyingStack k H' η' ∧ IsInducedClassifyingMap π η' η f ∧
        ∃ (τ : (localSystems X Z').points _⦋0⦌)
          (n : hoObj ((Hom.points (localSystemsMap X f)).app _ τ) ⟶ hoObj (σ B)),
          (localSystems X Z').proj.app _ τ = constantVertex (K B) ∧
          (∀ (v : (dgPoints (localSystems X Z) : SSet.{u + 1}) _⦋0⦌) a θ₀,
            dgPoints.IsEvaluationAlong (w := v) a θ₀ →
              dgPoints.IsEvaluationAlong (K := K B) (a ≫ n) θ₀) ∧
          ∀ d' d, ShiftDeformation.IsImage (σ' := τ) (localSystemsMap X f) n d' d →
            β B 1 d (ext m s) = 0)
    (hperf : ∀ (H' : Type u) [CommRing H'] [HopfAlgebra k H'] (π : H →ₐc[k] H') (Z' : Prestack k)
      (η' : classifyingPoints k H' ⟶ Z'.obj) (f : Z' ⟶ Z), HopfAlgebra.IsParabolic π →
        IsClassifyingStack k H' η' → IsInducedClassifyingMap π η' η f →
        ∀ (B : C) (τ : (localSystems X Z').points _⦋0⦌)
          (n : hoObj ((Hom.points (localSystemsMap X f)).app _ τ) ⟶ hoObj (σ B)),
          (localSystems X Z').proj.app _ τ = constantVertex (K B) →
          (∀ (v : (dgPoints (localSystems X Z) : SSet.{u + 1}) _⦋0⦌) a θ₀,
            dgPoints.IsEvaluationAlong (w := v) a θ₀ →
              dgPoints.IsEvaluationAlong (K := K B) (a ≫ n) θ₀) →
          ∀ s : S B, ∃ (τ' : (localSystems X Z').points _⦋0⦌) (a : hoObj τ ⟶ hoObj τ')
            (n' : hoObj ((Hom.points (localSystemsMap X f)).app _ τ') ⟶ hoObj (σ B)) (S' : Type u)
            (_ : AddCommGroup S') (_ : Module (K B) S') (_ : Module.IsReflexive (K B) S')
            (β' : ∀ i : ℕ, ShiftDeformation (K B) (Fin i → K B) τ' → S' →ₗ[K B] (Fin i → K B))
            (s' : S'),
            (∀ (v : (dgPoints (localSystems X Z') : SSet.{u + 1}) _⦋0⦌) b θ₀,
              dgPoints.IsEvaluationAlong (w := v) b θ₀ →
                dgPoints.IsEvaluationAlong (K := K B) (b ≫ a) θ₀) ∧
            imageClass (Hom.points (localSystemsMap X f)) a ≫ n' = n ∧
            (∀ (v : (dgPoints (localSystems X Z) : SSet.{u + 1}) _⦋0⦌) b θ₀,
              dgPoints.IsEvaluationAlong (w := v) b θ₀ →
                dgPoints.IsEvaluationAlong (K := K B) (b ≫ n') θ₀) ∧
            IsDeformationPairing β' ∧
              (∀ d' d, ShiftDeformation.IsImage (localSystemsMap X f) n' d' d →
                β B 1 d s = β' 1 d' s') ∧
              (s' = 0 → nil B s))
    {A : C} {w : (dgPoints (localSystems X Z) : SSet.{u + 1}) _⦋0⦌}
    (hw : Nonempty (SmoothChartAt (localSystems X Z) w)) {a : hoObj w.1.1 ⟶ hoObj (σ A)}
    {θ : zeroHomology (algebraOf ((dgPoints.algebra (localSystems X Z)).app _ w)).1 →ₐ[k] K A}
    (ha : dgPoints.IsEvaluationAlong a θ) (s : S A)
    (T : chartFunctionals (localSystems X Z) w (θ : _ →+* K A))
    (hTs : ∀ (c : SmoothChartAt (localSystems X Z) w)
      (G : FreeGenerators (algebraOf ((dgPoints.algebra (localSystems X Z)).app _ c.chart.1)).1) f
      (d : ShiftDeformation (K A) (Fin 1 → K A) (σ A)),
      d.IsPushforward (chartClass c a)
        (G.shiftMap (θ.comp (zeroHomologyMap c.map)) (fun _ : Fin 1 => f)
          fun _ => (1 : Fin 1 → K A)) → (T.1 c).1 (homClass f) = β A 1 d s 0) :
    haveI : IsDomain (K A) := IsField.isDomain (hfield A)
    LiesInOnCharts (localSystems X Z) w _ (nilpotentSupport X H η) T ↔ nil A s := by
  have hT := isEquivalence_toAnimated k
  have : IsDomain (K A) := IsField.isDomain (hfield A)
  obtain ⟨c⟩ := hw
  have hc := isEvaluationAlong_chartClass ha c
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree
    (algebraOf ((dgPoints.algebra (localSystems X Z)).app _ c.chart.1)).2
  have hN := nilpotentSupport_apply (η := η) X hT hLS hP c.chart
  have hiff := liesInCondition_iff_functionalPoint_mem
    (finiteType_zeroHomology_smoothPoints hLS.2.1) hLS.isQuasiSmoothAlgebra
    (N := nilpotentSupport X H η) (θ : _ →+* K A) hT T c
  have : Algebra.FiniteType k (zeroHomology
      (algebraOf ((dgPoints.algebra (localSystems X Z)).app _ c.chart.1)).1) :=
    finiteType_zeroHomology_smoothPoints hLS.2.1 c.chart
  refine hiff.trans ⟨fun h => ?_, fun hs => ?_⟩
  · obtain ⟨H', i₁, i₂, π, Z', η', f, hπ, hη', hf, y', E, φ, x, hφ, hx, hq⟩ := hN.subset h
    have : Algebra.FiniteType k (zeroHomology
        (algebraOf ((dgPoints.algebra (localSystems X Z')).app _ y'.1)).1) :=
      finiteType_zeroHomology_smoothPoints (hP H' π Z' η' hπ hη').2.1 y'
    exact exists_nil_of_annihilatesImage (F := localSystemsMap X f) (x := c.chart.1) (x' := y'.1)
      hμ hval hβ hT hfield hnil hlift
      (hperf H' π Z' η' f hπ hη' hf) (hLS.isQuasiSmoothAlgebra c.chart)
      ((hP H' π Z' η' hπ hη').isQuasiSmoothAlgebra y') (isSmoothPoint_of_mem_smoothPoints y') E
      hφ.symm hc G s (T.1 c) (hTs c G) (hq ▸ hx.annihilatesImageAt)
  · refine (hred A s hs).elim fun B h => h.elim fun m h => h.elim fun H' h => h.elim fun i₁ h =>
      h.elim fun i₂ h => h.elim fun π h => h.elim fun Z' h => h.elim fun η' h =>
        h.elim fun f h => ?_
    refine h.2.2.2.elim fun τ h' => h'.elim fun n h' => ?_
    refine (exists_dgPoint_iso τ).elim fun v hv => hv.elim fun b => ?_
    refine (hchartP H' π Z' η' h.1 h.2.1 τ _ (hfield B) h'.1 v ⟨b⟩).elim fun cz => ?_
    have hπ := h.1
    have hη' := h.2.1
    have hf := h.2.2.1
    have hτ := h'.1
    have hn := h'.2.1
    have hzero := h'.2.2
    have hz := isEvaluationAlong_chartClass (dgPoints.isEvaluationAlong_evaluationEquiv hτ b) cz
    have hwit := exists_annihilatesImage_of_extension (F := localSystemsMap X f) (γ m) (μ m) (hμ m)
      s (ext m s) (hval m s) hT (hfield A) (hfield B) (hβ B) c.chart hc G (T.1 c) (hTs c G) hn
      hzero cz.chart hz
    exact hN.superset (mem_nilpotentPoints_of_annihilatesImageAt X hLS hπ hη' hf hwit)

end LanglandsSpectral

end
