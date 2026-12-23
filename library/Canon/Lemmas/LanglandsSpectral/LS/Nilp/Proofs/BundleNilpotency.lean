import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Stackification
import Canon.Lemmas.LanglandsSpectral.LS.DeRhamChartCohomology
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ParabolicReduction
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.Proofs.SupportSections
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ReductionSections
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.FieldsAssembly

/-!
# Nilpotent sections and the global nilpotent cone at bundles with connection

Let horizontal coadjoint sections of the bundles with connection over fields pair with the
deformations of their points, compatibly with changes of field and with reductions to parabolic
subgroups.  Then the points of the singularities in the global nilpotent cone are those of the
nilpotent sections.

## Main results

* `LanglandsSpectral.exists_inducedClassifyingMap`: maps of classifying stacks exist.
* `LanglandsSpectral.liesInCondition_nilpotentSupport_iff_isNilpotentSection`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry DerivedGeometry InfinityCat
  DerivedGeometry.Prestack CommDGAlgCat DerivedGeometry.DGModule HopfAlgebra
open ClassicalLanglands LanglandsStatement
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] FreeGenerators.order

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {Z : Prestack k}
  {η : classifyingPoints k H ⟶ Z.obj}

/-- **A homomorphism induces a map of classifying stacks.** -/
theorem exists_inducedClassifyingMap (hη : IsClassifyingStack k H η) (H' : Type u) [CommRing H']
    [HopfAlgebra k H'] (π : H →ₐc[k] H') :
    ∃ (Z' : Prestack k) (η' : classifyingPoints k H' ⟶ Z'.obj) (f : Z' ⟶ Z),
      IsClassifyingStack k H' η' ∧ IsInducedClassifyingMap π η' η f := by
  obtain ⟨W, η', h⟩ := exists_isUniversalMapTo_isDerivedStack (classifyingPoints k H')
  let Z' : Prestack k := ⟨W, h.1⟩
  obtain ⟨f₀, hf⟩ := SSet.IsLocalAlong.exists_comp_areNaturallyEquivalentOver
    (h.2.2 Z.obj Z.property hη.2.1) Z.property (classifyingPointsMap π ≫ η)
  exact ⟨Z', η', ObjectProperty.homMk f₀, h, hf⟩

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- The inverse image of horizontal sections along a map of bundles over fields. -/
abbrev fieldSectionPullback {A B : (fieldBundles X H).FullSubcategory} (m : A ⟶ B)
    (s : A.1.horizontalSections (coadjointComodule k H)) :
    B.1.horizontalSections (coadjointComodule k H) :=
  ⟨_, pullbackSection_mem_horizontalSections m.hom _ s⟩

/-- A nilpotent section has, over an extension, a reduction to a parabolic subgroup on which it
restricts to zero. -/
theorem exists_reductionSections_eq_zero (hH : IsReductive k H)
    (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (hA : IsField A.toBunPoint.algebra) (s : A.horizontalSections (coadjointComodule k H))
    (hs : A.IsNilpotentSection s) :
    ∃ (B : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
      (_ : IsField B.toBunPoint.algebra) (m : A ⟶ B) (H' : Type u) (_ : CommRing H')
      (_ : HopfAlgebra k H') (_ : Algebra.FiniteType k H') (π : H →ₐc[k] H'), IsParabolic π ∧
      ∃ (Q : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)))
          (MonoidalCategoryStruct.tensorObj X
            ((algSpec (CommRingCat.of k)).obj (op B.toBunPoint.algebra))))
        (c' : Q.ConnectionAlongFst) (w : TorsorMapAlong π Q B.toBunPoint.torsor)
        (hc : w.IsCompatible c' B.connection),
        reductionSections B c' w hc ⟨_, pullbackSection_mem_horizontalSections m _ s⟩ = 0 := by
  obtain ⟨B, hB, m, H', i₁, i₂, π, hπ, Q, c', w, hc, hzero⟩ :=
    exists_parabolic_reduction_extension hH A hA s hs
  have hfin : Algebra.FiniteType k H' := .of_surjective (π : H →ₐ[k] H') hπ.1
  let s' : B.horizontalSections (coadjointComodule k H) :=
    ⟨_, pullbackSection_mem_horizontalSections m _ s⟩
  exact ⟨B, hB, m, H', i₁, i₂, hfin, π, hπ, Q, c', w, hc,
    (reductionSections_eq_zero_iff B c' w hc s').2 hzero⟩

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- The horizontal coadjoint sections of a reduction over a field are reflexive. -/
theorem isReflexive_reductionSections
    (B : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (hB : IsField B.toBunPoint.algebra) {H' : Type u} [CommRing H'] [HopfAlgebra k H']
    [Algebra.FiniteType k H']
    {Q : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)))
      (MonoidalCategoryStruct.tensorObj X
        ((algSpec (CommRingCat.of k)).obj (op B.toBunPoint.algebra)))}
    (c' : Q.ConnectionAlongFst) :
    Module.IsReflexive B.toBunPoint.algebra
      ((reductionPoint B c').horizontalSections (coadjointComodule k H')) := by
  have := finite_horizontalSections (reductionPoint B c') hB (coadjointComodule k H')
  let := hB.toField
  infer_instance

variable {σ : (fieldBundles X H).FullSubcategory → (localSystems X Z).points _⦋0⦌}
  {μ : ∀ {A B : (fieldBundles X H).FullSubcategory}, (A ⟶ B) → (hoObj (σ A) ⟶ hoObj (σ B))}
  {β : ∀ (A : (fieldBundles X H).FullSubcategory) (n : ℕ),
    ShiftDeformation A.1.toBunPoint.algebra (Fin n → A.1.toBunPoint.algebra) (σ A) →
      A.1.horizontalSections (coadjointComodule k H) →ₗ[A.1.toBunPoint.algebra]
        (Fin n → A.1.toBunPoint.algebra)}

/-- **The points of the singularities in the global nilpotent cone are the nilpotent sections**,
for pairings natural in the field and in reductions to parabolic subgroups. -/
theorem liesInCondition_nilpotentSupport_iff_isNilpotentSection (hH : IsReductive k H)
    (hη : IsClassifyingStack k H η)
    (hμ : ∀ {A B : (fieldBundles X H).FullSubcategory} (m : A ⟶ B)
      {v : (dgPoints (localSystems X Z) : SSet.{u + 1}) _⦋0⦌} {h : hoObj v.1.1 ⟶ hoObj (σ A)}
      {θ₀ : zeroHomology (algebraOf ((dgPoints.algebra (localSystems X Z)).app _ v)).1 →ₐ[k]
        A.1.toBunPoint.algebra},
      dgPoints.IsEvaluationAlong h θ₀ →
        dgPoints.IsEvaluationAlong (h ≫ μ m) (m.hom.toBunHom.map.hom.comp θ₀))
    (hval : ∀ {A B : (fieldBundles X H).FullSubcategory} (m : A ⟶ B)
      (s : A.1.horizontalSections (coadjointComodule k H)) d d',
      ShiftDeformation.IsPushforward (x := resolvedDGPoint d.point) d' (d.map ≫ μ m)
        (resolutionProj _ ≫ shiftNat m.hom.toBunHom.map.hom
          (coordinatewiseMap m.hom.toBunHom.map.hom)
          (coordinatewiseMap_smul m.hom.toBunHom.map.hom) 1) →
        β B 1 d' (fieldSectionPullback m s) 0 = m.hom.toBunHom.map.hom (β A 1 d s 0))
    (hβ : ∀ A, IsDeformationPairing (β A))
    (hLS : IsQuasiSmoothStack (localSystems X Z))
    (hP : ∀ (H' : Type u) [CommRing H'] [HopfAlgebra k H'] (π : H →ₐc[k] H') (Z' : Prestack k)
      (η' : classifyingPoints k H' ⟶ Z'.obj), IsParabolic π →
        IsClassifyingStack k H' η' → IsQuasiSmoothStack (localSystems X Z'))
    (hchartP : ∀ (H' : Type u) [CommRing H'] [HopfAlgebra k H'] (π : H →ₐc[k] H') (Z' : Prestack k)
      (η' : classifyingPoints k H' ⟶ Z'.obj), IsParabolic π →
        IsClassifyingStack k H' η' →
        ∀ (τ : (localSystems X Z').points _⦋0⦌) (L : CommAlgCat.{u} k), IsField L →
          (localSystems X Z').proj.app _ τ = constantVertex L →
          ∀ v : (dgPoints (localSystems X Z') : SSet.{u + 1}) _⦋0⦌,
            Nonempty (hoObj v.1.1 ≅ hoObj τ) → Nonempty (SmoothChartAt (localSystems X Z') v))
    (hind : ∀ (H' : Type u) [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
      (π : H →ₐc[k] H') (Z' : Prestack k) (η' : classifyingPoints k H' ⟶ Z'.obj) (f : Z' ⟶ Z),
      IsParabolic π → IsClassifyingStack k H' η' → IsInducedClassifyingMap π η' η f →
      ∀ (B : (fieldBundles X H).FullSubcategory)
        (Q : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)))
          (MonoidalCategoryStruct.tensorObj X
            ((algSpec (CommRingCat.of k)).obj (op B.1.toBunPoint.algebra))))
        (c' : Q.ConnectionAlongFst) (w : TorsorMapAlong π Q B.1.toBunPoint.torsor)
        (hc : w.IsCompatible c' B.1.connection),
      ∃ (τ : (localSystems X Z').points _⦋0⦌)
        (n : hoObj ((Hom.points (localSystemsMap X f)).app _ τ) ⟶ hoObj (σ B)),
        (localSystems X Z').proj.app _ τ = constantVertex B.1.toBunPoint.algebra ∧
        (∀ (v : (dgPoints (localSystems X Z) : SSet.{u + 1}) _⦋0⦌) a θ₀,
          dgPoints.IsEvaluationAlong (w := v) a θ₀ →
            dgPoints.IsEvaluationAlong (K := B.1.toBunPoint.algebra) (a ≫ n) θ₀) ∧
        ∀ s, reductionSections B.1 c' w hc s = 0 →
          ∀ d' d, ShiftDeformation.IsImage (σ' := τ) (localSystemsMap X f) n d' d → β B 1 d s = 0)
    (hexh : ∀ (H' : Type u) [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
      (π : H →ₐc[k] H') (Z' : Prestack k) (η' : classifyingPoints k H' ⟶ Z'.obj) (f : Z' ⟶ Z),
      IsParabolic π → IsClassifyingStack k H' η' → IsInducedClassifyingMap π η' η f →
      ∀ (B : (fieldBundles X H).FullSubcategory) (τ : (localSystems X Z').points _⦋0⦌)
        (n : hoObj ((Hom.points (localSystemsMap X f)).app _ τ) ⟶ hoObj (σ B)),
        (localSystems X Z').proj.app _ τ = constantVertex B.1.toBunPoint.algebra →
        (∀ (v : (dgPoints (localSystems X Z) : SSet.{u + 1}) _⦋0⦌) a θ₀,
          dgPoints.IsEvaluationAlong (w := v) a θ₀ →
            dgPoints.IsEvaluationAlong (K := B.1.toBunPoint.algebra) (a ≫ n) θ₀) →
        ∃ (τ' : (localSystems X Z').points _⦋0⦌) (a : hoObj τ ⟶ hoObj τ')
          (n' : hoObj ((Hom.points (localSystemsMap X f)).app _ τ') ⟶ hoObj (σ B))
          (Q : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)))
            (MonoidalCategoryStruct.tensorObj X
              ((algSpec (CommRingCat.of k)).obj (op B.1.toBunPoint.algebra))))
          (c' : Q.ConnectionAlongFst) (w : TorsorMapAlong π Q B.1.toBunPoint.torsor)
          (hc : w.IsCompatible c' B.1.connection)
          (β' : ∀ i : ℕ,
            ShiftDeformation B.1.toBunPoint.algebra (Fin i → B.1.toBunPoint.algebra) τ' →
              (reductionPoint B.1 c').horizontalSections (coadjointComodule k H') →ₗ[
                B.1.toBunPoint.algebra] (Fin i → B.1.toBunPoint.algebra)),
          (∀ (v : (dgPoints (localSystems X Z') : SSet.{u + 1}) _⦋0⦌) b θ₀,
            dgPoints.IsEvaluationAlong (w := v) b θ₀ →
              dgPoints.IsEvaluationAlong (K := B.1.toBunPoint.algebra) (b ≫ a) θ₀) ∧
          imageClass (Hom.points (localSystemsMap X f)) a ≫ n' = n ∧
          (∀ (v : (dgPoints (localSystems X Z) : SSet.{u + 1}) _⦋0⦌) b θ₀,
            dgPoints.IsEvaluationAlong (w := v) b θ₀ →
              dgPoints.IsEvaluationAlong (K := B.1.toBunPoint.algebra) (b ≫ n') θ₀) ∧
          IsDeformationPairing β' ∧ ∀ d' d,
            ShiftDeformation.IsImage (localSystemsMap X f) n' d' d →
              ∀ s, β B 1 d s = β' 1 d' (reductionSections B.1 c' w hc s))
    {A : (fieldBundles X H).FullSubcategory}
    {w : (dgPoints (localSystems X Z) : SSet.{u + 1}) _⦋0⦌}
    (hw : Nonempty (SmoothChartAt (localSystems X Z) w)) {a : hoObj w.1.1 ⟶ hoObj (σ A)}
    {θ : zeroHomology (algebraOf ((dgPoints.algebra (localSystems X Z)).app _ w)).1 →ₐ[k]
      A.1.toBunPoint.algebra}
    (ha : dgPoints.IsEvaluationAlong a θ) (s : A.1.horizontalSections (coadjointComodule k H))
    (T : chartFunctionals (localSystems X Z) w (θ : _ →+* A.1.toBunPoint.algebra))
    (hTs : ∀ (c : SmoothChartAt (localSystems X Z) w)
      (G : FreeGenerators (algebraOf ((dgPoints.algebra (localSystems X Z)).app _ c.chart.1)).1) g
      (d : ShiftDeformation A.1.toBunPoint.algebra (Fin 1 → A.1.toBunPoint.algebra) (σ A)),
      d.IsPushforward (chartClass c a)
        (G.shiftMap (θ.comp (zeroHomologyMap c.map)) (fun _ : Fin 1 => g)
          fun _ => (1 : Fin 1 → A.1.toBunPoint.algebra)) →
        (T.1 c).1 (homClass g) = β A 1 d s 0) :
    haveI : IsDomain A.1.toBunPoint.algebra := IsField.isDomain A.2
    LiesInOnCharts (localSystems X Z) w _ (nilpotentSupport X H η) T ↔
      A.1.IsNilpotentSection s := by
  refine @liesInCondition_nilpotentSupport_iff k _ _ (fieldBundles X H).FullSubcategory _
    (fun A => A.1.toBunPoint.algebra)
    (fun A => A.1.horizontalSections (coadjointComodule k H)) (fun A => inferInstance)
    (fun A => inferInstance) _ X H _ _ Z η σ μ (fun m => m.hom.toBunHom.map.hom) β
    (fun A s => A.1.IsNilpotentSection s) (fun m s => fieldSectionPullback m s)
    hμ hval hβ (fun A => A.2) hLS hP hchartP ?_ ?_ ?_ ?_ A w hw a θ ha s T hTs
  · exact fun {A B} m s hs => isNilpotentSection_of_pullback A.2 B.2 m.hom s _ rfl hs
  · intro A L hL δ
    obtain ⟨c, m, hm⟩ := exists_baseChange_hom A.1 (CommAlgCat.ofHom δ)
    exact ⟨⟨_, hL⟩, ⟨m⟩, AlgHom.id k L, (congrArg CommAlgCat.Hom.hom hm).symm⟩
  · intro A s hs
    obtain ⟨B, hB, m, H', i₁, i₂, hfin, π, hπ, Q, c', w, hc, hzero⟩ :=
      exists_reductionSections_eq_zero hH A.1 A.2 s hs
    obtain ⟨Z', η', f, hη', hf⟩ := exists_inducedClassifyingMap hη H' π
    obtain ⟨τ, n, hτ, hn, hβ0⟩ := hind H' π Z' η' f hπ hη' hf ⟨B, hB⟩ Q c' w hc
    exact ⟨⟨B, hB⟩, ⟨m⟩, H', i₁, i₂, π, Z', η', f, hπ, hη', hf, τ, n, hτ, hn, hβ0 _ hzero⟩
  · intro H' _ _ π Z' η' f hπ hη' hf B τ n hτ hn s
    have : Algebra.FiniteType k H' := .of_surjective (π : H →ₐ[k] H') hπ.1
    obtain ⟨τ', a', n', Q, c', w', hc, β', ha', hn', hne, hβ', him⟩ :=
      hexh H' π Z' η' f hπ hη' hf B τ n hτ hn
    exact ⟨τ', a', n', _, inferInstance, inferInstance, isReflexive_reductionSections B.1 B.2 c',
      β', reductionSections B.1 c' w' hc s, ha', hn', hne, hβ', fun d' d hd => him d' d hd s,
      isNilpotentSection_of_reductionSections_eq_zero B.1 c' w' hc hH hπ⟩

end LanglandsSpectral

end
