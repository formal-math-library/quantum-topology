/-
The Thom class of a fixed divisor.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.OpenEmbedding
import Canon.Lemmas.GromovWitten.VirtualClass.FormChart
import Canon.Lemmas.GromovWitten.VirtualClass.PointClass
import Canon.Lemmas.GromovWitten.VirtualClass.ZeroClass
import Canon.Lemmas.RelativeCohomology.Excision

/-!
# The Thom class of a fixed divisor

Let `p` be a fixed effective divisor on the sphere.  By excision the equivariant cohomology of the
effective divisors, relative to those other than `p`, is that of the vectors of a chart, relative to
those other than zero.  So it contains exactly one class that is the Thom class in the chart.  Its
absolute class is the product of the classes of the coordinate hyperplanes through `p`.

## Main definitions

* `GromovWitten.FormSpace.thomClass`: the Thom class.

## Main results

* `GromovWitten.FormSpace.bijective_map_borelChart`: excision.
* `GromovWitten.FormSpace.of_forget_thomClass`: the absolute class.
-/

open Set Topology AlgebraicTopology OpenCochains StableMappingClass.Recon StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.FormSpace

attribute [local instance] nonzeroSeqAction

variable {m : ℕ} (j : Fin (m + 1))

/-- The part of the homotopy quotient off the divisor `j [0] + (m - j) [∞]`. -/
def offPoint : Set (HomotopyQuotient Unit (FormSpace m)) :=
  toHomotopyQuotient '' {p | p.1 ≠ point j}

/-- A class lies off the fixed divisor when its divisor is another one. -/
theorem toHomotopyQuotient_mem_offPoint {p : FormSpace m × (Unit → NonzeroSeq)} :
    toHomotopyQuotient p ∈ offPoint j ↔ p.1 ≠ point j := by
  refine ⟨fun ⟨q, hq, h⟩ h0 => hq ?_, fun h => mem_image_of_mem _ h⟩
  obtain ⟨t, ht⟩ := toOrbitSpace_eq_iff.1 h
  rw [← congrArg Prod.fst ht]
  exact (congrArg (t.1 • ·) h0).trans (smul_point t.1 j)

/-- The chart of the homotopy quotient. -/
def borelChart :
    C(HomotopyQuotient Unit (WeightVector (chartWeight j)), HomotopyQuotient Unit (FormSpace m)) :=
  homotopyQuotientMap id (chart j) (chart_smul j)

/-- The vectors other than zero are the divisors other than the fixed one. -/
theorem preimage_offPoint :
    borelChart j ⁻¹' offPoint j = WeightVector.offOrigin (chartWeight j) := by
  ext z
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective z
  exact (toHomotopyQuotient_mem_offPoint j (p := (chart j p.1, p.2))).trans
    ((chart_eq_point_iff j).not.trans WeightVector.toHomotopyQuotient_mem_offOrigin.symm)

/-- The vectors other than zero go to the divisors other than the fixed one. -/
theorem mapsTo_borelChart :
    MapsTo (borelChart j) (WeightVector.offOrigin (chartWeight j)) (offPoint j) :=
  (preimage_offPoint j).ge

/-- The divisors other than the fixed one are open. -/
theorem isOpen_offPoint : IsOpen (offPoint j) := by
  have h : mk ⁻¹' {x : FormSpace m | x ≠ point j} = ⋃ i, ⋃ _ : i ≠ j, {a | a.1 i ≠ 0} := by
    ext a
    simp [mk_eq_point_iff]
  have h1 : IsOpen {x : FormSpace m | x ≠ point j} := by
    refine isOpenQuotientMap_mk.isQuotientMap.isOpen_preimage.1 (h ▸ ?_)
    exact isOpen_biUnion fun i _ =>
      isOpen_ne.preimage ((continuous_apply i).comp continuous_subtype_val)
  exact (isOpenQuotientMap_toOrbitSpace (⊤ : Subgroup (Unit → ℂˣ))).isOpenMap _
    (h1.preimage continuous_fst)

/-- **Excision.** -/
theorem bijective_map_borelChart (n : ℕ) : Function.Bijective
    (relativeCohomology.map ℂ ℂ n (borelChart j) (mapsTo_borelChart j)) := by
  have hj : IsOpenEmbedding (borelChart j) :=
    isOpenEmbedding_homotopyQuotientMap (chart_smul j) (isOpenEmbedding_chart j)
  have h : ∀ T (hT : MapsTo (borelChart j) T (offPoint j)), borelChart j ⁻¹' offPoint j = T →
      Function.Bijective (relativeCohomology.map ℂ ℂ n (borelChart j) hT) := by
    rintro _ hT rfl
    refine relativeCohomology.bijective_map_excision (R := ℂ) (A := ℂ) _ hj.isEmbedding _ ?_ n _
    rw [hj.isOpen_range.interior_eq, (isOpen_offPoint j).interior_eq]
    refine eq_univ_of_forall fun z => or_iff_not_imp_right.2 fun hz => ?_
    obtain ⟨⟨x, e⟩, rfl⟩ := Quotient.mk_surjective z
    have hx : x = point j := not_not.1 (mt (toHomotopyQuotient_mem_offPoint j (p := (x, e))).2 hz)
    exact ⟨toHomotopyQuotient (0, e), congrArg (fun x => toHomotopyQuotient (x, e))
      (((chart_eq_point_iff j).2 rfl).trans hx.symm)⟩
  exact h _ _ (preimage_offPoint j)

section Thom

attribute [local instance] nonzeroFormAction pairSeqAction continuousSMul_pairSeqAction

variable {m : ℕ} (j : Fin (m + 1 + 1))

/-- The coefficients other than that of `z^j`. -/
def otherCoeff (i : Fin (m + 1)) : C(FormPair (m + 1), ℂ) :=
  ⟨fun x => x.1.1 (j.succAbove i),
    (continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)⟩

/-- A divisor other than the fixed one has another coefficient which is not zero. -/
theorem mapsTo_formHomeomorph_symm :
    MapsTo (formHomeomorph (m + 1)).symm (offPoint j) (offZeros ⊤ (otherCoeff j)) := by
  rintro _ ⟨⟨x, e⟩, hx, rfl⟩
  obtain ⟨a, rfl⟩ := isOpenQuotientMap_mk.surjective x
  obtain ⟨i, hi, ha⟩ : ∃ i, i ≠ j ∧ a.1 i ≠ 0 := by
    simpa [mk_eq_point_iff] using hx
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hi
  exact ⟨(a, e), ⟨i, ha⟩, ((formHomeomorph (m + 1)).symm_apply_eq.2 rfl).symm⟩

/-- The **Thom class of a fixed divisor**: the class relative to the other divisors that is the Thom
class in the chart. -/
def thomClass : relativeCohomology ℂ (HomotopyQuotient Unit (FormSpace (m + 1))) ℂ (offPoint j)
    (2 * (m + 1)) :=
  (Equiv.ofBijective _ (bijective_map_borelChart j _)).symm
    ((WeightVector.atlas (chartWeight j)).thomClass ℂ)

/-- It is the Thom class in the chart. -/
theorem map_borelChart_thomClass :
    relativeCohomology.map ℂ ℂ _ (borelChart j) (mapsTo_borelChart j) (thomClass j) =
      (WeightVector.atlas (chartWeight j)).thomClass ℂ :=
  (Equiv.ofBijective _ (bijective_map_borelChart j _)).apply_symm_apply _

/-- A relative class is the Thom class if it is the class of the origin along the fibres. -/
theorem eq_thomClass {τ : relativeCohomology ℂ (HomotopyQuotient Unit (FormSpace (m + 1))) ℂ
    (offPoint j) (2 * (m + 1))} (h : ∀ (e : Unit → NonzeroSeq) (f : C(Fin (m + 1) → ℂ, _))
      (_ : ∀ v, f v = toHomotopyQuotient (chart j v, e)) (hf : MapsTo f {0}ᶜ (offPoint j)),
      relativeCohomology.map ℂ ℂ (2 * (m + 1)) f hf τ = originClass ℂ m) : τ = thomClass j := by
  refine ((Equiv.symm_apply_eq _).2
    ((WeightVector.atlas (chartWeight j)).eq_thomClass fun l x => ?_).symm).symm
  exact (relativeCohomology.map_map ℂ ℂ _ _ _ _ _ _ fun v hv => mapsTo_borelChart j
    (OrbiChart.mapsTo_fibre _ x hv)).trans (h (fun _ => hyperplaneSeq x.1) _ (fun _ => rfl) _)

/-- The absolute class of the Thom class, and the Thom class along a family of polynomials. -/
private theorem thomClass_spec :
    ComplexCohomology.of (2 * (m + 1)) (relativeCohomology.forget ℂ _ ℂ _ _ (thomClass j)) =
        (pointClass j : ComplexCohomology (HomotopyQuotient Unit (FormSpace (m + 1)))) ∧
      ∀ {V : Type} [TopologicalSpace V] [ContractibleSpace V] {s : C(V, FormPair (m + 1))}
        {π : C(V, Fin (m + 1) → ℂ)} (_ : ∀ v i, (s v).1.1 (j.succAbove i) = π v i)
        {f : C(V, HomotopyQuotient Unit (FormSpace (m + 1)))}
        (_ : ∀ v, f v = toHomotopyQuotient (mk (s v).1, (s v).2)) {S : Set V}
        (hS : MapsTo f S (offPoint j)) (hS' : MapsTo π S ({0}ᶜ : Set (Fin (m + 1) → ℂ))),
        relativeCohomology.map ℂ ℂ (2 * (m + 1)) f hS (thomClass j) =
          relativeCohomology.map ℂ ℂ (2 * (m + 1)) π hS' (originClass ℂ m) := by
  let Φ : C(OrbitSpace (⊤ : Subgroup ((Unit → ℂˣ) × ℂˣ)) (FormPair (m + 1)),
    HomotopyQuotient Unit (FormSpace (m + 1))) := formHomeomorph (m + 1)
  let Ψ : C(HomotopyQuotient Unit (FormSpace (m + 1)),
    OrbitSpace (⊤ : Subgroup ((Unit → ℂˣ) × ℂˣ)) (FormPair (m + 1))) :=
      (formHomeomorph (m + 1)).symm
  have hΦ : Ψ.comp Φ = ContinuousMap.id _ :=
    ContinuousMap.ext (formHomeomorph (m + 1)).symm_apply_apply
  have hΨ : Φ.comp Ψ = ContinuousMap.id _ :=
    ContinuousMap.ext (formHomeomorph (m + 1)).apply_symm_apply
  obtain ⟨τ, hτ, hs⟩ := exists_zeroClass (f := otherCoeff j) (K := ⊤)
    (χ := fun i => coeffCharacter (j.succAbove i)) (fun i k x => rfl)
    (fun i => coeffFrame (m + 1) (j.succAbove i))
    (fun i => evenPullback Φ ⟨coeffClass (m + 1) (j.succAbove i), isEvenClass_coeffClass _⟩)
    fun i => by
      refine (singularCohomologyRingMap_of _ _ _ _).trans (congrArg _ ?_)
      rw [singularCohomologyB.map_map]
      exact (congrArg (fun g => singularCohomologyB.map ℂ ℂ 2 g _) hΦ).trans
        (LinearMap.congr_fun (singularCohomologyB.map_id ℂ ℂ 2) _)
  have key : ∀ {V : Type} [TopologicalSpace V] [ContractibleSpace V] {s : C(V, FormPair (m + 1))}
      {π : C(V, Fin (m + 1) → ℂ)} (_ : ∀ v i, (s v).1.1 (j.succAbove i) = π v i)
      {f : C(V, HomotopyQuotient Unit (FormSpace (m + 1)))}
      (_ : ∀ v, f v = toHomotopyQuotient (mk (s v).1, (s v).2)) {S : Set V}
      (hS : MapsTo f S (offPoint j)) (hS' : MapsTo π S ({0}ᶜ : Set (Fin (m + 1) → ℂ))),
      relativeCohomology.map ℂ ℂ (2 * (m + 1)) f hS
          (relativeCohomology.map ℂ ℂ _ Ψ (mapsTo_formHomeomorph_symm j) τ) =
        relativeCohomology.map ℂ ℂ (2 * (m + 1)) π hS' (originClass ℂ m) :=
    fun {V} _ _ s π hπ f hf S hS hS' => by
      have h1 : Ψ.comp f = (toOrbitSpace ⊤).comp s := ContinuousMap.ext fun v =>
        (formHomeomorph (m + 1)).symm_apply_eq.2 (hf v)
      have h2 : MapsTo (Ψ.comp f) S (offZeros ⊤ (otherCoeff j)) := fun v hv =>
        mapsTo_formHomeomorph_symm j (hS hv)
      refine (relativeCohomology.map_map ℂ ℂ _ _ _ _ _ _ h2).trans ?_
      exact (LinearMap.congr_fun (relativeCohomology.map_congr ℂ ℂ _ _ (h1 ▸ h2) h1) τ).trans
        (hs s π hπ _ hS')
  let s (e : Unit → NonzeroSeq) : C(Fin (m + 1) → ℂ, FormPair (m + 1)) :=
    ⟨fun v => (chartForm j v, e), (chartForm j).continuous.prodMk continuous_const⟩
  rw [← eq_thomClass j fun e f hf hm => (key (s := s e) (π := ContinuousMap.id _)
    (chartForm_succAbove j) hf hm fun _ hv => hv).trans
      (LinearMap.congr_fun (relativeCohomology.map_id ℂ ℂ _ _ _) _)]
  refine ⟨?_, key⟩
  rw [relativeCohomology.forget_map]
  refine (singularCohomologyRingMap_of _ _ _ _).symm.trans ((congrArg _ hτ).trans ?_)
  rw [← map_prod]
  refine (singularCohomologyRingMap_map _ _ _ _).trans ?_
  refine (congrArg (fun g => ComplexCohomology.pullback g _) hΨ).trans
    ((AlgHom.congr_fun (singularCohomologyRingMap_id ℂ) _).trans (congrArg Subtype.val ?_))
  rw [pointClass, ← Finset.compl_singleton, ← Fin.image_succAbove_univ,
    Finset.prod_image fun _ _ _ _ h => Fin.succAbove_right_injective h]

/-- **The Thom class and the hyperplanes.**  The absolute class of the Thom class is the product of
the classes of the hyperplanes `a_i = 0` with `i ≠ j`. -/
theorem of_forget_thomClass :
    ComplexCohomology.of (2 * (m + 1)) (relativeCohomology.forget ℂ _ ℂ _ _ (thomClass j)) =
      (pointClass j : ComplexCohomology (HomotopyQuotient Unit (FormSpace (m + 1)))) :=
  (thomClass_spec j).1

/-- **The Thom class along a family of polynomials** over a contractible space is the pull-back of
the class of the origin by the coefficients `a_i` with `i ≠ j`. -/
theorem map_thomClass {V : Type} [TopologicalSpace V] [ContractibleSpace V]
    {s : C(V, FormPair (m + 1))} {π : C(V, Fin (m + 1) → ℂ)}
    (hπ : ∀ v i, (s v).1.1 (j.succAbove i) = π v i)
    {f : C(V, HomotopyQuotient Unit (FormSpace (m + 1)))}
    (hf : ∀ v, f v = toHomotopyQuotient (mk (s v).1, (s v).2)) {S : Set V}
    (hS : MapsTo f S (offPoint j)) (hS' : MapsTo π S ({0}ᶜ : Set (Fin (m + 1) → ℂ))) :
    relativeCohomology.map ℂ ℂ (2 * (m + 1)) f hS (thomClass j) =
      relativeCohomology.map ℂ ℂ (2 * (m + 1)) π hS' (originClass ℂ m) :=
  (thomClass_spec j).2 hπ hf hS hS'

end Thom

end GromovWitten.FormSpace
