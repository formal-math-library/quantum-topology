/-
The signs of the framings of the connection between the base points over a cobordism.
-/
import Canon.Lemmas.InstantonFloer.CobordismEnds
import Canon.Lemmas.InstantonFloer.StructureSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ConnectionLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.OrderZero
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TangentPath
import Canon.Lemmas.FurtherProofs.SingularCobordism.Ends
import Canon.Lemmas.FurtherProofs.SingularCobordism.Perturbation
import Canon.Lemmas.FurtherProofs.SingularCobordism.Reference
import Canon.Lemmas.FurtherProofs.SingularSigns.BordismLinearised
import Canon.Lemmas.FurtherProofs.SingularSigns.BordismSolutions
import Canon.Lemmas.FurtherProofs.SingularSigns.BordismStructure

/-!
# Signs of the connection between the base points

The I-orientations of a cobordism of links with an arc are the orientations of the linearised
operator of a connection between the base points of the two ends.  The framings of this operator
have signs, and transport to a complex linear operator compares them with the signs of the framings
of the base points.

## Main results

* `SingularInstanton.CobordismData.isReadAt`: the two ends.
* `SingularInstanton.CobordismData.exists_hasBaseSigns`: **the signs**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set SingularInstanton MeasureTheory Filter
open Metric (sphere)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (BorderFunction ImaginaryForm OrientsMoving complexSigns corner imaginarySymbol
  component liftForm readPath)

set_option maxSynthPendingDepth 3

section Reference

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {V : ℝ → Set ℍ[ℝ]} {G R : Gram4}
  {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]} [T2Space X] {N₁ N₀ : SliceDatum (𝓡 3)}
  {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀} {V₁ V₀ : Set ℍ[ℝ]}
  {G₁ G₀ R₁ R₀ : Gram} {M₁ M₀ : Form} {r₁ : N₁.Slice → ℍ[ℝ]} {r₀ : N₀.Slice → ℍ[ℝ]}

omit [I.Boundaryless] [MeasurableSpace X] [BorelSpace X] [T2Space X] in
/-- The time is a clock of the ends. -/
theorem IsCobordism.isClock (h : IsCobordism V G A₀ R F r) {c₁ c₀ : ℝ}
    (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) V R r V₁ R₁ r₁ c₁)
    (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) V R r V₀ R₀ r₀ c₀) :
    QuaternionBundle.Ends.IsClock W (fun x => (r x).1) (Sum.elim (fun _ => c₁) fun _ => c₀) := by
  refine ⟨contDiff_fst.contMDiff.comp h.isReading.contMDiff, fun k p hp => ?_⟩
  rcases k with k | k <;> obtain rfl := Subsingleton.elim k 0
  exacts [congrArg Prod.fst (hk₁.map_eq p hp), congrArg Prod.fst (hk₀.map_eq p hp)]

/-- **The linearised equations at a connection which is constant on the ends** have the Hessians of
the two constant connections as limits. -/
theorem QuaternionBundle.Cobordism.operator_mem_operators {Q : Family F Unit}
    (hQ : Q.metric () = 1) (hQc : Q.IsCylindrical W)
    {B₁ : N₁.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {B₀ : N₀.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hB₁ : N₁.bundle.IsConnection B₁) (hB₀ : N₀.bundle.IsConnection B₀) {a : X → FormSpace}
    (ha : F.theory.IsField a)
    (ha₁ : ∀ t < -1, ∀ y, a ((W.endAt (.inl 0)).map (t, y)) = liftForm (B₁ y))
    (ha₀ : ∀ t > 1, ∀ y, a ((W.endAt (.inr 0)).map (t, y)) = liftForm (B₀ y)) :
    Q.operator () a ∈ W.operators (N₁.term.limitTerm hB₁) (N₀.term.limitTerm hB₀) := by
  let B (k : Fin 1 ⊕ Fin 1) : (Sum.elim (fun _ => N₁) (fun _ => N₀) k : SliceDatum (𝓡 3)).Slice →
      PiLp 2 fun _ : Fin 3 => ℍ[ℝ] := match k with
    | .inl _ => B₁
    | .inr _ => B₀
  have hB (k : Fin 1 ⊕ Fin 1) :
      (Sum.elim (fun _ => N₁) (fun _ => N₀) k : SliceDatum (𝓡 3)).bundle.IsConnection (B k) := by
    rcases k with k | k
    exacts [hB₁, hB₀]
  have h1 := QuaternionBundle.Ends.operator_mem_operators (R := 1) hQc hQ hB ha ha.1 (.refl T a)
    fun k t y hk => by
      rcases k with k | k <;> obtain rfl := Subsingleton.elim k 0
      · exact ha₁ t (by simpa [lt_neg] using hk) y
      · exact ha₀ t (by simpa using hk) y
  refine (congrArg (QuaternionBundle.Ends.operators W) (funext fun k => ?_)).le h1
  rcases k with k | k <;> rfl

end Reference

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link}
  {S : Set (ℝ × ℍ[ℝ])} {ζ₁ ζ₀ : SimpleFunction}
  {T₁ : MetricFrame (𝓡 3) (ConeSphere ζ₁) 3} {T₀ : MetricFrame (𝓡 3) (ConeSphere ζ₀) 3}
  {F₁ : QuaternionBundle T₁} {F₀ : QuaternionBundle T₀} {R₁ R₀ : Gram} {R : Gram4}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4} {F : QuaternionBundle T}

private local instance (ζ : SimpleFunction) : MeasurableSpace (ConeSphere ζ) := borel _

private local instance (ζ : SimpleFunction) : BorelSpace (ConeSphere ζ) := ⟨rfl⟩

private local instance : MeasurableSpace (ConeManifold D) := borel _

private local instance : BorelSpace (ConeManifold D) := ⟨rfl⟩

open OrbifoldSpace in
/-- The complex structure of a field tangent to the link, as a one-form over the orbifold. -/
theorem IsSphere.exists_unitForm {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {ζ : SimpleFunction}
    {T : MetricFrame (𝓡 3) (ConeSphere ζ) 3} {F : QuaternionBundle T} {G R : Gram} {A : Form}
    {N : SliceTerm F} (h : IsSphere Γ.complement G A R F fun x : ConeSphere ζ => x.1)
    (hζ : IsDefiningFunction Γ ζ.toFun) (J : TangentField Γ.link) :
    ∃ v : (sliceDatum N).UnitForm, ∀ x : ConeSphere ζ, x.1 ∈ Γ.complement →
      v.toFun x = -readField G R (fun x : ConeSphere ζ => x.1) (unitField G J.toFun) x := by
  have hj (x : (sliceDatum N).Slice) : ∃ e, IsLift (I := 𝓡 3) (I' := 𝓡 3)
      (OpenPartialHomeomorph.refl (ConeSphere ζ)) x e :=
    ⟨.refl _, contMDiffOn_id, contMDiffOn_id, mem_univ _, rfl, fun _ => mem_univ _, fun _ => rfl,
      fun _ => Iff.rfl⟩
  obtain ⟨f, -, hf, -⟩ := SliceDatum.exists_unitForm_readField (N := sliceDatum N) hζ hj h J
  exact ⟨_, hf⟩

/-- **The ends of a cobordism** are read as the two links, if they keep the time. -/
theorem _root_.SingularInstanton.CobordismData.isReadAt (c : CobordismData S a₁ a₀)
    (hF : IsCobordism c.complement c.metric c.model R F
      fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
    (h₁ : IsSphere Γ₁.complement a₁.metric M₁ R₁ F₁ fun x => x.1)
    (h₀ : IsSphere Γ₀.complement a₀.metric M₀ R₀ F₀ fun x => x.1) {N₁ : SliceTerm F₁}
    {N₀ : SliceTerm F₀}
    {Z : F.Cobordism (fun _ : Fin 1 => sliceDatum N₁) fun _ : Fin 1 => sliceDatum N₀}
    (hZ₁ : ∀ p : ℝ × ConeSphere ζ₁, p.1 < 0 →
      (Z.endAt (.inl 0)).map p = (p.1, (toConeSphere ζ₁).symm p.2))
    (hZ₀ : ∀ p : ℝ × ConeSphere ζ₀, 0 < p.1 →
      (Z.endAt (.inr 0)).map p = (1 + p.1, (toConeSphere ζ₀).symm p.2)) :
    QuaternionBundle.Ends.IsReadAt Z (.inl 0) c.complement R
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
        Γ₁.complement R₁ (fun x : ConeSphere ζ₁ => x.1) 0 ∧
      QuaternionBundle.Ends.IsReadAt Z (.inr 0) c.complement R
        (fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
        Γ₀.complement R₀ (fun x : ConeSphere ζ₀ => x.1) 1 := by
  refine ⟨hF.isReadAt h₁ (fun p hp => ?_) fun t ht => ?_,
    hF.isReadAt h₀ (fun p hp => ?_) fun t ht => ?_⟩
  · have hp' : p.1 < 0 := by simpa using hp
    rw [hZ₁ p hp', add_zero]
    exact Prod.ext rfl (congrArg Subtype.val ((toConeSphere ζ₁).apply_symm_apply p.2))
  · have ht' : t < 0 := by simpa using ht
    rw [add_zero]
    exact c.complement_of_nonpos ht'.le
  · have hp' : 0 < p.1 := by simpa using hp
    rw [hZ₀ p hp', add_comm 1 p.1]
    exact Prod.ext rfl (congrArg Subtype.val ((toConeSphere ζ₀).apply_symm_apply p.2))
  · have ht' : 0 < t := by simpa using ht
    exact c.complement_of_one_le (by linarith)

/-- **The framings of the connection between the base points** over a cobordism have signs, which
compare those of the framings of the base points. -/
theorem _root_.SingularInstanton.CobordismData.exists_hasBaseSigns (c : CobordismData S a₁ a₀)
    (j : AlmostComplexStructure S J₁ J₀) {J' : Gram4} (hJ : j.IsOrthogonalPart c J')
    (hj : HasProductSigns c j) (hD : IsStructureOf D S c.metric)
    (hF : IsCobordism c.complement c.metric c.model R F
      fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q.1, toQuaternion q.2))
    (hζ₁ : IsDefiningFunction Γ₁ ζ₁.toFun) (hζ₀ : IsDefiningFunction Γ₀ ζ₀.toFun)
    (h₁ : IsSphere Γ₁.complement a₁.metric M₁ R₁ F₁ fun x => x.1)
    (h₀ : IsSphere Γ₀.complement a₀.metric M₀ R₀ F₀ fun x => x.1)
    {N₁ S₁ : SliceTerm F₁} {N₀ S₀ : SliceTerm F₀}
    (hN₁ : IsTermOf Γ₁.complement R₁ (fun x : ConeSphere ζ₁ => x.1) a₁.metric M₁ a₁.perturbation N₁)
    (hN₀ : IsTermOf Γ₀.complement R₀ (fun x : ConeSphere ζ₀ => x.1) a₀.metric M₀ a₀.perturbation N₀)
    (hS₁ : IsTermOf Γ₁.complement R₁ (fun x : ConeSphere ζ₁ => x.1) a₁.metric M₁ c.secondary₁ S₁)
    (hS₀ : IsTermOf Γ₀.complement R₀ (fun x : ConeSphere ζ₀ => x.1) a₀.metric M₀ c.secondary₀ S₀)
    (Z : F.Cobordism (fun _ : Fin 1 => sliceDatum N₁) fun _ : Fin 1 => sliceDatum N₀)
    (hZ₁ : ∀ p : ℝ × ConeSphere ζ₁, p.1 < 0 →
      (Z.endAt (.inl 0)).map p = (p.1, (toConeSphere ζ₁).symm p.2))
    (hZ₀ : ∀ p : ℝ × ConeSphere ζ₀, 0 < p.1 →
      (Z.endAt (.inr 0)).map p = (1 + p.1, (toConeSphere ζ₀).symm p.2))
    {σ₁ σ₀ : Border PairPath PairPath → ℤ}
    (hσ₁ : (cylinderData Γ₁.complement a₁.metric).HasFramingSigns (endOperator Γ₁.complement
      a₁.metric a₁.perturbation (unitField a₁.metric J₁.toFun) a₁.basepoint) σ₁)
    (hσ₀ : (cylinderData Γ₀.complement a₀.metric).HasFramingSigns (endOperator Γ₀.complement
      a₀.metric a₀.perturbation (unitField a₀.metric J₀.toFun) a₀.basepoint) σ₀) :
    ∃ ρ, HasBaseSigns c j σ₁ σ₀ ρ := by
  let r : ConeManifold D → ℝ × ℍ[ℝ] := fun q => (q.1, toQuaternion q.2)
  have h₁' : IsSphere Γ₁.complement a₁.metric M₁ R₁ (sliceDatum N₁).bundle
      fun x : ConeSphere ζ₁ => x.1 := h₁
  have h₀' : IsSphere Γ₀.complement a₀.metric M₀ R₀ (sliceDatum N₀).bundle
      fun x : ConeSphere ζ₀ => x.1 := h₀
  obtain ⟨hk₁, hk₀⟩ := c.isReadAt hF h₁ h₀ hZ₁ hZ₀
  have hr : QuaternionBundle.Ends.IsClock Z (fun x => (r x).1)
      (Sum.elim (fun _ => 0) fun _ => 1 : Fin 1 ⊕ Fin 1 → ℝ) := by
    exact hF.isClock hk₁ hk₀
  -- the two-forms
  obtain ⟨v₁, hv₁⟩ : ∃ v₁ : (sliceDatum N₁).UnitForm, ∀ x : ConeSphere ζ₁, x.1 ∈ Γ₁.complement →
      v₁.toFun x = -readField a₁.metric R₁ (fun x : ConeSphere ζ₁ => x.1)
        (unitField a₁.metric J₁.toFun) x := h₁.exists_unitForm hζ₁ J₁
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : (sliceDatum N₀).UnitForm, ∀ x : ConeSphere ζ₀, x.1 ∈ Γ₀.complement →
      v₀.toFun x = -readField a₀.metric R₀ (fun x : ConeSphere ζ₀ => x.1)
        (unitField a₀.metric J₀.toFun) x := h₀.exists_unitForm hζ₀ J₀
  obtain ⟨w, hw, hwv, -⟩ := hD.exists_twoForm hF (fun t x hx => hx.2.1)
    hJ.toIsOrbifoldComplex hJ.isometry
    zero_le_one hk₁ hk₀ (fun t ht x hx => c.metric_of_nonpos ht.le hx)
    (fun t ht x hx => c.metric_of_one_le ht.le hx) hv₁ hv₀
    (fun t ht x hx u => hJ.ends₁ t (by linarith) x hx.1 (fun i θ h => hx.2 (.inl ⟨i, θ, h⟩)) u)
    (fun t ht x hx u => hJ.ends₀ t (by linarith) x hx.1 (fun i θ h => hx.2 (.inl ⟨i, θ, h⟩)) u)
  -- the operator
  have : PreconnectedSpace (sliceDatum N₁).Slice :=
    inferInstanceAs (PreconnectedSpace (ConeSphere ζ₁))
  have : PreconnectedSpace (sliceDatum N₀).Slice :=
    inferInstanceAs (PreconnectedSpace (ConeSphere ζ₀))
  obtain ⟨Q, hQ, hQc, hQp, hQt, -⟩ := hF.exists_family h₁' h₀' hk₁ hk₀
    (fun t ht x hx => (c.model_ends.1 t ht.le x hx).2)
    (fun t ht x hx => (c.model_ends.2 t ht.le x hx).2) hN₁ hN₀ hS₁ hS₀
  have hθ₁ := a₁.isAdmissible.2.2.2.2.2.2
  have hθ₀ := a₀.isAdmissible.2.2.2.2.2.2
  obtain ⟨a, ha, hac, ha₁, ha₀⟩ := hF.exists_isConnection_reference h₁' h₀' hk₁ hk₀ hθ₁ hθ₀
  obtain ⟨C, hC⟩ := QuaternionBundle.Ends.exists_isEmbedded Z
  have hL := hF.isReadAs_operator hC hQ hQp ha (A := c.baseConnection) hac
  have hL' : F.IsDiracOver (fun x => (r x).1) (Q.operator () a) :=
    Family.exists_operator_eq_diracOperator hC hQ hQt ha
  obtain ⟨𝒮⟩ := hF.nonempty_bordismSpaces
  have hLD : 𝒮.IsOperator hr.isExponent
      (cobordismOperator c.complement c.metric c.perturbation c.baseConnection)
      (Q.operator () a) := by
    obtain ⟨B, hB, e⟩ := hL'
    rw [e] at hL ⊢
    exact 𝒮.isOperator hF hr hB hL
  have hB₁ := h₁'.isConnection_toForm hθ₁
  have hB₀ := h₀'.isConnection_toForm hθ₀
  have hLW : Q.operator () a ∈ Z.operators ((sliceDatum N₁).term.limitTerm hB₁)
      ((sliceDatum N₀).term.limitTerm hB₀) :=
    QuaternionBundle.Cobordism.operator_mem_operators hQ hQc hB₁ hB₀ ha ha₁ ha₀
  -- the signs
  obtain ⟨𝒮₁, h𝒮₁⟩ := h₁'.exists_weightedSpaces
  obtain ⟨𝒮₀, h𝒮₀⟩ := h₀'.exists_weightedSpaces
  have hs₁ := (sliceDatum N₁).term.inner_limitTerm hB₁
  have hs₀ := (sliceDatum N₀).term.inner_limitTerm hB₀
  obtain ⟨ς₁, hς₁⟩ := SliceDatum.exists_areSmallSigns (v₁.inner_complexPart hs₁) hs₁
  obtain ⟨ς₀, hς₀⟩ := SliceDatum.exists_areSmallSigns (v₀.inner_complexPart hs₀) hs₀
  obtain ⟨δ, hδ⟩ := QuaternionBundle.Cobordism.exists_areSmallSigns hwv hς₁ hς₀
  have hD₁ := h𝒮₁.isLine_endOperator h₁' hN₁
    (h₁'.isReading.smoothOn_unitField (fun q hq => (h₁'.eq_inter_sphere.le hq).2) J₁) hv₁ hθ₁
      hB₁ rfl
  have hD₀ := h𝒮₀.isLine_endOperator h₀' hN₀
    (h₀'.isReading.smoothOn_unitField (fun q hq => (h₀'.eq_inter_sphere.le hq).2) J₀) hv₀ hθ₀
      hB₀ rfl
  obtain ⟨ρ, h2, h3, h4⟩ := exists_framingSigns hr hF h₁' h₀' hk₁ hk₀ h𝒮₁ h𝒮₀ hw hwv hL hL' hLW hδ
    ((hς₁.eventually_isInvertible.and hς₀.eventually_isInvertible).mono fun ε h => ⟨h.1.1, h.2.1⟩)
    hLD hD₁ hD₀ hς₁ hς₀ hσ₁ hσ₀
  exact ⟨ρ, h2, h3, fun hb hb₁ hb₀ => hJ.hasTransportSign_iff.trans (h4 hb hb₁ hb₀), hj⟩

end FurtherProofs.Orbifold
