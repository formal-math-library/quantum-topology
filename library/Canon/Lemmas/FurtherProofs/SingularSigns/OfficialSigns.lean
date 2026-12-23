/-
Signs of the framings of the base points of a cobordism, and of the connection between them.
-/
import Canon.Lemmas.FurtherNotions.JoinedSigns.TameCobordisms
import Canon.Lemmas.FurtherProofs.SingularCobordism.Geometry
import Canon.Lemmas.FurtherProofs.SingularForms.Tame.SliceTerm
import Canon.Lemmas.FurtherProofs.SingularSigns.BaseSigns

/-!
# Signs over a cobordism of links

Over a cobordism between links with tame auxiliary data the framings of the base points of the ends,
and those of the connection between them, have signs that transport compares.

## Main results

* `SingularInstanton.AuxData.exists_hasFramingSigns`: the signs of the framings of a base point.
* `SingularInstanton.CobordismData.exists_hasBaseSigns_of_isTame`: **the signs** over a cobordism.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set SingularInstanton MeasureTheory Filter
open Metric (sphere)

noncomputable section

namespace FurtherProofs.Orbifold

set_option maxSynthPendingDepth 3

/-- **Signs of the framings** of an operator over the cylinder over a slice, which has framings. -/
theorem WeightedSpaces.IsLine.exists_hasFramingSigns {N : SliceDatum (𝓡 3)} {V : Set ℍ[ℝ]}
    {G : Gram} {𝒮 : WeightedSpaces N V G} {D : PairPath → PairPath} {v : N.UnitForm}
    {β : N.ZeroTerm} {σ : N.WeightSigns} (hD : 𝒮.IsLine D (v.switch β))
    (hσ : N.AreSmallSigns (v.complexPart β) β σ) :
    ∃ ς, (cylinderData V G).HasFramingSigns D ς ∧ ∃ b, (cylinderData V G).IsFraming D b := by
  have hl := SliceDatum.tendsto_switch v β
  choose! ς hς hς' using fun b => hD.exists_hasSign hσ hl.1 hl.2 (b := b)
  exact ⟨ς, ⟨fun hb => hς _ hb, fun hb hb' =>
    hD.hasRelSign hσ hl.1 hl.2 hb.1 hb'.1 (hς' _ hb) (hς' _ hb')⟩, hD.exists_isFraming hσ hl.1 hl.2⟩

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {M₁ M₀ : Form} {a₁ : AuxData Γ₁ M₁}
  {a₀ : AuxData Γ₀ M₀} {J₁ : TangentField Γ₁.link} {J₀ : TangentField Γ₀.link}
  {S : Set (ℝ × ℍ[ℝ])}

private local instance (ζ : SimpleFunction) : MeasurableSpace (ConeSphere ζ) := borel _

private local instance (ζ : SimpleFunction) : BorelSpace (ConeSphere ζ) := ⟨rfl⟩

open OrbifoldSpace in
/-- **Signs of the framings** of the base point of tame auxiliary data. -/
theorem _root_.SingularInstanton.AuxData.exists_hasFramingSigns {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M : Form} (a : AuxData Γ M)
    (ha : IsTame Γ.complement a.metric M a.perturbation) (J : TangentField Γ.link) :
    ∃ σ, (cylinderData Γ.complement a.metric).HasFramingSigns (endOperator Γ.complement a.metric
        a.perturbation (unitField a.metric J.toFun) a.basepoint) σ ∧
      ∃ b, (cylinderData Γ.complement a.metric).IsFraming (endOperator Γ.complement a.metric
        a.perturbation (unitField a.metric J.toFun) a.basepoint) b := by
  obtain ⟨-, -, hG, -, -, hA, hθ⟩ := a.isAdmissible
  obtain ⟨ζ, T, F, R, hζ, h⟩ := hG.exists_isSphere hA
  obtain ⟨P, -, hP⟩ := h.exists_sliceTerm_of_isTame (fun y => mem_regular_coneSphere hζ) ha
  have h' : IsSphere Γ.complement a.metric M R (sliceDatum P).bundle fun x : ConeSphere ζ => x.1 :=
    h
  have hj (x : (sliceDatum P).Slice) : ∃ e, IsLift (I := 𝓡 3) (I' := 𝓡 3)
      (OpenPartialHomeomorph.refl (ConeSphere ζ)) x e :=
    ⟨.refl _, contMDiffOn_id, contMDiffOn_id, mem_univ _, rfl, fun _ => mem_univ _, fun _ => rfl,
      fun _ => Iff.rfl⟩
  obtain ⟨f, -, hf, -⟩ := SliceDatum.exists_unitForm_readField (N := sliceDatum P) hζ hj h' J
  obtain ⟨𝒮, h𝒮⟩ := h'.exists_weightedSpaces
  have hB := h'.isConnection_toForm hθ
  have hs := (sliceDatum P).term.inner_limitTerm hB
  obtain ⟨ς, hς⟩ := SliceDatum.exists_areSmallSigns (SliceDatum.UnitForm.inner_complexPart _ hs) hs
  exact (h𝒮.isLine_endOperator h' (h.isTermOf hP) (h'.isReading.smoothOn_unitField
    (fun q hq => (h'.eq_inter_sphere.le hq).2) J) hf hθ hB rfl).exists_hasFramingSigns hς

/-- **The framings of the connection between the base points** over a cobordism between links with
tame auxiliary data have signs, which compare those of the framings of the base points. -/
theorem _root_.SingularInstanton.CobordismData.exists_hasBaseSigns_of_isTame
    (c : CobordismData S a₁ a₀) (hs₁ : IsTame Γ₁.complement a₁.metric M₁ c.secondary₁)
    (hs₀ : IsTame Γ₀.complement a₀.metric M₀ c.secondary₀)
    (ha₁ : IsTame Γ₁.complement a₁.metric M₁ a₁.perturbation)
    (ha₀ : IsTame Γ₀.complement a₀.metric M₀ a₀.perturbation)
    (j : AlmostComplexStructure S J₁ J₀) {J' : Gram4} (hJ : j.IsOrthogonalPart c J')
    {σ₁ σ₀ : Border PairPath PairPath → ℤ}
    (hσ₁ : (cylinderData Γ₁.complement a₁.metric).HasFramingSigns (endOperator Γ₁.complement
      a₁.metric a₁.perturbation (unitField a₁.metric J₁.toFun) a₁.basepoint) σ₁)
    (hσ₀ : (cylinderData Γ₀.complement a₀.metric).HasFramingSigns (endOperator Γ₀.complement
      a₀.metric a₀.perturbation (unitField a₀.metric J₀.toFun) a₀.basepoint) σ₀) :
    ∃ ρ, HasBaseSigns c j σ₁ σ₀ ρ := by
  obtain ⟨-, -, hG₁, -, -, hM₁, -⟩ := a₁.isAdmissible
  obtain ⟨-, -, hG₀, -, -, hM₀, -⟩ := a₀.isAdmissible
  obtain ⟨ζ₁, hζ₁, g₁, e₁⟩ := hG₁.exists_coneMetric
  obtain ⟨ζ₀, hζ₀, g₀, e₀⟩ := hG₀.exists_coneMetric
  obtain ⟨T₁, F₁, h₁⟩ := DoubleCover.exists_isSphere g₁ (e₁.symm ▸ hG₁) hM₁
  obtain ⟨T₀, F₀, h₀⟩ := DoubleCover.exists_isSphere g₀ (e₀.symm ▸ hG₀) hM₀
  have h₁' : IsSphere Γ₁.complement a₁.metric M₁ g₁.frameMatrix F₁ fun x => x.1 := e₁ ▸ h₁
  have h₀' : IsSphere Γ₀.complement a₀.metric M₀ g₀.frameMatrix F₀ fun x => x.1 := e₀ ▸ h₀
  obtain ⟨N₁, -, hN₁⟩ := h₁'.exists_sliceTerm_of_isTame (fun y => mem_regular_coneSphere hζ₁) ha₁
  obtain ⟨N₀, -, hN₀⟩ := h₀'.exists_sliceTerm_of_isTame (fun y => mem_regular_coneSphere hζ₀) ha₀
  obtain ⟨P₁, -, hP₁⟩ := h₁'.exists_sliceTerm_of_isTame (fun y => mem_regular_coneSphere hζ₁) hs₁
  obtain ⟨P₀, -, hP₀⟩ := h₀'.exists_sliceTerm_of_isTame (fun y => mem_regular_coneSphere hζ₀) hs₀
  obtain ⟨D, T, F, R, Z, hD, hF, hZ₁, hZ₀⟩ := (c.isCobordismBetween e₁ e₀).exists_cobordism hζ₁ hζ₀
    hM₁ hM₀ h₁ h₀ N₁ N₀
  exact c.exists_hasBaseSigns j hJ (c.hasProductSigns_of_isTame hs₁ hs₀ ha₁ ha₀ hJ) hD hF hζ₁
    hζ₀ h₁' h₀' (h₁'.isTermOf hN₁) (h₀'.isTermOf hN₀) (h₁'.isTermOf hP₁) (h₀'.isTermOf hP₀) Z hZ₁
      hZ₀ hσ₁ hσ₀

end FurtherProofs.Orbifold
