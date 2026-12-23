/-
Auxiliary data of a link with an arc for which given cobordisms are regular.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.FurtherProofs.SingularCobordism.Geometry
import Canon.Lemmas.FurtherProofs.SingularCobordism.Transverse
import Canon.Lemmas.FurtherProofs.SingularForms.FlatSections
import Canon.Lemmas.FurtherProofs.SingularForms.Meridian.Data
import Canon.Lemmas.FurtherProofs.SingularForms.Part
import Canon.Lemmas.FurtherProofs.SingularForms.SeriesPerturbation
import Canon.Lemmas.FurtherProofs.SingularForms.Tame.SliceTerm

/-!
# Generic perturbations at one end of cobordisms

For given metrics and model connections, finitely many cobordisms of links with arcs which have one
end in common are regular for generic perturbations at this end.  The perturbations at the other
ends may be given, or they are those at the common end.

## Main result

* `FurtherProofs.Orbifold.exists_isTransverse`: auxiliary data for which the cobordisms are
  regular.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Filter SingularInstanton TopologicalSpace Function
open InstantonFloer.Closed (CylinderData OrientedFrame)
open Metric (sphere)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

private local instance (ζ : SimpleFunction) : MeasurableSpace (ConeSphere ζ) := borel _

private local instance (ζ : SimpleFunction) : BorelSpace (ConeSphere ζ) := ⟨rfl⟩

private local instance (ζ : SimpleFunction) : SecondCountableTopology (ConeSphere ζ) :=
  inferInstanceAs (SecondCountableTopology (Metric.sphere (0 : ℍ[ℝ]) 1))

private local instance
    (D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    MeasurableSpace (ConeManifold D) := borel _

private local instance
    (D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    BorelSpace (ConeManifold D) := ⟨rfl⟩

private theorem isEndCutoff_endCutoff : IsEndCutoff endCutoff where
  contDiff := Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub
    contDiff_const)
  eq_zero _ h := Real.smoothTransition.zero_of_nonpos (by linarith)
  eq_one _ h := Real.smoothTransition.one_of_one_le (by linarith)
  strictMonoOn _ hs _ ht h :=
    Real.smoothTransition_lt_of_lt (by linarith [hs.1]) (by linarith [ht.2]) (by linarith)

/-- The bundle of a link with an arc, with the orthonormal frame of the metric. -/
private theorem exists_isSphere_frameMatrix {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {G : Gram} {M : Form}
    (hG : IsOrbifoldMetric Γ G) (hM : IsSingularModel Γ M) :
    ∃ (ζ : SimpleFunction) (g : ConeMetric ζ) (T : MetricFrame (𝓡 3) (ConeSphere ζ) 3)
      (F : QuaternionBundle T), IsDefiningFunction Γ ζ.toFun ∧ g.gram = G ∧
        IsSphere Γ.complement G M g.frameMatrix F fun x => x.1 := by
  obtain ⟨ζ, hζ, g, rfl⟩ := hG.exists_coneMetric
  obtain ⟨T, F, h⟩ := DoubleCover.exists_isSphere g hG hM
  exact ⟨hζ.simpleFunction, g, T, F, hζ, rfl, h⟩

variable {n₁ n₀ : ℕ} {Γ₁ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₁}
  {Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀} {G₀ : Gram} {M₁ M₀ : Form}
  {S P : Set (ℝ × ℍ[ℝ])} {G : Gram4} {A : PairPath}

/-- Tame auxiliary data have a regular slice term. -/
private theorem exists_sliceTerm (a : AuxData Γ₁ M₁) {ζ : SimpleFunction}
    {T : MetricFrame (𝓡 3) (ConeSphere ζ) 3} {F : QuaternionBundle T} {R : Gram}
    (hζ : IsDefiningFunction Γ₁ ζ.toFun)
    (ha : IsTame Γ₁.complement a.metric M₁ a.perturbation)
    (h : IsSphere Γ₁.complement a.metric M₁ R F fun x => x.1) :
    ∃ N : SliceTerm F, N.IsSmoothTerm ∧ N.IsRegular ∧
      ∀ B ∈ configurationSpace Γ₁.complement a.metric M₁,
        N.function (toForm Γ₁.complement R (fun x => x.1) F (B - M₁)) = a.perturbation B := by
  obtain ⟨N, hN, hNa⟩ := h.exists_sliceTerm_of_isTame (fun y => mem_regular_coneSphere hζ) ha
  exact ⟨N, hN, h.isRegular (h.isTermOf hNa) fun β hβ => (a.isAdmissible.1 β hβ).1, hNa⟩

variable {ζ₀ : SimpleFunction} {g₀ : ConeMetric ζ₀} {T₀ : MetricFrame (𝓡 3) (ConeSphere ζ₀) 3}
  {F₀ : QuaternionBundle T₀} {U : Opens (RegularPart (𝓡 3) (ConeSphere ζ₀))}
  {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o} {B₀ : InstantonFloer.Closed.Form U}
  {S₀ : SliceTerm F₀} {Q : ℕ → SliceTerm F₀}

/-- The slice term `N` is the perturbation of admissible data for which the cobordisms with the
incoming data `a` and the given geometry are regular. -/
private def IsGoodFor (a : AuxData Γ₁ M₁)
    (Γ₀ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n₀) (g₀ : ConeMetric ζ₀) (M₀ : Form)
    (S P : Set (ℝ × ℍ[ℝ])) (G : Gram4) (A : PairPath) (N : SliceTerm F₀) : Prop :=
  ∀ (f : Form → ℝ) (hf : IsAdmissible Γ₀ g₀.gram M₀ f M₀),
    (∀ B ∈ configurationSpace Γ₀.complement g₀.gram M₀,
      N.function (toForm Γ₀.complement g₀.frameMatrix (fun x => x.1) F₀ (B - M₀)) = f B) →
    ∀ c : CobordismData S a ⟨g₀.gram, f, M₀, hf⟩, c.sheet = P → c.metric = G → c.model = A →
      c.secondary₁ = 0 → c.secondary₀ = 0 → c.IsTransverse

/-- **Incoming cobordisms** are regular for generic perturbations of their outgoing ends. -/
private theorem IsGeometry.isGeneric_isGoodFor {a : AuxData Γ₁ M₁}
    (h : IsGeometry Γ₁ Γ₀ a.metric g₀.gram M₁ M₀ S P G A)
    (ha : IsTame Γ₁.complement a.metric M₁ a.perturbation) (hM₀ : IsSingularModel Γ₀ M₀)
    (hζ₀ : IsDefiningFunction Γ₀ ζ₀.toFun)
    (h₀ : IsSphere Γ₀.complement g₀.gram M₀ g₀.frameMatrix F₀ fun x => x.1) (he : F₀.IsPart e B₀)
    (hS : S₀.IsRegular) (hS' : S₀.IsSmoothTerm) (hO : S₀.IsOblique) (hQ : S₀.IsDense e B₀ Q) :
    S₀.IsGeneric Q (IsGoodFor a Γ₀ g₀ M₀ S P G A) := by
  obtain ⟨ζ₁, g₁, T₁, F₁, hζ₁, hg₁, h₁⟩ :=
    exists_isSphere_frameMatrix a.isAdmissible.2.2.1 a.isAdmissible.2.2.2.2.2.1
  obtain ⟨N, hN, hN', hNa⟩ := exists_sliceTerm a hζ₁ ha h₁
  rw [← hg₁] at h
  obtain ⟨D, T, F, R, Z, hD, hF, hZ₁, hZ₀⟩ := h.exists_cobordism hζ₁ hζ₀
    a.isAdmissible.2.2.2.2.2.1 hM₀ (hg₁ ▸ h₁) h₀ N S₀
  let W : F.Ends (Sum.elim (fun _ : Fin 1 => sliceDatum S₀) fun _ : Fin 1 => sliceDatum N)
      (Sum.elim (fun _ => 1) fun _ => -1) :=
    Z.relabel (b := Sum.swap) (Equiv.sumComm _ _).bijective
      (Sum.rec (fun k => Z.endAt (.inr k)) fun k => Z.endAt (.inl k))
      (by rintro (k | k) <;> norm_num) (by rintro (k | k) <;> rfl)
  have (k : Fin 1) : ConnectedSpace (sliceDatum N).Slice :=
    inferInstanceAs (ConnectedSpace (ConeSphere ζ₁))
  have : ConnectedSpace (sliceDatum S₀).Slice := inferInstanceAs (ConnectedSpace (ConeSphere ζ₀))
  refine (W.isGeneric he hS hS' hO (fun _ => hN') (fun _ => hN) (injective_of_subsingleton _)
    isEndCutoff_endCutoff hQ).mono fun N' hN' f hf hNf c hcs hcm hcA hc₁ hc₀ => ?_
  let Z' : F.Cobordism (fun _ : Fin 1 => sliceDatum N) fun _ : Fin 1 => sliceDatum N' :=
    Z.relabel bijective_id (Sum.rec (fun k => Z.endAt (.inl k)) fun k =>
      ⟨(Z.endAt (.inr k)).map, (Z.endAt (.inr k)).mem_source_map,
        (Z.endAt (.inr k)).isIdentification⟩) Z.sign_mul_self (by rintro (k | k) <;> rfl)
  subst hcs hcm hcA
  exact c.isTransverse_of_ends hc₁ hc₀ hD hF h₁ h₀ hNa hNf Z' hZ₁ hZ₀
    (hN'.congr rfl (b := Sum.swap) (by rintro (k | k) <;> rfl))

/-- **Cobordisms from a link to itself** are regular for generic perturbations of the link. -/
private theorem IsGeometry.isGeneric_self (h : IsGeometry Γ₀ Γ₀ g₀.gram g₀.gram M₀ M₀ S P G A)
    (hM₀ : IsSingularModel Γ₀ M₀) (hζ₀ : IsDefiningFunction Γ₀ ζ₀.toFun)
    (h₀ : IsSphere Γ₀.complement g₀.gram M₀ g₀.frameMatrix F₀ fun x => x.1) (he : F₀.IsPart e B₀)
    (hS : S₀.IsRegular) (hS' : S₀.IsSmoothTerm) (hO : S₀.IsOblique) (hQ : S₀.IsDense e B₀ Q) :
    S₀.IsGeneric Q fun N => ∀ (f : Form → ℝ) (hf : IsAdmissible Γ₀ g₀.gram M₀ f M₀),
      (∀ B ∈ configurationSpace Γ₀.complement g₀.gram M₀,
        N.function (toForm Γ₀.complement g₀.frameMatrix (fun x => x.1) F₀ (B - M₀)) = f B) →
      ∀ c : CobordismData S ⟨g₀.gram, f, M₀, hf⟩ ⟨g₀.gram, f, M₀, hf⟩, c.sheet = P →
        c.metric = G → c.model = A → c.secondary₁ = 0 → c.secondary₀ = 0 → c.IsTransverse := by
  obtain ⟨D, T, F, R, Z, hD, hF, hZ₁, hZ₀⟩ := h.exists_cobordism hζ₀ hζ₀ hM₀ hM₀ h₀ h₀ S₀ S₀
  let W : F.Ends (Sum.elim (fun _ : Fin 1 ⊕ Fin 1 => sliceDatum S₀) (Empty.elim : Empty → _))
      (Sum.elim (Sum.elim (fun _ => -1) fun _ => 1) Empty.elim) :=
    Z.relabel (Equiv.sumEmpty (Fin 1 ⊕ Fin 1) Empty).bijective
      (Sum.rec (Sum.rec (fun k => Z.endAt (.inl k)) fun k => Z.endAt (.inr k)) fun k => k.elim)
      (by rintro ((k | k) | ⟨⟨⟩⟩) <;> norm_num) (by rintro ((k | k) | ⟨⟨⟩⟩) <;> rfl)
  have : ConnectedSpace (sliceDatum S₀).Slice := inferInstanceAs (ConnectedSpace (ConeSphere ζ₀))
  have (k : Empty) : ConnectedSpace ((Empty.elim : Empty → SliceDatum (𝓡 3)) k).Slice := k.elim
  refine (W.isGeneric he hS hS' hO (fun k => k.elim) (fun k => k.elim) ?_
    isEndCutoff_endCutoff hQ).mono fun N' hN' f hf hNf c hcs hcm hcA hc₁ hc₀ => ?_
  · rintro (k | k) (l | l) hkl
    · exact congrArg _ (Subsingleton.elim k l)
    · norm_num at hkl
    · norm_num at hkl
    · exact congrArg _ (Subsingleton.elim k l)
  let Z' : F.Cobordism (fun _ : Fin 1 => sliceDatum N') fun _ : Fin 1 => sliceDatum N' :=
    Z.relabel bijective_id (Sum.rec
      (fun k => ⟨(Z.endAt (.inl k)).map, (Z.endAt (.inl k)).mem_source_map,
        (Z.endAt (.inl k)).isIdentification⟩)
      fun k => ⟨(Z.endAt (.inr k)).map, (Z.endAt (.inr k)).mem_source_map,
        (Z.endAt (.inr k)).isIdentification⟩) Z.sign_mul_self (by rintro (k | k) <;> rfl)
  subst hcs hcm hcA
  exact c.isTransverse_of_ends hc₁ hc₀ hD hF h₀ h₀ hNf hNf Z' hZ₁ hZ₀
    (hN'.congr rfl (b := Equiv.sumEmpty _ _) (by rintro ((k | k) | ⟨⟨⟩⟩) <;> rfl))

/-- **One more vertex.**  For an orbifold metric and a model connection of a link with an arc, for
a cobordism from the link to itself, and for finitely many cobordisms from links with tame auxiliary
data, there are tame auxiliary data for which all these cobordisms are regular. -/
theorem exists_isTransverse (hG : IsOrbifoldMetric Γ₀ G₀) (hM₀ : IsSingularModel Γ₀ M₀)
    (h : IsGeometry Γ₀ Γ₀ G₀ G₀ M₀ M₀ S P G A) {ι : Type} [Finite ι] {n : ι → ℕ}
    {Γ : ∀ i, ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n i)} {M : ι → Form}
    (a : ∀ i, AuxData (Γ i) (M i))
    (ha : ∀ i, IsTame (Γ i).complement (a i).metric (M i) (a i).perturbation)
    {S' P' : ι → Set (ℝ × ℍ[ℝ])} {G' : ι → Gram4} {A' : ι → PairPath}
    (h' : ∀ i, IsGeometry (Γ i) Γ₀ (a i).metric G₀ (M i) M₀ (S' i) (P' i) (G' i) (A' i)) :
    ∃ (f : Form → ℝ) (hf : IsAdmissible Γ₀ G₀ M₀ f M₀), IsTame Γ₀.complement G₀ M₀ f ∧
      (∀ c : CobordismData S ⟨G₀, f, M₀, hf⟩ ⟨G₀, f, M₀, hf⟩, c.sheet = P → c.metric = G →
        c.model = A → c.secondary₁ = 0 → c.secondary₀ = 0 → c.IsTransverse) ∧
      ∀ i, ∀ c : CobordismData (S' i) (a i) ⟨G₀, f, M₀, hf⟩, c.sheet = P' i → c.metric = G' i →
        c.model = A' i → c.secondary₁ = 0 → c.secondary₀ = 0 → c.IsTransverse := by
  obtain ⟨ζ₀, g₀, T₀, F₀, hζ₀, rfl, h₀⟩ := exists_isSphere_frameMatrix hG hM₀
  obtain ⟨U, o, e, hU, he⟩ := h₀.exists_isPart fun y => mem_regular_coneSphere hζ₀
  obtain ⟨D₀, hD₀, V, hV, hV', hDV⟩ :=
    h₀.exists_meridianData hG hM₀ (fun y => mem_regular_coneSphere hζ₀) hU he
  obtain ⟨k, D, c, S₀, hS', hS, hO, hSD⟩ := he.exists_isOblique
    (fun a ha f hf h0 hp => h₀.eq_zero_of_covForm hG hM₀ ha.1 hf h0 hp) hD₀ hV hV' hDV
  obtain ⟨D, hD⟩ := he.exists_generic_series hS hS' hSD fun R hR =>
    (he.isGeneric_isOntoAlong hS hS' hR).and
      ((h.isGeneric_self hM₀ hζ₀ h₀ he hS hS' hO hR).and (SliceTerm.isGeneric_forall fun i =>
        (h' i).isGeneric_isGoodFor (ha i) hM₀ hζ₀ h₀ he hS hS' hO hR))
  obtain ⟨B, hB⟩ := h₀.exists_forall_isTame hG hM₀ hU he D
  obtain ⟨c, N, hc, -, hNf, ⟨h1, h2⟩, h3, h4⟩ := hD B
  obtain ⟨f, hf, hf', hfN⟩ := hB c N hc hNf h1 h2
  exact ⟨f, hf', hf, h3 f hf' hfN, fun i => h4 i f hf' hfN⟩

end FurtherProofs.Orbifold
