/-
The moduli spaces of a connected sum whose path has the discs of the diagram.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.CarriedTransversality
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Proofs.CarriedRegular
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Proofs.DiscreteOrbits
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.CarriedModel
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.CarriedClasses
import Canon.Lemmas.FurtherTheory.FloerNaturality.PlainNeck.Proofs.PlainCount
import Canon.Lemmas.FloerTheory.Naturality.StabilisationCounts

/-!
# The moduli spaces of a connected sum

When the path on the model of a long neck has the discs of the diagram, so has the path of the
connected sum: its discs of low index are cut out transversally, and those of index one correspond
to the discs of the diagram, with the same multiplicities away from the neck.

## Main results

* `FurtherTheory.FloerNaturality.Placement.hasRegularLowDiscs_of_hasDiagramDiscs`: low index.
* `FurtherTheory.FloerNaturality.Placement.exists_homeomorph_of_hasDiagramDiscs`: index one.
-/

open Set Metric Topology Filter HeegaardFloer FloerAnalysis FloerTheory.NaturalityStabilisation
open FloerAnalysis.AnalyticBridge (pointed data)
open FloerAnalysis.Stab (oldMap modelDiagram)
open FloerAnalysis.Degeneration (Cls Orbits)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherTheory.FloerNaturality

/-- If each labelled group holds only classes with the property and every inhabited class with the
property is in exactly one group, then the discs of the classes with the property are those of
the groups. -/
theorem exists_equiv_groups {α ι : Type*} {O : α → Type*} {p : α → Prop} {R : ι → α → Prop}
    (hp : ∀ c φ, R c φ → p φ) (hex : ∀ φ, p φ → Nonempty (O φ) → ∃ c, R c φ)
    (hu : ∀ c c' φ, R c φ → R c' φ → c = c') :
    ∃ e : (Σ c, Σ φ : {φ // R c φ}, O φ.1) ≃ Σ φ : {φ // p φ}, O φ.1,
      ∀ t, (e t).1.1 = t.2.1.1 := by
  refine ⟨Equiv.ofBijective (fun t => ⟨⟨t.2.1.1, hp _ _ t.2.1.2⟩, t.2.2⟩) ⟨?_, ?_⟩, fun _ => rfl⟩
  · rintro ⟨c, ⟨φ, h⟩, o⟩ ⟨c', ⟨φ', h'⟩, o'⟩ he
    cases he
    obtain rfl := hu c c' φ h h'
    rfl
  · rintro ⟨⟨φ, h⟩, o⟩
    obtain ⟨c, hc⟩ := hex φ h ⟨o⟩
    exact ⟨⟨c, ⟨φ, hc⟩, o⟩, rfl⟩

section Model

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {D : PointedDiagram} {A : AnalyticData D}
  {J : MinusContinuation.DiagramPath D} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {P : MinusContinuation.DiagramPath (modelDiagram D c hc hdis)}
  {c₀ : BoundaryCoordinates D.Surface 1} {G : Set D.Generator}

/-- **The discs of index one correspond**, with the same multiplicities away from the neck. -/
theorem HasDiagramDiscs.exists_homeomorph (h : HasDiagramDiscs c₀ G J P) (hJ : A.IsPath J)
    (hlow : IsLowRegular 3 G J) {l : ℝ} (hl : Stab.IsShrunkCoordinate c c₀ l) (hl4 : 4 * l ≤ 1)
    (hdis₀ : Disjoint (c₀.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
    {x y : D.Generator} (hx : x ∈ G) (hy : y ∈ G) :
    ∃ Θ : IndexOneModuli (range ∘ D.lower) (range ∘ D.upper) J x.1 y.1 ≃ₜ
        IndexOneModuli (range ∘ (modelDiagram D c hc hdis).lower)
          (range ∘ (modelDiagram D c hc hdis).upper) P (Stab.modelGenerator hc hdis x).1
          (Stab.modelGenerator hc hdis y).1,
      ∀ u, ∃ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) u.1.1 f ∧
        IsClassOver (hc := hc) (hdis := hdis) c₀ f (Θ u).1.1 := by
  -- the groups are those of one domain, taken to vanish on the circles
  set U := offCurves (range ∘ D.lower) (range ∘ D.upper)
  let I := {f : D.Surface → ℤ // (∀ q ∉ U, f q = 0) ∧ ∃ φ : Cls D.lower D.upper x y,
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f}
  have huniq : ∀ {φ : Cls D.lower D.upper x y} {f f' : D.Surface → ℤ},
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f' → ∀ q ∈ U, f q = f' q :=
    fun hf hf' q hq => (hf' q hq _).1 ((hf q hq _).2 rfl)
  have hI : ∀ (f f' : I) (φ : Cls D.lower D.upper x y),
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f.1 →
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f'.1 → f = f' := fun f f' φ hf hf' =>
    Subtype.ext <| funext fun q => by
      by_cases hq : q ∈ U
      · exact huniq hf hf' q hq
      · rw [f.2.1 q hq, f'.2.1 q hq]
  have hnorm : ∀ (φ : Cls D.lower D.upper x y) (f : D.Surface → ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f → ∃ f' : I, ∀ q ∈ U, f'.1 q = f q :=
    fun φ f hμ hf => ⟨⟨U.indicator f, fun q hq => indicator_of_notMem hq f, φ, hμ,
      hf.congr fun q hq => (indicator_of_mem hq f).symm⟩, fun q hq => indicator_of_mem hq f⟩
  have hover : ∀ {f f' : D.Surface → ℤ} {ψ : Cls (modelDiagram D c hc hdis).lower
      (modelDiagram D c hc hdis).upper (Stab.modelGenerator hc hdis x)
        (Stab.modelGenerator hc hdis y)}, IsClassOver (hc := hc) (hdis := hdis) c₀ f ψ →
      (∀ q ∈ U, f q = f' q) → IsClassOver (hc := hc) (hdis := hdis) c₀ f' ψ :=
    fun ⟨g, hg, hgf⟩ he => ⟨g, hg, fun q hq hqU => (hgf q hq hqU).trans (he q hqU)⟩
  obtain ⟨e₁, he₁⟩ := exists_equiv_groups (α := Cls D.lower D.upper x y) (ι := I)
    (O := fun φ => Orbits D.lower D.upper J φ)
    (p := fun φ => IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1)
    (R := fun f φ => IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f.1)
    (fun f φ hf => by
      obtain ⟨-, φ₁, hμ₁, hf₁⟩ := f.2
      obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
        D.isCurveFamily_upper D.crosses φ
      obtain rfl : μ = 1 := by
        simpa using D.isMaslovIndex_eq_add hμ₁ hμ hf₁ hf (n := 0) fun _ _ => by simp
      exact hμ)
    (fun φ hμ _ =>
      let ⟨f, hf⟩ := exists_isDomain φ
      let ⟨f', hf'⟩ := hnorm φ f hμ hf
      ⟨f', hf.congr fun q hq => (hf' q hq).symm⟩)
    hI
  obtain ⟨e₂, he₂⟩ := exists_equiv_groups (α := Cls (modelDiagram D c hc hdis).lower
      (modelDiagram D c hc hdis).upper (Stab.modelGenerator hc hdis x)
        (Stab.modelGenerator hc hdis y)) (ι := I)
    (O := fun ψ => Orbits (modelDiagram D c hc hdis).lower (modelDiagram D c hc hdis).upper P ψ)
    (p := fun ψ => IsMaslovIndex (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper) ψ 1)
    (R := fun f ψ => IsClassOver (hc := hc) (hdis := hdis) c₀ f.1 ψ)
    (fun f ψ hψ =>
      let ⟨_, _, hμ, hf⟩ := f.2
      hψ.isMaslovIndex hl hl4 hdis₀ hμ hf)
    (fun ψ hμ ⟨o⟩ => by
      obtain ⟨u, hu, -⟩ := o.2
      obtain ⟨φ, f, hμ, hf, hψ⟩ := h.exists_class x hx y hy ψ hμ ⟨u, hu⟩
      obtain ⟨f', hf'⟩ := hnorm φ f hμ hf
      exact ⟨f', hover hψ fun q hq => (hf' q hq).symm⟩)
    (fun f f' ψ hψ hψ' => by
      obtain ⟨-, φ, -, hf⟩ := f.2
      obtain ⟨-, φ', -, hf'⟩ := f'.2
      exact hI f f' φ' (hψ.isDomain hl hl4 hdis₀ hf fun f'' hf'' => hover hψ' (huniq hf' hf'')) hf')
  let E := Equiv.sigmaCongrRight fun f : I =>
    (h.nonempty_equiv x hx y hy f.2.2.choose f.2.2.choose_spec.1 f.1 f.2.2.choose_spec.2).some
  obtain ⟨A', hA'⟩ := h.exists_isPath
  have h₁ := fun φ : {φ : Cls D.lower D.upper x y //
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1} =>
    hlow.discreteTopology (by norm_num) ENNReal.ofNat_ne_top hJ hx hy φ.2
  have h₂ := fun ψ : {ψ : Cls (modelDiagram D c hc hdis).lower (modelDiagram D c hc hdis).upper
        (Stab.modelGenerator hc hdis x) (Stab.modelGenerator hc hdis y) //
      IsMaslovIndex (range ∘ (modelDiagram D c hc hdis).lower)
        (range ∘ (modelDiagram D c hc hdis).upper) ψ 1} =>
    h.isLowRegular.discreteTopology (by norm_num) ENNReal.ofNat_ne_top hA' ⟨x, hx, rfl⟩
      ⟨y, hy, rfl⟩ ψ.2
  refine ⟨{
    toEquiv := e₁.symm.trans (E.trans e₂)
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }, fun u => ?_⟩
  obtain ⟨t, rfl⟩ := e₁.surjective u
  have he : (e₂ (E (e₁.symm (e₁ t)))).1.1 = (E t).2.1.1 := by rw [e₁.symm_apply_apply, he₂]
  exact ⟨t.1.1, (he₁ t).symm ▸ t.2.1.2, (congrArg (IsClassOver c₀ t.1.1) he).mpr (E t).2.1.2⟩

end Model

namespace Placement

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation}
  {J : D.StructurePath} (hd : 0 < D.genus + 1 - 1) {z : OpenPartialHomeomorph D.Surface ℂ}
  {hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface} {hz : closedBall (0 : ℂ) 1 ⊆ z.target}
  {hdisj : Disjoint (z.symm '' closedBall 0 1)
    ((⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ {D.basepoint})}
  (hnear : ∀ p : Fin (D.genus + 1 - 1) → D.Surface,
    (∃ k, p k ∈ z.symm '' closedBall 0 1) → SymmetricProductSpace.mk p ∈ D.nearDiagonal)
  (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
  {ε : Ioo (0 : ℝ) (1 / 4)} (hε : ε.1 ∈ Ioc (0 : ℝ) (1 / 16))

/-- **The classes of the connected sum** are those of the model. -/
theorem exists_model_isCarriedClass :
    let K := steepDatum hzm hz hdisj hnear hJ
    ∃ F : (neckModel hd hzm hz hdisj hε).Surface → K.ConnectedSum ε,
      (∀ q ∈ (K.oldPart ε).source, F (oldMap (neckCoordinates hzm hz hε) q) = K.oldPart ε q) ∧
      ∀ (x y : D.Generator) x' y', K.AppendsCrossing ε id x.1 x' → K.AppendsCrossing ε id y.1 y' →
        ∃ Ψ : Cls (neckModel hd hzm hz hdisj hε).lower (neckModel hd hzm hz hdisj hε).upper
            (neckGenerator hd hzm hz hdisj hε x) (neckGenerator hd hzm hz hdisj hε y) ≃
            WhitneyClass (torus (K.lowerCurves ε)) (torus (K.upperCurves ε)) x' y',
          ∀ ψ, IsCarriedClass F 3 (neckPath J hd hzm hz hdisj hε) (K.path ε) ψ (Ψ ψ) := by
  obtain ⟨F, τ, hF, hF', hFJ, hl, hu, hFo, hFx⟩ :=
    exists_homeomorph_model hd hzm hz hdisj hnear hJ hε
  exact ⟨F, hFo, fun x y x' y' hx hy => exists_equiv_isCarriedClass (n' := D.genus + 1) rfl hF hF'
    hFJ (a := range ∘ (neckModel hd hzm hz hdisj hε).lower)
    (b := range ∘ (neckModel hd hzm hz hdisj hε).upper) (τ := τ) (ρ := τ) hl hu (hFx x x' hx)
    (hFx y y' hy) (by norm_num) ENNReal.ofNat_ne_top⟩

variable {s : Manifold.VectorFieldClass (𝓡 3) X.carrier}
  {c₀ : BoundaryCoordinates (pointed D hd).Surface 1}
  (hdiscs : HasDiagramDiscs c₀ (D.spinGenerators s) J (neckPath J hd hzm hz hdisj hε))
include hdiscs

/-- **The discs of low index of the connected sum** are cut out transversally. -/
theorem hasRegularLowDiscs_of_hasDiagramDiscs :
    let K := steepDatum hzm hz hdisj hnear hJ
    HasRegularLowDiscs (K.lowerCurves ε) (K.upperCurves ε)
      {x' | ∃ x ∈ D.spinGenerators s, K.AppendsCrossing ε id x.1 x'} (K.path ε) := by
  obtain ⟨F, τ, hF, hF', hFJ, hl, hu, -, hFx⟩ := exists_homeomorph_model hd hzm hz hdisj hnear hJ hε
  obtain ⟨A, hA⟩ := hdiscs.exists_isPath
  exact hasRegularLowDiscs_of_intertwinesPaths (n' := D.genus + 1) rfl hF hF' hFJ hA.1
    (a := range ∘ (neckModel hd hzm hz hdisj hε).lower)
    (b := range ∘ (neckModel hd hzm hz hdisj hε).upper) (π := τ) (ρ := τ) hl hu
    (G := Subtype.val '' (neckGenerator hd hzm hz hdisj hε '' D.spinGenerators s))
    (fun x' ⟨x, hx, hxx⟩ => ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, hFx x x' hxx⟩)
    (hdiscs.isLowRegular.hasRegularLowDiscs (by norm_num) ENNReal.ofNat_ne_top hA)

/-- **The discs of index one of the connected sum** correspond to those of the diagram, with the
same multiplicities away from the disc. -/
theorem exists_homeomorph_of_hasDiagramDiscs
    (hlow : IsLowRegular (D := pointed D hd) 3 (D.spinGenerators s) J)
    (hc₀ : (c₀.coord 0).source ⊆ z.symm '' closedBall 0 1) {l : ℝ}
    (hl : Stab.IsShrunkCoordinate (neckCoordinates hzm hz hε) c₀ l) (hl4 : 4 * l ≤ 1)
    {x y : D.Generator} (hx : x ∈ D.spinGenerators s) (hy : y ∈ D.spinGenerators s) :
    let K := steepDatum hzm hz hdisj hnear hJ
    ∀ x' y', K.AppendsCrossing ε id x.1 x' → K.AppendsCrossing ε id y.1 y' →
      ∃ Θ : IndexOneModuli (range ∘ D.lower) (range ∘ D.upper) J x.1 y.1 ≃ₜ
          IndexOneModuli (K.lowerCurves ε) (K.upperCurves ε) (K.path ε) x' y',
        ∀ u, K.IsCorrespondingClass ε u.1.1 (Θ u).1.1 := by
  intro K x' y' hxx hyy
  obtain ⟨F, hF, hΨ⟩ := exists_model_isCarriedClass hd hnear hJ hε
  obtain ⟨Ψ, hΨ⟩ := hΨ x y x' y' hxx hyy
  obtain ⟨Λ, hΛ⟩ := exists_homeomorph_indexOneModuli Ψ
    (fun φ => ((hΨ φ).isMaslovIndex_iff 1).symm) fun φ => (hΨ φ).nonempty_homeomorph
  obtain ⟨Θ, hΘ⟩ := hdiscs.exists_homeomorph (A := data D hd) hJ hlow hl hl4
    ((hdisj.mono_left hc₀).mono_right
      (union_subset_union Subset.rfl (by rintro - ⟨-, rfl⟩; rfl))) hx hy
  refine ⟨Θ.trans Λ, fun u q hq hql hqu m => ?_⟩
  obtain ⟨f, hf, g, hg, hgf⟩ := hΘ u
  have hqc := mem_offCurves_iff.2 ⟨hql, hqu⟩
  have hq₀ : q ∉ (c₀.coord 0).symm '' closedBall 0 2 := by
    rintro ⟨v, hv, rfl⟩
    exact hq (hc₀ ((c₀.coord 0).map_target
      (hl.target₀ ▸ closedBall_subset_ball (by norm_num) hv)))
  have hqm := (Stab.oldMap_mem_offCurves_model (D := pointed D hd)
    (hc := neckCoordinates_target hzm hz hε) (hdis := disjoint_neckCoordinates hd hzm hz hdisj hε)
    (notMem_source_of_notMem_disc (D := pointed D hd) hl hl4 hq₀) hqc).2
  have hqs : q ∈ (K.oldPart ε).source := (K.isPlumbing ε).1.ge fun h =>
    hq (image_mono (closedBall_subset_closedBall (ε.2.2.le.trans (by norm_num))) h)
  rw [show ((Θ.trans Λ) u).1.1 = Ψ (Θ u).1.1 from hΛ _, ← hF q hqs]
  exact (hf q hqc m).trans
    ((hgf q hq₀ hqc ▸ hg _ hqm m).symm.trans ((hΨ _).isClassMultiplicity_iff _ m).symm)

end Placement

end FurtherTheory.FloerNaturality

end
