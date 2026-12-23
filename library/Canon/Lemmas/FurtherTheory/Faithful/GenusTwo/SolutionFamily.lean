/-
Families of homogeneous coordinates of the moduli space from local sections.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.LocalFrame
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ProjectiveFamily
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.SolutionFrame

/-!
# Families of homogeneous coordinates from local sections

Let functions on the moduli space that depend on the marking be coordinates of the moduli space off
sets `D`.  If near every marking and every class there are sections of the prequantum line bundle
with these functions as ratios, then the moduli space has homogeneous coordinates that depend
smoothly on the marking.

## Main definitions

* `FurtherTheory.Faithful.IsProjectiveFamily`: smooth families of homogeneous coordinates.

## Main results

* `FurtherTheory.Faithful.exists_isProjectiveFamily`: their existence near one marking.
* `FurtherTheory.Faithful.hasProjectiveFrames_of_isProjectiveFamily`
-/

open FlatConnection QuantumRep.SUn Disproofs Filter Function Set Topology
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] {g n : ℕ} {d : ZMod n}
  {Q : QuantumModuli g n d} {m : ℕ} {h : T → SurfaceGroupExtension g →* SL(2, ℝ)}

variable (Q) in
/-- Over `U` the vectors `F z` of sections are homogeneous coordinates of the moduli space for the
marking `h z`, continuous in `z` and the point together and smooth at the irreducible points; their
derivatives in `z` extend continuously to the whole circle bundle. -/
structure IsProjectiveFamily (hh : ∀ z, IsTeichmullerPoint (h z)) (U : Set T)
    (F : T → Q.Total → Fin m → ℂ) : Prop where
  exists_eq : ∀ z ∈ U, ∃ P : ProjectiveFrame Q (h z) (hh z) m, P.toFun = F z
  continuousOn : ContinuousOn (fun q : T × Q.Total => F q.1 q.2) (U ×ˢ univ)
  contMDiffOn : ContMDiffOn (𝓘(ℝ, T).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, Fin m → ℂ) ∞
    (fun q : T × IrrTotal Q => F q.1 q.2.1) (U ×ˢ univ)
  hasContinuousExtension : ∀ z ∈ U, ∀ v i, HasContinuousExtension (fun p : IrrTotal Q => p.1)
    fun p => fderiv ℝ (fun z' => F z' p.1 i) z v

/-- Homogeneous coordinates over a set of markings are ones over its subsets. -/
theorem IsProjectiveFamily.mono {hh : ∀ z, IsTeichmullerPoint (h z)} {U V : Set T}
    {F : T → Q.Total → Fin m → ℂ} (hF : IsProjectiveFamily Q hh U F) (hV : V ⊆ U) :
    IsProjectiveFamily Q hh V F :=
  ⟨fun z hz => hF.exists_eq z (hV hz), hF.continuousOn.mono (prod_mono hV le_rfl),
    hF.contMDiffOn.mono (prod_mono hV le_rfl),
    fun z hz => hF.hasContinuousExtension z (hV hz)⟩

/-- A function on a dense set with limits everywhere extends continuously. -/
theorem hasContinuousExtension_of_tendsto {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : Dense s) {f : s → ℂ} (hf : ∀ x, ∃ l, Tendsto f (comap Subtype.val (𝓝 x)) (𝓝 l)) :
    HasContinuousExtension (fun p : s => p.1) f := by
  refine ⟨hs.extend f, hs.continuous_extend hf, fun p => hs.extend_eq_at ?_⟩
  obtain ⟨l, hl⟩ := hf p.1
  have h : Tendsto f (𝓝 p) (𝓝 l) := by rwa [nhds_induced]
  exact continuousAt_of_tendsto_nhds h

/-- **Homogeneous coordinates from local ones**: if near every class there are sections with given
ratios and connection forms, and the ratios are coordinates of the moduli space, then there are
homogeneous coordinates with these ratios that depend smoothly on the marking. -/
theorem exists_isProjectiveFamily [LocallyConnectedSpace (SpecialUnitaryModuli g n d)]
    [PreconnectedSpace (irreducibleModuli g n d)] (hirr : Dense (irreducibleModuli g n d))
    (hext : ExtendsConstants g n d) (hh : ∀ z, IsTeichmullerPoint (h z)) {z₀ : T} {b : Fin m}
    {D : T → Set (SpecialUnitaryModuli g n d)} {c : T → SpecialUnitaryModuli g n d → Fin m → ℂ}
    {β : T → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) → ℂ}
    (hc : ∀ᶠ z in 𝓝 z₀, IsHolomorphicData Q (h z) (hh z) (D z) (c z) (β z) ∧
      IsRatioChart Q (D z) (c z) ∧ Dense (D z)ᶜ)
    (hx : ∀ x, ∃ U ∈ 𝓝 z₀, ∃ F, ∀ᶠ y in 𝓝 x, IsFrameAt Q b D c β U F y) :
    ∃ U, IsOpen U ∧ z₀ ∈ U ∧ ∃ F, IsProjectiveFamily (m := m) Q hh U F ∧
      ∀ z ∈ U, ∀ x, IsSolutionAt Q b (D z) (c z) (β z) (F z) x := by
  obtain ⟨U, hU, hzU, hx⟩ := exists_isOpen_isFrameAt hx
  obtain ⟨V, hV, hVo, hzV⟩ := eventually_nhds_iff.1 hc
  have hx : ∀ x, ∃ F, ∀ᶠ y in 𝓝 x, IsFrameAt Q b D c β (U ∩ V) F y := fun x => by
    obtain ⟨F, hF⟩ := hx x
    exact ⟨F, hF.mono fun y hy => hy.mono inter_subset_left⟩
  have hD : ∀ z ∈ U ∩ V, Dense (D z)ᶜ := fun z hz => (hV z hz.2).2.2
  obtain ⟨F, hF⟩ := exists_isFrameAt (hU.inter hVo) hirr hext hD hx
  refine ⟨U ∩ V, hU.inter hVo, ⟨hzU, hzV⟩, F, ⟨fun z hz => ?_, fun q hq =>
    ((hF _).continuousAt q.1 hq.1 q.2 rfl).continuousWithinAt, fun q hq =>
    ((hF _).contMDiffAt q.1 hq.1 q.2 rfl).contMDiffWithinAt, fun z hz v i => ?_⟩,
      fun z hz x => (hF x).1 z hz⟩
  · exact exists_projectiveFrame (hV z hz.2).1 (hV z hz.2).2.1 (hD z hz) (fun x => (hF x).1 z hz)
      fun p => (hF _).contMDiffAt_right hz rfl
  · refine hasContinuousExtension_of_tendsto (s := {p | Q.proj p ∈ irreducibleModuli g n d})
      ((isOpenQuotientMap_proj Q).dense_preimage_iff.2 hirr) fun x => ?_
    obtain ⟨l, hl⟩ := (hF _).exists_tendsto z hz v x rfl
    refine ⟨l i, ((continuous_apply i).continuousAt.tendsto.comp hl).congr fun p => ?_⟩
    have h1 := ((hF _).contDiffAt hz (p := p) rfl).differentiableAt (by simp)
    rw [comp_apply, (hasFDerivAt_pi'.1 h1.hasFDerivAt i).fderiv]
    rfl

/-- Families of homogeneous coordinates near every marking give `HasProjectiveFrames`. -/
theorem hasProjectiveFrames_of_isProjectiveFamily
    (H : ∀ (h : ℝ × ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) (hh : ∀ z, IsTeichmullerPoint (h z)),
      (∀ x i j, ContDiff ℝ ∞ fun z => (markedGenerator (h z) x).1 i j) → ∀ z₀, ∃ U, IsOpen U ∧
        z₀ ∈ U ∧ ∃ F, IsProjectiveFamily (m := m) Q hh U F) : HasProjectiveFrames Q m := by
  intro Γ hΓ z₀
  have hh : ∀ z : ℝ × ℝ, IsTeichmullerPoint (Γ z.1 z.2) := fun z => (hΓ.1 z.1).1 z.2
  replace H := H (fun z => Γ z.1 z.2) hh hΓ.2.2
  have hP (z : ℝ × ℝ) : Nonempty (ProjectiveFrame Q (Γ z.1 z.2) (hh z) m) := by
    obtain ⟨U, -, hz, F, hF⟩ := H z
    exact ⟨(hF.exists_eq z hz).choose⟩
  obtain ⟨U, hU, hz₀, F, hF⟩ := H z₀
  choose P hPF using hF.exists_eq
  classical
  let G : ∀ z : ℝ × ℝ, ProjectiveFrame Q (Γ z.1 z.2) (hh z) m := fun z =>
    if hz : z ∈ U then P z hz else (hP z).some
  have hG : ∀ z ∈ U, ∀ p, (G z).restrict p = F z p.1 := fun z hz p => by
    simp only [G, dif_pos hz]
    exact congrFun (hPF z hz) p.1
  refine ⟨U, hU.mem_nhds hz₀, G, hF.contMDiffOn.congr fun q hq => hG _ hq.1 _, fun z hz v i => ?_⟩
  refine (congrArg _ (funext fun p => ?_)).mpr (hF.hasContinuousExtension z hz v i)
  have e : (fun z' => (G z').restrict p i) =ᶠ[𝓝 z] fun z' => F z' p.1 i := by
    filter_upwards [hU.mem_nhds hz] with z' hz'
    rw [hG z' hz']
  rw [e.fderiv_eq]

end FurtherTheory.Faithful

end
