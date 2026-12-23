/-
The obstructions of fixed maps map continuously to those of all stable maps.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.ObstructionLimit
import Canon.Lemmas.GromovWitten.FixedMaps.TorusBundleIso
import Canon.Lemmas.GromovWitten.RelativeTangent.Fibre
import Canon.Lemmas.GromovWitten.VirtualClass.DivisionParts
import Canon.Lemmas.GromovWitten.VirtualClass.FixedObstruction

/-!
# The obstructions of fixed maps as a subspace

The stable maps to the sphere that are put together along a numbered graph have the spaces
`H¹(C, f^* O(-1))` as a torus bundle.  Its map to the bundle over all stable maps is continuous.
For when the curves at the vertices converge, then so do the domains of the maps, marked by fibres,
and the differentials on them.

## Main results

* `GromovWitten.FixedMaps.isNearLimit_of_isPartGluing`: the marked domains converge.
* `GromovWitten.FixedMaps.continuous_obstructionMap`
-/

open Filter Function Set Topology GromovWitten.TorusKnotBrane StableMappingClass.Moduli
open RiemannSurface Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {A : AssembledMap Γ m} {D : ℕ → AssembledMap Γ m}
  {φ : ∀ v k, (A.part v).carrier → ((D k).part v).carrier}

/-- **The marked domains of assembled maps converge** when the curves at the vertices do. -/
theorem isNearLimit_of_isPartGluing
    (hφ : ∀ v, IsNearLimit (A.part v) (fun k => (D k).part v) (φ v)) {r : ℕ}
    {C₀ : StableNodalCurve g r} {C : ℕ → StableNodalCurve g r}
    {E₀ : Biholomorph C₀.carrier A.map.curve.carrier}
    {E : ∀ k, Biholomorph (C k).carrier (D k).map.curve.carrier} {N' : Fin e → ℕ}
    {B : ∀ k, StableNodalCurve 0 (N' k)} {β : ∀ k, Biholomorph (OnePoint ℂ) (B k).carrier}
    {joins : Set (Sym2 (Σ p, Fin (partMarks Γ m (numPoints Γ m) N' p)))}
    {leg : Fin r → Σ p, Fin (partMarks Γ m (numPoints Γ m) N' p)} {I₀}
    (h₀ : IsPartGluing E₀ A.curve A.cover β joins leg I₀)
    {I : ∀ k p, (parts (D k).part B p).carrier → (C k).carrier}
    (h : ∀ k, IsPartGluing (E k) (D k).curve (D k).cover β joins leg (I k)) :
    IsNearLimit C₀ C fun k x =>
      (E k).toEquiv.symm (A.extend (D k) (fun v => φ v k) (E₀.toEquiv x)) := by
  let ψ (p : PartIndex Γ m) (k : ℕ) :
      (parts A.part B p).carrier → (parts (D k).part B p).carrier :=
    Sum.rec (motive := fun p => (parts A.part B p).carrier → (parts (D k).part B p).carrier)
      (fun v => φ v k) (fun _ => id) p
  refine IsNearLimit.glue (h := ψ) h₀.toIsGluingBy (fun k => (h k).toIsGluingBy) ?_ ?_
  · rintro k (v | l) x
    · exact (E k).toEquiv.symm_apply_eq.2 ((congrArg _ (h₀.curve v x)).trans
        ((A.extend_curve _ _ v.2 x).trans ((h k).curve v (φ v k x)).symm))
    · obtain ⟨z, rfl⟩ := (β l).toEquiv.surjective x
      exact (E k).toEquiv.symm_apply_eq.2 ((congrArg _ (h₀.cover l z)).trans
        ((A.extend_cover _ _ l z).trans ((h k).cover l z).symm))
  · rintro (v | l)
    exacts [hφ v, isNearLimit_const (B l)]

/-- **Converging vectors over assembled maps** converge in the total space of the bundle of the
spaces `H¹(C, f^* O(-1))`. -/
theorem tendsto_mk_obstructionVector {ι : Type} [Fintype ι] {t : ℂ} {u : ι → ℂ}
    (hφ : ∀ v, IsNearLimit (A.part v) (fun k => (D k).part v) (φ v))
    {y : ∀ k, (obstructionSum Γ m t u).fibre (D k).part}
    {y₀ : (obstructionSum Γ m t u).fibre A.part}
    (hy : (obstructionSum Γ m t u).TendsToVector φ y y₀) :
    Tendsto (fun k => StableMap.ObstructionBundle.mk ((D k).isAssembly.obstructionVector (y k)))
      atTop (𝓝 (.mk (A.isAssembly.obstructionVector y₀))) := by
  refine TopologicalSpace.tendsto_nhds_generateFrom_iff.2 ?_
  rintro _ ⟨q, z₀, O, hq, hO, rfl⟩ ⟨f, v, C₀, μ, hv, hμ, hμO⟩
  obtain ⟨h0, E₀, hE₀, hμ⟩ :
      StableMap.IsFibreVector (A.isAssembly.obstructionVector y₀) q z₀ μ := by
    obtain ⟨H, hH, hv⟩ := Quotient.exact hv
    exact hμ.of_isIso hH hv
  obtain ⟨N', B, β, joins, leg, ⟨I₀, hI₀⟩, hglue⟩ := A.isAssembly.exists_isPartGluing hq hE₀
  choose C E hE I hI using fun k => hglue (D k).isAssembly
  have hlim := isNearLimit_of_isPartGluing hφ hI₀ hI
  set F : ∀ k, C₀.carrier → (C k).carrier := fun k x =>
    (E k).toEquiv.symm (A.extend (D k) (fun v => φ v k) (E₀.toEquiv x))
  have h1 : (StableMap.fibreBundle ι g (h + n) d).TendsToVector F (fun k i =>
      (D k).isAssembly.obstructionVector (y k) i ∘ₗ ((hE k).division h0).symm.toLinearMap) μ := by
    refine (CurveBundle.tendsToVector_pi_iff hlim).2 fun i =>
      (CurveBundle.tendsToVector_dual_iff hlim).2 fun ψ hψ η η₀ hη => ?_
    have h2 := (tendsToObstruction_iff (.inr one_pos) hφ).2 (fun j => hy ⟨i, j⟩) ψ hψ _ _
      (tendsToLineForm_division_symm h0 (fun v => (hφ v).comp hψ) hE₀ (fun k => hE (ψ k))
        (fun k v hv x => ?_) (fun k i z => ?_)
        (tendsToForm_of_tendsToVector (hlim.comp hψ) hη))
    · exact h2.mono_right (congrArg 𝓝 (hμ i ((hE₀.division h0).symm η₀) η₀
        (congrArg Subtype.val ((hE₀.division h0).apply_symm_apply η₀).symm)).symm).le
    · rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, A.extend_curve _ _ hv]
    · rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, A.extend_cover]
  exact ((h1.tendsto_mk hlim).eventually (hO.mem_nhds hμO)).mono fun k hk =>
    ⟨(D k).map, _, C k, _, rfl, (hE k).exists_isFibreVector h0 _, hk⟩

/-- **The map of the bundle over the fixed maps is continuous.** -/
theorem continuous_obstructionMap {ι : Type} [Fintype ι] {t : ℂ} {u : ι → ℂ}
    (hpt : ∀ v, IsPoint Γ m v → ∃ s, slotVertex Γ m (.inl s) = v) :
    Continuous (obstructionMap (t := t) (u := u) (g := g) (d := d) hpt) := by
  classical
  have : FirstCountableTopology (obstructionSum Γ m t u).Total :=
    (obstructionSum Γ m t u).partsHomeomorph.isInducing.firstCountableTopology
  refine continuous_iff_seqContinuous.2 fun X X₀ hX => ?_
  obtain ⟨C, D, φ, y, y₀, H, hy, hk, rfl⟩ := TorusBundle.exists_tendsToVector hX
  have hA (C : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ m v)) :
      ∃ A : AssembledMap Γ m, A.part = C := by
    obtain ⟨f, i, j, hA⟩ := exists_isAssembly (g := g) (d := d) (fun _ hv => (if_neg hv).symm) hpt C
    exact ⟨⟨C, f, i, j, hA⟩, rfl⟩
  obtain ⟨A, rfl⟩ := hA C
  choose D' hD using fun k => hA (D k)
  obtain rfl : (fun k => (D' k).part) = D := funext hD
  rw [obstructionMap_mk hpt A.isAssembly]
  refine (tendsto_mk_obstructionVector H hy).congr' (hk.mono fun k hk => ?_)
  rw [comp_apply, ← hk, obstructionMap_mk hpt (D' k).isAssembly]

end GromovWitten.FixedMaps
