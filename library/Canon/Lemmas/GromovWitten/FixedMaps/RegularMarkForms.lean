/-
The regular differentials among those with poles at the discs.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.CentredForms
import Canon.Lemmas.GromovWitten.FixedMaps.MarkParts
import Canon.Lemmas.GromovWitten.FixedMaps.PoleSections

/-!
# The regular differentials among those with poles at the discs

Discs can be joined to the domain of a fixed stable map at some of its marked points.  The regular
differentials with values in a pulled back line bundle are contained in the space of those that may
have simple poles at these points.  The torus, the isomorphisms of the maps and the convergence of
differentials respect this.

## Main definition

* `GromovWitten.FixedMaps.StableMap.toDiscForms`: the regular differentials among those with poles.

## Main results

* `GromovWitten.FixedMaps.AssembledMap.markAction_toDiscForms`,
  `GromovWitten.FixedMaps.StableMap.IsIso.pullMarkForms_toDiscForms`,
  `GromovWitten.FixedMaps.TendsToLineForm.toDiscForms`
-/

open Filter Function Set Topology RiemannSurface GromovWitten.TorusKnotBrane
  StableMappingClass.Moduli Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

/-- The torus respects the regular differentials. -/
theorem markAction_toMarkForms {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [RiemannSurface Y] [Finite κ] {node : κ → Y × Y} {φ : Y → OnePoint ℂ} {l : ℤ} {t : ℂ}
    {ξ : atlas ℂ Y → ℂ → ℂ} {S : Set Y} (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ)
    (hn : ∀ k, φ (node k).1 = φ (node k).2) (hS : S.Finite) (hξ : IsTorusField node φ t ξ)
    (hξS : ξ ∈ vectorFieldsVanishing S) (a : ℂ) (θ : lineForms node φ l) :
    markAction hφ hn hS hξ hξS a l (toMarkForms node l hφ.continuous hn hS θ) =
      toMarkForms node l hφ.continuous hn hS (formAction hφ hn hξ a l θ) := by
  refine Subtype.ext (funext₂ fun b e => funext fun z => ?_)
  by_cases hz : z ∈ e.1.target ∩ e.1.symm ⁻¹' (branches node ∪ S ∪ φ ⁻¹' {framePole b})ᶜ
  · have hzS : e.1.symm z ∉ S := fun h => hz.2 (.inl (.inr h))
    have hz' : z ∈ e.1.target ∩ e.1.symm ⁻¹' (formPoles node φ b)ᶜ :=
      ⟨hz.1, fun h => hz.2 (h.imp_left .inl)⟩
    have h1 : (toMarkForms node l hφ.continuous hn hS θ).1 b e =ᶠ[𝓝 z] θ.1 b e := by
      filter_upwards [(e.1.continuousAt_symm hz.1).preimage_mem_nhds
        (hS.isClosed.isOpen_compl.mem_nhds hzS)] with w hw using toMarkForms_apply hφ hn hS θ hw
    rw [markAction_apply hφ hn hS hξ hξS a _ hz, lieDerivative, h1.deriv_eq, h1.self_of_nhds,
      toMarkForms_apply hφ hn hS (formAction hφ hn hξ a l θ) hzS,
      formAction_apply hφ hn hξ a l θ hz', lieDerivative]
  · exact ((Subtype.prop (markAction hφ hn hS hξ hξS a l _)).1 b e e).2.1 hz |>.trans
      (((Subtype.prop (toMarkForms node l hφ.continuous hn hS _)).1 b e e).2.1 hz).symm

variable {g d h n : ℕ} {f f' : StableMap g (h + n) d}
  {H : Biholomorph f.curve.carrier f'.curve.carrier}

variable (f) in
/-- **The regular differentials** among those that may have simple poles at the discs. -/
def StableMap.toDiscForms (l : ℤ) : lineForms f.curve.node f.toFun l →ₗ[ℂ]
    markForms f.curve.node f.toFun l (discMarks f) :=
  toMarkForms _ l f.mdifferentiable.continuous f.toFun_node (finite_range _)

theorem StableMap.toDiscForms_apply {l : ℤ} (θ : lineForms f.curve.node f.toFun l) {b : Bool}
    {e : atlas ℂ f.curve.carrier} {z : ℂ} (hz : e.1.symm z ∉ discMarks f) :
    (f.toDiscForms l θ).1 b e z = θ.1 b e z :=
  toMarkForms_apply f.mdifferentiable f.toFun_node (finite_range _) θ hz

variable (f) in
theorem StableMap.toDiscForms_injective (l : ℤ) : Injective (f.toDiscForms l) :=
  (injective_iff_map_eq_zero _).2 fun θ hθ => Subtype.ext <| eq_zero_off_finite_of_mem_lineForms
    f.mdifferentiable.continuous θ.2 (finite_range _) fun b e z _ hz => by
      rw [← StableMap.toDiscForms_apply θ hz, hθ]
      rfl

/-- The pull-back by an isomorphism respects the regular differentials. -/
theorem StableMap.IsIso.pullMarkForms_toDiscForms (hH : f.IsIso f' H) {l : ℤ}
    (θ : lineForms f'.curve.node f'.toFun l) :
    hH.pullMarkForms l (f'.toDiscForms l θ) = f.toDiscForms l (hH.pullForms l θ) := by
  refine markForms_ext_of_finite f.mdifferentiable.continuous (finite_range _) (finite_range _)
    fun b e z hz hzS => (Eq.trans ?_ (StableMap.toDiscForms_apply _ hzS).symm)
  refine pullForm_congr fun e' he' => StableMap.toDiscForms_apply _ ?_
  rw [e'.1.left_inv he']
  exact fun h => hzS (hH.preimage_discMarks.le h)

namespace StableMap

variable (f)

/-- The regular differentials are those **without residues at the discs**. -/
theorem mem_range_toDiscForms {l : ℤ} {θ : markForms f.curve.node f.toFun l (discMarks f)} :
    θ ∈ LinearMap.range (f.toDiscForms l) ↔ ∀ j : Fin h,
      markResidues _ _ _ _ θ ⟨f.curve.mark (j.castAdd n), mem_range_self j⟩ = 0 := by
  refine Iff.trans (iff_of_eq (congrArg (θ ∈ ·) (range_toMarkForms f.mdifferentiable f.toFun_node
    (finite_range _) f.disjoint_discMarks))) ⟨fun h j => congrFun h _, fun h => funext ?_⟩
  rintro ⟨_, j, rfl⟩
  exact h j

theorem discResidue_toDiscForms
    (θ : ∀ i : Fin 3, lineForms f.curve.node f.toFun (-lineDegree i)) (j : Fin h) :
    f.discResidue j (fun i => f.toDiscForms _ (θ i)) = 0 :=
  funext fun i => f.mem_range_toDiscForms.1 ⟨θ i.rev, rfl⟩ j

/-- **The regular differentials** with values in `f^*T^*X` among those whose residues at the discs
vanish on `V`. -/
def toCentredForms (V : Submodule ℂ (Fin 3 → ℂ)) :
    (∀ i : Fin 3, lineForms f.curve.node f.toFun (-lineDegree i)) →ₗ[ℂ] f.centredForms V :=
  (LinearMap.pi fun i => f.toDiscForms (-lineDegree i) ∘ₗ LinearMap.proj i).codRestrict _
    fun θ => mem_centredForms.2 fun j w _ =>
      (congrArg (· ⬝ᵥ w) (f.discResidue_toDiscForms θ j)).trans (zero_dotProduct w)

variable {V : Submodule ℂ (Fin 3 → ℂ)}

theorem toCentredForms_injective : Injective (f.toCentredForms V) := fun _ _ h =>
  funext fun i => f.toDiscForms_injective _ (congrFun (congrArg Subtype.val h) i)

variable {f} in
theorem mem_range_toCentredForms {θ : f.centredForms V} :
    θ ∈ LinearMap.range (f.toCentredForms V) ↔ f.discResidues θ.1 = 0 := by
  constructor
  · rintro ⟨η, rfl⟩
    exact LinearMap.ext fun x => (f.discResidues_apply _ x).trans (Finset.sum_eq_zero fun j _ =>
      (congrArg (· ⬝ᵥ x j) (f.discResidue_toDiscForms η j)).trans (zero_dotProduct _))
  · intro h
    have h1 (i : Fin 3) : ∃ η, f.toDiscForms (-lineDegree i) η = θ.1 i := by
      obtain ⟨i, rfl⟩ := Fin.rev_surjective i
      refine f.mem_range_toDiscForms.2 fun j => ?_
      refine (dotProduct_single_one (f.discResidue j θ.1) i).symm.trans ?_
      rw [← f.discResidues_single, h, LinearMap.zero_apply]
    choose η hη using h1
    exact ⟨η, Subtype.ext (funext hη)⟩

end StableMap

variable {a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}

/-- The torus respects the regular differentials. -/
theorem AssembledMap.markAction_toDiscForms (A : AssembledMap Γ m) (t w : ℂ) {l : ℤ}
    (θ : lineForms A.map.curve.node A.map.toFun l) :
    A.markAction t w l (A.map.toDiscForms l θ) = A.map.toDiscForms l
      (formAction A.map.mdifferentiable A.map.toFun_node (A.isTorusField t) w l θ) :=
  markAction_toMarkForms _ _ _ _ _ w θ

/-- **Converging regular differentials** converge as differentials with poles. -/
theorem TendsToLineForm.toDiscForms {A : AssembledMap Γ m} {D : ℕ → AssembledMap Γ m} {l : ℤ}
    {φ : ∀ v k, (A.part v).carrier → ((D k).part v).carrier}
    (hφ : ∀ v, IsNearLimit (A.part v) (fun k => (D k).part v) (φ v))
    {θ : ∀ k, lineForms (D k).map.curve.node (D k).map.toFun l}
    {θ₀ : lineForms A.map.curve.node A.map.toFun l} (H : TendsToLineForm φ θ θ₀) :
    TendsToMarkForm φ (fun k => (D k).map.toDiscForms l (θ k)) (A.map.toDiscForms l θ₀) := by
  have h1 {A : AssembledMap Γ m} (θ : lineForms A.map.curve.node A.map.toFun l) {v : Fin a ⊕ Fin b}
      (hv : ¬ IsPoint Γ m v) {x : (A.part v).carrier} (hx : x ∉ range (specialPoint (A.part v)))
      (ψ : OpenPartialHomeomorph (A.part v).carrier ℂ) :
      coefficient ψ x (pullForm (A.curve v) ((A.map.toDiscForms l θ).1 v.isRight)) =
        coefficient ψ x (pullForm (A.curve v) (θ.1 v.isRight)) := by
    rw [coefficient_apply, coefficient_apply]
    refine congrArg (· * _) (pullForm_congr fun e' he' => StableMap.toDiscForms_apply _ ?_)
    rw [e'.1.left_inv he', (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
    exact fun h => A.curve_notMem_poles hv hx (.inr h)
  have h2 {A : AssembledMap Γ m} (θ : lineForms A.map.curve.node A.map.toFun l) (i : Fin e) {z : ℂ}
      (hz : z ≠ 0) : pullForm (A.cover i) ((A.map.toDiscForms l θ).1 false)
        ⟨chartZero, chartZero_mem_atlas⟩ z =
          pullForm (A.cover i) (θ.1 false) ⟨chartZero, chartZero_mem_atlas⟩ z := by
    refine pullForm_congr fun e' he' => StableMap.toDiscForms_apply _ ?_
    rw [e'.1.left_inv he']
    exact fun h => hz (OnePoint.coe_injective (A.eq_zero_of_cover_mem_discMarks h))
  refine ⟨fun v hv x hx z r ψ hxz hz y hy => ?_, fun i z hz => ?_⟩
  · rw [h1 _ hv hx]
    refine (H.curve v hv x hx z r ψ hxz hz y hy).congr' ?_
    filter_upwards [(hφ v).eventually_notMem_special hx hy] with k hk using (h1 _ hv hk _).symm
  · simp only [h2 _ i hz]
    exact H.cover i z hz

end GromovWitten.FixedMaps
