/-
The exact sequence of the sections and obstructions with given values at the discs.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.CentredObstructions
import Canon.Lemmas.GromovWitten.FixedMaps.ClassFibres
import Canon.Lemmas.GromovWitten.FixedMaps.DiscDuality
import Canon.Lemmas.GromovWitten.FixedMaps.ExactBundles
import Canon.Lemmas.GromovWitten.FixedMaps.RegularMarkForms
import Canon.Lemmas.GromovWitten.FixedMaps.SectionLimit
import Canon.Lemmas.LinearAlgebra.AnnihilatorSequence

/-!
# Sections and obstructions with given values at the discs

Let discs be joined to the domain `C` of a fixed stable map `f` to the resolved conifold `X`, and
let `E` be the sheaf of the sections of `f^*TX` with values in a space `V` at the discs.  Then there
is an exact sequence `0 → H⁰(C, E) → H⁰(C, f^*TX) → ∏ (T₀X / V) → H¹(C, E) → H¹(C, f^*TX) → 0`.  Its
maps are homomorphisms of natural representations of the torus.

## Main result

* `GromovWitten.FixedMaps.exists_centredSequence`
-/

open Filter Function Module Set Topology GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b} {κ : Type}
  {t : ℂ} {α : Fin 3 → ℂ} {V : Submodule ℂ (Fin 3 → ℂ)} {q : (Fin 3 → ℂ) →ₗ[ℂ] κ → ℂ} {β : κ → ℂ}

/-- The values at the discs of converging sections converge. -/
theorem tendsto_discValue {A : AssembledMap Γ m} {D : ℕ → AssembledMap Γ m}
    {φ : ∀ v k, (A.part v).carrier → ((D k).part v).carrier}
    {σ : ∀ k, (NaturalRepresentation.tangentSections Γ m t α).space (D k)}
    {σ₀ : (NaturalRepresentation.tangentSections Γ m t α).space A}
    (hσ : (NaturalRepresentation.tangentSections Γ m t α).TendsTo φ σ σ₀) (j : Fin h) :
    Tendsto (fun k => (D k).map.discValue j (σ k)) atTop (𝓝 (A.map.discValue j σ₀)) := by
  refine tendsto_pi_nhds.2 fun i => ((hσ i.rev) false (A.map.curve.mark (j.castAdd n))).congr
    fun k => ?_
  obtain ⟨τ, h1, h2⟩ := exists_section_extend (A := A) (fun v => φ v k) (σ k i.rev)
  have h3 := A.isAssembly.mark_mem_vertexSet (j.castAdd n)
  rw [show slotVertex Γ m (.inr (j.castAdd n)) = .inl (Γ.leg j) by simp [slotVertex]] at h3
  exact (h1 false _).symm.trans ((A.isAssembly.sectionValue_eq τ h3).symm.trans
    ((congrFun (congrArg Prod.fst h2) (.inl (Γ.leg j))).trans ((D k).discValue_eq j _ i).symm))

/-- The values at the discs are a homomorphism of natural representations. -/
theorem isHom_discValues (hβ : ∀ v k, q (fun i => α i.rev * v i) k = β k * q v k) :
    (NaturalRepresentation.tangentSections Γ m t α).IsHom
      (.pi fun _ : Fin h => .pi fun k => .line Γ m (β k))
      fun A => q.compLeft (Fin h) ∘ₗ A.map.discValues where
  action A σ := funext₂ fun j k => (congrArg (q · k) (funext fun i =>
    NaturalRepresentation.discValue_action Γ m t α A j σ i)).trans (hβ _ k)
  map I σ := funext fun j => congrArg q (NaturalRepresentation.discValue_map Γ m t α I j σ)
  tendsTo _ _ _ hσ := fun j k => tendsto_pi_nhds.1
    ((q.continuous_of_finiteDimensional.tendsto _).comp (tendsto_discValue hσ j)) k

/-- The sections whose values at the discs lie in `V`. -/
theorem StableMap.exact_discValues (F : StableMap g (h + n) d) (hqV : LinearMap.ker q = V) :
    Exact (F.centredSections V).subtype (q.compLeft (Fin h) ∘ₗ F.discValues) := fun σ => by
  rw [Submodule.coe_subtype, Subtype.range_coe, SetLike.mem_coe, mem_centredSections, ← hqV]
  exact funext_iff

/-- Tangent vectors at the discs, modulo `V`, give a **functional on the differentials** whose
residues vanish on `V`. -/
def StableMap.discFunctional (F : StableMap g (h + n) d) (hq : Surjective q)
    (hqV : LinearMap.ker q = V) : (Fin h → κ → ℂ) →ₗ[ℂ] Dual ℂ (F.centredForms V) :=
  LinearMap.residueFunctional F.discResidues (q := q.compLeft (Fin h)) hq.comp_left
    ((LinearMap.ker_compLeft q (Fin h)).trans (by rw [hqV]))

theorem StableMap.discFunctional_apply (F : StableMap g (h + n) d) (hq : Surjective q)
    (hqV : LinearMap.ker q = V) (x : Fin h → Fin 3 → ℂ) (θ : F.centredForms V) :
    F.discFunctional hq hqV (fun j => q (x j)) θ = ∑ j : Fin h, F.discResidue j θ.1 ⬝ᵥ x j :=
  (LinearMap.residueFunctional_apply _ _ _ x θ).trans (F.discResidues_apply θ.1 x)

/-- The values of these functionals converge. -/
theorem tendsto_discFunctional [Finite κ] (hq : Surjective q) (hqV : LinearMap.ker q = V)
    {A : AssembledMap Γ m} {D : ℕ → AssembledMap Γ m}
    {φ : ∀ v k, (A.part v).carrier → ((D k).part v).carrier}
    (hφ : ∀ v, IsNearLimit (A.part v) (fun k => (D k).part v) (φ v)) {y : ℕ → Fin h → κ → ℂ}
    {y₀ : Fin h → κ → ℂ} (hy : Tendsto y atTop (𝓝 y₀)) {θ : ∀ k, (D k).map.centredForms V}
    {θ₀ : A.map.centredForms V} (hθ : TendsToDiscForm φ (fun k => (θ k).1) θ₀.1) :
    Tendsto (fun k => (D k).map.discFunctional hq hqV (y k) (θ k)) atTop
      (𝓝 (A.map.discFunctional hq hqV y₀ θ₀)) := by
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hq)
  have h1 (F : StableMap g (h + n) d) (z : Fin h → κ → ℂ) (η : F.centredForms V) :
      F.discFunctional hq hqV z η = ∑ j, F.discResidue j η.1 ⬝ᵥ s (z j) := by
    rw [← F.discFunctional_apply hq hqV]
    exact congrArg (F.discFunctional hq hqV · η) (funext fun j => (LinearMap.congr_fun hs _).symm)
  simp only [h1]
  exact tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun i _ =>
    ((hθ i.rev).tendsto_discResidue hφ j).mul (tendsto_pi_nhds.1
      ((s.continuous_of_finiteDimensional.tendsto _).comp (tendsto_pi_nhds.1 hy j)) i)

/-- These functionals are a homomorphism of natural representations. -/
theorem isHom_discFunctional [Finite κ] (hV : ∀ v ∈ V, (fun i => α i.rev * v i) ∈ V)
    (hq : Surjective q) (hqV : LinearMap.ker q = V)
    (hβ : ∀ v k, q (fun i => α i.rev * v i) k = β k * q v k) :
    (NaturalRepresentation.pi fun _ : Fin h => .pi fun k => .line Γ m (β k)).IsHom
      (.centredObstructions Γ m t α V hV) fun A => A.map.discFunctional hq hqV where
  action A y := by
    choose x hx using fun j => hq (y j)
    obtain rfl : (fun j => q (x j)) = y := funext hx
    have h1 : (NaturalRepresentation.pi fun _ : Fin h => .pi fun k => .line Γ m (β k)).action A
        (fun j => q (x j)) = fun j => q fun i => α i.rev * x j i :=
      funext₂ fun j k => (hβ (x j) k).symm
    rw [h1]
    refine LinearMap.ext fun θ => (A.map.discFunctional_apply hq hqV _ θ).trans
      (Eq.trans ?_ (congrArg Neg.neg (A.map.discFunctional_apply hq hqV x _)).symm)
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => neg_eq_iff_eq_neg.1
      (A.discResidue_discAction_dotProduct t α j θ.1 (x j)).symm
  map {A A'} I y := by
    choose x hx using fun j => hq (y j)
    obtain rfl : (fun j => q (x j)) = y := funext hx
    refine LinearMap.ext fun θ => (A'.map.discFunctional_apply hq hqV x θ).trans
      (Eq.trans ?_ (A.map.discFunctional_apply hq hqV x _).symm)
    exact Finset.sum_congr rfl fun j _ =>
      congrArg (· ⬝ᵥ x j) (I.discResidue_pullDiscForms j θ.1).symm
  tendsTo hφ _ _ hy := fun ψ hψ _ _ hθ => tendsto_discFunctional hq hqV
    (fun v => (hφ v).comp hψ) ((tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 (hy j)).comp
      hψ.tendsto_atTop) hθ

namespace AssembledMap

variable (A : AssembledMap Γ m)

variable (V) in
/-- The restriction of functionals to the regular differentials. -/
def restrictFunctional : Dual ℂ (A.map.centredForms V) →ₗ[ℂ]
    ∀ i : Fin 3, Dual ℂ (lineForms A.map.curve.node A.map.toFun (-lineDegree i)) :=
  LinearMap.pi fun i => (A.map.toCentredForms V ∘ₗ LinearMap.single ℂ _ i).dualMap

theorem restrictFunctional_surjective : Surjective (A.restrictFunctional V) :=
  (LinearMap.lsum ℂ _ ℂ).symm.surjective.comp
    (LinearMap.surjective_annihilator_dualMap A.map.discResidues A.map.toCentredForms_injective)

/-- The functionals that vanish on the regular differentials come from tangent vectors. -/
theorem exact_restrictFunctional (hq : Surjective q) (hqV : LinearMap.ker q = V) :
    Exact (A.map.discFunctional hq hqV) (A.restrictFunctional V) := fun x =>
  (LinearMap.lsum ℂ _ ℂ).symm.map_eq_zero_iff.trans (LinearMap.exact_residueFunctional_dualMap _ _ _
    (fun _ => StableMap.mem_range_toCentredForms) x)

/-- The tangent vectors on which all residues vanish are the values of sections. -/
theorem exact_discFunctional (hq : Surjective q) (hqV : LinearMap.ker q = V) :
    Exact (q.compLeft (Fin h) ∘ₗ A.map.discValues) (A.map.discFunctional hq hqV) :=
  LinearMap.exact_residueFunctional _ _ _ (range_discResidues fun j => by
    rw [A.toFun_discMarks ⟨j, rfl⟩]
    exact OnePoint.coe_ne_infty _)

end AssembledMap

theorem tendsToLineForm_zero {A : AssembledMap Γ m} {D : ℕ → AssembledMap Γ m} {l : ℤ}
    {φ : ∀ v k, (A.part v).carrier → ((D k).part v).carrier} :
    TendsToLineForm φ (fun k => (0 : lineForms (D k).map.curve.node (D k).map.toFun l))
      (0 : lineForms A.map.curve.node A.map.toFun l) := by
  constructor
  · intro v _ x _ z r ψ _ _ y _
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply, map_zero, tendsto_const_nhds]
  · intro i z _
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply, map_zero, tendsto_const_nhds]

/-- The restriction of functionals to the regular differentials is a homomorphism of natural
representations. -/
theorem isHom_restrictFunctional (hV : ∀ v ∈ V, (fun i => α i.rev * v i) ∈ V) :
    (NaturalRepresentation.centredObstructions Γ m t α V hV).IsHom (.tangentObstructions Γ m t α)
      fun A => A.restrictFunctional V where
  action A := fun (x : Dual ℂ (A.map.centredForms V)) => funext fun i => LinearMap.ext fun θ =>
    congrArg (fun y => -x y) (Subtype.ext (funext fun k => (A.markAction_toDiscForms t _ _).trans
      (congrArg _ (Pi.apply_single (fun k => formAction A.map.mdifferentiable A.map.toFun_node
        (A.isTorusField t) (-α k) (-lineDegree k)) (fun k => map_zero _) i θ k))))
  map {A A'} I := fun (x : Dual ℂ (A.map.centredForms V)) => funext fun i => LinearMap.ext fun θ =>
    congrArg x (Subtype.ext (funext fun k => (I.isIso.pullMarkForms_toDiscForms _).trans
      (congrArg _ (Pi.apply_single (fun k => I.isIso.pullForms (-lineDegree k))
        (fun k => map_zero _) i θ k))))
  tendsTo hφ _ _ hx := fun i ψ hψ _ _ hθ => hx ψ hψ _ _ fun k =>
    TendsToLineForm.toDiscForms (fun v => (hφ v).comp hψ) (by
      simp only [LinearMap.proj_apply, LinearMap.single_apply]
      obtain rfl | hk := eq_or_ne k i
      · simpa only [Pi.single_eq_same] using hθ
      · simpa only [Pi.single_eq_of_ne hk] using tendsToLineForm_zero)

/-- **The exact sequence** of the sections and the obstructions with values in `V` at the discs.
The map `q` takes a tangent vector of `X` to its class modulo `V`, and `β` are the weights of the
torus on these classes. -/
theorem exists_centredSequence [Finite κ] (hV : ∀ v ∈ V, (fun i => α i.rev * v i) ∈ V)
    (hq : Surjective q) (hqV : LinearMap.ker q = V)
    (hβ : ∀ v k, q (fun i => α i.rev * v i) k = β k * q v k) :
    ∃ f₀ f₁ f₂ f₃,
      (NaturalRepresentation.centredSections Γ m t α V hV).IsHom (.tangentSections Γ m t α) f₀ ∧
      (NaturalRepresentation.tangentSections Γ m t α).IsHom
        (.pi fun _ : Fin h => .pi fun k => .line Γ m (β k)) f₁ ∧
      (NaturalRepresentation.pi fun _ : Fin h => .pi fun k => .line Γ m (β k)).IsHom
        (.centredObstructions Γ m t α V hV) f₂ ∧
      (NaturalRepresentation.centredObstructions Γ m t α V hV).IsHom
        (.tangentObstructions Γ m t α) f₃ ∧
      (∀ A, Injective (f₀ A)) ∧ (∀ A, Exact (f₀ A) (f₁ A)) ∧ (∀ A, Exact (f₁ A) (f₂ A)) ∧
      (∀ A, Exact (f₂ A) (f₃ A)) ∧ ∀ A, Surjective (f₃ A) := by
  exact ⟨fun A => (A.map.centredSections V).subtype, _, _, _,
    ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ h => h⟩, isHom_discValues hβ,
    isHom_discFunctional hV hq hqV hβ, isHom_restrictFunctional hV, fun A => Subtype.val_injective,
    fun A => A.map.exact_discValues hqV, fun A => A.exact_discFunctional hq hqV,
    fun A => A.exact_restrictFunctional hq hqV, fun A => A.restrictFunctional_surjective⟩

end GromovWitten.FixedMaps
