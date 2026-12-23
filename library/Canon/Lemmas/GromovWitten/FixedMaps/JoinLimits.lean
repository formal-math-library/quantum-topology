/-
Convergence of the obstructions of the fixed maps with boundary.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.BorderedObstructions
import Canon.Lemmas.GromovWitten.FixedMaps.JoinClasses
import Canon.Lemmas.GromovWitten.FixedMaps.ObstructionLimit

/-!
# Converging obstructions of maps with discs

Serre duality describes the obstructions `H¹(Σ)` of a map with discs by a functional on the
differentials on the closed part and by the obstructions of the discs.  Classes converge if and only
if these two parts do so.

## Main result

* `GromovWitten.FixedMaps.tendsTo_joinObstructions_iff`
-/

open Complex Filter Function Matrix Module RiemannSurface Topology
open Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane FurtherNotions.TorusKnotBrane

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {A : AssembledMap Γ m} {D : ℕ → AssembledMap Γ m}
  {φ : ∀ v k, (A.part v).carrier → ((D k).part v).carrier}

/-- The differentials `0` tend to `0`. -/
theorem tendsToDiscForm_zero : TendsToDiscForm φ (fun _ => 0) 0 := fun i =>
  ⟨fun v hv => by
    have h0 (B : AssembledMap Γ m) : pullForm (B.curve v) ((0 : markForms B.map.curve.node
      B.map.toFun (-lineDegree i) (discMarks B.map)).1 v.isRight) = 0 := map_zero _
    exact (congrArg₂ (TendsToForm atTop (φ v) _) (funext fun k => h0 (D k)) (h0 A)).mpr
      tendsToForm_zero, fun k z hz => by
    have h0 (B : AssembledMap Γ m) : pullForm (B.cover k) ((0 : markForms B.map.curve.node
      B.map.toFun (-lineDegree i) (discMarks B.map)).1 false) = 0 := map_zero _
    have h1 (B : AssembledMap Γ m) := congrFun₂ (h0 B) ⟨chartZero, chartZero_mem_atlas⟩ z
    exact (tendsto_congr fun k => h1 (D k)).2 ((h1 A).symm ▸ tendsto_const_nhds)⟩

variable {P Q : ℕ} {ε : ℝ} {μ : Fin h → ℕ} {β : Fin h → puncturedSections →ₗ[ℝ] (Fin 3 → ℂ)}

variable (β) in
/-- The residues of a differential, as functionals on the sections over the punctured discs. -/
def residuePart (θ : A.map.centredForms (centreLine P Q)) (j : Fin h) : puncturedSections →ₗ[ℝ] ℂ :=
  (dotProductEquiv ℂ (Fin 3) (A.map.discResidue j θ)).restrictScalars ℝ ∘ₗ β j

variable (h1 : ∀ j, ∀ s : (interiorSections P Q (μ j)).toSubmodule,
    β j s - centreValue P Q (μ j) s ∈ centreLine P Q)
  (h2 : ∀ j, ∀ s ∈ (boundarySections P Q ε (μ j)).toSubmodule, β j s = 0)

include h1 in
theorem residuePart_interior (θ : A.map.centredForms (centreLine P Q)) (j : Fin h)
    (s : (interiorSections P Q (μ j)).toSubmodule) :
    residuePart β θ j s = A.map.discResidue j θ.1 ⬝ᵥ centreValue P Q (μ j) s :=
  sub_eq_zero.1 ((dotProduct_sub _ _ _).symm.trans
    (StableMap.mem_centredForms.1 θ.2 j _ (h1 j s)))

include h2 in
theorem residuePart_boundary (θ : A.map.centredForms (centreLine P Q)) (j : Fin h)
    {s : puncturedSections} (hs : s ∈ (boundarySections P Q ε (μ j)).toSubmodule) :
    residuePart β θ j s = 0 :=
  (congrArg (A.map.discResidue j θ.1 ⬝ᵥ ·) (h2 j s hs)).trans (dotProduct_zero _)

/-- A differential on the closed part, extended to the discs. -/
def JoinForm.ofClosed (θ : A.map.centredForms (centreLine P Q)) : JoinForm A.map P Q ε μ where
  closed := θ
  disc j := -residuePart β θ j
  disc_boundary j _ hs := neg_eq_zero.2 (residuePart_boundary h2 θ j hs)
  disc_interior j s := congrArg Neg.neg (residuePart_interior h1 θ j s)

/-- The functionals on the obstructions of the discs that a differential on `Σ` gives. -/
def JoinForm.discPart (θ : JoinForm A.map P Q ε μ) (j : Fin h) : discH1 P Q ε (μ j) →ₗ[ℝ] ℂ :=
  Submodule.liftQ _ (θ.disc j + residuePart β θ.closed j) <| sup_le
    (fun s hs => LinearMap.mem_ker.2 ((congrArg₂ (· + ·) (θ.disc_interior j ⟨s, hs⟩)
      (residuePart_interior h1 θ.closed j ⟨s, hs⟩)).trans (neg_add_cancel _)))
    fun s hs => LinearMap.mem_ker.2 ((congrArg₂ (· + ·) (θ.disc_boundary j s hs)
      (residuePart_boundary h2 θ.closed j hs)).trans (add_zero 0))

variable (hP : 0 < P) (hQ : 0 < Q) (hμ : ∀ j, 0 < μ j)

/-- The pairing with a differential in the coordinates of the duality. -/
theorem JoinForm.pairing_eq (θ : JoinForm A.map P Q ε μ) (C : NodeCover A.map) (hF)
    (x : JoinObstructions C P Q ε μ) :
    θ.pairing C x = (joinDuality C hP hQ hμ hF h1 h2 x).1 θ.closed +
      ∑ j, θ.discPart h1 h2 j ((joinDuality C hP hQ hμ hF h1 h2 x).2 j) := by
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have h3 : LinearMap.lsum ℝ _ ℝ θ.disc p.2 = ∑ j, θ.disc j (p.2 j) := by
    simp [LinearMap.lsum_apply]
  refine (congrArg (closedPairing C _ p.1 θ.closed + ·) h3).trans ?_
  refine Eq.trans ?_ (congrArg₂ (· + ·) (congrArg (closedPairing C _ p.1 θ.closed - ·)
    (A.map.discResidues_apply θ.closed.1 fun j => β j (p.2 j)).symm)
      (Finset.sum_add_distrib (f := fun j => θ.disc j (p.2 j))
        (g := fun j => residuePart β θ.closed j (p.2 j))).symm)
  change _ = _ - (∑ j, residuePart β θ.closed j (p.2 j)) + _
  ring

theorem JoinForm.discPart_ofClosed (θ : A.map.centredForms (centreLine P Q)) (j : Fin h) :
    (JoinForm.ofClosed h1 h2 θ).discPart h1 h2 j = 0 :=
  Submodule.linearMap_qext _ (LinearMap.ext fun _ => neg_add_cancel _)

theorem residuePart_zero (j : Fin h) (s : puncturedSections) :
    residuePart β (0 : A.map.centredForms (centreLine P Q)) j s = 0 :=
  (congrArg (· ⬝ᵥ β j s) (map_zero (A.map.discResidue j))).trans (zero_dotProduct _)

/-- The differential on `Σ` that a functional on the obstructions of a disc gives. -/
def JoinForm.ofDisc (j : Fin h) (f : Dual ℝ (discH1 P Q ε (μ j))) : JoinForm A.map P Q ε μ where
  closed := 0
  disc := Pi.single j (ofRealCLM.toLinearMap ∘ₗ f ∘ₗ Submodule.mkQ _)
  disc_boundary i s hs := by
    obtain rfl | h := eq_or_ne i j
    · rw [Pi.single_eq_same]
      exact congrArg ofReal ((congrArg f ((Submodule.Quotient.mk_eq_zero _).2
        (Submodule.mem_sup_right hs))).trans (map_zero f))
    · rw [Pi.single_eq_of_ne h, LinearMap.zero_apply]
  disc_interior i s := by
    refine Eq.trans ?_ ((congrArg Neg.neg ((congrArg (· ⬝ᵥ _) (map_zero
      (A.map.discResidue i))).trans (zero_dotProduct _))).trans neg_zero).symm
    obtain rfl | h := eq_or_ne i j
    · rw [Pi.single_eq_same]
      exact congrArg ofReal ((congrArg f ((Submodule.Quotient.mk_eq_zero _).2
        (Submodule.mem_sup_left s.2))).trans (map_zero f))
    · rw [Pi.single_eq_of_ne h, LinearMap.zero_apply]

theorem JoinForm.discPart_ofDisc (j : Fin h) (f : Dual ℝ (discH1 P Q ε (μ j)))
    (v : ∀ i, discH1 P Q ε (μ i)) :
    ∑ i, (JoinForm.ofDisc (A := A) j f).discPart h1 h2 i (v i) = f (v j) := by
  have h3 : (JoinForm.ofDisc (A := A) j f).disc j = ofRealCLM.toLinearMap ∘ₗ f ∘ₗ Submodule.mkQ _ :=
    Pi.single_eq_same _ _
  have h4 (i) (hi : i ≠ j) : (JoinForm.ofDisc (A := A) j f).disc i = 0 := Pi.single_eq_of_ne hi _
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun i _ hi => ?_]
  · obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective _ (v j)
    rw [← hs]
    exact (congrArg₂ (· + ·) (LinearMap.congr_fun h3 s) (residuePart_zero j s)).trans (add_zero _)
  · obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective _ (v i)
    rw [← hs]
    exact (congrArg₂ (· + ·) (LinearMap.congr_fun (h4 i hi) s) (residuePart_zero i s)).trans
      (add_zero _)

theorem tendsto_residuePart {θ : ∀ k, (D k).map.centredForms (centreLine P Q)}
    {θ₀ : A.map.centredForms (centreLine P Q)}
    (hφ : ∀ v, IsNearLimit (A.part v) (fun k => (D k).part v) (φ v))
    (hθ : TendsToDiscForm φ (fun k => (θ k).1) θ₀.1) (j : Fin h) (s : puncturedSections) :
    Tendsto (fun k => residuePart β (θ k) j s) atTop (𝓝 (residuePart β θ₀ j s)) :=
  tendsto_finsetSum Finset.univ fun (i : Fin 3) _ =>
    ((hθ i.rev).tendsto_discResidue hφ j).mul_const (β j s i)

theorem tendsto_apply_of_forall_dual {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    {f : ℕ → V →ₗ[ℝ] ℂ} {f₀ : V →ₗ[ℝ] ℂ} {v : ℕ → V} {v₀ : V}
    (hf : ∀ w, Tendsto (f · w) atTop (𝓝 (f₀ w)))
    (hv : ∀ c : Dual ℝ V, Tendsto (fun k => c (v k)) atTop (𝓝 (c v₀))) :
    Tendsto (fun k => f k (v k)) atTop (𝓝 (f₀ v₀)) := by
  have b := Module.finBasis ℝ V
  have h0 (f : V →ₗ[ℝ] ℂ) (v : V) : f v = ∑ i, b.coord i v • f (b i) := by
    nth_rw 1 [← b.sum_repr v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul f _ _
  simp only [fun k => h0 (f k) (v k), h0 f₀ v₀]
  exact tendsto_finsetSum _ fun i _ => (hv _).smul (hf _)

/-- The pairing with a differential in the coordinates of the duality. -/
theorem JoinForm.pairing_joinClasses (θ : JoinForm A.map P Q ε μ) (C : NodeCover A.map)
    (hF : ∀ j : Fin h, A.map.toFun (A.map.curve.mark (j.castAdd n)) = (0 : ℂ))
    (x : joinClasses A.map P Q ε μ) : θ.pairing C (x.1 C) =
      (joinClasses.duality (F := A.map) hP hQ hμ hF h1 h2 x).1 θ.closed +
        ∑ j, θ.discPart h1 h2 j ((joinClasses.duality (F := A.map) hP hQ hμ hF h1 h2 x).2 j) := by
  rw [joinClasses.duality_eq (F := A.map) hP hQ hμ hF h1 h2 C x]
  exact θ.pairing_eq h1 h2 hP hQ hμ C hF _

theorem JoinForm.pairing_ofClosed (θ : A.map.centredForms (centreLine P Q)) (C : NodeCover A.map)
    (hF : ∀ j : Fin h, A.map.toFun (A.map.curve.mark (j.castAdd n)) = (0 : ℂ))
    (x : joinClasses A.map P Q ε μ) : (JoinForm.ofClosed h1 h2 θ).pairing C (x.1 C) =
      (joinClasses.duality (F := A.map) hP hQ hμ hF h1 h2 x).1 θ :=
  (JoinForm.pairing_joinClasses h1 h2 hP hQ hμ _ C hF x).trans ((congrArg (_ + ·)
    (Finset.sum_eq_zero fun j _ => LinearMap.congr_fun
      (JoinForm.discPart_ofClosed h1 h2 θ j) _)).trans (add_zero _))

include h1 h2 in
theorem JoinForm.pairing_ofDisc (j : Fin h) (f : Dual ℝ (discH1 P Q ε (μ j))) (C : NodeCover A.map)
    (hF : ∀ j : Fin h, A.map.toFun (A.map.curve.mark (j.castAdd n)) = (0 : ℂ))
    (x : joinClasses A.map P Q ε μ) : (JoinForm.ofDisc j f).pairing C (x.1 C) =
      f ((joinClasses.duality (F := A.map) hP hQ hμ hF h1 h2 x).2 j) :=
  (JoinForm.pairing_joinClasses h1 h2 hP hQ hμ _ C hF x).trans ((congrArg₂ (· + ·)
    (map_zero (joinClasses.duality (F := A.map) hP hQ hμ hF h1 h2 x).1)
      (JoinForm.discPart_ofDisc h1 h2 j f _)).trans (zero_add _))

/-- **Obstructions of maps with discs converge** if and only if the functionals on the differentials
on the closed part and the obstructions of the discs do so. -/
theorem tendsTo_joinObstructions_iff
    (hφ : ∀ v, IsNearLimit (A.part v) (fun k => (D k).part v) (φ v)) {t : ℂ} {α : Fin 3 → ℂ}
    (hV : ∀ v ∈ centreLine P Q, (fun i => α i.rev * v i) ∈ centreLine P Q)
    (hF : ∀ (B : AssembledMap Γ m) (j : Fin h),
      B.map.toFun (B.map.curve.mark (j.castAdd n)) = (0 : ℂ))
    (x : ∀ k, joinClasses (D k).map P Q ε μ) (x₀ : joinClasses A.map P Q ε μ) :
    (NaturalRealRepresentation.joinObstructions (Γ := Γ) (m := m) hP hQ hμ ε).TendsTo φ x x₀ ↔
      (NaturalRepresentation.centredObstructions Γ m t α _ hV).TendsTo φ
        (fun k => (joinClasses.duality (F := (D k).map) hP hQ hμ (hF _) h1 h2 (x k)).1)
        (joinClasses.duality (F := A.map) hP hQ hμ (hF _) h1 h2 x₀).1 ∧
      ∀ j (f : Dual ℝ (discH1 P Q ε (μ j))), Tendsto (fun k =>
        f ((joinClasses.duality (F := (D k).map) hP hQ hμ (hF _) h1 h2 (x k)).2 j)) atTop
          (𝓝 (f ((joinClasses.duality (F := A.map) hP hQ hμ (hF _) h1 h2 x₀).2 j))) := by
  have C (B : AssembledMap Γ m) : NodeCover B.map := Classical.arbitrary _
  constructor
  · intro H
    constructor
    · intro ψ hψ θ θ₀ hθ
      have h4 := H ψ hψ (fun k => .ofClosed h1 h2 (θ k)) (.ofClosed h1 h2 θ₀) hθ (fun j s =>
        (tendsto_residuePart (fun v => (hφ v).comp hψ) hθ j s).neg) (fun k => C _) (C A)
      rw [JoinForm.pairing_ofClosed h1 h2 hP hQ hμ θ₀ (C A) (hF A)] at h4
      exact h4.congr fun k => JoinForm.pairing_ofClosed h1 h2 hP hQ hμ (θ k) (C _) (hF _) _
    · intro j f
      have h4 := H id strictMono_id (fun k => .ofDisc j f) (.ofDisc j f) tendsToDiscForm_zero
        (fun _ _ => tendsto_const_nhds) (fun k => C _) (C A)
      rw [JoinForm.pairing_ofDisc h1 h2 hP hQ hμ j f (C A) (hF A)] at h4
      exact tendsto_ofReal_iff.1 (h4.congr fun k =>
        JoinForm.pairing_ofDisc h1 h2 hP hQ hμ j f (C _) (hF _) _)
  · rintro ⟨H1, H2⟩ ψ hψ θ θ₀ hθ hs C C₀
    rw [JoinForm.pairing_joinClasses h1 h2 hP hQ hμ θ₀ C₀ (hF A)]
    refine Tendsto.congr (fun k => (JoinForm.pairing_joinClasses h1 h2 hP hQ hμ (θ k) (C k)
      (hF _) _).symm) ((H1 ψ hψ _ _ hθ).add (tendsto_finsetSum _ fun j _ => ?_))
    obtain ⟨L, -⟩ := exists_equiv_discH1 hP hQ (hμ j) ε
    have := Module.Finite.equiv L.symm
    refine tendsto_apply_of_forall_dual (fun w => ?_) fun f => (H2 j f).comp hψ.tendsto_atTop
    obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    exact (hs j s).add (tendsto_residuePart (fun v => (hφ v).comp hψ) hθ j s)

end GromovWitten.FixedMaps
