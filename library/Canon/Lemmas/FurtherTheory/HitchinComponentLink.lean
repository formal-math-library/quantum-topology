/-
Hitchin representations and Hitchin's component of classes.
-/
import Canon.Lemmas.GarsideBaxter.Fuchsian.Cocompact
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.CellContinuity
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.Coordinates
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.GapCell
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.ModelExists
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Closed.Limit
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.ConjClass
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Dynamics.Openness
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.BoundaryOrder
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Orientation
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Model.Presentation
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.Veronese
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Reductive.Positive

/-!
# Hitchin representations and Hitchin's component of classes

For a closed surface of genus at least two the positive homomorphisms are, up to conjugation in
`PGL_m(ℝ)`, a connected family, parametrised by the cell of the polygon coordinates.  So a
positive homomorphism has a conjugate in the component of homomorphisms of any principal image,
and the classes of Hitchin representations fill Hitchin's component of classes.

## Main statements

* `FurtherTheory.exists_conj_mem_connectedComponentIn`: a conjugate of a positive homomorphism
  lies in the component of homomorphisms of any other one.
* `FurtherTheory.connectedComponent_isPositiveRep`: the positive classes form the component of
  each of them, which is a cell.
-/

open FockGoncharov GarsideBaxter GarsideBaxter.HigherTeichmuller
open scoped MatrixGroups

namespace FurtherTheory

/-- Positivity is kept when both homomorphisms are read through an isomorphism of the groups. -/
theorem isPositiveRep_comp {Γ Γ' : Type*} [Group Γ] [Group Γ'] {m : ℕ} (e : Γ' ≃* Γ)
    {ρ₀ : Γ →* PSL(2, ℝ)} {ρ : Γ →* RealPGL m} (h : IsPositiveRep ρ₀ ρ) :
    IsPositiveRep (ρ₀.comp e.toMonoidHom) (ρ.comp e.toMonoidHom) := by
  have hG : geodesicEndpoints (ρ₀.comp e.toMonoidHom) ⊆ geodesicEndpoints ρ₀ := by
    rintro x ⟨γ, hγ, h⟩
    exact ⟨e γ, fun h1 => hγ (e.map_eq_one_iff.1 h1), h⟩
  obtain ⟨Ψ, hmap, hpos⟩ := h
  exact ⟨Ψ, fun γ M A hM hA x hx => hmap (e γ) M A hM hA x (hG hx),
    fun n x hn hx => hpos n x hn fun i => hG (hx i)⟩

variable {S : Type*} [TopologicalSpace S] {g : ℕ} {x₀ : S}

/-- A Fuchsian homomorphism of a closed surface group is cocompact. -/
theorem isCocompactRep_of_surface (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g)
    [IsMulTorsionFree (FundamentalGroup S x₀)] {ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)}
    (h₀ : IsDiscreteFaithful ρ₀) : IsCocompactRep ρ₀ := by
  obtain ⟨C, hC, hcov⟩ := Fuchsian.exists_isCompact_cover_of_surface hS hg x₀ ρ₀ h₀.1 h₀.2
  refine ⟨C, hC, fun e => ?_⟩
  obtain ⟨γ, M, c, hc, hM, rfl⟩ := hcov e
  exact ⟨γ, M, hM, by rwa [inv_mul_cancel_left]⟩

/-- **A connected family of positive homomorphisms**, with continuous coordinates that are
complete invariants of conjugation. -/
theorem exists_positive_section (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    [IsMulTorsionFree (FundamentalGroup S x₀)] {m : ℕ} (hm : 2 ≤ m)
    {ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)} (h₀ : IsDiscreteFaithful ρ₀) :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : ConnectedSpace E)
      (Φ : E → (FundamentalGroup S x₀ →* RealPGL m))
      (coord : RepSubspace (IsPositiveRep (m := m) ρ₀) → E),
      (Continuous fun c => (⇑(Φ c) : FundamentalGroup S x₀ → RealPGL m)) ∧ Continuous coord ∧
      (∀ f f' : RepSubspace (IsPositiveRep (m := m) ρ₀),
        (∃ a : RealPGL m, ∀ γ, f'.1 γ = a * f.1 γ * a⁻¹) → coord f' = coord f) ∧
      (∀ f : RepSubspace (IsPositiveRep (m := m) ρ₀),
        ∃ a : RealPGL m, ∀ γ, f.1 γ = a * Φ (coord f) γ * a⁻¹) ∧
      (∀ c (h : IsPositiveRep ρ₀ (Φ c)), coord ⟨Φ c, Φ c, h, rfl⟩ = c) ∧
      Nonempty (E ≃ₜ EuclideanSpace ℝ (Fin ((m ^ 2 - 1) * (2 * g - 2)))) := by
  obtain ⟨r, rfl⟩ : ∃ r, g = r + 2 := ⟨g - 2, by omega⟩
  obtain ⟨e⟩ := nonempty_fundamentalGroup_mulEquiv_symmetricWord hS
    (n := 2 * r + 3) (by omega) x₀
  obtain ⟨M⟩ := nonempty_polygonModel r
  obtain ⟨E⟩ := nonempty_cellParam_homeomorph (r := r) hm
  have : ConnectedSpace (CellParam r m) := E.symm.surjective.connectedSpace E.symm.continuous
  have h₁ := isDiscreteFaithful_comp_mulEquiv M.isDiscreteFaithful e
  have hc := isCocompactRep_of_surface hS (by omega) h₁
  have hcong : ∀ σ : FundamentalGroup S x₀ →* RealPGL m,
      IsPositiveRep ρ₀ σ ↔ IsPositiveRep (M.hol.comp e.toMonoidHom) σ :=
    isPositiveRep_congr h₀ (isCocompactRep_of_surface hS (by omega) h₀) h₁ hc
  have htf : ∀ γ : CellGroup r, IsOfFinOrder γ → γ = 1 := fun γ h => e.symm.map_eq_one_iff.1
    ((isOfFinOrder_iff_eq_one _).1 (e.symm.toMonoidHom.isOfFinOrder h))
  obtain ⟨C, hC, hcov⟩ := hc
  obtain ⟨coord, hcoord, hinv, hright, hleft⟩ :=
    exists_cellCoord (M := M) (m := m) (show 0 < m by omega) hC
      (fun a => by obtain ⟨γ, h⟩ := hcov a; exact ⟨e γ, h⟩) htf
  let pull : RepSubspace (IsPositiveRep (m := m) ρ₀) →
      RepSubspace (IsPositiveRep (m := m) M.hol) := fun f => ⟨f.1 ∘ e.symm, by
    obtain ⟨σ, hσ, hf⟩ := f.2
    refine ⟨σ.comp e.symm.toMonoidHom, ?_, funext fun γ => by rw [← hf]; rfl⟩
    convert isPositiveRep_comp e.symm ((hcong σ).1 hσ) using 1
    exact MonoidHom.ext fun γ => by simp⟩
  refine ⟨CellParam r m, inferInstance, this, fun c => (cellHom c).comp e.toMonoidHom,
    fun f => coord (pull f), continuous_pi fun γ => (continuous_apply (e γ)).comp
      (continuous_cellHom (show 0 < m by omega)),
    hcoord.comp (continuous_induced_rng.2 (continuous_pi fun γ =>
      (continuous_apply (e.symm γ)).comp continuous_subtype_val)),
    fun f f' ⟨a, ha⟩ => hinv (pull f) (pull f') ⟨a, fun γ => ha (e.symm γ)⟩,
    fun f => (hright (pull f)).imp fun a ha γ => by simpa [pull] using ha (e γ),
    fun c h => ?_, by rw [show 2 * (r + 2) - 2 = 2 * r + 2 by omega]; exact ⟨E⟩⟩
  have h' : IsPositiveRep M.hol (cellHom c) := by
    convert isPositiveRep_comp e.symm ((hcong _).1 h) using 1 <;>
      exact MonoidHom.ext fun γ => by simp
  refine Eq.trans (congrArg coord (Subtype.ext (funext fun γ => ?_))) (hleft c h')
  simp [pull]

/-- For a closed surface group a conjugate of a positive homomorphism lies in the component of
homomorphisms of any other one. -/
theorem exists_conj_mem_connectedComponentIn (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g)
    [IsMulTorsionFree (FundamentalGroup S x₀)] {m : ℕ} (hm : 2 ≤ m)
    {ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)} (h₀ : IsDiscreteFaithful ρ₀)
    {σ τ : FundamentalGroup S x₀ →* RealPGL m} (hσ : IsPositiveRep ρ₀ σ)
    (hτ : IsPositiveRep ρ₀ τ) :
    ∃ a : RealPGL m, ⇑((MulAut.conj a).toMonoidHom.comp σ) ∈ connectedComponentIn
      (Set.range (DFunLike.coe : (FundamentalGroup S x₀ →* RealPGL m) →
        FundamentalGroup S x₀ → RealPGL m)) ⇑τ := by
  obtain ⟨E, _, _, Φ, coord, hΦ, -, -, hright, -, -⟩ := exists_positive_section hS hg hm h₀
  obtain ⟨a, ha⟩ := hright ⟨σ, σ, hσ, rfl⟩
  obtain ⟨b, hb⟩ := hright ⟨τ, τ, hτ, rfl⟩
  set c := coord ⟨σ, σ, hσ, rfl⟩
  set d := coord ⟨τ, τ, hτ, rfl⟩
  refine ⟨b * a⁻¹, ?_⟩
  let q : E → FundamentalGroup S x₀ → RealPGL m := fun x γ => b * Φ x γ * b⁻¹
  have hq : Continuous q := continuous_pi fun γ =>
    (continuous_const.mul ((continuous_apply γ).comp hΦ)).mul continuous_const
  have hd : q d = ⇑τ := funext fun γ => (hb γ).symm
  have hc : q c = ⇑((MulAut.conj (b * a⁻¹)).toMonoidHom.comp σ) := funext fun γ => by
    show b * Φ c γ * b⁻¹ = b * a⁻¹ * σ γ * (b * a⁻¹)⁻¹
    rw [show σ γ = a * Φ c γ * a⁻¹ from ha γ]
    group
  rw [← hd, ← hc]
  refine (isPreconnected_range hq).subset_connectedComponentIn (Set.mem_range_self _) ?_
    (Set.mem_range_self _)
  rintro _ ⟨x, rfl⟩
  exact ⟨(MulAut.conj b).toMonoidHom.comp (Φ x), rfl⟩

/-- **The positive classes form a component** of every space of classes of homomorphisms that
contains them, and this component is a cell. -/
theorem connectedComponent_isPositiveRep (hS : Surface.IsOfType S g 0 0)
    (hg : 2 ≤ g) [IsMulTorsionFree (FundamentalGroup S x₀)] {m : ℕ} (hm : 2 ≤ m)
    {ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)} (h₀ : IsDiscreteFaithful ρ₀)
    {P : (FundamentalGroup S x₀ →* RealPGL m) → Prop} (hP : ∀ ρ, IsPositiveRep ρ₀ ρ → P ρ)
    {τ : FundamentalGroup S x₀ →* RealPGL m} (hτ : IsPositiveRep ρ₀ τ) :
    (∀ σ (h : P σ), conjClass σ h ∈ connectedComponent (conjClass (P := P) τ (hP τ hτ)) ↔
        IsPositiveRep ρ₀ σ) ∧
      Nonempty (connectedComponent (conjClass (P := P) τ (hP τ hτ)) ≃ₜ
        EuclideanSpace ℝ (Fin ((m ^ 2 - 1) * (2 * g - 2)))) := by
  obtain ⟨E, _, _, Φ, coord, hΦ, hcoord, hinv, hright, hleft, ⟨e⟩⟩ :=
    exists_positive_section hS hg hm h₀
  obtain ⟨C, hC, hcov⟩ := isCocompactRep_of_surface hS (by omega) h₀
  have hR : IsClopen {f : RepSubspace (fun _ : FundamentalGroup S x₀ →* RealPGL m => True) |
      ∃ ρ, IsPositiveRep ρ₀ ρ ∧ ⇑ρ = f.1} :=
    ⟨isClosed_setOf_isPositiveRep h₀ hC hcov, isOpen_setOf_isPositiveRep h₀ hC hcov⟩
  have hconj : ∀ (ρ σ : FundamentalGroup S x₀ →* RealPGL m) (a : RealPGL m),
      (∀ γ, σ γ = a * ρ γ * a⁻¹) → IsPositiveRep ρ₀ ρ → IsPositiveRep ρ₀ σ := fun ρ σ a hσ hρ => by
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective a
    exact IsPositiveRep.conj hρ A hσ
  obtain ⟨b, hb⟩ := hright ⟨τ, τ, hτ, rfl⟩
  have hΦR : ∀ c, IsPositiveRep ρ₀ (Φ c) := forall_of_isClopen hR Φ hΦ
    (c₀ := coord ⟨τ, τ, hτ, rfl⟩)
    (hconj τ _ b⁻¹ (fun γ => by rw [show τ γ = _ from hb γ]; group) hτ)
  exact (connectedComponent_conjClass hR hconj hP Φ hΦ hΦR coord hcoord
    (fun c => hleft c (hΦR c)) hinv hright τ hτ).imp_right fun ⟨f⟩ => ⟨f.trans e⟩

/-- A class lies in the component of a positive class exactly when it is positive. -/
theorem conjClass_mem_connectedComponent_iff_isPositiveRep (hS : Surface.IsOfType S g 0 0)
    (hg : 2 ≤ g) [IsMulTorsionFree (FundamentalGroup S x₀)] {m : ℕ} (hm : 2 ≤ m)
    {ρ₀ : FundamentalGroup S x₀ →* PSL(2, ℝ)} (h₀ : IsDiscreteFaithful ρ₀)
    {P : (FundamentalGroup S x₀ →* RealPGL m) → Prop} (hP : ∀ ρ, IsPositiveRep ρ₀ ρ → P ρ)
    (σ : FundamentalGroup S x₀ →* RealPGL m) (h : P σ)
    {τ : FundamentalGroup S x₀ →* RealPGL m} (hτ : IsPositiveRep ρ₀ τ) :
    conjClass σ h ∈ connectedComponent (conjClass (P := P) τ (hP τ hτ)) ↔
      IsPositiveRep ρ₀ σ :=
  (connectedComponent_isPositiveRep hS hg hm h₀ hP hτ).1 σ h

end FurtherTheory
