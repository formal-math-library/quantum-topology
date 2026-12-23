/-
Elements of a group on the singular edges of a space.
-/
import Canon.Lemmas.FundamentalGroup.CentralExtensionLift

/-!
# Labels of singular edges with values in a group

Let every singular edge of a path-connected space have a label in a group `E`, such that the defect
`e₁₂ * e₀₁ * e₀₂⁻¹` of every triangle lies in a central subgroup.  The defects form a two-cocycle,
and two families with the same labels on loops, up to the central subgroup, have defects that
differ by a coboundary.

## Main results

* `FurtherTheorems.EdgeLabel.defect_cocycle`: the defects form a cocycle.
* `FurtherTheorems.EdgeLabel.exists_defect_eq`: the defects only depend on the labels of loops, up to a
  coboundary.
-/

open CategoryTheory Simplicial Hurewicz

namespace FurtherTheorems.EdgeLabel

universe u v

variable {X : Type u} [TopologicalSpace X]

section Flat

variable {G : Type v} [Group G]

/-- The labels of the edges of every triangle satisfy `e₀₂ = e₁₂ * e₀₁`. -/
def IsFlat (e : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → G) : Prop :=
  ∀ τ, e ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) =
    e ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) * e ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ)

variable {e e' : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → G}

/-- The label of a concatenation. -/
theorem IsFlat.trans (he : IsFlat e) {a b c : X} (α : Path a b) (β : Path b c) :
    e (pathSimplex (α.trans β)) = e (pathSimplex β) * e (pathSimplex α) := by
  rw [← δ_one_transTriangle α β, he, δ_zero_transTriangle, δ_two_transTriangle]

/-- The label of a constant path. -/
theorem IsFlat.refl (he : IsFlat e) (a : X) : e (pathSimplex (Path.refl a)) = 1 := by
  have h := he.trans (Path.refl a) (Path.refl a)
  rw [Path.refl_trans_refl] at h
  exact right_eq_mul.1 h

/-- Homotopic paths have the same label. -/
theorem IsFlat.homotopic (he : IsFlat e) {a b : X} {α α' : Path a b} (h : α.Homotopic α') :
    e (pathSimplex α) = e (pathSimplex α') := by
  obtain ⟨F⟩ := h
  have h1 := he (mapSimplex 2 (upperTriangle F))
  rw [δ_one_upperTriangle, δ_zero_upperTriangle, δ_two_upperTriangle, he.refl, one_mul] at h1
  have h2 := he (mapSimplex 2 (lowerTriangle F))
  rw [δ_one_lowerTriangle, δ_zero_lowerTriangle, δ_two_lowerTriangle, he.refl, mul_one] at h2
  exact h1.symm.trans h2

/-- The label of a reversed path. -/
theorem IsFlat.symm (he : IsFlat e) {a b : X} (α : Path a b) :
    e (pathSimplex α.symm) = (e (pathSimplex α))⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← he.trans, ← he.refl a]
  exact he.homotopic ⟨(Path.Homotopy.reflTransSymm α).symm⟩

/-- Two families with the same labels on the loops at a point differ by labels of the points. -/
theorem IsFlat.exists_gauge [PathConnectedSpace X] (he : IsFlat e) (he' : IsFlat e') (x : X)
    (h : ∀ γ : Path x x, e' (pathSimplex γ) = e (pathSimplex γ)) :
    ∃ g : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌ → G, ∀ σ,
      e' σ = g ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ) * e σ *
        (g ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ))⁻¹ := by
  let P : ∀ v : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌, Path x (TopCat.toSSetObj₀Equiv v) :=
    fun v => PathConnectedSpace.somePath (X := X) x (TopCat.toSSetObj₀Equiv v)
  refine ⟨fun v => e' (pathSimplex (P v)) * (e (pathSimplex (P v)))⁻¹, fun σ => ?_⟩
  have h1 := h ((P _).trans ((simplexPath σ).trans (P _).symm))
  rw [he.trans, he'.trans, he.trans, he'.trans, he.symm, he'.symm, pathSimplex_simplexPath,
    mul_assoc, mul_assoc, inv_mul_eq_iff_eq_mul] at h1
  rw [eq_mul_inv_of_mul_eq h1]
  group

end Flat

section Central

variable {E : Type v} [Group E] {A : Subgroup E}
  {e e' : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → E}

/-- The defects of the four faces of a tetrahedron satisfy the cocycle relation. -/
theorem defect_cocycle (hA : A ≤ Subgroup.center E)
    (he : ∀ τ, e ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) *
      e ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) *
        (e ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ))⁻¹ ∈ A)
    {c : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌ → E}
    (hc : ∀ τ, c τ = e ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) *
      e ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) *
        (e ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ))⁻¹)
    (ρ : (TopCat.toSSet.obj (TopCat.of X)) _⦋3⦌) :
    c ((TopCat.toSSet.obj (TopCat.of X)).δ 0 ρ) * c ((TopCat.toSSet.obj (TopCat.of X)).δ 2 ρ) =
      c ((TopCat.toSSet.obj (TopCat.of X)).δ 3 ρ) *
        c ((TopCat.toSSet.obj (TopCat.of X)).δ 1 ρ) := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  have t : ∀ τ : S _⦋2⦌, e (S.δ 0 τ) * e (S.δ 2 τ) = c τ * e (S.δ 1 τ) :=
    fun τ => by rw [hc, inv_mul_cancel_right]
  have hz : ∀ (τ : S _⦋2⦌) (g : E), g * c τ = c τ * g := fun τ g =>
    Subgroup.mem_center_iff.1 (hA (hc τ ▸ he τ)) g
  have f0 := t (S.δ 0 ρ)
  have f1 := t (S.δ 1 ρ)
  have f2 := t (S.δ 2 ρ)
  have f3 := t (S.δ 3 ρ)
  rw [show S.δ 0 (S.δ 0 ρ) = S.δ 0 (S.δ 1 ρ) from
      (S.δ_comp_δ_apply (n := 1) (i := 0) (j := 0) le_rfl ρ).symm,
    show S.δ 2 (S.δ 0 ρ) = S.δ 0 (S.δ 3 ρ) from
      (S.δ_comp_δ_apply (n := 1) (i := 0) (j := 2) (by decide) ρ).symm,
    show S.δ 1 (S.δ 0 ρ) = S.δ 0 (S.δ 2 ρ) from
      (S.δ_comp_δ_apply (n := 1) (i := 0) (j := 1) (by decide) ρ).symm] at f0
  rw [show S.δ 2 (S.δ 1 ρ) = S.δ 1 (S.δ 3 ρ) from
      (S.δ_comp_δ_apply (n := 1) (i := 1) (j := 2) (by decide) ρ).symm,
    show S.δ 1 (S.δ 1 ρ) = S.δ 1 (S.δ 2 ρ) from
      (S.δ_comp_δ_apply (n := 1) (i := 1) (j := 1) le_rfl ρ).symm] at f1
  rw [show S.δ 2 (S.δ 2 ρ) = S.δ 2 (S.δ 3 ρ) from
      (S.δ_comp_δ_apply (n := 1) (i := 2) (j := 2) le_rfl ρ).symm] at f2
  apply mul_right_cancel (b := e (S.δ 1 (S.δ 2 ρ)))
  rw [mul_assoc, ← f2, ← mul_assoc, ← f0, mul_assoc, f3, ← mul_assoc, hz, mul_assoc, f1,
    ← mul_assoc]

/-- The defect of a triangle whose labels are changed by labels of the vertices and by central
elements. -/
theorem defect_gauge {b₀ b₁ b₂ g₀ g₁ g₂ e₀ e₁ e₂ : E} (h₁ : ∀ g, g * b₁⁻¹ = b₁⁻¹ * g)
    (h₂ : ∀ g, g * b₂ = b₂ * g) (h : ∀ g, g * (e₀ * e₂ * e₁⁻¹) = e₀ * e₂ * e₁⁻¹ * g) :
    b₀ * (g₂ * e₀ * g₁⁻¹) * (b₂ * (g₁ * e₂ * g₀⁻¹)) * (b₁ * (g₂ * e₁ * g₀⁻¹))⁻¹ =
      b₀ * b₂ * b₁⁻¹ * (e₀ * e₂ * e₁⁻¹) := by
  calc b₀ * (g₂ * e₀ * g₁⁻¹) * (b₂ * (g₁ * e₂ * g₀⁻¹)) * (b₁ * (g₂ * e₁ * g₀⁻¹))⁻¹
      = b₀ * ((g₂ * e₀ * g₁⁻¹) * b₂) * (g₁ * e₂ * g₀⁻¹) * (g₂ * e₁ * g₀⁻¹)⁻¹ * b₁⁻¹ := by
        simp only [mul_inv_rev, mul_assoc]
    _ = b₀ * b₂ * (g₂ * (e₀ * e₂ * e₁⁻¹) * g₂⁻¹) * b₁⁻¹ := by
        rw [h₂]
        group
    _ = b₀ * b₂ * b₁⁻¹ * (e₀ * e₂ * e₁⁻¹) := by
        rw [h g₂, mul_inv_cancel_right, mul_assoc (b₀ * b₂), h₁, mul_assoc (b₀ * b₂)]

/-- The defects only depend on the labels of loops, up to a coboundary. -/
theorem exists_defect_eq [PathConnectedSpace X] (hA : A ≤ Subgroup.center E)
    (he : ∀ τ, e ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) *
      e ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) *
        (e ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ))⁻¹ ∈ A)
    (he' : ∀ τ, e' ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) *
      e' ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) *
        (e' ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ))⁻¹ ∈ A) (x : X)
    (h : ∀ γ : Path x x, e' (pathSimplex γ) * (e (pathSimplex γ))⁻¹ ∈ A) :
    ∃ b : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → A, ∀ τ,
      e' ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) *
          e' ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) *
            (e' ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ))⁻¹ =
        (b ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) : E) *
            b ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) *
              (b ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) : E)⁻¹ *
          (e ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) *
            e ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ) *
              (e ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ))⁻¹) := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  have hn : A.Normal := ⟨fun a ha g => by
    rw [Subgroup.mem_center_iff.1 (hA ha) g, mul_inv_cancel_right]
    exact ha⟩
  have hq : ∀ {f : S _⦋1⦌ → E}, (∀ τ, f (S.δ 0 τ) * f (S.δ 2 τ) * (f (S.δ 1 τ))⁻¹ ∈ A) →
      IsFlat fun σ => (QuotientGroup.mk (f σ) : E ⧸ A) := fun {f} hf τ => by
    rw [← QuotientGroup.mk_mul, eq_comm, ← mul_inv_eq_one, ← QuotientGroup.mk_inv,
      ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
    exact hf τ
  obtain ⟨g, hg⟩ := (hq he).exists_gauge (hq he') x fun γ => by
    rw [← mul_inv_eq_one, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
    exact h γ
  choose G hG using fun v => QuotientGroup.mk_surjective (g v)
  have hb : ∀ σ, e' σ * (G (S.δ 0 σ) * e σ * (G (S.δ 1 σ))⁻¹)⁻¹ ∈ A := fun σ => by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, hg σ]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hG]
    exact mul_inv_cancel _
  refine ⟨fun σ => ⟨_, hb σ⟩, fun τ => ?_⟩
  have hz : ∀ a ∈ A, ∀ g : E, g * a = a * g := fun a ha g => Subgroup.mem_center_iff.1 (hA ha) g
  have v2 : S.δ 0 (S.δ 0 τ) = S.δ 0 (S.δ 1 τ) :=
    (S.δ_comp_δ_apply (n := 0) (i := 0) (j := 0) le_rfl τ).symm
  have v1 : S.δ 1 (S.δ 0 τ) = S.δ 0 (S.δ 2 τ) :=
    (S.δ_comp_δ_apply (n := 0) (i := 0) (j := 1) (by decide) τ).symm
  have v0 : S.δ 1 (S.δ 1 τ) = S.δ 1 (S.δ 2 τ) :=
    (S.δ_comp_δ_apply (n := 0) (i := 1) (j := 1) le_rfl τ).symm
  have key := defect_gauge (b₀ := e' (S.δ 0 τ) * (G (S.δ 0 (S.δ 0 τ)) * e (S.δ 0 τ) *
      (G (S.δ 1 (S.δ 0 τ)))⁻¹)⁻¹) (g₀ := G (S.δ 1 (S.δ 2 τ))) (g₁ := G (S.δ 1 (S.δ 0 τ)))
    (g₂ := G (S.δ 0 (S.δ 0 τ))) (hz _ (inv_mem (hb (S.δ 1 τ)))) (hz _ (hb (S.δ 2 τ)))
    (hz _ (he τ))
  rw [inv_mul_cancel_right, v1, inv_mul_cancel_right, v2, ← v0, inv_mul_cancel_right] at key
  change _ = e' (S.δ 0 τ) * (G (S.δ 0 (S.δ 0 τ)) * e (S.δ 0 τ) * (G (S.δ 1 (S.δ 0 τ)))⁻¹)⁻¹ *
    (e' (S.δ 2 τ) * (G (S.δ 0 (S.δ 2 τ)) * e (S.δ 2 τ) * (G (S.δ 1 (S.δ 2 τ)))⁻¹)⁻¹) *
    (e' (S.δ 1 τ) * (G (S.δ 0 (S.δ 1 τ)) * e (S.δ 1 τ) * (G (S.δ 1 (S.δ 1 τ)))⁻¹)⁻¹)⁻¹ * _
  rw [v2, v1, ← v0]
  exact key

end Central

end FurtherTheorems.EdgeLabel
