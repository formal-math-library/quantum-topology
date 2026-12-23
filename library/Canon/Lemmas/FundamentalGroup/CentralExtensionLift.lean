/-
Homomorphisms from fundamental groups lift to central extensions when two-cocycles split.
-/
import Canon.Lemmas.SingularCohomology.TwoCocycleExact
import Canon.Lemmas.SingularHomology.PathChain

/-!
# Lifting homomorphisms of fundamental groups to central extensions

Let `X` be a path-connected space in which every singular two-cocycle is a coboundary, and `p` a
central extension of a group `Q`.  A homomorphism `ψ` from `π₁(X, x)` to `Q` gives to every
singular one-simplex an element of the extension, by closing the simplex up to a loop, applying
`ψ` and choosing a preimage.  The failure of these elements to multiply around two-simplices is a
two-cocycle with values in the kernel; a primitive of it corrects them to a lift of `ψ`.

## Main results

* `FundamentalGroup.exists_obstruction`, `FundamentalGroup.exists_lift_of_obstruction_eq_coboundary`:
  the obstruction cocycle of a set-theoretic lift and the correction by its primitive.
* `FundamentalGroup.exists_lift_of_central_of_pullback`: the lift, when the obstruction is a
  coboundary on the sources of a family of maps.
* `FundamentalGroup.exists_lift_of_central`: the lift.
* `FundamentalGroup.exists_lift_of_homology_two`: the lift for vanishing second and projective
  first homology.
-/

universe u v

open CategoryTheory Simplicial Opposite

namespace Hurewicz

variable {X : Type u} [TopologicalSpace X] [PathConnectedSpace X]

/-- The class in the fundamental group at `x` of a path, closed up by the chosen paths. -/
noncomputable def conjLoopClass (x : X) {a b : X} (γ : Path a b) : FundamentalGroup X x :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (conjPath x γ))

/-- The class of a concatenation is the product in the opposite order. -/
theorem conjLoopClass_trans (x : X) {a b c : X} (γ : Path a b) (γ' : Path b c) :
    conjLoopClass x (γ.trans γ') = conjLoopClass x γ' * conjLoopClass x γ := by
  unfold conjLoopClass
  rw [End.mul_def, mk_conjPath, mk_conjPath, mk_conjPath]
  have : FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (γ.trans γ')) =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ) ≫
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ') := rfl
  rw [this]
  simp

/-- The class only depends on the underlying map of the path. -/
theorem conjLoopClass_congr (x : X) {a b a' b' : X} (γ : Path a b) (γ' : Path a' b')
    (h : ∀ t, γ t = γ' t) : conjLoopClass x γ = conjLoopClass x γ' := by
  obtain rfl : a = a' := by rw [← γ.source, ← γ'.source, h]
  obtain rfl : b = b' := by rw [← γ.target, ← γ'.target, h]
  obtain rfl : γ = γ' := Path.ext (funext h)
  rfl

/-- The class of a loop at the base point is a conjugate of its class by a fixed element. -/
theorem conjLoopClass_loop {x : X} (γ : Path x x) :
    conjLoopClass x γ =
      (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x x)))⁻¹ *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) *
        FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x x)) := by
  rfl

/-- The classes of the edges of a singular two-simplex satisfy the triangle relation. -/
theorem conjLoopClass_triangle (x : X) (τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌) :
    conjLoopClass x (simplexPath ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ)) =
      conjLoopClass x (simplexPath ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ)) *
        conjLoopClass x (simplexPath ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ)) := by
  let f := (TopCat.of X).toSSetObjEquiv _ τ
  rw [conjLoopClass_congr x (simplexPath ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ))
      ((edgePath 2 0 1 rfl rfl).map f.continuous) (fun _ => rfl),
    conjLoopClass_congr x (simplexPath ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ))
      ((edgePath 0 1 2 rfl rfl).map f.continuous) (fun _ => rfl),
    conjLoopClass_congr x (simplexPath ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ))
      ((edgePath 1 0 2 rfl rfl).map f.continuous) (fun _ => rfl),
    ← conjLoopClass_trans, ← Path.map_trans]
  unfold conjLoopClass
  rw [mk_conjPath, mk_conjPath,
    (FundamentalGroupoid.fromPath_eq_iff_homotopic _ _).2 (edgePath_homotopic.map f).symm]

end Hurewicz

namespace FundamentalGroup

open Hurewicz

variable {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] {E Q : Type v} [Group E]
  [Group Q]

omit [PathConnectedSpace X] in
/-- Elements of the extension attached to the one-simplices that multiply around two-simplices
give a homomorphism of the fundamental group. -/
theorem exists_hom_of_triangle (x : X)
    (e : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → E)
    (he : ∀ τ, e ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) =
      e ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) * e ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ)) :
    ∃ θ : FundamentalGroup X x →* E, ∀ γ : Path x x,
      θ (fromPath (Path.Homotopic.Quotient.mk γ)) = e (pathSimplex γ) := by
  have htrans : ∀ {a b c : X} (α : Path a b) (β : Path b c),
      e (pathSimplex (α.trans β)) = e (pathSimplex β) * e (pathSimplex α) := fun α β => by
    rw [← δ_one_transTriangle α β, he, δ_zero_transTriangle, δ_two_transTriangle]
  have hrefl : ∀ a : X, e (pathSimplex (Path.refl a)) = 1 := fun a => by
    have h := htrans (Path.refl a) (Path.refl a)
    rw [Path.refl_trans_refl] at h
    exact right_eq_mul.1 h
  have hhom : ∀ {a b : X} {α α' : Path a b}, α.Homotopic α' →
      e (pathSimplex α) = e (pathSimplex α') := by
    rintro a b α α' ⟨F⟩
    have h1 := he (mapSimplex 2 (upperTriangle F))
    rw [δ_one_upperTriangle, δ_zero_upperTriangle, δ_two_upperTriangle, hrefl, one_mul] at h1
    have h2 := he (mapSimplex 2 (lowerTriangle F))
    rw [δ_one_lowerTriangle, δ_zero_lowerTriangle, δ_two_lowerTriangle, hrefl, mul_one] at h2
    exact h1.symm.trans h2
  let θ₀ : Path.Homotopic.Quotient x x → E :=
    Quotient.lift (fun γ => e (pathSimplex γ)) fun _ _ h => hhom h
  refine ⟨MonoidHom.mk' (fun g => θ₀ (toPath g)) ?_, fun _ => rfl⟩
  intro g h
  obtain ⟨α, hα⟩ := Quotient.exists_rep (toPath g)
  obtain ⟨β, hβ⟩ := Quotient.exists_rep (toPath h)
  have hgh : toPath (g * h) = Path.Homotopic.Quotient.mk (β.trans α) := by
    rw [show g = fromPath (Path.Homotopic.Quotient.mk α) from congrArg fromPath hα.symm,
      show h = fromPath (Path.Homotopic.Quotient.mk β) from congrArg fromPath hβ.symm]
    rfl
  rw [hgh, ← hα, ← hβ]
  exact htrans β α

/-- The obstruction of a set-theoretic lift of `ψ` takes values in the kernel and is a two-cocycle:
the four faces of a three-simplex satisfy the multiplicative cocycle relation. -/
theorem exists_obstruction (x : X) (p : E →* Q) (hc : p.ker ≤ Subgroup.center E)
    (ψ : FundamentalGroup X x →* Q) (θ : FundamentalGroup X x → E) (hθ : ∀ g, p (θ g) = ψ g) :
    ∃ c : (TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌ → p.ker,
      (∀ τ, (c τ : E) =
        θ (conjLoopClass x (simplexPath ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ))) *
          θ (conjLoopClass x (simplexPath ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ))) *
          (θ (conjLoopClass x (simplexPath ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ))))⁻¹) ∧
      ∀ ρ, (c ((TopCat.toSSet.obj (TopCat.of X)).δ 0 ρ) : E) *
          c ((TopCat.toSSet.obj (TopCat.of X)).δ 2 ρ) =
        (c ((TopCat.toSSet.obj (TopCat.of X)).δ 3 ρ) : E) *
          c ((TopCat.toSSet.obj (TopCat.of X)).δ 1 ρ) := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let e : S _⦋1⦌ → E := fun σ => θ (conjLoopClass x (simplexPath σ))
  have hmem : ∀ τ : S _⦋2⦌, e (S.δ 0 τ) * e (S.δ 2 τ) * (e (S.δ 1 τ))⁻¹ ∈ p.ker := by
    intro τ
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv]
    simp only [e, hθ]
    rw [← map_mul, ← conjLoopClass_triangle, mul_inv_cancel]
  let c : S _⦋2⦌ → p.ker := fun τ => ⟨_, hmem τ⟩
  refine ⟨c, fun τ => rfl, fun ρ => ?_⟩
  have t : ∀ τ : S _⦋2⦌, e (S.δ 0 τ) * e (S.δ 2 τ) = (c τ : E) * e (S.δ 1 τ) :=
    fun τ => (inv_mul_cancel_right _ _).symm
  let e01 := e (S.δ 2 (S.δ 3 ρ))
  let e02 := e (S.δ 1 (S.δ 3 ρ))
  let e03 := e (S.δ 1 (S.δ 2 ρ))
  let e12 := e (S.δ 0 (S.δ 3 ρ))
  let e13 := e (S.δ 0 (S.δ 2 ρ))
  let e23 := e (S.δ 0 (S.δ 1 ρ))
  have f0 : e23 * e12 = (c (S.δ 0 ρ) : E) * e13 := by
    have h1 : S.δ 0 (S.δ 1 ρ) = S.δ 0 (S.δ 0 ρ) :=
      S.δ_comp_δ_apply (n := 1) (i := 0) (j := 0) le_rfl ρ
    have h2 : S.δ 0 (S.δ 3 ρ) = S.δ 2 (S.δ 0 ρ) :=
      S.δ_comp_δ_apply (n := 1) (i := 0) (j := 2) (by decide) ρ
    have h3 : S.δ 0 (S.δ 2 ρ) = S.δ 1 (S.δ 0 ρ) :=
      S.δ_comp_δ_apply (n := 1) (i := 0) (j := 1) (by decide) ρ
    simp only [e23, e12, e13, h1, h2, h3]
    exact t _
  have f1 : e23 * e02 = (c (S.δ 1 ρ) : E) * e03 := by
    have h1 : S.δ 1 (S.δ 3 ρ) = S.δ 2 (S.δ 1 ρ) :=
      S.δ_comp_δ_apply (n := 1) (i := 1) (j := 2) (by decide) ρ
    have h2 : S.δ 1 (S.δ 2 ρ) = S.δ 1 (S.δ 1 ρ) :=
      S.δ_comp_δ_apply (n := 1) (i := 1) (j := 1) le_rfl ρ
    simp only [e23, e02, e03, h1, h2]
    exact t _
  have f2 : e13 * e01 = (c (S.δ 2 ρ) : E) * e03 := by
    have h1 : S.δ 2 (S.δ 3 ρ) = S.δ 2 (S.δ 2 ρ) :=
      S.δ_comp_δ_apply (n := 1) (i := 2) (j := 2) le_rfl ρ
    simp only [e13, e01, e03, h1]
    exact t _
  have f3 : e12 * e01 = (c (S.δ 3 ρ) : E) * e02 := t _
  have hz : ∀ (z : p.ker) (g : E), g * (z : E) = z * g := fun z g =>
    Subgroup.mem_center_iff.1 (hc z.2) g
  apply mul_right_cancel (b := e03)
  rw [mul_assoc, ← f2, ← mul_assoc, ← f0, mul_assoc, f3, ← mul_assoc, hz, mul_assoc, f1,
    ← mul_assoc]

/-- A set-theoretic lift of `ψ` whose obstruction is the coboundary of a cochain with values in
the kernel can be corrected to a homomorphism lifting `ψ`. -/
theorem exists_lift_of_obstruction_eq_coboundary (x : X) (p : E →* Q)
    (hc : p.ker ≤ Subgroup.center E) (ψ : FundamentalGroup X x →* Q)
    (θ : FundamentalGroup X x → E) (hθ : ∀ g, p (θ g) = ψ g)
    (b : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → p.ker)
    (hb : ∀ τ, θ (conjLoopClass x (simplexPath ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ))) *
          θ (conjLoopClass x (simplexPath ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ))) *
          (θ (conjLoopClass x (simplexPath ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ))))⁻¹ =
        (b ((TopCat.toSSet.obj (TopCat.of X)).δ 0 τ) : E) *
          (b ((TopCat.toSSet.obj (TopCat.of X)).δ 1 τ) : E)⁻¹ *
          b ((TopCat.toSSet.obj (TopCat.of X)).δ 2 τ)) :
    ∃ ψ' : FundamentalGroup X x →* E, ∀ g, p (ψ' g) = ψ g := by
  let S := TopCat.toSSet.obj (TopCat.of X)
  let e : S _⦋1⦌ → E := fun σ => θ (conjLoopClass x (simplexPath σ))
  let e' : S _⦋1⦌ → E := fun σ => (b σ : E)⁻¹ * e σ
  have he' : ∀ τ, e' (S.δ 1 τ) = e' (S.δ 0 τ) * e' (S.δ 2 τ) := by
    intro τ
    have ht : e (S.δ 0 τ) * e (S.δ 2 τ) =
        (b (S.δ 0 τ) : E) * (b (S.δ 1 τ) : E)⁻¹ * b (S.δ 2 τ) * e (S.δ 1 τ) := by
      rw [← hb τ, inv_mul_cancel_right]
    have hz : ∀ g : E, g * (b (S.δ 2 τ) : E)⁻¹ = (b (S.δ 2 τ) : E)⁻¹ * g :=
      fun g => Subgroup.mem_center_iff.1 (inv_mem (hc (b (S.δ 2 τ)).2)) g
    have hz' : ∀ g : E, g * (b (S.δ 0 τ) : E) = (b (S.δ 0 τ) : E) * g :=
      fun g => Subgroup.mem_center_iff.1 (hc (b (S.δ 0 τ)).2) g
    simp only [e']
    rw [mul_assoc, ← mul_assoc (e (S.δ 0 τ)), hz, mul_assoc, ht]
    simp only [← mul_assoc]
    congr 1
    rw [show ∀ a : E, a * (b (S.δ 2 τ) : E)⁻¹ * b (S.δ 0 τ) =
      a * (b (S.δ 0 τ) : E) * (b (S.δ 2 τ) : E)⁻¹ from fun a => by
        rw [mul_assoc, hz', ← mul_assoc]]
    rw [inv_mul_cancel, one_mul, mul_assoc]
    have := hz ((b (S.δ 1 τ) : E)⁻¹)
    rw [← mul_assoc, ← this, inv_mul_cancel_right]
  obtain ⟨φ, hφ⟩ := exists_hom_of_triangle x e' he'
  let u := fromPath (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x x))
  refine ⟨MonoidHom.mk' (fun g => θ u * φ g * (θ u)⁻¹) fun g h => ?_, fun g => ?_⟩
  · rw [map_mul]
    group
  · obtain ⟨γ, hγ⟩ := Quotient.exists_rep (toPath g)
    obtain rfl : fromPath (Path.Homotopic.Quotient.mk γ) = g := congrArg fromPath hγ
    have hker : p (b (pathSimplex γ) : E) = 1 := (b (pathSimplex γ)).2
    have hconj : conjLoopClass x (simplexPath (pathSimplex γ)) = conjLoopClass x γ :=
      conjLoopClass_congr x _ _ (simplexPath_pathSimplex_apply γ)
    simp only [MonoidHom.mk'_apply, hφ, e', map_mul, map_inv, hker, inv_one, one_mul, e, hθ,
      hconj, conjLoopClass_loop, u]
    group

/-- Along a continuous map `g` from a path-connected space, the obstruction of a set-theoretic
lift of `ψ` differs by a coboundary from the obstruction of any set-theoretic lift of the
composed homomorphism. -/
theorem exists_pullback_obstruction_eq_coboundary (x : X) (p : E →* Q)
    (hc : p.ker ≤ Subgroup.center E) (ψ : FundamentalGroup X x →* Q)
    (θ : FundamentalGroup X x → E) (hθ : ∀ h, p (θ h) = ψ h) {Y : Type u} [TopologicalSpace Y]
    [PathConnectedSpace Y] (g : C(Y, X)) (y : Y) (d : Path (g y) x)
    (η : FundamentalGroup Y y → E)
    (hη : ∀ h, p (η h) = ψ (fundamentalGroupMulEquivOfPath d (map g y h))) :
    ∃ β : (TopCat.toSSet.obj (TopCat.of Y)) _⦋1⦌ → p.ker, ∀ τ,
      θ (conjLoopClass x (simplexPath ((TopCat.toSSet.obj (TopCat.of X)).δ 0
          ((TopCat.toSSet.map (TopCat.ofHom g)).app (op ⦋2⦌) τ)))) *
        θ (conjLoopClass x (simplexPath ((TopCat.toSSet.obj (TopCat.of X)).δ 2
          ((TopCat.toSSet.map (TopCat.ofHom g)).app (op ⦋2⦌) τ)))) *
        (θ (conjLoopClass x (simplexPath ((TopCat.toSSet.obj (TopCat.of X)).δ 1
          ((TopCat.toSSet.map (TopCat.ofHom g)).app (op ⦋2⦌) τ)))))⁻¹ =
      (β ((TopCat.toSSet.obj (TopCat.of Y)).δ 0 τ) : E) *
        (β ((TopCat.toSSet.obj (TopCat.of Y)).δ 1 τ) : E)⁻¹ *
        β ((TopCat.toSSet.obj (TopCat.of Y)).δ 2 τ) *
        (η (conjLoopClass y (simplexPath ((TopCat.toSSet.obj (TopCat.of Y)).δ 0 τ))) *
          η (conjLoopClass y (simplexPath ((TopCat.toSSet.obj (TopCat.of Y)).δ 2 τ))) *
          (η (conjLoopClass y (simplexPath ((TopCat.toSSet.obj (TopCat.of Y)).δ 1 τ))))⁻¹) := by
  let S := TopCat.toSSet.obj (TopCat.of Y)
  let W : Y → FundamentalGroup X x := fun a =>
    fromPath (Path.Homotopic.Quotient.mk ((PathConnectedSpace.somePath x (g a)).trans
      (((PathConnectedSpace.somePath y a).map g.continuous).symm.trans d)))
  let a₀ : S _⦋1⦌ → Y := fun σ => TopCat.toSSetObj₀Equiv (X := TopCat.of Y) (S.δ 1 σ)
  let a₁ : S _⦋1⦌ → Y := fun σ => TopCat.toSSetObj₀Equiv (X := TopCat.of Y) (S.δ 0 σ)
  have hW : ∀ {a b : Y} (γ : Path a b), conjLoopClass x (γ.map g.continuous) =
      (W b)⁻¹ * fundamentalGroupMulEquivOfPath d (map g y (conjLoopClass y γ)) * W a := by
    intro a b γ
    unfold conjLoopClass
    rw [mk_conjPath]
    change _ = FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk
        ((PathConnectedSpace.somePath x (g a)).trans
          (((PathConnectedSpace.somePath y a).map g.continuous).symm.trans d))) ≫
      ((Groupoid.inv (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk d)) ≫
        (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk
            ((conjPath y γ).map g.continuous)) ≫
          FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk d))) ≫
        Groupoid.inv (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk
          ((PathConnectedSpace.somePath x (g b)).trans
            (((PathConnectedSpace.somePath y b).map g.continuous).symm.trans d)))))
    have hsymm : ∀ {a b : FundamentalGroupoid X} (q : a ⟶ b),
        (Path.Homotopic.Quotient.symm q : b ⟶ a) = CategoryTheory.inv q := fun q =>
      (Groupoid.inv_eq_inv q)
    simp only [conjPath, Path.map_trans, ← Path.map_symm, FundamentalGroupoid.fromPath,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      ← FundamentalGroupoid.comp_eq, Groupoid.inv_eq_inv]
    erw [hsymm]
    simp
  let f : S _⦋1⦌ → E := fun σ =>
    (θ (W (a₁ σ)))⁻¹ * η (conjLoopClass y (simplexPath σ)) * θ (W (a₀ σ))
  obtain ⟨o, ho, -⟩ := exists_obstruction y p hc
    (ψ.comp ((fundamentalGroupMulEquivOfPath d).toMonoidHom.comp (map g y))) η hη
  have hz₀ : ∀ (z : p.ker) (a : E), a * (z : E) = z * a := fun z a =>
    Subgroup.mem_center_iff.1 (hc z.2) a
  have hf : ∀ τ, f (S.δ 0 τ) * f (S.δ 2 τ) * (f (S.δ 1 τ))⁻¹ = o τ := by
    intro τ
    have h1 : S.δ 0 (S.δ 1 τ) = S.δ 0 (S.δ 0 τ) :=
      S.δ_comp_δ_apply (n := 0) (i := 0) (j := 0) le_rfl τ
    have h2 : S.δ 0 (S.δ 2 τ) = S.δ 1 (S.δ 0 τ) :=
      S.δ_comp_δ_apply (n := 0) (i := 0) (j := 1) (by decide) τ
    have h3 : S.δ 1 (S.δ 2 τ) = S.δ 1 (S.δ 1 τ) :=
      S.δ_comp_δ_apply (n := 0) (i := 1) (j := 1) le_rfl τ
    simp only [f, a₀, a₁, h1, h2, h3]
    have key : ∀ p₀ p₁ p₂ a b c : E, c⁻¹ * p₀ * b * (b⁻¹ * p₂ * a) * (c⁻¹ * p₁ * a)⁻¹ =
        c⁻¹ * (p₀ * p₂ * p₁⁻¹) * c := fun _ _ _ _ _ _ => by group
    refine (key _ _ _ _ _ _).trans ?_
    erw [← ho τ]
    rw [mul_assoc, ← hz₀, inv_mul_cancel_left]
  let t : S _⦋1⦌ → E := fun σ =>
    θ (conjLoopClass x (simplexPath ((TopCat.toSSet.map (TopCat.ofHom g)).app (op ⦋1⦌) σ)))
  have hmem : ∀ σ, t σ * (f σ)⁻¹ ∈ p.ker := by
    intro σ
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
    simp only [t, f, hθ, map_mul, map_inv, hη]
    rw [← map_inv, ← map_mul, ← map_mul]
    congr 1
    rw [← hW (simplexPath σ)]
    exact conjLoopClass_congr x _ _ fun _ => rfl
  refine ⟨fun σ => ⟨t σ * (f σ)⁻¹, hmem σ⟩, fun τ => ?_⟩
  change t (S.δ 0 τ) * t (S.δ 2 τ) * (t (S.δ 1 τ))⁻¹ =
    t (S.δ 0 τ) * (f (S.δ 0 τ))⁻¹ * (t (S.δ 1 τ) * (f (S.δ 1 τ))⁻¹)⁻¹ *
      (t (S.δ 2 τ) * (f (S.δ 2 τ))⁻¹) *
      (η (conjLoopClass y (simplexPath (S.δ 0 τ))) * η (conjLoopClass y (simplexPath (S.δ 2 τ))) *
        (η (conjLoopClass y (simplexPath (S.δ 1 τ))))⁻¹)
  rw [← ho τ, ← hf τ]
  obtain ⟨z₀, hz0⟩ : ∃ z : p.ker, (z : E) = t (S.δ 0 τ) * (f (S.δ 0 τ))⁻¹ := ⟨⟨_, hmem _⟩, rfl⟩
  obtain ⟨z₁, hz1⟩ : ∃ z : p.ker, (z : E) = t (S.δ 1 τ) * (f (S.δ 1 τ))⁻¹ := ⟨⟨_, hmem _⟩, rfl⟩
  obtain ⟨z₂, hz2⟩ : ∃ z : p.ker, (z : E) = t (S.δ 2 τ) * (f (S.δ 2 τ))⁻¹ := ⟨⟨_, hmem _⟩, rfl⟩
  rw [← hz0, ← hz1, ← hz2, show t (S.δ 0 τ) = z₀ * f (S.δ 0 τ) by rw [hz0, inv_mul_cancel_right],
    show t (S.δ 1 τ) = z₁ * f (S.δ 1 τ) by rw [hz1, inv_mul_cancel_right],
    show t (S.δ 2 τ) = z₂ * f (S.δ 2 τ) by rw [hz2, inv_mul_cancel_right], mul_inv_rev]
  have hz1' : ∀ a : E, a * (z₁ : E)⁻¹ = (z₁ : E)⁻¹ * a := fun a =>
    Subgroup.mem_center_iff.1 (inv_mem (hc z₁.2)) a
  calc (z₀ : E) * f (S.δ 0 τ) * (z₂ * f (S.δ 2 τ)) * ((f (S.δ 1 τ))⁻¹ * (z₁ : E)⁻¹)
      = z₀ * (f (S.δ 0 τ) * z₂) * f (S.δ 2 τ) * (f (S.δ 1 τ))⁻¹ * (z₁ : E)⁻¹ := by group
    _ = z₀ * (z₂ * f (S.δ 0 τ)) * f (S.δ 2 τ) * (f (S.δ 1 τ))⁻¹ * (z₁ : E)⁻¹ := by rw [hz₀]
    _ = (z₁ : E)⁻¹ * (z₀ * z₂) * (f (S.δ 0 τ) * f (S.δ 2 τ) * (f (S.δ 1 τ))⁻¹) := by
        rw [hz1']
        group
    _ = _ := by rw [hz1' (z₀ : E)]; simp only [mul_assoc]

/-- **Lifting to central extensions along maps**: a homomorphism from `π₁(X, x)` lifts to a
central extension if it lifts on the fundamental groups of the sources of a family of maps to `X`
and every two-cocycle of `X` with values in the kernel whose pull-backs along the family are
coboundaries is a coboundary. -/
theorem exists_lift_of_central_of_pullback (x : X) (p : E →* Q) (hp : Function.Surjective p)
    (hc : p.ker ≤ Subgroup.center E) {ι : Type*} (Y : ι → Type u) [∀ i, TopologicalSpace (Y i)]
    [∀ i, PathConnectedSpace (Y i)] (g : ∀ i, C(Y i, X)) (y : ∀ i, Y i)
    (d : ∀ i, Path (g i (y i)) x)
    (hcob : ∀ (A : Type v) [AddCommGroup A] (φ : AlgebraicTopology.singularCochain X A 2),
      AlgebraicTopology.singularCoboundary ℤ X A 2 φ = 0 →
        (∀ i, ∃ b, AlgebraicTopology.singularCoboundary ℤ (Y i) A 1 b =
          AlgebraicTopology.singularCochainMap ℤ A 2 (g i) φ) →
        ∃ b, AlgebraicTopology.singularCoboundary ℤ X A 1 b = φ)
    (ψ : FundamentalGroup X x →* Q)
    (hlift : ∀ i, ∃ θ : FundamentalGroup (Y i) (y i) →* E, ∀ h,
      p (θ h) = ψ (fundamentalGroupMulEquivOfPath (d i) (map (g i) (y i) h))) :
    ∃ ψ' : FundamentalGroup X x →* E, ∀ g, p (ψ' g) = ψ g := by
  let _ : CommGroup p.ker :=
    { (inferInstance : Group p.ker) with
      mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.1 (hc b.2) a) }
  choose s hs using hp
  obtain ⟨c₀, hc₀, hrel⟩ := exists_obstruction x p hc ψ (fun g' => s (ψ g')) fun g' => hs _
  let S := TopCat.toSSet.obj (TopCat.of X)
  let c : S _⦋2⦌ → Additive p.ker := fun τ => Additive.ofMul (c₀ τ)
  have hcoc : AlgebraicTopology.singularCoboundary ℤ X (Additive p.ker) 2 c = 0 := by
    funext ρ
    rw [AlgebraicTopology.singularCoboundary_apply_eq_sum, Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
      show ((-1 : ℤ) ^ 2) = 1 by norm_num, show ((3 : Fin 4) : ℕ) = 3 from rfl,
      show ((-1 : ℤ) ^ 3) = -1 by norm_num, one_zsmul, neg_one_zsmul, Pi.zero_apply]
    have key' : c (S.δ 0 ρ) + c (S.δ 2 ρ) = c (S.δ 3 ρ) + c (S.δ 1 ρ) :=
      Additive.toMul.injective (Subtype.ext (hrel ρ))
    change c (S.δ 0 ρ) + -c (S.δ 1 ρ) + c (S.δ 2 ρ) + -c (S.δ 3 ρ) = 0
    rw [show c (S.δ 0 ρ) + -c (S.δ 1 ρ) + c (S.δ 2 ρ) + -c (S.δ 3 ρ) =
      c (S.δ 0 ρ) + c (S.δ 2 ρ) - (c (S.δ 3 ρ) + c (S.δ 1 ρ)) by abel, key', sub_self]
  have hpull : ∀ i, ∃ b, AlgebraicTopology.singularCoboundary ℤ (Y i) (Additive p.ker) 1 b =
      AlgebraicTopology.singularCochainMap ℤ (Additive p.ker) 2 (g i) c := fun i => by
    obtain ⟨θ, hθ⟩ := hlift i
    obtain ⟨β, hβ⟩ := exists_pullback_obstruction_eq_coboundary x p hc ψ (fun g' => s (ψ g'))
      (fun g' => hs _) (g i) (y i) (d i) θ hθ
    refine ⟨fun σ => Additive.ofMul (β σ), funext fun τ => ?_⟩
    rw [AlgebraicTopology.singularCoboundary_apply_eq_sum, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
      show ((-1 : ℤ) ^ 2) = 1 by norm_num, one_zsmul, neg_one_zsmul]
    refine Additive.toMul.injective (Subtype.ext (((hc₀ _).trans ((hβ τ).trans ?_)).symm))
    rw [← map_mul, ← conjLoopClass_triangle, mul_inv_cancel, mul_one]
    rfl
  obtain ⟨b, hb⟩ := hcob (Additive p.ker) c hcoc hpull
  refine exists_lift_of_obstruction_eq_coboundary x p hc ψ (fun g' => s (ψ g')) (fun g' => hs _)
    (fun σ => (b σ).toMul) fun τ => ?_
  have h := congrFun hb τ
  rw [AlgebraicTopology.singularCoboundary_apply_eq_sum, Fin.sum_univ_three] at h
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    show ((-1 : ℤ) ^ 2) = 1 by norm_num, one_zsmul, neg_one_zsmul] at h
  rw [← hc₀]
  exact (congrArg (fun a : Additive p.ker => ((a.toMul : p.ker) : E)) h).symm

/-- **Lifting to central extensions**: if every two-cocycle of a path-connected space `X` with
values in the kernel is a coboundary, a homomorphism from `π₁(X, x)` lifts to a central
extension. -/
theorem exists_lift_of_central (x : X) (p : E →* Q) (hp : Function.Surjective p)
    (hc : p.ker ≤ Subgroup.center E)
    (hcob : ∀ (A : Type v) [AddCommGroup A] (φ : AlgebraicTopology.singularCochain X A 2),
      AlgebraicTopology.singularCoboundary ℤ X A 2 φ = 0 →
        ∃ b, AlgebraicTopology.singularCoboundary ℤ X A 1 b = φ)
    (ψ : FundamentalGroup X x →* Q) :
    ∃ ψ' : FundamentalGroup X x →* E, ∀ g, p (ψ' g) = ψ g :=
  exists_lift_of_central_of_pullback x p hp hc (fun _ : PEmpty.{1} => X) (fun _ => ContinuousMap.id X)
    (fun _ => x) (fun _ => Path.refl x) (fun A _ φ hφ _ => hcob A φ hφ) ψ fun i => i.elim

/-- For a path-connected space with vanishing second and projective first homology, every
homomorphism from the fundamental group lifts to every central extension. -/
theorem exists_lift_of_homology_two (x : X) (p : E →* Q) (hp : Function.Surjective p)
    (hc : p.ker ≤ Subgroup.center E)
    [Module.Projective ℤ ((AlgebraicTopology.singularChainsOver ℤ X).homology 1)]
    (h2 : Subsingleton ((AlgebraicTopology.singularChainsOver ℤ X).homology 2))
    (ψ : FundamentalGroup X x →* Q) :
    ∃ ψ' : FundamentalGroup X x →* E, ∀ g, p (ψ' g) = ψ g :=
  exists_lift_of_central x p hp hc
    (fun A _ _ hφ => AlgebraicTopology.exists_singularCoboundary_eq_of_homology_two ℤ X A h2 hφ) ψ

end FundamentalGroup
