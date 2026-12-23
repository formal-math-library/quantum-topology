/-
The fundamental cycle of a closed surface in the bar complex of its fundamental group.
-/
import Canon.Goldman.CupPairing
import Canon.Lemmas.Bordism.SurfaceRealClasses
import Canon.Lemmas.AlgebraicTopology.CapPush
import Canon.Lemmas.FundamentalGroup.CentralExtensionLift
import Canon.Lemmas.Goldman.Symplectic.RelatorPrimitive
import Canon.Lemmas.Goldman.Symplectic.SurfaceGroupIso
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.SingularCohomology.One
import Canon.Lemmas.Surface.TypeCompact

/-!
# The fundamental class in the bar complex

A chain that represents the fundamental class of a closed surface in the bar complex of its
fundamental group evaluates products of homomorphisms as the intersection form evaluates their
classes.  As the intersection form is nondegenerate, evaluation on the chain is a fixed non-zero
multiple of evaluation on the chain of the relator.

## Main results

* `Goldman.exists_isFundamentalGroupCycle`: existence.
* `Goldman.IsFundamentalGroupCycle.linearCombination_coboundary`: the chain is a cycle.
* `Goldman.exists_forall_linearCombination_eq_handleSum`: the comparison with the relator.
-/

open CategoryTheory Simplicial AlgebraicTopology MulOpposite
open scoped Manifold ContDiff

noncomputable section

namespace Goldman

section Edges

variable {S : Type} [TopologicalSpace S] {x : S} (q : ∀ y, Path x y)

/-- The pair of the loops of the first and the last edge of a singular triangle. -/
def edgePair (τ : (TopCat.toSSet.obj (TopCat.of S)) _⦋2⦌) :
    (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ :=
  (edgeLoop q ((TopCat.toSSet.obj (TopCat.of S)).δ 2 τ),
    edgeLoop q ((TopCat.toSSet.obj (TopCat.of S)).δ 0 τ))

/-- The loop through a path closed up by the chosen paths. -/
def closedUp {a b : S} (p : Path a b) : FundamentalGroup S x :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((q a).trans (p.trans (q b).symm)))

/-- The loop only depends on the underlying map of the path. -/
theorem closedUp_congr {a b a' b' : S} (p : Path a b) (p' : Path a' b') (h : ∀ t, p t = p' t) :
    closedUp q p = closedUp q p' := by
  obtain rfl : a = a' := by rw [← p.source, ← p'.source, h]
  obtain rfl : b = b' := by rw [← p.target, ← p'.target, h]
  obtain rfl : p = p' := Path.ext (funext h)
  rfl

variable [PathConnectedSpace S]

/-- The correction between the chosen paths and the paths of the Hurewicz map. -/
def pathCorrection (y : S) : FundamentalGroup S x :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((PathConnectedSpace.somePath x y).trans (q y).symm))

/-- The loop is the class of the Hurewicz map, corrected at the two ends. -/
theorem closedUp_eq {a b : S} (p : Path a b) :
    closedUp q p =
      pathCorrection q b * Hurewicz.conjLoopClass x p * (pathCorrection q a)⁻¹ := by
  have hL : closedUp q p =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (q a)) ≫
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk p) ≫
        Groupoid.inv (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (q b))) := rfl
  have hu : ∀ y, pathCorrection q y =
      FundamentalGroupoid.fromPath
          (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x y)) ≫
        Groupoid.inv (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (q y))) :=
    fun y => rfl
  have hinv : (pathCorrection q a)⁻¹ = Groupoid.inv (FundamentalGroup.toArrow
      (pathCorrection q a)) := rfl
  unfold Hurewicz.conjLoopClass
  rw [hinv, End.mul_def, End.mul_def, Hurewicz.mk_conjPath, hL]
  show _ = Groupoid.inv (pathCorrection q a) ≫ _ ≫ pathCorrection q b
  rw [hu, hu]
  simp

/-- The loops of the edges multiply around a singular triangle. -/
theorem edgeLoop_triangle (τ : (TopCat.toSSet.obj (TopCat.of S)) _⦋2⦌) :
    edgeLoop q ((TopCat.toSSet.obj (TopCat.of S)).δ 1 τ) =
      edgeLoop q ((TopCat.toSSet.obj (TopCat.of S)).δ 2 τ) *
        edgeLoop q ((TopCat.toSSet.obj (TopCat.of S)).δ 0 τ) := by
  have e0 : (TopCat.toSSet.obj (TopCat.of S)).δ 0
        ((TopCat.toSSet.obj (TopCat.of S)).δ 1 τ) =
      (TopCat.toSSet.obj (TopCat.of S)).δ 0 ((TopCat.toSSet.obj (TopCat.of S)).δ 0 τ) :=
    (TopCat.toSSet.obj (TopCat.of S)).δ_comp_δ_apply (n := 0) (i := 0) (j := 0) le_rfl τ
  have e1 : (TopCat.toSSet.obj (TopCat.of S)).δ 1
        ((TopCat.toSSet.obj (TopCat.of S)).δ 1 τ) =
      (TopCat.toSSet.obj (TopCat.of S)).δ 1 ((TopCat.toSSet.obj (TopCat.of S)).δ 2 τ) :=
    ((TopCat.toSSet.obj (TopCat.of S)).δ_comp_δ_apply (n := 0) (i := 1) (j := 1) le_rfl τ).symm
  have e2 : (TopCat.toSSet.obj (TopCat.of S)).δ 0
        ((TopCat.toSSet.obj (TopCat.of S)).δ 2 τ) =
      (TopCat.toSSet.obj (TopCat.of S)).δ 1 ((TopCat.toSSet.obj (TopCat.of S)).δ 0 τ) :=
    (TopCat.toSSet.obj (TopCat.of S)).δ_comp_δ_apply (n := 0) (i := 0) (j := 1) (by decide) τ
  show op (closedUp q _) = op (closedUp q _) * op (closedUp q _)
  rw [← op_mul]
  refine congrArg op ?_
  simp only [closedUp_eq, e0, e1, e2, Hurewicz.conjLoopClass_triangle]
  group

/-- A homomorphism to an abelian group gives to the loop of the simplex of a based loop the value
of that loop. -/
theorem apply_edgeLoop_ofPath {A : Type*} [AddCommGroup A]
    (h : Additive (FundamentalGroup S x) →+ A) (p : Path x x) :
    h (Additive.ofMul (edgeLoop q (SingularSimplex.ofPath p)).unop) =
      h (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) := by
  show h (Additive.ofMul (closedUp q (Hurewicz.simplexPath (SingularSimplex.ofPath p)))) = _
  rw [← Hurewicz.pathSimplex_eq_ofPath, closedUp_congr q _ p
    (fun t => Hurewicz.simplexPath_pathSimplex_apply p t), closedUp_eq,
    Hurewicz.conjLoopClass_loop]
  simp only [ofMul_mul, ofMul_inv, map_add, map_neg]
  abel

end Edges

section Chains

variable {Γ : Type} [Group Γ] {M : Type*} [AddCommGroup M]

/-- A two-cocycle with trivial coefficients vanishes on boundaries. -/
theorem linearCombination_eq_zero_of_mem_boundaries₂ {f : Γ → Γ → M}
    (hf : ∀ a b c, f b c + f a (b * c) = f (a * b) c + f a b) {e : Γ × Γ →₀ ℤ}
    (he : e ∈ groupHomology.boundaries₂ (Rep.trivial ℤ Γ ℤ)) :
    Finsupp.linearCombination ℤ (fun ab => f ab.1 ab.2) e = 0 := by
  obtain ⟨w, rfl⟩ := he
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add w w' hw hw' => rw [map_add, map_add, hw, hw', add_zero]
  | single t n =>
    rw [groupHomology.d₃₂_single]
    simp only [map_add, map_sub, Finsupp.linearCombination_single,
      Representation.isTrivial_apply]
    rw [← smul_sub, ← smul_add, ← smul_sub, ← smul_zero n]
    congr 1
    rw [sub_add_eq_add_sub, hf, add_sub_cancel_left]
    abel

end Chains

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (oS : Manifold.Orientation (𝓡 2) S) {x : S}

/-- A surface is oriented on chains by the chains that represent its orientation. -/
theorem isOrientation_isLocalCycleAt_surface :
    IsOrientation fun (z : singularChain S 2) y => Manifold.IsLocalCycleAt oS z y :=
  have : IsManifold (𝓡 2) 1 S := IsManifold.of_le (n := ∞) (by simp)
  Manifold.isOrientation_isLocalCycleAt oS finrank_euclideanSpace_fin two_ne_zero
    fun _ => BoundarylessManifold.isInteriorPoint

variable {g : ℕ} (hS : Surface.IsOfType S g 0 0)

include hS in
/-- The fundamental class of a closed surface has a representative in the bar complex. -/
theorem exists_isFundamentalGroupCycle : ∃ c, IsFundamentalGroupCycle oS x c := by
  have := hS.compactSpace
  have := hS.t2Space
  have := hS.pathConnectedSpace
  have : IsManifold (𝓡 2) 1 S := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace oS
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
  exact ⟨_, z, fun y => PathConnectedSpace.somePath x y, hz, by
    rw [sub_self]; exact Submodule.zero_mem _⟩

variable {c : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ}

/-- Evaluation of a two-cocycle on a representative of the fundamental class. -/
theorem IsFundamentalGroupCycle.exists_linearCombination_eq
    (hc : IsFundamentalGroupCycle oS x c) : ∃ (z : singularChain S 2) (q : ∀ y, Path x y),
      Manifold.IsFundamentalCycle oS z ∧ ∀ {M : Type} [AddCommGroup M]
        (f : (FundamentalGroup S x)ᵐᵒᵖ → (FundamentalGroup S x)ᵐᵒᵖ → M),
        (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) →
        Finsupp.linearCombination ℤ (fun ab => f ab.1 ab.2) c =
          Finsupp.linearCombination ℤ (fun τ => f (edgePair q τ).1 (edgePair q τ).2) z := by
  obtain ⟨z, q, hz, hcz⟩ := hc
  refine ⟨z, q, hz, fun {M} _ f hf => ?_⟩
  have h := linearCombination_eq_zero_of_mem_boundaries₂ hf hcz
  rw [map_sub, sub_eq_zero, Finsupp.linearCombination_mapDomain] at h
  exact h

include hS in
/-- A representative of the fundamental class is a cycle. -/
theorem IsFundamentalGroupCycle.linearCombination_coboundary
    (hc : IsFundamentalGroupCycle oS x c) {M : Type} [AddCommGroup M]
    (h : (FundamentalGroup S x)ᵐᵒᵖ → M) :
    Finsupp.linearCombination ℤ (fun ab => h ab.1 + h ab.2 - h (ab.1 * ab.2)) c = 0 := by
  have := hS.pathConnectedSpace
  obtain ⟨z, q, hz, hval⟩ := hc.exists_linearCombination_eq oS
  rw [hval (fun a b => h a + h b - h (a * b)) (fun a b d => by simp only [mul_assoc]; abel)]
  have he : (fun τ => h (edgePair q τ).1 + h (edgePair q τ).2 -
      h ((edgePair q τ).1 * (edgePair q τ).2)) =
      singularCoboundary ℤ S M 1 fun σ => h (edgeLoop q σ) := by
    funext τ
    show _ = ∑ i : Fin 3, ((-1) ^ (i : ℕ) : ℤ) •
      h (edgeLoop q ((TopCat.toSSet.obj (TopCat.of S)).δ i τ))
    simp only [edgePair, Fin.sum_univ_three, edgeLoop_triangle]
    simp
    abel
  rw [he]
  refine (linearCombination_singularCoboundary_eq (R := ℤ) 1 _ z).trans ?_
  have : IsManifold (𝓡 2) 1 S := IsManifold.of_le (n := ∞) (by simp)
  rw [hz.boundary_eq_zero, map_zero]

variable [PathConnectedSpace S] [CompactSpace S] [T2Space S]

/-- The cup product of the classes of two homomorphisms, evaluated on a representative of the
fundamental class, is their intersection number. -/
theorem IsFundamentalGroupCycle.linearCombination_mul_eq_selfPairing
    (hc : IsFundamentalGroupCycle oS x c) (h k : Additive (FundamentalGroup S x) →+ ℚ) :
    Finsupp.linearCombination ℤ
        (fun ab => h (Additive.ofMul ab.1.unop) * k (Additive.ofMul ab.2.unop)) c =
      Oriented.selfPairing (isOrientation_isLocalCycleAt_surface oS) (k := 1) rfl
        ((singularCohomologyOneEquivHom ℚ S ℚ x).symm h)
        ((singularCohomologyOneEquivHom ℚ S ℚ x).symm k) := by
  obtain ⟨z, q, hz, hval⟩ := hc.exists_linearCombination_eq oS
  rw [hval (fun a b => h (Additive.ofMul a.unop) * k (Additive.ofMul b.unop))
    (fun a b d => by simp only [unop_mul, ofMul_mul, map_add]; ring)]
  have hcoc : ∀ l : Additive (FundamentalGroup S x) →+ ℚ,
      (fun σ => l (Additive.ofMul (edgeLoop q σ).unop)) ∈ singularCocyclesB ℚ S ℚ 1 := fun l => by
    rw [singularCocycles_one_eq, SingularCochain.mem_oneCocyclesSubmodule,
      SingularCochain.mem_oneCocycles]
    intro τ
    simp only [edgeLoop_triangle, unop_mul, ofMul_mul, map_add]
    abel
  have hclass : ∀ l : Additive (FundamentalGroup S x) →+ ℚ,
      cocycleClass (hcoc l) = (singularCohomologyOneEquivHom ℚ S ℚ x).symm l := fun l => by
    rw [LinearEquiv.eq_symm_apply]
    refine AddMonoidHom.ext fun a => ?_
    obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a.toMul)
    have ha : a = Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) := by
      rw [hp]
      rfl
    rw [ha, cocycleClass, singularCohomologyOneEquivHom_mk]
    exact apply_edgeLoop_ofPath q l p
  have : IsManifold (𝓡 2) 1 S := IsManifold.of_le (n := ∞) (by simp)
  have hzO : IsOrientedFundamentalChain
      (fun (z : singularChain S 2) y => Manifold.IsLocalCycleAt oS z y) (Set.univ : Set S) z :=
    ⟨by rw [hz.boundary_eq_zero]; exact Submodule.zero_mem _, fun y _ =>
      hz.2.2 y BoundarylessManifold.isInteriorPoint⟩
  have hv : IsVanishingOn (fun σ => k (Additive.ofMul (edgeLoop q σ).unop))
      (Set.univ : Set S)ᶜ := by
    rw [Set.compl_univ]
    exact fun σ hσ => (hσ (stdSimplex.vertex 0)).elim
  rw [← hclass h, ← hclass k, Oriented.selfPairing_mk_eq _ _ (hcoc h) (hcoc k) isCompact_univ hv
    hzO]
  refine LinearMap.congr_fun (congrArg (Finsupp.linearCombination ℤ) (funext fun τ => ?_)) z
  have hf : frontFace 1 2 = SimplexCategory.δ (n := 1) 2 := simplexHom_ext_val _ _ fun i => by
    rw [frontFace_val, simplexδ_val_of_lt _ _ (by have := i.isLt; simp; omega)]
    have := i.isLt
    omega
  have hb : backFace 1 2 = SimplexCategory.δ (n := 1) 0 := simplexHom_ext_val _ _ fun i => by
    rw [backFace_val, simplexδ_val_of_le _ _ (by simp)]
    have := i.isLt
    omega
  rw [cochainCupAux_apply, hf, hb, LinearMap.mul_apply']
  rfl

/-- A non-zero homomorphism has a partner with non-zero intersection number. -/
theorem IsFundamentalGroupCycle.exists_linearCombination_mul_ne_zero
    (hc : IsFundamentalGroupCycle oS x c) {h : Additive (FundamentalGroup S x) →+ ℚ}
    (hh : h ≠ 0) : ∃ k : Additive (FundamentalGroup S x) →+ ℚ, Finsupp.linearCombination ℤ
      (fun ab => h (Additive.ofMul ab.1.unop) * k (Additive.ofMul ab.2.unop)) c ≠ 0 := by
  by_contra! hcon
  refine hh ((singularCohomologyOneEquivHom ℚ S ℚ x).symm.map_eq_zero_iff.1
    (Oriented.eq_zero_of_selfPairing (isOrientation_isLocalCycleAt_surface oS) two_ne_zero rfl
      fun y => ?_))
  rw [← (singularCohomologyOneEquivHom ℚ S ℚ x).symm_apply_apply y,
    ← hc.linearCombination_mul_eq_selfPairing oS, hcon]

/-- A rational combination read in a field of characteristic zero. -/
theorem linearCombination_ratCast {K : Type*} [Field K] [CharZero K] {α : Type*} (φ : α → ℚ)
    (z : α →₀ ℤ) :
    Finsupp.linearCombination ℤ (fun a => (φ a : K)) z = (Finsupp.linearCombination ℤ φ z : K) := by
  simp [Finsupp.linearCombination_apply, Finsupp.sum]

end Surface

section Comparison

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (oS : Manifold.Orientation (𝓡 2) S) {g : ℕ} {x : S}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] in
/-- A closed surface of positive genus has a non-zero homomorphism of its group to `ℚ`. -/
theorem exists_addMonoidHom_ne_zero (hg : 1 ≤ g)
    (e : (FundamentalGroup S x)ᵐᵒᵖ ≃* SurfaceGroup g) :
    ∃ h : Additive (FundamentalGroup S x) →+ ℚ, h ≠ 0 := by
  let v : Fin g ⊕ Fin g → Multiplicative ℚ := fun _ => Multiplicative.ofAdd 1
  have hrel : ∀ r ∈ ({SurfaceGroup.relator g} : Set (FreeGroup (Fin g ⊕ Fin g))),
      FreeGroup.lift v r = 1 := by
    rintro r rfl
    simp [SurfaceGroup.relator, map_list_prod, List.map_ofFn, Function.comp_def,
      commutatorElement_def]
  let φ : (FundamentalGroup S x)ᵐᵒᵖ →* Multiplicative ℚ :=
    (PresentedGroup.toGroup hrel).comp e.toMonoidHom
  let h : Additive (FundamentalGroup S x) →+ ℚ := AddMonoidHom.mk'
    (fun a => Multiplicative.toAdd (φ (op a.toMul))) fun a b => by
      show Multiplicative.toAdd (φ (op (a.toMul * b.toMul))) = _
      rw [op_mul, map_mul, toAdd_mul, add_comm]
  refine ⟨h, fun h0 => ?_⟩
  have h1 := DFunLike.congr_fun h0
    (Additive.ofMul (e.symm (PresentedGroup.of (Sum.inl ⟨0, hg⟩))).unop)
  simp [h, φ, v] at h1

/-- **Evaluation on the fundamental class is a fixed non-zero multiple of evaluation on the
chain of the relator.** -/
theorem exists_forall_linearCombination_eq_handleSum (K : Type) [Field K] [CharZero K]
    (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g)
    (e : (FundamentalGroup S x)ᵐᵒᵖ ≃* SurfaceGroup g) :
    ∃ r : K, r ≠ 0 ∧ ∀ c, IsFundamentalGroupCycle oS x c →
      ∀ f : (FundamentalGroup S x)ᵐᵒᵖ → (FundamentalGroup S x)ᵐᵒᵖ → K,
        (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
        Finsupp.linearCombination ℤ (fun ab => f ab.1 ab.2) c =
          r * handleSum (surfaceA g) (surfaceB g) fun a b => f (e.symm a) (e.symm b) := by
  have := hS.compactSpace
  have := hS.t2Space
  have := hS.pathConnectedSpace
  obtain ⟨c₀, hc₀⟩ := exists_isFundamentalGroupCycle oS (x := x) hS
  obtain ⟨h, hh⟩ := exists_addMonoidHom_ne_zero hg e
  obtain ⟨k, hk⟩ := hc₀.exists_linearCombination_mul_ne_zero oS hh
  let f₀ : (FundamentalGroup S x)ᵐᵒᵖ → (FundamentalGroup S x)ᵐᵒᵖ → K := fun a b =>
    ((h (Additive.ofMul a.unop) * k (Additive.ofMul b.unop) : ℚ) : K)
  have hf₀ : ∀ a b d, f₀ b d + f₀ a (b * d) = f₀ (a * b) d + f₀ a b := fun a b d => by
    simp only [f₀, unop_mul, ofMul_mul, map_add, Rat.cast_mul, Rat.cast_add]
    ring
  have hf₀1 : f₀ 1 1 = 0 := by
    simp only [f₀, unop_one, ofMul_one, map_zero, mul_zero, Rat.cast_zero]
  set Q : K := Finsupp.linearCombination ℤ (fun ab => f₀ ab.1 ab.2) c₀ with hQ
  have hQ0 : Q ≠ 0 := by
    rw [hQ, linearCombination_ratCast]
    exact_mod_cast hk
  have hQc : ∀ c, IsFundamentalGroupCycle oS x c →
      Finsupp.linearCombination ℤ (fun ab => f₀ ab.1 ab.2) c = Q := fun c hc => by
    rw [hQ, linearCombination_ratCast, linearCombination_ratCast,
      hc.linearCombination_mul_eq_selfPairing oS, hc₀.linearCombination_mul_eq_selfPairing oS]
  -- a cocycle that vanishes on the relator vanishes on the fundamental class
  let hs : ((FundamentalGroup S x)ᵐᵒᵖ → (FundamentalGroup S x)ᵐᵒᵖ → K) → K := fun f =>
    handleSum (surfaceA g) (surfaceB g) fun a b => f (e.symm a) (e.symm b)
  have hvan : ∀ c, IsFundamentalGroupCycle oS x c → ∀ f,
      (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 → hs f = 0 →
      Finsupp.linearCombination ℤ (fun ab => f ab.1 ab.2) c = 0 := fun c hc f hf h1 h0 => by
    obtain ⟨p, -, hp⟩ := exists_primitive_of_handleSum_eq_zero
      (f := fun a b => f (e.symm a) (e.symm b))
      (fun a b d => by simp only [map_mul]; exact hf _ _ _) (by simpa using h1) h0
    have hfe : (fun ab : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ => f ab.1 ab.2) =
        fun ab => p (e ab.1) + p (e ab.2) - p (e (ab.1 * ab.2)) := funext fun ab => by
      simpa using hp (e ab.1) (e ab.2)
    rw [hfe]
    exact hc.linearCombination_coboundary oS hS fun a => p (e a)
  have hs0 : hs f₀ ≠ 0 := fun h0 => hQ0 (hvan c₀ hc₀ f₀ hf₀ hf₀1 h0)
  refine ⟨Q / hs f₀, div_ne_zero hQ0 hs0, fun c hc f hf h1 => ?_⟩
  let t : K := hs f / hs f₀
  have hlin : hs (fun a b => f a b - t * f₀ a b) = hs f - t * hs f₀ := by
    simp only [hs, handleSum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h0 := hvan c hc (fun a b => f a b - t * f₀ a b)
    (fun a b d => by linear_combination hf a b d - t * hf₀ a b d)
    (by rw [h1, hf₀1, mul_zero, sub_zero])
    (by rw [hlin]; field_simp [t]; simp [t, div_mul_cancel₀ _ hs0])
  have hsplit : Finsupp.linearCombination ℤ (fun ab => f ab.1 ab.2 - t * f₀ ab.1 ab.2) c =
      Finsupp.linearCombination ℤ (fun ab => f ab.1 ab.2) c -
        t * Finsupp.linearCombination ℤ (fun ab => f₀ ab.1 ab.2) c := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, zsmul_eq_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit, hQc c hc, sub_eq_zero] at h0
  rw [h0]
  show t * Q = Q / hs f₀ * hs f
  simp only [t]
  ring

end Comparison

end Goldman
