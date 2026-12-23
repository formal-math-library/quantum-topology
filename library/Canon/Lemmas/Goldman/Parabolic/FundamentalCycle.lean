/-
The chain of the relation and the fundamental class of a closed surface.
-/
import Canon.Lemmas.Goldman.Parabolic.RelatorChain
import Canon.Lemmas.Goldman.Symplectic.FundamentalChain
import Canon.Lemmas.Manifold.FundamentalClassGenerator

/-!
# Fundamental cycles in the bar complex

Two representatives of the fundamental class of a closed oriented manifold give the same value to
every two-cocycle of the fundamental group. On a closed surface the chain of the relation lifts to
a singular cycle, which is `± 1` times a fundamental cycle; reading the relation backwards changes
the sign.

## Main results

* `Goldman.IsFundamentalGroupCycle.linearCombination_congr`: independence of the representative.
* `Surface.IsPresentedBySurfaceRelation.isFundamentalGroupCycle_relatorChain_or_rev`: the sign for
  closed surfaces.
-/

open CategoryTheory Simplicial AlgebraicTopology MulOpposite
open scoped Manifold ContDiff

attribute [-simp] FundamentalGroup.Concat.one_eq_mk_refl

noncomputable section

namespace Goldman

section Lifts

variable {Γ : Type*} [Group Γ] {M : Type*} [AddCommGroup M] {f : Γ → Γ → M}

/-- The effect on a two-cocycle of moving the end points of both edges. -/
theorem cocycle_conj (hf : ∀ x y z, f y z + f x (y * z) = f (x * y) z + f x y) (h1 : f 1 1 = 0)
    (u v w a b : Γ) :
    f (u * a * v⁻¹) (v * b * w⁻¹) = f a b +
      (f u (a * b) + f (u * (a * b)) w⁻¹ - f w w⁻¹) -
      (f u a + f (u * a) v⁻¹ - f v v⁻¹) - (f v b + f (v * b) w⁻¹ - f w w⁻¹) := by
  have hl : ∀ p x q : Γ, cocycleLift f (f p x + f (p * x) q⁻¹ - f q q⁻¹) (p * x * q⁻¹) =
      cocycleLift f 0 p * cocycleLift f 0 x * (cocycleLift f 0 q)⁻¹ := fun p x q => by
    rw [cocycleLift_inv hf h1, cocycleLift_mul hf, cocycleLift_mul hf]
    congr 1
    abel
  have h : cocycleLift f (f u a + f (u * a) v⁻¹ - f v v⁻¹) (u * a * v⁻¹) *
      cocycleLift f (f v b + f (v * b) w⁻¹ - f w w⁻¹) (v * b * w⁻¹) =
      cocycleLift f 0 u * (cocycleLift f 0 a * cocycleLift f 0 b) * (cocycleLift f 0 w)⁻¹ := by
    rw [hl, hl]
    group
  rw [cocycleLift_mul hf, cocycleLift_mul hf, cocycleLift_inv hf h1, cocycleLift_mul hf,
    cocycleLift_mul hf] at h
  have hval : ∀ (v : M) x, (cocycleLift f v x ((0 : M), (1 : Γ))).1 = v := fun v x => by
    show v + 0 + f x 1 = v
    rw [cocycle_one_right hf h1, add_zero, add_zero]
  have h' := congrArg (fun e : Equiv.Perm (M × Γ) => (e ((0 : M), (1 : Γ))).1) h
  simp only [hval] at h'
  rw [← sub_eq_zero] at h' ⊢
  rw [← h']
  abel

end Lifts

section Chains

variable {S : Type} [TopologicalSpace S] {x : S} (q : ∀ y, Path x y)

/-- The boundary of a pair in the bar complex. -/
theorem mem_boundaries₂_triple {Γ : Type} [Group Γ] (a b c : Γ) :
    (Finsupp.single (b, c) 1 - Finsupp.single (a * b, c) 1 + Finsupp.single (a, b * c) 1 -
        Finsupp.single (a, b) 1 : Γ × Γ →₀ ℤ) ∈
      groupHomology.boundaries₂ (Rep.trivial ℤ Γ ℤ) :=
  ⟨Finsupp.single (a, b, c) 1, (groupHomology.d₃₂_single (A := Rep.trivial ℤ Γ ℤ) (a, b, c) 1).trans
    (by simp)⟩

variable [PathConnectedSpace S]

/-- The loops of the edges of a singular triangle give a chain with boundary the loops of its
boundary. -/
theorem linearCombination_boundary_edgePair (z : singularChain S 2) :
    Finsupp.linearCombination ℤ (fun ab : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ =>
        Finsupp.single ab.2 (1 : ℤ) - Finsupp.single (ab.1 * ab.2) 1 + Finsupp.single ab.1 1)
        (Finsupp.mapDomain (edgePair q) z) =
      Finsupp.mapDomain (edgeLoop q) (singularChainBoundary S 2 z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z z' hz hz' => rw [Finsupp.mapDomain_add, map_add, map_add, Finsupp.mapDomain_add, hz, hz']
  | single τ n =>
    rw [singularChainBoundary_single_succ, Finsupp.mapDomain_single,
      Finsupp.linearCombination_single, Fin.sum_univ_three]
    simp only [edgePair, ← edgeLoop_triangle, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single, Finsupp.smul_single, smul_add, smul_sub]
    simp [sub_eq_add_neg]

/-- The loops of the edges carry boundaries to boundaries. -/
theorem mapDomain_edgePair_boundary_mem (w : singularChain S 3) :
    (Finsupp.mapDomain (edgePair q) (singularChainBoundary S 3 w) :
        (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ) ∈
      groupHomology.boundaries₂ (Rep.trivial ℤ (FundamentalGroup S x)ᵐᵒᵖ ℤ) := by
  induction w using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, Finsupp.mapDomain_zero]
    exact Submodule.zero_mem _
  | add w w' hw hw' =>
    rw [map_add, Finsupp.mapDomain_add]
    exact Submodule.add_mem _ hw hw'
  | single σ n =>
    let X := TopCat.toSSet.obj (TopCat.of S)
    have h00 : X.δ (n := 1) 0 (X.δ (n := 2) 1 σ) = X.δ (n := 1) 0 (X.δ (n := 2) 0 σ) :=
      X.δ_comp_δ_apply (n := 1) (i := 0) (j := 0) le_rfl σ
    have h03 : X.δ (n := 1) 0 (X.δ (n := 2) 3 σ) = X.δ (n := 1) 2 (X.δ (n := 2) 0 σ) :=
      X.δ_comp_δ_apply (n := 1) (i := 0) (j := 2) (by decide) σ
    have h22 : X.δ (n := 1) 2 (X.δ (n := 2) 3 σ) = X.δ (n := 1) 2 (X.δ (n := 2) 2 σ) :=
      X.δ_comp_δ_apply (n := 1) (i := 2) (j := 2) le_rfl σ
    have h13 : X.δ (n := 1) 1 (X.δ (n := 2) 3 σ) = X.δ (n := 1) 2 (X.δ (n := 2) 1 σ) :=
      X.δ_comp_δ_apply (n := 1) (i := 1) (j := 2) (by decide) σ
    have h02 : X.δ (n := 1) 0 (X.δ (n := 2) 2 σ) = X.δ (n := 1) 1 (X.δ (n := 2) 0 σ) :=
      X.δ_comp_δ_apply (n := 1) (i := 0) (j := 1) (by decide) σ
    let a := edgeLoop q (X.δ (n := 1) 2 (X.δ (n := 2) 3 σ))
    let b := edgeLoop q (X.δ (n := 1) 0 (X.δ (n := 2) 3 σ))
    let c := edgeLoop q (X.δ (n := 1) 0 (X.δ (n := 2) 0 σ))
    have p0 : edgePair q (X.δ (n := 2) 0 σ) = (b, c) :=
      Prod.ext (congrArg (edgeLoop q) h03.symm) rfl
    have p1 : edgePair q (X.δ (n := 2) 1 σ) = (a * b, c) :=
      Prod.ext ((congrArg (edgeLoop q) h13.symm).trans (edgeLoop_triangle q _))
        (congrArg (edgeLoop q) h00)
    have p2 : edgePair q (X.δ (n := 2) 2 σ) = (a, b * c) :=
      Prod.ext (congrArg (edgeLoop q) h22.symm)
        (((congrArg (edgeLoop q) h02).trans (edgeLoop_triangle q _)).trans
          (congrArg (· * c) (congrArg (edgeLoop q) h03.symm)))
    have p3 : edgePair q (X.δ (n := 2) 3 σ) = (a, b) := rfl
    have h := Submodule.smul_mem _ n (mem_boundaries₂_triple a b c)
    convert h using 1
    rw [singularChainBoundary_single_succ, Fin.sum_univ_four]
    simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.mapDomain_single]
    rw [show edgePair q ((TopCat.toSSet.obj (TopCat.of S)).δ 0 σ) = _ from p0,
      show edgePair q ((TopCat.toSSet.obj (TopCat.of S)).δ 1 σ) = _ from p1,
      show edgePair q ((TopCat.toSSet.obj (TopCat.of S)).δ 2 σ) = _ from p2,
      show edgePair q ((TopCat.toSSet.obj (TopCat.of S)).δ 3 σ) = _ from p3]
    simp [smul_add, smul_sub]
    abel

/-- A two-cocycle cannot tell apart the images of a cycle under two choices of paths. -/
theorem linearCombination_edgePair_congr (q' : ∀ y, Path x y) {M : Type} [AddCommGroup M]
    {f : (FundamentalGroup S x)ᵐᵒᵖ → (FundamentalGroup S x)ᵐᵒᵖ → M}
    (hf : ∀ a b c, f b c + f a (b * c) = f (a * b) c + f a b) (h1 : f 1 1 = 0)
    {z : singularChain S 2} (hz : singularChainBoundary S 2 z = 0) :
    Finsupp.linearCombination ℤ (fun ab => f ab.1 ab.2) (Finsupp.mapDomain (edgePair q') z) =
      Finsupp.linearCombination ℤ (fun ab => f ab.1 ab.2) (Finsupp.mapDomain (edgePair q) z) := by
  let X := TopCat.toSSet.obj (TopCat.of S)
  let w : S → (FundamentalGroup S x)ᵐᵒᵖ := fun y =>
    (op (pathCorrection q' y))⁻¹ * op (pathCorrection q y)
  let v₀ : X _⦋1⦌ → S := fun e => TopCat.toSSetObj₀Equiv (X.δ 1 e)
  let v₁ : X _⦋1⦌ → S := fun e => TopCat.toSSetObj₀Equiv (X.δ 0 e)
  have he : ∀ e, edgeLoop q' e = w (v₀ e) * edgeLoop q e * (w (v₁ e))⁻¹ := fun e => by
    show op (closedUp q' _) = w (v₀ e) * op (closedUp q _) * (w (v₁ e))⁻¹
    rw [closedUp_eq q', closedUp_eq q]
    simp only [w, v₀, v₁, MulOpposite.op_mul, MulOpposite.op_inv, X]
    group
  let σ : X _⦋1⦌ → M := fun e => f (w (v₀ e)) (edgeLoop q e) +
    f (w (v₀ e) * edgeLoop q e) (w (v₁ e))⁻¹ - f (w (v₁ e)) (w (v₁ e))⁻¹
  have hτ : ∀ τ : X _⦋2⦌, f (edgePair q' τ).1 (edgePair q' τ).2 =
      f (edgePair q τ).1 (edgePair q τ).2 -
        (σ (X.δ 0 τ) - σ (X.δ 1 τ) + σ (X.δ 2 τ)) := fun τ => by
    have e0 : v₁ (X.δ 1 τ) = v₁ (X.δ 0 τ) :=
      congrArg TopCat.toSSetObj₀Equiv (X.δ_comp_δ_apply (n := 0) (i := 0) (j := 0) le_rfl τ)
    have e1 : v₀ (X.δ 1 τ) = v₀ (X.δ 2 τ) :=
      congrArg TopCat.toSSetObj₀Equiv
        (X.δ_comp_δ_apply (n := 0) (i := 1) (j := 1) le_rfl τ).symm
    have e2 : v₁ (X.δ 2 τ) = v₀ (X.δ 0 τ) :=
      congrArg TopCat.toSSetObj₀Equiv (X.δ_comp_δ_apply (n := 0) (i := 0) (j := 1) (by decide) τ)
    show f (edgeLoop q' (X.δ 2 τ)) (edgeLoop q' (X.δ 0 τ)) = _
    rw [he, he, e2, cocycle_conj hf h1]
    simp only [σ, edgePair, edgeLoop_triangle q τ, e0, e1, e2, X]
    abel
  have key : ∀ c : singularChain S 2,
      Finsupp.linearCombination ℤ (fun ab => f ab.1 ab.2) (Finsupp.mapDomain (edgePair q') c) =
        Finsupp.linearCombination ℤ (fun ab => f ab.1 ab.2) (Finsupp.mapDomain (edgePair q) c) -
          Finsupp.linearCombination ℤ σ (singularChainBoundary S 2 c) := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c c' hc hc' =>
      simp only [Finsupp.mapDomain_add, map_add, hc, hc']
      abel
    | single τ n =>
      rw [singularChainBoundary_single_succ, Fin.sum_univ_three, Finsupp.mapDomain_single,
        Finsupp.mapDomain_single, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single, hτ]
      simp only [map_add, map_smul, Finsupp.linearCombination_single]
      simp [smul_add, smul_sub, X]
      abel
  rw [key, hz, map_zero, sub_zero]

end Chains

section Closed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold J 1 S] [T2Space S]
  [CompactSpace S] [BoundarylessManifold J S] {o : Manifold.Orientation J S} {x : S}

/-- **All representatives of the fundamental class give a two-cocycle the same value.** -/
theorem IsFundamentalGroupCycle.linearCombination_congr
    {c c' : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ}
    (hc : IsFundamentalGroupCycle o x c) (hc' : IsFundamentalGroupCycle o x c')
    {M : Type} [AddCommGroup M] {f : (FundamentalGroup S x)ᵐᵒᵖ → (FundamentalGroup S x)ᵐᵒᵖ → M}
    (hf : ∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) (h1 : f 1 1 = 0) :
    Finsupp.linearCombination ℤ (fun ab => f ab.1 ab.2) c =
      Finsupp.linearCombination ℤ (fun ab => f ab.1 ab.2) c' := by
  obtain ⟨z, q, hz, hcz⟩ := hc
  obtain ⟨z', q', hz', hcz'⟩ := hc'
  have : PathConnectedSpace S := ⟨⟨x⟩, fun y y' => ⟨(q y).symm.trans (q y')⟩⟩
  have hval : ∀ {d d' : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ},
      d - d' ∈ groupHomology.boundaries₂ (Rep.trivial ℤ (FundamentalGroup S x)ᵐᵒᵖ ℤ) →
      Finsupp.linearCombination ℤ (fun ab => f ab.1 ab.2) d =
        Finsupp.linearCombination ℤ (fun ab => f ab.1 ab.2) d' := fun hd => by
    have h := linearCombination_eq_zero_of_mem_boundaries₂ hf hd
    rwa [map_sub, sub_eq_zero] at h
  obtain ⟨w, hw⟩ := hz.exists_boundary_eq_sub hz'
  have h : Finsupp.linearCombination ℤ (fun ab => f ab.1 ab.2)
      (Finsupp.mapDomain (edgePair q) z') = Finsupp.linearCombination ℤ (fun ab => f ab.1 ab.2)
        (Finsupp.mapDomain (edgePair q) z) := hval (by
    have h := mapDomain_edgePair_boundary_mem q w
    rwa [hw, Finsupp.mapDomain_sub] at h)
  exact (hval hcz).trans (h.symm.trans
    ((linearCombination_edgePair_congr q q' hf h1 hz'.boundary_eq_zero).symm.trans
      (hval hcz').symm))

end Closed

section Lift

open Hurewicz

variable {S : Type} [TopologicalSpace S] {x : S} (q : ∀ y, Path x y) [PathConnectedSpace S]

omit [PathConnectedSpace S] in
/-- **Chains of the bar complex lift to singular chains**: with the same boundary, read through
chosen loops, and with the same image up to boundaries. -/
theorem exists_singularChain_lift (hq : q x = Path.refl x)
    {c : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ}
    (hc : (groupHomology.d₂₁ (Rep.trivial ℤ (FundamentalGroup S x)ᵐᵒᵖ ℤ)).hom c = 0) :
    ∃ z : singularChain S 2, singularChainBoundary S 2 z = 0 ∧
      (c - Finsupp.mapDomain (edgePair q) z :
          (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ) ∈
        groupHomology.boundaries₂ (Rep.trivial ℤ (FundamentalGroup S x)ᵐᵒᵖ ℤ) := by
  have hp : ∀ a : (FundamentalGroup S x)ᵐᵒᵖ, ∃ p : Path x x, FundamentalGroup.Concat.mk p = a :=
    fun a => by
      obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath a.unop)
      exact ⟨p, by rw [FundamentalGroup.Concat.mk, hp]; rfl⟩
  choose p hp using hp
  have hF : ∀ a b, ((p a).trans (p b)).Homotopic (p (a * b)) := fun a b =>
    Path.Homotopic.Quotient.eq.1 (op_injective (show FundamentalGroup.Concat.mk _ =
      FundamentalGroup.Concat.mk (p (a * b)) by
        rw [← FundamentalGroup.Concat.mk_mul_mk, hp, hp, hp]))
  have hel : ∀ r : Path x x, edgeLoop q (pathSimplex r) = FundamentalGroup.Concat.mk r := fun r => by
    show op (closedUp q (simplexPath (pathSimplex r))) = _
    rw [closedUp_congr q _ r fun t => simplexPath_pathSimplex_apply r t, closedUp, hq]
    refine congrArg op (congrArg FundamentalGroup.fromPath ?_)
    simp
  let F := fun a b => (hF a b).some
  let T : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ → singularChain S 2 := fun ab =>
    Finsupp.single (mapSimplex 2 (transTriangle (p ab.1) (p ab.2))) 1 +
      Finsupp.single (mapSimplex 2 (upperTriangle (F ab.1 ab.2))) 1 -
      Finsupp.single (mapSimplex 2 (lowerTriangle (F ab.1 ab.2))) 1
  have hbd : ∀ d, singularChainBoundary S 2 (Finsupp.linearCombination ℤ T d) =
      Finsupp.linearCombination ℤ (fun a => Finsupp.single (pathSimplex (p a)) (1 : ℤ))
        (Finsupp.linearCombination ℤ (fun ab : (FundamentalGroup S x)ᵐᵒᵖ ×
          (FundamentalGroup S x)ᵐᵒᵖ => Finsupp.single ab.2 (1 : ℤ) -
            Finsupp.single (ab.1 * ab.2) 1 + Finsupp.single ab.1 1) d) := by
    intro d
    induction d using Finsupp.induction_linear with
    | zero => simp
    | add d d' hd hd' => simp only [map_add, hd, hd']
    | single t n =>
      rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, map_smul]
      simp only [T, map_add, map_sub]
      rw [singularChainBoundary_single_succ, singularChainBoundary_single_succ,
        singularChainBoundary_single_succ, Fin.sum_univ_three, Fin.sum_univ_three,
        Fin.sum_univ_three]
      simp only [Finsupp.linearCombination_single, map_smul, map_add, map_sub, δ_zero_transTriangle,
        δ_one_transTriangle, δ_two_transTriangle, δ_zero_upperTriangle, δ_one_upperTriangle,
        δ_two_upperTriangle, δ_zero_lowerTriangle, δ_one_lowerTriangle, δ_two_lowerTriangle]
      simp [smul_add, smul_sub]
      abel
  have hsq : ∀ g : (FundamentalGroup S x)ᵐᵒᵖ,
      (Finsupp.single (g, 1) 1 - Finsupp.single (1, g) 1 :
          (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ) ∈
        groupHomology.boundaries₂ (Rep.trivial ℤ (FundamentalGroup S x)ᵐᵒᵖ ℤ) := fun g => by
    have h₁ := mem_boundaries₂_triple g 1 1
    have h₂ := mem_boundaries₂_triple 1 1 g
    simp only [mul_one, one_mul] at h₁ h₂
    convert Submodule.neg_mem _ (Submodule.add_mem _ h₁ h₂) using 1
    simp
  have himg : ∀ d, (Finsupp.mapDomain (edgePair q) (Finsupp.linearCombination ℤ T d) - d :
        (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ) ∈
      groupHomology.boundaries₂ (Rep.trivial ℤ (FundamentalGroup S x)ᵐᵒᵖ ℤ) := by
    intro d
    induction d using Finsupp.induction_linear with
    | zero =>
      rw [map_zero, Finsupp.mapDomain_zero, sub_zero]
      exact Submodule.zero_mem _
    | add d d' hd hd' =>
      rw [map_add, Finsupp.mapDomain_add, add_sub_add_comm]
      exact Submodule.add_mem _ hd hd'
    | single t n =>
      have h := Submodule.smul_mem _ n (hsq (t.1 * t.2))
      convert h using 1
      rw [Finsupp.linearCombination_single, Finsupp.mapDomain_smul, Finsupp.mapDomain_sub,
        Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
        Finsupp.mapDomain_single]
      simp only [edgePair, δ_zero_transTriangle, δ_two_transTriangle, δ_zero_upperTriangle,
        δ_two_upperTriangle, δ_zero_lowerTriangle, δ_two_lowerTriangle, hel, hp,
        ← FundamentalGroup.Concat.one_eq_mk_refl, ← FundamentalGroup.Concat.mk_mul_mk]
      simp [smul_add, smul_sub]
      abel
  refine ⟨Finsupp.linearCombination ℤ T c, ?_, ?_⟩
  · rw [hbd, ← d₂₁_trivial_apply]
    exact (congrArg _ hc).trans (map_zero _)
  · rw [← neg_sub]
    exact Submodule.neg_mem _ (himg c)

end Lift

end Goldman

namespace Surface.IsPresentedBySurfaceRelation

open Goldman

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold J 1 S] [T2Space S]
  [CompactSpace S] [BoundarylessManifold J S] [PathConnectedSpace S]

/-- **The sign for closed surfaces**: the chain of a relation that presents the group, or the chain
of the same relation read backwards, represents the fundamental class. -/
theorem isFundamentalGroupCycle_relatorChain_or_rev (o : Manifold.Orientation J S)
    (hE : Module.finrank ℝ E = 2) {x : S} {g : ℕ}
    {a b : Fin g → (FundamentalGroup S x)ᵐᵒᵖ} {c : Fin 0 → (FundamentalGroup S x)ᵐᵒᵖ}
    (h : IsPresentedBySurfaceRelation a b c) :
    IsFundamentalGroupCycle o x (relatorChain a b c) ∨
      IsFundamentalGroupCycle o x (relatorChain (fun i => b i.rev) (fun i => a i.rev) c) := by
  classical
  obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace o hE
  obtain ⟨q, hq⟩ : ∃ q : ∀ y, Path x y, q x = Path.refl x :=
    ⟨fun y => if hy : y = x then (Path.refl x).cast rfl hy else PathConnectedSpace.somePath x y,
      (dif_pos rfl).trans rfl⟩
  let E₂ : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ :=
    Finsupp.mapDomain (edgePair q) z
  -- every chain of a relation is a multiple of the image of the fundamental cycle
  have hm : ∀ {a b : Fin g → (FundamentalGroup S x)ᵐᵒᵖ}, IsPresentedBySurfaceRelation a b c →
      ∃ m : ℤ, (relatorChain a b c - m • E₂ :
          (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ) ∈
        groupHomology.boundaries₂ (Rep.trivial ℤ (FundamentalGroup S x)ᵐᵒᵖ ℤ) := by
    intro a b h
    obtain ⟨z', hz', hmem⟩ := exists_singularChain_lift q hq
      ((d₂₁_relatorChain h.relation).trans (Finset.sum_of_isEmpty _))
    obtain ⟨m, w, hw⟩ := hz.exists_boundary_eq_sub_zsmul hz'
    refine ⟨m, ?_⟩
    have h2 := mapDomain_edgePair_boundary_mem q w
    rw [hw, Finsupp.mapDomain_sub, Finsupp.mapDomain_smul] at h2
    have h3 := Submodule.add_mem _ hmem h2
    rw [sub_add_sub_cancel] at h3
    exact h3
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · have : Subsingleton (FundamentalGroup S x)ᵐᵒᵖ := ⟨fun u v => by
      obtain ⟨u, rfl⟩ := h.1 u
      obtain ⟨v, rfl⟩ := h.1 v
      rw [Subsingleton.elim u v]⟩
    refine Or.inl ⟨z, q, hz, ?_⟩
    have h0 : relatorChain a b c = 0 := by
      rw [relatorChain_eq, show QuasiHamiltonian.handleLetters a b ++ List.ofFn c = [] by
        simp [QuasiHamiltonian.handleLetters]]
      simp [fanChain]
    have hE₂ : E₂ = 0 := by
      have h1 := linearCombination_boundary_edgePair q z
      rw [hz.boundary_eq_zero, Finsupp.mapDomain_zero] at h1
      have hs : E₂ = Finsupp.single (1, 1) (E₂ (1, 1)) := by
        ext t
        rw [Subsingleton.elim t (1, 1), Finsupp.single_eq_same]
      rw [show Finsupp.mapDomain (edgePair q) z = E₂ from rfl, hs,
        Finsupp.linearCombination_single] at h1
      simp at h1
      rw [hs, h1, Finsupp.single_zero]
    show relatorChain a b c - E₂ ∈ _
    rw [h0, hE₂, sub_zero]
    exact Submodule.zero_mem _
  · let i₀ : Fin g := ⟨0, hg⟩
    obtain ⟨A, hAa, hAb⟩ := h.exists_monoidHom
      (fun i => Multiplicative.ofAdd (if i = i₀ then (1 : ℤ) else 0)) fun _ => 1
    obtain ⟨B, hBa, hBb⟩ := h.exists_monoidHom (fun _ => (1 : Multiplicative ℤ))
      fun i => Multiplicative.ofAdd (if i = i₀ then (1 : ℤ) else 0)
    let f : (FundamentalGroup S x)ᵐᵒᵖ → (FundamentalGroup S x)ᵐᵒᵖ → ℤ := fun u v =>
      Multiplicative.toAdd (A u) * Multiplicative.toAdd (B v)
    have hf : ∀ u v w, f v w + f u (v * w) = f (u * v) w + f u v := fun u v w => by
      simp only [f, map_mul, toAdd_mul]
      ring
    have hval : ∀ {a b : Fin g → (FundamentalGroup S x)ᵐᵒᵖ} {m : ℤ},
        (relatorChain a b c - m • E₂ :
          (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ) ∈
          groupHomology.boundaries₂ (Rep.trivial ℤ (FundamentalGroup S x)ᵐᵒᵖ ℤ) →
        ∑ i, (Multiplicative.toAdd (A (a i)) * Multiplicative.toAdd (B (b i)) -
          Multiplicative.toAdd (A (b i)) * Multiplicative.toAdd (B (a i))) =
        m * Finsupp.linearCombination ℤ (fun uv => f uv.1 uv.2) E₂ := fun hd => by
      have h' := linearCombination_eq_zero_of_mem_boundaries₂ hf hd
      rw [map_sub, map_smul, sub_eq_zero, smul_eq_mul] at h'
      rw [← h']
      exact (linearCombination_mul_relatorChain A B _ _ c).symm
    obtain ⟨m, hma⟩ := hm h
    obtain ⟨m', hmb⟩ := hm h.rev
    have e := hval hma
    have e' := hval hmb
    simp only [hAa, hAb, hBa, hBb, toAdd_ofAdd, toAdd_one, mul_zero, sub_zero, zero_sub,
      mul_ite, mul_one] at e e'
    rw [Finset.sum_eq_single i₀ (by intros; simp [*]) (by simp), if_pos rfl, if_pos rfl] at e
    rw [Finset.sum_eq_single i₀.rev (by
      intro i _ hi
      rw [if_neg fun h' => hi (by rw [← h', Fin.rev_rev]), neg_zero]) (by simp),
      Fin.rev_rev, if_pos rfl, if_pos rfl] at e'
    rcases Int.eq_one_or_neg_one_of_mul_eq_one e.symm with rfl | rfl
    · rw [one_smul] at hma
      exact Or.inl ⟨z, q, hz, hma⟩
    · obtain rfl : m' = 1 := by nlinarith [e, e']
      rw [one_smul] at hmb
      exact Or.inr ⟨z, q, hz, hmb⟩

/-- One of a presentation by the relation and the same read backwards has the fundamental class as
the chain of its relation. -/
theorem exists_isFundamentalGroupCycle_relatorChain (o : Manifold.Orientation J S)
    (hE : Module.finrank ℝ E = 2) {x : S} {g : ℕ}
    {a b : Fin g → (FundamentalGroup S x)ᵐᵒᵖ} {c : Fin 0 → (FundamentalGroup S x)ᵐᵒᵖ}
    (h : IsPresentedBySurfaceRelation a b c) :
    ∃ a' b' : Fin g → (FundamentalGroup S x)ᵐᵒᵖ, IsPresentedBySurfaceRelation a' b' c ∧
      IsFundamentalGroupCycle o x (relatorChain a' b' c) :=
  (h.isFundamentalGroupCycle_relatorChain_or_rev o hE).elim (fun h' => ⟨a, b, h, h'⟩)
    fun h' => ⟨_, _, h.rev, h'⟩

end Surface.IsPresentedBySurfaceRelation
