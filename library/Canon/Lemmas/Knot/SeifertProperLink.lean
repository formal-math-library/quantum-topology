/-
The quadratic form of a Seifert matrix of a link is proper exactly when the link is proper.
-/
import Canon.Knot.Arf
import Canon.Lemmas.Alexander.BoundaryRelation
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.SeifertLinkDuality
import Canon.Lemmas.QuadraticForm.ArfSignedCount
import Canon.Lemmas.QuadraticForm.SymmetricBorder
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

/-!
# Proper links and the form of a Seifert matrix

An oriented link is *proper* when every component has an even sum of linking numbers with the
other components.  A Seifert matrix `S` of a link has the quadratic form `x ↦ xᵀ S x` modulo
`2`, which is *proper* when it vanishes on the radical of its polar form; the Arf invariant
`Knot.IsArfInvariant.seifertMatrixArf S` is `⊤` exactly when the form is not proper.  This file
proves that the form of a Seifert matrix of a link is proper if and only if the link is proper.

Let `F` be an oriented Seifert surface of a link `L` with `q + 1` components.  Its first
homology has a basis made of curves `α k`, `β k` crossing in pairs and of `q` of the boundary
curves.  In this basis the matrix `M` of the Seifert form has `M - Mᵀ` unimodular on the curves
`α k`, `β k`, and every entry with a boundary curve equals the transposed entry, so modulo `2`
the radical of the polar form is spanned by the boundary classes, and the form is additive on
it.  The value of the form on a boundary class is the linking number of the component with its
push-off.  The last boundary class is a combination of the others with odd coefficients, and
the linking number with a push-off is additive in the class that is pushed off; so the linking
number of a component with its own push-off is, modulo `2`, the sum of its linking numbers
with the other components.

## Main results

* `Knot.eventually_curveLinkingNumber_pushOff_eq_of_disjoint`: pushing a curve of a surface off
  the surface does not change its linking number with a disjoint curve of the surface.
* `Knot.IsSeifertMatrix.IsOrientedSurface.exists_basis_matrix_symm_border`: the basis and the
  matrix described above.
* `Knot.Link.even_sum_sum_linkingNumber`: the linking numbers of all ordered pairs of components
  have an even sum.
* `Knot.IsSeifertMatrix.signedCount_eq_zero_iff_exists_odd_linkingNumber`,
  `Knot.IsSeifertMatrix.seifertMatrixArf_eq_top_iff_exists_odd_linkingNumber`: the form of a
  Seifert matrix of a link is not proper, and its Arf invariant is `⊤`, exactly when some
  component of the link has an odd sum of linking numbers with the other components.
-/

open scoped Manifold ContDiff Topology LaurentPolynomial Matrix
open LaurentPolynomial Metric Set Multiplicative

noncomputable section

namespace Knot

variable {F C : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **Pushing a curve off a surface does not change its linking number with a disjoint curve
of the surface.**  Let `F` be a compact smooth surface in `ℝ³` with boundary curve `C` and a
smooth field `ν` of unit normal vectors, and let `a`, `b` be smooth closed curves of `F` that do
not meet.  Then, for every small enough `ε > 0`, the linking number of `a` with the push-off of
`b` by `ε` along `ν` is the linking number of `a` with `b`: the push-offs of `b` by the amounts
between `0` and `ε` do not meet `a`. -/
theorem eventually_curveLinkingNumber_pushOff_eq_of_disjoint (hF : IsCompact F)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    (hν : ContDiff ℝ ∞ ν) (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    {a b : ℝ → EuclideanSpace ℝ (Fin 3)} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hpa : Function.Periodic a (2 * Real.pi)) (hpb : Function.Periodic b (2 * Real.pi))
    (haF : ∀ t, a t ∈ F) (hbF : ∀ t, b t ∈ F) (hab : ∀ s t, a s ≠ b t) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      curveLinkingNumber a (IsSeifertMatrix.pushOff ν ε b) = curveLinkingNumber a b := by
  obtain ⟨ε₀, hε₀, -, hoff⟩ := exists_pos_forall_ne_add_smul hF hint hedge
    hν.continuous.continuousOn hunit ho
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  have key := linkingIntegral_eq_of_disjoint_on_uIcc (g₁ := fun _ s => a s)
    (g₂ := fun u t => IsSeifertMatrix.pushOff ν u b t)
    ((ha.comp contDiff_snd).of_le ENat.LEInfty.out) (contDiff_pushOff_family hν hb)
    (fun _ s => hpa s) (fun u t => by simp only [IsSeifertMatrix.pushOff, hpb t])
    (u := ε) (u' := 0) (fun v hv s t h => by
      by_cases hv0 : v = 0
      · subst hv0
        refine hab s t ?_
        simpa [IsSeifertMatrix.pushOff] using h
      · have hvε : |v| < ε₀ := by
          rw [Set.mem_uIcc] at hv
          rcases hv with hv | hv
          · exact lt_of_le_of_lt (abs_le.2 ⟨by linarith [hε.1], hv.2.trans (by linarith [hε.1])⟩)
              hε.2
          · exact lt_of_le_of_lt (abs_le.2 ⟨by linarith [hε.1, hv.1], hv.2⟩) hε.2
        exact hoff v hv0 hvε (a s) (haF s) (b t) (hbF t) h)
  have h0 : IsSeifertMatrix.pushOff ν 0 b = b := by
    funext t
    simp [IsSeifertMatrix.pushOff]
  unfold curveLinkingNumber
  rw [key, h0]

end Knot

namespace Knot.IsSeifertMatrix.IsOrientedSurface

variable {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **A basis of the first homology of a Seifert surface with the boundary curves.**  Let `F`
be a compact connected oriented surface in `ℝ³` with oriented boundary the link `L` of `q + 1`
components and positive unit normal field `ν`.  Then the first homology of `F` has a basis made
of the classes of smooth closed curves `c s`, indexed by `(Fin g₀ ⊕ Fin g₀) ⊕ Fin q`, with
matrix `M` of linking numbers `M s s' = lk (c s, c s'⁺)` with the push-offs along `ν`, such that

* every entry of `M` with an index in `Fin q` (a boundary curve) equals the transposed entry;
* `M - Mᵀ`, restricted to the indices in `Fin g₀ ⊕ Fin g₀`, is a matrix `J` of determinant `±1`;
* the diagonal entry of `M` at the index `k` of `Fin q` is, modulo `2`, the sum of the linking
  numbers of the `k`-th component of `L` with the other components. -/
theorem exists_basis_matrix_symm_border {q : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (q + 1)}
    (h : IsSeifertMatrix.IsOrientedSurface L F ν) (x₀ : F) :
    ∃ (g₀ : ℕ) (c : (Fin g₀ ⊕ Fin g₀) ⊕ Fin q → C(Circle, F))
      (b : Module.Basis ((Fin g₀ ⊕ Fin g₀) ⊕ Fin q) ℤ
        (Additive (Abelianization (FundamentalGroup F x₀))))
      (M : Matrix ((Fin g₀ ⊕ Fin g₀) ⊕ Fin q) ((Fin g₀ ⊕ Fin g₀) ⊕ Fin q) ℤ)
      (J : Matrix (Fin g₀ ⊕ Fin g₀) (Fin g₀ ⊕ Fin g₀) ℤ),
      (∀ s, ContDiff ℝ ∞ fun t : ℝ => (c s (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) ∧
      (∀ s, ∃ γ : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop γ (c s) ∧
        b s = Additive.ofMul (Abelianization.of γ)) ∧
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ s s',
        M s s' = curveLinkingNumber (fun t => (c s (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
          (IsSeifertMatrix.pushOff ν ε
            fun t => (c s' (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))) ∧
      (∀ s k, M s (Sum.inr k) = M (Sum.inr k) s) ∧
      IsUnit J.det ∧
      (∀ s s', M (Sum.inl s) (Sum.inl s') - M (Sum.inl s') (Sum.inl s) = J s s') ∧
      ∀ k : Fin q, ((M (Sum.inr k) (Sum.inr k) : ℤ) : ZMod 2) =
        ((∑ j, L.linkingNumber k.castSucc j : ℤ) : ZMod 2) := by
  classical
  have h' := h
  obtain ⟨⟨g₀, hType⟩, hint, hedge, hν, hunit, ho⟩ := h
  have ho' : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0 :=
    fun γ w hγ hw => (ho γ w hγ hw).1
  have hF : IsCompact F := isCompact_iff_compactSpace.2 hType.compactSpace
  have hCF : L.carrier ⊆ F := fun p hp => IsSurfaceWithEdgeAt.mem (hedge p hp) hp
  have hFconn : ConnectedSpace F := hType.connectedSpace
  have hFpc : PathConnectedSpace F := pathConnectedSpace_of_surface hint hedge
  have hLF : ∀ i t, L i t ∈ F := fun i t => hCF (Set.mem_iUnion.2 ⟨i, t, rfl⟩)
  -- the boundary loops
  have hdl : ∀ i : Fin (q + 1), ∃ d : C(Circle, F),
      ∀ t : ℝ, (d (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = L i t := by
    intro i
    obtain ⟨d, hd⟩ := exists_circleMap_of_periodic (X := F) (f := fun t => ⟨L i t, hLF i t⟩)
      ((L.contDiff i).continuous.subtype_mk _) (fun t => Subtype.ext (L.periodic i t))
    exact ⟨d, fun t => congrArg Subtype.val (hd t)⟩
  choose dl hdl using hdl
  -- the curve systems, one for every omitted component
  choose α β hαsm hβsm hαoff hβoff hcross hdisj hgenB using
    fun i₀ : Fin (q + 1) => exists_symplectic_curves_of_link L hint hedge hType i₀
  -- the whole family of curves
  let ι : Type := (Fin (q + 1) × (Fin g₀ ⊕ Fin g₀)) ⊕ Fin (q + 1)
  let cv : ι → C(Circle, F) := Sum.elim (fun p => Sum.elim (α p.1) (β p.1) p.2) dl
  have hcvsm : ∀ s,
      ContDiff ℝ ∞ fun t : ℝ => (cv s (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) := by
    rintro (⟨i₀, k | k⟩ | i)
    · exact hαsm i₀ k
    · exact hβsm i₀ k
    · have e1 : (fun t : ℝ => (dl i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) = L i :=
        funext (hdl i)
      show ContDiff ℝ ∞ fun t : ℝ => (dl i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))
      rw [e1]
      exact L.contDiff i
  have hgr : ∀ s : ι, ∃ γ : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop γ (cv s) :=
    fun s => FundamentalGroup.exists_representsLoop x₀ (cv s)
  choose gr hgrrep using hgr
  have hper : ∀ c : C(Circle, F), Function.Periodic
      (fun t : ℝ => (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) (2 * Real.pi) := by
    intro c t
    show (c (Circle.exp (t + 2 * Real.pi)) : EuclideanSpace ℝ (Fin 3)) = c (Circle.exp t)
    rw [Circle.periodic_exp t]
  obtain ⟨S', hS', u₀, φ, hφ, hφU, κ, Ip, Im, ℓ, hκ, hℓp, hℓm, hann, hΨ, hrel, huniv⟩ :=
    exists_module_pairing (Nat.succ_pos q) h' x₀ cv hcvsm gr hgrrep
  -- the universal property, on the classes of loops
  have huniv' : ∀ (M : Type) [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M]
      (f : Additive (Abelianization (FundamentalGroup ↥(cutOpen F L.carrier) u₀)) →+ M),
      (∀ x, f (Im x) = (T 1 : ℤ[T;T⁻¹]) • f (Ip x)) →
        ∃! G : Alexander.Module φ hφ →ₗ[ℤ[T;T⁻¹]] M,
          ∀ γ : FundamentalGroup ↥(cutOpen F L.carrier) u₀,
            G (Alexander.Module.mk φ hφ ⟨FundamentalGroup.map
              ⟨Subtype.val, continuous_subtype_val⟩ u₀ γ, hφU γ⟩) =
              f (Additive.ofMul (Abelianization.of γ)) := by
    intro M _ _ f hf
    obtain ⟨G, hG, hGu⟩ := huniv M f hf
    refine ⟨G, fun γ => ?_, fun G' hG' => hGu G' fun y => ?_⟩
    · rw [← hκ]
      exact hG _
    · obtain ⟨γ, rfl⟩ := exists_eq_ofMul_abelianizationOf y
      rw [hκ]
      exact hG' γ
  -- the classes of the curves
  let cls : ι → Additive (Abelianization (FundamentalGroup F x₀)) :=
    fun s => Additive.ofMul (Abelianization.of (gr s))
  -- the curve systems generate
  have hgen : ∀ i₀ : Fin (q + 1), AddSubgroup.closure
      (Set.range (fun s : Fin g₀ ⊕ Fin g₀ => cls (Sum.inl (i₀, s))) ∪
        (fun k => cls (Sum.inr k)) '' {i₀}ᶜ) = ⊤ := by
    intro i₀
    have h1 := hgenB i₀ x₀ (fun k => gr (Sum.inl (i₀, Sum.inl k)))
      (fun k => gr (Sum.inl (i₀, Sum.inr k))) dl (fun k => gr (Sum.inr k))
      (fun k => hgrrep _) (fun k => hgrrep _) hdl (fun k => hgrrep _)
    have h2 := congrArg Subgroup.toAddSubgroup h1
    rw [Subgroup.toAddSubgroup_closure] at h2
    rw [← Subgroup.toAddSubgroup.map_top, ← h2]
    congr 1
    ext y
    constructor
    · rintro (⟨k | k, rfl⟩ | ⟨k, hk, rfl⟩)
      · exact Or.inl (Or.inl ⟨k, rfl⟩)
      · exact Or.inl (Or.inr ⟨k, rfl⟩)
      · exact Or.inr ⟨k, hk, rfl⟩
    · rintro ((⟨k, hk⟩ | ⟨k, hk⟩) | ⟨k, hk, hk'⟩)
      · exact Or.inl ⟨Sum.inl k, congrArg Additive.ofMul hk⟩
      · exact Or.inl ⟨Sum.inr k, congrArg Additive.ofMul hk⟩
      · exact Or.inr ⟨k, hk, congrArg Additive.ofMul hk'⟩
  -- the linking matrix on the curve systems
  have hσ := fun i₀ : Fin (q + 1) => exists_eventually_pushOff_sub_eq_fromBlocks hF hint hedge
    hν hunit ho' (hαsm i₀) (hβsm i₀) (hcross i₀) (hdisj i₀)
  choose σ hσ1 hσ2 using hσ
  have hJ : ∀ i₀, IsUnit (Matrix.fromBlocks 0 (Matrix.diagonal (σ i₀))
      (-Matrix.diagonal (σ i₀)) 0 : Matrix (Fin g₀ ⊕ Fin g₀) (Fin g₀ ⊕ Fin g₀) ℤ).det := by
    intro i₀
    rw [Matrix.det_fromBlocks_zero_diagonal_neg_diagonal_zero (σ i₀)
      (fun k => by rcases hσ1 i₀ k with h | h <;> rw [h] <;> norm_num)]
    exact isUnit_one
  have hJx : ∀ i₀ s s', S' (Sum.inl (i₀, s)) (Sum.inl (i₀, s')) -
      S' (Sum.inl (i₀, s')) (Sum.inl (i₀, s)) =
        (Matrix.fromBlocks 0 (Matrix.diagonal (σ i₀)) (-Matrix.diagonal (σ i₀)) 0 :
          Matrix (Fin g₀ ⊕ Fin g₀) (Fin g₀ ⊕ Fin g₀) ℤ) s s' := by
    intro i₀ s s'
    obtain ⟨ε, hε1, hε2⟩ := (hS'.and (hσ2 i₀)).exists
    rw [hε1, hε1]
    exact hε2 s s'
  -- the boundary classes are in the radical
  have hannd : ∀ k, Im (cls (Sum.inr k)) = Ip (cls (Sum.inr k)) :=
    fun k => (hann k (dl k) _ (hdl k) (hgrrep _)).symm
  have hSd : ∀ (s : ι) (k : Fin (q + 1)), S' s (Sum.inr k) = S' (Sum.inr k) s := by
    intro s k
    rw [← hℓp s (Sum.inr k), ← hℓm s (Sum.inr k)]
    exact congrArg (fun y => ℓ y s) (hannd k).symm
  -- the linking homomorphisms of the components
  have hlam : ∀ (k : Fin (q + 1)) (γ : FundamentalGroup ↥(cutOpen F L.carrier) u₀),
      ℓ (Additive.ofMul (Abelianization.of γ)) (Sum.inr k) =
        (L.componentLinkingHom k (u₀ : ↥(L.carrier)ᶜ) (FundamentalGroup.map
          ⟨Subtype.val, continuous_subtype_val⟩ u₀ γ)).toAdd := by
    intro k γ
    obtain ⟨Ψ, hΨ1, hΨ2⟩ := hΨ γ
    rw [← hΨ1]
    exact hΨ2 k (dl k) _ (hdl k) (hgrrep _)
  obtain ⟨μ₀, hμ₀1, hμ₀2⟩ := L.exists_forall_componentLinkingHom_eq (u₀ : ↥(L.carrier)ᶜ)
  obtain ⟨hφμ, ⟨bb, hbb⟩, -⟩ := Alexander.duality_of_linking_matrix φ hφ
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ u₀) hφU Ip Im huniv'
      cls ℓ S' hℓp hℓm
      (fun γ => (hΨ γ).imp fun Ψ hΨ => hΨ.1) (fun k s => Sum.inl (k, s))
      (fun k => Sum.inr k) hgen hannd
      (fun i₀ => Matrix.fromBlocks 0 (Matrix.diagonal (σ i₀)) (-Matrix.diagonal (σ i₀)) 0)
      hJ hJx (fun s k => hSd _ k) (fun k => L.componentLinkingHom k (u₀ : ↥(L.carrier)ᶜ)) hlam μ₀
      hμ₀1 (fun k k' hk => hμ₀2 k' k hk.symm)
  -- the relation among the boundary classes
  have hJ' : IsUnit ((Matrix.fromBlocks 0 (Matrix.diagonal (σ (Fin.last q)))
      (-Matrix.diagonal (σ (Fin.last q))) 0 :
        Matrix (Fin g₀ ⊕ Fin g₀) (Fin g₀ ⊕ Fin g₀) ℤ)ᵀ).det := by
    rw [Matrix.det_transpose]
    exact hJ _
  obtain ⟨ℓx, hℓx⟩ : ∃ ℓx : Additive (Abelianization (FundamentalGroup ↥(cutOpen F L.carrier) u₀)) →+
      (Fin g₀ ⊕ Fin g₀ → ℤ), ∀ z s, ℓx z s = ℓ z (Sum.inl (Fin.last q, s)) :=
    ⟨AddMonoidHom.pi fun s : Fin g₀ ⊕ Fin g₀ =>
      (Pi.evalAddMonoidHom (fun _ : ι => ℤ) (Sum.inl (Fin.last q, s))).comp ℓ, fun z s => rfl⟩
  have hJx' : ∀ i i' : Fin g₀ ⊕ Fin g₀,
      ℓx (Im (cls (Sum.inl (Fin.last q, i))) - Ip (cls (Sum.inl (Fin.last q, i)))) i' =
        (Matrix.fromBlocks 0 (Matrix.diagonal (σ (Fin.last q)))
          (-Matrix.diagonal (σ (Fin.last q))) 0 :
            Matrix (Fin g₀ ⊕ Fin g₀) (Fin g₀ ⊕ Fin g₀) ℤ)ᵀ i' i := by
    intro i i'
    rw [hℓx, map_sub, Pi.sub_apply, hℓm, hℓp, Matrix.transpose_apply]
    exact hJx (Fin.last q) i i'
  have hpair : ∀ γ : FundamentalGroup ↥(cutOpen F L.carrier) u₀,
      ∃ Ψ : Additive (Abelianization (FundamentalGroup F x₀)) →+ ℤ, ∀ k : Fin (q + 1),
        Ψ (cls (Sum.inr k)) = (L.componentLinkingHom k (u₀ : ↥(L.carrier)ᶜ)
          (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ u₀ γ)).toAdd :=
    fun γ => (hΨ γ).imp fun Ψ hΨ' k => hΨ'.2 k (dl k) _ (hdl k) (hgrrep _)
  obtain ⟨r', hodd', hy'⟩ := Alexander.exists_odd_sum_zsmul_eq_last_of_boundary_meridians φ hφ
    (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ u₀) hφU Ip Im huniv'
    (fun s : Fin g₀ ⊕ Fin g₀ => cls (Sum.inl (Fin.last q, s))) (fun k => cls (Sum.inr k))
    (hgen (Fin.last q)) hannd ℓx _ hJ' hJx'
    (fun k => L.componentLinkingHom k (u₀ : ↥(L.carrier)ᶜ)) hpair μ₀ hμ₀1
    (fun k k' hk => hμ₀2 k' k hk.symm) hφμ
  have hodd : ∀ k : Fin q, ((r' k : ℤ) : ZMod 2) = 1 :=
    fun k => ZMod.intCast_eq_one_iff_odd.2 (hodd' k)
  -- linking numbers of different components
  have e1 : ∀ i, (fun t : ℝ => (cv (Sum.inr i) (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) =
      L i := fun i => funext (hdl i)
  have hSlk : ∀ j k : Fin (q + 1), j ≠ k → S' (Sum.inr j) (Sum.inr k) = L.linkingNumber j k := by
    intro j k hjk
    obtain ⟨ε, hε1, hε2⟩ := (hS'.and (eventually_curveLinkingNumber_pushOff_eq_of_disjoint hF
      hint hedge hν hunit ho' (L.contDiff j) (L.contDiff k) (L.periodic j) (L.periodic k)
      (hLF j) (hLF k) (L.apply_ne_of_ne hjk))).exists
    rw [hε1, e1, e1, hε2, Link.linkingNumber, if_neg hjk]
  -- the diagonal entries of the boundary classes, modulo `2`
  have hdiag : ∀ j : Fin q, ((S' (Sum.inr j.castSucc) (Sum.inr j.castSucc) : ℤ) : ZMod 2) =
      ((∑ k, L.linkingNumber j.castSucc k : ℤ) : ZMod 2) := by
    intro j
    have h1 : S' (Sum.inr j.castSucc) (Sum.inr (Fin.last q)) =
        ∑ k : Fin q, r' k * S' (Sum.inr j.castSucc) (Sum.inr k.castSucc) := by
      rw [← hℓp (Sum.inr j.castSucc) (Sum.inr (Fin.last q))]
      show ℓ (Ip (cls (Sum.inr (Fin.last q)))) (Sum.inr j.castSucc) = _
      rw [hy', map_sum, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_zsmul, map_zsmul, Pi.smul_apply, smul_eq_mul, hℓp]
    have h2 : ∑ k : Fin (q + 1), ((S' (Sum.inr j.castSucc) (Sum.inr k) : ℤ) : ZMod 2) = 0 := by
      rw [Fin.sum_univ_castSucc, h1]
      push_cast
      simp only [hodd, one_mul]
      exact CharTwo.add_self_eq_zero _
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j.castSucc)] at h2
    have h3 : ((∑ k, L.linkingNumber j.castSucc k : ℤ) : ZMod 2) =
        ∑ k ∈ Finset.univ.erase j.castSucc,
          ((S' (Sum.inr j.castSucc) (Sum.inr k) : ℤ) : ZMod 2) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j.castSucc),
        Link.linkingNumber_self, zero_add]
      push_cast
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hSlk _ _ (Finset.ne_of_mem_erase hk).symm]
    rw [h3]
    have h4 : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    exact h4 _ _ h2
  refine ⟨g₀, fun t => cv (Sum.elim (fun s => Sum.inl (Fin.last q, s))
      (fun k => Sum.inr k.castSucc) t), bb,
    Matrix.of fun t t' => S' (Sum.elim (fun s => Sum.inl (Fin.last q, s))
      (fun k => Sum.inr k.castSucc) t) (Sum.elim (fun s => Sum.inl (Fin.last q, s))
      (fun k => Sum.inr k.castSucc) t'),
    Matrix.fromBlocks 0 (Matrix.diagonal (σ (Fin.last q))) (-Matrix.diagonal (σ (Fin.last q))) 0,
    fun t => hcvsm _, fun t => ⟨gr _, hgrrep _, ?_⟩, hS'.mono fun ε hε t t' => hε _ _,
    fun t k => hSd _ k.castSucc, hJ _, fun s s' => hJx (Fin.last q) s s', hdiag⟩
  rw [hbb]
  rcases t with s | k <;> rfl

end Knot.IsSeifertMatrix.IsOrientedSurface

namespace Knot

open QuadraticForm

/-- The sum of the linking numbers of all ordered pairs of components of a link in `ℝ³` is even:
the linking number is symmetric and vanishes on the diagonal. -/
theorem Link.even_sum_sum_linkingNumber {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    Even (∑ i, ∑ j, L.linkingNumber i j) := by
  have h1 : ∀ i j, L.linkingNumber i j =
      (if i < j then L.linkingNumber i j else 0) + (if j < i then L.linkingNumber j i else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · rw [if_pos h, if_neg (not_lt.2 h.le), add_zero]
    · subst h
      simp
    · rw [if_neg (not_lt.2 h.le), if_pos h, zero_add, L.linkingNumber_symm]
  have h2 : ∑ i, ∑ j, L.linkingNumber i j =
      (∑ i, ∑ j, if i < j then L.linkingNumber i j else 0) +
        ∑ i, ∑ j, if i < j then L.linkingNumber i j else 0 := by
    conv_lhs => rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h1 i j]
    simp only [Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_comm
  rw [h2]
  exact ⟨_, rfl⟩

/-- **The form of a Seifert matrix is proper exactly when the link is proper.**  Let `S` be a
Seifert matrix of a link `L` of `ℝ³` with at least one component.  The quadratic form
`x ↦ xᵀ S x` modulo `2` takes the values `0` and `1` equally often, that is, it takes the value
`1` on the radical of its polar form, if and only if some component of `L` has an odd sum of
linking numbers with the other components.

On the Seifert surface the radical is spanned by the classes of the boundary curves, the form
is additive on it, and its value on the class of a component is the linking number of the
component with its push-off, which is the sum of its linking numbers with the other components
modulo `2`, because the boundary classes add up to zero modulo `2`. -/
theorem IsSeifertMatrix.signedCount_eq_zero_iff_exists_odd_linkingNumber {n : ℕ} (hn : 0 < n)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix L S) :
    signedCount (Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2))) = 0 ↔
      ∃ i, Odd (∑ j, L.linkingNumber i j) := by
  classical
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  obtain ⟨F, ν, hsurf, x₀, a, b, hsm, hb, hSev⟩ := hS
  obtain ⟨g₀, c, bb, M, J, hcsm, hcrep, hMev, hsymm, hJ, hJM, hdiag⟩ :=
    hsurf.exists_basis_matrix_symm_border x₀
  obtain ⟨⟨g', hg'⟩, hint, hedge, hν, hunit, hperp⟩ := hsurf
  have hc : CompactSpace F := hg'.compactSpace
  have hconn : ConnectedSpace F := hg'.connectedSpace
  -- the two matrices of the Seifert form are congruent
  let e := Fintype.equivFin ((Fin g₀ ⊕ Fin g₀) ⊕ Fin q)
  obtain ⟨P, Q, hPQ, hQP, hev⟩ := exists_matrix_eventually_curveLinkingNumber_eq_sum
    (isCompact_iff_compactSpace.2 hc) hint hedge hν hunit
    (fun γ w hγ hw => (hperp γ w hγ hw).1) (fun i => c (e.symm i)) (bb.reindex e)
    (fun i => hcsm _)
    (fun i => by
      obtain ⟨γ, h1, h2⟩ := hcrep (e.symm i)
      exact ⟨γ, h1, by rw [Module.Basis.reindex_apply, h2]⟩) a b hsm hb
  have hr : Fintype.card ((Fin g₀ ⊕ Fin g₀) ⊕ Fin q) = r := by
    simpa using Matrix.square_of_invertible P Q hPQ hQP
  subst hr
  have hSeq : S = Pᵀ * Matrix.reindex e e M * P := by
    obtain ⟨ε, h1, h2, h3⟩ := (hev.and (hSev.and hMev)).exists
    ext i k
    rw [h2 i k]
    refine (h1 i k).trans ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, h3]
    rfl
  have hPodd : Odd P.det := by
    have h1 : IsUnit P.det := Matrix.isUnit_det_of_right_inverse hPQ
    rcases Int.isUnit_iff.1 h1 with h | h <;> rw [h] <;> decide
  rw [hSeq, signedCount_toQuadraticForm'_transpose_mul_mul _ _ hPodd,
    signedCount_toQuadraticForm'_reindex,
    signedCount_toQuadraticForm'_eq_zero_iff_of_symm_border M hsymm J hJ hJM]
  have hpar : ∀ k : Fin q, Odd (M (Sum.inr k) (Sum.inr k)) ↔
      Odd (∑ j, L.linkingNumber k.castSucc j) := by
    intro k
    rw [← ZMod.intCast_eq_one_iff_odd, ← ZMod.intCast_eq_one_iff_odd, hdiag k]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k.castSucc, (hpar k).1 hk⟩
  · rintro ⟨i, hi⟩
    by_contra hno
    have hev : ∀ k : Fin q, Even (∑ j, L.linkingNumber k.castSucc j) := by
      intro k
      rw [← Int.not_odd_iff_even]
      exact fun ho => hno ⟨k, (hpar k).2 ho⟩
    have htot := L.even_sum_sum_linkingNumber
    rw [Fin.sum_univ_castSucc] at htot
    have hlast : Even (∑ j, L.linkingNumber (Fin.last q) j) := by
      have h1 : Even (∑ k : Fin q, ∑ j, L.linkingNumber k.castSucc j) :=
        Finset.even_sum _ fun k _ => hev k
      exact (Int.even_add.1 htot).1 h1
    induction i using Fin.lastCases with
    | last => exact (Int.not_odd_iff_even.2 hlast) hi
    | cast k => exact (Int.not_odd_iff_even.2 (hev k)) hi

/-- **The Arf invariant read off a Seifert matrix is `⊤` exactly for the links that are not
proper.**  Let `S` be a Seifert matrix of a link `L` of `ℝ³` with at least one component.  The
Arf invariant of the form of `S` modulo `2` is `⊤` if and only if some component of `L` has an
odd sum of linking numbers with the other components. -/
theorem IsSeifertMatrix.seifertMatrixArf_eq_top_iff_exists_odd_linkingNumber {n : ℕ}
    (hn : 0 < n) {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSeifertMatrix L S) :
    IsArfInvariant.seifertMatrixArf S = ⊤ ↔ ∃ i, Odd (∑ j, L.linkingNumber i j) := by
  rw [IsArfInvariant.seifertMatrixArf, arfInvariant_eq_signClass, signClass_eq_top_iff]
  exact hS.signedCount_eq_zero_iff_exists_odd_linkingNumber hn

end Knot
