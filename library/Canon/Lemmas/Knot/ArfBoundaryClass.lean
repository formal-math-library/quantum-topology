/-
The boundary curves of an oriented surface bounded by a link, in the coordinates of a Seifert
matrix.
-/
import Canon.Lemmas.Knot.SeifertLinkDuality
import Canon.Lemmas.Knot.LinkingNumber

/-!
# The boundary classes of a Seifert surface of a link

Let `F` be a compact connected oriented surface in `ℝ³` bounded by a link `L` with `q + 1`
components, and let `S` be the Seifert matrix of `F` in a basis `b` of its first homology.  Each
component of `L` is a closed curve of `F`, and its class has a coordinate vector `x k` in the
basis `b`.  This file describes these vectors in terms of the matrix `S` alone.

## Main results

* `Alexander.exists_sum_zsmul_eq_zero_of_boundary_meridians`: in the algebraic setting of
  `Canon/Lemmas/Alexander/LinkDuality.lean`, the classes of the boundary curves satisfy a
  relation whose coefficients are all `1` or `-1`.
* `Knot.eventually_curveLinkingNumber_pushOff_component`: the push-off of a component of `L`
  along the normal field of `F` links every other component as the component itself does.
* `Knot.IsSeifertMatrix.IsOrientedSurface.exists_boundary_coordinates`: the vectors `x k` are
  annihilated by `S - Sᵀ`; together with the coordinate vectors `P s` of a system of `2 g₀` curves
  on which `S - Sᵀ` is a standard symplectic form up to signs, all of them but one form a basis
  of `ℤ^r`; and the number `x kᵀ S x k`, the linking number of the `k`-th component with its
  push-off, has the parity of the sum of the linking numbers of the `k`-th component with the
  other components.
* `Knot.IsSeifertMatrix.exists_boundary_coordinates`: the same for a Seifert matrix of a link.

The first two statements about the `x k` are read off the duality between the curves of the
surface and the loops of its complement (`Alexander.duality_of_linking_matrix`).  For the parity,
the linking number with a loop off the surface is additive on the first homology of the surface,
so by the relation among the classes of the components, the linking numbers of the components of
`L` with the push-off of one of them have an even sum.
-/

open scoped Manifold ContDiff Topology LaurentPolynomial Matrix
open LaurentPolynomial Metric Set Multiplicative

noncomputable section

namespace Alexander

variable {G Γ : Type} [Group G] [Group Γ] (n : G →* Multiplicative ℤ)
  (hn : Function.Surjective n) (j : Γ →* G) (hj : ∀ γ, j γ ∈ n.ker)
  {HF : Type} [AddCommGroup HF] (Ip Im : HF →+ Additive (Abelianization Γ))

/-- **The relation among the boundary classes.**  Let `n` be a surjection of a group `G` onto the
integers and `j` a homomorphism from a group `Γ` to the kernel of `n`; let `Ip`, `Im` be additive
maps from an abelian group `HF` to the abelianisation of `Γ` such that the Alexander module of
`n` is universal among the modules receiving the abelianisation of `Γ` by a map `f` with
`f (Im x) = T • f (Ip x)`.  Let `x i`, `ℓx`, `d k`, `lam k` be as in
`Alexander.exists_int_forall_sum_mul_toAdd_eq_of_relation`, and suppose that the `x i` together
with the `d k`, `k ≠ j₀`, generate `HF`.  Let `m k` be elements of `G` with `lam k (m k) = ±1`,
`lam k (m k') = 0` for `k' ≠ k` and `n (m k) = ±1`.  Then the `d k` satisfy a relation
`∑ r k • d k = 0` all of whose coefficients are `1` or `-1`. -/
theorem exists_sum_zsmul_eq_zero_of_boundary_meridians
    (huniv : ∀ (M : Type) [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M]
      (f : Additive (Abelianization Γ) →+ M),
      (∀ x, f (Im x) = (T 1 : ℤ[T;T⁻¹]) • f (Ip x)) →
        ∃! F : Alexander.Module n hn →ₗ[ℤ[T;T⁻¹]] M,
          ∀ γ : Γ, F (Module.mk n hn ⟨j γ, hj γ⟩) =
            f (Additive.ofMul (Abelianization.of γ)))
    {ι : Type} [Fintype ι] [DecidableEq ι] {κ : Type} [Fintype κ] [DecidableEq κ]
    (x : ι → HF) (d : κ → HF) (j₀ : κ)
    (hgen : AddSubgroup.closure (Set.range x ∪ d '' {j₀}ᶜ) = ⊤)
    (hann : ∀ k, Im (d k) = Ip (d k))
    (ℓx : Additive (Abelianization Γ) →+ (ι → ℤ))
    (J : Matrix ι ι ℤ) (hJ : IsUnit J.det)
    (hJx : ∀ i i', ℓx (Im (x i) - Ip (x i)) i' = J i' i)
    (lam : κ → G →* Multiplicative ℤ)
    (hpair : ∀ γ : Γ, ∃ Ψ : HF →+ ℤ, ∀ k, Ψ (d k) = (lam k (j γ)).toAdd)
    (m : κ → G)
    (hm : ∀ k, lam k (m k) = Multiplicative.ofAdd 1 ∨ lam k (m k) = Multiplicative.ofAdd (-1))
    (hm' : ∀ k k', k ≠ k' → lam k (m k') = 1)
    (hnm : ∀ k, n (m k) = Multiplicative.ofAdd 1 ∨ n (m k) = Multiplicative.ofAdd (-1)) :
    ∃ r : κ → ℤ, (∀ k, r k = 1 ∨ r k = -1) ∧ ∑ k, r k • d k = 0 := by
  classical
  have hmem : d j₀ ∈ AddSubgroup.closure (Set.range x ∪ d '' {j₀}ᶜ) := by
    rw [hgen]
    trivial
  obtain ⟨a, b, hb, hab⟩ := exists_sum_zsmul_add_of_mem_closure x d _ hmem
  have hb0 : b j₀ = 0 := hb j₀ (fun h => h rfl)
  have hrel :
      ∑ i, a i • x i + ∑ k, (b k - if k = j₀ then (1 : ℤ) else 0) • d k = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul]
    rw [Finset.sum_ite_eq' Finset.univ j₀, if_pos (Finset.mem_univ _), ← add_sub_assoc, ← hab,
      sub_self]
  obtain ⟨ha0, c, hc⟩ := exists_int_forall_sum_mul_toAdd_eq_of_relation n hn j hj Ip Im huniv x d
    hann ℓx J hJ hJx lam hpair a _ hrel
  have hlk : ∀ k, (lam k (m k)).toAdd = 1 ∨ (lam k (m k)).toAdd = -1 := fun k =>
    (hm k).imp (fun h => congrArg Multiplicative.toAdd h)
      (fun h => congrArg Multiplicative.toAdd h)
  have hph : ∀ k, (n (m k)).toAdd = 1 ∨ (n (m k)).toAdd = -1 := fun k =>
    (hnm k).imp (fun h => congrArg Multiplicative.toAdd h)
      (fun h => congrArg Multiplicative.toAdd h)
  have hval : ∀ k, (b k - if k = j₀ then (1 : ℤ) else 0) * (lam k (m k)).toAdd =
      c * (n (m k)).toAdd := by
    intro k
    have h1 := hc (m k)
    rwa [Finset.sum_eq_single k
      (fun k' _ hk' => by rw [hm' k' k hk', toAdd_one, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)] at h1
  have hc1 : c = 1 ∨ c = -1 := by
    have h1 := hval j₀
    rw [if_pos rfl, hb0] at h1
    rcases hlk j₀ with h2 | h2 <;> rcases hph j₀ with h3 | h3 <;> rw [h2, h3] at h1 <;> omega
  refine ⟨fun k => b k - if k = j₀ then (1 : ℤ) else 0, fun k => ?_, ?_⟩
  · have h1 := hval k
    show (b k - if k = j₀ then (1 : ℤ) else 0) = 1 ∨ (b k - if k = j₀ then (1 : ℤ) else 0) = -1
    generalize (b k - if k = j₀ then (1 : ℤ) else 0) = z at h1 ⊢
    rcases hlk k with h2 | h2 <;> rcases hph k with h3 | h3 <;> rcases hc1 with h4 | h4 <;>
      rw [h2, h3, h4] at h1 <;> omega
  · rw [ha0] at hrel
    simpa using hrel

end Alexander

namespace Knot

variable {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **Pushing a component of a link off a surface does not change its linking numbers with the
other components.**  Let `F` be a compact smooth surface in `ℝ³` whose boundary curve is the
image of the link `L`, with a smooth field `ν` of unit normal vectors.  For two different
components `k`, `k'` of `L` and every small enough `ε > 0`, the linking number of the `k`-th
component with the push-off of the `k'`-th component by `ε` along `ν` is the linking number of
the two components. -/
theorem eventually_curveLinkingNumber_pushOff_component {n : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hF : IsCompact F)
    (hint : ∀ p ∈ F \ L.carrier, IsSurfaceAt F p)
    (hedge : ∀ p ∈ L.carrier, IsSurfaceWithEdgeAt F L.carrier p)
    (hν : ContDiff ℝ ∞ ν) (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    {k k' : Fin n} (hkk' : k ≠ k') :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      curveLinkingNumber (L k) (IsSeifertMatrix.pushOff ν ε (L k')) = L.linkingNumber k k' := by
  have hCF : L.carrier ⊆ F := fun p hp => IsSurfaceWithEdgeAt.mem (hedge p hp) hp
  have hLF : ∀ i t, L i t ∈ F := fun i t => hCF (Set.mem_iUnion.2 ⟨i, t, rfl⟩)
  obtain ⟨ε₀, hε₀, -, hoff⟩ := exists_pos_forall_ne_add_smul hF hint hedge
    hν.continuous.continuousOn hunit ho
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  have key := linkingIntegral_eq_of_disjoint_on_uIcc (g₁ := fun _ s => L k s)
    (g₂ := fun u t => IsSeifertMatrix.pushOff ν u (L k') t)
    (((L.contDiff k).comp contDiff_snd).of_le ENat.LEInfty.out)
    (contDiff_pushOff_family hν (L.contDiff k'))
    (fun _ s => L.periodic k s)
    (fun u t => by simp only [IsSeifertMatrix.pushOff, L.periodic k' t])
    (u := ε) (u' := 0) (fun v hv s t h => by
      by_cases hv0 : v = 0
      · subst hv0
        refine L.apply_ne_of_ne hkk' s t ?_
        simpa [IsSeifertMatrix.pushOff] using h
      · have hvε : |v| < ε₀ := by
          rw [Set.mem_uIcc] at hv
          rcases hv with hv | hv
          · exact lt_of_le_of_lt (abs_le.2 ⟨by linarith [hε.1], by linarith [hε.1]⟩) hε.2
          · exact lt_of_le_of_lt (abs_le.2 ⟨by linarith [hε.1], hv.2⟩) hε.2
        exact hoff v hv0 hvε (L k s) (hLF k s) (L k' t) (hLF k' t) h)
  have h0 : IsSeifertMatrix.pushOff ν 0 (L k') = L k' := by
    funext t
    simp [IsSeifertMatrix.pushOff]
  rw [h0] at key
  rw [L.linkingNumber_of_ne hkk']
  unfold curveLinkingNumber
  rw [key]

namespace IsSeifertMatrix.IsOrientedSurface

/-- **The boundary curves of an oriented surface in the coordinates of a Seifert matrix.**  Let
`F` be a compact connected oriented surface in `ℝ³` with oriented boundary the link `L` of
`q + 1` components and positive unit normal field `ν`.  Let `a i` be smooth closed curves of `F`
whose classes `b i` form a basis of the first homology of `F`, with matrix of linking numbers
`S i j = lk (a i, a j⁺)`.  Then there are vectors `x k` in `ℤ^r`, one for each component of `L`,
a number `g₀`, vectors `P s` indexed by `Fin g₀ ⊕ Fin g₀` and signs `σ` such that

* `x k` is the coordinate vector in the basis `b` of the class of every closed curve of `F` that
  runs once along the `k`-th component of `L`;
* `(S - Sᵀ) x k = 0` for every `k`;
* `P sᵀ (S - Sᵀ) P s'` is the entry at `(s, s')` of the block matrix with blocks `0`, `σ`, `-σ`,
  `0`, the matrices `σ` being diagonal;
* the vectors `P s` and the vectors `x k`, `k < q`, form a basis of `ℤ^r`;
* `x kᵀ S x k` plus the sum of the linking numbers of the `k`-th component of `L` with the
  other components is even. -/
theorem exists_boundary_coordinates {q : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (q + 1)}
    (h : IsSeifertMatrix.IsOrientedSurface L F ν) (x₀ : F) {r : ℕ} (a : Fin r → C(Circle, F))
    (hsm : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀))))
    (g : Fin r → FundamentalGroup F x₀)
    (hrep : ∀ i, FundamentalGroup.RepresentsLoop (g i) (a i))
    (hb : ∀ i, b i = Additive.ofMul (Abelianization.of (g i)))
    (S : Matrix (Fin r) (Fin r) ℤ)
    (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j,
      S i j = curveLinkingNumber (fun t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
        (IsSeifertMatrix.pushOff ν ε fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))) :
    ∃ (x : Fin (q + 1) → Fin r → ℤ) (g₀ : ℕ) (P : Fin g₀ ⊕ Fin g₀ → Fin r → ℤ)
      (σ : Fin g₀ → ℤ),
      (∀ (k : Fin (q + 1)) (d : C(Circle, F)) (γ : FundamentalGroup F x₀),
        (∀ t : ℝ, (d (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = L k t) →
        FundamentalGroup.RepresentsLoop γ d →
          ∀ i, b.repr (Additive.ofMul (Abelianization.of γ)) i = x k i) ∧
      (∀ k, σ k = 1 ∨ σ k = -1) ∧
      (∀ k, (S - Sᵀ) *ᵥ x k = 0) ∧
      (∀ s s', P s ⬝ᵥ (S - Sᵀ) *ᵥ P s' =
        (Matrix.fromBlocks 0 (Matrix.diagonal σ) (-Matrix.diagonal σ) 0 :
          Matrix (Fin g₀ ⊕ Fin g₀) (Fin g₀ ⊕ Fin g₀) ℤ) s s') ∧
      (∃ bb : Module.Basis ((Fin g₀ ⊕ Fin g₀) ⊕ Fin q) ℤ (Fin r → ℤ),
        ∀ s, bb s = Sum.elim P (fun k => x k.castSucc) s) ∧
      ∀ k, Even (x k ⬝ᵥ S *ᵥ x k + ∑ j, L.linkingNumber k j) := by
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
  let ι : Type := Fin r ⊕ (Fin (q + 1) × (Fin g₀ ⊕ Fin g₀)) ⊕ Fin (q + 1)
  let cv : ι → C(Circle, F) :=
    Sum.elim a (Sum.elim (fun p => Sum.elim (α p.1) (β p.1) p.2) dl)
  have hcvsm : ∀ s,
      ContDiff ℝ ∞ fun t : ℝ => (cv s (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) := by
    rintro (i | ⟨i₀, k | k⟩ | i)
    · exact hsm i
    · exact hαsm i₀ k
    · exact hβsm i₀ k
    · have e1 : (fun t : ℝ => (dl i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) = L i :=
        funext (hdl i)
      show ContDiff ℝ ∞ fun t : ℝ => (dl i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))
      rw [e1]
      exact L.contDiff i
  have hgr : ∀ s : ι, ∃ γ : FundamentalGroup F x₀,
      FundamentalGroup.RepresentsLoop γ (cv s) ∧ ∀ i, s = Sum.inl i → γ = g i := by
    rintro (i | s)
    · exact ⟨g i, hrep i, fun i' hi => by rw [Sum.inl.inj hi]⟩
    · obtain ⟨γ, hγ⟩ := FundamentalGroup.exists_representsLoop x₀ (cv (Sum.inr s))
      exact ⟨γ, hγ, fun i hi => by cases hi⟩
  choose gr hgrrep hgrg using hgr
  have hgrg' : ∀ i, gr (Sum.inl i) = g i := fun i => hgrg _ i rfl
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
  -- the curve systems generate
  have hgen : ∀ i₀ : Fin (q + 1), AddSubgroup.closure
      (Set.range (fun s : Fin g₀ ⊕ Fin g₀ =>
          Additive.ofMul (Abelianization.of (gr (Sum.inr (Sum.inl (i₀, s)))))) ∪
        (fun k => Additive.ofMul (Abelianization.of (gr (Sum.inr (Sum.inr k))))) '' {i₀}ᶜ) =
        ⊤ := by
    intro i₀
    have h1 := hgenB i₀ x₀ (fun k => gr (Sum.inr (Sum.inl (i₀, Sum.inl k))))
      (fun k => gr (Sum.inr (Sum.inl (i₀, Sum.inr k)))) dl (fun k => gr (Sum.inr (Sum.inr k)))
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
  have hJx : ∀ i₀ s s', S' (Sum.inr (Sum.inl (i₀, s))) (Sum.inr (Sum.inl (i₀, s'))) -
      S' (Sum.inr (Sum.inl (i₀, s'))) (Sum.inr (Sum.inl (i₀, s))) =
        (Matrix.fromBlocks 0 (Matrix.diagonal (σ i₀)) (-Matrix.diagonal (σ i₀)) 0 :
          Matrix (Fin g₀ ⊕ Fin g₀) (Fin g₀ ⊕ Fin g₀) ℤ) s s' := by
    intro i₀ s s'
    obtain ⟨ε, hε1, hε2⟩ := (hS'.and (hσ2 i₀)).exists
    rw [hε1, hε1]
    exact hε2 s s'
  have hJd : ∀ (s : Fin g₀ ⊕ Fin g₀) (k : Fin (q + 1)),
      S' (Sum.inr (Sum.inl (Fin.last q, s))) (Sum.inr (Sum.inr k)) =
        S' (Sum.inr (Sum.inr k)) (Sum.inr (Sum.inl (Fin.last q, s))) := by
    intro s k
    have hcomm := eventually_curveLinkingNumber_pushOff_comm hF hint hedge hν hunit ho'
      (hcvsm (Sum.inr (Sum.inl (Fin.last q, s)))) (hcvsm (Sum.inr (Sum.inr k))) (hper _)
      (hper _) (fun t => (cv _ _).2) (fun t => (cv _ _).2) (fun t t' heq => by
        have hmem : (cv (Sum.inr (Sum.inl (Fin.last q, s))) (Circle.exp t) :
            EuclideanSpace ℝ (Fin 3)) ∈ L.carrier := by
          rw [heq]
          show (dl k (Circle.exp t') : EuclideanSpace ℝ (Fin 3)) ∈ L.carrier
          rw [hdl]
          exact Set.mem_iUnion.2 ⟨k, t', rfl⟩
        rcases s with s | s
        · exact hαoff _ _ _ hmem
        · exact hβoff _ _ _ hmem)
    obtain ⟨ε, hε1, hε2⟩ := (hS'.and hcomm).exists
    rw [hε1, hε1]
    exact hε2
  have hSa : ∀ i j, S' (Sum.inl i) (Sum.inl j) = S i j := by
    intro i j
    obtain ⟨ε, hε1, hε2⟩ := (hS'.and hS).exists
    exact (hε1 _ _).trans (hε2 i j).symm
  -- the linking homomorphisms of the components
  have hlam : ∀ (k : Fin (q + 1)) (γ : FundamentalGroup ↥(cutOpen F L.carrier) u₀),
      ℓ (Additive.ofMul (Abelianization.of γ)) (Sum.inr (Sum.inr k)) =
        (L.componentLinkingHom k (u₀ : ↥(L.carrier)ᶜ) (FundamentalGroup.map
          ⟨Subtype.val, continuous_subtype_val⟩ u₀ γ)).toAdd := by
    intro k γ
    obtain ⟨Ψ, hΨ1, hΨ2⟩ := hΨ γ
    rw [← hΨ1]
    exact hΨ2 k (dl k) _ (hdl k) (hgrrep _)
  obtain ⟨μ₀, hμ₀1, hμ₀2⟩ := L.exists_forall_componentLinkingHom_eq (u₀ : ↥(L.carrier)ᶜ)
  have hannd : ∀ k, Im (Additive.ofMul (Abelianization.of (gr (Sum.inr (Sum.inr k))))) =
      Ip (Additive.ofMul (Abelianization.of (gr (Sum.inr (Sum.inr k))))) :=
    fun k => (hann k (dl k) _ (hdl k) (hgrrep _)).symm
  obtain ⟨hφμ, ⟨bb, hbb⟩, -⟩ := Alexander.duality_of_linking_matrix φ hφ
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ u₀) hφU Ip Im huniv'
      (fun s => Additive.ofMul (Abelianization.of (gr s))) ℓ S' hℓp hℓm
      (fun γ => (hΨ γ).imp fun Ψ hΨ => hΨ.1) (fun k s => Sum.inr (Sum.inl (k, s)))
      (fun k => Sum.inr (Sum.inr k)) hgen hannd
      (fun i₀ => Matrix.fromBlocks 0 (Matrix.diagonal (σ i₀)) (-Matrix.diagonal (σ i₀)) 0)
      hJ hJx hJd (fun k => L.componentLinkingHom k (u₀ : ↥(L.carrier)ᶜ)) hlam μ₀ hμ₀1
      (fun k k' hk => hμ₀2 k' k hk.symm)
  -- the classes of the curves and their coordinates in the basis `b`
  let cls : ι → Additive (Abelianization (FundamentalGroup F x₀)) :=
    fun s => Additive.ofMul (Abelianization.of (gr s))
  have hbcls : ∀ i, b i = cls (Sum.inl i) := fun i => by
    show b i = Additive.ofMul (Abelianization.of (gr (Sum.inl i)))
    rw [hb i, hgrg' i]
  let co : ι → Fin r → ℤ := fun s i => b.repr (cls s) i
  have hℓp' : ∀ s s', ℓ (Ip (cls s')) s = S' s s' := hℓp
  have hℓm' : ∀ s s', ℓ (Im (cls s')) s = S' s' s := hℓm
  -- the linking numbers with a loop off the surface, in coordinates
  have hcoord : ∀ (y : Additive (Abelianization (FundamentalGroup ↥(cutOpen F L.carrier) u₀)))
      (s : ι), ℓ y s = ∑ i, co s i * ℓ y (Sum.inl i) := by
    intro y s
    obtain ⟨γ, rfl⟩ := exists_eq_ofMul_abelianizationOf y
    obtain ⟨Ψ, hΨ1, -⟩ := hΨ γ
    have hΨ1' : ∀ s, Ψ (cls s) = ℓ (Additive.ofMul (Abelianization.of γ)) s := hΨ1
    rw [← hΨ1' s]
    have h1 := congrArg Ψ (b.sum_repr (cls s))
    rw [map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, smul_eq_mul, hbcls i, hΨ1']
  have hIp : ∀ s, Ip (cls s) = ∑ j, co s j • Ip (cls (Sum.inl j)) := by
    intro s
    conv_lhs => rw [← b.sum_repr (cls s)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, hbcls j]
  have hIm : ∀ s, Im (cls s) = ∑ j, co s j • Im (cls (Sum.inl j)) := by
    intro s
    conv_lhs => rw [← b.sum_repr (cls s)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, hbcls j]
  have hrow : ∀ i s', S' (Sum.inl i) s' = ∑ j, S i j * co s' j := by
    intro i s'
    rw [← hℓp', hIp s', map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, Pi.smul_apply, hℓp', hSa, smul_eq_mul, mul_comm]
  have hcol : ∀ i s', S' s' (Sum.inl i) = ∑ j, S j i * co s' j := by
    intro i s'
    rw [← hℓm', hIm s', map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, Pi.smul_apply, hℓm', hSa, smul_eq_mul, mul_comm]
  have hbil : ∀ s s', S' s s' = ∑ i, co s i * S' (Sum.inl i) s' := by
    intro s s'
    rw [← hℓp' s s', hcoord]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hℓp']
  have hbil' : ∀ s s', S' s' s = ∑ i, co s i * S' s' (Sum.inl i) := by
    intro s s'
    rw [← hℓm' s s', hcoord]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hℓm']
  have hmulVec : ∀ i s', ((S - Sᵀ) *ᵥ co s') i = S' (Sum.inl i) s' - S' s' (Sum.inl i) := by
    intro i s'
    rw [hrow, hcol, ← Finset.sum_sub_distrib]
    show ∑ j, (S - Sᵀ) i j * co s' j = _
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.sub_apply, Matrix.transpose_apply, sub_mul]
  have hdot : ∀ s s', co s ⬝ᵥ (S - Sᵀ) *ᵥ co s' = S' s s' - S' s' s := by
    intro s s'
    rw [hbil s s', hbil' s s', ← Finset.sum_sub_distrib]
    show ∑ i, co s i * ((S - Sᵀ) *ᵥ co s') i = _
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hmulVec, mul_sub]
  refine ⟨fun k => co (Sum.inr (Sum.inr k)), g₀, fun s => co (Sum.inr (Sum.inl (Fin.last q, s))),
    σ (Fin.last q), ?_, hσ1 (Fin.last q), ?_, ?_, ?_, ?_⟩
  · -- the coordinates of any closed curve along a component
    intro k d γ hd hγ i
    have hdd : d = dl k := by
      ext z
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      rw [hd t, hdl k t]
    subst hdd
    have hconj : IsConj γ (gr (Sum.inr (Sum.inr k))) := hγ.isConj (hgrrep (Sum.inr (Sum.inr k)))
    show b.repr (Additive.ofMul (Abelianization.of γ)) i =
      b.repr (Additive.ofMul (Abelianization.of (gr (Sum.inr (Sum.inr k))))) i
    rw [Abelianization.of_eq_of_isConj hconj]
  · -- the boundary classes are annihilated
    intro k
    funext i
    rw [hmulVec, ← hℓp', ← hℓm']
    show ℓ (Ip (Additive.ofMul (Abelianization.of (gr (Sum.inr (Sum.inr k)))))) (Sum.inl i) -
      ℓ (Im (Additive.ofMul (Abelianization.of (gr (Sum.inr (Sum.inr k)))))) (Sum.inl i) = 0
    rw [hannd k, sub_self]
  · -- the symplectic system
    intro s s'
    rw [hdot]
    exact hJx (Fin.last q) s s'
  · -- the basis
    refine ⟨bb.map b.equivFun, fun s => ?_⟩
    rw [Module.Basis.map_apply, hbb s]
    rcases s with s | k
    · funext i
      rfl
    · funext i
      rfl
  · -- the parity of the linking number of a component with its push-off
    intro k₀
    let lam : Fin (q + 1) → FundamentalGroup ↥(L.carrier)ᶜ (u₀ : ↥(L.carrier)ᶜ) →*
        Multiplicative ℤ := fun k => L.componentLinkingHom k (u₀ : ↥(L.carrier)ᶜ)
    let xs : Fin g₀ ⊕ Fin g₀ → Additive (Abelianization (FundamentalGroup F x₀)) :=
      fun s => cls (Sum.inr (Sum.inl (k₀, s)))
    let ds : Fin (q + 1) → Additive (Abelianization (FundamentalGroup F x₀)) :=
      fun k => cls (Sum.inr (Sum.inr k))
    let ℓx : Additive (Abelianization (FundamentalGroup ↥(cutOpen F L.carrier) u₀)) →+
        (Fin g₀ ⊕ Fin g₀ → ℤ) :=
      AddMonoidHom.pi fun s =>
        (Pi.evalAddMonoidHom (fun _ : ι => ℤ) (Sum.inr (Sum.inl (k₀, s)))).comp ℓ
    let J : Matrix (Fin g₀ ⊕ Fin g₀) (Fin g₀ ⊕ Fin g₀) ℤ :=
      Matrix.fromBlocks 0 (Matrix.diagonal (σ k₀)) (-Matrix.diagonal (σ k₀)) 0
    have hJ' : IsUnit Jᵀ.det := by
      rw [Matrix.det_transpose]
      exact hJ k₀
    have hJx' : ∀ s s', ℓx (Im (xs s) - Ip (xs s)) s' = Jᵀ s' s := by
      intro s s'
      show ℓ (Im (cls (Sum.inr (Sum.inl (k₀, s)))) - Ip (cls (Sum.inr (Sum.inl (k₀, s)))))
        (Sum.inr (Sum.inl (k₀, s'))) = _
      rw [map_sub, Pi.sub_apply, hℓm', hℓp']
      exact hJx k₀ s s'
    have hpair : ∀ γ : FundamentalGroup ↥(cutOpen F L.carrier) u₀, ∃ Ψ : Additive (Abelianization (FundamentalGroup F x₀)) →+ ℤ,
        ∀ k, Ψ (ds k) = (lam k (FundamentalGroup.map
          ⟨Subtype.val, continuous_subtype_val⟩ u₀ γ)).toAdd := by
      intro γ
      obtain ⟨Ψ, hΨ1, -⟩ := hΨ γ
      exact ⟨Ψ, fun k => (hΨ1 _).trans (hlam k γ)⟩
    -- a relation among the classes of the components, with coefficients `1` or `-1`
    have hgen' : AddSubgroup.closure (Set.range xs ∪ ds '' {k₀}ᶜ) = ⊤ := hgen k₀
    obtain ⟨rr, hrr1, hd0⟩ := Alexander.exists_sum_zsmul_eq_zero_of_boundary_meridians φ hφ
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ u₀) hφU Ip Im huniv' xs ds k₀
      hgen' hannd ℓx Jᵀ hJ' hJx' lam hpair μ₀ hμ₀1 (fun k k' hk => hμ₀2 k' k hk.symm) hφμ
    -- the linking numbers of the components with a loop off the surface
    have hsum : ∀ γ : FundamentalGroup ↥(cutOpen F L.carrier) u₀,
        ∑ k, rr k * ℓ (Additive.ofMul (Abelianization.of γ)) (Sum.inr (Sum.inr k)) = 0 := by
      intro γ
      obtain ⟨Ψ, hΨ1, -⟩ := hΨ γ
      have h1 := congrArg Ψ hd0
      rw [map_sum, map_zero] at h1
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h1
      have e := map_zsmul Ψ (rr k) (ds k)
      rw [e, smul_eq_mul]
      exact congrArg _ (hΨ1 _).symm
    obtain ⟨γ, hγ⟩ := exists_eq_ofMul_abelianizationOf (Ip (ds k₀))
    have h3 : ∑ k, rr k * S' (Sum.inr (Sum.inr k)) (Sum.inr (Sum.inr k₀)) = 0 := by
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (hsum γ)
      rw [← hγ, hℓp']
    have heven : Even (∑ k, S' (Sum.inr (Sum.inr k)) (Sum.inr (Sum.inr k₀))) := by
      have h4 : ∑ k, S' (Sum.inr (Sum.inr k)) (Sum.inr (Sum.inr k₀)) =
          ∑ k, (1 - rr k) * S' (Sum.inr (Sum.inr k)) (Sum.inr (Sum.inr k₀)) := by
        refine Eq.trans (sub_zero _).symm ?_
        refine Eq.trans (congrArg _ h3.symm) ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [h4]
      refine Finset.even_sum _ fun k _ => ?_
      rcases hrr1 k with h | h <;> rw [h]
      · simp
      · exact ⟨S' (Sum.inr (Sum.inr k)) (Sum.inr (Sum.inr k₀)), by ring⟩
    -- the linking numbers in terms of the matrix and of the link
    have hself : S' (Sum.inr (Sum.inr k₀)) (Sum.inr (Sum.inr k₀)) =
        co (Sum.inr (Sum.inr k₀)) ⬝ᵥ S *ᵥ co (Sum.inr (Sum.inr k₀)) := by
      rw [hbil]
      show _ = ∑ i, co (Sum.inr (Sum.inr k₀)) i * (S *ᵥ co (Sum.inr (Sum.inr k₀))) i
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hrow]
      rfl
    have hother : ∀ k, k ≠ k₀ →
        S' (Sum.inr (Sum.inr k)) (Sum.inr (Sum.inr k₀)) = L.linkingNumber k₀ k := by
      intro k hk
      have hev := eventually_curveLinkingNumber_pushOff_component hF hint hedge hν hunit ho' hk
      obtain ⟨ε, hε1, hε2⟩ := (hS'.and hev).exists
      rw [hε1, L.linkingNumber_symm k₀ k, ← hε2]
      have e1 : (fun t : ℝ => (cv (Sum.inr (Sum.inr k)) (Circle.exp t) :
          EuclideanSpace ℝ (Fin 3))) = L k := funext (hdl k)
      have e2 : (fun t : ℝ => (cv (Sum.inr (Sum.inr k₀)) (Circle.exp t) :
          EuclideanSpace ℝ (Fin 3))) = L k₀ := funext (hdl k₀)
      rw [e1, e2]
    have hsplit : ∑ k, S' (Sum.inr (Sum.inr k)) (Sum.inr (Sum.inr k₀)) =
        co (Sum.inr (Sum.inr k₀)) ⬝ᵥ S *ᵥ co (Sum.inr (Sum.inr k₀)) +
          ∑ j, L.linkingNumber k₀ j := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀), hself,
        ← Finset.add_sum_erase Finset.univ (fun j => L.linkingNumber k₀ j) (Finset.mem_univ k₀),
        L.linkingNumber_self, zero_add]
      congr 1
      exact Finset.sum_congr rfl fun k hk => hother k (Finset.ne_of_mem_erase hk)
    rw [← hsplit]
    exact heven

/-- **The Seifert form on a boundary class, modulo `2`.**  Let `F` be a compact connected
oriented surface in `ℝ³` with oriented boundary the link `L` of `q + 1` components and positive
unit normal field `ν`.  Let `a i` be smooth closed curves of `F` whose classes `b i` form a basis
of the first homology of `F`, with matrix of linking numbers `S i j = lk (a i, a j⁺)`, and let
`γd k` be an element of the fundamental group of `F` that represents a closed curve running once
along the `k`-th component of `L`, with coordinates `x i` in the basis `b`.  Then
`∑ i j, x i * S i j * x j` plus the sum of the linking numbers of the `k`-th component of `L`
with the other components is even. -/
theorem even_boundary_form_add_linkingNumber {q : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (q + 1)}
    (h : IsSeifertMatrix.IsOrientedSurface L F ν) (x₀ : F) {r : ℕ} (a : Fin r → C(Circle, F))
    (hsm : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀))))
    (hb : ∀ i, ∃ g : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop g (a i) ∧
      b i = Additive.ofMul (Abelianization.of g))
    (S : Matrix (Fin r) (Fin r) ℤ)
    (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j,
      S i j = curveLinkingNumber (fun t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
        (IsSeifertMatrix.pushOff ν ε fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3))))
    (d : Fin (q + 1) → C(Circle, F)) (γd : Fin (q + 1) → FundamentalGroup F x₀)
    (hd : ∀ i t, (d i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = L i t)
    (hγd : ∀ i, FundamentalGroup.RepresentsLoop (γd i) (d i)) (k : Fin (q + 1)) :
    Even ((∑ i, ∑ j, b.repr (Additive.ofMul (Abelianization.of (γd k))) i * S i j *
      b.repr (Additive.ofMul (Abelianization.of (γd k))) j) + ∑ j, L.linkingNumber k j) := by
  choose g hrep hbg using hb
  obtain ⟨x, g₀, P, σ, hx, -, -, -, -, hev⟩ :=
    h.exists_boundary_coordinates x₀ a hsm b g hrep hbg S hS
  have h1 : ∑ i, ∑ j, b.repr (Additive.ofMul (Abelianization.of (γd k))) i * S i j *
      b.repr (Additive.ofMul (Abelianization.of (γd k))) j = x k ⬝ᵥ S *ᵥ x k := by
    show _ = ∑ i, x k i * ∑ j, S i j * x k j
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hx k (d k) (γd k) (hd k) (hγd k) i, hx k (d k) (γd k) (hd k) (hγd k) j, mul_assoc]
  rw [h1]
  exact hev k

end IsSeifertMatrix.IsOrientedSurface

/-- **The boundary classes in the coordinates of a Seifert matrix.**  Let `S` be a Seifert matrix
with `r` rows of a link `L` of `ℝ³` with `q + 1` components.  Then there are vectors `x k` in
`ℤ^r`, one for each component of `L` (the coordinates of the classes of the components in the
first homology of the Seifert surface), a number `g₀`, vectors `P s` indexed by
`Fin g₀ ⊕ Fin g₀` and signs `σ` such that `(S - Sᵀ) x k = 0` for every `k`, the numbers
`P sᵀ (S - Sᵀ) P s'` are the entries of the block matrix with blocks `0`, `σ`, `-σ`, `0`, the
vectors `P s` and `x k`, `k < q`, form a basis of `ℤ^r`, and `x kᵀ S x k` plus the sum of the
linking numbers of the `k`-th component with the other components is even. -/
theorem IsSeifertMatrix.exists_boundary_coordinates {q r : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (q + 1)} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix L S) :
    ∃ (x : Fin (q + 1) → Fin r → ℤ) (g₀ : ℕ) (P : Fin g₀ ⊕ Fin g₀ → Fin r → ℤ)
      (σ : Fin g₀ → ℤ),
      (∀ k, σ k = 1 ∨ σ k = -1) ∧
      (∀ k, (S - Sᵀ) *ᵥ x k = 0) ∧
      (∀ s s', P s ⬝ᵥ (S - Sᵀ) *ᵥ P s' =
        (Matrix.fromBlocks 0 (Matrix.diagonal σ) (-Matrix.diagonal σ) 0 :
          Matrix (Fin g₀ ⊕ Fin g₀) (Fin g₀ ⊕ Fin g₀) ℤ) s s') ∧
      (∃ bb : Module.Basis ((Fin g₀ ⊕ Fin g₀) ⊕ Fin q) ℤ (Fin r → ℤ),
        ∀ s, bb s = Sum.elim P (fun k => x k.castSucc) s) ∧
      ∀ k, Even (x k ⬝ᵥ S *ᵥ x k + ∑ j, L.linkingNumber k j) := by
  obtain ⟨F, ν, hsurf, x₀, a, b, hsm, hb, hSev⟩ := hS
  choose γ hγrep hγb using hb
  obtain ⟨x, g₀, P, σ, -, h1, h2, h3, h4, h5⟩ :=
    hsurf.exists_boundary_coordinates x₀ a hsm b γ hγrep hγb S hSev
  exact ⟨x, g₀, P, σ, h1, h2, h3, h4, h5⟩

end Knot
