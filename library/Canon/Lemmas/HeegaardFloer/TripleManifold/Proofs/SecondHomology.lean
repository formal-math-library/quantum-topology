/-
Two-cycles of the four-manifold of a Heegaard triple and their boundaries on the surface.
-/
import Canon.Lemmas.HeegaardFloer.TripleManifold.Proofs.CircleKernel
import Canon.Lemmas.HeegaardFloer.TripleManifold.Proofs.Domain
import Canon.Lemmas.HeegaardFloer.TripleManifold.SideCover

/-!
# Two-cycles of the four-manifold of a Heegaard triple

The four-manifold of a Heegaard triple consists of the product of the triangle and the surface and
of three pieces, one for each side, which move to handlebodies.  A two-cycle is homologous to a
chain of the surface over the last vertex, with boundary in given circles, closed by chains of the
pieces in which the circles bound.  This boundary is linear in the cycle, and a cycle bounds if its
boundary is zero.

## Main definitions

* `FloerAnalysis.TripleManifold.HasCircleBoundary h g ζ j`: the cycle `ζ` has the boundary
  `∑ j i k • g i k` on the surface.

## Main results

All names are in the namespace `FloerAnalysis.TripleManifold`.

* `IsSideCover.exists_hasCircleBoundary`: every two-cycle has such a boundary.
* `IsSideCover.exists_boundary_eq_sum`: the boundary of a cycle that misses a piece.
* `HasCircleBoundary.exists_boundary_eq`: a cycle with boundary zero bounds.
* `IsDomainCycle.hasCircleBoundary`: the two-cycles of a domain.
-/

open Set Topology Function AlgebraicTopology HeegaardFloer
open FloerTheory.AbsoluteGrading FloerTheory.CobordismDegree
open scoped unitInterval

noncomputable section

namespace FloerAnalysis.TripleManifold

variable {S : Type} [TopologicalSpace S] {d : ℕ} {ι : Fin 3 → S → Manifold3.handlebody d}
  {X : Type} [TopologicalSpace X] {h : Space ι ≃ₜ X} {U V : Fin 3 → Set X} {H : C(I × X, X)}

/-- The inclusion of the product of the triangle and the surface. -/
def baseIncl (h : Space ι ≃ₜ X) : C(part h ∅, X) := ⟨Subtype.val, continuous_subtype_val⟩

/-- A point of the product of the triangle and the surface. -/
theorem exists_base_eq (x : part h ∅) : ∃ q, base h q = x := by
  rcases x.2 with hx | hx
  · exact hx
  · obtain ⟨k, hk, -⟩ := mem_iUnion₂.1 hx
    exact (notMem_empty k hk).elim

/-- The product of the triangle and the surface moves in itself to the surface over the last
vertex. -/
theorem exists_fibre_homotopy [CompactSpace S] [T2Space X] [Nonempty S]
    (hι : ∀ i, Injective (ι i)) :
    ∃ (R : C(part h ∅, S)) (G : C(I × part h ∅, X)),
      (∀ (x : part h ∅) q, base h q = x → R x = q.2) ∧ (∀ z, G z ∈ part h ∅) ∧
        homotopySlice G 0 = baseIncl h ∧ homotopySlice G 1 = (edge h).comp R := by
  have : Nonempty X := ⟨edge h (Classical.arbitrary S)⟩
  obtain ⟨R, hR, hR₀⟩ := exists_fibreCoord h hι
  obtain ⟨K, hK, hK₀, -⟩ := exists_continuousOn_lift h hι ∅
    (f₀ := fun z => base h (toVertex 2 (z.1, z.2.1), z.2.2)) (f := fun _ _ => Classical.arbitrary X)
    (by fun_prop) (fun _ _ => by fun_prop) fun i hi => (notMem_empty i hi).elim
  refine ⟨⟨fun x => R x, hR.domRestrict⟩, ⟨fun z => K (z.1, z.2), hK.comp_continuous (by fun_prop)
    fun z => ⟨mem_univ _, z.2.2⟩⟩, fun x q hq => (congrArg R hq.symm).trans (hR₀ q), fun z => ?_,
    ContinuousMap.ext fun x => ?_, ContinuousMap.ext fun x => ?_⟩
  · obtain ⟨q, hq⟩ := exists_base_eq z.2
    show K (z.1, z.2) ∈ part h ∅
    rw [← hq, hK₀]
    exact Or.inl (mem_range_self _)
  · obtain ⟨q, hq⟩ := exists_base_eq x
    show K (0, x) = x
    rw [← hq, hK₀, toVertex_zero]
  · obtain ⟨q, hq⟩ := exists_base_eq x
    show K (1, x) = edge h (R x)
    rw [← hq, hK₀, hR₀]
    exact congrArg (fun t => base h (t, q.2)) (Subtype.ext (toVertex_one 2 _))

/-- The chains between the chains of the product and their images over the last vertex. -/
theorem exists_fibre_operator [CompactSpace S] [T2Space X] [Nonempty S]
    (hι : ∀ i, Injective (ι i)) :
    ∃ (R : C(part h ∅, S)) (P : singularChain (part h ∅) 1 →ₗ[ℤ] singularChain X 2),
      (∀ (x : part h ∅) q, base h q = x → R x = q.2) ∧
        (∀ c, P c ∈ singularChainsIn X (part h ∅) 2) ∧
        (∀ c, singularChainBoundary _ 1 c = 0 → singularChainBoundary X 2 (P c) =
          singularChainPush 1 (edge h) (singularChainPush 1 R c) -
            singularChainPush 1 (baseIncl h) c) ∧
        ∀ c, ∃ E, singularChainBoundary X 3 E =
          singularChainPush 2 (edge h) (singularChainPush 2 R c) -
            singularChainPush 2 (baseIncl h) c - P (singularChainBoundary _ 2 c) := by
  obtain ⟨R, G, hR, hGm, hG0, hG1⟩ := exists_fibre_homotopy (h := h) hι
  refine ⟨R, prismOperator G 1, hR, fun c => ?_, fun c hc => ?_, fun c => ⟨prismOperator G 2 c, ?_⟩⟩
  · exact prismOperator_mem_singularChainsIn G 1 (S := univ) (fun x _ s => hGm (s, x))
      ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _)
  · have h1 := singularChainBoundary_prismOperator_succ G 0 c
    rw [show singularChainBoundary _ (0 + 1) c = 0 from hc, map_zero, sub_zero, hG0, hG1,
      singularChainPush_comp] at h1
    exact h1
  · have h1 := singularChainBoundary_prismOperator_succ G 1 c
    rw [hG0, hG1, singularChainPush_comp] at h1
    exact h1

/-- The surface over the last vertex lies in every part. -/
theorem edge_mem_part (J : Set (Fin 3)) (p : S) : edge h p ∈ part h J :=
  Or.inl ⟨(⟨vertex 2, vertex_mem 2⟩, p), rfl⟩

/-- The boundary on the surface of a chain in the piece of a side bounds in the handlebody. -/
theorem exists_handlebody_chain [CompactSpace S] [T2Space X] [Nonempty S]
    (hι : ∀ i, IsEmbedding (ι i)) {R : C(part h ∅, S)}
    (hR : ∀ (x : part h ∅) q, base h q = x → R x = q.2) {i : Fin 3} {q : singularChain X 2}
    (hq : q ∈ singularChainsIn X (part h {i}) 2) {y : singularChain (part h ∅) 1}
    (hy : singularChainPush 1 (baseIncl h) y = singularChainBoundary X 2 q) :
    ∃ w, singularChainBoundary (Manifold3.handlebody d) 2 w =
      singularChainPush 1 ⟨ι i, (hι i).continuous⟩ (singularChainPush 1 R y) := by
  obtain ⟨F, hF, hF₀, -⟩ := exists_retraction h hι i
  let v : C(part h {i}, X) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨q, rfl⟩ : ∃ q', singularChainPush 2 v q' = q := hq
  let k : C(part h ∅, part h {i}) := .inclusion (part_mono (empty_subset _))
  have h2 : singularChainBoundary _ 2 q = singularChainPush 1 k y := by
    refine singularChainPush_injective _ (f := v) Subtype.val_injective ?_
    rw [← singularChainBoundary_singularChainPush, ← hy, ← singularChainPush_comp]
    rfl
  refine ⟨singularChainPush 2
    (⟨fun x => F x, hF.domRestrict⟩ : C(part h {i}, Manifold3.handlebody d)) q, ?_⟩
  rw [singularChainBoundary_singularChainPush, h2, ← singularChainPush_comp,
    ← singularChainPush_comp]
  refine congrArg (singularChainPush 1 · y) (ContinuousMap.ext fun x => ?_)
  obtain ⟨r, hr⟩ := exists_base_eq x
  show F x = ι i (R x)
  rw [hR x r hr, ← hr, hF₀]

/-- The two-cycle `ζ` is homologous to a chain of the surface over the last vertex, with the
boundary `∑ j i k • g i k`, closed by chains in the pieces of the sides. -/
def HasCircleBoundary (h : Space ι ≃ₜ X) (g : Fin 3 → Fin d → C(Circle, S)) (ζ : singularChain X 2)
    (j : Fin 3 → Fin d → ℤ) : Prop :=
  ∃ (p : singularChain S 2) (u : Fin 3 → singularChain X 2) (e : singularChain X 3),
    singularChainBoundary S 2 p = ∑ i, ∑ k, j i k • loopChain (g i k) ∧
      (∀ i, u i ∈ singularChainsIn X (part h {i}) 2) ∧
      (∀ i, singularChainBoundary X 2 (u i) = ∑ k, j i k • loopChain ((edge h).comp (g i k))) ∧
      ζ = singularChainPush 2 (edge h) p - ∑ i, u i + singularChainBoundary X 3 e

/-- Such a chain is a cycle. -/
theorem HasCircleBoundary.boundary_eq_zero {g : Fin 3 → Fin d → C(Circle, S)}
    {ζ : singularChain X 2} {j : Fin 3 → Fin d → ℤ} (hj : HasCircleBoundary h g ζ j) :
    singularChainBoundary X 2 ζ = 0 := by
  obtain ⟨p, u, e, hp, -, hd, rfl⟩ := hj
  rw [map_add, map_sub, map_sum, singularChainBoundary_singularChainBoundary, add_zero,
    singularChainBoundary_singularChainPush, hp, map_sum, Finset.sum_congr rfl fun i _ => hd i,
    sub_eq_zero]
  exact Finset.sum_congr rfl fun i _ => IsCobordismMap.singularChainPush_sum_loopChain _ _ _

/-- **A two-cycle is made of a chain of the surface** with boundary in the circles and of chains in
the pieces of the sides, when the one-cycles of the surface that bound in the handlebodies are
combinations of the circles. -/
theorem IsSideCover.exists_hasCircleBoundary [CompactSpace S] [T2Space X] [Nonempty S]
    (hc : IsSideCover h U V H) (hι : ∀ i, IsEmbedding (ι i)) {g : Fin 3 → Fin d → C(Circle, S)}
    (hg : ∀ i (γ : singularChain S 1) (w : singularChain (Manifold3.handlebody d) 2),
      singularChainBoundary S 1 γ = 0 →
        singularChainBoundary _ 2 w = singularChainPush 1 ⟨ι i, (hι i).continuous⟩ γ →
          ∃ (j : Fin d → ℤ) (v : singularChain S 2),
            γ = ∑ k, j k • loopChain (g i k) + singularChainBoundary S 2 v)
    {ζ : singularChain X 2} (hζ : singularChainBoundary X 2 ζ = 0) :
    ∃ j, HasCircleBoundary h g ζ j := by
  obtain ⟨q, a, e, hq, hdq, ha, hζe⟩ := hc.exists_eq_sum_add hζ
  obtain ⟨R, P, hR, hPm, hP1, hP2⟩ := exists_fibre_operator (h := h) fun i => (hι i).injective
  have hv : Injective (baseIncl h) := Subtype.val_injective
  obtain ⟨a, rfl⟩ : ∃ a', singularChainPush 2 (baseIncl h) a' = a := ha
  have hy : ∀ i, ∃ y, singularChainPush 1 (baseIncl h) y = singularChainBoundary X 2 (q i) := hdq
  choose y hy using hy
  -- the boundaries in the product
  have hda : singularChainBoundary _ 2 a = -∑ i, y i := by
    refine singularChainPush_injective _ hv ?_
    have h1 := congrArg (singularChainBoundary X 2) hζe
    rw [hζ, map_add, map_add, map_sum, singularChainBoundary_singularChainBoundary, add_zero,
      singularChainBoundary_singularChainPush] at h1
    rw [map_neg, map_sum, Finset.sum_congr rfl fun i _ => hy i]
    exact (neg_eq_of_add_eq_zero_right h1.symm).symm
  have hdy : ∀ i, singularChainBoundary _ 1 (y i) = 0 := fun i => by
    refine singularChainPush_injective _ hv ?_
    rw [← singularChainBoundary_singularChainPush, hy, map_zero]
    exact singularChainBoundary_singularChainBoundary 0 (q i)
  -- the boundaries on the surface
  have hγ : ∀ i, ∃ (j : Fin d → ℤ) (v : singularChain S 2), singularChainPush 1 R (y i) =
      ∑ k, j k • loopChain (g i k) + singularChainBoundary S 2 v := fun i => by
    obtain ⟨w, hw⟩ := exists_handlebody_chain hι hR (hq i) (hy i)
    exact hg i _ w (by rw [singularChainBoundary_singularChainPush, hdy, map_zero]) hw
  choose j w hw using hγ
  obtain ⟨E, hE⟩ := hP2 a
  rw [hda, map_neg, map_sum, sub_neg_eq_add] at hE
  refine ⟨-j, singularChainPush 2 R a + ∑ i, w i,
    fun i => singularChainPush 2 (edge h) (w i) - q i - P (y i), e - E, ?_, fun i => ?_,
    fun i => ?_, ?_⟩
  · rw [map_add, singularChainBoundary_singularChainPush, hda, map_neg, map_sum, map_sum,
      Finset.sum_congr rfl fun i _ => hw i, Finset.sum_add_distrib]
    simp
  · have h1 : singularChainPush 2 (edge h) (w i) ∈ singularChainsIn X (part h {i}) 2 :=
      singularChainPush_mem_singularChainsIn_of_forall 2 (edge h) (edge_mem_part {i}) (w i)
    have h2 : P (y i) ∈ singularChainsIn X (part h {i}) 2 :=
      singularChainsIn_mono (part_mono (empty_subset {i})) 2 (hPm (y i))
    exact Submodule.sub_mem _ (Submodule.sub_mem _ h1 (hq i)) h2
  · rw [map_sub, map_sub, hP1 _ (hdy i), hy, singularChainBoundary_singularChainPush, hw, map_add,
      IsCobordismMap.singularChainPush_sum_loopChain]
    simp
  · rw [map_sub, hE, hζe, map_add, map_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    abel

/-- **The two-cycles of a piece bound**: the piece moves to a handlebody. -/
theorem exists_boundary_eq_of_mem_part [CompactSpace S] [Nonempty S] [T2Space X]
    (hι : ∀ i, IsEmbedding (ι i)) {i : Fin 3} {b : singularChain X 2}
    (hb : b ∈ singularChainsIn X (part h {i}) 2) (hd : singularChainBoundary X 2 b = 0) :
    ∃ e, singularChainBoundary X 3 e = b := by
  let v : C(part h {i}, X) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨b, rfl⟩ : ∃ b', singularChainPush 2 v b' = b := hb
  have hd' : singularChainBoundary (part h {i}) 2 b = 0 := by
    refine singularChainPush_injective _ (f := v) Subtype.val_injective ?_
    rw [← singularChainBoundary_singularChainPush, hd, map_zero]
  have hi : i ≠ i + 1 := by omega
  have : Nonempty X := ⟨edge h (Classical.arbitrary S)⟩
  obtain ⟨K, hK, hK', hK₀, hKi⟩ := exists_contraction (h := h) (fun i => (hι i).injective) (i + 1)
  obtain ⟨F, hF, hF₀, hFi⟩ := exists_retraction h hι i
  have hsub : part h {i} ⊆ part h {i + 1}ᶜ := part_mono (singleton_subset_iff.2 hi)
  let G : C(I × part h {i}, X) := ⟨fun z => K (z.1, z.2), hK.comp_continuous (by fun_prop)
    fun z => ⟨mem_univ _, hsub z.2.2⟩⟩
  let F' : C(part h {i}, Manifold3.handlebody d) := ⟨fun x => F x, hF.domRestrict⟩
  have h1 : homotopySlice G 1 = (slice h (vertexSide hi)).comp F' := ContinuousMap.ext fun x => by
    obtain ⟨x, hx⟩ := x
    rcases hx with ⟨q, rfl⟩ | hx
    · exact (hK₀ q).trans ((slice_apply h (vertexSide hi) _).symm.trans
        (congrArg (slice h (vertexSide hi)) (hF₀ q).symm))
    · obtain ⟨k, rfl, q, rfl⟩ := mem_iUnion₂.1 hx
      exact (hKi hi q).trans (congrArg (slice h (vertexSide hi)) (hFi q).symm)
  have h0 : homotopySlice G 0 = v := ContinuousMap.ext fun x => (hK' x (hsub x.2)).1
  obtain ⟨w, hw⟩ := exists_boundary_eq_of_subsingleton_homology 1
    (Manifold3.subsingleton_homology_of_homeomorph_handlebody le_rfl (Homeomorph.refl _))
    (c := singularChainPush 2 F' b)
    (by rw [singularChainBoundary_singularChainPush, hd', map_zero])
  have h2 := singularChainBoundary_prismOperator_succ G 1 b
  rw [show singularChainBoundary _ (1 + 1) b = 0 from hd', map_zero, sub_zero, h0, h1,
    singularChainPush_comp] at h2
  refine ⟨singularChainPush 3 (slice h (vertexSide hi)) w - prismOperator G 2 b, ?_⟩
  rw [map_sub, singularChainBoundary_singularChainPush,
    show singularChainBoundary _ 3 w = _ from hw]
  exact (congrArg (_ - ·) h2).trans (sub_sub_cancel _ _)

variable {g : Fin 3 → Fin d → C(Circle, S)} {ζ ζ' : singularChain X 2} {j j' : Fin 3 → Fin d → ℤ}

/-- The boundaries are linear in the cycle. -/
theorem HasCircleBoundary.combination (m m' : ℤ) (hζ : HasCircleBoundary h g ζ j)
    (hζ' : HasCircleBoundary h g ζ' j') :
    HasCircleBoundary h g (m • ζ + m' • ζ') (m • j + m' • j') := by
  obtain ⟨p, u, e, hp, hu, hd, rfl⟩ := hζ
  obtain ⟨p', u', e', hp', hu', hd', rfl⟩ := hζ'
  have hsum : ∀ (f : Fin d → singularChain X 1) (x y : Fin d → ℤ),
      ∑ k, (m • x + m' • y) k • f k = m • ∑ k, x k • f k + m' • ∑ k, y k • f k := fun f x y => by
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_smul, mul_smul]
  refine ⟨m • p + m' • p', m • u + m' • u', m • e + m' • e', ?_, fun i => ?_, fun i => ?_, ?_⟩
  · rw [map_add, map_smul, map_smul, hp, hp']
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      add_smul, mul_smul]
  · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hu i)) (Submodule.smul_mem _ _ (hu' i))
  · refine (hsum _ (j i) (j' i)).symm ▸ ?_
    rw [← hd, ← hd', ← map_smul, ← map_smul, ← map_add]
    rfl
  · simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib,
      ← Finset.smul_sum, smul_add, smul_sub]
    abel

/-- **A cycle off the piece of a side** has a boundary in the circles of this side which bounds on
the surface. -/
theorem IsSideCover.exists_boundary_eq_sum [CompactSpace S] [T2Space X] [Nonempty S]
    (hc : IsSideCover h U V H) (hι : ∀ i, IsEmbedding (ι i)) (hj : HasCircleBoundary h g ζ j)
    {i : Fin 3} (hζ : ζ ∈ singularChainsIn X (part h {i}ᶜ) 2) :
    ∃ v, singularChainBoundary S 2 v = ∑ k, j i k • loopChain (g i k) := by
  classical
  obtain ⟨p, u, e, -, hu, hd, hζe⟩ := hj
  obtain ⟨R, P, hR, -⟩ := exists_fibre_operator (h := h) fun i => (hι i).injective
  let f : C(S, part h ∅) := ⟨fun p => ⟨edge h p, edge_mem_part ∅ p⟩, by fun_prop⟩
  have hRf : R.comp f = ContinuousMap.id S := ContinuousMap.ext fun p => hR (f p) _ rfl
  have hdu : singularChainBoundary X 2 (u i) = singularChainPush 1 (baseIncl h)
      (∑ k, j i k • loopChain (f.comp (g i k))) := by
    rw [hd, IsCobordismMap.singularChainPush_sum_loopChain]
    rfl
  obtain ⟨b, hb', hb⟩ := hc.exists_boundary_eq (i := i) (u := u i)
    (v := ∑ k ∈ Finset.univ.erase i, u k + ζ - singularChainPush 2 (edge h) p) (hu i)
    (Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sum_mem _ fun k hk => singularChainsIn_mono
      (part_mono (singleton_subset_iff.2 (Finset.ne_of_mem_erase hk))) 2 (hu k)) hζ)
        (singularChainPush_mem_singularChainsIn_of_forall 2 (edge h) (edge_mem_part _) p))
    (hdu ▸ ⟨_, rfl⟩) (w := e) (by
      rw [← add_sub_assoc, ← add_assoc, Finset.add_sum_erase _ _ (Finset.mem_univ i), hζe]
      abel)
  obtain ⟨b, rfl⟩ : ∃ b', singularChainPush 2 (baseIncl h) b' = b := hb'
  rw [hdu, singularChainBoundary_singularChainPush] at hb
  refine ⟨singularChainPush 2 R b, ?_⟩
  rw [singularChainBoundary_singularChainPush,
    show singularChainBoundary _ 2 b = _ from singularChainPush_injective _
      (f := baseIncl h) Subtype.val_injective hb]
  refine (IsCobordismMap.singularChainPush_sum_loopChain R (j i) fun k => f.comp (g i k)).trans
    (Finset.sum_congr rfl fun k _ => ?_)
  rw [← ContinuousMap.comp_assoc, hRf, ContinuousMap.id_comp]

/-- **A cycle without boundary in the circles bounds.** -/
theorem HasCircleBoundary.exists_boundary_eq [CompactSpace S] [T2Space X] [Nonempty S]
    (hι : ∀ i, IsEmbedding (ι i)) (hζ : HasCircleBoundary h g ζ 0) :
    ∃ e, singularChainBoundary X 3 e = ζ := by
  obtain ⟨p, u, e, hp, hu, hd, rfl⟩ := hζ
  have h0 : ∀ f : Fin d → singularChain X 1,
      ∑ k, (0 : Fin 3 → Fin d → ℤ) 0 k • f k = 0 := fun f => by simp
  obtain ⟨a, ha⟩ := exists_boundary_eq_of_mem_part hι (i := 0)
    (singularChainPush_mem_singularChainsIn_of_forall 2 (edge h) (edge_mem_part _) p)
    (by rw [singularChainBoundary_singularChainPush, hp]; simp)
  choose b hb using fun i => exists_boundary_eq_of_mem_part hι (hu i) ((hd i).trans (h0 _))
  exact ⟨a - ∑ i, b i + e, by
    rw [map_add, map_sub, map_sum, ha, Finset.sum_congr rfl fun i _ => hb i]⟩

/-- A chain of the product closed by chains in the pieces has a boundary in the circles. -/
theorem hasCircleBoundary_of_level [CompactSpace S] [T2Space X] [Nonempty S]
    (hι : ∀ i, IsEmbedding (ι i)) (t : Fin 3 → triangle) {p : singularChain X 2}
    (hp : p ∈ singularChainsIn X (part h ∅) 2) {u : Fin 3 → singularChain X 2}
    (hu : ∀ i, u i ∈ singularChainsIn X (part h {i}) 2)
    (hd : ∀ i, singularChainBoundary X 2 (u i) =
      ∑ k, j i k • loopChain ((level h (t i)).comp (g i k)))
    (hpd : singularChainBoundary X 2 p = ∑ i, singularChainBoundary X 2 (u i)) :
    HasCircleBoundary h g (p - ∑ i, u i) j := by
  obtain ⟨R, P, hR, hPm, hP1, hP2⟩ := exists_fibre_operator (h := h) fun i => (hι i).injective
  obtain ⟨p, rfl⟩ : ∃ p', singularChainPush 2 (baseIncl h) p' = p := hp
  have hl : ∀ i p, level h (t i) p ∈ part h ∅ := fun i p => Or.inl ⟨(t i, p), rfl⟩
  let f : Fin 3 → C(S, part h ∅) := fun i => ⟨fun p => ⟨level h (t i) p, hl i p⟩, by fun_prop⟩
  have hRf : ∀ i, R.comp (f i) = ContinuousMap.id S := fun i =>
    ContinuousMap.ext fun p => hR (f i p) _ rfl
  let y : Fin 3 → singularChain (part h ∅) 1 := fun i => ∑ k, j i k • loopChain ((f i).comp (g i k))
  have hy : ∀ i, singularChainPush 1 (baseIncl h) (y i) = singularChainBoundary X 2 (u i) :=
    fun i => by
      rw [hd]
      exact IsCobordismMap.singularChainPush_sum_loopChain _ _ _
  have hRy : ∀ i, singularChainPush 1 R (y i) = ∑ k, j i k • loopChain (g i k) := fun i =>
    (IsCobordismMap.singularChainPush_sum_loopChain R (j i) fun k => (f i).comp (g i k)).trans
      (Finset.sum_congr rfl fun k _ => by
        rw [← ContinuousMap.comp_assoc, hRf, ContinuousMap.id_comp])
  have hdy : ∀ i, singularChainBoundary _ 1 (y i) = 0 := fun i => by
    rw [map_sum]
    exact Finset.sum_eq_zero fun k _ => by rw [map_smul, singularChainBoundary_loopChain, smul_zero]
  have hdp : singularChainBoundary _ 2 p = ∑ i, y i := by
    refine singularChainPush_injective _ (f := baseIncl h) Subtype.val_injective ?_
    rw [← singularChainBoundary_singularChainPush, hpd, map_sum]
    exact Finset.sum_congr rfl fun i _ => (hy i).symm
  obtain ⟨E, hE⟩ := hP2 p
  rw [hdp, map_sum] at hE
  refine ⟨singularChainPush 2 R p, fun i => u i + P (y i), -E, ?_, fun i => ?_, fun i => ?_, ?_⟩
  · rw [singularChainBoundary_singularChainPush, hdp, map_sum]
    exact Finset.sum_congr rfl fun i _ => hRy i
  · exact Submodule.add_mem _ (hu i) (singularChainsIn_mono (part_mono (empty_subset _)) 2 (hPm _))
  · rw [map_add, hP1 _ (hdy i), hy, hRy, add_sub_cancel]
    exact IsCobordismMap.singularChainPush_sum_loopChain _ _ _
  · rw [map_neg, hE, Finset.sum_add_distrib]
    abel

/-- **The two-cycles of a domain** have its boundary in the circles. -/
theorem IsDomainCycle.hasCircleBoundary [ChartedSpace (EuclideanHalfSpace 4) X] [CompactSpace S]
    [Nonempty S] [T2Space X] (hι : ∀ i, IsEmbedding (ι i)) {j : Fin 3 → Fin d → ℤ}
    (hζ : IsDomainCycle h (fun k => g 0 k) (fun k => g 1 k) (fun k => g 2 k) (j 0) (j 1) (j 2) ζ) :
    HasCircleBoundary h g ζ j := by
  obtain ⟨t₀, t₁, t₂, p, hp, u, hu, v, hv, w, hw, hud, hvd, hwd, hpd, rfl⟩ := hζ
  have hs : ∀ {g : Fin d → C(Circle, S)} {j : Fin d → ℤ} {t : triangle} {x : singularChain X 1},
      IsCobordismMap.IsCurveSum (fun i => level h t ∘ g i) j x →
        x = ∑ k, j k • loopChain ((level h t).comp (g k)) := fun {g j t x} hx =>
    hx.eq (IsCobordismMap.isCurveSum_sum (fun k => (level h t).comp (g k)) j)
  have key := hasCircleBoundary_of_level hι (g := g) (j := j) ![t₀, t₁, t₂]
    (singularChainsIn_mono subset_union_left 2 hp) (u := ![u, v, w])
    (fun i => by
      fin_cases i
      exacts [hu, hv, hw])
    (fun i => by
      fin_cases i
      exacts [hs hud, hs hvd, hs hwd])
    (by
      rw [hpd, Fin.sum_univ_three, map_add, map_add]
      rfl)
  rwa [Fin.sum_univ_three] at key

end FloerAnalysis.TripleManifold
