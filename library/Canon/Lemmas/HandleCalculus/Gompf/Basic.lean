/-
Maps of closed four-manifolds which are standard over a set.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Basic

/-!
# Maps of closed four-manifolds which are standard over a set

A map of closed oriented four-manifolds is standard over a point of its target if exactly one point
lies over it and the map is a positive local diffeomorphism there.  It is standard over a set if it
is standard over all points of the set: then it identifies the part of its source over the set with
the set.  A continuous map that is standard over a set is so over a neighbourhood.

## Main definitions

* `HandleCalculus.Gompf.IsStandardAt`: standard over a point.
* `HandleCalculus.Gompf.IsStandardOver`: standard over a set.

## Main results

* `HandleCalculus.Gompf.isOpen_setOf_isStandardAt`: the points over which a continuous map is
  standard form an open set.
* `HandleCalculus.Gompf.IsStandardAt.of_comp`: the manifold is changed off the point.
* `HandleCalculus.Gompf.IsStandardOver.exists_inverse`: the inverse over an open set.
* `HandleCalculus.Gompf.IsStandardOver.equiv`: a map that is standard over all points.
-/

open Set Function Filter Topology
open HandleCalculus.Wall (ClosedFour equiv_of_diffeomorph)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {M M' N P : ClosedFour}

/-- The map `f` is standard over the point `q`: exactly one point lies over `q`, and `f` is a
positive local diffeomorphism there. -/
def IsStandardAt (f : M.carrier → N.carrier) (q : N.carrier) : Prop :=
  ∃ p, f ⁻¹' {q} = {p} ∧ IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f p ∧
    M.orientation.PreservesAt N.orientation f p

/-- The map `f` is standard over the set `A`: it is standard over all its points. -/
def IsStandardOver (f : M.carrier → N.carrier) (A : Set N.carrier) : Prop :=
  ∀ q ∈ A, IsStandardAt f q

variable {f : M.carrier → N.carrier} {q : N.carrier} {A B : Set N.carrier}

/-- The map `f` is standard over `A` exactly when it is a positive local diffeomorphism at the
points over `A`, one to one there, and has `A` in its range. -/
theorem isStandardOver_iff : IsStandardOver f A ↔
    (∀ p, f p ∈ A → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f p ∧
      M.orientation.PreservesAt N.orientation f p) ∧ InjOn f (f ⁻¹' A) ∧ A ⊆ range f := by
  refine ⟨fun h => ⟨fun p hp => ?_, fun p hp p' _ he => ?_, fun q hq => ?_⟩,
    fun ⟨h1, h2, h3⟩ q hq => ?_⟩
  · obtain ⟨p₀, h0, h1⟩ := h _ hp
    obtain rfl : p = p₀ := h0.subset (mem_singleton (f p))
    exact h1
  · obtain ⟨p₀, h0, -⟩ := h _ hp
    exact (h0.subset (mem_singleton (f p))).trans (h0.subset he.symm).symm
  · obtain ⟨p₀, h0, -⟩ := h _ hq
    exact ⟨p₀, h0.superset (mem_singleton p₀)⟩
  · obtain ⟨p, rfl⟩ := h3 hq
    exact ⟨p, Subset.antisymm (fun p' hp' => h2 (show f p' ∈ A from hp' ▸ hq) hq hp')
      (singleton_subset_iff.2 rfl), h1 p hq⟩

/-- A map is standard over the smaller set. -/
theorem IsStandardOver.mono (h : IsStandardOver f B) (hAB : A ⊆ B) : IsStandardOver f A :=
  fun q hq => h q (hAB hq)

/-- A map is standard over the union. -/
theorem IsStandardOver.union (h : IsStandardOver f A) (h' : IsStandardOver f B) :
    IsStandardOver f (A ∪ B) :=
  fun q hq => hq.elim (h q) (h' q)

/-- The map is a local diffeomorphism at a point over the set. -/
theorem IsStandardOver.isLocalDiffeomorphAt (h : IsStandardOver f A) {p : M.carrier}
    (hp : f p ∈ A) : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f p :=
  ((isStandardOver_iff.1 h).1 p hp).1

/-- The map preserves the orientation at a point over the set. -/
theorem IsStandardOver.preservesAt (h : IsStandardOver f A) {p : M.carrier} (hp : f p ∈ A) :
    M.orientation.PreservesAt N.orientation f p :=
  ((isStandardOver_iff.1 h).1 p hp).2

/-- The map is one to one over the set. -/
theorem IsStandardOver.injOn (h : IsStandardOver f A) : InjOn f (f ⁻¹' A) :=
  (isStandardOver_iff.1 h).2.1

/-- The points of the set are values. -/
theorem IsStandardOver.subset_range (h : IsStandardOver f A) : A ⊆ range f :=
  (isStandardOver_iff.1 h).2.2

/-- The identity is standard. -/
theorem isStandardOver_id (A : Set M.carrier) : IsStandardOver (M := M) id A := fun q _ =>
  ⟨q, preimage_id, (Diffeomorph.refl (𝓡∂ 4) M.carrier ∞).isLocalDiffeomorph q,
    M.orientation.preservesAt_id q⟩

/-- **The points over which a continuous map is standard form an open set.** -/
theorem isOpen_setOf_isStandardAt (hf : Continuous f) : IsOpen {q | IsStandardAt f q} := by
  refine isOpen_iff_mem_nhds.2 fun q ⟨p, hp, hd, ho⟩ => ?_
  obtain ⟨Φ, hpΦ, hΦ⟩ := id hd
  have hfp : f p = q := hp.superset (mem_singleton p)
  have hV : ∀ᶠ p' in 𝓝 p, p' ∈ Φ.source ∧ M.orientation.PreservesAt N.orientation f p' :=
    (Φ.open_source.eventually_mem hpΦ).and
      (ho.eventually (hd.contMDiffAt.of_le (by exact_mod_cast le_top)))
  obtain ⟨V, hVs, hVo, hpV⟩ := eventually_nhds_iff.1 hV
  have hC : (f '' Vᶜ)ᶜ ∈ 𝓝 q := by
    refine (hVo.isClosed_compl.isCompact.image hf).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨p', hp', he⟩
    exact hp' (mem_singleton_iff.1 (hp.subset he) ▸ hpV)
  have hV' : f '' V ∈ 𝓝 q := by
    have h1 : Φ '' V ∈ 𝓝 (Φ p) := Φ.toOpenPartialHomeomorph.image_mem_nhds hpΦ (hVo.mem_nhds hpV)
    rwa [← hΦ hpΦ, hfp, ← image_congr fun v hv => hΦ (hVs v hv).1] at h1
  filter_upwards [hC, hV'] with q' hq' ⟨p', hp', he⟩
  refine ⟨p', Subset.antisymm (fun r hr => ?_) (singleton_subset_iff.2 he),
    ⟨Φ, (hVs p' hp').1, hΦ⟩, (hVs p' hp').2⟩
  have hrV : r ∈ V := by_contra fun h => hq' ⟨r, h, hr⟩
  exact Φ.injOn (hVs r hrV).1 (hVs p' hp').1
    ((hΦ (hVs r hrV).1).symm.trans ((Eq.trans hr he.symm).trans (hΦ (hVs p' hp').1)))

/-- A continuous map that is standard over a set is standard over an open set about it. -/
theorem IsStandardOver.exists_isOpen (hf : Continuous f) (h : IsStandardOver f A) :
    ∃ U, IsOpen U ∧ A ⊆ U ∧ IsStandardOver f U :=
  ⟨_, isOpen_setOf_isStandardAt hf, h, fun _ hq => hq⟩

/-- **A change of the manifold off a point.**  Let `f` be standard over the point `q`, let `θ` be a
positive local diffeomorphism to another manifold at the points over `q`, and let `f'` be a map of
this manifold with `f' ∘ θ = f` near the points over `q`.  If no other point is sent to `q`, then
`f'` is standard over `q`. -/
theorem IsStandardAt.of_comp {θ : M.carrier → M'.carrier} {f' : M'.carrier → N.carrier}
    (h : IsStandardAt f q) (hθ : ∀ p, f p = q → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ θ p ∧
      M.orientation.PreservesAt M'.orientation θ p ∧ f' ∘ θ =ᶠ[𝓝 p] f)
    (hf' : ∀ p', f' p' = q → ∃ p, f p = q ∧ θ p = p') : IsStandardAt f' q := by
  obtain ⟨p, hp, hd, ho⟩ := h
  have hfp : f p = q := hp.superset (mem_singleton p)
  obtain ⟨h1, h2, h3⟩ := hθ p hfp
  have h4 : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f' (θ p) :=
    Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq h1 hd h3
  refine ⟨θ p, Subset.antisymm (fun p' hp' => ?_)
      (singleton_subset_iff.2 (h3.eq_of_nhds.trans hfp)),
    h4, Manifold.Orientation.PreservesAt.of_comp_right h2 (ho.congr_of_eventuallyEq h3.symm)
      (h4.mdifferentiableAt (by simp)) (h1.mdifferentiableAt (by simp))⟩
  obtain ⟨p₁, hp₁, rfl⟩ := hf' p' hp'
  rw [hp.subset hp₁]
  rfl

/-- A map that agrees with `f` near the point over `q` and sends no other point to `q` is standard
over `q` if `f` is so. -/
theorem IsStandardAt.congr {f' : M.carrier → N.carrier} (h : IsStandardAt f q)
    (h1 : ∀ p, f p = q → f' =ᶠ[𝓝 p] f) (h2 : ∀ p, f' p = q → f p = q) : IsStandardAt f' q :=
  h.of_comp (θ := id) (fun p hp => ⟨(Diffeomorph.refl (𝓡∂ 4) M.carrier ∞).isLocalDiffeomorph p,
    M.orientation.preservesAt_id p, h1 p hp⟩) fun p hp => ⟨p, h2 p hp, rfl⟩

/-- A composite of standard maps is standard. -/
theorem IsStandardOver.comp {g : N.carrier → P.carrier} {C : Set P.carrier}
    (hg : IsStandardOver g C) (hf : IsStandardOver f (g ⁻¹' C)) : IsStandardOver (g ∘ f) C := by
  intro r hr
  obtain ⟨q, hq, hd, ho⟩ := hg r hr
  have hgq : g q = r := hq.superset (mem_singleton q)
  obtain ⟨p, hp, hd', ho'⟩ := hf q (show g q ∈ C from hgq.symm ▸ hr)
  have hfp : f p = q := hp.superset (mem_singleton p)
  subst hfp
  exact ⟨p, by rw [preimage_comp, hq, hp], hd'.comp _ _ hd,
    ho.comp ho' (hd.mdifferentiableAt (by simp)) (hd'.mdifferentiableAt (by simp))⟩

/-- Over an open set over which a map is standard it has an inverse, which is a local
diffeomorphism. -/
theorem IsStandardOver.exists_inverse [Nonempty M.carrier] (h : IsStandardOver f A)
    (hA : IsOpen A) : ∃ g : N.carrier → M.carrier, (∀ q ∈ A, f (g q) = q) ∧
      (∀ p, f p ∈ A → g (f p) = p) ∧ ∀ q ∈ A, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ g q ∧
        N.orientation.PreservesAt M.orientation g q := by
  have hg : ∀ p, f p ∈ A → invFunOn f (f ⁻¹' A) (f p) = p := fun p hp =>
    h.injOn.leftInvOn_invFunOn hp
  refine ⟨invFunOn f (f ⁻¹' A), fun q hq => ?_, hg, fun q hq => ?_⟩
  · obtain ⟨p, rfl⟩ := h.subset_range hq
    rw [hg p hq]
  · obtain ⟨p, rfl⟩ := h.subset_range hq
    have hd := h.isLocalDiffeomorphAt hq
    have h1 : invFunOn f (f ⁻¹' A) ∘ f =ᶠ[𝓝 p] id :=
      (hd.contMDiffAt.continuousAt.eventually_mem (hA.mem_nhds hq)).mono hg
    have h2 : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ (invFunOn f (f ⁻¹' A)) (f p) :=
      Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq hd
        ((Diffeomorph.refl (𝓡∂ 4) M.carrier ∞).isLocalDiffeomorph p) h1
    exact ⟨h2, Manifold.Orientation.PreservesAt.of_comp_right (h.preservesAt hq)
      ((M.orientation.preservesAt_id p).congr_of_eventuallyEq h1.symm)
      (h2.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))⟩

/-- **A map that is standard over all points is an equivalence.** -/
theorem IsStandardOver.equiv (h : IsStandardOver f univ) : M.Equiv N := by
  have hl : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ f := fun p => h.isLocalDiffeomorphAt (mem_univ _)
  exact equiv_of_diffeomorph (hl.diffeomorphOfBijective
    ⟨injOn_univ.1 h.injOn, range_eq_univ.1 (univ_subset_iff.1 h.subset_range)⟩)
    fun p => h.preservesAt (mem_univ (f p))

end HandleCalculus.Gompf
