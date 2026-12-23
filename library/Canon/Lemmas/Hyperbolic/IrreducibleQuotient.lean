/-
Complete hyperbolic 3-manifolds are irreducible.
-/
import Canon.Lemmas.Manifold3.IrreducibleCovering
import Canon.Lemmas.Manifold3.IrreducibleEuclidean
import Canon.Lemmas.Hyperbolic.StructureTransport
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.PuncturedHalfSpace
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry
import Canon.Manifold3.Irreducible

/-!
# Complete hyperbolic 3-manifolds are irreducible

Let `X` be the orbit space of hyperbolic 3-space `H³` by a group `Γ` of isometries acting freely
and properly discontinuously, that is, a space with a `Hyperbolic.CompleteStructure`.  Every
bicollared 2-sphere of `X` bounds a 3-ball.

The bicollar lifts to `H³`, which is homeomorphic to `ℝ³`, so the lifted sphere bounds a ball by
Alexander's theorem.  The translates of this ball by the elements of `Γ` other than the identity
are disjoint from it: the boundary spheres are disjoint, so two of the balls are nested or
disjoint; and an element that maps the ball into itself has finite order, since the action is
properly discontinuous, so that it maps the ball onto itself and the boundary sphere onto itself,
which only the identity does.  Hence the projection embeds the ball in `X`.

## Main results

* `Manifold3.disjoint_closure_image_closure`: a domain whose boundary is moved off itself by a
  homeomorphism is moved off itself, closure included, unless the domain and its image are nested
  or cover the space.
* `Hyperbolic.CompleteStructure.exists_pow_eq_one_of_image_subset`: an element of the group that
  maps a bounded nonempty set into itself has finite order.
* `Hyperbolic.CompleteStructure.exists_ball_of_bicollar`: every bicollared 2-sphere of a Hausdorff
  space with a complete hyperbolic structure bounds a ball.
* `Hyperbolic.CompleteStructure.isIrreducible`: such a space is irreducible.
-/

open Topology Metric Set

namespace Manifold3

section Homeomorph

variable {E : Type*} [TopologicalSpace E]

/-- Let `D` be a connected open subset of a connected space whose boundary is contained in a
connected set `S`, and let `τ` be a homeomorphism of the space that moves `S` off itself.  If `D`
and `τ D` are not nested and do not cover the space, then `τ` moves the closure of `D` off
itself. -/
theorem disjoint_closure_image_closure [PreconnectedSpace E] (τ : E ≃ₜ E) {D S : Set E}
    (hD : IsOpen D) (hDc : IsPreconnected D) (hne : D.Nonempty) (hS : IsPreconnected S)
    (hSD : S ⊆ closure D) (hcl : closure D ⊆ D ∪ S) (hSS : Disjoint S (τ '' S))
    (huniv : D ∪ τ '' D ≠ univ) (h1 : ¬ D ⊆ τ '' D) (h2 : ¬ τ '' D ⊆ D) :
    Disjoint (closure D) (τ '' closure D) := by
  have hD' : IsOpen (τ '' D) := τ.isOpenMap _ hD
  have hD'c : IsPreconnected (τ '' D) := hDc.image τ τ.continuous.continuousOn
  have hS' : IsPreconnected (τ '' S) := hS.image τ τ.continuous.continuousOn
  have hcl' : closure (τ '' D) ⊆ τ '' D ∪ τ '' S := by
    rw [← τ.image_closure, ← image_union]
    exact image_mono hcl
  have hdisj : Disjoint D (τ '' D) := by
    rcases subset_or_subset_or_disjoint_of_closure_subset hD hD' hDc hD'c hS hS' hcl hcl' hSS
      hne huniv with h | h | h
    · exact absurd h h1
    · exact absurd h h2
    · exact h
  rw [Set.disjoint_left]
  rintro _ hx ⟨y, hy, rfl⟩
  have hτy : τ y ∈ closure (τ '' D) := by
    rw [← τ.image_closure]
    exact ⟨y, hy, rfl⟩
  rcases hcl hy with hyD | hyS
  · rcases hcl hx with h | h
    · exact Set.disjoint_left.1 hdisj h ⟨y, hyD, rfl⟩
    · obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 (hSD h) _ hD' ⟨y, hyD, rfl⟩
      exact Set.disjoint_left.1 hdisj hz2 hz1
  · rcases hcl hx with h | h
    · obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hτy _ hD h
      exact Set.disjoint_left.1 hdisj hz1 hz2
    · exact Set.disjoint_left.1 hSS h ⟨y, hyS, rfl⟩

end Homeomorph

end Manifold3

namespace Hyperbolic

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X]

/-- An element of the group of a complete hyperbolic structure that maps a bounded nonempty set
into itself has finite order: the powers of the element all move a closed ball around the set to
a ball meeting it, and only finitely many elements of the group do. -/
theorem exists_pow_eq_one_of_image_subset (S : CompleteStructure X)
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ S.Γ)
    {D : Set UpperHalfSpace} (hb : Bornology.IsBounded D) (hne : D.Nonempty)
    (h : g '' D ⊆ D) : ∃ k : ℕ, 0 < k ∧ g ^ k = 1 := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr⟩ := hb.subset_closedBall x
  have hpow : ∀ n : ℕ, (g ^ n) x ∈ D := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ']
      exact h ⟨_, ih, rfl⟩
  have hmem : ∀ n : ℕ, g ^ n ∈ {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace |
      γ ∈ S.Γ ∧ (γ '' closedBall x r ∩ closedBall x r).Nonempty} := fun n =>
    ⟨S.Γ.pow_mem hg n, (g ^ n) x, ⟨x, hr hx, rfl⟩, hr (hpow n)⟩
  obtain ⟨n, m, hnm, heq⟩ : ∃ n m : ℕ, n < m ∧ g ^ n = g ^ m := by
    by_contra hcon
    have hinj : Function.Injective fun n : ℕ => g ^ n := by
      intro a b hab
      rcases lt_trichotomy a b with h' | h' | h'
      · exact absurd ⟨a, b, h', hab⟩ hcon
      · exact h'
      · exact absurd ⟨b, a, h', hab.symm⟩ hcon
    exact (Set.infinite_range_of_injective hinj)
      ((S.properlyDiscontinuous x r).subset (range_subset_iff.2 hmem))
  refine ⟨m - n, Nat.sub_pos_of_lt hnm, ?_⟩
  have h1 : g ^ n * g ^ (m - n) = g ^ n * 1 := by
    rw [← pow_add, Nat.add_sub_cancel' hnm.le, mul_one, heq]
  exact mul_left_cancel h1

/-- An element of the group of a complete hyperbolic structure does not map a bounded domain `D`
into itself when it moves the boundary `T` of the domain off itself. -/
theorem not_image_subset (S : CompleteStructure X)
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ S.Γ)
    {D T : Set UpperHalfSpace} (hb : Bornology.IsBounded D) (hne : D.Nonempty) (hT : T.Nonempty)
    (hcl : closure D = D ∪ T) (hDT : Disjoint D T) (hTT : Disjoint T (g '' T)) :
    ¬ g '' D ⊆ D := by
  intro h
  obtain ⟨k, hk, hgk⟩ := S.exists_pow_eq_one_of_image_subset hg hb hne h
  have hpow : ∀ n : ℕ, (g ^ n) '' D ⊆ D := by
    intro n
    induction n with
    | zero =>
      rintro _ ⟨x, hx, rfl⟩
      simpa using hx
    | succ n ih =>
      rw [pow_succ']
      rintro _ ⟨x, hx, rfl⟩
      exact h ⟨_, ih ⟨x, hx, rfl⟩, rfl⟩
  have hsub : D ⊆ g '' D := by
    intro x hx
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have h1 : (g ^ (j + 1)) x = x := by
      rw [hgk]
      rfl
    rw [pow_succ'] at h1
    exact ⟨(g ^ j) x, hpow j ⟨x, hx, rfl⟩, h1⟩
  have heq : g '' D = D := subset_antisymm h hsub
  have hclo : g '' closure D = closure D := by
    have h1 := g.toHomeomorph.image_closure D
    rw [IsometryEquiv.coe_toHomeomorph] at h1
    rw [h1, heq]
  have hTeq : T = closure D \ D := by
    rw [hcl, union_sdiff_left, hDT.symm.sdiff_eq_left]
  have hT' : g '' T = T := by
    rw [hTeq, image_sdiff g.injective, hclo, heq]
  obtain ⟨t, ht⟩ := hT
  exact Set.disjoint_left.1 hTT ht (hT'.symm ▸ ht)

/-- Let `f` embed the closed unit ball in hyperbolic 3-space, with open image of the open ball.
An element of the group of a complete hyperbolic structure that moves the boundary sphere off
itself moves the whole ball off itself. -/
theorem disjoint_range_image_range (S : CompleteStructure X)
    {f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → UpperHalfSpace} (hf : IsEmbedding f)
    (hfo : IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}))
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ S.Γ)
    (hSg : Disjoint (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1})
      (g '' (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1}))) :
    Disjoint (range f) (g '' range f) := by
  have hfc : Continuous f := hf.continuous
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  set D := f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} with hDdef
  set T := f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} with hTdef
  have hrange : range f = D ∪ T := Manifold3.range_eq_image_union_image f
  have hcl : closure D ⊆ D ∪ T := by
    rw [← hrange]
    exact closure_minimal (image_subset_range _ _) (isCompact_range hfc).isClosed
  have hSD : T ⊆ closure D :=
    (image_subset_range _ _).trans (Manifold3.range_subset_closure_image hfc)
  have hcleq : closure D = D ∪ T := subset_antisymm hcl (union_subset subset_closure hSD)
  have hne : D.Nonempty := ⟨f ⟨0, by simp⟩, ⟨0, by simp⟩, by simp, rfl⟩
  have hTne : T.Nonempty :=
    ⟨f ⟨EuclideanSpace.single 0 1, by simp⟩, ⟨EuclideanSpace.single 0 1, by simp⟩, by simp, rfl⟩
  have hb : Bornology.IsBounded D :=
    (isCompact_range hfc).isBounded.subset (image_subset_range _ _)
  have hDT : Disjoint D T := by
    rw [hDdef, hTdef, Set.disjoint_image_iff hf.injective, Set.disjoint_left]
    intro x hx hx'
    exact (ne_of_lt hx) hx'
  have hK : IsCompact (range f ∪ g '' range f) :=
    (isCompact_range hfc).union ((isCompact_range hfc).image g.continuous)
  have huniv : D ∪ g.toHomeomorph '' D ≠ univ := by
    intro h
    refine hK.ne_univ (univ_subset_iff.1 ?_)
    rw [← h, hrange, IsometryEquiv.coe_toHomeomorph]
    exact union_subset_union subset_union_left (image_mono subset_union_left)
  have h2 : ¬ g.toHomeomorph '' D ⊆ D := by
    rw [IsometryEquiv.coe_toHomeomorph]
    exact S.not_image_subset hg hb hne hTne hcleq hDT hSg
  have h1 : ¬ D ⊆ g.toHomeomorph '' D := by
    rw [IsometryEquiv.coe_toHomeomorph]
    intro h
    refine S.not_image_subset (S.Γ.inv_mem hg) hb hne hTne hcleq hDT ?_ ?_
    · rw [Set.disjoint_left]
      rintro t ht ⟨s, hs, rfl⟩
      refine Set.disjoint_left.1 hSg hs ⟨_, ht, ?_⟩
      exact g.apply_symm_apply s
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, hz, rfl⟩ := h hx
      have : g⁻¹ (g z) = z := g.symm_apply_apply z
      rw [this]
      exact hz
  have hSS : Disjoint T (g.toHomeomorph '' T) := by
    rw [IsometryEquiv.coe_toHomeomorph]
    exact hSg
  have key := Manifold3.disjoint_closure_image_closure g.toHomeomorph hfo
    (Manifold3.isPreconnected_image_lt hfc) hne (Manifold3.isPreconnected_image_eq hfc) hSD hcl
    hSS huniv h1 h2
  rw [IsometryEquiv.coe_toHomeomorph, hcleq, ← hrange] at key
  exact key

/-- **Alexander's theorem in hyperbolic 3-space.**  Every bicollared 2-sphere of `H³` bounds a
ball, since `H³` is homeomorphic to `ℝ³`. -/
theorem exists_ball_of_bicollar_upperHalfSpace
    (c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → UpperHalfSpace) (hc : IsOpenEmbedding c) :
    ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → UpperHalfSpace, IsEmbedding f ∧
      IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) ∧
        f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = range fun s => c (s, 0) :=
  Manifold3.forall_bicollar_exists_ball_of_homeomorph
    ((EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.trans UpperHalfSpace.homeomorphPi.symm)
    (fun _ h => Manifold3.exists_ball_of_bicollar_euclidean h) c hc

/-- **Complete hyperbolic 3-manifolds are irreducible**, in terms of balls.  Let `X` be a
Hausdorff space with a complete hyperbolic structure, the orbit space of `H³` by a group acting
freely and properly discontinuously.  Every bicollared 2-sphere of `X` bounds a ball: its lift to
`H³` bounds a ball, and the projection embeds that ball. -/
theorem exists_ball_of_bicollar (S : CompleteStructure X) [T2Space X]
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → X} (hc : IsOpenEmbedding c) :
    ∃ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → X, IsEmbedding f ∧
      IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) ∧
        f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} = range fun s => c (s, 0) := by
  have hsc := Manifold3.simplyConnectedSpace_sphere_prod_real
  have hlpc := Manifold3.locallyPathConnectedSpace_sphere_prod_real
  have cov : IsCoveringMap S.proj := S.proj_isCoveringMap
  -- lift the bicollar
  let a₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ :=
    (⟨EuclideanSpace.single 0 1, by simp⟩, 0)
  obtain ⟨e₀, he₀⟩ := S.proj_isQuotientCoveringMap.surjective (c a₀)
  obtain ⟨c', ⟨-, hc'⟩, -⟩ :=
    cov.existsUnique_continuousMap_lifts ⟨c, hc.continuous⟩ a₀ e₀ he₀
  have hc'p : ∀ a, S.proj (c' a) = c a := fun a => congrFun hc' a
  have hc'inj : Function.Injective c' := fun a b hab =>
    hc.injective (by rw [← hc'p a, ← hc'p b, hab])
  have hc'emb : IsOpenEmbedding c' := by
    refine cov.isLocalHomeomorph.isOpenEmbedding_of_comp ?_ c'.continuous
    have : S.proj ∘ c' = c := hc'
    rw [this]
    exact hc
  -- the lifted sphere bounds a ball `f`
  obtain ⟨f, hf, hfo, hfS⟩ := exists_ball_of_bicollar_upperHalfSpace c' hc'emb
  have hfc : Continuous f := hf.continuous
  have : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  -- the elements of the group other than the identity move the closed ball off itself
  have hΓ : ∀ g ∈ S.Γ, g ≠ 1 → Disjoint (range f) (g '' range f) := by
    intro g hg hg1
    refine S.disjoint_range_image_range hf hfo hg ?_
    rw [hfS, Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨_, ⟨b, rfl⟩, hb⟩
    have hb' : g (c' (b, 0)) = c' (a, 0) := hb
    have h1 : S.proj (g (c' (b, 0))) = S.proj (c' (b, 0)) :=
      (S.proj_eq_iff_exists_mem.2 ⟨g, hg, rfl⟩).symm
    have h2 : c (a, 0) = c (b, 0) := by
      rw [← hc'p, ← hc'p, ← hb', h1]
    have h3 : a = b := (Prod.ext_iff.1 (hc.injective h2)).1
    rw [h3] at hb'
    exact hg1 (S.free g hg _ hb')
  have hinj : Function.Injective (S.proj ∘ f) := by
    intro x y hxy
    obtain ⟨g, hg, hgxy⟩ := S.proj_eq_iff_exists_mem.1 (show S.proj (f x) = S.proj (f y) from hxy)
    by_cases h1 : g = 1
    · rw [h1] at hgxy
      exact hf.injective hgxy
    · exact absurd ⟨f x, mem_range_self x, hgxy⟩
        (Set.disjoint_left.1 (hΓ g hg h1) (mem_range_self y))
  refine ⟨S.proj ∘ f, ?_, ?_, ?_⟩
  · exact (Continuous.isClosedEmbedding (cov.continuous.comp hfc) hinj).isEmbedding
  · rw [image_comp]
    exact cov.isLocalHomeomorph.isOpenMap _ hfo
  · rw [image_comp, hfS, ← range_comp]
    congr 1
    funext x
    exact hc'p (x, 0)

/-- **Complete hyperbolic 3-manifolds are irreducible.**  A Hausdorff space with a complete
hyperbolic structure is irreducible: every bicollared 2-sphere in it bounds a 3-ball. -/
theorem isIrreducible (S : CompleteStructure X) [T2Space X] : Manifold3.IsIrreducible X :=
  fun _ hc => S.exists_ball_of_bicollar hc

end CompleteStructure

end Hyperbolic
