/-
Homomorphisms from finitely presented groups to a fundamental group factor through compact pieces.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.VanKampen
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Finitely presented groups map to compact pieces

A loop, and a homotopy of loops, has a compact image.  Hence a homomorphism from a finitely
presented group to the fundamental group of a space `X` factors through the fundamental group of
a compact subset of `X`: choose a loop for each generator and a homotopy to the constant loop for
each relator, and take the union of their images.

## Main results

* `FundamentalGroup.exists_lift_subtype_of_isCompact`: a homomorphism from a free group of
  finite rank to `π₁ (X, x)` which kills finitely many relators lifts to the fundamental group of
  a compact subset of `X`, killing the relators.
* `FundamentalGroup.exists_lift_of_forall_isCompact_subset_range`: the same for a family of
  compact spaces mapping injectively to a Hausdorff space `X`, such that every compact subset of
  `X` lies in one of the images.
-/

open Set unitInterval

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Two paths in a subspace `s` are homotopic in `s` as soon as the paths they trace in `X` are
homotopic by a homotopy all of whose points lie in `s`. -/
theorem Path.Homotopic.of_subtype_val {s : Set X} {a b : s} {p q : Path a b} {a' b' : X}
    {p' q' : Path a' b'} (H : Path.Homotopy p' q') (hp : ∀ t, (p t : X) = p' t)
    (hq : ∀ t, (q t : X) = q' t) (hH : ∀ t, H t ∈ s) : p.Homotopic q :=
  ⟨{ toFun := fun t => ⟨H t, hH t⟩
     continuous_toFun := H.continuous.subtype_mk hH
     map_zero_left := fun t => Subtype.ext ((H.apply_zero t).trans (hp t).symm)
     map_one_left := fun t => Subtype.ext ((H.apply_one t).trans (hq t).symm)
     prop' := fun t u hu => Subtype.ext ((H.prop' t u hu).trans (hp u).symm) }⟩

namespace FundamentalGroup

/-- The map induced by `g` with a prescribed base point, after the map induced by `f`, is the
map induced by the composite. -/
theorem mapOfEq_map {f : C(X, Y)} {g : C(Y, Z)} {k : C(X, Z)} (h : g.comp f = k) (x : X)
    (hx : g (f x) = k x) (p : FundamentalGroup X x) :
    mapOfEq g hx (map f x p) = map k x p := by
  subst h
  rw [map_comp_apply]
  show (CategoryTheory.eqToIso (rfl : FundamentalGroupoid.mk (g (f x)) =
    FundamentalGroupoid.mk (g (f x)))).conj (map g (f x) (map f x p)) = _
  rw [CategoryTheory.eqToIso_refl, CategoryTheory.Iso.refl_conj]

/-- **Finitely presented groups map to compact subsets.**  Every homomorphism `φ` from a free
group of finite rank to `π₁ (X, x)` which kills finitely many relators lifts to a homomorphism to
the fundamental group of a compact subset of `X` which kills the relators. -/
theorem exists_lift_subtype_of_isCompact (x : X) {k : ℕ} (R : Finset (FreeGroup (Fin k)))
    (φ : FreeGroup (Fin k) →* FundamentalGroup X x) (hφ : ∀ r ∈ R, φ r = 1) :
    ∃ (K : Set X) (_ : IsCompact K) (hx : x ∈ K)
      (ψ : FreeGroup (Fin k) →* FundamentalGroup K ⟨x, hx⟩),
      (∀ r ∈ R, ψ r = 1) ∧
        ∀ g, map (⟨Subtype.val, continuous_subtype_val⟩ : C(K, X)) ⟨x, hx⟩ (ψ g) = φ g := by
  -- loops for the generators, and the compact set they trace
  choose γ hγ using fun i : Fin k =>
    Path.Homotopic.Quotient.mk_surjective (toPath (φ (FreeGroup.of i)))
  set K₀ : Set X := {x} ∪ ⋃ i, range (γ i)
  have hK₀ : IsCompact K₀ :=
    isCompact_singleton.union (isCompact_iUnion fun i => isCompact_range (γ i).continuous)
  have hx₀ : x ∈ K₀ := Or.inl rfl
  have hγ₀ : ∀ i t, γ i t ∈ K₀ := fun i t => Or.inr (mem_iUnion.2 ⟨i, mem_range_self t⟩)
  let ψ₀ : FreeGroup (Fin k) →* FundamentalGroup K₀ ⟨x, hx₀⟩ :=
    FreeGroup.lift fun i => fromPath (Path.Homotopic.Quotient.mk ((γ i).subtypeMk (hγ₀ i)))
  have hψ₀ : ∀ g,
      map (⟨Subtype.val, continuous_subtype_val⟩ : C(K₀, X)) ⟨x, hx₀⟩ (ψ₀ g) = φ g := by
    have h1 : (map (⟨Subtype.val, continuous_subtype_val⟩ : C(K₀, X)) ⟨x, hx₀⟩).comp ψ₀ = φ := by
      ext i
      rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      exact hγ i
    exact fun g => DFunLike.congr_fun h1 g
  -- each relator dies in every subset which contains a null homotopy of it
  have key : ∀ r ∈ R, ∃ S : Set X, IsCompact S ∧ ∀ (K : Set X) (hK : K₀ ⊆ K), S ⊆ K →
      map (ContinuousMap.inclusion hK) ⟨x, hx₀⟩ (ψ₀ r) = 1 := by
    intro r hr
    obtain ⟨δ, hδ⟩ := Path.Homotopic.Quotient.mk_surjective (toPath (ψ₀ r))
    have h1 : (δ.map continuous_subtype_val).Homotopic (Path.refl x) := by
      apply Path.Homotopic.Quotient.exact
      have h2 : map (⟨Subtype.val, continuous_subtype_val⟩ : C(K₀, X)) ⟨x, hx₀⟩
          (fromPath (Path.Homotopic.Quotient.mk δ)) = 1 := by
        rw [hδ, ← hφ r hr]
        exact hψ₀ r
      exact h2
    obtain ⟨H⟩ := h1
    refine ⟨range H, isCompact_range H.continuous, fun K hK hS => ?_⟩
    have h3 : (δ.map (ContinuousMap.inclusion hK).continuous).Homotopic
        (Path.refl (⟨x, hK hx₀⟩ : K)) :=
      Path.Homotopic.of_subtype_val H (fun _ => rfl) (fun _ => rfl)
        fun t => hS (mem_range_self t)
    show map (ContinuousMap.inclusion hK) ⟨x, hx₀⟩ (fromPath (toPath (ψ₀ r))) = 1
    rw [← hδ]
    exact Path.Homotopic.Quotient.eq.2 h3
  choose! S hS hSK using key
  have hK : K₀ ⊆ K₀ ∪ ⋃ r ∈ R, S r := subset_union_left
  refine ⟨K₀ ∪ ⋃ r ∈ R, S r, hK₀.union (R.isCompact_biUnion fun r hr => hS r hr), hK hx₀,
    (map (ContinuousMap.inclusion hK) ⟨x, hx₀⟩).comp ψ₀, fun r hr => ?_, fun g => ?_⟩
  · exact hSK r hr _ hK (subset_union_of_subset_right (subset_biUnion_of_mem hr) _)
  · exact (map_comp_apply _ _ _ _).symm.trans (hψ₀ g)

/-- **Finitely presented groups map to compact pieces.**  Let the compact spaces `W a` map
injectively and continuously to the Hausdorff space `X`, every compact subset of `X` lying in
one of the images.  Then every homomorphism `φ` from a free group of finite rank to
`π₁ (X, x)` which kills finitely many relators lifts to a homomorphism to `π₁ (W a, w)`, for
some `a` and `w` over `x`, which kills the relators. -/
theorem exists_lift_of_forall_isCompact_subset_range [T2Space X] {ι : Type*} {W : ι → Type*}
    [∀ a, TopologicalSpace (W a)] [∀ a, CompactSpace (W a)] (j : ∀ a, C(W a, X))
    (hj : ∀ a, Function.Injective (j a))
    (hcov : ∀ K : Set X, IsCompact K → ∃ a, K ⊆ range (j a)) (x : X) {k : ℕ}
    (R : Finset (FreeGroup (Fin k))) (φ : FreeGroup (Fin k) →* FundamentalGroup X x)
    (hφ : ∀ r ∈ R, φ r = 1) :
    ∃ (a : ι) (w : W a) (hw : j a w = x) (φ' : FreeGroup (Fin k) →* FundamentalGroup (W a) w),
      (∀ r ∈ R, φ' r = 1) ∧ ∀ g, FundamentalGroup.mapOfEq (j a) hw (φ' g) = φ g := by
  obtain ⟨K, hK, hx, ψ, hψR, hψ⟩ := exists_lift_subtype_of_isCompact x R φ hφ
  obtain ⟨a, ha⟩ := hcov K hK
  -- the inverse of `j a` on its image is continuous
  have hemb : Topology.IsEmbedding (j a) :=
    ((j a).continuous.isClosedEmbedding (hj a)).isEmbedding
  let s : C(K, W a) :=
    ⟨fun y => hemb.toHomeomorph.symm (inclusion ha y),
      hemb.toHomeomorph.symm.continuous.comp (continuous_inclusion ha)⟩
  have hs : (j a).comp s = ⟨Subtype.val, continuous_subtype_val⟩ := by
    ext y
    exact congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply (inclusion ha y))
  have hw : j a (s ⟨x, hx⟩) = x := congrArg (fun f : C(K, X) => f ⟨x, hx⟩) hs
  refine ⟨a, s ⟨x, hx⟩, hw, (map s ⟨x, hx⟩).comp ψ, fun r hr => ?_, fun g => ?_⟩
  · rw [MonoidHom.comp_apply, hψR r hr, map_one]
  · exact (mapOfEq_map hs ⟨x, hx⟩ hw (ψ g)).trans (hψ g)

end FundamentalGroup
