/-
Geometric finiteness of a group of isometries combined along a tree.
-/
import Canon.Lemmas.Hyperbolic.OrientationSign
import Canon.Lemmas.Kleinian.GeometricallyFinite.Tree
import Canon.Lemmas.Kleinian.Gluing.Data

/-!
# Geometric finiteness of a combination by isometries

A representation of a group acting on a tree by isometries of hyperbolic space, which may reverse
the orientation, with discs along the tree, gives a combination along the tree for the group of
matrices of its orientation-preserving elements.  The edges fall into finitely many classes of
these elements and equal frontiers belong to one edge, so the combination theorem applies.

## Main results

* `Kleinian.radial_or_boundedParabolic_of_isometries`: the combination theorem for isometries.
-/

open Matrix KleinMaskitCombination
open scoped MatrixGroups

noncomputable section

namespace Kleinian

open Hyperbolic Hyperbolic.UpperHalfSpace

variable {V W : Type*} [Group W] [MulAction W V] {T : SimpleGraph V}
  {φ : W →* (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)} {D : V → V → Set (OnePoint ℂ)}

/-- An element maps the set of an edge onto that of its translate. -/
theorem sphereMap_image_eq_of_isTreePairing
    (hP : letI := sphereAction; IsTreePairing T φ D) (w : W) {x y : V} (h : T.Adj x y) :
    sphereMap (φ w) '' D x y = D (w • x) (w • y) := by
  let := sphereAction
  ext a
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact (hP.smul_mem_iff w h b).2 hb
  · intro ha
    refine ⟨sphereMap (φ w)⁻¹ a, (hP.smul_mem_iff w h _).1 ?_, sphereMap_apply_inv _ a⟩
    show sphereMap (φ w) _ ∈ _
    rwa [sphereMap_apply_inv]

/-- **Combination by isometries along a tree preserves geometric finiteness.**  Let the group of
matrices of a representation be discrete, let the discs of opposite edges be complementary and
connected, and let there be finitely many edges up to the group.  If the stabiliser of every disc
is geometrically finite on its frontier and every point left over at a vertex is radial or bounded
parabolic on that set for the stabiliser of the vertex, then every point of the sphere is radial
or bounded parabolic on the whole sphere. -/
theorem radial_or_boundedParabolic_of_isometries
    (hP : letI := sphereAction; IsTreePairing T φ D)
    [DiscreteTopology (φ.range.comap moebius)]
    (hconn : ∀ {a b}, T.Adj a b → IsConnected (D a b))
    (hcompl : ∀ {a b}, T.Adj a b → D b a = (closure (D a b))ᶜ)
    (hvertex : ∀ v a, (∀ y, T.Adj v y → a ∉ D v y) →
      IsRadialPoint (((MulAction.stabilizer W v).map φ).comap moebius) a ∨
        IsBoundedParabolicPoint (((MulAction.stabilizer W v).map φ).comap moebius)
          {b | ∀ y, T.Adj v y → b ∉ D v y} a)
    {E : Set (V × V)} (hE : E.Finite) (hadj : ∀ e ∈ E, T.Adj e.1 e.2)
    (hedge : ∀ x y, T.Adj x y → ∃ e ∈ E, ∃ w : W, w • e = (x, y))
    (hGF : ∀ x y, T.Adj x y → ∃ X, IsGeometricallyFiniteOn
      ((φ.range ⊓ Gluing.setStabiliser (D x y)).comap moebius) (frontier (D x y)) X)
    (a : OnePoint ℂ) :
    IsRadialPoint (φ.range.comap moebius) a ∨
      IsBoundedParabolicPoint (φ.range.comap moebius) Set.univ a := by
  classical
  let := sphereAction
  have himage : ∀ {γ : SL(2, ℂ)} {A : Set (OnePoint ℂ)},
      moebiusAtInfinity γ '' A = sphereMap (moebius γ) '' A := fun {γ A} =>
    Set.image_congr fun b _ => (sphereMap_moebius γ b).symm
  have hregular : ∀ {x y}, T.Adj x y → interior (closure (D x y)) = D x y := fun {x y} h => by
    rw [interior_eq_compl_closure_compl, ← hcompl h, ← hcompl h.symm]
  have hfrclos : ∀ {x y}, T.Adj x y → frontier (D x y) = closure (D x y) \ D x y := fun {x y} h =>
    (hP.isOpen h).frontier_eq
  have hfr : ∀ {x y}, T.Adj x y → frontier (D x y) = frontier (D y x) := fun {x y} h => by
    rw [hcompl h, frontier_compl, hfrclos h, frontier, closure_closure, hregular h]
  -- equal frontiers belong to one edge
  have hmult : ∀ J, {e : V × V | T.Adj e.1 e.2 ∧ frontier (D e.1 e.2) = J}.Finite := by
    intro J
    by_cases hne : ∃ x y, T.Adj x y ∧ frontier (D x y) = J
    swap
    · convert Set.finite_empty
      exact Set.eq_empty_iff_forall_notMem.2 fun e he => hne ⟨_, _, he⟩
    obtain ⟨x, y, hxy, rfl⟩ := hne
    refine ((Set.finite_singleton (y, x)).insert (x, y)).subset ?_
    rintro ⟨a, b⟩ ⟨hab, heq⟩
    have hsplit : ∀ {c d p q : V}, T.Adj c d → T.Adj p q →
        frontier (D c d) = frontier (D p q) → D c d ⊆ D p q ∨ D c d ⊆ D q p := by
      intro c d p q hcd hpq he
      refine (hconn hcd).isPreconnected.subset_or_subset (hP.isOpen hpq) (hP.isOpen hpq.symm)
        (hP.disjoint hpq) fun z hz => or_iff_not_imp_left.2 fun h1 => ?_
      rw [hcompl hpq]
      intro h2
      have hzf : z ∈ frontier (D p q) := hfrclos hpq ▸ ⟨h2, h1⟩
      rw [← he, hfrclos hcd] at hzf
      exact hzf.2 hz
    have hsame : ∀ {p q : V}, T.Adj p q → frontier (D a b) = frontier (D p q) →
        D a b ⊆ D p q → D a b = D p q := by
      intro p q hpq he hsub
      refine Set.Subset.antisymm hsub ((hsplit hpq hab he.symm).resolve_right fun h => ?_)
      obtain ⟨z, hz⟩ := hP.nonempty hab
      exact (hP.disjoint hab).notMem_of_mem_left hz (h (hsub hz))
    rcases hsplit hab hxy heq with h | h
    · obtain ⟨rfl, rfl⟩ := hP.eq_of_set_eq hxy hab (hsame hxy heq h)
      exact Or.inl rfl
    · obtain ⟨rfl, rfl⟩ := hP.eq_of_set_eq hxy.symm hab
        (hsame hxy.symm (heq.trans (hfr hxy)) h)
      exact Or.inr rfl
  -- two representatives for each class
  obtain ⟨R, hR, hreps⟩ : ∃ R : Set W, R.Finite ∧ ∀ w : W, ∃ r ∈ R,
      φ (w * r⁻¹) ∈ orientationPreserving := by
    by_cases h : ∃ r, φ r ∉ orientationPreserving
    · obtain ⟨r, hr⟩ := h
      refine ⟨{1, r}, (Set.finite_singleton r).insert 1, fun w => ?_⟩
      by_cases hw : φ w ∈ orientationPreserving
      · exact ⟨1, Set.mem_insert _ _, by simpa using hw⟩
      · refine ⟨r, Set.mem_insert_of_mem _ rfl, ?_⟩
        rw [map_mul, map_inv, mul_mem_orientationPreserving_iff, inv_mem_iff]
        exact iff_of_false hw hr
    · push Not at h
      exact ⟨{1}, Set.finite_singleton 1, fun w => ⟨1, rfl, by simpa using h w⟩⟩
  set E' : Set (V × V) := ⋃ r ∈ R, (fun e => r • e) '' E with hE'
  have hadj' : ∀ e ∈ E', T.Adj e.1 e.2 := by
    rintro _ he
    obtain ⟨r, -, e, he', rfl⟩ := Set.mem_iUnion₂.1 he
    exact hP.adj_smul r (hadj e he')
  choose X hX using fun e : V × V => fun he : T.Adj e.1 e.2 => hGF e.1 e.2 he
  refine radial_or_boundedParabolic_of_vertices (E := E')
    (Hv := fun v => ((MulAction.stabilizer W v).map φ).comap moebius)
    (H := fun e => (φ.range ⊓ Gluing.setStabiliser (D e.1 e.2)).comap moebius)
    (X := fun e => if he : T.Adj e.1 e.2 then X e he else ∅)
    hP hconn hfr (fun v => Subgroup.comap_mono (Subgroup.map_le_range _ _)) ?_ ?_ hvertex
    (hR.biUnion fun r _ => hE.image _) hadj' ?_ hmult
    (fun e _ => Subgroup.comap_mono inf_le_left) ?_ ?_ ?_ a
  · intro v γ hγ z hz
    obtain ⟨w, hwv : w • v = v, hw⟩ := hγ
    refine ⟨w • z, hwv ▸ hP.adj_smul w hz, ?_⟩
    rw [himage, ← hw, sphereMap_image_eq_of_isTreePairing hP w hz, hwv]
  · intro u v huv γ hγ hγD
    obtain ⟨w, hw⟩ := hγ
    rw [himage, ← hw, sphereMap_image_eq_of_isTreePairing hP w huv] at hγD
    exact ⟨w, (hP.eq_of_set_eq huv (hP.adj_smul w huv) hγD).2, hw⟩
  · intro x y hxy
    obtain ⟨e, he, w, hwe⟩ := hedge x y hxy
    obtain ⟨r, hr, hpres⟩ := hreps w
    obtain ⟨γ, hγ⟩ := hpres
    refine ⟨r • e, Set.mem_biUnion hr ⟨e, he, rfl⟩, γ, ⟨_, hγ.symm⟩, ?_⟩
    rw [himage, hγ, Prod.smul_fst, Prod.smul_snd,
      sphereMap_image_eq_of_isTreePairing hP _ (hP.adj_smul r (hadj e he)),
      mul_smul, mul_smul, inv_smul_smul, inv_smul_smul,
      ← Prod.smul_fst, ← Prod.smul_snd, hwe]
  · intro e _ h hh
    rw [himage]
    exact hh.2
  · intro e _ γ hγ hD
    exact ⟨hγ, himage.symm.trans hD⟩
  · intro e he
    simp only [dif_pos (hadj' e he)]
    exact hX e (hadj' e he)

end Kleinian
