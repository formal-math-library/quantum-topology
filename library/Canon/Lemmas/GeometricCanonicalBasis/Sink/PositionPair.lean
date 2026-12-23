import Canon.Lemmas.GeometricCanonicalBasis.Sink.PositionMatrix

/-!
# Flags in position to the image at a sink

Let `i` be a sink of a graph. A flag `f` of graded subbundles that is stable under a family of
representations defines a second one, `g`, with twice as many steps: the sums and intersections of
its steps with the image of the representation at `i`. The flags `f` that belong to the same `g`
form an affine space.
-/

universe u

open CategoryTheory AlgebraicGeometry Module

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {m : ℕ} {d : I → ℕ}
  {w : Fin m → I → ℕ} {v : Fin (m + m) → I → ℕ} {i : I} {T T' Y : Scheme.{u}}

variable (i) in
/-- The middle step of the flag is the image of the representation at the vertex `i`, and everything
at the other vertices. -/
def IsSinkFlag (g : T ⟶ flagScheme out inn k d v) : Prop :=
  ∀ j t, (flagPoint g j).step t m = columnSpan (sinkMatrix i (g ≫ flagMap out inn k d v) j) t

/-- After a change of the base the middle step is still the image of the representation. -/
theorem IsSinkFlag.comp {g : T ⟶ flagScheme out inn k d v} (h : IsSinkFlag i g) (a : T' ⟶ T) :
    IsSinkFlag i (a ≫ g) := by
  intro j t
  rw [flagPoint_comp, BundleFlag.step_pullback, h, ← columnSpan_map, ← sinkMatrix_comp,
    Category.assoc]

variable (i) in
/-- The flag `g` consists of the sums and intersections of the steps of the flag `f` with the image
of the representation at the vertex `i`. -/
structure IsPositionPair (f : T ⟶ flagScheme out inn k d w) (g : T ⟶ flagScheme out inn k d v) :
    Prop where
  comp_flagMap : f ≫ flagMap out inn k d w = g ≫ flagMap out inn k d v
  inPosition (j : I) : (flagPoint f j).InPosition (flagPoint g j)
  isSinkFlag : IsSinkFlag i g

namespace IsPositionPair

variable {f : T ⟶ flagScheme out inn k d w} {g g' : T ⟶ flagScheme out inn k d v}

/-- The flag of the sums and intersections is compatible with a change of the base. -/
theorem comp (h : IsPositionPair i f g) (a : T' ⟶ T) : IsPositionPair i (a ≫ f) (a ≫ g) where
  comp_flagMap := by rw [Category.assoc, h.comp_flagMap, Category.assoc]
  inPosition j := by
    rw [flagPoint_comp, flagPoint_comp]
    exact (h.inPosition j).pullback a
  isSinkFlag := h.isSinkFlag.comp a

/-- The flag of the sums and intersections is unique. -/
theorem eq (hv : ∀ r j, v (Fin.castAdd m r) j + v (Fin.natAdd m r) j = w r j)
    (h : IsPositionPair i f g) (h' : IsPositionPair i f g') : g = g' :=
  hom_flagScheme_ext (h.comp_flagMap.symm.trans h'.comp_flagMap) fun j =>
    (h.inPosition j).eq (fun r => hv r j) (h'.inPosition j) fun t => by
      rw [h.isSinkFlag, h'.isSinkFlag, ← h.comp_flagMap, ← h'.comp_flagMap]

end IsPositionPair

/-- On a reduced scheme the sums and intersections form a flag if the dimensions of the sums are
constant. -/
theorem exists_isPositionPair [IsReduced T] [Finite Ω]
    (hv : ∀ r j, v (Fin.castAdd m r) j + v (Fin.natAdd m r) j = w r j)
    (f : T ⟶ flagScheme out inn k d w) (hf : ∀ j t (r : ℕ),
      (flagPoint f j).joinRank (sinkMatrix i (f ≫ flagMap out inn k d w) j) r t +
        ∑ s : Fin m, (if s.1 < r then v (Fin.castAdd m s) j else 0) = d j) :
    ∃ g : T ⟶ flagScheme out inn k d v, IsPositionPair i f g := by
  choose W hW hW' using fun j => exists_inPosition_of_joinRank (μ' := fun r => v r j)
    (fun r => hv r j) (flagPoint f j) _ (hf j)
  have hs : IsStableFlag (f ≫ flagMap out inn k d w) W := by
    intro t r h u hu
    rw [← BundleFlag.step_val] at hu ⊢
    rcases le_total r.1 m with hr | hr
    · refine (W (inn h)).step_antitone t hr ?_
      rw [hW']
      exact mulVec_mem_columnSpan_sinkMatrix h u
    · obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hr
      rw [hs] at hu ⊢
      refine (hW (inn h)).inf_le (fun r => hv r _) t s
        ⟨isStableFlag_flagPoint f t _ h u ((hW (out h)).step_add_le t s hu), ?_⟩
      rw [hW']
      exact mulVec_mem_columnSpan_sinkMatrix h u
  obtain ⟨g, hg, hg'⟩ := hs.exists_flagPoint_eq
  refine ⟨g, hg.symm, fun j => ?_, fun j t => ?_⟩
  · rw [hg']
    exact hW j
  · rw [hg', hg]
    exact hW' j t

variable (v) in
/-- The index set of the coordinates of the flags with given sums and intersections. -/
abbrev PositionCoord : Type u := Σ j : I, PositionIndex fun r => v r j

/-- The flags `f` with given sums and intersections `g` form, locally, an affine space. -/
theorem exists_affineSpace_isPositionPair
    (hv : ∀ r j, v (Fin.castAdd m r) j + v (Fin.natAdd m r) j = w r j) (hi : ∀ h, out h ≠ i)
    {g : Y ⟶ flagScheme out inn k d v} (hg : IsSinkFlag i g) (y : Y) :
    ∃ (U : Y.Opens) (_ : y ∈ U) (f : 𝔸(PositionCoord v; U) ⟶ flagScheme out inn k d w),
      IsPositionPair i f ((𝔸(PositionCoord v; U) ↘ U) ≫ U.ι ≫ g) ∧
      ∀ ⦃T : Scheme.{u}⦄ (a : T ⟶ flagScheme out inn k d w) (s : T ⟶ U),
        IsPositionPair i a (s ≫ U.ι ≫ g) →
          ∃! t : T ⟶ 𝔸(PositionCoord v; U), t ≫ f = a ∧ t ≫ (𝔸(PositionCoord v; U) ↘ U) = s := by
  obtain ⟨U, hy, G, G', hG⟩ := exists_isAdapted (flagPoint g) y
  have hG' {T : Scheme.{u}} (s : T ⟶ U) (j : I) : (flagPoint (s ≫ U.ι ≫ g) j).IsAdapted
      ((G j).map s.appTop) ((G' j).map s.appTop) := by
    rw [flagPoint_comp, flagPoint_comp]
    exact (hG j).pullback s
  let π := 𝔸(PositionCoord v; U) ↘ U.toScheme
  choose V hV hV' using fun j => BundleFlag.exists_inPosition (fun r => hv r j) (hG' π j)
    fun x => AffineSpace.coord U.toScheme (⟨j, x⟩ : PositionCoord v)
  have hg' : IsSinkFlag i (π ≫ U.ι ≫ g) := (hg.comp U.ι).comp π
  have hs : IsStableFlag ((π ≫ U.ι ≫ g) ≫ flagMap out inn k d v) V := by
    intro t r h u hu
    rw [← BundleFlag.step_val] at hu ⊢
    refine (hV (inn h)).step_add_le t r (isStableFlag_flagPoint (π ≫ U.ι ≫ g) t _ h u
      ((hV (out h)).inf_le (fun r => hv r _) t r ⟨hu, ?_⟩))
    rw [hg', columnSpan_sinkMatrix_of_ne (hi h)]
    trivial
  obtain ⟨f, hf, hf'⟩ := hs.exists_flagPoint_eq
  have key {T : Scheme.{u}} (t : T ⟶ 𝔸(PositionCoord v; U)) (j : I) :
      (flagPoint (t ≫ f) j).HasCoordinates ((G j).map (t ≫ π).appTop)
        fun x => t.appTop (AffineSpace.coord U.toScheme (⟨j, x⟩ : PositionCoord v)) := by
    rw [flagPoint_comp, hf', Scheme.Hom.comp_appTop]
    exact (hV' j).pullback t
  refine ⟨U, hy, f, ⟨hf, fun j => by rw [hf']; exact hV j, hg'⟩, fun T a s h => ?_⟩
  choose C hC hC' using fun j => (h.inPosition j).existsUnique (fun r => hv r j) (hG' s j)
  refine ⟨AffineSpace.homOfVector s fun x => C x.1 x.2,
    ⟨hom_flagScheme_ext ?_ fun j => BundleFlag.ext_step fun t r => ?_,
      AffineSpace.homOfVector_over _ _⟩, ?_⟩
  · rw [Category.assoc, hf, h.comp_flagMap]
    simp only [← Category.assoc]
    rw [AffineSpace.homOfVector_over]
  · have e := key (AffineSpace.homOfVector s fun x => C x.1 x.2) j
    rw [AffineSpace.homOfVector_over] at e
    simp only [AffineSpace.homOfVector_appTop_coord] at e
    exact (e t r).trans (hC j t r).symm
  · rintro t ⟨ht, ht'⟩
    refine AffineSpace.hom_ext (ht'.trans (AffineSpace.homOfVector_over _ _).symm) fun x => ?_
    have e := key t x.1
    rw [ht, ht'] at e
    rw [AffineSpace.homOfVector_appTop_coord]
    exact congrFun (hC' x.1 _ e) x.2

end ComparisonTheorems.GeometricCanonicalBasis
