/-
Cutting a two-sided spanning surface along a plane near which it is flat.
-/
import Canon.Lemmas.Knot.SpanSum.Glue
import Canon.Lemmas.Knot.Spanning

/-!
# Cutting and pasting surfaces along a flat slab

Let `A` and `B` be two surfaces of `ℝ³` which agree with the flat unit disc of the plane `z = 0`
in a slab `|x - c| < δ`.  Then the part of `A` in the half-space `x ≤ c` and the part of `B` in
the half-space `x ≥ c` fit together, along the chord of the disc in the plane `x = c`, to a
surface of the same kind: it has the flattening charts, it is compact and connected when `A` and
`B` are, and it carries a continuous field of unit normals when `A` and `B` do.

Taking for one of the two surfaces the flat disc itself, a surface `F` that is flat in such a
slab is cut into two: its left part closed by the right part of the disc, and its right part
closed by the left part of the disc.  The classes of maps to the circle on `F` are the pairs of
classes on the two pieces.

## Main statements

* `Knot.isSurface_union_of_flat_slab`: the union of the two parts has the flattening charts.
* `Knot.isConnected_inter_le_of_flat_slab`, `Knot.isConnected_inter_ge_of_flat_slab`: each part
  of a connected closed surface that is flat in the slab is connected.
* `Knot.IsUnitNormal.of_forall_exists_isOpen`: being a field of unit normals is a local
  condition.
* `Knot.IsUnitNormal.exists_eq_smul_single_of_flat_slab`: a field of unit normals is vertical
  with a constant sign on the flat slab.
* `Knot.exists_isUnitNormal_union_of_flat_slab`: the union of the two parts has a continuous
  field of unit normals.
* `Knot.nonempty_linearEquiv_H1_cut`: the Bruschlinsky group of a compact set that is flat in the
  slab is the product of those of its two cuts.
* `Knot.IsSpanning.union_of_flat_slab`: two spanning surfaces that are flat in the slab are
  pasted to a spanning surface.
* `Knot.IsSpanning.cut`: a spanning surface that is flat in the slab is cut into two spanning
  surfaces, and its Bruschlinsky group is the product of theirs.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

/-! ### The union of a left part and a right part -/

section Union

variable {A B D : Set (EuclideanSpace ℝ (Fin 3))} {c δ : ℝ}

/-- On the left of the plane `x = c` the union of the left part of `A` and the right part of `B`
is `A`. -/
theorem inter_lt_eq_union_inter (A B : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ) :
    A ∩ {q | q 0 < c} = (A ∩ {q | q 0 ≤ c} ∪ B ∩ {q | c ≤ q 0}) ∩ {q | q 0 < c} := by
  ext x
  simp only [mem_inter_iff, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨hxA, hx⟩
    exact ⟨Or.inl ⟨hxA, hx.le⟩, hx⟩
  · rintro ⟨⟨hxA, -⟩ | ⟨-, hx'⟩, hx⟩
    · exact ⟨hxA, hx⟩
    · linarith

/-- On the right of the plane `x = c` the union of the left part of `A` and the right part of
`B` is `B`. -/
theorem inter_gt_eq_union_inter (A B : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ) :
    B ∩ {q | c < q 0} = (A ∩ {q | q 0 ≤ c} ∪ B ∩ {q | c ≤ q 0}) ∩ {q | c < q 0} := by
  ext x
  simp only [mem_inter_iff, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨hxB, hx⟩
    exact ⟨Or.inr ⟨hxB, hx.le⟩, hx⟩
  · rintro ⟨⟨-, hx'⟩ | ⟨hxB, -⟩, hx⟩
    · linarith
    · exact ⟨hxB, hx⟩

/-- If `A` and `B` agree with `D` in the slab `|x - c| < δ`, so does the union of the left part
of `A` and the right part of `B`. -/
theorem union_inter_abs_lt_eq (hA : A ∩ {q | |q 0 - c| < δ} = D ∩ {q | |q 0 - c| < δ})
    (hB : B ∩ {q | |q 0 - c| < δ} = D ∩ {q | |q 0 - c| < δ}) :
    (A ∩ {q | q 0 ≤ c} ∪ B ∩ {q | c ≤ q 0}) ∩ {q | |q 0 - c| < δ} =
      D ∩ {q | |q 0 - c| < δ} := by
  ext x
  constructor
  · rintro ⟨⟨hxA, -⟩ | ⟨hxB, -⟩, hx⟩
    · have h : x ∈ A ∩ {q | |q 0 - c| < δ} := ⟨hxA, hx⟩
      rw [hA] at h
      exact h
    · have h : x ∈ B ∩ {q | |q 0 - c| < δ} := ⟨hxB, hx⟩
      rw [hB] at h
      exact h
  · rintro ⟨hxD, hx⟩
    refine ⟨?_, hx⟩
    rcases le_total (x 0) c with h | h
    · have hx' : x ∈ A ∩ {q | |q 0 - c| < δ} := by
        rw [hA]
        exact ⟨hxD, hx⟩
      exact Or.inl ⟨hx'.1, h⟩
    · have hx' : x ∈ B ∩ {q | |q 0 - c| < δ} := by
        rw [hB]
        exact ⟨hxD, hx⟩
      exact Or.inr ⟨hx'.1, h⟩

/-- A set which agrees with `D` in the slab `|x - c| < δ` contains, of the points of that slab,
exactly those of `D`. -/
theorem mem_iff_of_inter_abs_lt_eq (hA : A ∩ {q | |q 0 - c| < δ} = D ∩ {q | |q 0 - c| < δ})
    {x : EuclideanSpace ℝ (Fin 3)} (hx : |x 0 - c| < δ) : x ∈ A ↔ x ∈ D := by
  constructor
  · intro hxA
    have h : x ∈ A ∩ {q | |q 0 - c| < δ} := ⟨hxA, hx⟩
    rw [hA] at h
    exact h.1
  · intro hxD
    have h : x ∈ A ∩ {q | |q 0 - c| < δ} := by
      rw [hA]
      exact ⟨hxD, hx⟩
    exact h.1

end Union

/-! ### The charts of the union -/

/-- **The union of a left part and a right part is a smooth surface.**  Let `A` and `B` be
smooth surfaces of `ℝ³` with boundary curves `CA` and `CB`, both of which agree with the flat
unit disc of the plane `z = 0` in the slab `|x - c| < δ`.  Then the union of the part of `A` in
`x ≤ c` and the part of `B` in `x ≥ c` is a smooth surface whose boundary curve is the union of
the corresponding parts of `CA` and `CB`: near each of its points off that curve it is a smooth
surface without boundary, and near each point of the curve a smooth surface with that boundary
curve. -/
theorem isSurface_union_of_flat_slab {A B CA CB : Set (EuclideanSpace ℝ (Fin 3))} {c δ : ℝ}
    (hintA : ∀ p ∈ A \ CA, IsSurfaceAt A p) (hedgeA : ∀ p ∈ CA, IsSurfaceWithEdgeAt A CA p)
    (hintB : ∀ p ∈ B \ CB, IsSurfaceAt B p) (hedgeB : ∀ p ∈ CB, IsSurfaceWithEdgeAt B CB p)
    (hδ : 0 < δ) (hA : A ∩ {q | |q 0 - c| < δ} = planeDisc ∩ {q | |q 0 - c| < δ})
    (hB : B ∩ {q | |q 0 - c| < δ} = planeDisc ∩ {q | |q 0 - c| < δ}) :
    (∀ p ∈ (A ∩ {q | q 0 ≤ c} ∪ B ∩ {q | c ≤ q 0}) \ (CA ∩ {q | q 0 ≤ c} ∪ CB ∩ {q | c ≤ q 0}),
      IsSurfaceAt (A ∩ {q | q 0 ≤ c} ∪ B ∩ {q | c ≤ q 0}) p) ∧
    ∀ p ∈ CA ∩ {q | q 0 ≤ c} ∪ CB ∩ {q | c ≤ q 0},
      IsSurfaceWithEdgeAt (A ∩ {q | q 0 ≤ c} ∪ B ∩ {q | c ≤ q 0})
        (CA ∩ {q | q 0 ≤ c} ∪ CB ∩ {q | c ≤ q 0}) p := by
  set G : Set (EuclideanSpace ℝ (Fin 3)) := A ∩ {q | q 0 ≤ c} ∪ B ∩ {q | c ≤ q 0} with hG
  set C : Set (EuclideanSpace ℝ (Fin 3)) := CA ∩ {q | q 0 ≤ c} ∪ CB ∩ {q | c ≤ q 0} with hC
  have hx0 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0 := by fun_prop
  have hUm : IsOpen {q : EuclideanSpace ℝ (Fin 3) | q 0 < c} := isOpen_lt hx0 continuous_const
  have hUp : IsOpen {q : EuclideanSpace ℝ (Fin 3) | c < q 0} := isOpen_lt continuous_const hx0
  have hU0 : IsOpen {q : EuclideanSpace ℝ (Fin 3) | |q 0 - c| < δ} :=
    isOpen_lt (by fun_prop) continuous_const
  have hGm : A ∩ {q | q 0 < c} = G ∩ {q | q 0 < c} := inter_lt_eq_union_inter A B c
  have hCm : CA ∩ {q | q 0 < c} = C ∩ {q | q 0 < c} := inter_lt_eq_union_inter CA CB c
  have hGp : B ∩ {q | c < q 0} = G ∩ {q | c < q 0} := inter_gt_eq_union_inter A B c
  have hCp : CB ∩ {q | c < q 0} = C ∩ {q | c < q 0} := inter_gt_eq_union_inter CA CB c
  have hG0 : G ∩ {q | |q 0 - c| < δ} = planeDisc ∩ {q | |q 0 - c| < δ} :=
    union_inter_abs_lt_eq hA hB
  have hC0 : C ∩ {q | |q 0 - c| < δ} = planeCircle ∩ {q | |q 0 - c| < δ} :=
    union_inter_abs_lt_eq (inter_eq_planeCircle_inter_of_flat hintA hedgeA hU0 hA)
      (inter_eq_planeCircle_inter_of_flat hintB hedgeB hU0 hB)
  have hslab : ∀ p : EuclideanSpace ℝ (Fin 3), p 0 = c →
      p ∈ {q : EuclideanSpace ℝ (Fin 3) | |q 0 - c| < δ} := by
    intro p h
    rw [mem_ofPred_eq, h, sub_self, abs_zero]
    exact hδ
  constructor
  · rintro p ⟨hpG, hpC⟩
    rcases lt_trichotomy (p 0) c with h | h | h
    · have hpA : p ∈ A ∩ {q | q 0 < c} := by
        rw [hGm]
        exact ⟨hpG, h⟩
      have hpCA : p ∉ CA := by
        intro hc
        have hc' : p ∈ CA ∩ {q | q 0 < c} := ⟨hc, h⟩
        rw [hCm] at hc'
        exact hpC hc'.1
      exact (hintA p ⟨hpA.1, hpCA⟩).of_inter_eq hUm h hGm
    · have hp0 := hslab p h
      have hpD : p ∈ G ∩ {q | |q 0 - c| < δ} := ⟨hpG, hp0⟩
      rw [hG0] at hpD
      have hlt : p 0 ^ 2 + p 1 ^ 2 < 1 := by
        refine lt_of_le_of_ne hpD.1.2 fun hne => hpC ?_
        have : p ∈ C ∩ {q | |q 0 - c| < δ} := by
          rw [hC0]
          exact ⟨⟨hne, hpD.1.1⟩, hp0⟩
        exact this.1
      have hV : IsOpen ({q : EuclideanSpace ℝ (Fin 3) | |q 0 - c| < δ} ∩
          {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 < 1}) :=
        hU0.inter (isOpen_lt (by fun_prop) continuous_const)
      refine exists_chart_image_of_eq_plane hV ⟨hp0, hlt⟩ ?_
      ext x
      constructor
      · rintro ⟨hxG, hxU, hx1⟩
        have hx : x ∈ G ∩ {q | |q 0 - c| < δ} := ⟨hxG, hxU⟩
        rw [hG0] at hx
        exact ⟨hx.1.1, hxU, hx1⟩
      · rintro ⟨hx2, hxU, hx1⟩
        have hx : x ∈ G ∩ {q | |q 0 - c| < δ} := by
          rw [hG0]
          exact ⟨⟨hx2, le_of_lt hx1⟩, hxU⟩
        exact ⟨hx.1, hxU, hx1⟩
    · have hpB : p ∈ B ∩ {q | c < q 0} := by
        rw [hGp]
        exact ⟨hpG, h⟩
      have hpCB : p ∉ CB := by
        intro hc
        have hc' : p ∈ CB ∩ {q | c < q 0} := ⟨hc, h⟩
        rw [hCp] at hc'
        exact hpC hc'.1
      exact (hintB p ⟨hpB.1, hpCB⟩).of_inter_eq hUp h hGp
  · intro p hpC
    rcases lt_trichotomy (p 0) c with h | h | h
    · have hpCA : p ∈ CA ∩ {q | q 0 < c} := by
        rw [hCm]
        exact ⟨hpC, h⟩
      exact (hedgeA p hpCA.1).of_inter_eq hUm h hGm hCm
    · have hp0 := hslab p h
      have hpC' : p ∈ C ∩ {q | |q 0 - c| < δ} := ⟨hpC, hp0⟩
      rw [hC0] at hpC'
      exact exists_chart_image_of_eq_disc hU0 hp0 (by rw [hpC'.1.1]; exact one_ne_zero) hG0 hC0
    · have hpCB : p ∈ CB ∩ {q | c < q 0} := by
        rw [hCp]
        exact ⟨hpC, h⟩
      exact (hedgeB p hpCB.1).of_inter_eq hUp h hGp hCp

/-! ### Compactness and connectedness -/

end Knot

/-- Let a closed preconnected set `F` be covered by two closed sets `P` and `Q`.  If the part of
`F` in both is preconnected, the part of `F` in `P` is preconnected: a locally constant function
on it extends to `F` by its value on the common part. -/
theorem IsPreconnected.inter_of_isClosed_of_subset_union {X : Type*} [TopologicalSpace X]
    {F P Q : Set X} (hF : IsPreconnected F) (hFc : IsClosed F) (hP : IsClosed P)
    (hQ : IsClosed Q) (hcov : F ⊆ P ∪ Q) (hI : IsPreconnected (F ∩ P ∩ Q)) :
    IsPreconnected (F ∩ P) := by
  classical
  refine isPreconnected_of_forall_constant fun f hf x hx y hy => ?_
  obtain ⟨b, hb⟩ : ∃ b : Bool, ∀ z ∈ F ∩ P ∩ Q, f z = b := by
    by_cases hne : (F ∩ P ∩ Q).Nonempty
    · obtain ⟨z₀, hz₀⟩ := hne
      exact ⟨f z₀, fun z hz => hI.constant (hf.mono inter_subset_left) hz hz₀⟩
    · exact ⟨true, fun z hz => absurd ⟨z, hz⟩ hne⟩
  have hgP : ContinuousOn (fun z => if z ∈ P then f z else b) (F ∩ P) :=
    hf.congr fun z hz => if_pos hz.2
  have hgQ : ContinuousOn (fun z => if z ∈ P then f z else b) (F ∩ Q) := by
    refine (continuousOn_const (c := b)).congr fun z hz => ?_
    by_cases hzP : z ∈ P
    · rw [if_pos hzP]
      exact hb z ⟨⟨hz.1, hzP⟩, hz.2⟩
    · exact if_neg hzP
  have hg : ContinuousOn (fun z => if z ∈ P then f z else b) F := by
    refine (hgP.union_of_isClosed hgQ (hFc.inter hP) (hFc.inter hQ)).mono fun z hz => ?_
    rcases hcov hz with h | h
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨hz, h⟩
  have h := hF.constant hg hx.1 hy.1
  rwa [if_pos hx.2, if_pos hy.2] at h

namespace Knot

section Topology

variable {A B : Set (EuclideanSpace ℝ (Fin 3))} {c δ : ℝ}

/-- The point `(c, 0, 0)` lies in the flat unit disc when `|c| < 1`. -/
theorem mem_planeDisc_of_abs_lt_one (hc : |c| < 1) :
    (!₂[c, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ planeDisc := by
  refine ⟨rfl, ?_⟩
  show c ^ 2 + (0 : ℝ) ^ 2 ≤ 1
  have h := abs_lt.1 hc
  nlinarith

/-- The chord of the flat unit disc in the plane `x = c` is convex. -/
theorem convex_planeDisc_inter_le_inter_ge (c : ℝ) :
    Convex ℝ (planeDisc ∩ {q | q 0 ≤ c} ∩ {q | c ≤ q 0}) :=
  (convex_planeDisc.inter (convex_halfSpace_le (EuclideanSpace.proj (0 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap.isLinear c)).inter
      (convex_halfSpace_ge (EuclideanSpace.proj (0 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap.isLinear c)

/-- Two sets which agree with the flat unit disc in the slab `|x - c| < δ` meet, in the plane
`x = c`, in the chord of the disc. -/
theorem inter_le_inter_inter_ge_eq (hδ : 0 < δ)
    (hA : A ∩ {q | |q 0 - c| < δ} = planeDisc ∩ {q | |q 0 - c| < δ})
    (hB : B ∩ {q | |q 0 - c| < δ} = planeDisc ∩ {q | |q 0 - c| < δ}) :
    (A ∩ {q | q 0 ≤ c}) ∩ (B ∩ {q | c ≤ q 0}) = planeDisc ∩ {q | q 0 ≤ c} ∩ {q | c ≤ q 0} := by
  have hslab : ∀ x : EuclideanSpace ℝ (Fin 3), x 0 ≤ c → c ≤ x 0 → |x 0 - c| < δ := by
    intro x h1 h2
    rw [le_antisymm h1 h2, sub_self, abs_zero]
    exact hδ
  ext x
  constructor
  · rintro ⟨⟨hxA, hxL⟩, -, hxR⟩
    exact ⟨⟨(mem_iff_of_inter_abs_lt_eq hA (hslab x hxL hxR)).1 hxA, hxL⟩, hxR⟩
  · rintro ⟨⟨hxD, hxL⟩, hxR⟩
    exact ⟨⟨(mem_iff_of_inter_abs_lt_eq hA (hslab x hxL hxR)).2 hxD, hxL⟩,
      (mem_iff_of_inter_abs_lt_eq hB (hslab x hxL hxR)).2 hxD, hxR⟩

/-- The point `(c, 0, 0)` lies in the chord of the flat unit disc in the plane `x = c`. -/
theorem mem_planeDisc_inter_le_inter_ge (hc : |c| < 1) :
    (!₂[c, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ planeDisc ∩ {q | q 0 ≤ c} ∩ {q | c ≤ q 0} :=
  ⟨⟨mem_planeDisc_of_abs_lt_one hc, le_refl c⟩, le_refl c⟩

/-- A connected closed set which agrees with the flat unit disc in the slab `|x - c| < δ` has a
connected part in the half-space `x ≤ c`. -/
theorem isConnected_inter_le_of_flat_slab (hAc : IsClosed A) (hconn : IsConnected A)
    (hc : |c| < 1) (hδ : 0 < δ)
    (hA : A ∩ {q | |q 0 - c| < δ} = planeDisc ∩ {q | |q 0 - c| < δ}) :
    IsConnected (A ∩ {q | q 0 ≤ c}) := by
  have hx0 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0 := by fun_prop
  have hJ := inter_le_inter_inter_ge_eq hδ hA hA
  have hmem := mem_planeDisc_inter_le_inter_ge hc
  rw [← hJ] at hmem
  refine ⟨⟨_, hmem.1⟩, hconn.isPreconnected.inter_of_isClosed_of_subset_union hAc
    (isClosed_le hx0 continuous_const) (isClosed_le continuous_const hx0)
    (fun x _ => le_total (x 0) c) ?_⟩
  have h : A ∩ {q | q 0 ≤ c} ∩ {q | c ≤ q 0} = planeDisc ∩ {q | q 0 ≤ c} ∩ {q | c ≤ q 0} := by
    rw [← hJ]
    ext x
    exact ⟨fun hx => ⟨hx.1, hx.1.1, hx.2⟩, fun hx => ⟨hx.1, hx.2.2⟩⟩
  rw [h]
  exact (convex_planeDisc_inter_le_inter_ge c).isPreconnected

/-- A connected closed set which agrees with the flat unit disc in the slab `|x - c| < δ` has a
connected part in the half-space `x ≥ c`. -/
theorem isConnected_inter_ge_of_flat_slab (hAc : IsClosed A) (hconn : IsConnected A)
    (hc : |c| < 1) (hδ : 0 < δ)
    (hA : A ∩ {q | |q 0 - c| < δ} = planeDisc ∩ {q | |q 0 - c| < δ}) :
    IsConnected (A ∩ {q | c ≤ q 0}) := by
  have hx0 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0 := by fun_prop
  have hJ := inter_le_inter_inter_ge_eq hδ hA hA
  have hmem := mem_planeDisc_inter_le_inter_ge hc
  rw [← hJ] at hmem
  refine ⟨⟨_, hmem.2⟩, hconn.isPreconnected.inter_of_isClosed_of_subset_union hAc
    (isClosed_le continuous_const hx0) (isClosed_le hx0 continuous_const)
    (fun x _ => le_total c (x 0)) ?_⟩
  have h : A ∩ {q | c ≤ q 0} ∩ {q | q 0 ≤ c} = planeDisc ∩ {q | q 0 ≤ c} ∩ {q | c ≤ q 0} := by
    rw [← hJ]
    ext x
    exact ⟨fun hx => ⟨⟨hx.1.1, hx.2⟩, hx.1⟩, fun hx => ⟨hx.2, hx.1.2⟩⟩
  rw [h]
  exact (convex_planeDisc_inter_le_inter_ge c).isPreconnected

/-- The union of the left part of `A` and the right part of `B` is compact and connected when
`A` and `B` are compact, connected, and agree with the flat unit disc in the slab
`|x - c| < δ`. -/
theorem isCompact_isConnected_union_of_flat_slab (hkA : IsCompact A) (hkB : IsCompact B)
    (hnA : IsConnected A) (hnB : IsConnected B) (hc : |c| < 1) (hδ : 0 < δ)
    (hA : A ∩ {q | |q 0 - c| < δ} = planeDisc ∩ {q | |q 0 - c| < δ})
    (hB : B ∩ {q | |q 0 - c| < δ} = planeDisc ∩ {q | |q 0 - c| < δ}) :
    IsCompact (A ∩ {q | q 0 ≤ c} ∪ B ∩ {q | c ≤ q 0}) ∧
      IsConnected (A ∩ {q | q 0 ≤ c} ∪ B ∩ {q | c ≤ q 0}) := by
  have hx0 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0 := by fun_prop
  have hmem := mem_planeDisc_inter_le_inter_ge hc
  rw [← inter_le_inter_inter_ge_eq hδ hA hB] at hmem
  exact ⟨(hkA.inter_right (isClosed_le hx0 continuous_const)).union
      (hkB.inter_right (isClosed_le continuous_const hx0)),
    IsConnected.union ⟨_, hmem⟩ (isConnected_inter_le_of_flat_slab hkA.isClosed hnA hc hδ hA)
      (isConnected_inter_ge_of_flat_slab hkB.isClosed hnB hc hδ hB)⟩

end Topology

/-! ### Unit normal fields -/

section Normal

variable {S T A B : Set (EuclideanSpace ℝ (Fin 3))}
  {ν μ νA νB : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {c δ : ℝ}

/-- A field of unit normals multiplied by a sign is a field of unit normals. -/
theorem IsUnitNormal.const_smul (h : IsUnitNormal S ν) {ε : ℝ} (hε : |ε| = 1) :
    IsUnitNormal S fun p => ε • ν p where
  continuousOn := h.continuousOn.const_smul ε
  norm_eq_one := fun p hp => by rw [norm_smul, Real.norm_eq_abs, hε, one_mul, h.norm_eq_one p hp]
  inner_eq_zero := fun γ w hγ hw => by
    rw [real_inner_smul_left, h.inner_eq_zero γ w hγ hw, mul_zero]

/-- **Being a field of unit normals is a local condition.**  If every point of `S` has an open
neighbourhood on which `S` lies in a set `T` and `ν` agrees, along `S`, with a field of unit
normals of `T`, then `ν` is a field of unit normals along `S`. -/
theorem IsUnitNormal.of_forall_exists_isOpen
    (h : ∀ p ∈ S, ∃ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ p ∈ U ∧
      ∃ (T : Set (EuclideanSpace ℝ (Fin 3)))
        (μ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
        S ∩ U ⊆ T ∧ IsUnitNormal T μ ∧ ∀ q ∈ S ∩ U, ν q = μ q) :
    IsUnitNormal S ν where
  continuousOn := fun p hp => by
    obtain ⟨U, hU, hpU, T, μ, hsub, hμ, heq⟩ := h p hp
    have h1 : ContinuousWithinAt μ (S ∩ U) p := (hμ.continuousOn p (hsub ⟨hp, hpU⟩)).mono hsub
    exact (continuousWithinAt_inter (hU.mem_nhds hpU)).1 (h1.congr heq (heq p ⟨hp, hpU⟩))
  norm_eq_one := fun p hp => by
    obtain ⟨U, hU, hpU, T, μ, hsub, hμ, heq⟩ := h p hp
    rw [heq p ⟨hp, hpU⟩]
    exact hμ.norm_eq_one p (hsub ⟨hp, hpU⟩)
  inner_eq_zero := fun γ w hγ hw => by
    obtain ⟨U, hU, hpU, T, μ, hsub, hμ, heq⟩ := h (γ 0) (hγ 0 le_rfl)
    rw [heq (γ 0) ⟨hγ 0 le_rfl, hpU⟩]
    exact inner_eq_zero_of_inter_subset hμ.inner_eq_zero hU hsub hγ hw hpU

/-- The vertical unit vector is a field of unit normals along the flat unit disc. -/
theorem isUnitNormal_planeDisc :
    IsUnitNormal planeDisc fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ) where
  continuousOn := continuousOn_const
  norm_eq_one := fun p _ => by rw [EuclideanSpace.single, PiLp.norm_single, norm_one]
  inner_eq_zero := fun γ w hγ hw => (planeDisc_velocity hγ hw 1).1

/-- The part of the flat unit disc in the slab `|x - c| < δ` is convex. -/
theorem convex_planeDisc_inter_abs_lt (c δ : ℝ) :
    Convex ℝ (planeDisc ∩ {q | |q 0 - c| < δ}) := by
  have h : {q : EuclideanSpace ℝ (Fin 3) | |q 0 - c| < δ} =
      {q | c - δ < q 0} ∩ {q | q 0 < c + δ} := by
    ext q
    simp only [mem_ofPred_eq, mem_inter_iff, abs_lt]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
  rw [h]
  exact convex_planeDisc.inter ((convex_halfSpace_gt (EuclideanSpace.proj (0 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap.isLinear (c - δ)).inter
      (convex_halfSpace_lt (EuclideanSpace.proj (0 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap.isLinear (c + δ)))

/-- **The normal of a flat slab.**  If a set `A` with a field `ν` of unit normals agrees with
the flat unit disc of the plane `z = 0` in the slab `|x - c| < δ`, then on that part of the disc
`ν` is the vertical unit vector up to a constant sign: the normal is orthogonal to the chords of
the convex flat piece, which span the horizontal plane, and the flat piece is connected. -/
theorem IsUnitNormal.exists_eq_smul_single_of_flat_slab (hν : IsUnitNormal A ν) (hc : |c| < 1)
    (hδ : 0 < δ) (hA : A ∩ {q | |q 0 - c| < δ} = planeDisc ∩ {q | |q 0 - c| < δ}) :
    ∃ ε : ℝ, |ε| = 1 ∧ ∀ p ∈ planeDisc ∩ {q | |q 0 - c| < δ},
      ν p = ε • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  have hK := convex_planeDisc_inter_abs_lt c δ
  have hKA : planeDisc ∩ {q | |q 0 - c| < δ} ⊆ A := fun p hp =>
    (mem_iff_of_inter_abs_lt_eq hA hp.2).2 hp.1
  have hc' := abs_lt.1 hc
  have hcn := abs_nonneg c
  have hcs := sq_abs c
  have hcle := le_abs_self c
  -- three points of the flat piece that span the horizontal plane
  set t : ℝ := min δ (1 - |c|) / 2 with ht
  have hmin : 0 < min δ (1 - |c|) := lt_min hδ (by linarith)
  have ht0 : 0 < t := by positivity
  have htδ : t < δ := by
    have := min_le_left δ (1 - |c|)
    rw [ht]
    linarith
  have ht1 : t < 1 - |c| := by
    have := min_le_right δ (1 - |c|)
    rw [ht]
    linarith
  have h0 : (!₂[c, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ planeDisc ∩ {q | |q 0 - c| < δ} := by
    refine ⟨mem_planeDisc_of_abs_lt_one hc, ?_⟩
    show |c - c| < δ
    rw [sub_self, abs_zero]
    exact hδ
  have h1 : (!₂[c, 1 - |c|, 0] : EuclideanSpace ℝ (Fin 3)) ∈
      planeDisc ∩ {q | |q 0 - c| < δ} := by
    refine ⟨⟨rfl, ?_⟩, ?_⟩
    · show c ^ 2 + (1 - |c|) ^ 2 ≤ 1
      nlinarith
    · show |c - c| < δ
      rw [sub_self, abs_zero]
      exact hδ
  have h2 : (!₂[c + t, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈
      planeDisc ∩ {q | |q 0 - c| < δ} := by
    refine ⟨⟨rfl, ?_⟩, ?_⟩
    · show (c + t) ^ 2 + (0 : ℝ) ^ 2 ≤ 1
      nlinarith
    · show |c + t - c| < δ
      rw [add_sub_cancel_left, abs_of_pos ht0]
      exact htδ
  have key : ∀ v w : EuclideanSpace ℝ (Fin 3),
      inner ℝ v w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := fun v w => by
    simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  -- on the flat piece the normal is vertical
  have hvert : ∀ p ∈ planeDisc ∩ {q | |q 0 - c| < δ},
      ν p 0 = 0 ∧ ν p 1 = 0 ∧ ν p 2 ∈ ({1, -1} : Set ℝ) := by
    intro p hp
    have e0 := inner_sub_eq_zero_of_convex hν.inner_eq_zero hK hKA hp h0
    have e1 := inner_sub_eq_zero_of_convex hν.inner_eq_zero hK hKA hp h1
    have e2 := inner_sub_eq_zero_of_convex hν.inner_eq_zero hK hKA hp h2
    rw [key] at e0 e1 e2
    have e0' : ν p 0 * (c - p 0) + ν p 1 * (0 - p 1) + ν p 2 * (0 - p 2) = 0 := e0
    have e1' : ν p 0 * (c - p 0) + ν p 1 * (1 - |c| - p 1) + ν p 2 * (0 - p 2) = 0 := e1
    have e2' : ν p 0 * (c + t - p 0) + ν p 1 * (0 - p 1) + ν p 2 * (0 - p 2) = 0 := e2
    have hv1 : ν p 1 = 0 := by
      have : ν p 1 * (1 - |c|) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (by linarith)
    have hv0 : ν p 0 = 0 := by
      have : ν p 0 * t = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right ht0.ne'
    have hn : inner ℝ (ν p) (ν p) = 1 := by
      rw [real_inner_self_eq_norm_sq, hν.norm_eq_one p (hKA hp), one_pow]
    rw [key, hv1, hv0] at hn
    refine ⟨hv0, hv1, mul_self_eq_one_iff.1 ?_⟩
    linarith
  have hf : ContinuousOn (fun p => ν p 2) (planeDisc ∩ {q | |q 0 - c| < δ}) :=
    (EuclideanSpace.proj (2 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp_continuousOn (hν.continuousOn.mono hKA)
  have hconst : ∀ p ∈ planeDisc ∩ {q | |q 0 - c| < δ}, ν p 2 = ν !₂[c, 0, 0] 2 := fun p hp =>
    hK.isPreconnected.constant_of_mapsTo (Set.toFinite ({1, -1} : Set ℝ)).isDiscrete hf
      (fun q hq => (hvert q hq).2.2) hp h0
  refine ⟨ν !₂[c, 0, 0] 2, ?_, fun p hp => ?_⟩
  · rcases (hvert _ h0).2.2 with h | h
    · rw [h, abs_one]
    · rw [mem_singleton_iff.1 h, abs_neg, abs_one]
  · ext i
    fin_cases i
    · simpa using (hvert p hp).1
    · simpa using (hvert p hp).2.1
    · simpa using hconst p hp

/-- **The union of a left part and a right part is two-sided.**  Let `A` and `B` be sets with
fields of unit normals which agree with the flat unit disc of the plane `z = 0` in the slab
`|x - c| < δ`.  Then the union of the part of `A` in `x ≤ c` and the part of `B` in `x ≥ c` has
a field of unit normals: the field of `A` on the left and, on the right, the field of `B`
multiplied by the sign that makes the two agree on the flat slab. -/
theorem exists_isUnitNormal_union_of_flat_slab (hνA : IsUnitNormal A νA)
    (hνB : IsUnitNormal B νB) (hc : |c| < 1) (hδ : 0 < δ)
    (hA : A ∩ {q | |q 0 - c| < δ} = planeDisc ∩ {q | |q 0 - c| < δ})
    (hB : B ∩ {q | |q 0 - c| < δ} = planeDisc ∩ {q | |q 0 - c| < δ}) :
    ∃ ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      IsUnitNormal (A ∩ {q | q 0 ≤ c} ∪ B ∩ {q | c ≤ q 0}) ν := by
  obtain ⟨εA, hεA, hAe⟩ := hνA.exists_eq_smul_single_of_flat_slab hc hδ hA
  obtain ⟨εB, hεB, hBe⟩ := hνB.exists_eq_smul_single_of_flat_slab hc hδ hB
  have hx0 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0 := by fun_prop
  have hεAB : |εA * εB| = 1 := by rw [abs_mul, hεA, hεB, one_mul]
  have hεBB : εB * εB = 1 := by rw [← abs_mul_abs_self, hεB, one_mul]
  refine ⟨fun p => if p 0 ≤ c then νA p else (εA * εB) • νB p,
    IsUnitNormal.of_forall_exists_isOpen fun p hp => ?_⟩
  rcases lt_trichotomy (p 0) c with h | h | h
  · refine ⟨{q | q 0 < c}, isOpen_lt hx0 continuous_const, h, A, νA, ?_, hνA, fun q hq => ?_⟩
    · rw [← inter_lt_eq_union_inter]
      exact inter_subset_left
    · exact if_pos (le_of_lt hq.2)
  · refine ⟨{q | |q 0 - c| < δ}, isOpen_lt (by fun_prop) continuous_const, ?_, planeDisc,
      fun _ => εA • EuclideanSpace.single (2 : Fin 3) (1 : ℝ), ?_,
      isUnitNormal_planeDisc.const_smul hεA, fun q hq => ?_⟩
    · rw [mem_ofPred_eq, h, sub_self, abs_zero]
      exact hδ
    · rw [union_inter_abs_lt_eq hA hB]
      exact inter_subset_left
    · rw [union_inter_abs_lt_eq hA hB] at hq
      by_cases hqc : q 0 ≤ c
      · rw [if_pos hqc, hAe q hq]
      · rw [if_neg hqc, hBe q hq, smul_smul, mul_assoc, hεBB, mul_one]
  · refine ⟨{q | c < q 0}, isOpen_lt continuous_const hx0, h, B, fun q => (εA * εB) • νB q, ?_,
      hνB.const_smul hεAB, fun q hq => ?_⟩
    · rw [← inter_gt_eq_union_inter]
      exact inter_subset_left
    · exact if_neg (not_le.2 hq.2)

end Normal

/-! ### The Bruschlinsky group of a cut -/

/-- The flat unit disc is compact. -/
theorem isCompact_planeDisc : IsCompact planeDisc :=
  isCompact_iff_compactSpace.2 compactSpace_planeDisc

/-- **The Bruschlinsky group of a flat cut.**  Let `F` be a compact subset of `ℝ³` which agrees
with the flat unit disc of the plane `z = 0` in the slab `|x - c| < δ`, with `|c| < 1`.  Then
the classes of maps to the circle on `F` are the pairs of classes on its two cuts: the part of
`F` in `x ≤ c` closed by the part of the disc in `x ≥ c`, and the part of `F` in `x ≥ c` closed
by the part of the disc in `x ≤ c`.  The two parts of `F` meet in a chord of the disc, and each
cut is a part of `F` with a convex piece of the disc attached along that chord. -/
theorem nonempty_linearEquiv_H1_cut {F : Set (EuclideanSpace ℝ (Fin 3))} {c δ : ℝ}
    (hk : IsCompact F) (hc : |c| < 1) (hδ : 0 < δ)
    (hF : F ∩ {q | |q 0 - c| < δ} = planeDisc ∩ {q | |q 0 - c| < δ}) :
    Nonempty (Bruschlinsky.H1 ↥F ≃ₗ[ℤ]
      Bruschlinsky.H1 ↥(F ∩ {q | q 0 ≤ c} ∪ planeDisc ∩ {q | c ≤ q 0}) ×
        Bruschlinsky.H1 ↥(F ∩ {q | c ≤ q 0} ∪ planeDisc ∩ {q | q 0 ≤ c})) := by
  have hx0 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 0 := by fun_prop
  have hL : IsClosed {q : EuclideanSpace ℝ (Fin 3) | q 0 ≤ c} :=
    isClosed_le hx0 continuous_const
  have hR : IsClosed {q : EuclideanSpace ℝ (Fin 3) | c ≤ q 0} :=
    isClosed_le continuous_const hx0
  have hD : planeDisc ∩ {q | |q 0 - c| < δ} = planeDisc ∩ {q | |q 0 - c| < δ} := rfl
  -- the chord and the two parts of the disc are contractible
  have hcJ : ContractibleSpace ↥(planeDisc ∩ {q | q 0 ≤ c} ∩ {q | c ≤ q 0}) :=
    (convex_planeDisc_inter_le_inter_ge c).contractibleSpace
      ⟨_, mem_planeDisc_inter_le_inter_ge hc⟩
  have hcDR : ContractibleSpace ↥(planeDisc ∩ {q | c ≤ q 0}) :=
    (convex_planeDisc.inter (convex_halfSpace_ge (EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap.isLinear c)).contractibleSpace
        ⟨_, mem_planeDisc_of_abs_lt_one hc, le_refl c⟩
  have hcDL : ContractibleSpace ↥(planeDisc ∩ {q | q 0 ≤ c}) :=
    (convex_planeDisc.inter (convex_halfSpace_le (EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap.isLinear c)).contractibleSpace
        ⟨_, mem_planeDisc_of_abs_lt_one hc, le_refl c⟩
  have hc₀ : ContractibleSpace ↥((F ∩ {q | q 0 ≤ c}) ∩ (F ∩ {q | c ≤ q 0})) := by
    rw [inter_le_inter_inter_ge_eq hδ hF hF]
    exact hcJ
  have hc₁ : ContractibleSpace ↥((F ∩ {q | q 0 ≤ c}) ∩ (planeDisc ∩ {q | c ≤ q 0})) := by
    rw [inter_le_inter_inter_ge_eq hδ hF hD]
    exact hcJ
  have hc₂ : ContractibleSpace ↥((F ∩ {q | c ≤ q 0}) ∩ (planeDisc ∩ {q | q 0 ≤ c})) := by
    rw [inter_comm, inter_le_inter_inter_ge_eq hδ hD hF]
    exact hcJ
  have hsplit : F ∩ {q | q 0 ≤ c} ∪ F ∩ {q | c ≤ q 0} = F := by
    rw [← inter_union_distrib_left]
    refine inter_eq_left.2 fun x _ => ?_
    exact le_total (x 0) c
  -- the three decompositions
  let e : Bruschlinsky.H1 ↥(F ∩ {q | q 0 ≤ c} ∪ F ∩ {q | c ≤ q 0}) ≃ₗ[ℤ]
      Bruschlinsky.H1 ↥(F ∩ {q | q 0 ≤ c}) × Bruschlinsky.H1 ↥(F ∩ {q | c ≤ q 0}) :=
    LinearEquiv.ofBijective
      ((Bruschlinsky.pullback (⟨Set.inclusion Set.subset_union_left,
          continuous_inclusion Set.subset_union_left⟩ :
          C(↥(F ∩ {q | q 0 ≤ c}), ↥(F ∩ {q | q 0 ≤ c} ∪ F ∩ {q | c ≤ q 0})))).prod
        (Bruschlinsky.pullback (⟨Set.inclusion Set.subset_union_right,
          continuous_inclusion Set.subset_union_right⟩ :
          C(↥(F ∩ {q | c ≤ q 0}), ↥(F ∩ {q | q 0 ≤ c} ∪ F ∩ {q | c ≤ q 0})))))
      (Bruschlinsky.bijective_pullback_inclusion_union (hk.inter_right hL)
        (hk.inter_right hR) hc₀)
  let e₁ : Bruschlinsky.H1 ↥(F ∩ {q | q 0 ≤ c} ∪ planeDisc ∩ {q | c ≤ q 0}) ≃ₗ[ℤ]
      Bruschlinsky.H1 ↥(F ∩ {q | q 0 ≤ c}) :=
    LinearEquiv.ofBijective _
      (Bruschlinsky.bijective_pullback_inclusion_union_left (hk.inter_right hL)
        (isCompact_planeDisc.inter_right hR) hc₁ hcDR)
  let e₂ : Bruschlinsky.H1 ↥(F ∩ {q | c ≤ q 0} ∪ planeDisc ∩ {q | q 0 ≤ c}) ≃ₗ[ℤ]
      Bruschlinsky.H1 ↥(F ∩ {q | c ≤ q 0}) :=
    LinearEquiv.ofBijective _
      (Bruschlinsky.bijective_pullback_inclusion_union_left (hk.inter_right hR)
        (isCompact_planeDisc.inter_right hL) hc₂ hcDL)
  let c₀ : Bruschlinsky.H1 ↥F ≃ₗ[ℤ]
      Bruschlinsky.H1 ↥(F ∩ {q | q 0 ≤ c} ∪ F ∩ {q | c ≤ q 0}) :=
    Bruschlinsky.pullbackEquiv (Homeomorph.setCongr hsplit)
  exact ⟨c₀.trans (e.trans (LinearEquiv.prodCongr e₁.symm e₂.symm))⟩

/-! ### Cutting and pasting spanning surfaces -/

/-- The flat unit disc is a two-sided spanning surface of the unit circle. -/
theorem isSpanning_planeDisc : IsSpanning planeCircle planeDisc where
  isCompact := isCompact_planeDisc
  isConnected := convex_planeDisc.isConnected ⟨0, zero_mem_planeDisc⟩
  interior := fun _ hp => isSurfaceAt_planeDisc hp
  edge := fun _ hp => isSurfaceWithEdgeAt_planeDisc hp
  twoSided := ⟨_, isUnitNormal_planeDisc⟩

/-- **Pasting two spanning surfaces along a flat slab.**  Let `A` and `B` be two-sided spanning
surfaces of the curves `CA` and `CB` which agree with the flat unit disc of the plane `z = 0` in
the slab `|x - c| < δ`, with `|c| < 1`.  Then the union of the part of `A` in `x ≤ c` and the
part of `B` in `x ≥ c` is a two-sided spanning surface of the union of the corresponding parts
of `CA` and `CB`. -/
theorem IsSpanning.union_of_flat_slab {A B CA CB : Set (EuclideanSpace ℝ (Fin 3))} {c δ : ℝ}
    (hA : IsSpanning CA A) (hB : IsSpanning CB B) (hc : |c| < 1) (hδ : 0 < δ)
    (hfA : A ∩ {q | |q 0 - c| < δ} = planeDisc ∩ {q | |q 0 - c| < δ})
    (hfB : B ∩ {q | |q 0 - c| < δ} = planeDisc ∩ {q | |q 0 - c| < δ}) :
    IsSpanning (CA ∩ {q | q 0 ≤ c} ∪ CB ∩ {q | c ≤ q 0})
      (A ∩ {q | q 0 ≤ c} ∪ B ∩ {q | c ≤ q 0}) := by
  obtain ⟨νA, hνA⟩ := hA.twoSided
  obtain ⟨νB, hνB⟩ := hB.twoSided
  obtain ⟨hk, hn⟩ := isCompact_isConnected_union_of_flat_slab hA.isCompact hB.isCompact
    hA.isConnected hB.isConnected hc hδ hfA hfB
  obtain ⟨hint, hedge⟩ := isSurface_union_of_flat_slab hA.interior hA.edge hB.interior hB.edge
    hδ hfA hfB
  exact ⟨hk, hn, hint, hedge, exists_isUnitNormal_union_of_flat_slab hνA hνB hc hδ hfA hfB⟩

/-- A set is the union of its parts on the two sides of the plane `x = c`. -/
theorem eq_union_of_inter_le_of_inter_ge {X Y Z : Set (EuclideanSpace ℝ (Fin 3))} {c : ℝ}
    (hl : X ∩ {q | q 0 ≤ c} = Y ∩ {q | q 0 ≤ c}) (hr : X ∩ {q | c ≤ q 0} = Z ∩ {q | c ≤ q 0}) :
    X = Y ∩ {q | q 0 ≤ c} ∪ Z ∩ {q | c ≤ q 0} := by
  rw [← hl, ← hr, ← inter_union_distrib_left]
  exact (inter_eq_left.2 fun x _ => le_total (x 0) c).symm

/-- An equality of two sets on the points with a property holds on the points with a stronger
property. -/
theorem inter_setOf_eq_of_imp {X Y : Set (EuclideanSpace ℝ (Fin 3))}
    {P Q : EuclideanSpace ℝ (Fin 3) → Prop} (h : X ∩ {q | P q} = Y ∩ {q | P q})
    (hQP : ∀ q, Q q → P q) : X ∩ {q | Q q} = Y ∩ {q | Q q} := by
  ext q
  have hq := Set.ext_iff.1 h q
  simp only [mem_inter_iff, mem_ofPred_eq] at hq ⊢
  constructor
  · rintro ⟨hX, hQ⟩
    exact ⟨(hq.1 ⟨hX, hQP q hQ⟩).1, hQ⟩
  · rintro ⟨hY, hQ⟩
    exact ⟨(hq.2 ⟨hY, hQP q hQ⟩).1, hQ⟩

/-- **Cutting a spanning surface along a flat slab.**  Let `F` be a two-sided spanning surface
of the curve `C` which agrees with the flat unit disc of the plane `z = 0` in the slab
`|x - c| < δ`, with `|c| < 1`, and let the curves `C₁`, `C₂` agree with `C` on the left and on
the right of the plane `x = c` and with the unit circle on the other side.  Then the part of `F`
in `x ≤ c` closed by the part of the disc in `x ≥ c` is a two-sided spanning surface of `C₁`,
the part of `F` in `x ≥ c` closed by the part of the disc in `x ≤ c` is one of `C₂`, and the
classes of maps to the circle on `F` are the pairs of classes on these two surfaces. -/
theorem IsSpanning.cut {C C₁ C₂ F : Set (EuclideanSpace ℝ (Fin 3))} {c δ : ℝ}
    (hF : IsSpanning C F) (hc : |c| < 1) (hδ : 0 < δ)
    (hC₁ : C₁ ∩ {p | c - δ < p 0} = planeCircle ∩ {p | c - δ < p 0})
    (hC₂ : C₂ ∩ {p | p 0 < c + δ} = planeCircle ∩ {p | p 0 < c + δ})
    (hCl : C ∩ {p | p 0 ≤ c} = C₁ ∩ {p | p 0 ≤ c})
    (hCr : C ∩ {p | c ≤ p 0} = C₂ ∩ {p | c ≤ p 0})
    (hflat : F ∩ {p | |p 0 - c| < δ} = planeDisc ∩ {p | |p 0 - c| < δ}) :
    IsSpanning C₁ (F ∩ {p | p 0 ≤ c} ∪ planeDisc ∩ {p | c ≤ p 0}) ∧
      IsSpanning C₂ (F ∩ {p | c ≤ p 0} ∪ planeDisc ∩ {p | p 0 ≤ c}) ∧
      Nonempty (Bruschlinsky.H1 F ≃ₗ[ℤ]
        Bruschlinsky.H1 ↥(F ∩ {p | p 0 ≤ c} ∪ planeDisc ∩ {p | c ≤ p 0}) ×
          Bruschlinsky.H1 ↥(F ∩ {p | c ≤ p 0} ∪ planeDisc ∩ {p | p 0 ≤ c})) := by
  have hD : planeDisc ∩ {q | |q 0 - c| < δ} = planeDisc ∩ {q | |q 0 - c| < δ} := rfl
  have hC₁e : C₁ = C ∩ {q | q 0 ≤ c} ∪ planeCircle ∩ {q | c ≤ q 0} :=
    eq_union_of_inter_le_of_inter_ge hCl.symm
      (inter_setOf_eq_of_imp hC₁ fun q (hq : c ≤ q 0) => by linarith)
  have hC₂e : C₂ = planeCircle ∩ {q | q 0 ≤ c} ∪ C ∩ {q | c ≤ q 0} :=
    eq_union_of_inter_le_of_inter_ge
      (inter_setOf_eq_of_imp hC₂ fun q (hq : q 0 ≤ c) => by linarith) hCr.symm
  refine ⟨?_, ?_, nonempty_linearEquiv_H1_cut hF.isCompact hc hδ hflat⟩
  · rw [hC₁e]
    exact hF.union_of_flat_slab isSpanning_planeDisc hc hδ hflat hD
  · rw [hC₂e, union_comm (F ∩ {p | c ≤ p 0})]
    exact isSpanning_planeDisc.union_of_flat_slab hF hc hδ hD hflat

end Knot
