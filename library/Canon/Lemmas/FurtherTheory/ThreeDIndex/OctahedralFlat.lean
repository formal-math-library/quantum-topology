/-
A flat tetrahedron inside an octahedron of the canonical decomposition.
-/
import Canon.Lemmas.FurtherTheory.OctahedralKnot.Subordinate
import Canon.Lemmas.SpineCalculus.EpsteinPenner.EqualVolume
import Canon.Lemmas.FurtherTheory.ThreeDIndex.SubdividedLift
import Canon.Lemmas.FurtherTheory.ThreeDIndex.Layered

/-!
# A flat tetrahedron inside an octahedron

In the manifold of two regular ideal octahedra, a 2–3 move on two neighbours among the four
tetrahedra of one octahedron puts a flat tetrahedron on a square through two diagonals.  The
lifts of the new triangulation still have ideal vertices, each lift within one octahedron, but the
flat one is solid in no cell and lies in no pillow, so the triangulation is not subordinate.

## Main results

* `FurtherTheory.OctahedralFlat.exists_flatSubdivision`.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold OnePoint
open UpperHalfSpace (minkowskiPairing)
open Hyperbolic Hyperbolic.UpperHalfSpace
open TuraevViro TuraevViro.GluedTetrahedra TuraevViro.IdealDeveloping

namespace FurtherTheory

/-- A lift has at most one quadruple of ideal vertices. -/
theorem idealVertices_unique {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] {T : GluedTetrahedra M}
    {S : CompleteStructure ↥((𝓡∂ 3).interior M)} (L : T.Lift S) {v v' : Fin 4 → OnePoint ℂ}
    (h : L.HasIdealVertices v) (h' : L.HasIdealVertices v') : v = v' := by
  funext a
  let y : Fin 4 → ℝ := fun i => if i = a then 2 / 3 else 1 / 9
  have hy : y ∈ stdSimplex ℝ (Fin 4) := by
    refine ⟨fun i => by simp only [y]; split_ifs <;> norm_num, ?_⟩
    fin_cases a <;> simp [y, Fin.sum_univ_four] <;> norm_num
  let c : Fin 4 → ℝ := fun _ => 1 / 4
  have hne : (comap (Subtype.val : puncturedTetrahedron → Fin 4 → ℝ) (𝓝 y)).NeBot := by
    refine comap_neBot_iff.2 fun U hU => ?_
    have hγ : Continuous fun r : ℝ => (1 - r) • y + r • c := by fun_prop
    have hev : ∀ᶠ r in 𝓝[Ioo (0 : ℝ) 1] 0, (1 - r) • y + r • c ∈ U :=
      (hγ.tendsto 0).mono_left nhdsWithin_le_nhds (by simpa using hU)
    have : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := left_nhdsWithin_Ioo_neBot one_pos
    obtain ⟨r, hr, hr0, hr1⟩ := (hev.and self_mem_nhdsWithin).exists
    refine ⟨⟨_, convex_stdSimplex ℝ (Fin 4) hy barycentre_mem_puncturedTetrahedron.1
      (sub_pos.2 hr1).le hr0.le (sub_add_cancel 1 r), fun i => ?_⟩, hr⟩
    simp only [y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> nlinarith
  exact eq_of_tendsto_idealNhds (h a y hy (by simp [y])) (h' a y hy (by simp [y]))

end FurtherTheory

namespace FurtherTheory.OctahedralFlat

open OctahedralKnot

/-- Two neighbours around the diagonal of an octahedron, as the two tetrahedra of a 2–3 move. -/
def axialBipyramid : SpineCalculus.Bipyramid triangulation where
  tet := ![(false, 0), (false, 1)]
  tet_injective := by decide
  order := ![Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 1 3]
  sign_order := by decide
  glue := by
    unfold GluedTetrahedra.neighbourSide GluedTetrahedra.gluingPerm
    decide +kernel

/-- The corners of the octahedron at the five vertices of the bipyramid. -/
def axialCorner : Fin 5 → Fin 6 := ![4, 0, 2, 3, 1]

/-- The corners at the vertices of the two tetrahedra. -/
theorem axialCorner_label : ∀ (j : Fin 2) (a : Fin 4),
    axialCorner (axialBipyramid.label j a) = label (axialBipyramid.tet j) a := by
  decide +kernel

/-- The vertices of the second tetrahedron over those of the first. -/
theorem label_swap : ∀ a : Fin 4, a ≠ axialBipyramid.vertex 0 0 →
    label (axialBipyramid.tet 1) (Equiv.swap 1 2 a) = label (axialBipyramid.tet 0) a := by
  decide +kernel

/-- The second new tetrahedron takes two diagonals of the octahedron. -/
theorem axialCorner_flat :
    (fun a => axialCorner (SpineCalculus.Bipyramid.newName 1 a)) = ![0, 4, 3, 1] := by
  decide +kernel

variable [ChartedSpace (EuclideanHalfSpace 3) (GluedSpace pairing glueMap fun _ _ => True)]
  {S : CompleteStructure ↥((𝓡∂ 3).interior (GluedSpace pairing glueMap fun _ _ => True))}
  {F : FittedDecoration triangulation fun _ => (1 + Complex.I) / 2}
  {G : triangulation.Tet → Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
  {S₀ : CompleteStructure (InteriorSpace triangulation)}
  (hO : IsOctahedralPlacement F G S₀)
  (hproj : ∀ p, (S.proj p : GluedSpace pairing glueMap fun _ _ => True) = (S₀.proj p).1)
  (hΓ : S.Γ = S₀.Γ)
  {g₀ : Matrix.SpecialLinearGroup (Fin 2) ℂ}
  (hg₀ : moebiusLinear g₀ (nullVector ∞) = (2 : ℝ) • placed F G 1 (false, 0) 0)
  (hsys : S.IsEqualVolumeSystem fun _ : Fin 1 => g₀)

omit [ChartedSpace (EuclideanHalfSpace 3) (GluedSpace pairing glueMap fun _ _ => True)] in
include hO in
/-- An octahedron with two opposite corners of another is that one. -/
theorem cornerSet_eq_of_opposite {γ γ' : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace}
    (hγ : γ ∈ S₀.Γ) (hγ' : γ' ∈ S₀.Γ) {l l' : Bool} {n : Fin 6}
    (h : idealPoint (corner F G γ l n) ∈ cornerSet F G γ' l')
    (h' : idealPoint (corner F G γ l (n + 3)) ∈ cornerSet F G γ' l') :
    cornerSet F G γ' l' = cornerSet F G γ l := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨m', hm'⟩ := h'
  have e := hO.corner_eq_of_idealPoint_eq hγ' hγ hm
  have e' := hO.corner_eq_of_idealPoint_eq hγ' hγ hm'
  obtain rfl : m' = m + 3 := (intPairing_eq_two_iff m m').1 (by
    have := hO.pairing_corner γ' l' m m'
    rw [e, e', hO.pairing_corner, (intPairing_eq_two_iff n (n + 3)).2 rfl] at this
    exact_mod_cast this.symm)
  have hc : centre F G γ l = centre F G γ' l' := by
    refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
    show (2 : ℝ) • _ = (2 : ℝ) • _
    rw [← IsOctahedralPlacement.two_smul_centre γ l n,
      ← IsOctahedralPlacement.two_smul_centre γ' l' m, e, e']
  exact Subset.antisymm (hO.cornerSet_subset hγ' hγ hc.symm) (hO.cornerSet_subset hγ hγ' hc)

omit [ChartedSpace (EuclideanHalfSpace 3) (GluedSpace pairing glueMap fun _ _ => True)] hO in
/-- Two diagonals of an octahedron lie in one plane. -/
theorem not_isPositive_diagonals (hO : IsOctahedralPlacement F G S₀)
    {γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace} (hγ : γ ∈ S₀.Γ) (l : Bool) :
    ¬IsPositiveTetrahedron fun a => idealPoint (corner F G γ l (![0, 4, 3, 1] a)) := by
  intro h
  have hli := IsOctahedralPlacement.linearIndependent_of_klein
    (v := fun a => corner F G γ l (![0, 4, 3, 1] a))
    (fun a => (hO.corner_null hγ l _).1) (fun a => (hO.corner_null hγ l _).2)
    (affineIndependent_of_isPositiveTetrahedron h)
  have e := Fintype.linearIndependent_iff.1 hli ![1, -1, 1, -1] (by
    have e1 := IsOctahedralPlacement.two_smul_centre (F := F) (G := G) γ l 0
    have e2 := IsOctahedralPlacement.two_smul_centre (F := F) (G := G) γ l 1
    simp only [Fin.sum_univ_four, Matrix.cons_val, one_smul, neg_smul]
    rw [show (0 : Fin 6) + 3 = 3 by decide] at e1
    rw [show (1 : Fin 6) + 3 = 4 by decide, ← e1] at e2
    linear_combination (norm := module) -e2) 0
  simp at e

include hO hproj hΓ hg₀ hsys in
/-- The three new tetrahedra and the six kept ones have ideal vertices within octahedra, yet the
subdivided triangulation is not subordinate. -/
theorem axial_subdivision :
    (∀ L' : (axialBipyramid.subdivide isOrientedIdeal.1).Lift S, ∃ w, L'.HasIdealVertices w ∧
      ∃ P, S.IsCanonicalCell (fun _ : Fin 1 => g₀) P ∧ range w ⊆ P) ∧
    ¬(axialBipyramid.subdivide isOrientedIdeal.1).IsSubordinate S := by
  choose deck hdeck using fun L : triangulation.Lift S =>
    (existsUnique_deckMap (F := F) hO.isPlacement hproj L).exists
  have hcell := isCanonicalCell_iff hO hΓ hg₀ hsys
  set B := axialBipyramid
  -- the two lifts in one octahedron
  obtain ⟨LA, hA, hAv⟩ := exists_octLift hO hproj hΓ hdeck S₀.Γ.one_mem false 0
  obtain ⟨LB, hB, hBv⟩ := exists_octLift hO hproj hΓ hdeck S₀.Γ.one_mem false 1
  let P₀ : Fin 2 → triangulation.Lift S := ![LA, LB]
  have hP₀ : ∀ j, (P₀ j).tet = B.tet j := Fin.forall_fin_two.2 ⟨hA, hB⟩
  have hP₀v : ∀ j a, placed F G (deck (P₀ j)) (P₀ j).tet a =
      corner F G 1 false (label (B.tet j) a) := Fin.forall_fin_two.2 ⟨hAv, hBv⟩
  -- their translates
  have htr : ∀ δ ∈ S.Γ, ∃ L : Fin 2 → triangulation.Lift S,
      (∀ j, (L j).tet = B.tet j) ∧ (∀ j x, (L j).map x = δ ((P₀ j).map x)) ∧
      (L 0).IsGlued (B.vertex 0 0) (L 1) ∧
      ∀ j, (L j).HasIdealVertices fun a => idealPoint (corner F G δ false
        (axialCorner (B.label j a))) := by
    intro δ hδ
    let L : Fin 2 → triangulation.Lift S := fun j =>
      ⟨(P₀ j).tet, ⟨fun x => δ ((P₀ j).map x), δ.continuous.comp (P₀ j).map.continuous⟩,
        fun x => by
          rw [ContinuousMap.coe_mk, S.proj_apply_of_mem hδ]
          exact (P₀ j).proj_map x⟩
    have hd : ∀ j, IsDeckMap F G (L j) (δ * deck (P₀ j)) := fun j =>
      ⟨S.Γ.mul_mem hδ (hdeck (P₀ j)).1, fun x => congrArg δ ((hdeck (P₀ j)).2 x)⟩
    have hv : ∀ j a, linearOf (δ * deck (P₀ j)) (linearOf (G (L j).tet) (F.vec (L j).tet a)) =
        corner F G δ false (label (B.tet j) a) := fun j a => by
      have h := hP₀v j a
      rw [placed, corner, linearOf_one, LinearMap.id_apply] at h
      rw [linearOf_mul, LinearMap.comp_apply, h, corner]
    refine ⟨L, hP₀, fun _ _ => rfl, ?_, fun j => ?_⟩
    · rcases eq_or_isGlued isOrientedIdeal.1 (hd 0) (hd 1) (b := B.vertex 0 0)
        (σ := Equiv.swap 1 2) (fun a ha => by rw [hv, hv, label_swap a ha]) with e | h
      · have := (hP₀ 0).symm.trans ((congrArg GluedTetrahedra.Lift.tet e).trans (hP₀ 1))
        exact absurd (B.tet_injective this) (by decide)
      · exact h.1
    · convert hasIdealVertices_of_deckMap (hd j) using 1
      funext a
      rw [axialCorner_label, hv]
  obtain ⟨L₁, hL₁, hL₁x, hL₁g, hL₁v⟩ := htr 1 S.Γ.one_mem
  -- every lift
  have hall : ∀ L' : (B.subdivide isOrientedIdeal.1).Lift S, ∀ k, L'.tet = .inr k →
      ∃ δ ∈ S₀.Γ, L'.HasIdealVertices fun a =>
        idealPoint (corner F G δ false (axialCorner (SpineCalculus.Bipyramid.newName k a))) := by
    intro L' k hk
    obtain ⟨C, hC, -, hCx⟩ := exists_newLift B L₁ hL₁ hL₁g
      (w := fun i => idealPoint (corner F G 1 false (axialCorner i))) hL₁v k
      (hI := isOrientedIdeal.1)
    obtain ⟨δ, ⟨hδ, hδx⟩, -⟩ := C.existsUnique_deck L' (hk.trans hC.symm)
    obtain ⟨L, hL, hLx, hLg, hLv⟩ := htr δ hδ
    obtain ⟨D, hD, hDv, hDx⟩ := exists_newLift B L hL hLg
      (w := fun i => idealPoint (corner F G δ false (axialCorner i))) hLv k
      (hI := isOrientedIdeal.1)
    refine ⟨δ, hΓ ▸ hδ, ?_⟩
    have e : L'.map = D.map := by
      ext1 x
      obtain ⟨j, h⟩ : ∃ j, (slidWeight isOrientedIdeal.1 B k x).1 (missedOld j) = 0 :=
        (slidWeight isOrientedIdeal.1 B k x).2.2.2.elim (fun h => ⟨1, h⟩) fun h => ⟨0, h⟩
      rw [hδx, hCx x j h, hDx x j h, hLx, hL₁x]
      rfl
    intro a y hy hya
    rw [e]
    exact hDv a y hy hya
  refine ⟨fun L' => ?_, ?_⟩
  · rcases ht : L'.tet with t | k
    · obtain ⟨L, -, hmap⟩ := exists_oldLift B L' ht
      obtain ⟨γ, hγ, -, hv⟩ := hO.exists_forall_placed_eq (deck_mem hΓ hdeck L) L.tet
      refine ⟨vertexPoint F G deck L, fun a y hy hya => ?_, _,
        (hcell _).2 ⟨γ, hγ, L.tet.1, rfl⟩, ?_⟩
      · rw [← hmap]
        exact hasIdealVertices_of_deckMap (hdeck L) a y hy hya
      · rintro _ ⟨a, rfl⟩
        exact ⟨label L.tet a, (congrArg idealPoint (hv a)).symm⟩
    · obtain ⟨δ, hδ, h⟩ := hall L' k ht
      exact ⟨_, h, _, (hcell _).2 ⟨δ, hδ, false, rfl⟩, by rintro _ ⟨a, rfl⟩; exact ⟨_, rfl⟩⟩
  · rintro ⟨-, j, g, v, hg, hv, hfill⟩
    obtain ⟨C, hC, hCv, -⟩ := exists_newLift B L₁ hL₁ hL₁g
      (w := fun i => idealPoint (corner F G 1 false (axialCorner i))) hL₁v 1
      (hI := isOrientedIdeal.1)
    have e : v C = fun a => idealPoint (corner F G 1 false (![0, 4, 3, 1] a)) := by
      rw [idealVertices_unique C (hv C) hCv, ← axialCorner_flat]
    have hnot : ¬IsPositiveTetrahedron (v C) :=
      e ▸ not_isPositive_diagonals hO S₀.Γ.one_mem false
    rcases hfill.2.2 C with ⟨P, -, -, hp⟩ | ⟨P, hP, P', hP', hne, -, l, hl, hCl⟩
    · exact hnot hp
    have hor : S.Γ ≤ orientationPreserving := hΓ.symm ▸ hO.group_le
    have hcells : ∀ Q, S.IsCanonicalCell g Q → ∃ γ ∈ S₀.Γ, ∃ l, Q = cornerSet F G γ l := fun Q hQ =>
      (hcell Q).1
        ((SpineCalculus.EpsteinPenner.isCanonicalCell_iff_of_isEqualVolumeSystem
          hor hsys hg Q).1 hQ)
    have hsub := range_subset_of_mem hl hCl
    obtain ⟨γ, hγ, b, rfl⟩ := hcells P hP
    obtain ⟨γ', hγ', b', rfl⟩ := hcells P' hP'
    have h0 := hsub ⟨0, congrFun e 0⟩
    have h3 := hsub ⟨2, congrFun e 2⟩
    exact hne ((cornerSet_eq_of_opposite hO S₀.Γ.one_mem hγ (n := 0) h0.1 h3.1).trans
      (cornerSet_eq_of_opposite hO S₀.Γ.one_mem hγ' (n := 0) h0.2 h3.2).symm)

omit [ChartedSpace (EuclideanHalfSpace 3) (GluedSpace pairing glueMap fun _ _ => True)] in
/-- **A flat tetrahedron inside a cell.** On the manifold of two regular ideal octahedra a 2–3
move leads from a subordinate triangulation to an oriented ideal one that is not subordinate,
although the ideal vertices of each of its lifts lie in one cell of the decomposition. -/
theorem exists_flatSubdivision :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) (GluedSpace pairing glueMap fun _ _ => True))
      (S : CompleteStructure
        ↥((𝓡∂ 3).interior (GluedSpace pairing glueMap fun _ _ => True)))
      (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
      (T' : GluedTetrahedra (GluedSpace pairing glueMap fun _ _ => True)),
      S.volume < ⊤ ∧ triangulation.IsSubordinate S ∧
        Nonempty (TwoThreeMove triangulation T') ∧ T'.IsOrientedIdeal ∧
        S.IsEqualVolumeSystem (fun _ : Fin 1 => g) ∧
        (∀ L : T'.Lift S, ∃ w, L.HasIdealVertices w ∧
          ∃ P, S.IsCanonicalCell (fun _ : Fin 1 => g) P ∧ range w ⊆ P) ∧
        ¬T'.IsSubordinate S := by
  obtain ⟨F, S₀, G, hvol, hD, hp⟩ := exists_development
  obtain ⟨_, hint⟩ := exists_chartedSpace isOrientedIdeal.1 hD isOrientedIdeal
    (triangulation.cuspAt (false, 0) 0)
  obtain ⟨S', hΓ, hvol', hproj⟩ := exists_conjugate_structure S₀ reflection
  obtain ⟨g, hg⟩ := exists_cuspCoordinate_reflected hD
  have hO := isOctahedralPlacement_reflected hD hp hΓ hproj
  have hg₀ : moebiusLinear g (nullVector ∞) =
      (2 : ℝ) • placed F (fun t => reflection * G t) 1 (false, 0) 0 := by
    refine hg.trans ?_
    rw [cuspVector, map_smul, placed, linearOf_one, LinearMap.id_apply, linearOf_mul,
      LinearMap.comp_apply]
  let S := S'.transport (Homeomorph.setCongr hint)
  have hsys : S.IsEqualVolumeSystem fun _ : Fin 1 => g :=
    isEqualVolumeSystem_transport (isEqualVolumeSystem_reflected hD hp hΓ hg) _
  have hpr : ∀ p, (S.proj p : GluedSpace pairing glueMap fun _ _ => True) = (S'.proj p).1 :=
    fun _ => rfl
  have hΓ' : S.Γ = S'.Γ := rfl
  refine ⟨inferInstance, S, g, axialBipyramid.subdivide isOrientedIdeal.1,
    lt_of_eq_of_lt hvol' hvol, ?_, ⟨axialBipyramid.twoThreeMove isOrientedIdeal.1⟩,
    axialBipyramid.isOrientedIdeal_subdivide isOrientedIdeal, hsys, ?_⟩
  · exact isSubordinate_of_placement hO hpr hΓ' hg₀ hsys
  · exact axial_subdivision hO hpr hΓ' hg₀ hsys

end FurtherTheory.OctahedralFlat

end
