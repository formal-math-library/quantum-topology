/-
The outermost hooks of a knot with `V₀ = 0` are not lines.
-/
import Canon.Lemmas.FloerApplications.Cosmetic.SwapTower
import Canon.Lemmas.KnotFloer.SurgeryFormula.SwapNormalisation
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.GridLevelPieces
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.GenusDetection.Proofs.Genus
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.HatCone.HookStep

/-!
# The hooks next to the genus

With `V₀ = 0` the complex `A⁺` of the label `g - 1` maps to `B⁺` as a tower to a tower.  Were its
hook a line it would be a bare tower, and the kernel of `v` would be acyclic; but that kernel has
the homology of the level `g` of the column, which is not zero as knot Floer homology detects the
genus.  The exchanged complex gives the same for the label `1 - g`.

## Main results

* `FarFloer.Cosmetic.regionRank_belowColumn`: the kernel of `v` below the greatest level.
* `FarFloer.Cosmetic.one_lt_finrank_hatSpace_outer`: both outermost hooks are larger than lines.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FurtherProofs.RationalSurgery.FloerAnalysis Module
open scoped Manifold DirectSum
open KnotFloer KnotFloer.SurgeryFormula KnotFloer.PlusCone KnotFloer.HatCone

namespace FurtherProofs.RationalSurgery.FarFloer.Cosmetic

open _root_.FarFloer.Cosmetic

variable {G : Type*} {C : KnotComplex G} {g s : ℤ}

/-- The levels left of the column and above a bound have finitely many basis elements. -/
theorem finite_regionBasis_left (s : ℤ) {S : Set (ℤ × ℤ)}
    (hS : S ⊆ {p | p.1 < 0 ∧ s ≤ p.2}) :
    Finite (regionBasis C.alexander S : Set (G × ℤ)) := by
  have := C.finite_generator
  obtain ⟨B, hB⟩ := exists_alexander_bound C
  refine (Set.Finite.subset ((Set.finite_univ (α := G)).prod (Set.finite_Icc (s - B) (-1)))
    fun p hp => ?_).to_subtype
  have h := hS hp
  have h1 : p.2 < 0 := h.1
  have h2 : s ≤ p.2 + C.alexander p.1 := h.2
  have := abs_lt.1 (hB p.1)
  exact ⟨trivial, ⟨by omega, by omega⟩⟩

/-- Above the greatest level the part left of the column is acyclic. -/
theorem regionRank_left_eq_zero
    (hpt : ∀ a, g < |a| → regionRank (infinityDifferential C.differential) C.alexander
      {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = a} = 0) (hs : g ≤ s + 1) :
    regionRank (infinityDifferential C.differential) C.alexander
      {p : ℤ × ℤ | p.1 < 0 ∧ s < p.2} = 0 := by
  have := C.finite_generator
  set D := infinityDifferential C.differential with hD
  set A := C.alexander with hA
  have hfin : ∀ T : Set (ℤ × ℤ), T ⊆ {p | p.1 < 0 ∧ s ≤ p.2} →
      Finite (regionBasis A T : Set (G × ℤ)) := fun T hT => finite_regionBasis_left s hT
  have key : ∀ n : ℕ, regionRank D A {p : ℤ × ℤ | p.1 < 0 ∧ s < p.2 ∧ p.2 ≤ s + n} = 0 := by
    intro n
    induction n with
    | zero =>
      refine regionRank_eq_zero_of_isEmpty fun x a ha => ?_
      simp only [Set.mem_ofPred_eq] at ha
      omega
    | succ n ih =>
      have := hfin {p : ℤ × ℤ | p.1 < 0 ∧ s < p.2 ∧ p.2 ≤ s + n} fun p hp => ⟨hp.1, hp.2.1.le⟩
      have := hfin {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = s + (n + 1 : ℕ)} fun p hp => ⟨hp.1, by
        simp only [Set.mem_ofPred_eq] at hp; omega⟩
      have hrow := regionRank_row_eq_zero C.infinityDifferential_sq (infinityDifferential_le C)
        (infinityDifferential_translate C) hpt (c := 0) (m := s + (n + 1 : ℕ)) (by omega)
      rw [regionRank_union_eq_add C.infinityDifferential_sq (infinityDifferential_le C)
        (S := {p : ℤ × ℤ | p.1 < 0 ∧ s < p.2 ∧ p.2 ≤ s + n})
        (Q := {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = s + (n + 1 : ℕ)}) ?_ ?_ ?_ ?_ (Or.inl ih), hrow, ih]
      · ext p
        simp only [Set.mem_union, Set.mem_ofPred_eq]
        omega
      · exact Set.disjoint_left.2 fun p h1 h2 => by
          simp only [Set.mem_ofPred_eq] at h1 h2
          omega
      · intro a ha q hq
        simp only [Set.mem_ofPred_eq] at ha hq
        omega
      · intro q hq a ha t h1 h2 h3 h4
        simp only [Set.mem_union, Set.mem_ofPred_eq] at ha hq ⊢
        omega
  obtain ⟨B, hB⟩ := exists_alexander_bound C
  refine Eq.trans ?_ (key (B - s).toNat)
  have e : regionBasis A {p : ℤ × ℤ | p.1 < 0 ∧ s < p.2} =
      (regionBasis A {p : ℤ × ℤ | p.1 < 0 ∧ s < p.2 ∧ p.2 ≤ s + (B - s).toNat} :
        Set (G × ℤ)) := by
    ext ⟨x, a⟩
    have : |A x| < B := hB x
    have := abs_lt.1 this
    simp only [regionBasis, Set.mem_ofPred_eq]
    omega
  rw [regionRank, regionRank, e]

/-- **The kernel of `vₛ` below the greatest level** has the homology of one level of the column. -/
theorem regionRank_belowColumn
    (hpt : ∀ a, g < |a| → regionRank (infinityDifferential C.differential) C.alexander
      {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = a} = 0) (hs : g ≤ s + 1) :
    regionRank (infinityDifferential C.differential) C.alexander (belowColumn s) =
      regionRank (infinityDifferential C.differential) C.alexander
        {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = s + 1} := by
  have := C.finite_generator
  have hleft := regionRank_left_eq_zero hpt hs
  have hrow := regionRank_row_eq_zero C.infinityDifferential_sq (infinityDifferential_le C)
    (infinityDifferential_translate C) hpt (c := -1) (m := s) (by omega)
  have hfin : ∀ T : Set (ℤ × ℤ), T ⊆ {p | p.1 < 0 ∧ s ≤ p.2} →
      Finite (regionBasis C.alexander T : Set (G × ℤ)) := fun T hT => finite_regionBasis_left s hT
  have := hfin {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = s} fun p hp => ⟨hp.1, hp.2.ge⟩
  have := hfin {p : ℤ × ℤ | p.1 < 0 ∧ s < p.2} fun p hp => ⟨hp.1, hp.2.le⟩
  have := hfin {p : ℤ × ℤ | p.1 < -1 ∧ p.2 = s} fun p hp => ⟨by
    have := hp.1; omega, hp.2.ge⟩
  have := finite_point (A := C.alexander) (G := G) (-1) s
  rw [regionRank_union_eq_add C.infinityDifferential_sq (infinityDifferential_le C)
    (S := {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = s}) (Q := {p : ℤ × ℤ | p.1 < 0 ∧ s < p.2}) ?_ ?_ ?_ ?_
    (Or.inr hleft), hleft, add_zero,
    regionRank_union_eq_add C.infinityDifferential_sq (infinityDifferential_le C)
    (S := {p : ℤ × ℤ | p.1 < -1 ∧ p.2 = s}) (Q := {p : ℤ × ℤ | p.1 = -1 ∧ p.2 = s}) ?_ ?_ ?_ ?_
    (Or.inl hrow), hrow, zero_add]
  · have h := regionRank_point_translate (A := C.alexander)
      (infinityDifferential_translate C) (-1) (s + 1)
    rw [show (-1 : ℤ) + (s + 1) = s by ring] at h
    exact h
  · ext p
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    omega
  · exact Set.disjoint_left.2 fun p h1 h2 => by
      simp only [Set.mem_ofPred_eq] at h1 h2
      omega
  · intro a ha q hq
    simp only [Set.mem_ofPred_eq] at ha hq
    omega
  · intro q hq a ha t h1 h2 h3 h4
    simp only [Set.mem_union, Set.mem_ofPred_eq] at ha hq ⊢
    omega
  · ext p
    simp only [belowColumn, Set.mem_union, Set.mem_ofPred_eq]
    omega
  · exact Set.disjoint_left.2 fun p h1 h2 => by
      simp only [Set.mem_ofPred_eq] at h1 h2
      omega
  · intro a ha q hq
    simp only [Set.mem_ofPred_eq] at ha hq
    omega
  · intro q hq a ha t h1 h2 h3 h4
    simp only [Set.mem_union, Set.mem_ofPred_eq] at ha hq ⊢
    omega

/-- A bare tower with `Vₛ = 0` at a label next to the greatest level empties that level. -/
theorem regionRank_point_eq_zero_of_isSphereClass
    (hpt : ∀ a, g < |a| → regionRank (infinityDifferential C.differential) C.alexander
      {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = a} = 0) (hs : g ≤ s + 1) (hcol : HasSphereColumn C)
    (hV : vee C s = 0) {m : ℤ} {c : (aComplex C s).Chain}
    (hc : ((aTower C s).shift m).IsSphereClass c) :
    regionRank (infinityDifferential C.differential) C.alexander
      {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = s + 1} = 0 := by
  rw [← regionRank_belowColumn hpt hs]
  have : Subsingleton (differentialHomology (regionDifferential C (belowColumn s))) := by
    refine subsingleton_of_forall_eq 0 fun a => ?_
    obtain ⟨⟨z, hz⟩, rfl⟩ := homologyMk_surjective _ a
    obtain ⟨w, hw⟩ := mem_range_of_belowColumn_cycle hcol hV hc (show
      regionDifferential C (belowColumn s) z = 0 from hz)
    exact homologyMk_eq_zero_iff.2 ⟨w, hw⟩
  exact Module.finrank_zero_of_subsingleton

section Genus

open Metric (sphere)

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {G : Type}
  {C : KnotComplex G}

/-- The levels of the column with homology are those of knot Floer homology. -/
theorem regionRank_point_ne_zero_iff
    (hmodel : GridConcordance.IsHatKnotComplex K (knotColumn C)) (a : ℤ) :
    regionRank (infinityDifferential C.differential) C.alexander
        {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = a} ≠ 0 ↔
      a ∈ Grid.levelSupport (knotColumn C) := by
  classical
  have := C.finite_generator
  obtain ⟨n, E, hE⟩ := hmodel.1
  obtain ⟨m, rfl⟩ := hE.exists_add_two
  obtain ⟨e⟩ := Surgery.nonempty_directSum_gridHomology_equiv_levelPiece
    (C := knotColumn C) (0 : Fin (m + 2)) hE.comp_eq (hmodel.2 _ E hE 0) a
  have hfin := finite_differentialHomology (levelComponent (knotColumn C).level
    (knotColumn C).level {a} (knotColumn C).d)
  have := Module.Finite.equiv e.symm
  rw [Grid.mem_levelSupport_iff_gridHomology hmodel hE 0 a,
    ← DirectSum.nontrivial_iff_exists,
    ← Surgery.finrank_levelPiece_columnComplex]
  refine ⟨fun h => ?_, fun h h0 => ?_⟩
  · exact Module.nontrivial_of_finrank_pos (R := ZMod 2)
      (Nat.pos_of_ne_zero fun h0 => h (e.finrank_eq.symm.trans h0))
  · exact (Module.finrank_pos (R := ZMod 2)).ne' (e.finrank_eq.trans h0)

/-- Beyond the genus the levels of the column are acyclic and at the genus, on both sides, not. -/
theorem regionRank_point_genus (hmodel : GridConcordance.IsHatKnotComplex K (knotColumn C)) :
    (∀ a, (Knot.genus K : ℤ) < |a| → regionRank (infinityDifferential C.differential) C.alexander
      {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = a} = 0) ∧
    regionRank (infinityDifferential C.differential) C.alexander
      {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = (Knot.genus K : ℤ)} ≠ 0 ∧
    regionRank (infinityDifferential C.differential) C.alexander
      {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = -(Knot.genus K : ℤ)} ≠ 0 := by
  classical
  have htop : (Knot.genus K : ℤ) ∈ Grid.levelSupport (knotColumn C) := by
    obtain ⟨n, E, hE⟩ := hmodel.1
    obtain ⟨m, rfl⟩ := hE.exists_add_two
    rw [Grid.mem_levelSupport_iff_gridHomology hmodel hE (0 : Fin (m + 2)),
      ← DirectSum.nontrivial_iff_exists]
    exact Grid.nontrivial_gridHomology_genus K (m + 2) E hE 0
  refine ⟨fun a ha => ?_, (regionRank_point_ne_zero_iff hmodel _).2 htop,
    (regionRank_point_ne_zero_iff hmodel _).2
      ((Grid.mem_levelSupport_neg_of_isHatKnotComplex hmodel _).1 htop)⟩
  by_contra hne
  have h := (regionRank_point_ne_zero_iff hmodel a).1 hne
  exact ha.not_ge (abs_le'.2 ⟨Grid.le_genus_of_mem_levelSupport hmodel h,
    Grid.le_genus_of_mem_levelSupport hmodel
      ((Grid.mem_levelSupport_neg_of_isHatKnotComplex hmodel a).1 h)⟩)

/-- **The outermost hooks are not lines**: with `V₀ = 0` and genus `g ≥ 1` the hat spaces of the
labels `g - 1` and `1 - g` both have dimension at least two. -/
theorem one_lt_finrank_hatSpace_outer
    (hmodel : GridConcordance.IsHatKnotComplex K (knotColumn C)) (hcol : HasSphereColumn C)
    (hC : HasFlipEquivalence C) (hV : vee C 0 = 0) (hg : 1 ≤ Knot.genus K) :
    1 < finrank (ZMod 2) (hatSpace C ((Knot.genus K : ℤ) - 1)) ∧
      1 < finrank (ZMod 2) (hatSpace C (1 - (Knot.genus K : ℤ))) := by
  have := C.finite_generator
  obtain ⟨hpt, htop, hbot⟩ := regionRank_point_genus hmodel
  set g : ℤ := (Knot.genus K : ℤ) with hgdef
  have hg' : 1 ≤ g := by omega
  constructor <;> refine (one_le_finrank hcol _).lt_of_ne fun h1 => ?_
  · have hVs : vee C (g - 1) = 0 := by rw [vee_eq_of_vee_zero hcol hC hV]; omega
    obtain ⟨x, hx⟩ := exists_isSphereClass_of_finrank_eq_one hcol h1.symm
    have := regionRank_point_eq_zero_of_isSphereClass hpt (s := g - 1) (by omega) hcol hVs hx
    rw [sub_add_cancel] at this
    exact htop this
  · have hneg : (1 : ℤ) - g = -(g - 1) := by ring
    rw [hneg] at h1
    obtain ⟨hVs, x, hx⟩ := exists_isSphereClass_swap hcol hC
      (show vee C (-(g - 1)) = g - 1 by rw [vee_eq_of_vee_zero hcol hC hV]; omega) h1.symm
    have hswap : ∀ a, regionRank (infinityDifferential C.swap.differential) C.swap.alexander
        {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = a} =
        regionRank (infinityDifferential C.differential) C.alexander
          {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = -a} := fun a => by
      have hfin := finite_point (A := C.alexander) (G := G) a 0
      have h := regionRank_swap C {p : ℤ × ℤ | p.1 = a ∧ p.2 = 0}
      rw [show Prod.swap ⁻¹' {p : ℤ × ℤ | p.1 = a ∧ p.2 = 0} =
          {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = a} from Set.ext fun p => and_comm] at h
      rw [h]
      have h' := regionRank_point_translate (A := C.alexander)
        (infinityDifferential_translate C) a (-a)
      rwa [add_neg_cancel] at h'
    have := regionRank_point_eq_zero_of_isSphereClass (g := g) (C := C.swap) (s := g - 1)
      (fun a ha => by rw [hswap]; exact hpt _ (by rwa [abs_neg])) (by omega)
      (hasSphereColumn_swap hcol hC) hVs hx
    rw [sub_add_cancel, hswap] at this
    exact hbot this

end Genus

end FurtherProofs.RationalSurgery.FarFloer.Cosmetic

end
