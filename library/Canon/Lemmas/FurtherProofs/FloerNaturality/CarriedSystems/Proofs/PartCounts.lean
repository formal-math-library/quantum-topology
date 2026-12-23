/-
Chains on a part of the generators.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CoherentPaths.Proofs.LowComplex
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.SplitCounts

/-!
# Maps of chains on a part of the generators

When no count leads from a part of the generators to the others, maps given by counts respect the
chains on this part, and so do the complexes of paths when the part is closed under classes.

## Main results

* `FurtherProofs.FloerNaturality.levelMap_comp_chainsOn_of_injective`,
  `FurtherProofs.FloerNaturality.levelMap_comp_partOn`: the maps.
* `FurtherProofs.FloerNaturality.markedCount_eq_zero`,
  `FurtherProofs.FloerNaturality.markedStrips_eq_zero`: the counts of discs and of strips.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.FlavourLevels (IsClassClosed)

noncomputable section

namespace FurtherProofs.FloerNaturality

section Counts

variable {R G₀ G H₀ H : Type*} [CommRing R] {L : Set ℤ} {ι : G₀ → G} {ν : H₀ → H}
  {c : G₀ → H₀ → ℤ → R} {c' : G → H → ℤ → R}

/-- **Maps given by counts** respect the chains on a part of the generators when the counts do. -/
theorem levelMap_comp_chainsOn_of_injective (hν : Injective ν)
    (hc : ∀ x y i, c' (ι x) (ν y) i = c x y i) (h0 : ∀ x, ∀ z ∉ range ν, ∀ i, c' (ι x) z i = 0) :
    levelMap c' L ∘ₗ chainsOn R L ι = chainsOn R L ν ∘ₗ levelMap c L := by
  have hinj : Injective (Prod.map ν id : H₀ × L → H × L) := hν.prodMap injective_id
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, levelMap,
    Finsupp.linearCombination_single, Finsupp.mapDomain_smul]
  refine congrArg (r • ·) (Eq.trans ?_ ((Finsupp.mapDomain.addMonoidHom (M := R)
    (Prod.map ν id : H₀ × L → H × L)).map_finsum_of_injective (Finsupp.mapDomain_injective hinj)
      _).symm)
  simp only [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single]
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq' _ univ (range (Prod.map ν id)),
    finsum_mem_range hinj]
  · exact finsum_congr fun q => congrArg _ (hc _ _ _)
  · refine fun q hq => iff_of_true (mem_univ _) (by_contra fun h => hq ?_)
    refine (congrArg (Finsupp.single q) (h0 p.1 q.1 (fun ⟨y, hy⟩ => h ⟨(y, q.2), ?_⟩) _)).trans
      (Finsupp.single_zero _)
    exact Prod.ext hy rfl

/-- A map that respects the chains on parts of the generators and on the others respects the
projections to these parts. -/
theorem partOn_comp_eq (hι : Injective ι) (hν : Injective ν) {φ : (G × L →₀ R) →ₗ[R] (H × L →₀ R)}
    {φ₀ : (G₀ × L →₀ R) →ₗ[R] (H₀ × L →₀ R)} (h : φ ∘ₗ chainsOn R L ι = chainsOn R L ν ∘ₗ φ₀)
    (h1 : ∀ x ∉ range ι, ∀ i, partOn R L hν (φ (Finsupp.single (x, i) 1)) = 0) :
    partOn R L hν ∘ₗ φ = φ₀ ∘ₗ partOn R L hι := by
  refine Finsupp.lhom_ext' fun ⟨x, i⟩ => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  by_cases hx : x ∈ range ι
  · obtain ⟨x, rfl⟩ := hx
    have e : Finsupp.single (ι x, i) (1 : R) = chainsOn R L ι (Finsupp.single (x, i) 1) := by simp
    have h₁ := LinearMap.congr_fun h (Finsupp.single (x, i) 1)
    have h₂ := LinearMap.congr_fun (partOn_comp_chainsOn (R := R) (L := L) hι)
      (Finsupp.single (x, i) 1)
    have h₃ := LinearMap.congr_fun (partOn_comp_chainsOn (R := R) (L := L) hν)
      (φ₀ (Finsupp.single (x, i) 1))
    rw [LinearMap.comp_apply] at h₁ h₂ h₃
    rw [e, h₂, h₁]
    exact h₃
  · rw [h1 x hx i, show partOn R L hι (Finsupp.single (x, i) 1) = 0 from Finsupp.ext fun p =>
      Finsupp.single_eq_of_ne fun h => hx ⟨p.1, congrArg Prod.fst h⟩, map_zero]

/-- Maps given by counts respect the projections to a part of the generators. -/
theorem levelMap_comp_partOn (hι : Injective ι) (hν : Injective ν)
    (hc : ∀ x y i, c' (ι x) (ν y) i = c x y i) (h0 : ∀ x, ∀ z ∉ range ν, ∀ i, c' (ι x) z i = 0)
    (h1 : ∀ x ∉ range ι, ∀ y i, c' x (ν y) i = 0) :
    partOn R L hν ∘ₗ levelMap c' L = levelMap c L ∘ₗ partOn R L hι := by
  refine partOn_comp_eq hι hν (levelMap_comp_chainsOn_of_injective hν hc h0) fun x hx i => ?_
  rw [levelMap, Finsupp.linearCombination_single, one_smul]
  refine finsum_induction (fun v => partOn R L hν v = 0) (map_zero _)
    (fun u v hu hv => by rw [map_add, hu, hv, add_zero]) fun q => Finsupp.ext fun p => ?_
  by_cases h : q = Prod.map ν id p
  · rw [h]
    exact Finsupp.single_eq_same.trans (h1 x hx p.1 _)
  · exact Finsupp.single_eq_of_ne (Ne.symm h)

/-- The variable respects the projections to a part of the generators. -/
theorem partOn_comp_lowerLevel (hι : Injective ι) :
    partOn R L hι ∘ₗ lowerLevel R G L = lowerLevel R G₀ L ∘ₗ partOn R L hι := by
  refine partOn_comp_eq hι hι (lowerLevel_comp_chainsOn ι) fun x hx i => ?_
  rw [lowerLevel, Finsupp.linearCombination_single, one_smul]
  split_ifs
  · exact Finsupp.ext fun p => Finsupp.single_eq_of_ne fun h => hx ⟨p.1, congrArg Prod.fst h⟩
  · exact map_zero _

end Counts

variable {D : PointedDiagram} {S S' : Set D.Generator} {m : Fin D.k} {X : MarkedSurface D.Surface}
  (hS' : IsClassClosed D S')
include hS'

/-- No discs lead from a closed part of the generators to the others. -/
theorem markedCount_eq_zero {x y : S} (h : ¬((x : D.Generator) ∈ S' ↔ (y : D.Generator) ∈ S')) (P)
    (n : ℤ) : markedCount m S X P x y n = 0 := by
  by_contra hne
  have := isClassClosed_markedGenerator (X := X) hS' _ _
    (FlavourLevels.nonempty_cls_of_count_ne_zero hne)
  rw [(markedGenerator D X).injective.mem_set_image,
    (markedGenerator D X).injective.mem_set_image] at this
  exact h this

/-- No strips lead from a closed part of the generators to the others. -/
theorem markedStrips_eq_zero {x y : S} (h : ¬((x : D.Generator) ∈ S' ↔ (y : D.Generator) ∈ S')) (K)
    (n : ℤ) : markedStrips m S X K x y n = 0 := by
  by_contra hne
  obtain ⟨-, φ, -⟩ := nonempty_of_ncard_ne_zero fun h => hne (by
    rw [markedStrips, continuationCount, h, Nat.cast_zero])
  have := isClassClosed_markedGenerator (X := X) hS' _ _ ⟨φ⟩
  rw [(markedGenerator D X).injective.mem_set_image,
    (markedGenerator D X).injective.mem_set_image] at this
  exact h this

end FurtherProofs.FloerNaturality
