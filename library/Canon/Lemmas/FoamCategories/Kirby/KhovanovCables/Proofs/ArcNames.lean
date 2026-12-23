/-
Names of the arcs of a drawn link.
-/
import Canon.Bridge.Proofs.LevineZemke.LinearDots
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CodeLines
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.DrawnArcs

/-!
# Names of arcs

If a drawn link lies in disjoint closed sets, each of its arcs lies in one of them, and so do the
arcs of each strand of a crossing.

## Main results

* `FoamCat.exists_arcName`: arcs are named after the sets.
* `FoamCat.isOver_freeCircle`: connected parts of free circles.
-/

noncomputable section

open Canon.LinkHomology Set KhRTwo

namespace FoamCat

/-- A connected set in finitely many disjoint closed sets lies in one of them. -/
theorem exists_subset_of_isPreconnected {X ι : Type*} [TopologicalSpace X] {F : Set ι}
    (hF : F.Finite) {K : ι → Set X} (hK : ∀ k ∈ F, IsClosed (K k))
    (hdisj : ∀ k ∈ F, ∀ l ∈ F, k ≠ l → Disjoint (K k) (K l)) {S : Set X} (hS : IsPreconnected S)
    (hne : S.Nonempty) (hcov : ∀ P ∈ S, ∃ k ∈ F, P ∈ K k) : ∃ k ∈ F, S ⊆ K k := by
  obtain ⟨P, hP⟩ := hne
  obtain ⟨k, hk, hPk⟩ := hcov P hP
  have hcl : IsClosed (⋃ l ∈ F \ {k}, K l) :=
    (hF.subset sdiff_subset).isClosed_biUnion fun l hl => hK l hl.1
  have hdis : Disjoint (K k) (⋃ l ∈ F \ {k}, K l) :=
    disjoint_iUnion₂_right.2 fun l hl => hdisj k hk l hl.1 (Ne.symm hl.2)
  have hsub : S ⊆ K k ∪ ⋃ l ∈ F \ {k}, K l := by
    intro Q hQ
    obtain ⟨l, hl, hu⟩ := hcov Q hQ
    by_cases h : l = k
    · exact Or.inl (h ▸ hu)
    · exact Or.inr (mem_iUnion₂.2 ⟨l, ⟨hl, h⟩, hu⟩)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hS (K k) _ (hK k hk) hcl hsub
    (by rw [hdis.inter_eq, inter_empty]) with h | h
  · exact ⟨k, hk, h⟩
  · exact absurd (h hP) (disjoint_left.1 hdis hPk)

variable {Z : Canon.DrawnDiagram}

/-- **Names of the arcs**: the edges and free circles of a drawn link in finitely many disjoint
closed sets are named after these sets. -/
theorem exists_arcName {ι : Type*} {F : Set ι} (hF : F.Finite)
    {K : ι → Set (EuclideanSpace ℝ (Fin 3))} (hK : ∀ k ∈ F, IsClosed (K k))
    (hdisj : ∀ k ∈ F, ∀ l ∈ F, k ≠ l → Disjoint (K k) (K l))
    (hcov : ∀ P ∈ Z.link.image, ∃ k ∈ F, P ∈ K k) :
    ∃ name : CodeArc Z.diagram → ι,
      (∀ c s, name (codeArc _ (.inl (c, s + 2))) = name (codeArc _ (.inl (c, s)))) ∧
      ∀ q, ∀ P ∈ Z.link.image, IsSingle Z P → IsOver Z q (planePoint P) → ∀ k ∈ F, P ∈ K k →
        name (codeArc _ q) = k := by
  have hN : ∀ i : Fin Z.link.numComponents, ∃ k ∈ F, ∀ u, Z.link.curve i u ∈ K k := by
    intro i
    obtain ⟨k, hk, h⟩ := exists_subset_of_isPreconnected hF hK hdisj
      (isPreconnected_range (Z.link.smooth i).continuous) (range_nonempty _) (by
        rintro _ ⟨u, rfl⟩
        exact hcov _ (mem_iUnion.2 ⟨i, u, rfl⟩))
    exact ⟨k, hk, fun u => h ⟨u, rfl⟩⟩
  choose N hNF hN using hN
  refine ⟨Quotient.lift (fun q => N (pointComponent Z q)) ?_, fun c s =>
    congrArg N (pointComponent_opposite Z (c, s)), fun q P hP hs hq k hk hPk => ?_⟩
  · rintro p q (rfl | ⟨z, rfl, rfl⟩)
    · rfl
    · exact congrArg N (pointComponent_edge Z z)
  · obtain ⟨⟨i, u⟩, hl, hu, -⟩ := hq.exists_liesOn
    obtain rfl : i = pointComponent Z q := Canon.LinkDiagram.Drawing.LiesOn.fst_eq_pointComponent hl
    have he : Z.link.curve (pointComponent Z q) u = P := hs _ (mem_iUnion.2 ⟨_, u, rfl⟩) hu
    by_contra hne
    exact disjoint_left.1 (hdisj _ (hNF _) k hk hne) (he ▸ hN (pointComponent Z q) u) hPk

/-- **A connected part of the link that meets a free circle** lies on it. -/
theorem isOver_freeCircle {k : Fin Z.diagram.numFreeCircles} {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : IsPreconnected S) (hsub : S ⊆ Z.link.image) {u : ℝ}
    (hu : Z.link.curve (Z.drawing.freeCircle k).1 u ∈ S) {P : EuclideanSpace ℝ (Fin 3)}
    (hP : P ∈ S) : IsOver Z (.inr k) (planePoint P) := by
  obtain ⟨i, -, hi⟩ := exists_subset_of_isPreconnected (finite_univ (α := Fin Z.link.numComponents))
    (K := fun i => range (Z.link.curve i)) (fun i _ => by
      rw [← (Z.link.periodic i).image_Icc one_pos 0]
      exact (isCompact_Icc.image (Z.link.smooth i).continuous).isClosed)
    (fun i _ j _ hij => disjoint_left.2 (by
      rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
      exact hij (Z.link.eq_imp _ _ _ _ ht).1.symm)) hS ⟨_, hu⟩
    (fun Q hQ => (mem_iUnion.1 (hsub hQ)).imp fun i hi => ⟨mem_univ _, hi⟩)
  obtain ⟨v, hv⟩ := hi hu
  obtain rfl := (Z.link.eq_imp _ _ _ _ hv).1
  obtain ⟨w, rfl⟩ := hi hP
  refine isOver_of_liesOn rfl fun hd => ?_
  obtain ⟨x, hx, -⟩ := (isDoublePoint_iff_strand Z.drawing).1 hd
  exact (Z.drawing.freeCircle k).2 x hx

end FoamCat

end
