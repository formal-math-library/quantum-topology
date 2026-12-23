/-
Maps of four-manifolds which are standard over the skeletons of a triangulation.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.Move
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.SimplexTube

/-!
# Maps which are standard over the skeletons of a triangulation

Let a four-manifold over the triangulated four-manifold `N` be standard over the simplices of
dimension less than `k`.  If it can be made standard over one cell of dimension `k` after the other,
then it can be made standard over all simplices of dimension `k`.

## Main definitions

* `HandleCalculus.Gompf.skeleton`: the union of the simplices with at most `m` vertices.
* `HandleCalculus.Gompf.IsSimplexTube`: a tube about the interior of a simplex.

## Main results

* `HandleCalculus.Gompf.exists_isStandardOver_simplices`,
  `HandleCalculus.Gompf.exists_isMoveOver_simplices`: the step from one skeleton to the next.
* `HandleCalculus.Gompf.skeleton_five`: the largest skeleton is the whole manifold.
-/

open Set Function
open HandleCalculus.Wall (ClosedFour)
open FurtherTheorems.StableTheory (FourOver)
open EulerVect (carrier mem_simplex_iff_carrier_subset)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {N : ClosedFour} {k l : ℕ} {T : TriangulationB N.carrier}

/-- The points of the simplices with at most `m` vertices. -/
def skeleton {X : Type*} [TopologicalSpace X] (T : TriangulationB X) (m : ℕ) : Set X :=
  {x | (carrier T x).card ≤ m}

/-- A simplex of a four-manifold has at most five vertices. -/
theorem skeleton_five (hT : T.IsOfClass (𝓡∂ 4) ∞) : skeleton T 5 = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (EulerVect.carrier_nonempty x).card_pos.ne'
  let s : T.Simplex k := ⟨carrier T x, EulerVect.carrier_mem_faces x, hk⟩
  let D : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv (𝓡 k) (𝓡∂ 4) (simplexDisc s) 0
  have h2 := LinearMap.finrank_le_finrank_of_injective (f := D.toLinearMap)
    (injective_mfderiv_simplexDisc hT 0)
  rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h2
  exact hk.trans_le (Nat.succ_le_succ h2)

/-- A tube about the interior of a simplex, which meets only the simplices of which it is a face. -/
structure IsSimplexTube (s : T.Simplex k) (φ : CellModel k l → N.carrier) : Prop extends
    IsCellTube N φ where
  subset_carrier : ∀ p, s.1 ⊆ carrier T (φ p)
  mem_simplex_iff : ∀ p, φ p ∈ T.simplex s.1 ↔ p.2 = 0

/-- A tube about the interior of a simplex is disjoint from the simplices of smaller dimension. -/
theorem IsSimplexTube.disjoint_skeleton {s : T.Simplex k} {φ : CellModel k l → N.carrier}
    (hφ : IsSimplexTube s φ) : Disjoint (skeleton T k) (range φ) := by
  rw [disjoint_right]
  rintro _ ⟨p, rfl⟩ h
  have h1 := Finset.card_le_card (hφ.subset_carrier p)
  rw [s.2.2] at h1
  exact absurd (h1.trans h) (by omega)

/-- The end of the cell of a tube about the interior of a simplex is a part of the simplex. -/
theorem IsSimplexTube.isStandardOver_end {s : T.Simplex k} {φ : CellModel k l → N.carrier}
    (hφ : IsSimplexTube s φ) {M : ClosedFour} {f : M.carrier → N.carrier}
    (h : IsStandardOver f (T.simplex s.1 \ φ '' {p | ‖p.1‖ < 1 ∧ p.2 = 0})) :
    IsStandardOver f (φ '' {p | 1 ≤ ‖p.1‖ ∧ p.2 = 0}) := h.mono <| by
  rintro _ ⟨p, ⟨h1, h2⟩, rfl⟩
  exact ⟨(hφ.mem_simplex_iff p).2 h2, fun ⟨q, ⟨h3, _⟩, he⟩ => h3.not_ge (hφ.injective he ▸ h1)⟩

/-- A relation of four-manifolds over `N`, reflexive and transitive, and a property of them.  From
one skeleton to the next: if the property allows to make a manifold standard over each single cell
of dimension `k`, by a change near the cell, then it does so for the skeleton. -/
theorem exists_isStandardOver_simplices {R : FourOver N.carrier → FourOver N.carrier → Prop}
    (hR : ∀ A, R A A) (hRt : ∀ {A B C}, R A B → R B C → R A C) {P : FourOver N.carrier → Prop}
    (hT : T.IsOfClass (𝓡∂ 4) ∞) (hkl : k + l = 4)
    (hcell : ∀ (s : T.Simplex k) (φ : CellModel k l → N.carrier), IsSimplexTube s φ → ∀ A, P A →
      IsStandardOver A.map (skeleton T k) →
      IsStandardOver A.map (T.simplex s.1 \ φ '' {p | ‖p.1‖ < 1 ∧ p.2 = 0}) →
      ∃ B K, IsCompact K ∧ K ⊆ range φ ∧ R A B ∧ AgreeOver A B Kᶜ ∧ P B ∧
        IsStandardOver B.map (φ '' {p | p.2 = 0})) {A : FourOver N.carrier} (hA : P A)
    (hs : IsStandardOver A.map (skeleton T k)) :
    ∃ B, R A B ∧ AgreeOver A B (skeleton T k) ∧ P B ∧
      IsStandardOver B.map (skeleton T (k + 1)) := by
  classical
  have key : ∀ F : Finset (T.Simplex k), ∃ B, R A B ∧ AgreeOver A B (skeleton T k) ∧ P B ∧
      IsStandardOver B.map (skeleton T k ∪ ⋃ s ∈ F, T.simplex s.1) := fun F => by
    induction F using Finset.induction_on with
    | empty => exact ⟨A, hR A, .refl A _, hA, by simpa using hs⟩
    | insert s F hsF ih =>
      obtain ⟨B, hAB, hB, hPB, hBs⟩ := ih
      have hBk := hBs.mono subset_union_left
      obtain ⟨φ, h1, h2, h3, h4, -⟩ := exists_isCellTube_simplex hT s hkl
        (isOpen_setOf_isStandardAt B.map.continuous) fun x hx => hBk x
          (Nat.lt_succ_iff.1 ((Finset.card_lt_card hx).trans_eq s.2.2))
      have hφ : IsSimplexTube s φ := ⟨h1, h2, h3⟩
      obtain ⟨C, K, hK, hKφ, hBC, hC, hPC, hCs⟩ := hcell s φ hφ B hPB hBk
        fun q hq => (h4 hq.1).resolve_right hq.2
      have hoff : ∀ q, q ∉ range φ → IsStandardAt B.map q → IsStandardAt C.map q := fun q hq =>
        hC.isStandardAt hK.isClosed.isOpen_compl fun h => hq (hKφ h)
      refine ⟨C, hRt hAB hBC, hB.trans (hC.mono fun q hq h =>
        disjoint_left.1 hφ.disjoint_skeleton hq (hKφ h)), hPC, ?_⟩
      rintro q (hq | hq)
      · exact hoff q (disjoint_left.1 hφ.disjoint_skeleton hq) (hBk q hq)
      obtain ⟨t, ht, hqt⟩ := mem_iUnion₂.1 hq
      by_cases hqφ : q ∈ range φ
      · obtain ⟨p, rfl⟩ := hqφ
        have h6 : s = t := Subtype.ext (Finset.eq_of_subset_of_card_le
          ((h2 p).trans (mem_simplex_iff_carrier_subset.1 hqt)) (by rw [s.2.2, t.2.2]))
        exact hCs _ ⟨p, (h3 p).1 (h6 ▸ hqt), rfl⟩
      · refine hoff q hqφ ?_
        rcases Finset.mem_insert.1 ht with rfl | ht
        · exact (h4 hqt).resolve_right fun ⟨p, _, hp⟩ => hqφ ⟨p, hp⟩
        · exact hBs q (.inr (mem_iUnion₂.2 ⟨t, ht, hqt⟩))
  obtain ⟨B, h1, h2, h3, h4⟩ := key Finset.univ
  refine ⟨B, h1, h2, h3, fun q hq => h4 q ?_⟩
  rcases (show (carrier T q).card ≤ k + 1 from hq).lt_or_eq with h | h
  · exact .inl (Nat.lt_succ_iff.1 h)
  · exact .inr (mem_iUnion₂.2 ⟨⟨carrier T q, EulerVect.carrier_mem_faces q, h⟩, Finset.mem_univ _,
      mem_simplex_iff_carrier_subset.2 subset_rfl⟩)

/-- **From one skeleton to the next** by sums with copies of `S² × S²`. -/
theorem exists_isMoveOver_simplices {P : FourOver N.carrier → Prop} (hT : T.IsOfClass (𝓡∂ 4) ∞)
    (hkl : k + l = 4)
    (hcell : ∀ (s : T.Simplex k) (φ : CellModel k l → N.carrier), IsSimplexTube s φ →
      ∀ A, IsAdmissible A → P A → IsStandardOver A.map (skeleton T k) →
      IsStandardOver A.map (T.simplex s.1 \ φ '' {p | ‖p.1‖ < 1 ∧ p.2 = 0}) →
      ∃ B K, IsCompact K ∧ K ⊆ range φ ∧ IsMoveOver K A B ∧ P B ∧
        IsStandardOver B.map (φ '' {p | p.2 = 0})) {A : FourOver N.carrier} (hA : IsAdmissible A)
    (hPA : P A) (hs : IsStandardOver A.map (skeleton T k)) :
    ∃ B, IsMoveOver (skeleton T k)ᶜ A B ∧ P B ∧ IsStandardOver B.map (skeleton T (k + 1)) := by
  obtain ⟨B, ⟨h1, h2⟩, h3, ⟨-, h4⟩, h5⟩ := exists_isStandardOver_simplices
    (R := fun A B => (∃ n, BordismB.IsStabilisation n A.space B.space) ∧
      (IsAdmissible A → IsAdmissible B)) (P := fun A => IsAdmissible A ∧ P A)
    (fun A => ⟨⟨0, BordismB.Equiv.refl _⟩, id⟩)
    (fun ⟨⟨m, hm⟩, h⟩ ⟨⟨n, hn⟩, h'⟩ => ⟨⟨m + n, stabilisation_add hm hn⟩, h' ∘ h⟩) hT hkl
    (fun s φ hφ A ⟨hA, hPA⟩ hs hφs => by
      obtain ⟨B, K, hK, hKφ, h, hPB, hB⟩ := hcell s φ hφ A hA hPA hs hφs
      exact ⟨B, K, hK, hKφ, ⟨h.exists_isStabilisation, h.isAdmissible⟩, h.agreeOver,
        ⟨h.isAdmissible hA, hPB⟩, hB⟩) ⟨hA, hPA⟩ hs
  exact ⟨B, ⟨h1, by rwa [compl_compl], h2⟩, h4, h5⟩

end HandleCalculus.Gompf
