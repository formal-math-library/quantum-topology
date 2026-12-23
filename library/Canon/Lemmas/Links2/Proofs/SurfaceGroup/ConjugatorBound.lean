import Canon.Lemmas.Manifold3.CyclicSurgery.CappedWords
import Canon.Lemmas.Surface.SurfaceGroupCentre
import Canon.Published2.WordLength
import Canon.Surface.ConjugacyProblem.Proofs.Decider.Correct

/-!
# Bounds for conjugators in surface groups

`NormalSurfaces.Conjugacy.ConjugatorBound β` has two conditions on the orientable surface groups of
genus at least two.  The first is that the length of an element is bounded when it conjugates all
generators to short elements, and the second is the official bound for conjugators of single
elements.  Both follow from the official bound for families with one element for each generator.

* `conjugatorBound_iff`, `conjugatorBound_of_isConjugatorBound`
-/

open Canon.CharacterVariety.CharacterRigidity (SurfaceGroup)
open NormalSurfaces.Conjugacy

namespace Published2.Links.SurfaceGroup

variable {G : ℕ}

/-- The lengths of the proofs are the official word lengths for the standard generators. -/
theorem hasLengthLE_iff_wordLength {x : SurfaceGroup G} {N : ℕ} :
    HasLengthLE x N ↔ wordLength (Set.range PresentedGroup.of) x ≤ N := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine (sInf_le (a := (w.length : ℕ∞)) ?_).trans (Nat.cast_le.2 hw)
    refine ⟨w.map fun p => cond p.2 (PresentedGroup.of p.1) (PresentedGroup.of p.1)⁻¹, by simp,
      fun s hs => ?_, ?_⟩
    · obtain ⟨⟨a, b⟩, -, rfl⟩ := List.mem_map.1 hs
      cases b
      exacts [.inr ⟨a, (inv_inv _).symm⟩, .inl ⟨a, rfl⟩]
    · rw [← FreeGroup.lift_mk]
      exact DFunLike.congr_fun (FreeGroup.ext_hom _ _ fun a => by simp [PresentedGroup.of]) _
  · intro h
    obtain ⟨l, hl, hl', rfl⟩ : wordLength (Set.range PresentedGroup.of) x ∈ {n : ℕ∞ |
        ∃ w : List (SurfaceGroup G), (w.length : ℕ∞) = n ∧
          (∀ s ∈ w, s ∈ Set.range PresentedGroup.of ∨ s⁻¹ ∈ Set.range PresentedGroup.of) ∧
            w.prod = x} :=
      csInf_mem (Set.nonempty_iff_ne_empty.2 fun he => ENat.natCast_ne_top N (top_le_iff.1 (by
        rwa [wordLength, he, sInf_empty] at h)))
    rw [← hl, Nat.cast_le] at h
    suffices h1 : ∃ w : List ((Fin G × Fin 2) × Bool), w.length = l.length ∧
        PresentedGroup.mk {Canon.SurfaceWord.orientableWord G} (FreeGroup.mk w) = l.prod from
      h1.imp fun w hw => ⟨hw.1.trans_le h, hw.2⟩
    clear h hl
    induction l with
    | nil => exact ⟨[], rfl, by simp [← FreeGroup.one_eq_mk]⟩
    | cons s l ih =>
      obtain ⟨w, hw, hw'⟩ := ih fun t ht => hl' t (List.mem_cons_of_mem s ht)
      obtain ⟨a, b, rfl⟩ : ∃ (a : Fin G × Fin 2) (b : Bool), PresentedGroup.mk
          {Canon.SurfaceWord.orientableWord G} (FreeGroup.mk [(a, b)]) = s := by
        obtain ⟨a, h⟩ | ⟨a, h⟩ := hl' s List.mem_cons_self
        · exact ⟨a, true, h⟩
        · exact ⟨a, false, by rw [← inv_inv s, ← h]; rfl⟩
      exact ⟨(a, b) :: w, by simp [hw], by
        rw [List.prod_cons, ← hw', ← map_mul, FreeGroup.mul_mk, List.singleton_append]⟩

/-- **The bounds for conjugators of single elements agree**: the condition `ConjugatorBound β` of
the proofs is the official bound for single elements in the surface groups of genus at least two,
together with a bound for the elements that conjugate all generators to short elements.  This holds
for all functions `β`. -/
theorem conjugatorBound_iff (β : ℕ → ℕ → ℕ) :
    ConjugatorBound β ↔ ∀ G, 2 ≤ G →
      IsConjugatorBound (Set.range (PresentedGroup.of : _ → SurfaceGroup G)) Unit (β G) ∧
        ∀ (M : ℕ) (z : SurfaceGroup G),
          (∀ x, wordLength (Set.range PresentedGroup.of) (z * PresentedGroup.of x * z⁻¹) ≤ M) →
            wordLength (Set.range PresentedGroup.of) z ≤ β G M := by
  simp only [ConjugatorBound, IsConjugatorBound, hasLengthLE_iff_wordLength]
  refine forall₂_congr fun G hG => ?_
  constructor
  · intro h
    refine ⟨fun M u v huv ⟨y, hy⟩ => ?_, fun M => (h M).1⟩
    obtain ⟨z, hz, hz'⟩ := (h M).2 _ _ (huv ()).1 (huv ()).2 (isConj_iff.2 ⟨y, hy ()⟩)
    exact ⟨z, hz, fun _ => hz'⟩
  · rintro ⟨h1, h2⟩ M
    refine ⟨h2 M, fun c d hc hd h => ?_⟩
    obtain ⟨y, hy⟩ := isConj_iff.1 h
    obtain ⟨z, hz, hz'⟩ := h1 M (fun _ => c) (fun _ => d) (fun _ => ⟨hc, hd⟩) ⟨y, fun _ => hy⟩
    exact ⟨z, hz, hz' ()⟩

/-- The surface groups of genus at least two have no centre. -/
theorem eq_one_of_forall_commute (hG : 2 ≤ G) {y : SurfaceGroup G}
    (hy : ∀ x, Commute y (PresentedGroup.of x)) : y = 1 := by
  have e : PresentedGroup {Surface.surfaceRelator G} ≃* SurfaceGroup G := by
    have h := PresentedGroup.equivPresentedGroup {Surface.surfaceRelator G}
      (Manifold3.CyclicSurgery.handlePair G)
    rwa [Set.image_singleton, show FreeGroup.freeGroupCongr _ _ =
      Canon.SurfaceWord.orientableWord G from
        Manifold3.CyclicSurgery.map_handlePair_surfaceRelator G] at h
  have h1 : y ∈ Subgroup.center (SurfaceGroup G) := Subgroup.mem_center_iff.2 fun x => by
    have h : (MulAut.conj y).toMonoidHom = MonoidHom.id (SurfaceGroup G) :=
      PresentedGroup.ext fun x => mul_inv_eq_iff_eq_mul.2 (hy x)
    exact (mul_inv_eq_iff_eq_mul.1 (DFunLike.congr_fun h x)).symm
  have h2 : e.symm y ∈ Subgroup.center (PresentedGroup {Surface.surfaceRelator G}) :=
    Subgroup.mem_center_iff.2 fun x => e.injective (by
      simpa using Subgroup.mem_center_iff.1 h1 (e x))
  rw [Surface.center_surfaceRelator_eq_bot hG, Subgroup.mem_bot] at h2
  exact (map_eq_one_iff _ e.symm.injective).1 h2

/-- A function that officially bounds the conjugators of families of `2 G` elements in the surface
groups of genus `G`, for all `G` from two on, satisfies the condition of the proofs. -/
theorem conjugatorBound_of_isConjugatorBound {β : ℕ → ℕ → ℕ}
    (h : ∀ G, 2 ≤ G → IsConjugatorBound (Set.range (PresentedGroup.of : _ → SurfaceGroup G))
      (Fin G × Fin 2) (β G)) : ConjugatorBound β := by
  refine (conjugatorBound_iff β).2 fun G hG => ⟨fun M u v huv hz => ?_, fun M z hz => ?_⟩
  · obtain ⟨y, hy⟩ := hz
    obtain ⟨z, hz, hz'⟩ := h G hG M (fun _ => u ()) (fun _ => v ()) (fun _ => huv ())
      ⟨y, fun _ => hy ()⟩
    exact ⟨z, hz, fun _ => hz' (⟨0, by omega⟩, 0)⟩
  · have h1 : ∀ x : Fin G × Fin 2,
        wordLength (Set.range PresentedGroup.of) (PresentedGroup.of x : SurfaceGroup G) ≤ M :=
      fun x => by
        rw [← hasLengthLE_iff_wordLength]
        obtain rfl | hM := Nat.eq_zero_or_pos M
        · obtain ⟨w, hw, hx⟩ := hasLengthLE_iff_wordLength.2 (hz x)
          refine ⟨w, hw, ?_⟩
          rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hw), ← FreeGroup.one_eq_mk, map_one] at hx ⊢
          exact (conj_eq_one_iff.1 hx.symm).symm
        · exact ⟨[(x, true)], hM, rfl⟩
    obtain ⟨y, hy, hy'⟩ := h G hG M _ _ (fun x => ⟨h1 x, hz x⟩) ⟨z, fun _ => rfl⟩
    have h2 : z⁻¹ * y = 1 := eq_one_of_forall_commute hG fun x => by
      rw [commute_iff_eq, mul_assoc, mul_inv_eq_iff_eq_mul.1 (hy' x)]
      group
    rwa [← inv_mul_eq_one.1 h2] at hy

end Published2.Links.SurfaceGroup
