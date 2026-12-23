/-
The scalar state sum across a bubble H-move.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.CrushSteps
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Moves.Bubble
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Steps.NumberedCells
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Steps.PillowLinks
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.Steps.PillowNumberings

/-!
# The step of a bubble

With positive numberings that agree on the kept tetrahedra the complexes of the two sides of a
bubble H-move differ by a bubble move of complexes. A class has admissible colourings on both
sides with equal values on the kept edges, so the scalar sums agree.

## Main results

* `SpineCalculus.BubbleHMove.exists_bubble`: the bubble move of the complexes.
* `SpineCalculus.exists_rankedSum_eq_of_bubbleHMove`: the scalar sum across a bubble H-move.
-/

open TuraevViro TuraevViro.GluedTetrahedra RelativeModular
open Equiv (Perm)
open scoped Manifold

universe w₁ w v

noncomputable section

namespace SpineCalculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {L L' : Set M}
  {H : HTriangulation M L} {H' : HTriangulation M L'} {π : H.tri.Tet → Perm (Fin 4)}
  {π' : H'.tri.Tet → Perm (Fin 4)}

namespace BubbleHMove

variable (m : BubbleHMove H H')

/-- **The bubble move of the complexes.** With numberings that agree on the kept tetrahedra the
larger complex goes to the smaller by a bubble move which keeps these. -/
theorem exists_bubble (hπ : H.tri.IsPositiveNumbering o π)
    (hπ' : H'.tri.IsPositiveNumbering o π') (hkeep : ∀ t, π' (m.keep t).1 = π t) :
    ∃ N : (toTetComplex H' hπ').Bubble (toTetComplex H hπ),
      ∀ t, N.tet (.inl t) = (m.keep t).1 := by
  classical
  obtain ⟨V, hV, hVnew⟩ := m.exists_vertexEquiv
  obtain ⟨T, hT, hT'⟩ := m.exists_tetEquiv
  obtain ⟨EF, hFk, hFc, hFp, hFi⟩ := m.exists_faceEquiv
  obtain ⟨E, hEk, hEold, hEnew⟩ := m.exists_edgeEquiv
  -- the first tetrahedron is the one with the named vertices `1, 0, 2, 3` in positive order
  obtain ⟨p₀, hp₀⟩ : ∃ p, Perm.sign (π' (m.pillow p)) * Perm.sign (m.label p) = -1 := by
    rcases Int.units_eq_one_or (Perm.sign (π' (m.pillow 0)) * Perm.sign (m.label 0)) with h | h
    · exact ⟨0 + 1, by rw [m.sign_numbering_pillow_succ hπ' 0, h]⟩
    · exact ⟨0, h⟩
  have hcases : ∀ p : Fin 2, p = p₀ ∨ p = p₀ + 1 :=
    (show ∀ q p : Fin 2, p = q ∨ p = q + 1 by decide) p₀
  have hne : p₀ + 1 ≠ p₀ := (show ∀ q : Fin 2, q + 1 ≠ q by decide) p₀
  let u : Fin 3 → Fin 3 := ![1, 0, 2]
  have hu : ∀ i, u (u i) = i := by decide
  let uE : Fin 3 ≃ Fin 3 := ⟨u, u, hu, hu⟩
  let fF : (H.tri.Face ⊕ Unit) ⊕ Fin 3 → H'.tri.Face := Sum.elim
    (Sum.elim (fun g => if h : g = m.openedFace then EF (.inr (.inl p₀)) else EF (.inl ⟨g, h⟩))
      fun _ => EF (.inr (.inl (p₀ + 1))))
    fun q => EF (.inr (.inr (u q)))
  have hFbase : fF (.inl (.inl m.openedFace)) = EF (.inr (.inl p₀)) := dif_pos rfl
  have hFne : ∀ g (h : g ≠ m.openedFace), fF (.inl (.inl g)) = EF (.inl ⟨g, h⟩) :=
    fun g h => dif_neg h
  have hFbij : Function.Bijective fF := by
    refine ⟨?_, fun f' => ?_⟩
    · rintro ((g | ⟨⟩) | q) ((g' | ⟨⟩) | q') heq
      all_goals try rcases eq_or_ne g m.openedFace with rfl | hg
      all_goals try rcases eq_or_ne g' m.openedFace with rfl | hg'
      all_goals
        simp only [fF, Sum.elim_inl, Sum.elim_inr, dif_neg, *, not_false_eq_true,
          EmbeddingLike.apply_eq_iff_eq, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
          Subtype.mk.injEq, hne.symm] at heq ⊢
      all_goals first
        | exact heq
        | exact uE.injective heq
    · obtain ⟨⟨g, hg⟩ | p | q, rfl⟩ := EF.surjective f'
      · exact ⟨.inl (.inl g), hFne g hg⟩
      · rcases hcases p with rfl | rfl
        exacts [⟨.inl (.inl m.openedFace), hFbase⟩, ⟨.inl (.inr ()), rfl⟩]
      · exact ⟨.inr (u q), by simp only [fF, Sum.elim_inr, hu]⟩
  let ν : Perm (Fin 4) := Equiv.swap 0 1
  let order : Fin 2 → Perm (Fin 4) := fun j =>
    (π' (m.pillow (p₀ + j)))⁻¹ * m.label (p₀ + j) * ν
  have horder : ∀ j a, π' (m.pillow (p₀ + j)) (order j a) = m.label (p₀ + j) (ν a) := fun j a => by
    simp [order]
  let rim : Fin 4 → Fin 4 → H.tri.Edge := fun a b =>
    edgeOf H.tri m.outerSide.1 (m.outerMap (ν a)) (m.outerMap (ν b))
  have hrim02 : rim 0 2 = m.oldEdge := rfl
  refine ⟨{
    vertexMap := ⟨fun x => V (.inl x), V.injective.comp Sum.inl_injective⟩
    edge := (Equiv.sumCongr (Equiv.refl _) uE).trans E
    face := Equiv.ofBijective fF hFbij
    tet := (Equiv.sumCongr (Equiv.refl _) (Equiv.addLeft p₀)).trans T
    order := order
    sign_order := ?sign_order
    point := fun a => cornerVertex H' (m.pillow p₀) (m.label p₀ (ν a))
    vertex_new := ?vertex_new
    rim := rim
    edge_new := ?edge_new
    base := m.openedFace
    face_new := ?face_new
    vertex_kept := ?vertex_kept
    edge_kept := ?edge_kept
    face_kept := ?face_kept
    link_kept := ?link_kept
    rim_mem := m.oldEdge_mem_link
    rim_notMem := ?rim_notMem
    link_new := ?link_new }, hT⟩
  case sign_order =>
    intro j
    have hν : Perm.sign ν = -1 := Equiv.Perm.sign_swap (by decide)
    simp only [order, map_mul, map_inv, Int.units_inv_eq_self, hν]
    fin_cases j
    · simp [hp₀]
    · simp [m.sign_numbering_pillow_succ hπ' p₀, hp₀]
  case vertex_new =>
    intro j a
    show cornerVertex H' (T (.inr (p₀ + j))) (π' (T (.inr (p₀ + j))) (order j a)) = _
    rw [hT', horder]
    rcases hcases (p₀ + j) with h | h <;> rw [h]
    exact Subtype.ext (corner_bubble_swap H'.quasiRegular.1 m.toBubbleMove p₀ (ν a))
  case edge_new =>
    intro j a b hab
    show edgeOf H'.tri (T (.inr (p₀ + j))) (π' (T (.inr (p₀ + j))) (order j a))
      (π' (T (.inr (p₀ + j))) (order j b)) =
        E (Sum.map id u (TetComplex.bubbleEdge rim a b))
    rw [hT', horder, horder]
    rcases eq_or_ne b 3 with rfl | hb
    · have key : ∀ a : Fin 4, a < 3 → Equiv.swap 0 1 a = (![1, 0, 2] (if a = 0 then 0
          else if a = 1 then 1 else 2) : Fin 3).castSucc ∧ Equiv.swap 0 1 (3 : Fin 4) = 3 := by
        decide
      obtain ⟨ha, h3⟩ := key a hab
      rw [show ν 3 = 3 from h3, edgeOf_swap, show ν a = _ from ha, hEnew]
      rfl
    · have key : ∀ a b : Fin 4, a < b → b ≠ 3 →
          Equiv.swap 0 1 a ≠ 3 ∧ Equiv.swap 0 1 b ≠ 3 := by decide
      obtain ⟨hv, hw⟩ := key a b hab hb
      rw [show TetComplex.bubbleEdge rim a b = .inl (rim a b) from if_neg hb]
      exact hEold _ _ _ (ν.injective.ne hab.ne) hv hw
  case face_new =>
    intro j a
    rw [faceOf_toTetComplex]
    show faceAt H'.tri (T (.inr (p₀ + j)), π' (T (.inr (p₀ + j))) (order j a)) =
      fF (TetComplex.bubbleFace m.openedFace j a)
    rw [hT', horder]
    fin_cases a
    · exact hFi (p₀ + j) 1
    · exact hFi (p₀ + j) 0
    · exact hFi (p₀ + j) 2
    · refine (hFp (p₀ + j)).trans ?_
      fin_cases j
      · simp [TetComplex.bubbleFace, hFbase]
      · rfl
  case vertex_kept =>
    intro t a
    show cornerVertex H' (T (.inl t)) (π' (T (.inl t)) a) = V (.inl (cornerVertex H t (π t a)))
    rw [hT, hkeep, hV]
  case edge_kept =>
    intro t a b hab
    show edgeOf H'.tri (T (.inl t)) (π' (T (.inl t)) a) (π' (T (.inl t)) b) =
      E (.inl (edgeOf H.tri t (π t a) (π t b)))
    rw [hT, hkeep]
    exact hEk t _ _ ((π t).injective.ne hab)
  case face_kept =>
    intro t a
    rw [faceOf_toTetComplex, faceOf_toTetComplex]
    show ∃ x, faceAt H'.tri (T (.inl t), π' (T (.inl t)) a) = fF (.inl x) ∧
      faceAt H.tri (t, π t a) = Sum.elim id (fun _ => m.openedFace) x
    rw [hT, hkeep]
    rcases eq_or_ne (faceAt H.tri (t, π t a)) m.openedFace with h | h
    · obtain ⟨p, hx⟩ := m.exists_bubbleSide_eq h
      have hx' : faceAt H'.tri ((m.keep t).1, π t a) = EF (.inr (.inl p)) := by
        rw [← hFc p, ← hx]
      rcases hcases p with rfl | rfl
      · exact ⟨.inl m.openedFace, by rw [hx', hFbase], h⟩
      · exact ⟨.inr (), hx', h⟩
    · exact ⟨.inl (faceAt H.tri (t, π t a)), by rw [hFk t _ h, hFne _ h], rfl⟩
  case link_kept =>
    intro e he
    obtain ⟨t, a, b, hab, rfl⟩ := exists_edgeOf_eq e
    show E (.inl (edgeOf H.tri t a b)) ∈ H'.linkEdges ↔ _
    rw [← hEk t a b hab, m.edgeOf_keep_mem_link_iff hab]
    exact and_iff_left he
  case rim_notMem =>
    show E (.inl m.oldEdge) ∉ H'.linkEdges
    obtain ⟨t, a, b, hab, he⟩ := exists_edgeOf_eq m.oldEdge
    rw [← he, ← hEk t a b hab, m.edgeOf_keep_mem_link_iff hab]
    exact fun h => h.2 he
  case link_new =>
    intro i
    show E (.inr (u i)) ∈ H'.linkEdges ↔ i ≠ 1
    rw [← hEnew 0, m.newEdge_mem_link_iff]
    revert i
    decide

end BubbleHMove

variable {G : Type w₁} [AddCommGroup G] {X : Set G} {k : Type w} [Field k] {Λ : Type v}
  [DecidableEq Λ]

/-- **The state sum across a bubble H-move.** For any positive numberings on both sides a class
has admissible colourings with equal scalar sums. -/
theorem exists_rankedSum_eq_of_bubbleHMove (S : SymbolSystem G X k Λ) (hS : S.IsRankFree)
    (hX : IsSmallSymmetric X) (φ : FirstCohomologyClass M G) (m : BubbleHMove H H')
    (hπ : H.tri.IsPositiveNumbering o π) (hπ' : H'.tri.IsPositiveNumbering o π') :
    ∃ (Φ : H.Colouring G) (Φ' : H'.Colouring G) (rk : (toTetComplex H hπ).Vertex ↪ ℕ)
      (rk' : (toTetComplex H' hπ').Vertex ↪ ℕ), Φ.IsAdmissible X ∧ Φ'.IsAdmissible X ∧
      Φ.Represents φ ∧ Φ'.Represents φ ∧
      (toTetComplex H hπ).rankedSum rk S (toColouring H Φ hπ) =
        (toTetComplex H' hπ').rankedSum rk' S (toColouring H' Φ' hπ') := by
  obtain ⟨ψ, ψ', hψ, hψ', ha, ha', hval⟩ := exists_admissible_of_bubbleHMove hX m φ
  obtain ⟨π'', hπ'', hkeep⟩ := exists_isPositiveNumbering_of_crushesTo m.crushes
    (Subtype.val_injective.comp m.keep.injective) H.quasiRegular H'.quasiRegular hπ
  obtain ⟨N, hN⟩ := m.exists_bubble hπ hπ'' hkeep
  let K := toTetComplex H' hπ''
  let K₀ := toTetComplex H hπ
  let Φ := toColouring H (cocycleColouring H ψ) hπ
  let Φ' := toColouring H' (cocycleColouring H' ψ') hπ''
  have hext : N.Extends Φ' Φ := by
    intro e v hv
    obtain ⟨t, a, b, hab, rfl⟩ := K₀.exists_edge_eq e
    have key : ∀ a b, a ≠ b →
        Φ'.value (N.edge (.inl (K₀.edge t a b))) (N.vertexMap (K₀.vertex t a)) =
          Φ.value (K₀.edge t a b) (K₀.vertex t a) := fun a b hab => by
      rw [← N.edge_kept t a b hab, ← N.vertex_kept, hN]
      change Φ'.value (edgeOf _ _ _ _) (cornerVertex _ _ _) =
        Φ.value (edgeOf _ _ _ _) (cornerVertex _ _ _)
      rw [toColouring_value _ _ _ _ ((π'' _).injective.ne hab),
        toColouring_value _ _ _ _ ((π t).injective.ne hab), hkeep, hval]
    rw [K₀.ends_edge _ a b hab, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact key a b hab
    · rw [← K₀.edge_symm t a b]
      exact key b a hab.symm
  let rk : K₀.Vertex ↪ ℕ := (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding
  let rk'' : K.Vertex ↪ ℕ := (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding
  let rk' : (toTetComplex H' hπ').Vertex ↪ ℕ :=
    (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding
  refine ⟨cocycleColouring H ψ, cocycleColouring H' ψ', rk, rk', ha, ha',
    cocycleColouring_represents H hψ, cocycleColouring_represents H' hψ', ?_⟩
  rw [← rankedSum_eq_of_numberings hS hπ'' hπ' ha' rk'' rk']
  exact (N.rankedSum_eq hS hext (toColouring_isAdmissible H' _ hπ'' ha') rk'' rk).symm

end SpineCalculus

end
