/-
Kauffman's local relations for the classes of framed tangles.
-/
import Canon.Lemmas.FurtherNotions.UndirectedTangle.KauffmanClass

/-!
# Kauffman's local relations for framed tangles

The classes of framed tangles in the Kauffman tangle algebra satisfy Kauffman's local relations,
with any tangles below and above a region and vertical strands beside it.

## Main results

* `FurtherNotions.UndirectedTangle.place_ofRows`: rows in the place of some strands.
* `FurtherNotions.UndirectedTangle.kauffmanClass_skein`,
  `FurtherNotions.UndirectedTangle.kauffmanClass_curl_pos`,
  `FurtherNotions.UndirectedTangle.kauffmanClass_curl_neg`,
  `FurtherNotions.UndirectedTangle.kauffmanClass_loop`: the relations.
-/

open Diagram Diagram.Sliced

noncomputable section

namespace FurtherNotions.UndirectedTangle

variable {a b k l m n r : ℕ}

/-- Rows between vertical strands. -/
theorem place_ofRows {w : List (List Elementary)} (hw : IsSliced w a a) (h : l + (a + r) = n)
    (h' : IsSliced (w.map (pad l r)) n n) :
    (h ▸ tensor (strands l) (tensor (ofRows w hw) (strands r)) : UndirectedTangle n n) =
      ofRows (w.map (pad l r)) h' := by
  subst h
  exact tensor_ofRows hw l r h'

/-- Rows between vertical strands, with further rows below and above. -/
theorem comp_tensor_ofRows {v w u : List (List Elementary)} (hv : IsSliced v k (l + (a + r)))
    (hu : IsSliced u (l + (b + r)) m) (hw : IsSliced w a b)
    (h : IsSliced (KauffmanTangleAlgebra.inContext u v l r w) k m) :
    comp (ofRows v hv) (comp (tensor (strands l) (tensor (ofRows w hw) (strands r)))
      (ofRows u hu)) = ofRows _ h := by
  rw [tensor_ofRows hw l r (by simpa only [add_assoc] using isSliced_padded hw l r), comp_ofRows,
    comp_ofRows]
  rfl

variable {R : Type*} [CommRing R] (lam : Rˣ) (δ z : R)

/-- The classes of the tangles with given tangles below and above a region. -/
theorem exists_kauffmanClass_comp (v : UndirectedTangle n (l + (a + r)))
    (u : UndirectedTangle (l + (b + r)) n) :
    ∃ U V : List (List Elementary), ∀ (w : List (List Elementary)) (hw : IsSliced w a b),
      ∃ h : IsSliced (KauffmanTangleAlgebra.inContext U V l r w) n n,
        kauffmanClass lam δ z
            (comp v (comp (tensor (strands l) (tensor (ofRows w hw) (strands r))) u)) =
          KauffmanTangleAlgebra.mk lam δ z (StripTangle.mk _ h) := by
  obtain ⟨V, hV, rfl⟩ := exists_ofRows v
  obtain ⟨U, hU, rfl⟩ := exists_ofRows u
  refine ⟨U, V, fun w hw => ?_⟩
  have h : IsSliced (KauffmanTangleAlgebra.inContext U V l r w) n n :=
    isSliced_stack (isSliced_stack hU
      (by simpa only [add_assoc] using isSliced_padded hw l r)) hV
  exact ⟨h, by rw [comp_tensor_ofRows hV hU hw h, kauffmanClass_ofRows]⟩

/-- **The skein relation** between the two crossings and the two smoothings. -/
theorem kauffmanClass_skein (v : UndirectedTangle n (l + (2 + r)))
    (u : UndirectedTangle (l + (2 + r)) n) :
    kauffmanClass lam δ z (comp v (comp (tensor (strands l)
          (tensor (ofRows [[.crossPos]] (by decide)) (strands r))) u)) -
        kauffmanClass lam δ z (comp v (comp (tensor (strands l)
          (tensor (ofRows [[.crossNeg]] (by decide)) (strands r))) u)) =
      z • (kauffmanClass lam δ z (comp v (comp (tensor (strands l)
          (tensor (ofRows [[.min], [.max]] (by decide)) (strands r))) u)) -
        kauffmanClass lam δ z (comp v (comp (tensor (strands l)
          (tensor (strands 2) (strands r))) u))) := by
  obtain ⟨U, V, key⟩ := exists_kauffmanClass_comp lam δ z v u
  obtain ⟨hp, ep⟩ := key [[.crossPos]] (by decide)
  obtain ⟨hm, em⟩ := key [[.crossNeg]] (by decide)
  obtain ⟨he, ee⟩ := key [[.min], [.max]] (by decide)
  obtain ⟨hi, ei⟩ := key [[.id, .id]] (by decide)
  rw [ep, em, ee, show strands 2 = ofRows [[.id, .id]] (by decide) from
    (ofRows_replicate_id (n := 2) (by decide)).symm, ei]
  exact KauffmanTangleAlgebra.mk_skein U V l r rfl rfl rfl rfl hp hm he hi

/-- **A minimum with a curl** `crossPos` is a multiple of the minimum. -/
theorem kauffmanClass_curl_pos (v : UndirectedTangle n (l + (0 + r)))
    (u : UndirectedTangle (l + (2 + r)) n) :
    kauffmanClass lam δ z (comp v (comp (tensor (strands l)
        (tensor (ofRows [[.crossPos], [.min]] (by decide)) (strands r))) u)) =
      ((lam⁻¹ : Rˣ) : R) • kauffmanClass lam δ z (comp v (comp (tensor (strands l)
        (tensor (ofRows [[.min]] (by decide)) (strands r))) u)) := by
  obtain ⟨U, V, key⟩ := exists_kauffmanClass_comp lam δ z v u
  obtain ⟨hp, ep⟩ := key [[.crossPos], [.min]] (by decide)
  obtain ⟨hm, em⟩ := key [[.min]] (by decide)
  rw [ep, em]
  exact KauffmanTangleAlgebra.mk_curl_pos U V l r rfl rfl hp hm

/-- **A minimum with a curl** `crossNeg` is a multiple of the minimum. -/
theorem kauffmanClass_curl_neg (v : UndirectedTangle n (l + (0 + r)))
    (u : UndirectedTangle (l + (2 + r)) n) :
    kauffmanClass lam δ z (comp v (comp (tensor (strands l)
        (tensor (ofRows [[.crossNeg], [.min]] (by decide)) (strands r))) u)) =
      (lam : R) • kauffmanClass lam δ z (comp v (comp (tensor (strands l)
        (tensor (ofRows [[.min]] (by decide)) (strands r))) u)) := by
  obtain ⟨U, V, key⟩ := exists_kauffmanClass_comp lam δ z v u
  obtain ⟨hp, ep⟩ := key [[.crossNeg], [.min]] (by decide)
  obtain ⟨hm, em⟩ := key [[.min]] (by decide)
  rw [ep, em]
  exact KauffmanTangleAlgebra.mk_curl_neg U V l r rfl rfl hp hm

/-- **A free loop** is a scalar. -/
theorem kauffmanClass_loop (v : UndirectedTangle n (l + (0 + r)))
    (u : UndirectedTangle (l + (0 + r)) n) :
    kauffmanClass lam δ z (comp v (comp (tensor (strands l)
        (tensor (ofRows [[.max], [.min]] (by decide)) (strands r))) u)) =
      δ • kauffmanClass lam δ z (comp v (comp (tensor (strands l)
        (tensor (strands 0) (strands r))) u)) := by
  obtain ⟨U, V, key⟩ := exists_kauffmanClass_comp lam δ z v u
  obtain ⟨hp, ep⟩ := key [[.max], [.min]] (by decide)
  obtain ⟨hm, em⟩ := key [] rfl
  rw [ep, show strands 0 = ofRows [] rfl from (ofRows_nil 0).symm, em]
  exact KauffmanTangleAlgebra.mk_loop U V l r rfl rfl hp hm

end FurtherNotions.UndirectedTangle
