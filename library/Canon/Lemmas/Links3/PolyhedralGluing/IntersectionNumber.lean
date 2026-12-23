import Canon.Published3.PolyhedralGluing.Coorientation

/-!
# Intersection numbers with transversely oriented surfaces

* `Published3.PolyhedralGluing.Crossing.sum_reverse`: a sum over the crossings on a side that is
  seen in the opposite direction.
* `Published3.PolyhedralGluing.Surface.Coorientation.signedCount_flip` and
  `Published3.PolyhedralGluing.Surface.Coorientation.signedCount_glue`: the intersection number
  changes its sign with the direction of the edge.
* `Published3.PolyhedralGluing.Surface.Coorientation.sum_signedCount`: the intersection numbers of
  the sides of a face add up to zero. -/

namespace Published3.PolyhedralGluing

variable {D : Type*}

/-- A sum over the crossings on a side that is seen in the opposite direction. -/
theorem Crossing.sum_reverse {count : D → ℕ} {A : Type*} [AddCommMonoid A] (f : D → D)
    (hf : ∀ d, count (f d) = count d) (g : Crossing count → A) (d : D) :
    ∑ i : Fin (count (f d)), g ⟨f d, i⟩ =
      ∑ i : Fin (count d), g (Crossing.reverse f hf ⟨d, i⟩) :=
  (Fintype.sum_equiv (Fin.revPerm.trans (finCongr (hf d).symm)) _ _ fun _ => rfl).symm

variable [Finite D] {G : PolyhedralGluing D}

namespace Surface.Coorientation

variable {S : G.Surface} (o : S.Coorientation)

/-- The intersection number changes its sign with the direction of an edge of a polyhedron. -/
theorem signedCount_flip (d : D) : o.signedCount (G.flip d) = -o.signedCount d := by
  refine (Crossing.sum_reverse G.flip S.count_flip (fun p => (o.sign p : ℤ)) d).trans ?_
  rw [signedCount, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [o.sign_flip, Units.val_neg]

/-- Two sides that are glued have opposite intersection numbers. -/
theorem signedCount_glue {d : D} (hd : G.glue d ≠ d) :
    o.signedCount (G.glue d) = -o.signedCount d := by
  refine (Crossing.sum_reverse G.glue S.count_glue (fun p => (o.sign p : ℤ)) d).trans ?_
  rw [signedCount, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [o.sign_glue _ hd, Units.val_neg]

/-- The intersection numbers of the sides of a face add up to zero. -/
theorem sum_signedCount (F : Finset D) (d : D) (hF : ∀ e, e ∈ F ↔ G.next.SameCycle d e) :
    ∑ e ∈ F, o.signedCount e = 0 := by
  simp only [signedCount]
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun p _ => S.arc p) ?_ ?_ ?_ ?_
  · intro p _
    rw [show (⟨(S.arc p).1, (S.arc p).2⟩ : Crossing S.count) = S.arc p from rfl, o.sign_arc]
    simp
  · intro p _ _
    exact S.arc_ne p
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_univ, and_true] at hp ⊢
    exact (hF _).2 (((hF _).1 hp).trans (S.sameCycle_arc p))
  · intro p _
    exact S.arc_arc p

end Surface.Coorientation

end Published3.PolyhedralGluing
