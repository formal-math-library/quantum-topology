import Canon.Lemmas.Links2.Paragroup.ConnectionSector
import Canon.Published2.Paragroup.ProductConnection

/-!
# The amplitudes of the strings that begin with a given vertical edge

The rows of the matrix of the amplitudes of a connection belong to the paths that go down a vertical
edge at once. The rows of the paths with a given first edge determine the entries of the sector.

## Main definitions and results

* `Published2.Paragroup.BiunitaryConnection.rowAmp`: the amplitudes for a given first edge.
* `Published2.Paragroup.BiunitaryConnection.sector_ofLevel_eq`: the sector in terms of them.
* `Published2.Paragroup.BiunitaryConnection.rowAmp_succ`: the amplitudes of longer paths.
-/

open Matrix

namespace Published2.Paragroup

namespace StringGraph

variable {V : Type} {Γ : StringGraph V} {S : Set V} [Finite S] [Nonempty S]
  (hΓ : ∀ v, Γ.Start v → v ∈ S)

/-- A row for a path with one edge more, after the first edge has been forgotten. -/
theorem removeStart_mul_succ {X : Type} (s : Σ v, Γ.Start v) {n : ℕ} {v : V}
    (F : Matrix (Γ.Path (n + 1) v) X ℂ) (l : EdgeTo Γ.graph v)
    (q : (Γ.strings S).Path n l.source) (x : X) :
    (removeStart hΓ s (n + 1) v * F) (.snoc l q) x =
      ∑ r, removeStart hΓ s n l.source q r * F (.snoc l r) x := by
  have h (e : EdgeTo Γ.graph v) (r : Γ.Path n e.source) :
      removeStart hΓ s (n + 1) v (.snoc l q) (.snoc e r) =
        (blockDiagonal' fun e : EdgeTo Γ.graph v => removeStart hΓ s n e.source) ⟨l, q⟩ ⟨e, r⟩ :=
    congrFun₂ (removeStart_succ hΓ s n v) (.snoc l q) (.snoc e r)
  rw [mul_apply, ← Equiv.sum_comp (Γ.pathSuccEquiv n v).symm, Fintype.sum_sigma,
    Finset.sum_eq_single l]
  · refine Finset.sum_congr rfl fun r _ => ?_
    change removeStart hΓ s (n + 1) v (.snoc l q) (.snoc l r) * F (.snoc l r) x = _
    rw [h, blockDiagonal'_apply_eq]
  · intro e _ he
    refine Finset.sum_eq_zero fun r _ => ?_
    change removeStart hΓ s (n + 1) v (.snoc l q) (.snoc e r) * F (.snoc e r) x = _
    rw [h, blockDiagonal'_apply_ne _ _ _ he.symm, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

end StringGraph

namespace BiunitaryConnection

variable {U V W : Type} [Fintype U] [Fintype V] [Fintype W] [DecidableEq U] [DecidableEq V]
  [DecidableEq W] [Nonempty U] [Nonempty V] [Nonempty W]
  {K : WeightedGraph U} {L : WeightedGraph V} {M : WeightedGraph W}

/-- The amplitudes of a connection between the paths in `K`, followed by a vertical edge, and the
paths in `L` that follow the vertical edge `s`. -/
noncomputable def rowAmp (α : BiunitaryConnection K L) (s : α.SectorIndex) (n : ℕ) (d : V) :
    Matrix ((L.strings L.even).Path n d) (Σ b, (K.strings K.even).Path n b × α.Edge b d) ℂ :=
  StringGraph.removeStart α.side_of_start s n d * amp (K := K.strings K.even) α n d

omit [Fintype U] [Fintype V] [Fintype W] [DecidableEq U] [DecidableEq V] [DecidableEq W]
  [Nonempty U] [Nonempty V] [Nonempty W] in
private theorem conj_mul {X Y Z : Type} [Fintype Y] [Fintype Z] (R R' : Matrix X Y ℂ)
    (A : Matrix Y Z ℂ) (E : Matrix Z Z ℂ) :
    R * (A * E * Aᴴ) * R'ᴴ = R * A * E * (R' * A)ᴴ := by
  simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- The sector in terms of the amplitudes. -/
theorem sector_ofLevel_eq (α : BiunitaryConnection K L) {n : ℕ} (x : (K.strings K.even).Level n)
    (s t : α.SectorIndex) :
    α.sector ((K.strings K.even).ofLevel n x) s t = (L.strings L.even).ofLevel n fun d =>
      α.rowAmp s n d * extend (K := K.strings K.even) α x d * (α.rowAmp t n d)ᴴ :=
  congrArg ((L.strings L.even).ofLevel n) (funext fun _ => conj_mul _ _ _ _)

open Classical in
theorem rowAmp_zero (α : BiunitaryConnection K L) (s : α.SectorIndex) {d : V}
    (h : (L.strings L.even).Start d) (b : U) (h' : (K.strings K.even).Start b) (m : α.Edge b d) :
    α.rowAmp s 0 d (.start h) ⟨b, .start h', m⟩ = if s = ⟨d, b, h', m⟩ then 1 else 0 := by
  let t : (large (K := K.strings K.even) α).Start d := ⟨b, h', m⟩
  have h1 : α.rowAmp s 0 d (.start h) ⟨b, .start h', m⟩ =
      ∑ q : (large (K := K.strings K.even) α).Path 0 d,
        StringGraph.removeStart α.side_of_start s 0 d (.start h) q *
          amp (K := K.strings K.even) α 0 d q ⟨b, .start h', m⟩ := rfl
  rw [h1, Finset.sum_eq_single (.start t)]
  · have h2 : amp (K := K.strings K.even) α 0 d (.start t) ⟨b, .start h', m⟩ = 1 := if_pos rfl
    rw [h2, mul_one]
    by_cases hs : s = ⟨d, b, h', m⟩
    · rw [if_pos hs]
      exact if_pos (congrArg (fun s => (s, _)) hs.symm)
    · rw [if_neg hs]
      exact if_neg fun h => hs (congrArg Prod.fst h).symm
  · rintro ⟨t'⟩ - ht
    refine mul_eq_zero_of_right _ (if_neg fun h => ht ?_)
    obtain ⟨a, ha, m'⟩ := t'
    cases h
    rfl
  · exact fun h => absurd (Finset.mem_univ _) h

theorem rowAmp_succ (α : BiunitaryConnection K L) (s : α.SectorIndex) {n : ℕ} {d : V}
    (l : EdgeTo L.graph d) (q : (L.strings L.even).Path n l.source) {b : U} (k : EdgeTo K.graph b)
    (p : (K.strings K.even).Path n k.source) (m : α.Edge b d) :
    α.rowAmp s (n + 1) d (.snoc l q) ⟨b, .snoc k p, m⟩ = ∑ m' : α.Edge k.source l.source,
      α.rowAmp s n l.source q ⟨k.source, p, m'⟩ * α.value k.index m' m l.index := by
  have h1 : α.rowAmp s (n + 1) d (.snoc l q) ⟨b, .snoc k p, m⟩ =
      ∑ r, StringGraph.removeStart α.side_of_start s n l.source q r *
        ∑ m' : α.Edge k.source l.source,
          amp (K := K.strings K.even) α n l.source r ⟨k.source, p, m'⟩ *
            α.value k.index m' m l.index :=
    StringGraph.removeStart_mul_succ α.side_of_start s (amp (K := K.strings K.even) α (n + 1) d) l q
      ⟨b, .snoc k p, m⟩
  have h2 (m') : α.rowAmp s n l.source q ⟨k.source, p, m'⟩ =
      ∑ r, StringGraph.removeStart α.side_of_start s n l.source q r *
        amp (K := K.strings K.even) α n l.source r ⟨k.source, p, m'⟩ := rfl
  simp only [h1, h2, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

end BiunitaryConnection

end Published2.Paragroup
