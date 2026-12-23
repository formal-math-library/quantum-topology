import Canon.Lemmas.FurtherNotions.BlobMaps.BoundaryValues
import Canon.Lemmas.StatementNotions.BallRefinement.Fibres
import Canon.Lemmas.StatementNotions.PLFields.Pieces
import Canon.StatementNotions.PLBlobMaps

/-!
# The boundary values that glue to a given one

The boundary value of a field that glues to a boundary value `c` consists of a field on the seam,
two times, and of the rest of `c`.

## Main results

* `FurtherNotions.BlobMaps.bd_eq_of_gluesTo`: it is determined by `c` and the field on the seam.
* `FurtherNotions.BlobMaps.existsUnique_seam`: it has a field on the seam.
-/

open PLBlob Set

namespace FurtherNotions.BlobMaps

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X Z : Manifold (n + 1)} {g : Gluing X Z}

/-- A boundary value that glues has the same restriction to both copies of the seam. -/
theorem existsUnique_seam {b : S.Field X.boundary} {c : S.Field Z.boundary}
    (h : S.GluesTo g b c) : ∃! a, S.Restricts g.fst b a :=
  let ⟨⟨a, ha, _⟩, _⟩ := h
  ⟨a, ha, fun _ ha' => S.restricts_unique ha' ha⟩

/-- The boundary of `X` consists of the two copies of the seam and of the part that is mapped to the
boundary of the glued manifold. -/
theorem exists_fst_or_snd_or_rest {R : Manifold n} {r : R → X.boundary} {s : R → Z.boundary}
    (hs : Function.Surjective s) (h : ∀ p, Z.incl (s p) = g.proj (X.incl (r p))) (q : X.boundary) :
    q ∈ range g.fst ∨ q ∈ range g.snd ∨ q ∈ range r := by
  by_cases h₁ : q ∈ range g.fst
  · exact .inl h₁
  by_cases h₂ : q ∈ range g.snd
  · exact .inr (.inl h₂)
  have key (y) (hy : g.proj (X.incl q) = g.proj y) : X.incl q = y := by
    obtain h | ⟨p, ⟨h, -⟩ | ⟨h, -⟩⟩ := (g.proj_eq_iff _ _).1 hy
    exacts [h, (h₁ ⟨p, (X.incl_injective h).symm⟩).elim, (h₂ ⟨p, (X.incl_injective h).symm⟩).elim]
  obtain ⟨z, hz⟩ := (g.mem_range_incl_iff key).2 (mem_range_self q)
  obtain ⟨p, rfl⟩ := hs z
  exact .inr (.inr ⟨p, (X.incl_injective (key _ (hz.symm.trans (h p)))).symm⟩)

/-- The boundary value of a field that glues to `c` is determined by `c` and its restriction to the
seam. -/
theorem bd_eq_of_gluesTo {x x' : S.Field X} {c : S.Field Z.boundary} {a : S.Field g.seam}
    (h : S.GluesTo g (S.bd x) c) (h' : S.GluesTo g (S.bd x') c) (ha : S.Restricts g.fst (S.bd x) a)
    (ha' : S.Restricts g.fst (S.bd x') a) : S.bd x = S.bd x' := by
  obtain ⟨z, hz, hzc⟩ := h'.exists_splits x' rfl
  obtain ⟨⟨y, hy, hy'⟩, -⟩ := h'
  obtain rfl := S.restricts_unique hy ha'
  obtain ⟨⟨y', hy₁, hy₂⟩, R, r, s, e, hr, -, hs, hrs, hre, hse⟩ := h
  obtain rfl := S.restricts_unique hy₁ ha
  have h₁ := S.restricts_comp (S.restricts_bd z) (hzc.symm ▸ hse)
  rw [show Z.incl ∘ s = g.proj ∘ X.incl ∘ r from funext hrs] at h₁
  exact SystemOfFields.eq_of_restricts₃ (exists_fst_or_snd_or_rest hs hrs) ha hy₂ hre ha' hy'
    (S.restricts_of_comp hr (S.restricts_bd x')
      (S.restricts_of_comp (X.isPL_incl.comp hr) hz.restricts_proj h₁))

end FurtherNotions.BlobMaps
