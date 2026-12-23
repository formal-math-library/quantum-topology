import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.ExtendedFields
import Canon.Lemmas.FurtherProofs.PLTopology.PolytopeParts
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.SqueezedParts
import Canon.Lemmas.StatementNotions.PLBlobs.Push
import Canon.Lemmas.StatementNotions.PLFields.Homeomorphisms
import Canon.Lemmas.StatementNotions.PLFields.Pieces

/-!
# Attaching a manifold with a field

The fields on `V` with a given boundary value are extended to a manifold that is covered by `V` and
`E`, always by the same field on `E`.  They are carried to homeomorphic manifolds.

## Main results

* `FurtherProofs.BlobGluing.exists_isExtension_of_isCover`: attaching a manifold with a field.
* `FurtherProofs.BlobGluing.IsExtension.comp`: extending fields twice.
* `FurtherProofs.BlobGluing.isExtension_map`, `FurtherProofs.BlobGluing.isIso_hom_map`:
  homeomorphisms.
-/

open Set PLBlob PLTopology Function CategoryTheory

universe w

namespace FurtherProofs.BlobGluing

section

variable {m k : ℕ} {S : SystemOfFields m} {V E W : Manifold (k + 1)} {N : Manifold k} {i : V → W}
  {j : E → W} {a : N → V.boundary} {a' : N → E.boundary} (h : IsCover i j a a')
include h

/-- **Attaching a manifold with a field.** -/
theorem exists_isExtension_of_isCover (hW : S.Field V → Nonempty (S.Field W))
    {b : S.Field V.boundary} {e : S.Field E} {y : S.Field N} (hb : S.Restricts a b y)
    (he : S.Restricts (E.incl ∘ a') e y) :
    ∃ φ : S.Field V → S.Field W, IsExtension S i b φ ∧
      ∀ x, S.bd x = b → S.Restricts j (φ x) e := by
  obtain _ | ⟨⟨v⟩⟩ := isEmpty_or_nonempty (S.Field V)
  · exact ⟨isEmptyElim, ⟨isPart_of_isCover h, isEmptyElim, isEmptyElim⟩, isEmptyElim⟩
  have := hW v
  have key (x : S.Field V) (hx : S.bd x = b) : ∃ w, S.Restricts i w x ∧ S.Restricts j w e :=
    SystemOfFields.exists_restricts_of_isCover h (S.restricts_comp (S.restricts_bd x) (hx ▸ hb)) he
  choose! φ hφ hφe using key
  exact ⟨φ, ⟨isPart_of_isCover h, hφ, fun x x' hx hx' => SystemOfFields.sameOutside_of_isCover h
    (hx.trans hx'.symm) (hφ x hx) (hφ x' hx') (hφe x hx) (hφe x' hx')⟩, hφe⟩

theorem exists_isExtension_of_bd_eq {b : S.Field V.boundary} {v : S.Field V} (hv : S.bd v = b)
    {e : S.Field E} {y : S.Field N} (hb : S.Restricts a b y) (he : S.Restricts (E.incl ∘ a') e y) :
    ∃ φ : S.Field V → S.Field W, IsExtension S i b φ ∧
      ∀ x, S.bd x = b → S.Restricts j (φ x) e :=
  exists_isExtension_of_isCover h (fun _ => (SystemOfFields.exists_restricts_of_isCover h
    (S.restricts_comp (S.restricts_bd v) (hv ▸ hb)) he).nonempty) hb he

end

/-- Extending fields twice. -/
theorem IsExtension.comp {m k : ℕ} {S : SystemOfFields m} {V V' V'' : Manifold (k + 1)}
    {i : V → V'} {i' : V' → V''} {b : S.Field V.boundary} {b' : S.Field V'.boundary}
    {φ : S.Field V → S.Field V'} {φ' : S.Field V' → S.Field V''} (h : IsExtension S i b φ)
    (h' : IsExtension S i' b' φ') (hb : ∀ x, S.bd x = b → S.bd (φ x) = b') :
    IsExtension S (i' ∘ i) b (φ' ∘ φ) where
  isPart := h'.isPart.comp h.isPart
  restricts x hx := S.restricts_comp (h'.restricts _ (hb x hx)) (h.restricts x hx)
  sameOutside x y hx hy := (h'.sameOutside _ _ (hb x hx) (hb y hy)).comp (h'.restricts _ (hb x hx))
    (h'.restricts _ (hb y hy)) (h.sameOutside x y hx hy)

/-- Carrying fields to a homeomorphic manifold. -/
theorem isExtension_map {m k : ℕ} {S : SystemOfFields m} {V V' : Manifold (k + 1)} (e : V.Homeo V')
    (b : S.Field V.boundary) : IsExtension S e b (S.map e) where
  isPart := isPart_homeo e
  restricts x _ := S.restricts_map e x
  sameOutside x y hx hy := SystemOfFields.Splits.sameOutside (h := .homeo e) (S.restricts_map e x)
    (S.restricts_map e y) (hx.trans hy.symm)

section

variable {n : ℕ} {S : SystemOfFields (n + 1)} {V V' : Manifold (n + 1)} (e : V.Homeo V')
  {b : S.Field V.boundary} {b' : S.Field V'.boundary} {K : Type w} [Field K]
  (U : LocalRelations S K)

theorem hom_map_comp_symm (hb : ∀ x, S.bd x = b → S.bd (S.map e x) = b')
    (hb' : ∀ x, S.bd x = b' → S.bd (S.map e.symm x) = b) :
    (isExtension_map e b).hom U hb ≫ (isExtension_map e.symm b').hom U hb' = 𝟙 _ := by
  have h : IsExtension S (id : V → V) b (S.map (.refl _)) := isExtension_map (.refl _) b
  rw [hom_comp_hom _ _ h U hb hb' (fun x hx => (congrArg S.bd (S.map_refl x)).trans hx)
    (funext e.symm_apply_apply) fun x _ => ?_]
  · exact hom_eq_id _ U _ fun x _ => S.map_refl x
  · exact (S.map_map_symm e.symm x).trans (S.map_refl x).symm

/-- **Homeomorphisms** induce isomorphisms of blob complexes. -/
theorem isIso_hom_map (hbb : S.map e.boundary b = b')
    (hb : ∀ x, S.bd x = b → S.bd (S.map e x) = b') : IsIso ((isExtension_map e b).hom U hb) := by
  subst hbb
  have hb' : ∀ x, S.bd x = S.map e.boundary b → S.bd (S.map e.symm x) = b := fun x hx => by
    rw [S.bd_map, hx]
    exact S.map_map_symm e.boundary.symm b
  exact ⟨_, hom_map_comp_symm e U hb hb', hom_map_comp_symm e.symm U hb' hb⟩

end

end FurtherProofs.BlobGluing
