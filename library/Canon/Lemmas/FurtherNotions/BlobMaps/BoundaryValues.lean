import Canon.Lemmas.StatementNotions.PLBlobMaps.Injective
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Boundary values of blob complexes

The blob complex with boundary values in a set is the direct sum of the blob complexes with one
boundary value.

## Main results

* `FurtherNotions.BlobMaps.exists_chains_lift`: linear maps out of the chains, given on blob diagrams.
* `FurtherNotions.BlobMaps.nonempty_isColimit`: the blob complex as a direct sum.
-/

open CategoryTheory Function Limits PLBlob

universe w

noncomputable section

namespace FurtherNotions.BlobMaps

open FurtherProofs.BlobAction (entries_reorder)
open LocalRelations SignedTuples SystemOfFields

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] {U : LocalRelations S K}
  {X : Manifold (n + 1)} {C : Set (S.Field X.boundary)}

/-- A function of blob diagrams gives a linear map of the chains, if it is linear in the labels and
changes by the sign of the permutation when the blobs are reordered. -/
theorem exists_chains_lift {A : Type*} [AddCommGroup A] [Module K A] {m : ℕ}
    {F : (Fin m ↪ Blob X) → S.Field X → (∀ b : Blob X, S.Field b.ball →₀ K) → A}
    (hF : ∀ B, U.IsMultilinear C (entries B) (F B))
    (hσ : ∀ B σ x v, F (reorder B σ) x v = (Equiv.Perm.sign σ : ℤ) • F B x v) :
    ∃ L : (U.blobComplex C).X m →ₗ[K] A, ∀ B x v, U.IsDiagram C (entries B) x v →
      L (U.chain C B x v) = F B x v := by
  choose g hg using fun B => (hF B).exists_lift
  refine ⟨lift (V := U.labels C) g fun B σ y => ?_, fun B x v hx =>
    (lift_gen (V := U.labels C) ..).trans ?_⟩
  · have h : g (reorder B σ) ∘ₗ res (U.labels C) (entries_subset σ.toEmbedding B) =
        (Equiv.Perm.sign σ : ℤ) • g B := labels_hom_ext fun x v hx =>
      (congrArg (g _) (res_diagram (entries_reorder B σ) _ x v)).trans <| by
        rw [hg _ x v ((entries_reorder B σ).symm ▸ hx), hσ, LinearMap.smul_apply, hg B x v hx]
    exact congr($h y)
  · exact (congrArg (g B) (res_refl (U.labels C) _ _)).trans (hg B x v hx)

variable {D : Set (S.Field X.boundary)}

variable (U) in
/-- Blob diagrams with boundary values in `C`, as diagrams with boundary values in a larger set. -/
abbrev inclusion (h : C ⊆ D) : U.blobComplex C ⟶ U.blobComplex D :=
  U.push (.homeo (.refl X.carrier)) fun x hx => ⟨x, S.restricts_id x, h hx⟩

theorem inclusion_chain (h : C ⊆ D) {m : ℕ} {B : Fin m ↪ Blob X} {x v}
    (hx : U.IsDiagram C (entries B) x v) :
    (inclusion U h).f m (U.chain C B x v) = U.chain D B x v :=
  push_chain_of_isImage (h := .homeo (.refl _)) _ hx (S.restricts_id x) isImage_id

section

variable {ι : Type*} {E : ι → Set (S.Field X.boundary)} (hE : ∀ i, E i ⊆ C)
  (hC : ∀ b ∈ C, ∃! i, b ∈ E i)

include hC in
/-- Linear maps agree if they agree on the blob diagrams with boundary values in every part. -/
theorem chains_hom_ext_of_parts {m : ℕ} {A : Type*} [AddCommGroup A] [Module K A]
    {f g : (U.blobComplex C).X m →ₗ[K] A} (h : ∀ i (y : (U.blobComplex (E i)).X m),
      f ((inclusion U (hE i)).f m y) = g ((inclusion U (hE i)).f m y)) : f = g :=
  chains_hom_ext fun B x v hx => by
    obtain ⟨i, hi, -⟩ := hC _ hx.1.2
    have := h i (U.chain (E i) B x v)
    rwa [inclusion_chain (hE i) ⟨⟨hx.1.1, hi⟩, hx.2⟩] at this

variable {A : ChainComplex (ModuleCat.{w} K) ℕ} (f : ∀ i, U.blobComplex (E i) ⟶ A)
include hC

/-- Chain maps for the parts give linear maps for all boundary values. -/
theorem exists_linearMap_of_parts (m : ℕ) :
    ∃ L : (U.blobComplex C).X m →ₗ[K] A.X m, ∀ i (y : (U.blobComplex (E i)).X m),
      L ((inclusion U (hE i)).f m y) = (f i).f m y := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, isEmptyElim⟩
  choose! p hp hp' using hC
  let φ (i : ι) : (U.blobComplex (E i)).X m →ₗ[K] A.X m := ((f i).f m).hom
  have hF (B : Fin m ↪ Blob X) : U.IsMultilinear C (entries B)
      fun x v => φ (p (S.bd x)) (U.chain (E (p (S.bd x))) B x v) := fun x v hx => by
    have hx' : U.IsDiagram (E (p (S.bd x))) (entries B) x v := ⟨⟨hx.1.1, hp _ hx.1.2⟩, hx.2⟩
    refine ⟨fun v' h => congrArg (φ _ <| gen (U.labels _) B subset_rfl ·) (diagram_congr h),
      fun t ht => ⟨fun e => ?_, ?_⟩⟩
    · dsimp only
      rw [bd_replace]
      exact congrArg (φ _ <| gen (U.labels _) B subset_rfl ·) (diagram_replace hx' ht e)
    · obtain ⟨g, hg⟩ := exists_linearMap hx' ht
      exact ⟨φ _ ∘ₗ gen (U.labels _) B subset_rfl ∘ₗ g, fun u =>
        congrArg (φ _ <| gen (U.labels _) B subset_rfl ·) (hg u)⟩
  obtain ⟨L, hL⟩ := exists_chains_lift hF fun B σ x v =>
    (congrArg _ (chain_reorder B σ x v)).trans (map_zsmul _ _ _)
  refine ⟨L, fun i y => ?_⟩
  refine congr($(chains_hom_ext (U := U) (f := L ∘ₗ ((inclusion U (hE i)).f m).hom)
    (g := φ i) fun B x v hx => ?_) y)
  refine (congrArg L (inclusion_chain _ hx)).trans
    ((hL B x v ⟨⟨hx.1.1, hE i hx.1.2⟩, hx.2⟩).trans ?_)
  rw [← hp' _ (hE i hx.1.2) i hx.1.2]

/-- Chain maps for the parts give a chain map for all boundary values. -/
theorem exists_hom_of_parts : ∃ F : U.blobComplex C ⟶ A, ∀ i, inclusion U (hE i) ≫ F = f i := by
  choose L hL using exists_linearMap_of_parts hE hC f
  refine ⟨ChainComplex.ofHom (fun m => ModuleCat.ofHom (L m)) fun m => ModuleCat.hom_ext
    (chains_hom_ext_of_parts hE hC fun i y => ?_), fun i => ?_⟩
  · have h1 := congr($((inclusion U (hE i)).comm (m + 1) m) y)
    have h2 := congr($((f i).comm (m + 1) m) y)
    exact (congrArg (A.d (m + 1) m) (hL (m + 1) i y)).trans
      (h2.trans ((hL m i _).symm.trans (congrArg (L m) h1.symm)))
  · ext m : 1
    exact ModuleCat.hom_ext (LinearMap.ext (hL m i))

omit f in
/-- **The blob complex is the direct sum** of the blob complexes with boundary values in the parts
of the set of boundary values. -/
theorem nonempty_isColimit :
    Nonempty (IsColimit (Cofan.mk (U.blobComplex C) fun i => inclusion U (hE i))) := by
  choose F hF using fun s : Cofan fun i => U.blobComplex (E i) => exists_hom_of_parts hE hC s.inj
  refine ⟨Cofan.IsColimit.mk _ F hF fun s G hG => ?_⟩
  ext m : 1
  exact ModuleCat.hom_ext (chains_hom_ext_of_parts hE hC fun i y =>
    congr($((hG i).trans (hF s i).symm).f m y))

end

end FurtherNotions.BlobMaps

end
