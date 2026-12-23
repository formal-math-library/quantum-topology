import Canon.Lemmas.FurtherProofs.BlobGluing.ChainMaps
import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.GluedLabels
import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.SqueezedLabels

/-!
# Extending fields and blobs

Let `V` be a part of `V'`, and let the fields on `V` with a given boundary value be extended to
`V'`, always by the same field outside of `V`.  This gives a map of the blob complexes.

## Main definitions

* `FurtherProofs.BlobGluing.IsExtension S i b φ`: the map `φ` extends fields.
* `FurtherProofs.BlobGluing.IsExtension.hom`: the map of blob complexes.

## Main results

* `FurtherProofs.BlobGluing.hom_comp_hom`: extending fields twice.
-/

open Set PLBlob PLTopology Function Finsupp CategoryTheory

universe w

noncomputable section

namespace FurtherProofs.BlobGluing

/-- The blobs of `X` as an ordered set. -/
def Names {k : ℕ} (X : Manifold (k + 1)) : Type := Blob X

instance {k : ℕ} (X : Manifold (k + 1)) : LinearOrder (Names X) :=
  @linearOrderOfSTO _ WellOrderingRel _ (Classical.decRel _)

/-- The blobs of `X` as an ordered set. -/
def names {k : ℕ} (X : Manifold (k + 1)) : Names X ≃ Blob X := Equiv.refl _

section

variable {k : ℕ} {V V' : Manifold (k + 1)} {i : V → V'} (hi : IsPart i)
include hi

theorem exists_imageName (q : Names V) : ∃ (q' : Names V')
    (e : (names V' q').ball.Homeo (names V q).ball), i ∘ (names V q).map ∘ e = (names V' q').map :=
  Blob.exists_of_isPart (names V q).isBall_ball (hi.comp (names V q).isPart_map)

/-- The image of a blob. -/
def imageName (q : Names V) : Names V' := (exists_imageName hi q).choose

theorem exists_map_imageName (q : Names V) : ∃ e : (names V' (imageName hi q)).ball.Homeo
    (names V q).ball, i ∘ (names V q).map ∘ e = (names V' (imageName hi q)).map :=
  (exists_imageName hi q).choose_spec

theorem imageName_eq {q : Names V} {q' : Names V'}
    {e : (names V' q').ball.Homeo (names V q).ball}
    (he : i ∘ (names V q).map ∘ e = (names V' q').map) :
    imageName hi q = q' := by
  obtain ⟨e', he'⟩ := exists_map_imageName hi q
  refine (names V').injective (Quotient.out_equiv_out.1 ⟨e'.trans e.symm, ?_⟩)
  change (names V' q').map ∘ _ = (names V' _).map
  rw [← he, ← he']
  exact funext fun x => congrArg (fun y => i ((names V q).map y)) (e.apply_symm_apply _)

end

/-- The map `φ` **extends** the fields on `V` with boundary value `b` along the inclusion `i` of a
part, always by the same field outside. -/
structure IsExtension {m k : ℕ} {V V' : Manifold (k + 1)} (S : SystemOfFields m) (i : V → V')
    (b : S.Field V.boundary) (φ : S.Field V → S.Field V') : Prop where
  isPart : IsPart i
  restricts : ∀ x, S.bd x = b → S.Restricts i (φ x) x
  sameOutside : ∀ x y, S.bd x = b → S.bd y = b → S.SameOutside i (φ x) (φ y)

namespace IsExtension

section

variable {m k : ℕ} {S : SystemOfFields m} {V V' : Manifold (k + 1)} {i : V → V'}
  {b : S.Field V.boundary} {φ : S.Field V → S.Field V'} (h : IsExtension S i b φ) {x y : S.Field V}
include h

/-- An extended field splits along the images of the blobs. -/
theorem isCut (hx : S.bd x = b) {Q : Finset (Blob V)} (hQ : S.IsCut Q x) {Q' : Finset (Blob V')}
    (hQ' : ∀ q' ∈ Q', ∃ q, names V q ∈ Q ∧ q' = names V' (imageName h.isPart q)) :
    S.IsCut Q' (φ x) := by
  obtain ⟨R, M, a, j, s, m, -, haj, hi, hm, -⟩ := h.sameOutside x x hx hx
  obtain ⟨A, t, z, hz, hQ⟩ := hQ
  obtain ⟨M', i', j', s', -, -, -, hs', -, hS⟩ := exists_refinement t haj s
  obtain ⟨m', hm', -⟩ := hS S hm (S.restricts_of_comp haj.isPL_left hm.restricts_proj
    (hi ▸ h.restricts x hx)) hz
  refine ⟨M', s', m', hm', fun q' hq' => ?_⟩
  obtain ⟨q, hq, rfl⟩ := hQ' q' hq'
  obtain ⟨e, he⟩ := exists_map_imageName h.isPart q
  exact he ▸ hi ▸ hasPart_comp_homeo (hs' _ (hQ _ hq)) e

variable {q : Names V}

theorem isCut_singleton (hx : S.bd x = b) (hq : S.IsCut {names V q} x) :
    S.IsCut {names V' (imageName h.isPart q)} (φ x) :=
  h.isCut hx hq fun _ hq' => ⟨q, Finset.mem_singleton_self _, Finset.mem_singleton.1 hq'⟩

/-- The restriction of an extended field to the image of a blob. -/
theorem restricts_imageName {q' : Names V'} {e : (names V' q').ball.Homeo (names V q).ball}
    (he : i ∘ (names V q).map ∘ e = (names V' q').map) (hx : S.bd x = b)
    (hq : S.IsCut {names V q} x) :
    S.Restricts (names V' q').map (φ x) (S.map e.symm (S.restrict (names V q) x)) :=
  he ▸ S.restricts_comp (h.restricts x hx) (S.restricts_comp
    (hq.restricts (Finset.mem_singleton_self _)) (S.restricts_map_symm e.symm _))

/-- Agreeing outside a blob, before and after extending. -/
theorem outsidePart_iff (hx : S.bd x = b) (hy : S.bd y = b) (hqx : S.IsCut {names V q} x) :
    outsidePart (names V' (imageName h.isPart q)) (φ x) = outsidePart (names V' _) (φ y) ↔
      outsidePart (names V q) x = outsidePart (names V q) y :=
  outsidePart_image_iff (h.restricts x hx) (h.restricts y hy) (exists_map_imageName h.isPart q) hqx
    (h.isCut_singleton hx hqx) (h.sameOutside x x hx hx) fun _ => h.sameOutside x y hx hy

end

variable {n : ℕ} {S : SystemOfFields (n + 1)} {V V' V'' : Manifold (n + 1)} {i : V → V'}
  {b : S.Field V.boundary} {φ : S.Field V → S.Field V'} (h : IsExtension S i b φ) {K : Type w}
  [Field K] (U : LocalRelations S K) {b' : S.Field V'.boundary}
  (hb' : ∀ x, S.bd x = b → S.bd (φ x) = b')
include h hb'

/-- **Labels** of blobs give labels of their images. -/
theorem mapDomain_mem_labels {Q : Finset (Names V)} {u : S.Field V →₀ K}
    (hu : u ∈ (blobCuts U (names V)).labels {x | S.bd x ∈ ({b} : Set _)} Q) :
    u.mapDomain φ ∈ (blobCuts U (names V')).labels {x | S.bd x ∈ ({b'} : Set _)}
      (Q.image (imageName h.isPart)) := by
  classical
  obtain ⟨hu, hnull⟩ := Cuts.mem_labels.1 hu
  refine Cuts.mem_labels.2 ⟨fun y hy => ?_, fun q' hq' => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (mapDomain_support hy)
    refine ⟨hb' x (hu x hx).1, h.isCut (hu x hx).1 (hu x hx).2 fun b' hb' => ?_⟩
    obtain ⟨q', hq', rfl⟩ := Finset.mem_map.1 hb'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hq'
    exact ⟨q, mem_map_names hq, rfl⟩
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hq'
    obtain ⟨e, he⟩ := exists_map_imageName h.isPart q
    have hcut : ∀ x ∈ u.support, S.IsCut {names V q} x := fun x hx =>
      (FurtherProofs.BlobGluing.isCut_singleton U).1
        ((blobCuts U (names V)).isCut_mono (Finset.singleton_subset_iff.2 hq) (hu x hx).2)
    exact mapDomain_mem_null_of_homeo U e.symm hcut
      (fun x hx => h.isCut_singleton (hu x hx).1 (hcut x hx))
      (fun x hx => SystemOfFields.restrict_eq (h.restricts_imageName he (hu x hx).1 (hcut x hx)))
      (fun x hx y hy => h.outsidePart_iff (hu x hx).1 (hu y hy).1 (hcut x hx))
      (hnull q hq)

/-- **Extending fields and blobs** is a map of blob complexes. -/
def hom : U.blobComplex {b} ⟶ U.blobComplex {b'} :=
  blobHom (names V) (names V') (T := mapSets (imageName h.isPart) (lmapDomain K K φ))
    (setDiff_mapSets _ _) fun _ _ =>
      mapSets_mem_chainsOn fun _ _ hu => h.mapDomain_mem_labels U hb' hu

theorem chainsToSets_hom (q : ℕ) (z : (U.blobComplex {b}).X q) :
    chainsToSets U {b'} (names V') q ((h.hom U hb').f q z) =
      mapSets (imageName h.isPart) (lmapDomain K K φ) (chainsToSets U {b} (names V) q z) :=
  chainsToSets_blobHom _ _ _ _ q z

end IsExtension

/-- Extending fields twice. -/
theorem hom_comp_hom {n : ℕ} {S : SystemOfFields (n + 1)} {V V' V'' : Manifold (n + 1)}
    {i : V → V'} {i' : V' → V''} {i'' : V → V''} {b : S.Field V.boundary} {b' : S.Field V'.boundary}
    {b'' : S.Field V''.boundary} {φ : S.Field V → S.Field V'} {φ' : S.Field V' → S.Field V''}
    {φ'' : S.Field V → S.Field V''} (h : IsExtension S i b φ) (h' : IsExtension S i' b' φ')
    (h'' : IsExtension S i'' b φ'') {K : Type w} [Field K] (U : LocalRelations S K)
    (hb' : ∀ x, S.bd x = b → S.bd (φ x) = b') (hb'' : ∀ x, S.bd x = b' → S.bd (φ' x) = b'')
    (hb₂ : ∀ x, S.bd x = b → S.bd (φ'' x) = b'') (hi : i' ∘ i = i'')
    (hφ : ∀ x, S.bd x = b → φ' (φ x) = φ'' x) :
    h.hom U hb' ≫ h'.hom U hb'' = h''.hom U hb₂ := by
  subst hi
  refine hom_ext (names V'') fun q z => ?_
  rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, h'.chainsToSets_hom, h.chainsToSets_hom,
    h''.chainsToSets_hom, mapSets_mapSets]
  have hname : imageName h'.isPart ∘ imageName h.isPart = imageName h''.isPart := funext fun q => by
    obtain ⟨e, he⟩ := exists_map_imageName h.isPart q
    obtain ⟨e', he'⟩ := exists_map_imageName h'.isPart (imageName h.isPart q)
    exact (imageName_eq h''.isPart (e := e'.trans e) (by rw [← he', ← he]; rfl)).symm
  rw [hname]
  refine map_eq_of_mem_chainsOn (f := mapSets _ (lmapDomain K K φ' ∘ₗ lmapDomain K K φ))
    (g := mapSets _ (lmapDomain K K φ'')) (Q := {B | B.card = q})
    (V := (blobCuts U (names V)).labels {x | S.bd x ∈ ({b} : Set _)}) (fun B _ u hu => ?_) ?_
  · rw [mapSets_single_eq, mapSets_single_eq _ (lmapDomain K K φ'')]
    refine congrArg _ (congrArg (single B) ?_)
    rw [LinearMap.comp_apply, lmapDomain_apply, lmapDomain_apply, lmapDomain_apply,
      ← mapDomain_comp]
    exact mapDomain_congr fun x hx => hφ x ((Cuts.mem_labels.1 hu).1 x hx).1
  · rw [← range_chainsToSets]
    exact LinearMap.mem_range_self _ z

/-- Not extending fields at all. -/
theorem hom_eq_id {n : ℕ} {S : SystemOfFields (n + 1)} {V : Manifold (n + 1)}
    {b : S.Field V.boundary} {φ : S.Field V → S.Field V} (h : IsExtension S id b φ) {K : Type w}
    [Field K] (U : LocalRelations S K) (hb : ∀ x, S.bd x = b → S.bd (φ x) = b)
    (hφ : ∀ x, S.bd x = b → φ x = x) : h.hom U hb = 𝟙 _ := by
  refine hom_ext (names V) fun q z => ?_
  have hname : imageName h.isPart = id := funext fun q => imageName_eq h.isPart (e := .refl _) rfl
  rw [h.chainsToSets_hom, hname]
  refine map_eq_of_mem_chainsOn (f := mapSets id (lmapDomain K K φ)) (g := LinearMap.id)
    (Q := {B | B.card = q}) (V := (blobCuts U (names V)).labels {x | S.bd x ∈ ({b} : Set _)})
    (fun B _ u hu => ?_) ?_
  · rw [mapSets_id_single, lmapDomain_apply, LinearMap.id_apply]
    exact congrArg (single B) ((mapDomain_congr fun x hx =>
      hφ x ((Cuts.mem_labels.1 hu).1 x hx).1).trans mapDomain_id)
  · rw [← range_chainsToSets]
    exact LinearMap.mem_range_self _ z

end FurtherProofs.BlobGluing
