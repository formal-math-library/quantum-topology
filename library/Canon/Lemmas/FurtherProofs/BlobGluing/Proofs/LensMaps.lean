import Canon.Lemmas.FurtherProofs.BlobGluing.HomologyMaps
import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.BoxSqueezes
import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.ExtendedFields
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.LensLevels

/-!
# Squeezing along a lens

Pushing a manifold inwards along a lens at its boundary, and filling the free part with a product
field, induces the identity on the homology of the blob complex.

## Main results

* `FurtherProofs.BlobGluing.exists_homologyMap_lens`
-/

open Set PLBlob PLTopology Function Finsupp CategoryTheory HomologicalComplex
open scoped Manifold

universe w

namespace FurtherProofs.BlobGluing

/-- The map of chains on sets only depends on the elements that occur. -/
theorem mapSets_congr {R γ γ' L L' : Type*} [CommRing R] [LinearOrder γ] [LinearOrder γ']
    [AddCommGroup L] [Module R L] [AddCommGroup L'] [Module R L'] {s s' : γ → γ'} (f : L →ₗ[R] L')
    {z : Finset γ →₀ L} (h : ∀ B ∈ z.support, ∀ q ∈ B, s q = s' q) :
    mapSets s f z = mapSets s' f z := by
  have key : ∀ (B : Finset γ) (x : L), (∀ q ∈ B, s q = s' q) →
      mapSets s f (single B x) = mapSets s' f (single B x) := fun B x hB => by
    induction B using Finset.induction_on_min with
    | empty => rw [mapSets_single_empty, mapSets_single_empty]
    | insert a B ha ih =>
      rw [mapSets_single_insert _ _ ha, mapSets_single_insert _ _ ha,
        ih fun q hq => hB q (Finset.mem_insert_of_mem hq), hB a (Finset.mem_insert_self a B)]
  rw [← z.sum_single, Finsupp.sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun B hB => key B _ (h B hB)

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [Field K] (U : LocalRelations S K)
  {V : Manifold (n + 1)}

/-- **Chains can be moved to small blobs.** -/
theorem exists_setDiff_small {γ : Type*} [LinearOrder γ] (ν : γ ≃ Blob V) {δ : ℝ} (hδ : 0 < δ)
    {Λ : Set (S.Field V)} (hΛ : ∀ T, ∀ x ∈ Λ, ∀ x', (blobCuts U ν).IsCut {T} x →
      (blobCuts U ν).IsCut {T} x' → S.SameOutside (ν T).map x x' → x' ∈ Λ) {m : ℕ}
    {z : Finset γ →₀ (S.Field V →₀ K)}
    (hz : z ∈ chainsOn {B | B.card = m} ((blobCuts U ν).labels Λ))
    (hdz : ∀ B : Finset γ, ¬(B : Set γ) ⊆ smallBlobs ν δ → setDiff K _ z B = 0) :
    ∃ w ∈ chainsOn {B | B.card = m + 1} ((blobCuts U ν).labels Λ),
      ∀ B : Finset γ, ¬(B : Set γ) ⊆ smallBlobs ν δ → setDiff K _ w B = z B := by
  refine Cuts.exists_setDiff_of_small (C := blobCuts U ν) (𝒲 := {W | ∃ δ > 0, W = smallBlobs ν δ})
    ?_ ⟨δ, hδ, rfl⟩ (fun T x hx x' hxT hxT' h => ?_) {B | (B : Set γ) ⊆ smallBlobs ν δ} m
    (fun B hB c _ => (Finset.coe_subset.2 (Finset.erase_subset c B)).trans hB)
    (fun B _ _ h => h) (fun Φ P T hT hTW _ hΦ => absurd (hΦ hT) hTW) hz hdz
  · rintro _ ⟨δ, hδ, rfl⟩ T e
    obtain ⟨Δ, β, r, hT, h⟩ := hasSqueezes (ν := ν) U δ hδ T e
    refine ⟨Δ, β, r, hT, fun i hi => ?_⟩
    obtain ⟨δ', hδ', hδδ', h⟩ := h i hi
    exact ⟨_, ⟨δ', hδ', rfl⟩, smallBlobs_mono hδδ', h⟩
  · exact hΛ T x hx x' hxT hxT' ((outside_eq_iff hxT (mem_map_names
      (Finset.mem_singleton_self T))).1 h.symm)

variable {H : HalfBicollar V} {b : S.Field V.boundary} {φ : S.Field V → S.Field V}

omit U in
/-- Squeezing the fields with a given boundary value extends them. -/
theorem isExtension_of_isSqueezed (h : ∀ x, S.bd x = b → H.IsSqueezed S x (φ x)) :
    IsExtension S H.push b φ where
  isPart := isPart_push H
  restricts x hx := by
    obtain ⟨-, -, -, -, hp, -⟩ := h x hx
    exact hp
  sameOutside x y hx hy := by
    obtain ⟨u, e, hu, he, hp, hc⟩ := h x hx
    obtain ⟨u', e', hu', he', hp', hc'⟩ := h y hy
    obtain rfl := S.restricts_unique
      (S.restricts_of_comp H.isCover.isPL_seam_left (hx ▸ S.restricts_bd x) hu)
      (S.restricts_of_comp H.isCover.isPL_seam_left (hy ▸ S.restricts_bd y) hu')
    obtain rfl := S.restricts_unique he he'
    exact SystemOfFields.sameOutside_of_isCover H.isCover (hx.trans hy.symm) hp hp' hc hc'

/-- **Squeezing above a level below which there are balls is the identity on homology.** -/
theorem exists_setDiff_eq_sub_mapSets {h : V → ℝ} (hh : PL.IsPLMap 𝓘(ℝ, ℝ) h)
    (hrange : Ico 0 1 ⊆ range h)
    (hball : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ (L : Manifold (n + 1)) (i : L → V), L.IsBall ∧
      IsPiece i {v | h v ≤ t}) {β β' : ℝ} (hβ : 0 < β) (hββ' : β ≤ β') (hβ' : β' < 1)
    (hH : H.IsAbove h β β')
    (hφ : ∀ x, S.bd x = b → H.IsSqueezed S x (φ x)) (hb : ∀ x, S.bd x = b → S.bd (φ x) = b) {q : ℕ}
    {z : Finset (Names V) →₀ (S.Field V →₀ K)}
    (hz : z ∈ chainsOn {B | B.card = q}
      ((blobCuts U (names V)).labels {x | S.bd x ∈ ({b} : Set _)}))
    (hdz : setDiff K _ z = 0) :
    ∃ w ∈ chainsOn {B | B.card = q + 1}
      ((blobCuts U (names V)).labels {x | S.bd x ∈ ({b} : Set _)}),
        setDiff K _ w = z - mapSets (imageName (isPart_push H)) (lmapDomain K K φ) z := by
  classical
  have hext := isExtension_of_isSqueezed hφ
  -- intervals of levels
  obtain ⟨w, hw⟩ : ∃ w, 2 * ((q : ℝ) + 1) * w = 1 - β' := ⟨(1 - β') / (2 * (q + 1)), by field_simp⟩
  have hw0 : 0 < w := by
    by_contra! hw0
    have : 2 * ((q : ℝ) + 1) * w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hw0
    linarith
  obtain ⟨δ, hδ, hδh⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hh.1) w hw0
  -- small blobs
  obtain ⟨v, hv, hdv⟩ := exists_setDiff_small U (names V) hδ (Λ := {x | S.bd x ∈ ({b} : Set _)})
    (fun T x hx x' _ _ h => h.bd_eq.symm.trans hx) hz fun B _ => by simp [hdz]
  obtain ⟨y, rfl⟩ : ∃ y, y + setDiff K _ v = z := ⟨_, sub_add_cancel z _⟩
  have hy : y ∈ chainsOn {B | B.card = q}
      ((blobCuts U (names V)).labels {x | S.bd x ∈ ({b} : Set _)}) := by
    refine (Submodule.add_mem_iff_left _ (setDiff_mem_chainsOn (fun B hB c hc _ => ?_) hv)).1 hz
    refine ⟨?_, Cuts.labels_anti (Finset.erase_subset c B)⟩
    rw [mem_ofPred_eq, Finset.card_erase_of_mem hc, show B.card = _ from hB, Nat.add_sub_cancel]
  have hdy : setDiff K _ y = 0 := by rwa [map_add, setDiff_setDiff, add_zero] at hdz
  have hsmall : ∀ B, y B ≠ 0 → (B : Set (Names V)) ⊆ smallBlobs (names V) δ := fun B hB => by
    by_contra h
    have := hdv B h
    rw [Finsupp.add_apply, right_eq_add] at this
    exact hB this
  -- the levels
  obtain ⟨N, hN, hcov⟩ := exists_finite_isCover_level V hh
  have hJ (j : Fin (q + 1)) {t} (ht : t ∈ Ioo (β' + 2 * (j : ℕ) * w) (β' + (2 * (j : ℕ) + 1) * w)) :
      β' < t ∧ t < 1 := by
    have h1 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    have h2 : ((j : ℕ) : ℝ) ≤ q := by exact_mod_cast Nat.lt_succ_iff.1 j.2
    constructor <;> nlinarith [ht.1, ht.2]
  obtain ⟨G, M, hG, hMg, hM⟩ := exists_levels_of_small (ν := names V) U (isPart_id V) hh hH
    (by
      obtain ⟨x, hx⟩ := hrange ⟨le_rfl, zero_lt_one⟩
      exact ⟨x, hx.trans_lt hβ⟩) (e := q)
    (J := fun j : Fin (q + 1) => Ioo (β' + 2 * (j : ℕ) * w) (β' + (2 * (j : ℕ) + 1) * w) \ N)
    (fun j h => Real.not_isMeagre_Ioo (by nlinarith)
      ((h.union hN.isMeagre).mono (subset_sdiff_union _ _))) (fun i j hij t ht t' ht' => by
      have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
      nlinarith [ht.1.2, ht'.1.1])
    (fun j t ht => ⟨(hJ j ht.1).1.le, hrange ⟨hβ.le.trans (hββ'.trans (hJ j ht.1).1.le),
      (hJ j ht.1).2⟩⟩)
    (Ψ := ∅) (S₀ := {x | S.bd x ∈ ({b} : Set _)}) (A := univ) (fun j t ht => by
      obtain ⟨L, i, hL, hi⟩ := hball t ⟨(hβ.trans_le hββ').trans (hJ j ht.1).1, (hJ j ht.1).2⟩
      obtain ⟨E, C, N, a, a', c, c', hcov, ha, -⟩ := hcov t ht.2
      obtain ⟨e, rfl⟩ := IsPiece.exists_homeo ⟨hcov.isPL_left, hcov.injective_left, ha⟩ hi
      have hp := (isPart_of_isCover hcov).comp (isPart_homeo e)
      obtain ⟨q, e', hq⟩ := Blob.exists_of_isPart hL hp
      exact ⟨(names V).symm q, (a ∘ e) ∘ e', ⟨hi.isPL.comp e'.isPL, hi.injective.comp
        (EquivLike.injective e'), ((EquivLike.surjective e').range_comp _).trans hi.range_eq⟩,
          hp.comp (isPart_homeo e'), hq, trivial, by simp⟩)
    (g := φ) (Q := y.support.biUnion fun P => (y P).support.image (Prod.mk P)) fun a ha => by
      simp only [Finset.mem_biUnion, Finset.mem_image, mem_support_iff] at ha
      obtain ⟨P, hP, x, hx, rfl⟩ := ha
      obtain ⟨hcard, hlab⟩ := hy P hP
      obtain ⟨hxb, A, s, m, hs, hpart⟩ := (Cuts.mem_labels.1 hlab).1 x (mem_support_iff.2 hx)
      refine ⟨hcard.le, SystemOfFields.isSqueezedOn_id (hφ x hxb) (hxb.trans (hb x hxb).symm),
        hb x hxb, fun p hp => ⟨trivial, fun _ _ => trivial⟩, A, s, x, m, hs, fun p hp => ?_,
          fun M' s' m' hs' P' hP' => ?_⟩
      · refine ⟨_, hpart _ (mem_map_names hp), rfl, ?_⟩
        obtain ⟨i₀, hi₀⟩ := exists_forall_ne_le_or_le hw0 (c := β')
          (fun y y' => hδh (hsmall P hP hp y y')) q
        exact ⟨i₀, fun j hj u hu => hi₀ j hj u hu.1⟩
      · refine ⟨M', s', m', hs', fun q' hq' => ?_⟩
        obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hq'
        obtain ⟨t, ht, htq⟩ := hP' q (by simpa using hq)
        exact htq ▸ ht
  have hG' : ∀ P, y P ≠ 0 → ∀ x ∈ (y P).support, G P x := fun P hP x hx => hG (P, x) (by
    simp only [Finset.mem_biUnion, Finset.mem_image]
    exact ⟨P, mem_support_iff.2 hP, x, hx, rfl⟩)
  obtain ⟨v', hv', hdv'⟩ := M.exists_setDiff_eq_sub (y := y) (fun P hP => by
    obtain ⟨h1, h2⟩ := hy P hP
    exact ⟨h1, by rwa [Finset.empty_union], hG' P hP⟩) hdy
  -- the images of the blobs
  have hM' : mapSets M.blob (lmapDomain K K φ) y =
      mapSets (imageName (isPart_push H)) (lmapDomain K K φ) y := by
    refine mapSets_congr _ fun P hP p hp => ?_
    rw [mem_support_iff] at hP
    obtain ⟨x, hx⟩ := support_nonempty_iff.2 hP
    obtain ⟨t, e, -, htp, hpe⟩ := (hM (hG' P hP x hx)).2 p hp
    obtain rfl : t = _ := htp
    exact (imageName_eq (isPart_push H) hpe).symm
  have hv'' : v' ∈ chainsOn {B | B.card = q + 1}
      ((blobCuts U (names V)).labels {x | S.bd x ∈ ({b} : Set _)}) := fun P hP => by
    obtain ⟨⟨-, h1⟩, h2⟩ := hv' P hP
    beta_reduce at h2
    exact ⟨h1, by rwa [Finset.empty_union] at h2⟩
  refine ⟨v' + v - mapSets (imageName (isPart_push H)) (lmapDomain K K φ) v,
    sub_mem (add_mem hv'' hv) (mapSets_mem_chainsOn (fun _ _ => hext.mapDomain_mem_labels U hb) hv),
    ?_⟩
  rw [map_sub, map_add, hdv', hMg, hM', setDiff_mapSets, map_add]
  abel

/-- **Squeezing along a lens is the identity on homology**, for almost all radii of the lens. -/
theorem exists_homologyMap_lens (C : BoundaryChart V) (b : S.Field V.boundary) :
    ∃ T : Set ℝ, IsMeagre T ∧ ∀ c ∉ T, ∀ (hc : 0 < c) (hc1 : c < 1), 2 * c < 1 →
      ∃ (φ : S.Field V → S.Field V)
        (h : ∀ x, S.bd x = b → (C.lens hc hc1).IsSqueezed S x (φ x))
        (hb : ∀ x, S.bd x = b → S.bd (φ x) = b),
          ∀ q, homologyMap ((isExtension_of_isSqueezed h).hom U hb) q = 𝟙 _ := by
  classical
  obtain ⟨h, hh, hrange, hH, hball⟩ := C.exists_isAbove_lens
  obtain ⟨T, hT, hsq⟩ := HalfBicollar.exists_isMeagre_isSqueezed (Nat.lt_succ_self n) hh b
  refine ⟨T, hT, fun c hcT hc hc1 h2c => ?_⟩
  choose! φ hφ hb using hsq c hcT _ _ (hH c hc hc1 h2c)
  refine ⟨φ, hφ, hb, fun q => ((homologyMap_id _ q).symm.trans
    (homologyMap_eq fun z hz => ?_)).symm⟩
  have hdz : setDiff K _ (chainsToSets U {b} (names V) q z) = 0 := by
    rcases q with _ | q
    · refine (Submodule.mem_bot K).1 (map_mem_of_mem_chainsOn (Q := {B | B.card = 0})
        (V := (blobCuts U (names V)).labels {x | S.bd x ∈ ({b} : Set _)}) (fun B hB x _ => ?_) ?_)
      · rw [Finset.card_eq_zero.1 hB, setDiff_single]
        simp
      · rw [← range_chainsToSets]
        exact LinearMap.mem_range_self _ z
    · rw [setDiff_chainsToSets]
      exact (congrArg _ (by rwa [ChainComplex.next_nat_succ] at hz)).trans (map_zero _)
  obtain ⟨w, hw, hdw⟩ := exists_setDiff_eq_sub_mapSets U hh hrange hball hc (by linarith) h2c
    (hH c hc hc1 h2c) hφ hb (by
      rw [← range_chainsToSets]
      exact LinearMap.mem_range_self _ z) hdz
  rw [← range_chainsToSets] at hw
  obtain ⟨w, rfl⟩ := hw
  refine ⟨w, chainsToSets_injective U {b} (names V) q ?_⟩
  rw [← setDiff_chainsToSets, hdw, map_sub, IsExtension.chainsToSets_hom]
  rfl

end FurtherProofs.BlobGluing
