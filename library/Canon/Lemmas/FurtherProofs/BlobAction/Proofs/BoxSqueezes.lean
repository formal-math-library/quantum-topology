import Canon.Lemmas.FurtherProofs.BlobAction.Proofs.RegionResolution
import Canon.Lemmas.FurtherProofs.BlobAction.Proofs.SqueezedChanges
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.BoxBicollar

/-!
# Squeezing regions at boxes

Let `L` be a functor on regions that does not change when a region is squeezed at one of its blobs.
Then it has squeezes at all boxes.

## Main definitions

* `FurtherProofs.BlobAction.IsSqueezeInvariant L`: the values of `L` do not change when a region
  is squeezed at one of its blobs.

## Main results

* `FurtherProofs.BlobAction.hasSqueeze`: squeezing parts of a blob above a level.
* `FurtherProofs.BlobAction.hasBoxSqueezes`: squeezing boxes.
-/

open Set PLBlob PLTopology BoxIntegral
open scoped Manifold

namespace PLBlob

variable {n k : ℕ} {S : SystemOfFields n} {X : Manifold (k + 1)}

/-- Fields that agree outside a configuration have the same boundary values on its blobs. -/
theorem SystemOfFields.IsChange.bd_restrict_eq {V : Finset (Blob X)} {x y : S.Field X} {b : Blob X}
    (h : S.IsChange V x y) (hV : ∀ a ∈ V, Minimal (· ∈ V) a) (hb : b ∈ V) :
    S.bd (S.restrict b y) = S.bd (S.restrict b x) := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨hx, a, ha, e, rfl⟩ := h
    rw [hx.bd_restrict_replace (hV a ha) hb, ih]

end PLBlob

namespace FurtherProofs.BlobAction

open PLBlob

universe u w

variable {K : Type u} [CommRing K] {n k : ℕ} {S : SystemOfFields n} {X : Manifold (k + 1)}
  (L : Coefficients.{u, 0, w} K (Region S X))

open scoped Classical in
/-- The values of the functor `L` do not change when a region is squeezed at one of its blobs. -/
def IsSqueezeInvariant : Prop :=
  ∀ (r r' : Region S X) (h : r' ≤ r) (b b' : Blob X) (H : HalfBicollar b.ball)
    (e : b'.ball.Homeo b.ball), b ∈ r.blobs → b.map ∘ H.push ∘ e = b'.map →
      r'.blobs = insert b' (r.blobs.erase b) → S.IsSqueezedOn b.map H r.field r'.field →
        ∀ m, Function.Bijective (L.res m h)

variable {L}

/-- **Squeezing the parts of a blob.**  Let `T` be a blob of the region `v` with a half bicollar
above the level `β` of a function, and assume that all fields on `T` with the boundary value given
by `v` can be squeezed.  Then the regions in `v` that contain the part of `T` below a higher level
can be squeezed. -/
theorem hasSqueeze (hL : IsSqueezeInvariant L) {v : Region S X} {T : Blob X} (hT : T ∈ v.blobs)
    {f : T.ball → ℝ} (hf : PL.IsPLMap 𝓘(ℝ, ℝ) f) {β γ : ℝ} {H : HalfBicollar T.ball}
    (hH : H.IsAbove f β γ) (hsq : ∀ d, S.bd d = S.bd (S.restrict T v.field) →
      ∃ d', H.IsSqueezed S d d' ∧ S.bd d = S.bd d') : HasSqueeze L v T f β γ := by
  classical
  have hV : ∀ a ∈ v.blobs, Minimal (· ∈ v.blobs) a := fun a ha =>
    ⟨ha, fun c hc hca => (v.isAntichain.eq hc ha hca).ge⟩
  -- squeezing is local
  have hN : ∀ x : S.Field X, ∃ N : Set ℝ, IsMeagre N ∧ ∀ t ∉ N, γ ≤ t → ∀ x',
      S.IsSqueezedOn T.map H x x' → ∀ (L : Manifold (k + 1)) (i : L → T.ball)
        (hi : IsPiece i {y | f y ≤ t}) (hL : ∀ d, H.incl d ∈ range i),
          S.IsSqueezedOn (T.map ∘ i) (H.restrict hi.isPL hi.injective hL) x x' := fun x => by
    by_cases h : ∃ x', S.IsSqueezedOn T.map H x x'
    · obtain ⟨x', h⟩ := h
      obtain ⟨N, hN, h'⟩ := h.exists_isMeagre hf hH
      exact ⟨N, hN, fun t ht hγ x'' hx'' => h.unique hx'' ▸ h' t ht hγ⟩
    · exact ⟨∅, .empty, fun t _ _ x' hx' => absurd ⟨x', hx'⟩ h⟩
  choose N hN hloc using hN
  have key : ∀ t e, e ≤ v → t ∉ N e.field → γ < t → e.IsFilledBelow T f t → ∃ r : Region S X,
      e.IsSqueezedAt r T H ∧ (∃ h : r ≤ e, ∀ m, Function.Bijective (L.res m h)) ∧
        ∀ c ∈ r.blobs, T.IsPreimage f (Icc β t) c ∨ c ∈ e.blobs ∧ ¬T.IsPreimage f (Iic t) c := by
    rintro t e he ht hγ ⟨E, hE, ⟨i, hi, hip, hiE⟩, hE'⟩
    have hTe := Finset.mem_union_right e.blobs hT
    obtain ⟨d', hd', hbd⟩ := hsq _ (he.2.2.bd_restrict_eq hV hT).symm
    have hx := he.2.1.isSqueezedOn hTe hd' hbd
    have hincl : ∀ d, H.incl d ∈ range i := fun d =>
      hi.range_eq.superset ((hH.incl_le d).trans hγ.le)
    have hx' := hloc _ t ht hγ.le _ hx _ i hi hincl
    rw [hiE] at hx'
    obtain ⟨r, b, g, hg, hb, hr, hre⟩ := e.exists_squeeze hE hx'
    have hgb : T.map ∘ H.push ∘ i ∘ g = b.map := by
      rw [← hg, ← hiE]
      exact funext fun x => congrArg T.map (H.push_restrict hi.isPL hi.injective hincl (g x)).symm
    have hmoved : IsMoved T.map H.push E b := ⟨i, g, hip, hiE, hgb⟩
    have hfixed : ∀ c ∈ e.blobs, c ≤ T → c ≠ E → IsMoved T.map H.push c c := fun c hc hcT hcE => by
      obtain ⟨s, hs, hsc, hst⟩ := hE' c hc hcT hcE
      refine ⟨s, .refl _, hs, hsc, hsc ▸ funext fun y => congrArg T.map ?_⟩
      exact hH.push_eq (hγ.le.trans (hst y))
    have hET : E ≤ T := ⟨i, hip, hiE⟩
    refine ⟨r, ⟨fun c hc => ?_, fun c hc => ?_, hr ▸ hx⟩,
      ⟨hre, hL e r hre E b _ g hE hg hb (hr ▸ hx')⟩, fun c hc => ?_⟩
    · by_cases hcE : c = E
      · exact .inr ⟨b, hb ▸ Finset.mem_insert_self b _, hcE ▸ hmoved⟩
      · have hcr : c ∈ r.blobs := hb ▸ Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hcE, hc⟩)
        by_cases hcT : c ≤ T
        exacts [.inr ⟨c, hcr, hfixed c hc hcT hcE⟩, .inl ⟨hcT, hcr⟩]
    · rcases Finset.mem_insert.1 (hb ▸ hc) with rfl | hc
      · exact .inr ⟨E, hE, hmoved⟩
      · obtain ⟨hcE, hc⟩ := Finset.mem_erase.1 hc
        by_cases hcT : c ≤ T
        exacts [.inr ⟨c, hc, hfixed c hc hcT hcE⟩, .inl ⟨hc, hcT⟩]
    · rcases Finset.mem_insert.1 (hb ▸ hc) with rfl | hc
      · refine .inl ⟨H.push ∘ i ∘ g, ⟨H.isPL_push.comp (hi.isPL.comp g.isPL), H.push_injective.comp
          (hi.injective.comp (EquivLike.injective g)), ?_⟩, (isPart_push H).comp
            (hip.comp (isPart_homeo g)), hgb⟩
        ext y
        constructor
        · rintro ⟨z, rfl⟩
          refine ⟨hH.mem_range_push_iff.1 (mem_range_self _), ?_⟩
          have hz : f (i (g z)) ≤ t := hi.range_eq.subset (mem_range_self _)
          by_cases hd : i (g z) ∈ range H.incl
          · obtain ⟨d, hd⟩ := hd
            change f (H.push (i (g z))) ≤ t
            rw [← hd, H.push_incl]
            exact (hH.incl_le _).trans hγ.le
          · exact (congrArg f (H.push_of_notMem hd)).trans_le hz
        · rintro ⟨hy, hy'⟩
          obtain ⟨z, rfl⟩ := hH.mem_range_push_iff.2 hy
          have hz : f z ≤ t := by
            by_contra! h
            rw [hH.push_eq (hγ.le.trans h.le)] at hy'
            exact hy'.not_gt h
          obtain ⟨w, rfl⟩ := hi.range_eq.superset hz
          obtain ⟨w, rfl⟩ := EquivLike.surjective g w
          exact ⟨w, rfl⟩
      · obtain ⟨hcE, hc⟩ := Finset.mem_erase.1 hc
        exact .inr ⟨hc, fun h => hcE (h.eq ⟨i, hi, hip, hiE⟩)⟩
  choose! sq hsq₁ hsq₂ hsq₃ using key
  exact ⟨N, sq, hN, fun e he t ht hγ het => ⟨hsq₂ t e he ht hγ het, hsq₃ t e he ht hγ het,
    fun e' hee he' t' ht' htt' het' => (hsq₁ t e he ht hγ het).mono
      (hsq₁ t' e' he' ht' (hγ.trans htt') het') hee he' hT⟩⟩

/-- **Squeezing boxes.** -/
theorem hasBoxSqueezes (hk : k < n) (hL : IsSqueezeInvariant L) : HasBoxSqueezes L := by
  intro v B I h hB i l u hl hlu hu
  obtain ⟨N, hN, hsq⟩ := HalfBicollar.exists_isMeagre_isSqueezed hk (B.isPLMap_coord h i)
    (S.bd (S.restrict (B.sub h) v.field))
  obtain ⟨β, hβ, hβN⟩ := hN.exists_mem_Ioo hlu
  have hH := (isAbove_boxBicollar (hab := I.lower_lt_upper) (i := i) (hβ := hl.trans_lt hβ.1)
    (h2 := by linarith [hβ.2])).map (B.subHomeo h).symm
  refine ⟨β, hβ, hasSqueeze hL hB (B.isPLMap_coord h i) hH fun d hd => ?_⟩
  obtain ⟨d', hd', hb⟩ := hsq β hβN _ _ hH d hd
  exact ⟨d', hd', hd.trans hb.symm⟩

end FurtherProofs.BlobAction
