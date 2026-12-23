/-
Homotopy colimits of blob complexes over finite sets of levels.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.LevelColimit
import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.BoxSqueezes
import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.FreeLevels
import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.GluedPairs

/-!
# Blob complexes and levels

The relative cycles of the blob complex, up to chains on blobs that miss an interval of levels of a
function, are boundaries.  So the blob complex is the homotopy colimit of the subcomplexes of chains
that split along finitely many levels, if almost all levels that miss the blobs can be added to a
splitting.

## Main results

* `FurtherProofs.BlobGluing.exists_terms_sub`
* `FurtherProofs.BlobGluing.quasiIso_hocolimDesc_of_isOnto`
-/

open PLBlob SystemOfFields CategoryTheory Limits ChainFactorization FieldTheoryResults.BlobGluing

universe w

noncomputable section

namespace FurtherProofs.BlobGluing

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)} {K : Type w} [Field K]
  {U : LocalRelations S K} {C : Set (S.Field X.boundary)}

theorem terms_apply (q : ℕ) (z : (U.blobComplex C).X q) (B : Finset (OrderedBlob X))
    (f : S.Field X) : terms U C q z (B, f) = chainsToSets U C (orderedBlob X) q z B f := by
  refine (setsToPairs_apply _ _).trans (congrArg (fun B : Finset (OrderedBlob X) =>
    chainsToSets U C (orderedBlob X) q z B f) Finset.map_refl)

/-- Relative cycles of the blob complex, up to blobs that miss an interval of levels. -/
theorem exists_terms_sub {h : X → ℝ} (hh : Continuous h) (q : ℕ) (x : (U.blobComplex C).X q)
    (hx : ∀ a, ¬MissesLevels (orderedBlob X) h a.1 →
      terms U C (q - 1) ((U.blobComplex C).d q (q - 1) x) a = 0) :
    ∃ w, ∀ a, ¬MissesLevels (orderedBlob X) h a.1 →
      terms U C q (x - (U.blobComplex C).d (q + 1) q w) a = 0 := by
  have hmem : ∀ q x, chainsToSets U C (orderedBlob X) q x ∈
      chainsOn {B | B.card = q} ((blobCuts U (orderedBlob X)).labels {x | S.bd x ∈ C}) := fun q x =>
    range_chainsToSets (U := U) (C := C) (orderedBlob X) q ▸ LinearMap.mem_range_self _ x
  obtain ⟨w, hw, hxw⟩ := exists_setDiff_of_squeezes (hasSqueezes U) hh (Λ := {x | S.bd x ∈ C})
    (fun T x hx x' _ _ h' => (h'.bd_eq ▸ hx : S.bd x' ∈ C)) q (hmem q x) fun B hB => by
      rcases q with _ | q
      · by_contra h0
        obtain ⟨B', b, hb, hB', rfl⟩ := exists_erase_of_setDiff_ne_zero h0
        have h1 : B'.card = 0 := ((mem_chainsOn.1 (hmem 0 x)) B' hB').1
        exact absurd (Finset.card_eq_zero.1 h1 ▸ hb) (Finset.notMem_empty b)
      · rw [setDiff_chainsToSets]
        exact Finsupp.ext fun f => (terms_apply q _ B f).symm.trans (hx (B, f) hB)
  rw [← range_chainsToSets (U := U) (C := C)] at hw
  obtain ⟨w, rfl⟩ := hw
  refine ⟨w, fun ⟨B, f⟩ hB => (terms_apply q _ B f).trans ?_⟩
  rw [map_sub, ← setDiff_chainsToSets]
  exact (congr($(sub_eq_zero.2 (hxw B hB).symm) f))

variable {T : Type} [Nonempty T] [DecidableEq T]
  {D : {x : Finset T // x.Nonempty}ᵒᵈ ⥤ ChainComplex (ModuleCat.{w} K) ℕ}

/-- **Levels.** Let a diagram on the nonempty finite sets of levels consist of the subcomplexes of
the chains whose terms split along these levels. -/
theorem quasiIso_hocolimDesc_of_isOnto (α : D ⟶ (Functor.const _).obj (U.blobComplex C))
    {P : Finset T → Set (Finset (Blob X) × S.Field X)} (hP : diagrams C ⊆ P ∅)
    (hα : ∀ x, IsOnto (α.app x) (P x.ofDual.1)) {h : X → ℝ} (hh : Continuous h)
    (hgen : ∀ B, MissesLevels (orderedBlob X) h B → ∃ l : Filter T, l.NeBot ∧
      ∀ (x : Finset T) f, (B, f) ∈ P x → ∀ᶠ t in l, (B, f) ∈ P (insert t x))
    (hrel : ∀ x : Finset T, x.Nonempty → ∀ q z, (∀ a, terms U C q z a ≠ 0 → a ∈ P x) →
      (∀ a, ¬MissesLevels (orderedBlob X) h a.1 →
        terms U C (q - 1) ((U.blobComplex C).d q (q - 1) z) a = 0) →
        ∃ w, (∀ a, terms U C (q + 1) w a ≠ 0 → a ∈ P x) ∧
          ∀ a, ¬MissesLevels (orderedBlob X) h a.1 →
            terms U C q (z - (U.blobComplex C).d (q + 1) q w) a = 0) :
    QuasiIso (hocolimDesc ⟨_, α⟩) := by
  have hφ : ∀ q (z : (U.blobComplex C).X q) (B : Finset (OrderedBlob X)),
      chainsToSets U C (orderedBlob X) q z B = 0 ↔ ∀ f, terms U C q z (B, f) = 0 := fun q z B =>
    ⟨fun h f => (terms_apply q z B f).trans congr($h f),
      fun h => Finsupp.ext fun f => (terms_apply q z B f).symm.trans (h f)⟩
  have hleg : ∀ q x (z : (U.blobComplex C).X q), z ∈ legRange ⟨_, α⟩ q x ↔
      ∀ a, terms U C q z a ≠ 0 → a ∈ P x.ofDual.1 := fun q x z => (hα x).mem_range_iff q z
  refine quasiIso_hocolimDesc_of_levels (c := ⟨_, α⟩) (γ := OrderedBlob X) (F := S.Field X)
    (fun x q => (hα x).injective q)
    (φ := fun q => chainsToSets U C (orderedBlob X) q) (chainsToSets_injective U C (orderedBlob X))
    (fun q z => (setDiff_chainsToSets U C (orderedBlob X) q z).symm) (fun q z B => ?_)
    (fun x B f => (B, f) ∈ P x) (fun q z B f h => hP ?_) (fun x q z => ?_)
    {B | MissesLevels (orderedBlob X) h B} (fun B hB b _ => MissesLevels.mono hB (B.erase_subset b))
    hgen (fun q b hb => ?_) fun x q b hb hdb => ?_
  · have hz : chainsToSets U C (orderedBlob X) q z ∈ LinearMap.range _ := ⟨z, rfl⟩
    rw [range_chainsToSets, mem_chainsOn] at hz ⊢
    intro B' hB'
    obtain rfl : B = B' := by_contra fun hne => hB' (Finsupp.single_eq_of_ne (Ne.symm hne))
    rw [Finsupp.single_eq_same] at hB' ⊢
    exact hz B hB'
  · exact (mem_of_terms_ne_zero (C := C) (z := z) (a := (B, f)) (terms_apply q z B f ▸ h)).2
  · exact (hleg q x z).trans (Prod.forall.trans (forall₂_congr fun B f =>
      imp_congr_left (not_congr (Eq.congr_left (terms_apply q z B f)))))
  · obtain ⟨w, hw⟩ := exists_terms_sub hh q b fun a ha => (hφ _ _ _).1 (hb a.1 ha) a.2
    exact ⟨w, fun B hB => (hφ _ _ _).2 fun f => hw (B, f) hB⟩
  · obtain ⟨w, hw, hbw⟩ := hrel _ x.ofDual.2 q b ((hleg q x b).1 hb)
      fun a ha => (hφ _ _ _).1 (hdb a.1 ha) a.2
    exact ⟨w, (hleg _ x w).2 hw, fun B hB => (hφ _ _ _).2 fun f => hbw (B, f) hB⟩

end FurtherProofs.BlobGluing

end
