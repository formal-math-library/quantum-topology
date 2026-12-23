/-
Labels of blobs in a part of a manifold and in the manifold.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.BlobCuts
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.SqueezedParts
import Canon.Lemmas.StatementNotions.PLBlobs.Push

/-!
# Labels of blobs in a part of a manifold

Let `D` be a part of `W`, and let fields `g x` on `W` restrict to `x` on `D` and agree outside `D`.
Then a combination of fields `x` is null at a blob of `D` if and only if the combination of the
fields `g x` is null at the image of the blob.

## Main definitions

* `FurtherProofs.BlobGluing.IsImage p b a`: the blob `a` of `W` is the image of `b` in `D`.

## Main results

* `FurtherProofs.BlobGluing.mem_null_image_iff`
-/

open PLBlob PLTopology SystemOfFields Set Function

universe w

noncomputable section

namespace FurtherProofs.BlobGluing

section

variable {n k : ℕ} {S : SystemOfFields n}

variable {D W : Manifold (k + 1)} {p : D → W} {b : Blob D} {a : Blob W} {x x' : S.Field D}
  {y y' : S.Field W}

/-- The blob `a` of `W` is the image of the blob `b` of `D` under the map `p : D → W`. -/
def IsImage (p : D → W) (b : Blob D) (a : Blob W) : Prop :=
  ∃ e : a.ball.Homeo b.ball, p ∘ b.map ∘ e = a.map

variable (hy : S.Restricts p y x) (hy' : S.Restricts p y' x')
include hy

/-- The restriction of a field to the image of a blob. -/
theorem restrict_eq_map (hx : S.IsCut {b} x) {e : a.ball.Homeo b.ball}
    (he : p ∘ b.map ∘ e = a.map) : S.restrict a y = S.map e.symm (S.restrict b x) := by
  refine restrict_eq (he ▸ S.restricts_comp hy
    (S.restricts_comp (hx.restricts (Finset.mem_singleton_self b)) ?_))
  exact S.restricts_map_symm e.symm (S.restrict b x)

include hy'

/-- Agreeing outside a blob, on a part and on the whole manifold. -/
theorem outsidePart_image_iff (hab : IsImage p b a) (hx : S.IsCut {b} x) (ha : S.IsCut {a} y)
    (hp : S.SameOutside p y y) (H : S.bd x = S.bd x' → S.SameOutside p y y') :
    outsidePart a y = outsidePart a y' ↔ outsidePart b x = outsidePart b x' := by
  rw [outside_eq_iff ha (Finset.mem_singleton_self a),
    outside_eq_iff hx (Finset.mem_singleton_self b)]
  obtain ⟨e, he⟩ := hab
  refine ⟨fun h => (sameOutside_of_part hx hp hy ?_).2 hy hy', fun h =>
    he ▸ ((H h.bd_eq).comp hy hy' h).comp_homeo e⟩
  have h1 := h.comp_homeo e.symm
  rw [← he] at h1
  convert h1 using 1
  exact funext fun z => congrArg (fun z => p (b.map z)) (e.apply_symm_apply z).symm

end

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [Field K] (U : LocalRelations S K)
  {γ δ : Type*} [DecidableEq γ] [DecidableEq δ] {D W : Manifold (n + 1)} (μ : δ ≃ Blob D)
  (ν : γ ≃ Blob W) {p : D → W}

variable {U μ} in
theorem isCut_names_singleton {b : δ} {x : S.Field D} :
    (blobCuts U μ).IsCut {b} x ↔ S.IsCut {μ b} x := by
  change S.IsCut (({b} : Finset δ).map μ.toEmbedding) x ↔ _
  rw [Finset.map_singleton, Equiv.coe_toEmbedding]

/-- **Nullness in a part of a manifold.** A combination of fields on `D` is null at a blob if and
only if the combination of fields on `W` is null at the image of the blob. -/
theorem mem_null_image_iff {b : δ} {a : γ} (hab : IsImage p (μ b) (ν a))
    {g : S.Field D → S.Field W} {u : S.Field D →₀ K}
    (hu : ∀ x ∈ u.support, S.IsCut {μ b} x ∧ S.IsCut {ν a} (g x) ∧ S.Restricts p (g x) x)
    (H : ∀ x ∈ u.support, ∀ x' ∈ u.support, S.bd x = S.bd x' → S.SameOutside p (g x) (g x')) :
    u.mapDomain g ∈ (blobCuts U ν).null a ↔ u ∈ (blobCuts U μ).null b := by
  classical
  have hgu : ∀ y ∈ (u.mapDomain g).support, ∃ x ∈ u.support, g x = y := fun y hy =>
    Finset.mem_image.1 (Finsupp.mapDomain_support hy)
  have hg : Set.InjOn g u.support := fun x hx x' hx' h => S.restricts_unique
    (hu x hx).2.2 (h ▸ (hu x' hx').2.2)
  rw [Cuts.mem_null_iff_support fun x hx => isCut_names_singleton.2 (hu x hx).1,
    Cuts.mem_null_iff_support fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hgu y hy
      exact isCut_names_singleton.2 (hu x hx).2.1]
  have hab' := hab
  obtain ⟨e, he⟩ := hab'
  have hres : ∀ x ∈ u.support, S.restrict (ν a) (g x) = S.map e.symm (S.restrict (μ b) x) :=
    fun x hx => restrict_eq_map (hu x hx).2.2 (hu x hx).1 he
  have key : ∀ x ∈ u.support,
      (innerPart (S.restrict (ν a)) (outsidePart (ν a)) (outsidePart (ν a) (g x)) (u.mapDomain g) ∈
        U.rel _ (ν a).isBall_ball (S.bd (S.restrict (ν a) (g x))) ↔
      innerPart (S.restrict (μ b)) (outsidePart (μ b)) (outsidePart (μ b) x) u ∈
        U.rel _ (μ b).isBall_ball (S.bd (S.restrict (μ b) x))) := fun x hx => by
    have h1 : innerPart (S.restrict (ν a)) (outsidePart (ν a)) (outsidePart (ν a) (g x))
        (u.mapDomain g) = (innerPart (S.restrict (μ b)) (outsidePart (μ b))
          (outsidePart (μ b) x) u).mapDomain (S.map e.symm) := by
      rw [mapDomain_innerPart (i' := fun x => S.map e.symm (S.restrict (μ b) x)) fun _ _ _ => rfl,
        innerPart, Finsupp.linearCombination_mapDomain, innerPart, Finsupp.linearCombination_apply,
        Finsupp.linearCombination_apply]
      refine Finsupp.sum_congr fun x' hx' => ?_
      simp only [comp_apply, hres x' hx', outsidePart_image_iff (hu x' hx').2.2 (hu x hx).2.2 hab
        (hu x' hx').1 (hu x' hx').2.1 (H x' hx' x' hx' rfl) (H x' hx' x hx)]
    have h2 : U.rel _ (ν a).isBall_ball (S.bd (S.restrict (ν a) (g x))) =
        (U.rel _ (μ b).isBall_ball (S.bd (S.restrict (μ b) x))).map
          (Finsupp.lmapDomain K K (S.map e.symm)) := by
      refine Eq.trans ?_ (U.map_rel (μ b).isBall_ball (ν a).isBall_ball e.symm _).symm
      exact congrArg (U.rel _ _) ((congrArg S.bd (hres x hx)).trans (S.bd_map _ _))
    rw [h1, h2]
    exact (Finsupp.mapDomain_injective (S.map_injective e.symm)).mem_set_image
  refine ⟨fun H x hx => (key x hx).1 (H _ ?_), fun H y hy => ?_⟩
  · rw [Finsupp.mapDomain_support_of_injOn u hg]
    exact Finset.mem_image_of_mem g hx
  obtain ⟨x, hx, rfl⟩ := hgu y hy
  exact (key x hx).2 (H x hx)

end FurtherProofs.BlobGluing

end
