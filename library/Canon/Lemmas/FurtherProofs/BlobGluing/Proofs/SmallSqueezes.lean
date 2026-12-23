import Canon.Lemmas.FurtherProofs.BlobAction.RegionSqueezes
import Canon.Lemmas.FurtherProofs.BlobGluing.Proofs.SqueezeLevels
import Canon.Lemmas.FurtherProofs.BlobGluing.SmallLabels

/-!
# Squeezing small blobs inside a blob

If fields can be squeezed on a blob `b`, above a level of a function on `b`, then finitely many
configurations of small blobs inside `b` have a squeeze with levels.

## Main results

* `FurtherProofs.BlobGluing.hasSqueeze_of_isAbove`
-/

open Set PLBlob PLTopology Function
open scoped Manifold

universe w

namespace FurtherProofs.BlobGluing

/-- A function of small variation crosses the levels in at most one of several intervals. -/
theorem exists_forall_ne_le_or_le {α : Type*} {f : α → ℝ} {c w : ℝ} (hw : 0 < w)
    (hf : ∀ y y', |f y - f y'| < w) (e : ℕ) : ∃ i : Fin (e + 1), ∀ j ≠ i,
      ∀ u ∈ Ioo (c + 2 * (j : ℕ) * w) (c + (2 * (j : ℕ) + 1) * w),
        (∀ y, f y ≤ u) ∨ ∀ y, u ≤ f y := by
  by_contra! h
  obtain ⟨i, -, u, hu, ⟨y₁, hy₁⟩, y₂, hy₂⟩ := h 0
  obtain ⟨j, hj, u', hu', ⟨y₃, hy₃⟩, y₄, hy₄⟩ := h i
  rcases lt_or_gt_of_ne fun h => hj (Fin.ext h) with h | h
  · have h1 := (abs_lt.1 (hf y₁ y₄)).2
    have h2 : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
    nlinarith [hu.1, hu'.2]
  · have h1 := (abs_lt.1 (hf y₃ y₂)).2
    have h2 : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
    nlinarith [hu.2, hu'.1]

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [Field K] (U : LocalRelations S K)
  {X : Manifold (n + 1)} {γ : Type*} [LinearOrder γ] {ν : γ ≃ Blob X}

/-- **Squeezing small blobs inside a blob.** Let a half bicollar of the blob `b` push it above a
level of a function `f`, such that fields with the boundary value of `x₀` can be squeezed.  Then
blobs on which `f` varies by less than `w` have a squeeze whose levels lie between `c` and
`c + 2 (e + 1) w`. -/
theorem hasSqueeze_of_isAbove {R : γ} {b : Blob X} (hb : ν R = b) {x₀ : S.Field X}
    (hx₀ : (blobCuts U ν).IsCut {R} x₀) {f : b.ball → ℝ} (hf : PL.IsPLMap 𝓘(ℝ, ℝ) f)
    {H : HalfBicollar b.ball} {β β' : ℝ} (hH : H.IsAbove f β β') (hβ : ∃ y, f y < β)
    (hsq : ∀ d, S.bd d = S.bd (S.restrict b x₀) →
      ∃ d', H.IsSqueezed S d d' ∧ S.bd d' = S.bd (S.restrict b x₀))
    {c w : ℝ} (hw : 0 < w) (hc : β' ≤ c) {e : ℕ} {W A : Set γ}
    (hball : ∀ t, c < t → t < c + 2 * (e + 1) * w → t ∈ range f ∧
      ∃ q, b.IsPreimage f (Iic t) (ν q) ∧ q ∈ A ∧ ν q < b)
    (hb' : ∀ q, IsMoved b.map H.push b (ν q) → q ∈ A)
    (hW : ∀ q ∈ W, q ∈ A ∧ (∀ q', IsMoved b.map H.push (ν q) (ν q') → q' ∈ A) ∧
      ∀ t : (ν q).ball → b.ball, IsPart t → b.map ∘ t = (ν q).map →
        ∀ y y', |f (t y) - f (t y')| < w) :
    (blobCuts U ν).HasSqueeze R x₀ W {q | q ∈ A ∧ (blobCuts U ν).inside q R} e := by
  classical
  subst hb
  intro Q hQ
  have hmoved {q q'} (h : IsMoved (ν R).map H.push q q') : q' < ν R :=
    h.lt (isPart_push H) fun hs => by
      obtain ⟨y, hy⟩ := hβ
      exact hy.not_ge (hH.mem_range_push_iff.1 (hs y))
  have hR {Q : Finset γ} (h : R ∈ Q) : ν R ∈ Q.map ν.toEmbedding := mem_map_names h
  have hcut : ∀ a ∈ Q, (blobCuts U ν).IsCut {R} a.2 := fun a ha =>
    (blobCuts U ν).isCut_mono (by simp) (hQ a ha).2.2.2.2
  let g : S.Field X → S.Field X := fun x =>
    if h : ∃ x', S.IsSqueezedOn (ν R).map H x x' then h.choose else x
  have hg : ∀ a ∈ Q, S.IsSqueezedOn (ν R).map H a.2 (g a.2) := fun a ha => by
    have h1 : S.bd (S.restrict (ν R) a.2) = S.bd (S.restrict (ν R) x₀) :=
      (blobCuts U ν).bd_eq (hcut a ha) hx₀ (hQ a ha).2.2.2.1
    obtain ⟨d, hd, hbd⟩ := hsq _ h1
    have h : ∃ x', S.IsSqueezedOn (ν R).map H a.2 x' := ⟨_, SystemOfFields.IsCut.isSqueezedOn
      (hcut a ha) (hR (Finset.mem_singleton_self R)) hd (h1.trans hbd.symm)⟩
    rw [show g a.2 = h.choose from dif_pos h]
    exact h.choose_spec
  have hS₀ : ∀ a ∈ Q, (blobCuts U ν).out R (g a.2) = (blobCuts U ν).out R x₀ := fun a ha =>
    (Quot.sound (hg a ha).1.symm).trans (hQ a ha).2.2.2.1
  have hJ (j : Fin (e + 1)) {t} (ht : t ∈ Ioo (c + 2 * (j : ℕ) * w) (c + (2 * (j : ℕ) + 1) * w)) :
      c < t ∧ t < c + 2 * (e + 1) * w := by
    have h1 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    have h2 : ((j : ℕ) : ℝ) ≤ e := by exact_mod_cast Nat.lt_succ_iff.1 j.2
    constructor <;> nlinarith [ht.1, ht.2]
  obtain ⟨G, M, hGQ, hMg, hG⟩ := exists_levels_of_small (ν := ν) U (ν R).isPart_map hf hH hβ
    (J := fun j : Fin (e + 1) => Ioo (c + 2 * (j : ℕ) * w) (c + (2 * (j : ℕ) + 1) * w))
    (fun j => Real.not_isMeagre_Ioo (by nlinarith)) (fun i j hij t ht t' ht' => by
      have : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast hij
      nlinarith [ht.2, ht'.1])
    (fun j t ht => ⟨hc.trans (hJ j ht).1.le, (hball t (hJ j ht).1 (hJ j ht).2).1⟩)
    (Ψ := {R}) (S₀ := {x | (blobCuts U ν).out R x = (blobCuts U ν).out R x₀})
    (A := {q | q ∈ A ∧ (blobCuts U ν).inside q R}) (fun j t ht => by
      obtain ⟨-, q, ⟨i, hi, hip, hiR⟩, hq, hqR⟩ := hball t (hJ j ht).1 (hJ j ht).2
      exact ⟨q, i, hi, hip, hiR, ⟨hq, hqR⟩, fun r hr => Finset.mem_singleton.1 hr ▸ hqR⟩)
    (g := g) (Q := Q) fun a ha => by
      obtain ⟨haW, hae, haR, -, hcut⟩ := hQ a ha
      have hd := SystemOfFields.IsCut.restricts hcut (hR (Finset.mem_insert_self R a.1))
      obtain ⟨M, s, m, hs, hpart⟩ := SystemOfFields.IsCut.exists_splits_restrict hcut
        (hR (Finset.mem_insert_self R a.1)) hd
      refine ⟨hae, hg a ha, hS₀ a ha, fun q hq => ⟨⟨(hW q (haW hq)).1, haR q hq⟩, fun q' hq' =>
        ⟨(hW q (haW hq)).2.1 q' hq', hmoved hq'⟩⟩, M, s, _, m, hs, fun q hq => ?_,
        fun M' s' m' hs' P hP => SystemOfFields.IsCut.exchange_inside hcut
          (hR (Finset.mem_insert_self R a.1)) hd hs' fun q hq => ?_⟩
      · obtain ⟨t, ht, htq⟩ := (haR q hq).le
        exact ⟨t, hpart _ (mem_map_names (Finset.mem_insert_of_mem hq)) t ht htq, htq,
          exists_forall_ne_le_or_le hw ((hW q (haW hq)).2.2 t ht htq) e⟩
      · obtain ⟨q, hq', rfl⟩ := Finset.mem_map.1 hq
        refine (Finset.mem_union.1 hq').imp (fun hq => ?_) (hP q)
        rw [Finset.mem_singleton.1 hq]
        exact ⟨hR (Finset.mem_insert_self R a.1), lt_irrefl _⟩
  obtain ⟨b, e', he'⟩ := Blob.exists_of_isPart (ν R).isBall_ball
    ((ν R).isPart_map.comp (isPart_push H))
  have hb : IsMoved (ν R).map H.push (ν R) (ν (ν.symm b)) := by
    rw [ν.apply_symm_apply]
    exact ⟨id, e', isPart_id _, rfl, he'⟩
  refine ⟨G, M, ν.symm b, hGQ, ⟨hb' _ hb, hmoved hb⟩, fun {P x} hx => ?_, fun {P u} hu h => ?_⟩
  · obtain ⟨⟨P₀, ha, hP⟩, hM⟩ := hG hx
    rw [hMg]
    refine SystemOfFields.IsCut.squeeze (hQ _ ha).2.2.2.2 (hR (Finset.mem_insert_self R P₀))
      (hg _ ha) fun q' hq' => ?_
    obtain ⟨q', hq'', rfl⟩ := Finset.mem_map.1 hq'
    rcases Finset.mem_union.1 hq'' with hq | hq
    · rw [Finset.mem_singleton.1 hq]
      exact .inl ⟨hR (Finset.mem_insert_self R P₀), lt_irrefl _⟩
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact .inr ⟨_, hR (Finset.mem_insert_self R P₀), hb⟩
    · obtain ⟨q, hqP, rfl⟩ := Finset.mem_image.1 hq
      exact .inr ⟨_, mem_map_names (Finset.mem_insert_of_mem (hP hqP)), hM q hqP⟩
  · rw [hMg]
    refine mapDomain_mem_null_of_isMoved U (hR (Finset.mem_singleton_self R))
      (hR (Finset.mem_singleton_self R)) hb (fun x hx => ?_) ((Cuts.mem_labels.1 h).2 R (by simp))
    obtain ⟨⟨P₀, ha, -⟩, -⟩ := hG (hu x hx)
    exact ⟨hcut _ ha, hg _ ha⟩

end FurtherProofs.BlobGluing
