import Canon.Lemmas.FurtherProofs.BlobAction.BlobRegions
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Topology.GDelta.Basic

/-!
# Enlarging regions by boxes

Consider boxes of varying size around a point, and finitely many regions.  If for each region there
are enough sizes such that the boundary of the box does not meet its blobs, then a box can be added
to each region, monotonically.

## Main definitions

* `PLBlob.Boxes S A Φ₀ I`: boxes of the sizes in the set `I`.
* `PLBlob.Region.IsPlace S v₀ A Φ₀`: the blobs in a part of the region `v₀`.

## Main results

* `PLBlob.Boxes.exists_enlarge`: boxes can be added monotonically.
* `PLBlob.Region.exists_enlarge`: boxes can be added at several places of a region.
-/

open Filter

/-- Elements of sets that are not negligible can be chosen pairwise in general position. -/
theorem exists_pairwise_of_frequently {F α : Type*} [Finite F] {l : Filter α} {A : F → Set α}
    (hA : ∀ a, ∃ᶠ t in l, t ∈ A a) {Q : α → α → Prop} (hQ' : ∀ s t, Q s t → Q t s)
    (hQ : ∀ a, ∀ s ∈ A a, ∀ b, ∀ᶠ t in l, t ∈ A b → Q s t) :
    ∃ c : F → α, (∀ a, c a ∈ A a) ∧ ∀ a b, a ≠ b → Q (c a) (c b) := by
  classical
  have := Fintype.ofFinite F
  suffices h : ∀ s : Finset F, ∃ c : F → α, (∀ a, c a ∈ A a) ∧
      ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Q (c a) (c b) by
    obtain ⟨c, hc, h⟩ := h Finset.univ
    exact ⟨c, hc, fun a b => h a (Finset.mem_univ a) b (Finset.mem_univ b)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    choose c hc using fun a => (hA a).exists
    exact ⟨c, hc, by simp⟩
  | insert a s ha ih =>
    obtain ⟨c, hc, h⟩ := ih
    obtain ⟨t, htA, ht⟩ :=
      ((hA a).and_eventually (eventually_all.2 fun b => hQ b _ (hc b) a)).exists
    refine ⟨Function.update c a t, fun b => ?_, fun b hb d hd hbd => ?_⟩
    · rcases eq_or_ne b a with rfl | hb
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hb]
        exact hc b
    · rcases eq_or_ne b a with rfl | hba
      · rw [Function.update_self, Function.update_of_ne hbd.symm]
        exact hQ' _ _ (ht d htA)
      · rw [Function.update_of_ne hba]
        rcases eq_or_ne d a with rfl | hda
        · rw [Function.update_self]
          exact ht b htA
        · rw [Function.update_of_ne hda]
          exact h b ((Finset.mem_insert.1 hb).resolve_left hba) d
            ((Finset.mem_insert.1 hd).resolve_left hda) hbd

namespace PLBlob

variable {n k : ℕ} (S : SystemOfFields n) {X : Manifold (k + 1)}

open scoped Classical in
/-- **Boxes** of varying size in a part of a manifold, and the sizes for which the boundary of the
box meets a given blob.  Here `A` consists of the blobs inside the part, and `Φ₀` of the part itself
if it is a blob; it is empty if the part is the whole manifold. -/
structure Boxes (A : Set (Blob X)) (Φ₀ : Finset (Blob X)) (I : Set ℝ) where
  /-- The box of a given size. -/
  box : ℝ → Blob X
  /-- The sizes for which the boundary of the box meets a blob. -/
  levels : Blob X → Set ℝ
  mem_of_le : ∀ {b b'}, b ≤ b' → b' ∈ A → b ∈ A
  box_mem : ∀ {t}, t ∈ I → box t ∈ A
  box_le : ∀ {b t}, t ∈ I → b ∈ Φ₀ → box t ≤ b
  box_mono : ∀ {s t}, s ∈ I → t ∈ I → s ≤ t → box s ≤ box t
  levels_mono : ∀ {b b'}, b ≤ b' → b' ∈ A → levels b ⊆ levels b'
  mem_levels : ∀ {b t}, t ∈ I → b ∈ A → box t ≤ b → t ∈ levels b
  le_of_mem_levels : ∀ {s t}, t ∈ I → s ∈ levels (box t) → s ≤ t
  lt_of_mem_levels : ∀ {b s t}, t ∈ I → b ∈ A → t ∉ levels b → ¬b ≤ box t → s ∈ levels b → t < s
  /-- Fields split along the box for almost all sizes. -/
  eventually_isCut : ∀ {Φ x}, S.IsCut Φ x → Φ₀ ⊆ Φ → ∀ᶠ t in residual ℝ, t ∈ I →
    (∀ b ∈ Φ, b ∈ A → b ∉ Φ₀ → t ∉ levels b) → S.IsCut (insert (box t) Φ) x
  /-- Fields that split along a larger box split along the box for almost all sizes. -/
  eventually_isCut_box : ∀ {Φ x s}, S.IsCut Φ x → s ∈ I → box s ∈ Φ → ∀ᶠ t in residual ℝ, t ∈ I →
    t ≤ s → (∀ b ∈ Φ, b < box s → t ∉ levels b) → S.IsCut (insert (box t) Φ) x

namespace Boxes

variable {S} {A : Set (Blob X)} {Φ₀ W : Finset (Blob X)} {I : Set ℝ} (B : Boxes S A Φ₀ I)

open scoped Classical in
/-- **Enlarging regions.**  Finitely many regions are enlarged, monotonically, by boxes, if for each
of them the sizes such that the boundary of the box does not meet its blobs do not form a meagre
set.  The fields still split along given blobs `W` outside the part. -/
theorem exists_enlarge (hW₀ : Φ₀ ⊆ W) (hWA : ∀ b ∈ W, b ∈ A → b ∈ Φ₀) {F : Type*} [Finite F]
    [Preorder F] (r : F →o Region S X)
    (hA : ∀ a, ∀ b' ∈ (r a).blobs, ∀ b ∈ A, b ≤ b' → b' ∈ A)
    (hcut : ∀ a a', a ≤ a' → S.IsCut ((r a').blobs ∪ W ∪ (r a).blobs) (r a).field)
    (hfree : ∀ a, ∃ᶠ t in residual ℝ, t ∈ I ∧ ∀ b ∈ (r a).blobs, b ∈ A → t ∉ B.levels b) :
    ∃ (ρ : F → ℝ) (e : F →o Region S X), ∀ a, ρ a ∈ I ∧ r a ≤ e a ∧ (e a).field = (r a).field ∧
      S.IsCut ((e a).blobs ∪ W) (r a).field ∧
        (e a).blobs = insert (B.box (ρ a)) ((r a).blobs.filter (¬· ≤ B.box (ρ a))) := by
  -- the sizes that are free for a region
  let free (a : F) (t : ℝ) : Prop := ∀ b ∈ (r a).blobs, b ∈ A → t ∉ B.levels b
  have hanti : ∀ {a a' t}, a ≤ a' → free a' t → free a t := fun {a a' t} haa h b hb hbA ht => by
    obtain ⟨b', hb', hbb'⟩ := (r.monotone haa).1 b hb
    have hbA' := hA a' b' hb' b hbA hbb'
    exact h b' hb' hbA' (B.levels_mono hbb' hbA' ht)
  let Φ (a a' : F) : Finset (Blob X) := (r a').blobs ∪ W ∪ (r a).blobs
  have h₀Φ : ∀ a a', Φ₀ ⊆ Φ a a' := fun a a' =>
    hW₀.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  -- the sizes for which the fields split along the box
  let good (t : ℝ) : Prop := ∀ a a', a ≤ a' → ∀ Ψ ∈ (Φ a a').powerset, Φ₀ ⊆ Ψ →
    (∀ b ∈ Ψ, b ∈ A → b ∉ Φ₀ → t ∉ B.levels b) → S.IsCut (insert (B.box t) Ψ) (r a).field
  have hgood : ∀ᶠ t in residual ℝ, t ∈ I → good t := by
    have : ∀ᶠ t in residual ℝ, ∀ a a', ∀ Ψ ∈ (Φ a a').powerset, a ≤ a' → Φ₀ ⊆ Ψ → t ∈ I →
        (∀ b ∈ Ψ, b ∈ A → b ∉ Φ₀ → t ∉ B.levels b) → S.IsCut (insert (B.box t) Ψ) (r a).field := by
      refine eventually_all.2 fun a => eventually_all.2 fun a' => (eventually_all_finset _).2
        fun Ψ hΨ => ?_
      by_cases h : a ≤ a' ∧ Φ₀ ⊆ Ψ
      · exact (B.eventually_isCut ((hcut a a' h.1).mono (Finset.mem_powerset.1 hΨ)) h.2).mono
          fun t ht _ _ => ht
      · exact .of_forall fun t h1 h2 => absurd ⟨h1, h2⟩ h
    exact this.mono fun t ht htI a a' h Ψ hΨ h₀ => ht a a' Ψ hΨ h h₀ htI
  -- the pairs of sizes for which the fields split along both boxes
  let good₂ (s t : ℝ) : Prop := ∀ a a', a ≤ a' → ∀ Ψ ∈ (Φ a a').powerset, Φ₀ ⊆ Ψ →
    (∀ b ∈ Ψ, b ∈ A → b ∉ Φ₀ → s ∉ B.levels b ∧ t ∉ B.levels b) →
      S.IsCut (insert (B.box s) (insert (B.box t) Ψ)) (r a).field
  have hsymm : ∀ s t, good₂ s t → good₂ t s := fun s t h a a' haa Ψ hΨ h₀ hb => by
    rw [Finset.insert_comm]
    exact h a a' haa Ψ hΨ h₀ fun b hbΨ hbA hb₀ => (hb b hbΨ hbA hb₀).symm
  have hgood₂ : ∀ s ∈ I, good s → ∀ᶠ t in residual ℝ, t ∈ I → good₂ s t := by
    intro s hsI hs
    have : ∀ᶠ t in residual ℝ, ∀ a a', ∀ Ψ ∈ (Φ a a').powerset, a ≤ a' → Φ₀ ⊆ Ψ → t ∈ I →
        (∀ b ∈ Ψ, b ∈ A → b ∉ Φ₀ → s ∉ B.levels b ∧ t ∉ B.levels b) →
          S.IsCut (insert (B.box s) (insert (B.box t) Ψ)) (r a).field := by
      refine eventually_all.2 fun a => eventually_all.2 fun a' => (eventually_all_finset _).2
        fun Ψ hΨ => ?_
      by_cases h : a ≤ a' ∧ Φ₀ ⊆ Ψ ∧ ∀ b ∈ Ψ, b ∈ A → b ∉ Φ₀ → s ∉ B.levels b
      · have hs := hs a a' h.1 Ψ hΨ h.2.1 h.2.2
        filter_upwards [B.eventually_isCut hs (h.2.1.trans (Finset.subset_insert _ _)),
          B.eventually_isCut_box hs hsI (Finset.mem_insert_self _ _)] with t h1 h2 _ _ htI hb
        rw [Finset.insert_comm]
        rcases le_or_gt t s with hts | hts
        · refine h2 htI hts fun b hbΨ hbs => ?_
          rcases Finset.mem_insert.1 hbΨ with rfl | hbΨ
          · exact absurd hbs (lt_irrefl _)
          · exact (hb b hbΨ (B.mem_of_le hbs.le (B.box_mem hsI))
              fun hb₀ => hbs.not_ge (B.box_le hsI hb₀)).2
        · refine h1 htI fun b hbΨ hbA hb₀ ht => ?_
          rcases Finset.mem_insert.1 hbΨ with rfl | hbΨ
          exacts [(B.le_of_mem_levels hsI ht).not_gt hts, (hb b hbΨ hbA hb₀).2 ht]
      · exact .of_forall fun t h1 h2 _ hb => absurd ⟨h1, h2, fun b h3 h4 h5 => (hb b h3 h4 h5).1⟩ h
    exact this.mono fun t ht htI a a' h Ψ hΨ h₀ => ht a a' Ψ hΨ h h₀ htI
  -- one free size for each region, in general position
  obtain ⟨c, hc, hcc⟩ := exists_pairwise_of_frequently (A := fun a => {t ∈ I | free a t ∧ good t})
    (fun a => ((hfree a).and_eventually hgood).mono fun t ht => ⟨ht.1.1, ht.1.2, ht.2 ht.1.1⟩) hsymm
    fun a s hs b => (hgood₂ s hs.1 hs.2.2).mono fun t ht h => ht h.1
  have hfin : ∀ a, {t ∈ Set.range c | free a t}.Finite := fun a =>
    (Set.finite_range c).subset fun _ h => h.1
  have hne : ∀ a, {t ∈ Set.range c | free a t}.Nonempty := fun a => ⟨c a, ⟨a, rfl⟩, (hc a).2.1⟩
  -- the least of these sizes that is free
  let ρ (a : F) : ℝ := sInf {t ∈ Set.range c | free a t}
  have hρ : ∀ a, ρ a ∈ {t ∈ Set.range c | free a t} := fun a => (hne a).csInf_mem (hfin a)
  have hρI : ∀ a, ρ a ∈ I := fun a => by
    obtain ⟨⟨b, hb⟩, -⟩ := hρ a
    exact hb ▸ (hc b).1
  have hρmono : ∀ {a a'}, a ≤ a' → ρ a ≤ ρ a' := fun h => csInf_le_csInf (hfin _).bddBelow (hne _)
    fun t ht => ⟨ht.1, hanti h ht.2⟩
  have hρlevels : ∀ {a a'}, a ≤ a' → ∀ b ∈ Φ a a', b ∈ A → b ∉ Φ₀ → ρ a' ∉ B.levels b :=
    fun {a a'} h b hb hbA hb₀ => by
      rcases Finset.mem_union.1 hb with hb | hb
      · rcases Finset.mem_union.1 hb with hb | hb
        exacts [(hρ a').2 b hb hbA, absurd (hWA b hb hbA) hb₀]
      · exact hanti h (hρ a').2 b hb hbA
  let blobs (a : F) : Finset (Blob X) :=
    insert (B.box (ρ a)) ((r a).blobs.filter (¬· ≤ B.box (ρ a)))
  have hblobs : ∀ a, ∀ b ∈ (r a).blobs, ∃ d ∈ blobs a, b ≤ d := fun a b hb => by
    by_cases h : b ≤ B.box (ρ a)
    exacts [⟨_, Finset.mem_insert_self _ _, h⟩,
      ⟨b, Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hb, h⟩), le_rfl⟩]
  have hsub : ∀ a {s : Finset (Blob X)}, (r a).blobs ⊆ s → blobs a ⊆ insert (B.box (ρ a)) s :=
    fun a s h => Finset.insert_subset_insert _ ((Finset.filter_subset _ _).trans h)
  have hΦ₁ : ∀ a a', (r a).blobs ⊆ Φ a a' := fun a a' => Finset.subset_union_right
  have hΦ₂ : ∀ a a', (r a').blobs ⊆ Φ a a' := fun a a' =>
    Finset.subset_union_left.trans Finset.subset_union_left
  have hcut₁ : ∀ {a a'}, a ≤ a' → S.IsCut (insert (B.box (ρ a')) (Φ a a')) (r a).field :=
    fun {a a'} h => by
      obtain ⟨⟨i, hi⟩, -⟩ := hρ a'
      exact hi ▸ (hc i).2.2 a a' h _ (Finset.mem_powerset_self _) (h₀Φ a a') (hi ▸ hρlevels h)
  have hcut₂ : ∀ {a a'}, a ≤ a' → S.IsCut (blobs a ∪ blobs a') (r a).field := fun {a a'} h => by
    rcases eq_or_ne (ρ a) (ρ a') with hρa | hρa
    · exact (hcut₁ h).mono (Finset.union_subset (hρa ▸ hsub a (hΦ₁ a a')) (hsub a' (hΦ₂ a a')))
    · obtain ⟨⟨i, hi⟩, -⟩ := hρ a
      obtain ⟨⟨j, hj⟩, -⟩ := hρ a'
      let Ψ : Finset (Blob X) := (r a').blobs.filter (¬· ≤ B.box (ρ a')) ∪ W ∪ (r a).blobs
      have hΨ : Ψ ⊆ Φ a a' := Finset.union_subset_union_left
        (Finset.union_subset_union_left (Finset.filter_subset _ _))
      have hij : i ≠ j := fun h => hρa (hi.symm.trans ((congrArg c h).trans hj))
      have := hcc i j hij a a' h Ψ (Finset.mem_powerset.2 hΨ)
        (hW₀.trans (Finset.subset_union_right.trans Finset.subset_union_left))
        fun b hb hbA hb₀ => by
          rw [hi, hj]
          have hb' := hρlevels h b (hΨ hb) hbA hb₀
          refine ⟨?_, hb'⟩
          rcases Finset.mem_union.1 hb with hb | hb
          · rcases Finset.mem_union.1 hb with hb | hb
            · exact fun ht => (hρmono h).not_gt (B.lt_of_mem_levels (hρI a') hbA hb'
                (Finset.mem_filter.1 hb).2 ht)
            · exact absurd (hWA b hb hbA) hb₀
          · exact (hρ a).2 b hb hbA
      rw [hi, hj] at this
      exact this.mono (Finset.union_subset
        (hsub a (Finset.subset_union_right.trans (Finset.subset_insert _ _)))
        ((Finset.insert_subset_insert _ (Finset.subset_union_left.trans
          Finset.subset_union_left)).trans (Finset.subset_insert _ _)))
  have hanti' : ∀ a, IsAntichain (· ≤ ·) (blobs a : Set (Blob X)) := fun a => by
    rw [Finset.coe_insert]
    refine ((r a).isAntichain.subset (Finset.filter_subset _ _)).insert
      (fun b hb _ => (Finset.mem_filter.1 hb).2) fun b hb _ hab => ?_
    have hbr := (Finset.mem_filter.1 hb).1
    have hbA := hA a b hbr _ (B.box_mem (hρI a)) hab
    exact (hρ a).2 b hbr hbA (B.mem_levels (hρI a) hbA hab)
  let e (a : F) : Region S X := ⟨blobs a, hanti' a, (r a).field,
    (hcut₂ (le_refl a)).mono Finset.subset_union_left⟩
  have he : ∀ {a a'}, a ≤ a' → e a ≤ e a' := fun {a a'} h => by
    refine ⟨fun b hb => ?_, hcut₂ h, (r.monotone h).2.2.mono (Q := (r a').blobs ∪ blobs a')
      (Region.minimal_of_le (r a').isAntichain (hanti' a') (hblobs a') Finset.subset_union_left
        fun b => Finset.mem_union.1) Finset.subset_union_right (hblobs a')
          ((hcut₁ h).mono (Finset.union_subset ((hΦ₂ a a').trans (Finset.subset_insert _ _))
            (hsub a' (hΦ₂ a a'))))⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact ⟨_, Finset.mem_insert_self _ _, B.box_mono (hρI a) (hρI a') (hρmono h)⟩
    · obtain ⟨b', hb', hbb'⟩ := (r.monotone h).1 b (Finset.mem_filter.1 hb).1
      obtain ⟨d, hd, hbd⟩ := hblobs a' b' hb'
      exact ⟨d, hd, hbb'.trans hbd⟩
  have hcut' := fun a => hcut₁ (le_refl a)
  exact ⟨ρ, ⟨e, fun _ _ h => he h⟩, fun a => ⟨hρI a, ⟨hblobs a, (hcut' a).mono (Finset.union_subset
    ((hΦ₁ a a).trans (Finset.subset_insert _ _)) (hsub a (hΦ₁ a a))), .refl⟩, rfl,
    (hcut' a).mono (Finset.union_subset (hsub a (hΦ₁ a a)) ((Finset.subset_union_right.trans
      Finset.subset_union_left).trans (Finset.subset_insert _ _))), rfl⟩⟩

end Boxes

namespace Region

/-- The blobs of a region; no blobs for the largest element, which stands for the whole manifold. -/
def blobsOf (v : WithTop (Region S X)) : Finset (Blob X) := v.recTopCoe ∅ blobs

variable {S} {u v : Region S X} {v₀ : WithTop (Region S X)}

open scoped Classical in
theorem isCut_union_blobsOf (huv : u ≤ v) (hv : v ≤ v₀) :
    S.IsCut (v.blobs ∪ blobsOf S v₀ ∪ u.blobs) u.field := by
  induction v₀ using WithTop.recTopCoe with
  | top =>
    refine huv.2.1.mono fun b hb => ?_
    simpa [blobsOf, or_comm] using hb
  | coe w => exact IsInside.isCut_union huv (WithTop.coe_le_coe.1 hv)

open scoped Classical in
/-- A region inside `v₀` stays so if blobs in blobs of `v₀` are added. -/
theorem coe_le_of_blobs (hu : u ≤ v₀) (hf : v.field = u.field)
    (hcut : S.IsCut (v.blobs ∪ blobsOf S v₀) u.field)
    (h : ∀ w : Region S X, v₀ = w → ∀ b ∈ v.blobs, ∃ d ∈ w.blobs, b ≤ d) : v ≤ v₀ := by
  induction v₀ using WithTop.recTopCoe with
  | top => exact le_top
  | coe w => exact WithTop.coe_le_coe.2 ⟨h w rfl, hf ▸ hcut, hf ▸ (WithTop.coe_le_coe.1 hu).2.2⟩

variable (S) in
/-- The blobs inside a part of `v₀`, and the part itself if it is a blob. -/
structure IsPlace (v₀ : WithTop (Region S X)) (A : Set (Blob X)) (Φ₀ : Finset (Blob X)) : Prop where
  subset : Φ₀ ⊆ blobsOf S v₀
  mem : ∀ b ∈ blobsOf S v₀, b ∈ A → b ∈ Φ₀
  mem_of_le : ∀ r : Region S X, r ≤ v₀ → ∀ b' ∈ r.blobs, ∀ b ∈ A, b ≤ b' → b' ∈ A
  exists_le : ∀ w : Region S X, v₀ = w → ∀ b ∈ A, ∃ d ∈ w.blobs, b ≤ d

/-- **Enlarging regions by several boxes.**  Finitely many regions are enlarged, monotonically, by
boxes at several places, if at each place and for each region the sizes such that the boundary of
the box does not meet the blobs of the region do not form a meagre set. -/
theorem exists_enlarge {J : Type*} {A : J → Set (Blob X)} {Φ₀ : J → Finset (Blob X)}
    {I : J → Set ℝ} (B : ∀ j, Boxes S (A j) (Φ₀ j) (I j)) (h : ∀ j, IsPlace S v₀ (A j) (Φ₀ j))
    (hne : ∀ i j, i ≠ j → ∀ t ∈ I i, ∀ t' ∈ I j, (B i).box t ∈ A j →
      t' ∉ (B j).levels ((B i).box t)) {F : Type*} [Finite F] [Preorder F] (r : F →o Region S X)
    (hr : ∀ a, r a ≤ v₀)
    (hfree : ∀ j a, ∃ᶠ t in residual ℝ, t ∈ I j ∧
      ∀ b ∈ (r a).blobs, b ∈ A j → t ∉ (B j).levels b)
    (s : Finset J) : ∃ e : F →o Region S X, ∀ a, r a ≤ e a ∧ e a ≤ v₀ ∧
      (∀ b ∈ (e a).blobs, b ∈ (r a).blobs ∨ ∃ j ∈ s, ∃ t ∈ I j, b = (B j).box t) ∧
        ∀ j ∈ s, ∃ t ∈ I j, ∃ b ∈ (e a).blobs, (B j).box t ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨r, fun a => ⟨le_rfl, hr a, fun b hb => .inl hb, by simp⟩⟩
  | insert j s hj ih =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨ρ, e', he'⟩ := (B j).exists_enlarge (h j).subset (h j).mem e
      (fun a => (h j).mem_of_le _ (he a).2.1) (fun a a' haa =>
        isCut_union_blobsOf (e.monotone haa) (he a').2.1) fun a => (hfree j a).mono fun t ht =>
          ⟨ht.1, fun b hb hbA => by
            obtain hb | ⟨i, hi, t', ht', rfl⟩ := (he a).2.2.1 b hb
            exacts [ht.2 b hb hbA, hne i j (ne_of_mem_of_not_mem hi hj) t' ht' t ht.1 hbA]⟩
    refine ⟨e', fun a => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := he a
    obtain ⟨g1, g2, g3, g4, g5⟩ := he' a
    have hmem : ∀ b ∈ (e' a).blobs, b = (B j).box (ρ a) ∨ b ∈ (e a).blobs := fun b hb =>
      (Finset.mem_insert.1 (g5 ▸ hb)).imp_right fun hb => (Finset.mem_filter.1 hb).1
    refine ⟨h1.trans g2, coe_le_of_blobs h2 g3 g4 fun w hw b hb => ?_, fun b hb => ?_,
      fun i hi => ?_⟩
    · rcases hmem b hb with rfl | hb
      · exact (h j).exists_le w hw _ ((B j).box_mem g1)
      · subst hw
        exact (WithTop.coe_le_coe.1 h2).1 b hb
    · rcases hmem b hb with rfl | hb
      · exact .inr ⟨j, Finset.mem_insert_self j s, _, g1, rfl⟩
      · exact (h3 b hb).imp_right fun ⟨i, hi, h⟩ => ⟨i, Finset.mem_insert_of_mem hi, h⟩
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · exact ⟨_, g1, _, g5 ▸ Finset.mem_insert_self _ _, le_rfl⟩
      · obtain ⟨t, ht, b, hb, htb⟩ := h4 i hi
        obtain ⟨d, hd, hbd⟩ := g2.1 b hb
        exact ⟨t, ht, d, hd, htb.trans hbd⟩

end Region

end PLBlob
