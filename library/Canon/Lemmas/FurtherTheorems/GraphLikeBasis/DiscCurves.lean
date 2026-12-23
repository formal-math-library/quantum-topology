/-
Curves in a disc without turnbacks are paired in one way.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelUnique.Pairing
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.JoinedPairs

/-!
# Curves between points on the rim of a disc

Disjoint curves in a closed disc join finitely many points on its rim in pairs which do not cross.
If the points lie on at most three disjoint arcs of the rim, and no curve joins two points of one
arc, then there is only one way to pair them.  A curve which joins two points of one arc encloses
one between neighbours.

## Main definitions

* `FurtherTheorems.GraphLikeBasis.JoinsPairs`: curves which join points in pairs.

## Main results

* `FurtherTheorems.GraphLikeBasis.JoinsPairs.exists_partner`: the pairs do not cross.
* `FurtherTheorems.GraphLikeBasis.JoinsApart.inter_eq`: without turnbacks the pairs are unique.
* `FurtherTheorems.GraphLikeBasis.JoinsPairs.exists_neighbours`: turnbacks between neighbours.
-/

open Set Metric Skein

namespace FurtherTheorems.GraphLikeBasis

variable {X ι : Type*} [TopologicalSpace X]

/-- **Disjoint arcs of a circle**, at least two, read from a suitable cut: the argument is
continuous and injective on their union. -/
theorem exists_cut_argument [Finite ι] {f : X → ℂ} {A : ι → Set X}
    (hf : ∀ i, ContinuousOn f (A i)) (hinj : InjOn f (⋃ i, A i)) (hA : ∀ i, IsCompact (A i))
    (hA1 : ∀ i, ∀ x ∈ A i, ‖f x‖ = 1) (hdis : Pairwise fun i j => Disjoint (A i) (A j)) {i j : ι}
    (hij : i ≠ j) (hi : (A i).Nonempty) (hj : (A j).Nonempty) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ (∀ l, ContinuousOn (fun x => (u * f x).arg) (A l)) ∧
      InjOn (fun x => (u * f x).arg) (⋃ l, A l) := by
  obtain ⟨w, hw, hwA⟩ : ∃ w : ℂ, ‖w‖ = 1 ∧ ∀ l, w ∉ f '' A l := by
    by_contra! hcov
    have hcl : ∀ l, IsClosed (f '' A l) := fun l => ((hA l).image_of_continuousOn (hf l)).isClosed
    have hsub : sphere (0 : ℂ) 1 ⊆ f '' A i ∪ ⋃ l : {l // l ≠ i}, f '' A l := fun z hz => by
      obtain ⟨l, hl⟩ := hcov z (mem_sphere_zero_iff_norm.1 hz)
      by_cases h : l = i
      exacts [Or.inl (h ▸ hl), Or.inr (mem_iUnion.2 ⟨⟨l, h⟩, hl⟩)]
    obtain ⟨a, ha⟩ := hi
    obtain ⟨b, hb⟩ := hj
    obtain ⟨z, -, ⟨x, hx, rfl⟩, hz⟩ := isPreconnected_closed_iff.1
      (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) (0 : ℂ) 1) _ _
      (hcl i) (isClosed_iUnion_of_finite fun l : {l // l ≠ i} => hcl l) hsub
      ⟨f a, mem_sphere_zero_iff_norm.2 (hA1 i a ha), mem_image_of_mem f ha⟩
      ⟨f b, mem_sphere_zero_iff_norm.2 (hA1 j b hb),
        mem_iUnion.2 ⟨⟨j, hij.symm⟩, mem_image_of_mem f hb⟩⟩
    obtain ⟨⟨l, hl⟩, y, hy, hyx⟩ := mem_iUnion.1 hz
    obtain rfl := hinj (mem_iUnion.2 ⟨l, hy⟩) (mem_iUnion.2 ⟨i, hx⟩) hyx
    exact disjoint_left.1 (hdis hl) hy hx
  set u := -(starRingEnd ℂ) w with hu
  have hun : ‖u‖ = 1 := by simp [hu, hw]
  have hu0 : u ≠ 0 := by rw [← norm_ne_zero_iff, hun]; exact one_ne_zero
  have hslit : ∀ l, ∀ x ∈ A l, u * f x ∈ Complex.slitPlane := by
    intro l x hx
    rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨fun harg => hwA l ⟨x, hx, ?_⟩,
      mul_ne_zero hu0 fun h0 => by simpa [h0] using hA1 l x hx⟩
    have h1 := Complex.norm_mul_exp_arg_mul_I (u * f x)
    simp [hun, hA1 l x hx, harg] at h1
    have h2 : w * (starRingEnd ℂ) w = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
      simp
    linear_combination (-(f x)) * h2 + w * h1
  refine ⟨u, hun, fun l x hx => (Complex.continuousAt_arg (hslit l x hx)).comp_continuousWithinAt
    (f := fun x => u * f x) ((hf l x hx).const_smul u), fun x hx y hy hxy => hinj hx hy ?_⟩
  obtain ⟨l, hx⟩ := mem_iUnion.1 hx
  obtain ⟨m, hy⟩ := mem_iUnion.1 hy
  have hxy' : (u * f x).arg = (u * f y).arg := hxy
  refine mul_left_cancel₀ hu0 ?_
  rw [← Complex.norm_mul_exp_arg_mul_I (u * f x), ← Complex.norm_mul_exp_arg_mul_I (u * f y), hxy',
    norm_mul, norm_mul, hA1 l x hx, hA1 m y hy]

/-- The curves in `K` join the points of `V` in pairs. -/
def JoinsPairs (K V : Set X) : Prop :=
  ∀ x ∈ K, ∃ p ∈ V, ∃ q ∈ V, p ≠ q ∧ connectedComponentIn K x ∩ V = {p, q}

variable {B K V : Set X} {f : X → ℂ}

/-- **Curves in a disc do not cross**: they join the points on the rim in pairs which are not
linked. -/
theorem JoinsPairs.exists_partner (h : JoinsPairs K V) (hf : ContinuousOn f B)
    (hinj : InjOn f B) (hB : MapsTo f B (closedBall 0 1)) (hK : IsCompact K) (hKB : K ⊆ B)
    (hV : V ⊆ K) (hV1 : ∀ x ∈ V, ‖f x‖ = 1) {u : ℂ} (hu : ‖u‖ = 1) {key : V → ℝ}
    (hk : ∀ a : V, key a = (u * f a).arg) (hkey : Function.Injective key) :
    ∃ g : V → V, (∀ a, g (g a) = a) ∧ (∀ a, g a ≠ a) ∧
      (∀ a : V, connectedComponentIn K a ∩ V = {(a : X), (g a : X)}) ∧
      ∀ a c, c ≠ a → c ≠ g a → 0 < (key c - key a) * (key c - key (g a)) *
        ((key (g c) - key a) * (key (g c) - key (g a))) := by
  have hex : ∀ a : V, ∃ b : V, b ≠ a ∧
      connectedComponentIn K a ∩ V = {(a : X), (b : X)} := fun a => by
    obtain ⟨p, hp, q, hq, hpq, hc⟩ := h a (hV a.2)
    rcases hc.subset ⟨mem_connectedComponentIn (hV a.2), a.2⟩ with h1 | h1
    · exact ⟨⟨q, hq⟩, fun h2 => hpq (h1.symm.trans (congrArg Subtype.val h2).symm), by rw [hc, h1]⟩
    · exact ⟨⟨p, hp⟩, fun h2 => hpq ((congrArg Subtype.val h2).trans h1), by
        rw [hc, pair_comm, h1]⟩
  choose g hg1 hg2 using hex
  have hcomp : ∀ a, connectedComponentIn K (g a) = connectedComponentIn K (a : X) := fun a =>
    (connectedComponentIn_eq ((hg2 a).superset (Or.inr rfl)).1).symm
  have hgg : ∀ a, g (g a) = a := fun a => by
    have h1 : (g (g a) : X) ∈ ({(a : X), (g a : X)} : Set X) := by
      rw [← hg2 a, ← hcomp a, hg2 (g a)]
      exact Or.inr rfl
    exact h1.elim (fun h1 => Subtype.ext h1) fun h1 => (hg1 (g a) (Subtype.ext h1)).elim
  refine ⟨g, hgg, hg1, hg2, fun a c hca hcga => ?_⟩
  rcases lt_trichotomy 0 ((key c - key a) * (key c - key (g a)) *
      ((key (g c) - key a) * (key (g c) - key (g a)))) with h0 | h0 | h0
  · exact h0
  · rcases mul_eq_zero.1 h0.symm with h0 | h0 <;> rcases mul_eq_zero.1 h0 with h0 | h0
    · exact absurd (hkey (sub_eq_zero.1 h0)) hca
    · exact absurd (hkey (sub_eq_zero.1 h0)) hcga
    · exact absurd (by rw [← hkey (sub_eq_zero.1 h0), hgg]) hcga
    · exact absurd (by rw [← hgg c, hkey (sub_eq_zero.1 h0), hgg]) hca
  simp only [hk] at h0
  have hsub : ∀ a : V, connectedComponentIn K (a : X) ⊆ B := fun a =>
    (connectedComponentIn_subset _ _).trans hKB
  have hcpt : ∀ a : V, IsCompact (f '' connectedComponentIn K a) := fun a => by
    have : CompactSpace K := isCompact_iff_compactSpace.1 hK
    refine IsCompact.image_of_continuousOn ?_ (hf.mono (hsub a))
    rw [connectedComponentIn_eq_image (hV a.2)]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have hpre : ∀ a : V, IsPreconnected (f '' connectedComponentIn K a) := fun a =>
    isPreconnected_connectedComponentIn.image f (hf.mono (hsub a))
  have hball : ∀ a : V, f '' connectedComponentIn K a ⊆ closedBall 0 1 := fun a =>
    (image_mono (hsub a)).trans hB.image_subset
  have hn : ∀ a : V, ‖f a‖ = 1 := fun a => hV1 _ a.2
  have hin : ∀ a : V, f a ∈ f '' connectedComponentIn K a ∧
      f (g a) ∈ f '' connectedComponentIn K a := fun a =>
    ⟨mem_image_of_mem f (mem_connectedComponentIn (hV a.2)),
      mem_image_of_mem f ((hg2 a).superset (Or.inr rfl)).1⟩
  obtain ⟨z, ⟨x, hx, rfl⟩, y, hy, hyx⟩ := FurtherTheory.ColouredRelUnique.inter_nonempty_of_linked
    hu (hn a) (hn (g a)) (hn c) (hn (g c)) h0 (hpre a) (hpre c) (hcpt a) (hcpt c) (hball a)
    (hball c) (hin a).1 (hin a).2 (hin c).1 (hin c).2
  obtain rfl := hinj (hsub c hy) (hsub a hx) hyx
  have h1 : (c : X) ∈ ({(a : X), (g a : X)} : Set X) := by
    rw [← hg2 a, connectedComponentIn_eq hx, ← connectedComponentIn_eq hy]
    exact ⟨mem_connectedComponentIn (hV c.2), c.2⟩
  exact (h1.elim (fun h1 => hca (Subtype.ext h1)) fun h1 => hcga (Subtype.ext h1)).elim

/-- Curves that join points of different sets join points in pairs. -/
theorem JoinsApart.joinsPairs {S : ι → Set X} (h : JoinsApart K S)
    (hdis : Pairwise fun i j => Disjoint (S i) (S j)) : JoinsPairs K (⋃ i, S i) := fun x hx => by
  obtain ⟨i, j, hij, p, hp, q, hq, hpq⟩ := h x hx
  exact ⟨p, mem_iUnion.2 ⟨i, hp⟩, q, mem_iUnion.2 ⟨j, hq⟩,
    fun h => disjoint_left.1 (hdis hij) hp (h ▸ hq), hpq⟩

/-- **Curves in a disc without turnbacks** are paired in one way: if the marked points lie on at
most three disjoint arcs of the rim, and two systems of curves join each of them to a point of
another arc, then both join it to the same point. -/
theorem JoinsApart.inter_eq [Finite ι] (hι : Nat.card ι ≤ 3) (hf : ContinuousOn f B)
    (hinj : InjOn f B) (hB : MapsTo f B (closedBall 0 1)) {A S : ι → Set X}
    (hA : ∀ i, IsCompact (A i)) (hA' : ∀ i, IsPreconnected (A i)) (hAB : ∀ i, A i ⊆ B)
    (hA1 : ∀ i, ∀ x ∈ A i, ‖f x‖ = 1) (hdis : Pairwise fun i j => Disjoint (A i) (A j))
    (hSA : ∀ i, S i ⊆ A i) (hS : ∀ i, (S i).Finite) {K' : Set X} (hK : IsCompact K)
    (hK' : IsCompact K') (hKB : K ⊆ B) (hKB' : K' ⊆ B) (hSK : ∀ i, S i ⊆ K) (hSK' : ∀ i, S i ⊆ K')
    (h : JoinsApart K S) (h' : JoinsApart K' S) {x : X} (hx : x ∈ ⋃ i, S i) :
    connectedComponentIn K x ∩ ⋃ i, S i = connectedComponentIn K' x ∩ ⋃ i, S i := by
  classical
  have hV := iUnion_subset hSK
  obtain ⟨j, l, hjl, p, hp, q, hq, -⟩ := h x (hV hx)
  have hun : ⋃ i, A i ⊆ B := iUnion_subset hAB
  obtain ⟨u, hu, huc, hui⟩ := exists_cut_argument (fun i => hf.mono (hAB i)) (hinj.mono hun) hA hA1
    hdis hjl ⟨p, hSA j hp⟩ ⟨q, hSA l hq⟩
  have hSd : Pairwise fun i j => Disjoint (S i) (S j) := fun i j hij =>
    (hdis hij).mono (hSA i) (hSA j)
  have hV1 : ∀ x ∈ ⋃ i, S i, ‖f x‖ = 1 := fun x hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact hA1 i x (hSA i hi)
  choose grp hgrp using fun x : ⋃ i, S i => mem_iUnion.1 x.2
  have hgrp' : ∀ {x : ⋃ i, S i} {i}, (x : X) ∈ S i → grp x = i := fun {x i} hi =>
    by_contra fun hne => disjoint_left.1 (hSd hne) (hgrp x) hi
  let key : (⋃ i, S i) → ℝ := fun a => (u * f a).arg
  have hkey : Function.Injective key := fun a b hab =>
    Subtype.ext (hui (iUnion_mono hSA a.2) (iUnion_mono hSA b.2) hab)
  obtain ⟨g, hgg, hg1, hg2, hg3⟩ := (h.joinsPairs hSd).exists_partner hf hinj hB hK hKB hV hV1 hu
    (key := key) (fun _ => rfl) hkey
  obtain ⟨g', hgg', hg1', hg2', hg3'⟩ := (h'.joinsPairs hSd).exists_partner hf hinj hB hK' hKB'
    (iUnion_subset hSK') hV1 hu (key := key) (fun _ => rfl) hkey
  have hne : ∀ {K : Set X} {g : (⋃ i, S i) → ⋃ i, S i}, JoinsApart K S → (⋃ i, S i ⊆ K) →
      (∀ a : ⋃ i, S i, connectedComponentIn K a ∩ ⋃ i, S i = {(a : X), (g a : X)}) →
      ∀ a, grp (g a) ≠ grp a := fun {K g} h hV hg a hga => by
    obtain ⟨i, j, hij, p, hp, q, hq, hpq⟩ := h a (hV a.2)
    rw [hg a, pair_eq_pair_iff] at hpq
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hij ((hgrp' hp).symm.trans (hga.symm.trans (hgrp' hq))),
      hij ((hgrp' hp).symm.trans (hga.trans (hgrp' hq)))]
  have : Finite (⋃ i, S i) := (finite_iUnion hS).to_subtype
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite (⋃ i, S i)
  obtain rfl : g = g' := by
    refine noncrossing_matching_unique (grp := grp) hkey (fun a b c hab hbc hac => ?_)
      (fun a b c d => ?_) hgg (hne h hV hg2) hg3 hgg' (hne h' (iUnion_subset hSK') hg2') hg3'
    · obtain ⟨y, hy, hyb⟩ := ((hA' (grp a)).image _ (huc (grp a))).ordConnected.out
        (mem_image_of_mem _ (hSA _ (hgrp a)))
        (mem_image_of_mem _ (show (c : X) ∈ A (grp a) from hac ▸ hSA _ (hgrp c)))
        ⟨hab.le, hbc.le⟩
      have hb := hSA _ (hgrp b)
      obtain rfl := hui (mem_iUnion.2 ⟨_, hy⟩) (mem_iUnion.2 ⟨_, hb⟩) hyb
      exact by_contra fun hne => disjoint_left.1 (hdis hne) hb hy
    · by_contra! hne
      have h4 : Finset.card {grp a, grp b, grp c, grp d} ≤ 3 :=
        (Finset.card_le_univ _).trans (Nat.card_eq_fintype_card (α := ι) ▸ hι)
      rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_insert_of_notMem
        (by simp [hne]), Finset.card_pair hne.2.2.2.2.2] at h4
      omega
  exact (hg2 ⟨x, hx⟩).trans (hg2' ⟨x, hx⟩).symm

/-- **Turnbacks between neighbours.**  If a system of curves in a disc joins two points of one arc
of the rim, it joins two neighbours there. -/
theorem JoinsPairs.exists_neighbours [Finite ι] (h : JoinsPairs K V) (hf : ContinuousOn f B)
    (hinj : InjOn f B) (hB : MapsTo f B (closedBall 0 1)) {A : ι → Set X}
    (hA : ∀ i, IsCompact (A i)) (hAB : ∀ i, A i ⊆ B) (hA1 : ∀ i, ∀ x ∈ A i, ‖f x‖ = 1)
    (hdis : Pairwise fun i j => Disjoint (A i) (A j)) (hK : IsCompact K) (hKB : K ⊆ B) (hV : V ⊆ K)
    (hVA : V ⊆ ⋃ i, A i) {i j : ι} (hij : i ≠ j) (hj : (A j).Nonempty) {γ : ℝ → X}
    (hγ : ContinuousOn γ (Icc (-1) 1)) (hγi : InjOn γ (Icc (-1) 1)) (hγA : A i = γ '' Icc (-1) 1)
    {n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t) (ht1 : ∀ k, t k ∈ Icc (-1 : ℝ) 1)
    (hVt : V ∩ A i = range (γ ∘ t)) {k l : Fin n} (hkl : k ≠ l)
    (hc : γ (t l) ∈ connectedComponentIn K (γ (t k))) :
    ∃ k k' : Fin n, (k : ℕ) + 1 = k' ∧ γ (t k') ∈ connectedComponentIn K (γ (t k)) := by
  have hun : ⋃ i, A i ⊆ B := iUnion_subset hAB
  obtain ⟨u, hu, huc, hui⟩ := exists_cut_argument (fun i => hf.mono (hAB i)) (hinj.mono hun) hA hA1
    hdis hij (hγA ▸ ⟨γ (t k), _, ht1 k, rfl⟩) hj
  have hV1 : ∀ x ∈ V, ‖f x‖ = 1 := fun x hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hVA hx)
    exact hA1 i x hi
  let key : V → ℝ := fun a => (u * f a).arg
  have hkey : Function.Injective key := fun a b hab => Subtype.ext (hui (hVA a.2) (hVA b.2) hab)
  obtain ⟨g, hgg, hg1, hg2, hg3⟩ := h.exists_partner hf hinj hB hK hKB hV hV1 hu (key := key)
    (fun _ => rfl) hkey
  have hmem : ∀ k, γ (t k) ∈ V := fun k => (hVt.superset ⟨k, rfl⟩).1
  have hγm : ∀ s ∈ Icc (-1 : ℝ) 1, γ s ∈ ⋃ i, A i := fun s hs =>
    mem_iUnion.2 ⟨i, hγA ▸ mem_image_of_mem γ hs⟩
  -- the argument along the arc
  let θ : ℝ → ℝ := fun s => (u * f (γ s)).arg
  have hθ : ContinuousOn θ (Icc (-1) 1) :=
    (huc i).comp hγ fun s hs => hγA ▸ mem_image_of_mem γ hs
  have hθi : InjOn θ (Icc (-1) 1) := fun s hs s' hs' h => hγi hs hs' (hui (hγm s hs) (hγm s' hs') h)
  have hmono := hθ.strictMonoOn_of_injOn_Icc' (by norm_num) hθi
  have hbet : ∀ {a b c : Fin n}, a < b → b < c →
      (θ (t b) - θ (t a)) * (θ (t b) - θ (t c)) < 0 := fun {a b c} hab hbc => by
    rcases hmono with hm | hm
    · exact mul_neg_of_pos_of_neg (sub_pos.2 (hm (ht1 a) (ht1 b) (ht hab)))
        (sub_neg.2 (hm (ht1 b) (ht1 c) (ht hbc)))
    · exact mul_neg_of_neg_of_pos (sub_neg.2 (hm (ht1 a) (ht1 b) (ht hab)))
        (sub_pos.2 (hm (ht1 b) (ht1 c) (ht hbc)))
  have hbet' : ∀ {a c : Fin n} {x : V}, a < c → (key x - θ (t a)) * (key x - θ (t c)) < 0 →
      ∃ b, a < b ∧ b < c ∧ γ (t b) = x := fun {a c x} hac hx => by
    obtain ⟨s, hs, hsx⟩ : key x ∈ θ '' Icc (t a) (t c) := by
      have hsub : Icc (t a) (t c) ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (ht1 a).1 (ht1 c).2
      have h1 := (isPreconnected_Icc.image θ (hθ.mono hsub)).ordConnected
      have ha : θ (t a) ∈ θ '' Icc (t a) (t c) := ⟨_, ⟨le_rfl, (ht hac).le⟩, rfl⟩
      have hc : θ (t c) ∈ θ '' Icc (t a) (t c) := ⟨_, ⟨(ht hac).le, le_rfl⟩, rfl⟩
      rcases mul_neg_iff.1 hx with ⟨h2, h3⟩ | ⟨h2, h3⟩
      exacts [h1.out ha hc ⟨by linarith, by linarith⟩, h1.out hc ha ⟨by linarith, by linarith⟩]
    have hs1 : s ∈ Icc (-1 : ℝ) 1 := ⟨(ht1 a).1.trans hs.1, hs.2.trans (ht1 c).2⟩
    have hsx' : γ s = x := hui (hγm s hs1) (hVA x.2) hsx
    obtain ⟨b, hb⟩ : (x : X) ∈ range (γ ∘ t) := hVt ▸ ⟨x.2, hsx' ▸ hγA ▸ mem_image_of_mem γ hs1⟩
    have hsb : s = t b := hγi hs1 (ht1 b) (hsx'.trans hb.symm)
    have hθb : key x = θ (t b) := by rw [← hsb]; exact hsx.symm
    refine ⟨b, ht.lt_iff_lt.1 (lt_of_le_of_ne (hsb ▸ hs.1) fun h => ?_),
      ht.lt_iff_lt.1 (lt_of_le_of_ne (hsb ▸ hs.2) fun h => ?_), hb⟩
    · rw [hθb, ← h, sub_self, zero_mul] at hx
      exact hx.false
    · rw [hθb, ← h, sub_self, mul_zero] at hx
      exact hx.false
  have key' : ∀ (d : ℕ) (k l : Fin n), (l : ℕ) = k + d + 1 → g ⟨_, hmem k⟩ = ⟨_, hmem l⟩ →
      ∃ k k' : Fin n, (k : ℕ) + 1 = k' ∧ γ (t k') ∈ connectedComponentIn K (γ (t k)) := by
    intro d
    induction d using Nat.strong_induction_on with | _ d ih =>
    intro k l hl hg
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact ⟨k, l, by omega, ((hg2 ⟨_, hmem k⟩).superset (Or.inr (congrArg Subtype.val hg).symm)).1⟩
    let m : Fin n := ⟨k + 1, by omega⟩
    have hkm : k < m := Fin.lt_def.2 (by simp [m])
    have hml : m < l := Fin.lt_def.2 (by simp [m]; omega)
    have h1 := hg3 ⟨_, hmem k⟩ ⟨_, hmem m⟩
      (fun h => hkm.ne' (ht.injective (hγi (ht1 m) (ht1 k) (congrArg Subtype.val h))))
      (fun h => hml.ne (ht.injective (hγi (ht1 m) (ht1 l) (congrArg Subtype.val (h.trans hg)))))
    rw [hg] at h1
    obtain ⟨b, hkb, hbl, hb⟩ := hbet' (x := g ⟨_, hmem m⟩) (hkm.trans hml)
      (neg_of_mul_pos_right h1 (hbet hkm hml).le)
    have hbm : b ≠ m := fun h => hg1 ⟨_, hmem m⟩ (Subtype.ext (h ▸ hb).symm)
    have hb' : g ⟨_, hmem m⟩ = ⟨_, hmem b⟩ := Subtype.ext hb.symm
    have hmb : m < b := by
      refine lt_of_le_of_ne (Fin.le_def.2 ?_) hbm.symm
      have := Fin.lt_def.1 hkb
      simpa [m] using this
    have h2 := Fin.lt_def.1 hmb
    have h3 := Fin.lt_def.1 hbl
    exact ih (b - m - 1) (by simp only [m] at h2 ⊢; omega) m b (by omega) hb'
  have hg : g ⟨_, hmem k⟩ = ⟨_, hmem l⟩ := by
    rcases (hg2 ⟨_, hmem k⟩).subset ⟨hc, hmem l⟩ with h1 | h1
    · exact (hkl (ht.injective (hγi (ht1 l) (ht1 k) h1)).symm).elim
    · exact Subtype.ext h1.symm
  rcases lt_or_gt_of_ne hkl with hlt | hlt
  · have := Fin.lt_def.1 hlt
    exact key' (l - k - 1) k l (by omega) hg
  · have := Fin.lt_def.1 hlt
    exact key' (k - l - 1) l k (by omega) (by rw [← hg, hgg])

end FurtherTheorems.GraphLikeBasis
