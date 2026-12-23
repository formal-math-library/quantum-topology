/-
The exchange law for the signs of nets.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LabelledHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SheetsSystem
import Mathlib.Data.Sign.Defs

/-!
# The exchange law

A closed net consists of left halves and right halves with solutions, whose ends have the same
labels; halves with the same label are glued there.  Let a net be cut at some labels into an inner
net and an outer net.  If two inner nets and two outer nets fit together, then the signs `s i j` of
the four closed nets satisfy `s i₁ j₁ * s i₂ j₂ = s i₁ j₂ * s i₂ j₁`.

For the proof three closed nets are taken together.  The same left halves and right halves are also
joined in other ways at the cut, and the signs of the unions of two left halves with two right
halves are products.

## Main result

* `FurtherProofs.PropertyP.SolvedHalf.exchange`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Labels

variable {Λ Λ' : Type}

/-- Three copies of the labels, with a permutation of those at the cut. -/
private def cut (side : Λ → SignType) (σ : Equiv.Perm (Fin 3)) (r : Fin 3) (l : Λ) :
    Σ _ : Fin 3, Λ :=
  ⟨if side l = 0 then σ r else r, l⟩

/-- The labels of three nets do not depend on the permutation at the cut. -/
private theorem sum_map_cut {side : Λ → SignType} {S : Fin 3 → Multiset Λ} {Z : Multiset Λ}
    (hS : ∀ r, (S r).filter (fun l => side l = 0) = Z) (σ : Equiv.Perm (Fin 3)) :
    ∑ r, (S r).map (cut side σ r) = Finset.univ.val.sigma S := by
  have h : ∀ σ : Equiv.Perm (Fin 3), ∑ r, (S r).map (cut side σ r) =
      ∑ r, Z.map (Sigma.mk (σ r)) +
        ∑ r, ((S r).filter fun l => ¬side l = 0).map (Sigma.mk (β := fun _ : Fin 3 => Λ) r) :=
    fun σ => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      conv_lhs => rw [← Multiset.filter_add_not (fun l => side l = 0) (S r)]
      rw [Multiset.map_add, hS]
      congr 1
      · refine Multiset.map_congr rfl fun l hl => ?_
        rw [← hS r] at hl
        rw [cut, if_pos (Multiset.mem_filter.1 hl).2]
      · refine Multiset.map_congr rfl fun l hl => ?_
        rw [cut, if_neg (Multiset.mem_filter.1 hl).2]
  rw [h, Equiv.sum_comp σ fun r => Z.map (Sigma.mk r)]
  refine (h 1).symm.trans (Finset.sum_congr (g := fun r => (S r).map (Sigma.mk r)) rfl fun r _ =>
    Multiset.map_congr rfl fun l _ => ?_)
  simp [cut]

variable {ϑ N E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}

/-- Three nets are divided into groups in another way. -/
private theorem sum_map_eq_sum_map {m m' : Fin 3 → Multiset (LabelledHalf ϑ N Λ J)}
    (τ : Equiv.Perm (Fin 3)) {y z : Fin 3 → Λ → Λ'}
    (h : ∀ r, ∀ p ∈ m r, ∀ x, y r (p.label x) = z r (p.label x))
    (h' : ∀ r, ∀ p ∈ m' (τ r), ∀ x, y (τ r) (p.label x) = z r (p.label x)) :
    ∑ r, (m r + m' r).map (LabelledHalf.map (y r)) =
      ∑ r, (m r + m' (τ r)).map (LabelledHalf.map (z r)) := by
  simp only [Multiset.map_add, Finset.sum_add_distrib]
  rw [← Equiv.sum_comp τ fun r => (m' r).map (LabelledHalf.map (y r))]
  congr 1 <;> refine Finset.sum_congr rfl fun r _ => Multiset.map_congr rfl fun p hp => ?_
  · simp only [LabelledHalf.map, h r p hp]
  · simp only [LabelledHalf.map, h' r p hp]

end Labels

variable {ϑ N K Λ E' H' : Type} [Fintype ϑ] [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N]

/-- Reversed ends. -/
private theorem isEnd_reverse [TopologicalSpace K] [ChartedSpace H' K] [MulAction (Fin 2 → ℤˣ) K]
    [IsManifold J ∞ K] [MeasurableSpace K] [BorelSpace K] {e : Fin 3 → (y : N) → TangentSpace J y}
    {he : IsLocalFrameOn J E' ∞ e univ} {he' : IsLocalFrameOn J E' ∞ (fun k y => -e k y) univ}
    {B : N → Matrix (Fin 4) (Fin 4) ℝ} {b : N → ℍ[ℝ]} {T : SliceTerm he pairTwist} {V : Set N}
    {F : Fin 3 → (y : K) → TangentSpace J y} {hF : IsLocalFrameOn J E' ∞ F univ}
    {hF' : IsLocalFrameOn J E' ∞ (fun k y => -F k y) univ} {A : K → Matrix (Fin 4) (Fin 4) ℝ}
    {c : K → ℍ[ℝ]} {S : SliceTerm hF pairTwist} {W : Set K} {i : N → K}
    (h : IsEnd B b T V A c S W i) : IsEnd (fun y => -B y) b (T.reverse he') V (fun y => -A y) c
      (S.reverse hF') W i :=
  ⟨h.isFrameEmbedding.neg, fun y => congrArg _ (h.turn_eq y), h.field_eq,
    fun D k y => h.toFun_eq (-D) k y, fun D d k y => h.deriv_eq (-D) (-d) k y, h.mem_iff⟩

variable [J.Boundaryless] [T2Space N] [CompactSpace N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {ε : Λ → ℤˣ}
  {he : ∀ l, IsLocalFrameOn J E' ∞ (fun k y => ((ε l : ℤ) : ℝ) • f k y) univ}
  {he' : ∀ l, IsLocalFrameOn J E' ∞ (fun k y => -(((ε l : ℤ) : ℝ) • f k y)) univ}
  {B : Λ → N → Matrix (Fin 4) (Fin 4) ℝ} {b : Λ → N → ℍ[ℝ]}
  {T : ∀ l, SliceTerm (he l) pairTwist} {V : Set N}

/-- The data on copies of the three-manifold. -/
private theorem exists_isEnd_mk {κ : Type} [Fintype κ] [MeasurableSpace (Sheets κ N)]
    [BorelSpace (Sheets κ N)] {hf : IsLocalFrameOn J E' ∞ f univ} (ht : IsTwist f pairTwist)
    {ht' : ∀ l, IsTwist (fun k y => ((ε l : ℤ) : ℝ) • f k y) pairTwist}
    (hT : ∀ l, (T l).IsLoopSum (ht' l) V) (u : κ → Λ) :
    ∃ S : SliceTerm (isLocalFrameOn_sheetsFrame (ε := fun k => ε (u k)) hf) pairTwist, ∀ k,
      IsEnd (B (u k)) (b (u k)) (T (u k)) V (fun y => B (u (Sheets.index y)) (Sheets.proj y))
        (fun y => b (u (Sheets.index y)) (Sheets.proj y)) S (Sheets.proj ⁻¹' V) (Sheets.mk k) := by
  obtain ⟨S, -, h1, h2⟩ := SliceTerm.exists_isLoopSum_union (K := fun _ => N)
    (fun k : κ => isFrameEmbedding_sheetsFrame (f := f) (ε := fun k => ε (u k)) k)
    ⟨fun p p' hp => hp, fun y => ⟨y, rfl⟩⟩ (fun k => hT (u k))
    (isLocalFrameOn_sheetsFrame (ε := fun k => ε (u k)) hf) (isTwist_sheetsFrame ht)
  exact ⟨S, fun k => ⟨isFrameEmbedding_sheetsFrame (f := f) (ε := fun k => ε (u k)) k, fun _ => rfl,
    fun _ => rfl, h1 k, h2 k, fun _ => Iff.rfl⟩⟩

variable [Nonempty N] {I I' : Type} {m n : I → Multiset (LabelledHalf ϑ N Λ J)}
  {m' n' : I' → Multiset (LabelledHalf ϑ N Λ J)}
  {K : I → I' → Type} [∀ i j, TopologicalSpace (K i j)] [∀ i j, ChartedSpace H' (K i j)]
  [∀ i j, MulAction (Fin 2 → ℤˣ) (K i j)] [∀ i j, IsManifold J ∞ (K i j)]
  [∀ i j, MeasurableSpace (K i j)] [∀ i j, BorelSpace (K i j)] [∀ i j, Nonempty (K i j)]
  {F : ∀ i j, Fin 3 → (y : K i j) → TangentSpace J y}
  {A : ∀ i j, K i j → Matrix (Fin 4) (Fin 4) ℝ} {c : ∀ i j, K i j → ℍ[ℝ]}
  {L : ∀ i j, SolvedHalf ϑ (F i j) (A i j) (c i j)}
  {R : ∀ i j, SolvedHalf ϑ (fun k y => -F i j k y) (fun y => -A i j y) (c i j)}
  {g : ∀ i j, Λ → N → K i j}

open LabelledHalf in
/-- **The exchange law** for the signs of closed nets.  A label `l` is inside if `side l < 0`, at
the cut if `side l = 0` and outside if `0 < side l`.  At the cut the inner net has the ends of left
halves, and the outer net has the ends of right halves. -/
theorem SolvedHalf.exchange {hf : IsLocalFrameOn J E' ∞ f univ} (ht : IsTwist f pairTwist)
    {ht' : ∀ l, IsTwist (fun k y => ((ε l : ℤ) : ℝ) • f k y) pairTwist}
    (hT : ∀ l, (T l).IsLoopSum (ht' l) V) (side : Λ → SignType)
    (hm : ∀ i, ∀ p ∈ m i, p.IsAt B b T V ∧ ∀ x, side (p.label x) ≤ 0)
    (hm' : ∀ j, ∀ p ∈ m' j, p.IsAt B b T V ∧ ∀ x, 0 < side (p.label x))
    (hn : ∀ i, ∀ q ∈ n i, q.IsAt (fun l y => -B l y) b (fun l => (T l).reverse (he' l)) V ∧
      ∀ x, side (q.label x) < 0)
    (hn' : ∀ j, ∀ q ∈ n' j, q.IsAt (fun l y => -B l y) b (fun l => (T l).reverse (he' l)) V ∧
      ∀ x, 0 ≤ side (q.label x))
    (h : ∀ i j, labels (m i + m' j) = labels (n i + n' j))
    (hL : ∀ i j, (L i j).IsNet (m i + m' j) (g i j))
    (hR : ∀ i j, (R i j).IsNet (n i + n' j) (g i j))
    (hL' : ∀ i j, ∃ (hF : IsLocalFrameOn J E' ∞ (F i j) univ) (S : SliceTerm hF pairTwist)
      (W : Set (K i j)), (L i j).IsRegular S W)
    (hR' : ∀ i j, ∃ (hF : IsLocalFrameOn J E' ∞ (fun k y => -F i j k y) univ)
      (S : SliceTerm hF pairTwist) (W : Set (K i j)), (R i j).IsRegular S W)
    (hLR : ∀ i j, (L i j).Glues (R i j)) {U : Ultrafilter ℝ} (hU : (U : Filter ℝ) ≤ atTop)
    {s : I → I' → ℤ} (hs : ∀ i j, HasSign U (L i j) (R i j) (s i j)) (i₁ i₂ : I) (j₁ j₂ : I') :
    s i₁ j₁ * s i₂ j₂ = s i₁ j₂ * s i₂ j₁ := by
  choose hFL S W hL' using hL'
  choose hFR S' W' hR' using hR'
  -- three copies of the labels
  let a : Fin 3 → I := ![i₁, i₂, i₁]
  let b' : Fin 3 → I' := ![j₁, j₂, j₁]
  let Q := Finset.univ.val.sigma fun r => labels (m (a r) + m' (b' r))
  have hP : ∀ i j, ∀ p ∈ m i + m' j, p.IsAt B b T V := fun i j p hp =>
    (Multiset.mem_add.1 hp).elim (fun h => (hm i p h).1) fun h => (hm' j p h).1
  have hP' : ∀ i j, ∀ q ∈ n i + n' j,
      q.IsAt (fun l y => -B l y) b (fun l => (T l).reverse (he' l)) V := fun i j q hq =>
    (Multiset.mem_add.1 hq).elim (fun h => (hn i q h).1) fun h => (hn' j q h).1
  have hQ : Q.Nodup := .sigma Finset.univ.nodup fun r =>
    (hL (a r) (b' r)).nodup_labels fun p hp => (hP _ _ p hp).bijective.1
  have hQ' : ∃ l, l ∈ Q := by
    obtain ⟨l, hl, -⟩ := (hL i₁ j₁).exists_mem_labels (fun p hp => (hP _ _ p hp).bijective.2)
      (Classical.arbitrary _)
    exact ⟨⟨0, l⟩, Multiset.mem_sigma.2 ⟨Finset.mem_univ (0 : Fin 3), hl⟩⟩
  have h01 : ∀ i j, (labels (m i + m' j)).filter (fun l => side l = 0) =
      (labels (m i)).filter fun l => side l = 0 := fun i j => by
    rw [labels_add, Multiset.filter_add, (Multiset.filter_eq_nil (s := labels (m' j))).2, add_zero]
    intro l hl
    obtain ⟨p, hp, x, rfl⟩ := mem_labels.1 hl
    exact ((hm' j p hp).2 x).ne'
  have h02 : ∀ i j, (labels (m i + m' j)).filter (fun l => side l = 0) =
      (labels (n' j)).filter fun l => side l = 0 := fun i j => by
    rw [h, labels_add, Multiset.filter_add, (Multiset.filter_eq_nil (s := labels (n i))).2,
      zero_add]
    intro l hl
    obtain ⟨p, hp, x, rfl⟩ := mem_labels.1 hl
    exact ((hn i p hp).2 x).ne
  have h0 : ∀ i j, (labels (m i + m' j)).filter (fun l => side l = 0) =
      (labels (m i₁ + m' j₁)).filter fun l => side l = 0 := fun i j =>
    (h01 i j).trans ((h01 i j₁).symm.trans ((h02 i j₁).trans (h02 i₁ j₁).symm))
  have hsum : ∀ v : Fin 3 → Multiset (LabelledHalf ϑ N (Σ _ : Fin 3, Λ) J),
      labels (∑ r, v r) = ∑ r, labels (v r) := fun v => by
    simp only [Fin.sum_univ_three, labels_add]
  have h1 : ∀ σ, labels (∑ r, (m (a r) + m' (b' r)).map (map (cut side σ r))) = Q := fun σ =>
    (hsum _).trans ((Finset.sum_congr rfl fun r _ => labels_map _ _).trans
      (sum_map_cut (fun r => h0 (a r) (b' r)) σ))
  have h2 : ∀ σ, labels (∑ r, (n (a r) + n' (b' r)).map (map (cut side σ r))) = Q := fun σ =>
    (hsum _).trans ((Finset.sum_congr rfl fun r _ => (labels_map _ _).trans
      (congrArg _ (h (a r) (b' r)).symm)).trans (sum_map_cut (fun r => h0 (a r) (b' r)) σ))
  -- the halves over the copies
  have : Finite {l // l ∈ Q} := Q.finite_toSet
  let _ := Fintype.ofFinite {l // l ∈ Q}
  have : Nonempty {l // l ∈ Q} := hQ'.elim fun l hl => ⟨⟨l, hl⟩⟩
  let _ : MeasurableSpace (Sheets {l // l ∈ Q} N) := borel _
  have _ : BorelSpace (Sheets {l // l ∈ Q} N) := ⟨rfl⟩
  obtain ⟨S₀, h3⟩ := exists_isEnd_mk (B := B) (b := b) (hf := hf) ht hT
    fun l : {l // l ∈ Q} => l.1.2
  have hi : ∀ l : {l // l ∈ Q}, invFun Subtype.val l.1 = l :=
    leftInverse_invFun Subtype.val_injective
  have hb : BijOn (fun q : (Σ _ : Fin 3, Λ) × N =>
      (Sheets.mk (invFun Subtype.val q.1) q.2 : Sheets {l // l ∈ Q} N)) {q | q.1 ∈ Q} univ := by
    refine ⟨fun _ _ => trivial, fun q hq q' hq' hqq => ?_, fun z _ => ⟨(_, Sheets.proj z),
      (Sheets.index z).2, ?_⟩⟩
    · have h4 : invFun Subtype.val q.1 = invFun Subtype.val q'.1 := congrArg Sheets.index hqq
      rw [hi ⟨_, hq⟩, hi ⟨_, hq'⟩] at h4
      exact Prod.ext (congrArg Subtype.val h4) (congrArg Sheets.proj hqq)
    · exact congrArg (fun l => Sheets.mk l (Sheets.proj z)) (hi (Sheets.index z))
  have h4 : ∀ σ, ∃ L₀ : SolvedHalf ϑ (sheetsFrame (fun l : {l // l ∈ Q} => ε l.1.2) f)
      (fun y => B (Sheets.index y).1.2 (Sheets.proj y))
      (fun y => b (Sheets.index y).1.2 (Sheets.proj y)),
      L₀.IsNet (∑ r, (m (a r) + m' (b' r)).map (map (cut side σ r)))
        (fun l => Sheets.mk (invFun Subtype.val l)) ∧ L₀.IsRegular S₀ (Sheets.proj ⁻¹' V) :=
    fun σ => by
      refine SolvedHalf.exists_isNet (he := fun l => he l.2) (B := fun l => B l.2)
        (b := fun l => b l.2) (T := fun l => T l.2) (V := V) (fun p hp => ?_) (fun l hl => ?_) ?_ ?_
      · obtain ⟨r, -, hr⟩ := Multiset.mem_sum.1 hp
        obtain ⟨p, hp', rfl⟩ := Multiset.mem_map.1 hr
        exact ⟨(hP _ _ p hp').bijective, (hP _ _ p hp').exists_isRegular⟩
      · rw [h1] at hl
        rw [hi ⟨l, hl⟩]
        exact h3 ⟨l, hl⟩
      · rwa [h1]
      · rwa [h1]
  have h5 : IsLocalFrameOn J E' ∞ (fun k y =>
      -sheetsFrame (fun l : {l // l ∈ Q} => ε l.1.2) f k y) univ :=
    isLocalFrameOn_neg_fun (isLocalFrameOn_sheetsFrame hf)
  have h6 : ∀ σ, ∃ R₀ : SolvedHalf ϑ
      (fun k y => -sheetsFrame (fun l : {l // l ∈ Q} => ε l.1.2) f k y)
      (fun y => -B (Sheets.index y).1.2 (Sheets.proj y))
      (fun y => b (Sheets.index y).1.2 (Sheets.proj y)),
      R₀.IsNet (∑ r, (n (a r) + n' (b' r)).map (map (cut side σ r)))
        (fun l => Sheets.mk (invFun Subtype.val l)) ∧
          R₀.IsRegular (S₀.reverse h5) (Sheets.proj ⁻¹' V) := fun σ => by
    refine SolvedHalf.exists_isNet (he := fun l => he' l.2) (B := fun l y => -B l.2 y)
      (b := fun l => b l.2) (T := fun l => (T l.2).reverse (he' l.2)) (V := V) (fun p hp => ?_)
      (fun l hl => ?_) ?_ ?_
    · obtain ⟨r, -, hr⟩ := Multiset.mem_sum.1 hp
      obtain ⟨p, hp', rfl⟩ := Multiset.mem_map.1 hr
      exact ⟨(hP' _ _ p hp').bijective, (hP' _ _ p hp').exists_isRegular⟩
    · rw [h2] at hl
      rw [hi ⟨l, hl⟩]
      exact isEnd_reverse (h3 ⟨l, hl⟩)
    · rwa [h2]
    · rwa [h2]
  choose L₀ hL₀ hL₀' using h4
  choose R₀ hR₀ hR₀' using h6
  have h7 : ∀ σ ρ, (L₀ σ).Glues (R₀ ρ) ∧
      HasSign U (L₀ σ) (R₀ ρ) (∏ r, s (a r) (b' ((σ.trans ρ.symm) r))) := fun σ ρ => by
    let z : Fin 3 → Λ → Σ _ : Fin 3, Λ := fun r l =>
      ⟨if side l = 0 then σ r else if side l < 0 then r else (σ.trans ρ.symm) r, l⟩
    have h8 := sum_map_eq_sum_map (m := fun r => m (a r)) (m' := fun r => m' (b' r))
      (σ.trans ρ.symm) (y := cut side σ) (z := z) (fun r p hp x => by
        rcases ((hm _ p hp).2 x).eq_or_lt with h4 | h4
        · simp only [cut, z, if_pos h4]
        · simp only [cut, z, if_neg h4.ne, if_pos h4]) fun r p hp x => by
          have h4 := (hm' _ p hp).2 x
          simp only [cut, z, if_neg h4.ne', if_neg h4.not_gt]
    have h9 := sum_map_eq_sum_map (m := fun r => n (a r)) (m' := fun r => n' (b' r))
      (σ.trans ρ.symm) (y := cut side ρ) (z := z) (fun r q hq x => by
        have h4 := (hn _ q hq).2 x
        simp only [cut, z, if_neg h4.ne, if_pos h4]) fun r q hq x => by
          rcases ((hn' _ q hq).2 x).eq_or_lt with h4 | h4
          · simp only [cut, z, if_pos h4.symm, Equiv.trans_apply, Equiv.apply_symm_apply]
          · simp only [cut, z, if_neg h4.ne', if_neg h4.not_gt]
    exact SolvedHalf.IsNet.hasSign (h8 ▸ hL₀ σ) (h9 ▸ hR₀ ρ) (fun r => hL _ _) (fun r => hR _ _)
      (fun r q hq => (hP' _ _ q hq).bijective.2) (fun r => Multiset.subset_of_le (h _ _).ge)
      (hL₀' σ) (hR₀' ρ) (fun r => hL' _ _) (fun r => hR' _ _) hU (fun r => hLR _ _) fun r => hs _ _
  obtain ⟨t, t', ht, ht', h8⟩ := SolvedHalf.exists_hasSign
    (L := fun x : Bool => L₀ (cond x (Equiv.swap 0 1) 1))
    (R := fun x : Bool => R₀ (cond x (Equiv.swap 1 2) 1)) hU (fun _ => hL₀' _) (fun _ => hR₀' _)
    fun _ _ => (h7 _ _).1
  have h9 := fun x y => (h8 x y).eq hU (h7 _ _).1 (h7 _ _).2
  have h10 : ∀ y, t' y ≠ 0 := fun y => by rcases ht' y with h | h <;> simp [h]
  have h11 : t false * t' false = s i₁ j₁ * s i₂ j₂ * s i₁ j₁ :=
    (h9 false false).trans (Fin.prod_univ_three _)
  have h12 : t true * t' false = s i₁ j₂ * s i₂ j₁ * s i₁ j₁ :=
    (h9 true false).trans (Fin.prod_univ_three _)
  have h13 : t false * t' true = s i₁ j₁ * s i₂ j₁ * s i₁ j₂ :=
    (h9 false true).trans (Fin.prod_univ_three _)
  have h14 : t true * t' true = s i₁ j₁ * s i₂ j₁ * s i₁ j₂ :=
    (h9 true true).trans (Fin.prod_univ_three _)
  rw [← mul_right_cancel₀ (h10 true) (h13.trans h14.symm), h11] at h12
  refine mul_right_cancel₀ (fun h => ?_) h12
  rw [h, mul_zero, mul_eq_zero] at h11
  exact h11.elim (fun h => by rcases ht false with h' | h' <;> simp [h'] at h) (h10 false)

end FurtherProofs.PropertyP
