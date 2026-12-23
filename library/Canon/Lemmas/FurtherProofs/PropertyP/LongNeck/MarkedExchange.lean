/-
The exchange law for nets with ends over several three-manifolds.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.LoopUnion
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.ReversedTerm
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.MarkedHalf
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.FramedUnion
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

* `FurtherProofs.PropertyP.MarkedHalf.exchange`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function Filter

noncomputable section

namespace FurtherProofs.PropertyP.MarkedHalf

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

variable {ϑ E' H' : Type} {N : Λ → Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}

/-- A half in a copy of the labels. -/
private abbrev tag (k : Λ → Fin 3) (p : MarkedHalf ϑ N J) :
    MarkedHalf ϑ (fun l : Σ _ : Fin 3, Λ => N l.2) J :=
  p.map fun l => ⟨k l, l⟩

private theorem labels_tag (k : Λ → Fin 3) (m : Multiset (MarkedHalf ϑ N J)) :
    labels (m.map (tag k)) = (labels m).map fun l => ⟨k l, l⟩ :=
  labels_map (N' := fun l : Σ _ : Fin 3, Λ => N l.2) (fun l => ⟨k l, l⟩) m

private theorem tag_congr {p : MarkedHalf ϑ N J} {k k' : Λ → Fin 3}
    (h : ∀ x, k (p.label x) = k' (p.label x)) : tag k p = tag k' p :=
  congrArg (fun u : p.ends → Fin 3 => ({ p with
    label := fun x => ⟨u x, p.label x⟩
    copy := p.copy } : MarkedHalf ϑ (fun l : Σ _ : Fin 3, Λ => N l.2) J)) (funext h)

/-- Three nets are divided into groups in another way. -/
private theorem sum_map_eq_sum_map {m m' : Fin 3 → Multiset (MarkedHalf ϑ N J)}
    (τ : Equiv.Perm (Fin 3)) {y z : Fin 3 → Λ → Fin 3}
    (h : ∀ r, ∀ p ∈ m r, ∀ x, y r (p.label x) = z r (p.label x))
    (h' : ∀ r, ∀ p ∈ m' (τ r), ∀ x, y (τ r) (p.label x) = z r (p.label x)) :
    ∑ r, (m r + m' r).map (tag (y r)) = ∑ r, (m r + m' (τ r)).map (tag (z r)) := by
  simp only [Multiset.map_add, Finset.sum_add_distrib]
  rw [← Equiv.sum_comp τ fun r => (m' r).map (tag (y r))]
  exact congrArg₂ _
    (Finset.sum_congr rfl fun r _ => Multiset.map_congr rfl fun p hp => tag_congr (h r p hp))
    (Finset.sum_congr rfl fun r _ => Multiset.map_congr rfl fun p hp => tag_congr (h' r p hp))

variable {K P : Type} [Fintype ϑ] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']

/-- Reversed ends. -/
private theorem isEnd_reverse [TopologicalSpace P] [ChartedSpace H' P] [MulAction (Fin 2 → ℤˣ) P]
    [IsManifold J ∞ P] [MeasurableSpace P] [BorelSpace P] [TopologicalSpace K] [ChartedSpace H' K]
    [MulAction (Fin 2 → ℤˣ) K] [IsManifold J ∞ K] [MeasurableSpace K] [BorelSpace K]
    {e : Fin 3 → (y : P) → TangentSpace J y} {he : IsLocalFrameOn J E' ∞ e univ}
    {he' : IsLocalFrameOn J E' ∞ (fun k y => -e k y) univ} {B : P → Matrix (Fin 4) (Fin 4) ℝ}
    {b : P → ℍ[ℝ]} {T : SliceTerm he pairTwist} {V : Set P}
    {F : Fin 3 → (y : K) → TangentSpace J y} {hF : IsLocalFrameOn J E' ∞ F univ}
    {hF' : IsLocalFrameOn J E' ∞ (fun k y => -F k y) univ} {A : K → Matrix (Fin 4) (Fin 4) ℝ}
    {c : K → ℍ[ℝ]} {S : SliceTerm hF pairTwist} {W : Set K} {i : P → K}
    (h : IsEnd B b T V A c S W i) : IsEnd (fun y => -B y) b (T.reverse he') V (fun y => -A y) c
      (S.reverse hF') W i :=
  ⟨h.isFrameEmbedding.neg, fun y => congrArg _ (h.turn_eq y), h.field_eq,
    fun D k y => h.toFun_eq (-D) k y, fun D d k y => h.deriv_eq (-D) (-d) k y, h.mem_iff⟩

variable [J.Boundaryless] [∀ l, TopologicalSpace (N l)] [∀ l, ChartedSpace H' (N l)]
  [∀ l, MulAction (Fin 2 → ℤˣ) (N l)] [∀ l, IsManifold J ∞ (N l)] [∀ l, MeasurableSpace (N l)]
  [∀ l, BorelSpace (N l)] [∀ l, T2Space (N l)] [∀ l, CompactSpace (N l)]
  {e : ∀ l, Fin 3 → (y : N l) → TangentSpace J y} {he : ∀ l, IsLocalFrameOn J E' ∞ (e l) univ}
  {he' : ∀ l, IsLocalFrameOn J E' ∞ (fun k y => -e l k y) univ}
  {B : ∀ l, N l → Matrix (Fin 4) (Fin 4) ℝ} {b : ∀ l, N l → ℍ[ℝ]}
  {T : ∀ l, SliceTerm (he l) pairTwist} {V : ∀ l, Set (N l)}
  {ht : ∀ l, IsTwist (e l) pairTwist}

/-- The data on a disjoint union of three-manifolds. -/
private theorem exists_isEnd [Finite Λ] [Nonempty Λ] (hT : ∀ l, (T l).IsLoopSum (ht l) (V l)) :
    ∃ (K : Type) (_ : TopologicalSpace K) (_ : ChartedSpace H' K) (_ : MulAction (Fin 2 → ℤˣ) K)
      (_ : IsManifold J ∞ K) (_ : MeasurableSpace K) (_ : BorelSpace K)
      (F : Fin 3 → (y : K) → TangentSpace J y) (hF : IsLocalFrameOn J E' ∞ F univ)
      (A : K → Matrix (Fin 4) (Fin 4) ℝ) (c : K → ℍ[ℝ]) (S : SliceTerm hF pairTwist) (W : Set K)
      (i : ∀ l, N l → K), (∀ l, IsEnd (B l) (b l) (T l) (V l) A c S W (i l)) ∧
        Bijective fun q : Σ l, N l => i q.1 q.2 := by
  have := Fintype.ofFinite Λ
  obtain ⟨K, _, _, _, _, _, _, F, i, hF, ht', hi, hb⟩ := exists_framed_union he ht
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  obtain ⟨S, -, h1, h2⟩ := SliceTerm.exists_isLoopSum_union hi hb hT hF ht'
  let E := Equiv.ofBijective _ hb
  have h3 : ∀ {X : Type} (w : ∀ l, N l → X) l y, w (E.symm (i l y)).1 (E.symm (i l y)).2 = w l y :=
    fun w l y => congrArg (fun q : Σ l, N l => w q.1 q.2) (E.symm_apply_apply ⟨l, y⟩)
  exact ⟨K, _, _, _, inferInstance, _, inferInstance, F, hF, fun z => B _ (E.symm z).2,
    fun z => b _ (E.symm z).2, S, ⋃ l, i l '' V l, i, fun l => ⟨hi l, h3 B l, h3 b l, h1 l, h2 l,
      fun y => mem_iUnion_image_iff hb.1⟩, hb⟩

variable [∀ l, Nonempty (N l)] {I I' : Type} {m n : I → Multiset (MarkedHalf ϑ N J)}
  {m' n' : I' → Multiset (MarkedHalf ϑ N J)} {K : I → I' → Type} [∀ i j, TopologicalSpace (K i j)]
  [∀ i j, ChartedSpace H' (K i j)] [∀ i j, MulAction (Fin 2 → ℤˣ) (K i j)]
  [∀ i j, IsManifold J ∞ (K i j)] [∀ i j, MeasurableSpace (K i j)] [∀ i j, BorelSpace (K i j)]
  [∀ i j, Nonempty (K i j)] {F : ∀ i j, Fin 3 → (y : K i j) → TangentSpace J y}
  {A : ∀ i j, K i j → Matrix (Fin 4) (Fin 4) ℝ} {c : ∀ i j, K i j → ℍ[ℝ]}
  {L : ∀ i j, SolvedHalf ϑ (F i j) (A i j) (c i j)}
  {R : ∀ i j, SolvedHalf ϑ (fun k y => -F i j k y) (fun y => -A i j y) (c i j)}
  {g : ∀ i j l, N l → K i j}

/-- **The exchange law** for the signs of closed nets.  A label `l` is inside if `side l < 0`, at
the cut if `side l = 0` and outside if `0 < side l`.  At the cut the inner net has the ends of left
halves, and the outer net has the ends of right halves. -/
theorem exchange (hT : ∀ l, (T l).IsLoopSum (ht l) (V l)) (side : Λ → SignType)
    (hm : ∀ i, ∀ p ∈ m i, p.IsAt B b T V ∧ ∀ x, side (p.label x) ≤ 0)
    (hm' : ∀ j, ∀ p ∈ m' j, p.IsAt B b T V ∧ ∀ x, 0 < side (p.label x))
    (hn : ∀ i, ∀ q ∈ n i, q.IsAt (fun l y => -B l y) b (fun l => (T l).reverse (he' l)) V ∧
      ∀ x, side (q.label x) < 0)
    (hn' : ∀ j, ∀ q ∈ n' j, q.IsAt (fun l y => -B l y) b (fun l => (T l).reverse (he' l)) V ∧
      ∀ x, 0 ≤ side (q.label x))
    (h : ∀ i j, labels (m i + m' j) = labels (n i + n' j))
    (hL : ∀ i j, IsNet (m i + m' j) (L i j) (g i j))
    (hR : ∀ i j, IsNet (n i + n' j) (R i j) (g i j))
    (hL' : ∀ i j, ∃ (hF : IsLocalFrameOn J E' ∞ (F i j) univ) (S : SliceTerm hF pairTwist)
      (W : Set (K i j)), (L i j).IsRegular S W)
    (hR' : ∀ i j, ∃ (hF : IsLocalFrameOn J E' ∞ (fun k y => -F i j k y) univ)
      (S : SliceTerm hF pairTwist) (W : Set (K i j)), (R i j).IsRegular S W)
    (hLR : ∀ i j, (L i j).Glues (R i j)) {U : Ultrafilter ℝ} (hU : (U : Filter ℝ) ≤ atTop)
    {s : I → I' → ℤ} (hs : ∀ i j, SolvedHalf.HasSign U (L i j) (R i j) (s i j)) (i₁ i₂ : I)
    (j₁ j₂ : I') : s i₁ j₁ * s i₂ j₂ = s i₁ j₂ * s i₂ j₁ := by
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
  have hsum : ∀ v : Fin 3 → Multiset (MarkedHalf ϑ (fun l : Σ _ : Fin 3, Λ => N l.2) J),
      labels (∑ r, v r) = ∑ r, labels (v r) := fun v => by
    simp only [Fin.sum_univ_three, labels_add]
  let k : Equiv.Perm (Fin 3) → Fin 3 → Λ → Fin 3 := fun σ r l => (cut side σ r l).1
  have h1 : ∀ σ, labels (∑ r, (m (a r) + m' (b' r)).map (tag (k σ r))) = Q := fun σ =>
    (hsum _).trans ((Finset.sum_congr rfl fun r _ => labels_tag _ _).trans
      (sum_map_cut (fun r => h0 (a r) (b' r)) σ))
  have h2 : ∀ σ, labels (∑ r, (n (a r) + n' (b' r)).map (tag (k σ r))) = Q := fun σ =>
    (hsum _).trans ((Finset.sum_congr rfl fun r _ => (labels_tag _ _).trans
      (congrArg _ (h (a r) (b' r)).symm)).trans (sum_map_cut (fun r => h0 (a r) (b' r)) σ))
  -- the halves over the copies
  have : Finite {l // l ∈ Q} := Q.finite_toSet
  have : Nonempty {l // l ∈ Q} := hQ'.elim fun l hl => ⟨⟨l, hl⟩⟩
  obtain ⟨K₀, _, _, _, _, _, _, F₀, hF₀, A₀, c₀, S₀, W₀, i₀, h3, hb⟩ :=
    exists_isEnd (N := fun l : {l // l ∈ Q} => N l.1.2) (B := fun l => B l.1.2)
      (b := fun l => b l.1.2) fun l => hT l.1.2
  have : Nonempty K₀ := ⟨i₀ (Classical.arbitrary _) (Classical.arbitrary _)⟩
  classical
  let i : ∀ l : Σ _ : Fin 3, Λ, N l.2 → K₀ := fun l y =>
    if hl : l ∈ Q then i₀ ⟨l, hl⟩ y else Classical.arbitrary _
  have hi : ∀ l (hl : l ∈ Q), i l = i₀ ⟨l, hl⟩ := fun l hl => funext fun y => dif_pos hl
  have hb' : BijOn (fun q : Σ l : Σ _ : Fin 3, Λ, N l.2 => i q.1 q.2) {q | q.1 ∈ Q} univ := by
    refine ⟨fun _ _ => trivial, ?_, fun z _ => ?_⟩
    · rintro ⟨l, y⟩ hl ⟨l', y'⟩ hl' hll
      dsimp only at hll
      rw [hi l hl, hi l' hl'] at hll
      obtain ⟨h4, h5⟩ :=
        Sigma.mk.inj_iff.1 (hb.1 (a₁ := ⟨⟨l, hl⟩, y⟩) (a₂ := ⟨⟨l', hl'⟩, y'⟩) hll)
      cases h4
      rw [eq_of_heq h5]
    · obtain ⟨⟨⟨l, hl⟩, y⟩, rfl⟩ := hb.2 z
      exact ⟨⟨l, y⟩, hl, congrFun (hi l hl) y⟩
  have h4 : ∀ σ, ∃ L₀ : SolvedHalf ϑ F₀ A₀ c₀,
      IsNet (∑ r, (m (a r) + m' (b' r)).map (tag (k σ r))) L₀ i ∧ L₀.IsRegular S₀ W₀ :=
    fun σ => by
      refine exists_isNet (Λ := Σ _ : Fin 3, Λ) (N := fun l => N l.2) (he := fun l => he l.2)
        (B := fun l => B l.2) (b := fun l => b l.2) (T := fun l => T l.2) (V := fun l => V l.2)
        (fun p hp => ?_) (fun l hl => ?_) ?_ ?_
      · obtain ⟨r, -, hr⟩ := Multiset.mem_sum.1 hp
        obtain ⟨p, hp', rfl⟩ := Multiset.mem_map.1 hr
        exact ⟨(hP _ _ p hp').bijective, (hP _ _ p hp').exists_isRegular⟩
      · rw [h1] at hl
        rw [hi l hl]
        exact h3 ⟨l, hl⟩
      · rwa [h1]
      · rwa [h1]
  have h5 : IsLocalFrameOn J E' ∞ (fun k y => -F₀ k y) univ := isLocalFrameOn_neg_fun hF₀
  have h6 : ∀ σ, ∃ R₀ : SolvedHalf ϑ (fun k y => -F₀ k y) (fun y => -A₀ y) c₀,
      IsNet (∑ r, (n (a r) + n' (b' r)).map (tag (k σ r))) R₀ i ∧
        R₀.IsRegular (S₀.reverse h5) W₀ := fun σ => by
    refine exists_isNet (Λ := Σ _ : Fin 3, Λ) (N := fun l => N l.2) (he := fun l => he' l.2)
      (B := fun l y => -B l.2 y) (b := fun l => b l.2) (T := fun l => (T l.2).reverse (he' l.2))
      (V := fun l => V l.2) (fun p hp => ?_) (fun l hl => ?_) ?_ ?_
    · obtain ⟨r, -, hr⟩ := Multiset.mem_sum.1 hp
      obtain ⟨p, hp', rfl⟩ := Multiset.mem_map.1 hr
      exact ⟨(hP' _ _ p hp').bijective, (hP' _ _ p hp').exists_isRegular⟩
    · rw [h2] at hl
      rw [hi l hl]
      exact isEnd_reverse (h3 ⟨l, hl⟩)
    · rwa [h2]
    · rwa [h2]
  choose L₀ hL₀ hL₀' using h4
  choose R₀ hR₀ hR₀' using h6
  have h7 : ∀ σ ρ : Equiv.Perm (Fin 3), (L₀ σ).Glues (R₀ ρ) ∧
      SolvedHalf.HasSign U (L₀ σ) (R₀ ρ) (∏ r, s (a r) (b' ((σ.trans ρ.symm) r))) := fun σ ρ => by
    let z : Fin 3 → Λ → Fin 3 := fun r l =>
      if side l = 0 then σ r else if side l < 0 then r else (σ.trans ρ.symm) r
    have h8 := sum_map_eq_sum_map (m := fun r => m (a r)) (m' := fun r => m' (b' r))
      (σ.trans ρ.symm) (y := k σ) (z := z) (fun r p hp x => by
        rcases ((hm _ p hp).2 x).eq_or_lt with h4 | h4
        · simp only [k, cut, z, if_pos h4]
        · simp only [k, cut, z, if_neg h4.ne, if_pos h4]) fun r p hp x => by
          have h4 := (hm' _ p hp).2 x
          simp only [k, cut, z, if_neg h4.ne', if_neg h4.not_gt]
    have h9 := sum_map_eq_sum_map (m := fun r => n (a r)) (m' := fun r => n' (b' r))
      (σ.trans ρ.symm) (y := k ρ) (z := z) (fun r q hq x => by
        have h4 := (hn _ q hq).2 x
        simp only [k, cut, z, if_neg h4.ne, if_pos h4]) fun r q hq x => by
          rcases ((hn' _ q hq).2 x).eq_or_lt with h4 | h4
          · simp only [k, cut, z, if_pos h4.symm, Equiv.trans_apply, Equiv.apply_symm_apply]
          · simp only [k, cut, z, if_neg h4.ne', if_neg h4.not_gt]
    exact IsNet.hasSign (Λ := Σ _ : Fin 3, Λ) (N := fun l => N l.2) (z := fun r l => ⟨z r l, l⟩)
      (h8 ▸ hL₀ σ) (h9 ▸ hR₀ ρ) (fun r => hL _ _) (fun r => hR _ _)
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

end FurtherProofs.PropertyP.MarkedHalf
