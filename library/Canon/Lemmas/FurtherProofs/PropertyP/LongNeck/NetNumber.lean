/-
The number of solutions on unions of halves of several parts.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ChainNumber
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ConnectedHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LaterNumber
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LengthChange
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SolvedSum
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumComponents
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumFamily
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.UnionPlaces

/-!
# The number of solutions on a net

Let both halves of a twisted space be disjoint unions of halves in general position.  The number of
solutions on the space is the sum of signs over all families of solutions on the parts which have
the same limits on the necks.  It does not depend on the length of the necks.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.number_eq`: the length of the neck.
* `FurtherProofs.PropertyP.TwistedHalf.IsSolutionFamily.exists_forall_number_eq`: two halves.
* `FurtherProofs.PropertyP.TwistedHalf.IsSum.exists_forall_number_eq`: nets of halves.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold Filter Function

noncomputable section

namespace FurtherProofs.PropertyP

/-- Places on the parts of a disjoint union, as one list of places on the union. -/
theorem Place.exists_forall₂_of_sigma {G : Type} [Group G] {q : G → ℍ[ℝ]} {α : Type*} [Fintype α]
    {M : α → Piece G q} {X Y : Piece G q} {j : ∀ a, M a → X} {k : X → Y}
    {l : ∀ a, List (Place (M a))} {l' : List (Place X)}
    {i : (Σ a, Fin (l a).length) ≃ Fin l'.length}
    (hl : ∀ a n, ((l a).get n).IsImage (j a) (l'.get (i ⟨a, n⟩))) {n : α → List (Place Y)}
    (hn : ∀ a, List.Forall₂ (Place.IsImage fun x => k (j a x)) (l a) (n a)) :
    ∃ n' : List (Place Y), List.Forall₂ (Place.IsImage k) l' n' ∧
      (n' : Multiset (Place Y)) = ∑ a, (n a : Multiset (Place Y)) := by
  let F : (Σ a, Fin (l a).length) → Place Y := fun p => (n p.1).get (p.2.cast (hn p.1).length_eq)
  refine ⟨List.ofFn fun r => F (i.symm r), List.forall₂_iff_get.2 ⟨List.length_ofFn.symm,
    fun r hr hr' => ?_⟩, ?_⟩
  · obtain ⟨⟨a, p⟩, hp⟩ := i.surjective ⟨r, hr⟩
    have h1 := hl a p
    rw [hp] at h1
    have h2 : (List.ofFn fun r => F (i.symm r)).get ⟨r, hr'⟩ = F ⟨a, p⟩ := by
      rw [List.get_ofFn]
      exact congrArg F (i.symm_apply_eq.2 hp.symm)
    have h3 : ((l a).get p).IsImage (fun x => k (j a x)) (F ⟨a, p⟩) :=
      (List.forall₂_iff_get.1 (hn a)).2 p p.2 _
    rw [h2]
    refine ⟨?_, fun x hx => ?_⟩
    · rw [h3.region_eq, h1.region_eq, image_image]
    · obtain ⟨y, hy, rfl⟩ := h1.region_eq.subset hx
      rw [h3.apply_eq y hy, h1.apply_eq y hy]
  · have h1 : ∀ {m : ℕ} (g : Fin m → Place Y),
        (List.ofFn g : Multiset (Place Y)) = ∑ r, ({g r} : Multiset (Place Y)) := fun g => by
      rw [← Fin.univ_val_map, ← Multiset.sum_map_singleton (Multiset.map g _), Multiset.map_map]
      rfl
    rw [h1, Equiv.sum_comp i.symm fun p => ({F p} : Multiset (Place Y)), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2 := h1 fun p => F ⟨a, p⟩
    rw [← h2]
    refine congrArg _ (List.ext_get (by rw [List.length_ofFn, (hn a).length_eq]) fun r hr hr' => ?_)
    rw [List.get_ofFn]
    rfl

namespace TwistedHalf

section Length

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {L : TwistedHalf f A c} {R : TwistedHalf f' A' c} {X X' : TwistedSpace}
  {i : OpenPartialHomeomorph L.toPiece X} {k : OpenPartialHomeomorph R.toPiece X} {T : ℝ}
  {i' : OpenPartialHomeomorph L.toPiece X'} {k' : OpenPartialHomeomorph R.toPiece X'} {T' : ℝ}

/-- All unions of two halves are connected if one is. -/
theorem IsUnion.isConnected_of_isUnion (h : L.IsUnion R X i k T) (hX : X.IsConnected)
    (h' : L.IsUnion R X' i' k' T') : X'.IsConnected :=
  have ⟨_, hφ, hφs, _⟩ := h.exists_isPart h' zero_lt_one
  (hφ.isConnected_iff hφs).1 hX

/-- **The number of solutions on a union** does not depend on the length of the neck, for insertions
in front of the neck. -/
theorem IsUnion.number_eq (h : L.IsUnion R X i k T) (h' : L.IsUnion R X' i' k' T')
    (hX : X.IsConnected) {l : List (Place L.toPiece)} {m : List (Place R.toPiece)} {l₁ m₁ l₂ m₂}
    (hl : ∀ p ∈ l, p.zeros ⊆ {x | L.neckTime x < 1})
    (hm : ∀ p ∈ m, p.zeros ⊆ {x | R.neckTime x < 1})
    (hl₁ : List.Forall₂ (Place.IsImage i) l l₁) (hm₁ : List.Forall₂ (Place.IsImage k) m m₁)
    (hl₂ : List.Forall₂ (Place.IsImage i') l l₂) (hm₂ : List.Forall₂ (Place.IsImage k') m m₂)
    (hs : IsSeparated (l₁ ++ m₁)) : number X' (l₂ ++ m₂) = number X (l₁ ++ m₁) := by
  have hev {Y : Piece (Fin 2 → ℤˣ) pairTwist} {s : Y → ℝ} (hs : Continuous s) {l : List (Place Y)}
      (hl : ∀ p ∈ l, p.zeros ⊆ {x | s x < 1}) :
      ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ p ∈ l, ∀ x ∈ p.zeros, s x < r := by
    refine (eventually_all_finite (List.finite_toSet l)).2 fun p hp => ?_
    obtain ⟨a, ha, ha'⟩ := p.isCompact.exists_forall_le' (a := -1) hs.neg.continuousOn
      fun x hx => neg_lt_neg (hl p hp hx)
    filter_upwards [Ioo_mem_nhdsLT (neg_lt.1 ha)] with r hr x hx
    exact (le_neg.1 (ha' x hx)).trans_lt hr.1
  obtain ⟨r, hl, hm, hr⟩ := ((hev L.isNeckTimeFunction.contMDiff.continuous hl).and
    ((hev R.isNeckTimeFunction.contMDiff.continuous hm).and self_mem_nhdsWithin)).exists
  obtain ⟨φ, hφ, hφs, hn, hi, hk⟩ := h.exists_number_eq h' hr
  obtain ⟨σ, hσ⟩ := h'.exists_isLongNeck
  have hT := h'.one_le
  have hr : r < 1 := hr
  have h1 := Place.forall₂_isMove_map (X := X.toPiece) (X' := X'.toPiece) hφ
    (isOpen_lt L.isNeckTimeFunction.contMDiff.continuous continuous_const)
    (fun x (hx : L.neckTime x < r) => hσ.left.source_eq.superset (show _ < 2 * T' by linarith))
    (fun g x hx => ⟨(L.isNeckTimeFunction.smul g x).trans_lt hx, hσ.left.map_smul g x
      (by linarith [show L.neckTime x < r from hx])⟩) hi hl hl₁ hl₂
  have h2 := Place.forall₂_isMove_map (X := X.toPiece) (X' := X'.toPiece) hφ
    (isOpen_lt R.isNeckTimeFunction.contMDiff.continuous continuous_const)
    (fun x (hx : R.neckTime x < r) => hσ.right.source_eq.superset (show _ < 2 * T' by linarith))
    (fun g x hx => ⟨(R.isNeckTimeFunction.smul g x).trans_lt hx, hσ.right.map_smul g x
      (by linarith [show R.neckTime x < r from hx])⟩) hk hm hm₁ hm₂
  have h3 : List.Forall₂ (Place.IsImage φ) (l₁ ++ m₁) ((l₁ ++ m₁).map (Place.map hφ)) :=
    List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun p _ => Place.isImage_map hφ p)
  rw [← hn hX _ _ hs h3]
  refine (isInvariant_number.append_congr (m := []) ((hφ.isConnected_iff hφs).1 hX) ?_
    ((IsSeparated.of_isImage hφ h3).1 hs)).2.symm
  rw [List.map_append]
  exact List.rel_append h1 h2

end Length

section Later

variable {E' H' N : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace J y}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]} {ϑ : Type}
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless]
  [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [Nonempty N]
  [Fintype ϑ] {hf : IsLocalFrameOn J E' ∞ f univ}
  {hf' : IsLocalFrameOn J E' ∞ (fun i y => -f i y) univ}
  {L : TwistedHalf f A c} {R : TwistedHalf (fun i y => -f i y) (fun y => -A y) c}
  [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] [MeasurableSpace R.toPiece]
  [BorelSpace R.toPiece] {κ : Type} {x : κ → Fin 3 → N → ℍ[ℝ]} {m : κ → ℝ} {V : Set N}
  {S : SliceTerm hf pairTwist} {P₁ : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {P₂ : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist}
  {l : List (Place L.toPiece)} {l' : List (Place R.toPiece)}
  {C₁ : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) ϑ ℂ}
  {C₂ : Insertions R.toPiece.frame (Fin 2 → ℤˣ) (Fin l'.length) ϑ ℂ} {a₁ a₂ : ℝ}
  {Z Z' : Type} [Fintype Z] [Fintype Z'] {k : Z → κ} {k' : Z' → κ}
  {z : Z → (Fin 4 → L.toPiece → ℍ[ℝ]) × (Fin l.length → L.toPiece)}
  {z' : Z' → (Fin 4 → R.toPiece → ℍ[ℝ]) × (Fin l'.length → R.toPiece)}
  {ξ : Z → Fin 4 → L.toPiece → ℍ[ℝ]} {ξ' : Z' → Fin 4 → R.toPiece → ℍ[ℝ]} {w : Z → N → ℍ[ℝ]}
  {w' : Z' → N → ℍ[ℝ]} {X : TwistedSpace} {i : OpenPartialHomeomorph L.toPiece X}
  {k₀ : OpenPartialHomeomorph R.toPiece X} {T : ℝ}

open scoped Classical in
/-- **The number of solutions on all unions** of two halves is the sum of the signs of the pairs of
solutions with trivial torus ends, if the halves with a later start of the neck are in general
position. -/
theorem IsSolutionFamily.exists_forall_number_eq [Fintype κ] {b b' : ℝ≥0}
    (hL : (L.later b).IsSolutionFamily S V x m a₁ P₁ C₁ k z ξ w)
    (hR : (R.later b').IsSolutionFamily (S.reverse hf') V (fun k => -x k) (fun k => -m k) a₂ P₂ C₂
      k' z' ξ' w') (hS : S.IsNeckSystem V x m) (ht : IsTwist f pairTwist)
    (h : L.IsUnion R X i k₀ T) (hX : X.IsConnected)
    (hi : (L.later b).HasUnionIndex (R.later b') a₁ a₂)
    (hl : ∀ p ∈ l, p.region ⊆ {x | L.neckTime x < 1})
    (hl' : ∀ p ∈ l', p.region ⊆ {x | R.neckTime x < 1}) {U : Ultrafilter ℝ}
    (hU : (U : Filter ℝ) ≤ atTop) :
    ∃ (σ : Z → Z' → ℤ) (d : ℕ), (∀ s s', k s = k' s' → (σ s s' = 1 ∨ σ s s' = -1) ∧
        ((L.later b).solved P₁ C₁ (z s) (ξ s) (w s)).Glues
          ((R.later b').solved P₂ C₂ (z' s') (ξ' s') (w' s')) ∧
        SolvedHalf.HasSign U ((L.later b).solved P₁ C₁ (z s) (ξ s) (w s))
          ((R.later b').solved P₂ C₂ (z' s') (ξ' s') (w' s')) (σ s s')) ∧
      (∀ s s', k s ≠ k' s' → σ s s' = 0) ∧
      d * Nat.card (signFunctions L.toPiece) * Nat.card (signFunctions R.toPiece) =
        2 * Nat.card (signFunctions N) ∧
      ∀ (X : TwistedSpace) (i : OpenPartialHomeomorph L.toPiece X)
        (k₀ : OpenPartialHomeomorph R.toPiece X) (T : ℝ), L.IsUnion R X i k₀ T →
        ∀ n n' : List (Place X.toPiece), List.Forall₂ (Place.IsImage i) l n →
          List.Forall₂ (Place.IsImage k₀) l' n' → IsSeparated (n ++ n') → number X (n ++ n') =
            d * ∑ s with HasTrivialEnds L.toPiece.frame pairTwist L.time (z s).1,
              ∑ s' with HasTrivialEnds R.toPiece.frame pairTwist R.time (z' s').1, σ s s' := by
  have h2 : ∀ T' : ℝ, 1 ≤ T' → ∃ X' i' k', L.IsUnion R X' i' k' (T' + 2 + (b + b') / 2) :=
    fun T' hT' => L.exists_isUnion R (by linarith [b.2, b'.2])
  obtain ⟨X₁, i₁, k₁, h₁⟩ := h2 1 le_rfl
  obtain ⟨i₂, k₂, h₂, -, -⟩ := h₁.exists_later (b := b) (b' := b') le_rfl (by ring)
  obtain ⟨σ, d, h3, h4, hd, h5⟩ := hL.exists_eventually_number_eq hR hS ht h₂
    (h.isConnected_of_isUnion hX h₁)
    (fun U hU => exists_one_lt_endTime_later (fun y => h.exists_neck_mem hX y) b hU)
    (fun U hU => exists_one_lt_endTime_later (fun y => h.symm.exists_neck_mem hX y) b' hU) hi hU
  refine ⟨σ, d, h3, h4, hd, fun X i k₀ T h' n n' hn hn' hnn => ?_⟩
  obtain ⟨T', h6, hT'⟩ := (h5.and (hU (eventually_ge_atTop 1))).exists
  obtain ⟨X₃, i₃, k₃, h₃⟩ := h2 T' hT'
  obtain ⟨i₄, k₄, h₄, hi₄, hk₄⟩ := h₃.exists_later (b := b) (b' := b') hT' (by ring)
  obtain ⟨n₃, n₃', hn₃, hn₃'⟩ := h₃.exists_places hl hl'
  have hz : ∀ p ∈ l, p.zeros ⊆ {x | L.neckTime x < 1} := fun p hp x hx => hl p hp hx.1
  have hz' : ∀ p ∈ l', p.zeros ⊆ {x | R.neckTime x < 1} := fun p hp x hx => hl' p hp hx.1
  have h7 := (h₃.isSeparated_append_iff hz hz' hn₃ hn₃').2
    ((h'.isSeparated_append_iff hz hz' hn hn').1 hnn)
  rw [← h'.number_eq h₃ (h.isConnected_of_isUnion hX h') hz hz' hn hn' hn₃ hn₃' hnn]
  refine h6 X₃ i₄ k₄ h₄ (h.isConnected_of_isUnion hX h₃) n₃ n₃' ?_ ?_ h7
  · rwa [show (i₄ : L.toPiece → X₃) = i₃ from funext hi₄.2]
  · rwa [show (k₄ : R.toPiece → X₃) = k₃ from funext hk₄.2]

end Later

section Net

variable {E' H' N : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace J y}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]} {ϑ : Type} [Fintype ϑ]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless]
  [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [Nonempty N]
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {K : α → Type} [∀ a, TopologicalSpace (K a)] [∀ a, ChartedSpace H' (K a)]
  [∀ a, MulAction (Fin 2 → ℤˣ) (K a)] [∀ a, IsManifold J ∞ (K a)] [∀ a, MeasurableSpace (K a)]
  [∀ a, BorelSpace (K a)] [∀ a, Nonempty (K a)] {e : ∀ a, Fin 3 → (y : K a) → TangentSpace J y}
  {B : ∀ a, K a → Matrix (Fin 4) (Fin 4) ℝ} {b : ∀ a, K a → ℍ[ℝ]}
  {K' : β → Type} [∀ a, TopologicalSpace (K' a)] [∀ a, ChartedSpace H' (K' a)]
  [∀ a, MulAction (Fin 2 → ℤˣ) (K' a)] [∀ a, IsManifold J ∞ (K' a)] [∀ a, MeasurableSpace (K' a)]
  [∀ a, BorelSpace (K' a)] [∀ a, Nonempty (K' a)] {e' : ∀ a, Fin 3 → (y : K' a) → TangentSpace J y}
  {B' : ∀ a, K' a → Matrix (Fin 4) (Fin 4) ℝ} {b' : ∀ a, K' a → ℍ[ℝ]}
  {L : TwistedHalf f A c} {M : ∀ a, TwistedHalf (e a) (B a) (b a)} {φ : ∀ a, K a → N}
  {j : ∀ a, (M a).toPiece → L.toPiece}
  {R : TwistedHalf (fun i y => -f i y) (fun y => -A y) c}
  {M' : ∀ a, TwistedHalf (e' a) (B' a) (b' a)} {φ' : ∀ a, K' a → N}
  {j' : ∀ a, (M' a).toPiece → R.toPiece}
  [∀ a, MeasurableSpace (M a).toPiece] [∀ a, BorelSpace (M a).toPiece]
  [∀ a, MeasurableSpace (M' a).toPiece] [∀ a, BorelSpace (M' a).toPiece]
  {hf : IsLocalFrameOn J E' ∞ f univ} {hf' : IsLocalFrameOn J E' ∞ (fun i y => -f i y) univ}
  {he : ∀ a, IsLocalFrameOn J E' ∞ (e a) univ} {he' : ∀ a, IsLocalFrameOn J E' ∞ (e' a) univ}
  {S : SliceTerm hf pairTwist} {S₁ : ∀ a, SliceTerm (he a) pairTwist}
  {S₂ : ∀ a, SliceTerm (he' a) pairTwist}
  {Q : ∀ a, Perturbation (I := 𝓡 4) (M a).toPiece.frame pairTwist}
  {Q' : ∀ a, Perturbation (I := 𝓡 4) (M' a).toPiece.frame pairTwist}
  {κ : α → Type} [∀ a, Fintype (κ a)] {κ' : β → Type}
  {x : ∀ a, κ a → Fin 3 → K a → ℍ[ℝ]} {x' : ∀ a, κ' a → Fin 3 → K' a → ℍ[ℝ]}
  {X₀ : (∀ a, κ a) → Fin 3 → N → ℍ[ℝ]} {m : ∀ a, κ a → ℝ} {m' : ∀ a, κ' a → ℝ}
  {u : α → ℝ} {u' : β → ℝ} {V : ∀ a, Set (K a)} {V' : ∀ a, Set (K' a)}
  {l : ∀ a, List (Place (M a).toPiece)} {l' : ∀ a, List (Place (M' a).toPiece)}
  {C : ∀ a, Insertions (M a).toPiece.frame (Fin 2 → ℤˣ) (Fin (l a).length) ϑ ℂ}
  {C' : ∀ a, Insertions (M' a).toPiece.frame (Fin 2 → ℤˣ) (Fin (l' a).length) ϑ ℂ}
  {Z : α → Type} [∀ a, Fintype (Z a)] {Z' : β → Type} [∀ a, Fintype (Z' a)]
  {k : ∀ a, Z a → κ a} {k' : ∀ a, Z' a → κ' a}
  {z : ∀ a, Z a → (Fin 4 → (M a).toPiece → ℍ[ℝ]) × (Fin (l a).length → (M a).toPiece)}
  {z' : ∀ a, Z' a → (Fin 4 → (M' a).toPiece → ℍ[ℝ]) × (Fin (l' a).length → (M' a).toPiece)}
  {ξ : ∀ a, Z a → Fin 4 → (M a).toPiece → ℍ[ℝ]} {ξ' : ∀ a, Z' a → Fin 4 → (M' a).toPiece → ℍ[ℝ]}
  {w : ∀ a, Z a → K a → ℍ[ℝ]} {w' : ∀ a, Z' a → K' a → ℍ[ℝ]}
  {X : TwistedSpace} {i : OpenPartialHomeomorph L.toPiece X}
  {k₀ : OpenPartialHomeomorph R.toPiece X} {T : ℝ} {r r' : ℝ≥0}

open scoped Classical in
/-- **The number of solutions on a net** of halves.  The parts `M a` and `M' a` of both halves are
in general position, with a later start of the necks, and `z a` and `z' a` are their solutions.  The
limits of the former correspond to those of the latter by `σ`.  The sign of a family is that of the
solution on the union which is glued from them. -/
theorem IsSum.exists_forall_number_eq (hL : L.IsSum M φ j) (hR : R.IsSum M' φ' j')
    (hQ : ∀ a, ((M a).later r).IsSolutionFamily (S₁ a) (V a) (x a) (m a) (u a) (Q a) (C a) (k a)
      (z a) (ξ a) (w a))
    (hQ' : ∀ a, ((M' a).later r').IsSolutionFamily (S₂ a) (V' a) (x' a) (m' a) (u' a) (Q' a) (C' a)
      (k' a) (z' a) (ξ' a) (w' a))
    (hS₁ : ∀ a D i y, S.toFun D i (φ a y) = (S₁ a).toFun (fun i y => D i (φ a y)) i y)
    (hS₁' : ∀ a D d i y, S.deriv D d i (φ a y) =
      (S₁ a).deriv (fun i y => D i (φ a y)) (fun i y => d i (φ a y)) i y)
    (hS₂ : ∀ a D i y, (S.reverse hf').toFun D i (φ' a y) =
      (S₂ a).toFun (fun i y => D i (φ' a y)) i y)
    (hS₂' : ∀ a D d i y, (S.reverse hf').deriv D d i (φ' a y) =
      (S₂ a).deriv (fun i y => D i (φ' a y)) (fun i y => d i (φ' a y)) i y)
    (σ : (∀ a, κ a) ≃ ∀ a, κ' a) (hx : ∀ k a i y, X₀ k i (φ a y) = x a (k a) i y)
    (hx' : ∀ k a i y, -X₀ k i (φ' a y) = x' a (σ k a) i y)
    (hm : ∀ k, ∑ a, m' a (σ k a) = -∑ a, m a (k a))
    (hV : ⋃ a, φ' a '' V' a = ⋃ a, φ a '' V a)
    (hS : S.IsNeckSystem (⋃ a, φ a '' V a) X₀ fun k => ∑ a, m a (k a)) (ht : IsTwist f pairTwist)
    (h : L.IsUnion R X i k₀ T) (hX : X.IsConnected)
    (hi : (L.later r).HasUnionIndex (R.later r') (∑ a, u a) (∑ a, u' a))
    (hl : ∀ a, ∀ p ∈ l a, p.region ⊆ {x | (M a).neckTime x < 1})
    (hl' : ∀ a, ∀ p ∈ l' a, p.region ⊆ {x | (M' a).neckTime x < 1}) {U : Ultrafilter ℝ}
    (hU : (U : Filter ℝ) ≤ atTop) :
    ∃ (s : (∀ a, Z a) → (∀ a, Z' a) → ℤ) (d : ℕ),
      (∀ v v', (σ fun a => k a (v a)) = (fun a => k' a (v' a)) → (s v v' = 1 ∨ s v v' = -1) ∧
        ∃ (L' : SolvedHalf ϑ f A c) (R' : SolvedHalf ϑ (fun i y => -f i y) (fun y => -A y) c)
          (j : _) (g : _) (j' : _) (g' : _),
          L'.IsSum (fun a => ((M a).later r).solved (Q a) (C a) (z a (v a)) (ξ a (v a))
            (w a (v a))) φ j g ∧
          R'.IsSum (fun a => ((M' a).later r').solved (Q' a) (C' a) (z' a (v' a)) (ξ' a (v' a))
            (w' a (v' a))) φ' j' g' ∧ L'.IsRegular S (⋃ a, φ a '' V a) ∧
          R'.IsRegular (S.reverse hf') (⋃ a, φ a '' V a) ∧ L'.Glues R' ∧
          SolvedHalf.HasSign U L' R' (s v v')) ∧
      (∀ v v', (σ fun a => k a (v a)) ≠ (fun a => k' a (v' a)) → s v v' = 0) ∧
      d * (∏ a, Nat.card (signFunctions (M a).toPiece)) *
        (∏ a, Nat.card (signFunctions (M' a).toPiece)) = 2 * Nat.card (signFunctions N) ∧
      ∀ (X : TwistedSpace) (i : OpenPartialHomeomorph L.toPiece X)
        (k₀ : OpenPartialHomeomorph R.toPiece X) (T : ℝ), L.IsUnion R X i k₀ T →
        ∀ (n : ∀ _ : α, List (Place X.toPiece)) (n' : ∀ _ : β, List (Place X.toPiece))
          (n₀ : List (Place X.toPiece)),
          (∀ a, List.Forall₂ (Place.IsImage fun x => i (j a x)) (l a) (n a)) →
          (∀ a, List.Forall₂ (Place.IsImage fun x => k₀ (j' a x)) (l' a) (n' a)) →
          (n₀ : Multiset (Place X.toPiece)) = ∑ a, (n a : Multiset (Place X.toPiece)) +
            ∑ a, (n' a : Multiset (Place X.toPiece)) → IsSeparated n₀ → number X n₀ =
            d * ∑ v with ∀ a, HasTrivialEnds (M a).toPiece.frame pairTwist (M a).time (z a (v a)).1,
              ∑ v' with ∀ a, HasTrivialEnds (M' a).toPiece.frame pairTwist (M' a).time
                (z' a (v' a)).1, s v v' := by
  let _ : MeasurableSpace L.toPiece := borel _
  have _ : BorelSpace L.toPiece := ⟨rfl⟩
  let _ : MeasurableSpace R.toPiece := borel _
  have _ : BorelSpace R.toPiece := ⟨rfl⟩
  have hL₁ := hL.later r
  have hR₁ := hR.later r'
  obtain ⟨l₁, i₁, hl₁⟩ := Piece.exists_sigma_places hL₁.isEmbedding l
  obtain ⟨l₂, i₂, hl₂⟩ := Piece.exists_sigma_places hR₁.isEmbedding l'
  obtain ⟨P₁, C₁, hP₁, hC₁, F₁⟩ :=
    hL₁.exists_isSolutionFamily (S := S) hS₁ hS₁' hx hQ hl₁
  obtain ⟨P₂, C₂, hP₂, hC₂, F₂⟩ :=
    hR₁.exists_isSolutionFamily (S := S.reverse hf') (X := fun k => -X₀ (σ.symm k)) hS₂ hS₂'
      (fun k a i y => by simpa using hx' (σ.symm k) a i y) hQ' hl₂
  have hW : ∀ {γ : Type} {K : γ → Type} {φ : ∀ a, K a → N},
      Bijective (fun p : Σ a, K a => φ p.1 p.2) → ∀ w : ∀ a, K a → ℍ[ℝ],
        ∃ W : N → ℍ[ℝ], ∀ a y, W (φ a y) = w a y := fun {γ K φ} h w =>
    ⟨fun y => w ((Equiv.ofBijective _ h).symm y).1 ((Equiv.ofBijective _ h).symm y).2, fun a y =>
      congrArg (fun p : Σ a, K a => w p.1 p.2) ((Equiv.ofBijective _ h).symm_apply_apply ⟨a, y⟩)⟩
  choose W₁ hW₁ using fun v : ∀ a, Z a => hW hL.bijective_slices fun a => w a (v a)
  choose W₂ hW₂ using fun v : ∀ a, Z' a => hW hR.bijective_slices fun a => w' a (v a)
  have F₁ := F₁ W₁ hW₁
  have F₂ := (F₂ W₂ hW₂).reindex σ
  simp only [Equiv.symm_apply_apply, hm, hV] at F₂
  have h₁ : ∀ p ∈ l₁, p.region ⊆ {x | L.neckTime x < 1} := fun p hp x hx => by
    obtain ⟨n, rfl⟩ := List.mem_iff_get.1 hp
    obtain ⟨⟨a, n⟩, rfl⟩ := i₁.surjective n
    obtain ⟨y, hy, rfl⟩ := (hl₁ a n).region_eq.subset hx
    exact (hL.neckTime_eq a y).trans_lt (hl a _ (List.get_mem _ _) hy)
  have h₂ : ∀ p ∈ l₂, p.region ⊆ {x | R.neckTime x < 1} := fun p hp x hx => by
    obtain ⟨n, rfl⟩ := List.mem_iff_get.1 hp
    obtain ⟨⟨a, n⟩, rfl⟩ := i₂.surjective n
    obtain ⟨y, hy, rfl⟩ := (hl₂ a n).region_eq.subset hx
    exact (hR.neckTime_eq a y).trans_lt (hl' a _ (List.get_mem _ _) hy)
  obtain ⟨s, d, h1, h2, hd, h3⟩ := F₁.exists_forall_number_eq F₂ hS ht h hX hi h₁ h₂ hU
  refine ⟨s, d, fun v v' hv => ?_, fun v v' hv => h2 v v' fun h => hv (σ.eq_symm_apply.1 h), ?_,
    fun X i k₀ T h' n n' n₀ hn hn' hnn hs => ?_⟩
  · obtain ⟨h4, h5, h6⟩ := h1 v v' (σ.eq_symm_apply.2 hv)
    exact ⟨h4, _, _, j, i₁, j', i₂, ⟨hL₁, hP₁, hC₁, fun a n x => congrFun (congrFun
        (Piece.sigmaPair_fst hL.bijective i₁ (fun a => z a (v a)) a) n) x,
      fun a n x => Piece.sigmaElim_apply hL.bijective (fun a => ξ a (v a) n) a x,
      fun a n => Piece.sigmaPair_snd hL.bijective i₁ (fun a => z a (v a)) a n, hW₁ v⟩,
      ⟨hR₁, hP₂, hC₂, fun a n x => congrFun (congrFun
        (Piece.sigmaPair_fst hR.bijective i₂ (fun a => z' a (v' a)) a) n) x,
      fun a n x => Piece.sigmaElim_apply hR.bijective (fun a => ξ' a (v' a) n) a x,
      fun a n => Piece.sigmaPair_snd hR.bijective i₂ (fun a => z' a (v' a)) a n, hW₂ v'⟩,
      F₁.isRegular v, F₂.isRegular v', h5, h6⟩
  · rw [← hL.card_signFunctions, ← hR.card_signFunctions]
    exact hd
  · obtain ⟨n₁, hn₁, hn₁'⟩ := Place.exists_forall₂_of_sigma hl₁ hn
    obtain ⟨n₂, hn₂, hn₂'⟩ := Place.exists_forall₂_of_sigma hl₂ hn'
    have h4 : n₀.Perm (n₁ ++ n₂) := Multiset.coe_eq_coe.1 (by
      rw [hnn, ← hn₁', ← hn₂', Multiset.coe_add])
    rw [isInvariant_number.perm (h.isConnected_of_isUnion hX h') hs h4, h3 X i k₀ T h' n₁ n₂ hn₁ hn₂
      ((h4.pairwise_iff fun h => h.symm).1 hs)]
    have h6 := fun v : ∀ a, Z a => (Piece.hasTrivialEnds_sigma_iff hL.isEmbedding hL.bijective
      (A := (Piece.sigmaPair hL.bijective i₁ fun a => z a (v a)).1)
      L.contMDiff_time.continuous).trans (forall_congr' fun a => iff_of_eq (congrArg₂
        (HasTrivialEnds (M a).toPiece.frame pairTwist) (funext (hL.time_eq a))
        (Piece.sigmaPair_fst hL.bijective i₁ (fun a => z a (v a)) a)))
    have h7 := fun v : ∀ a, Z' a => (Piece.hasTrivialEnds_sigma_iff hR.isEmbedding hR.bijective
      (A := (Piece.sigmaPair hR.bijective i₂ fun a => z' a (v a)).1)
      R.contMDiff_time.continuous).trans (forall_congr' fun a => iff_of_eq (congrArg₂
        (HasTrivialEnds (M' a).toPiece.frame pairTwist) (funext (hR.time_eq a))
        (Piece.sigmaPair_fst hR.bijective i₂ (fun a => z' a (v a)) a)))
    simp only [h6, h7]

end Net

end TwistedHalf

end FurtherProofs.PropertyP
