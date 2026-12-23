/-
The states of annuli of a doubled diagram at the ends of chains.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.RegionStates
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.RefinedStates

/-!
# States of annuli of a doubled diagram

While an annulus travels through a doubled diagram, at the ends of each chain the segments of a
chain carry it together or not at all.  Such a state is a state over one of the diagram cut at
the level of the further layers.

## Main definitions

* `FoamCat.chainMultiplicity`, `FoamCat.chainTotal`: the multiplicities of the chains of a
  segment.

## Main results

* `FoamCat.exists_split_rows`: multiplicities point by point.
* `FoamCat.IsPushedLanes.exists_isPushedState`: **the states**.
-/

open Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ}

/-- The multiplicity of the chain of a parallel, read at its first segment. -/
def chainMultiplicity (path : ℕ × ℕ → ℕ → List (ℕ × ℕ)) (μ : ℕ × ℕ → ℕ) (s : ℕ × ℕ) (a : ℕ) :
    ℕ :=
  (path s a).head?.elim 0 μ

/-- The multiplicities of the chains of a segment together. -/
def chainTotal (D : TangleStrand r → List (TangleStrand r)) (ls : List (TangleLayer r))
    (path : ℕ × ℕ → ℕ → List (ℕ × ℕ)) (μ : ℕ × ℕ → ℕ) (s : ℕ × ℕ) : ℕ :=
  (segmentAt ls s).elim 0 fun σ =>
    ((List.range (D σ.strand).length).map (chainMultiplicity path μ s)).sum

variable {D : TangleStrand r → List (TangleStrand r)}

/-- **A list along the parallels is a list at each point.** -/
theorem exists_split_rows : ∀ (w : List (TangleStrand r)) {A : List ℕ},
    A.length = (w.flatMap D).length →
      ∃ Ms, List.Forall₂ (fun x L => L.length = (D x).length) w Ms ∧ A = Ms.flatten
  | [], A, h => ⟨[], .nil, by simpa using h⟩
  | x :: w, A, h => by
    have h' : (A.drop (D x).length).length = (w.flatMap D).length := by
      simp [List.length_drop, h]
    obtain ⟨Ms, hMs, e⟩ := exists_split_rows w h'
    refine ⟨A.take (D x).length :: Ms, .cons ?_ hMs, ?_⟩
    · simp [h]
    · simp [← e]

/-- **Splittings along the parallels are unique.** -/
theorem split_rows_unique : ∀ {w : List (TangleStrand r)} {M M' : List (List ℕ)},
    List.Forall₂ (fun x L => L.length = (D x).length) w M →
      List.Forall₂ (fun x L => L.length = (D x).length) w M' → M.flatten = M'.flatten → M = M'
  | [], [], [], .nil, .nil, _ => rfl
  | _ :: _, _ :: _, _ :: _, .cons h hs, .cons h' hs', e => by
    obtain ⟨e₁, e₂⟩ := List.append_inj e (h.trans h'.symm)
    rw [e₁, split_rows_unique hs hs' e₂]

variable {u v : List Bool} {T T' : FramedTangle r u v} {mid : List (TangleLayer r)} {j₀ : ℕ}
  {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {a : ℕ} {qf q q' : ℕ → ℤ} {m m' : Fin r → ℕ}
  {J : List (ℕ × ℕ)}

/-- **States of annuli at the ends of chains** are states over the diagram cut at the level of
the further layers. -/
theorem IsPushedLanes.exists_isPushedState
    (hP : IsPushedLanes D u T.layers T'.layers j₀ mid.length path) (hD : IsDoubling D)
    (hends : ∀ b : Bool, D (none, b) = [(none, b)])
    (hlayers : T'.layers = (T.layers.take j₀).flatMap (laneBlock D) ++ mid ++
      (T.layers.drop j₀).flatMap (laneBlock D))
    (hne : mid ≠ []) (hmid : oddCrossings (cableBase m') mid = 0) (hpos : 0 < j₀)
    (hlt : j₀ < T.layers.length)
    (hm : ∀ x : TangleStrand r,
      Odd (cableBase m x.1) ↔ Odd (cabledWidth (cableBase m') (D x)))
    (hJ : CarriesPairs T'.layers m' a J)
    (hchain : ∀ s σ k, segmentAt T.layers s = some σ → k < (D σ.strand).length →
      ∀ t ∈ path s k, ∀ t' ∈ path s k, t ∈ J → t' ∈ J)
    (hinside : ∀ i l, T.layers[i]? = some l → ∀ k, 0 < k → k < (laneBlock D l).length →
      qf (pushedBottom D T.layers j₀ mid.length i + k) = 0)
    (hlow : ∀ i ≤ j₀, qf (blockBottom D T.layers i) = q i)
    (hupp : ∀ i, j₀ ≤ i → i ≤ T.layers.length →
      qf (blockBottom D T.layers i + mid.length) = q' i) :
    ∃ Ml Mu, IsPushedState D T T' mid j₀ (cableBase m) (cableBase m')
      (grownMultiplicity T'.layers m' J) a qf
      (chainMultiplicity path (grownMultiplicity T'.layers m' J))
      (chainTotal D T.layers path (grownMultiplicity T'.layers m' J)) q q' Ml Mu := by
  set μ := grownMultiplicity T'.layers m' J with hμ
  have chain : ∀ s σ, segmentAt T.layers s = some σ → ∀ k < (D σ.strand).length, ∀ t ∈ path s k,
      μ t = chainMultiplicity path μ s k ∧ ∀ z, (D σ.strand)[laneIndex (D σ.strand).length
        σ.strand.2 k]? = some z → ∃ τ, segmentAt T'.layers t = some τ ∧ τ.strand.1 = z.1 := by
    intro s σ hσ k hk t ht
    refine ⟨?_, fun z hz => (hP.joins s σ hσ k z hk hz).exists_segmentAt ht⟩
    obtain ⟨t₀, q₀, e⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem ht)
    have ht₀ : t₀ ∈ path s k := by simp [e]
    obtain ⟨τ, hτ, hc⟩ := (hP.joins s σ hσ k _ hk (List.getElem?_eq_getElem
      (laneIndex_lt _ hk))).exists_segmentAt ht
    obtain ⟨τ₀, hτ₀, hc₀⟩ := (hP.joins s σ hσ k _ hk (List.getElem?_eq_getElem
      (laneIndex_lt _ hk))).exists_segmentAt ht₀
    simp only [chainMultiplicity, e, List.head?_cons, Option.elim_some, hμ,
      grownMultiplicity_eq hτ, grownMultiplicity_eq hτ₀, hc, hc₀]
    by_cases hJt : t ∈ J
    · simp [hJt, hchain s σ k hσ hk t ht t₀ ht₀ hJt]
    · rw [if_neg hJt, if_neg fun h₀ => hJt (hchain s σ k hσ hk t₀ ht₀ t ht h₀)]
  have hl : ∀ j ≤ T'.layers.length,
      (belowMultiplicities u T'.layers (cableBase m') μ j).length =
          (levelWord u T'.layers j).length ∧
        (aboveMultiplicities u T'.layers (cableBase m') μ j).length =
          (levelWord u T'.layers j).length :=
    fun j hj => length_levelMultiplicities T'.isPath hj
  have pre : ∀ (Ml Mu : List (List ℕ)),
      List.Forall₂ (fun x A => A.length = (D x).length) (levelWord u T.layers j₀) Ml ∧
        aboveMultiplicities u T'.layers (cableBase m') μ (blockBottom D T.layers j₀) = Ml.flatten →
      List.Forall₂ (fun x A => A.length = (D x).length) (levelWord u T.layers j₀) Mu ∧
        belowMultiplicities u T'.layers (cableBase m') μ
          (blockBottom D T.layers j₀ + mid.length) = Mu.flatten →
      IsPushedState D T T' mid j₀ (cableBase m) (cableBase m') μ a qf (chainMultiplicity path μ)
        (chainTotal D T.layers path μ) q q' Ml Mu := fun Ml Mu h₁ h₂ =>
    { doubling := hD
      ends := hends
      layers := hlayers
      mid_ne := hne
      mid_even := hmid
      pos := hpos
      lt := hlt
      base_none := ⟨rfl, rfl⟩
      parity := hm
      chains := ⟨path, hP, fun s σ hσ k hk t ht => (chain s σ hσ k hk t ht).1⟩
      total := fun s σ hσ => by simp [chainTotal, hσ]
      lane_parity := fun s σ hσ k z hk hz => by
        have hj := hP.joins s σ hσ k z hk hz
        obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ hj.ne_nil
        obtain ⟨e, hz'⟩ := chain s σ hσ k hk t ht
        obtain ⟨τ, hτ, hc⟩ := hz' z hz
        rw [← e, hμ, grownMultiplicity_eq hτ, hc]
        by_cases hJt : t ∈ J <;> simp [hJt, Nat.odd_add]
      rows := fun j hj => isRow_grownMultiplicity T'.isPath hJ hj
      inside := hinside
      shift_lower := hlow
      shift_upper := hupp
      above_lower := h₁
      below_upper := h₂ }
  obtain ⟨k₀, hk₀⟩ : ∃ k, T'.layers.length = blockBottom D T.layers j₀ + mid.length + k := by
    refine ⟨((T.layers.drop j₀).flatMap (laneBlock D)).length, ?_⟩
    simp [hlayers, blockBottom, Nat.add_assoc]
  -- the levels around the further layers, read off a state with any splitting
  have level : levelWord u T'.layers (blockBottom D T.layers j₀) =
        (levelWord u T.layers j₀).flatMap D ∧
      levelWord u T'.layers (blockBottom D T.layers j₀ + mid.length) =
        (levelWord u T.layers j₀).flatMap D :=
    ⟨(levelWord_pushedLevels hD hends hlayers hlt).1 le_rfl,
      (levelWord_pushedLevels hD hends hlayers hlt).2 le_rfl hlt.le⟩
  obtain ⟨Ml, hMl, eMl⟩ := exists_split_rows (D := D) (levelWord u T.layers j₀)
    (A := aboveMultiplicities u T'.layers (cableBase m') μ (blockBottom D T.layers j₀))
    (by rw [(hl _ (by omega)).2, level.1])
  obtain ⟨Mu, hMu, eMu⟩ := exists_split_rows (D := D) (levelWord u T.layers j₀)
    (A := belowMultiplicities u T'.layers (cableBase m') μ
      (blockBottom D T.layers j₀ + mid.length))
    (by rw [(hl _ (by omega)).1, level.2])
  exact ⟨Ml, Mu, pre Ml Mu ⟨hMl, eMl⟩ ⟨hMu, eMu⟩⟩

end FoamCat

end
