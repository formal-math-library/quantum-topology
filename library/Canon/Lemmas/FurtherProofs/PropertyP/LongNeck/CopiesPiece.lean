/-
Data in general position on halves whose slices are copies of a three-manifold, as pieces of nets.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ColumnUnion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CopiesData
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NetPiece
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SheetsSystem

/-!
# Pieces of nets in general position

Let the slices of a half of a twisted space be copies of a three-manifold `N`, each with the frame
of `N` or the opposite frame.  For terms on the copies whose critical points are regular the half
has data in general position, and with its solutions it is a piece of a net.

## Main definitions

* `FurtherProofs.PropertyP.TwistedHalf.netPiece`: a half with data and solutions.
* `FurtherProofs.PropertyP.NeckTerm.IsRegular`: a term with regular critical points.

## Main results

* `FurtherProofs.PropertyP.NeckTerm.exists_copies`: the term on the copies.
* `FurtherProofs.PropertyP.TwistedHalf.exists_forall_isRegular_netPiece`
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Function
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {ϑ N E K M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [MulAction (Fin 2 → ℤˣ) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M] [CompactSpace M]
  [T2Space M]

/-- A half whose slices are the copies `φ e` of `N`, with data and solutions. -/
abbrev TwistedHalf.netPiece {g : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {A : M → Matrix (Fin 4) (Fin 4) ℝ} {c : M → ℍ[ℝ]} (L : TwistedHalf g A c)
    [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
    (hg : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ g univ) (φ : E → N → M)
    {l : List (Place L.toPiece)} (P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist)
    (C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) ϑ ℂ) {Z : Type} [Fintype Z]
    (k : Z → E → K) (z : Z → (Fin 4 → L.toPiece → ℍ[ℝ]) × (Fin l.length → L.toPiece))
    (ξ : Z → Fin 4 → L.toPiece → ℍ[ℝ]) (w : Z → M → ℍ[ℝ]) : NetPiece ϑ N E K where
  slices := M
  frame := g
  isFrame := hg
  turn := A
  field := c
  half := L
  copy := φ
  places := l
  perturbation := P
  insertions := C
  solutions := Z
  point := k
  value := z
  limit := ξ
  gauge := w

variable [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N]
  [MulAction (Fin 2 → ℤˣ) N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {ht : IsTwist f.toFun pairTwist} {V : Set N}
  {K₀ : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
    ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))}

variable (ht V K₀) in
/-- **A term with regular critical points**, which is a sum of terms of loops off the set `V`.  The
levels are given by the flow on the slices from the operator with the term `K₀`. -/
structure NeckTerm.IsRegular (T : NeckTerm f.isFrame K) : Prop where
  isLoopSum : T.term.IsLoopSum ht V
  isNeckSystem : T.term.IsNeckSystem V T.point T.level
  hasNoKernel (k : K) : T.term.HasNoKernel ht (isNeckSystem.isQuietSystem.isCritical k).1
  level_eq (k : K) : T.level k =
    T.term.level ht K₀ (isNeckSystem.isQuietSystem.isCritical k).1

variable [Fintype E] {o₁ : Manifold.Orientation (𝓡 3) M} {g : OrientedFrame o₁}
  {ht₁ : IsTwist g.toFun pairTwist} {φ : E → N → M} {σ : E → ℤˣ} {T : E → NeckTerm f.isFrame K}

omit [Nonempty M] in
/-- **The term on copies of a three-manifold** which is given by one term on each copy. -/
theorem NeckTerm.exists_copies (hφ : ∀ e, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ)
      (fun i y => ((σ e : ℤ) : ℝ) • f.toFun i y) g.toFun (φ e))
    (hb : Bijective fun p : Σ _ : E, N => φ p.1 p.2) (hT : ∀ e, (T e).IsRegular ht V K₀) :
    ∃ (S : SliceTerm g.isFrame pairTwist) (X : (E → K) → Fin 3 → M → ℍ[ℝ]),
      S.IsLoopSum ht₁ (⋃ e, φ e '' V) ∧
      S.IsNeckSystem (⋃ e, φ e '' V) X (fun k => ∑ e, ((σ e : ℤ) : ℝ) * (T e).level (k e)) ∧
      (∀ D e i y, S.toFun D i (φ e y) =
        (T e).term.toFun (fun i y => ((σ e : ℤ) : ℝ) • D i (φ e y)) i y) ∧
      (∀ D d e i y, S.deriv D d i (φ e y) =
        (T e).term.deriv (fun i y => ((σ e : ℤ) : ℝ) • D i (φ e y))
          (fun i y => ((σ e : ℤ) : ℝ) • d i (φ e y)) i y) ∧
      ∀ k e i y, X k i (φ e y) = ((σ e : ℤ) : ℝ) • (T e).point (k e) i y := by
  have he : ∀ s : ℤˣ, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i y => ((s : ℤ) : ℝ) • f.toFun i y) univ := fun s => by
    rcases Int.units_eq_one_or s with rfl | rfl
    · simpa using f.isFrame
    · simpa using isLocalFrameOn_neg_fun f.isFrame
  have ht' : ∀ s : ℤˣ, IsTwist (fun i y => ((s : ℤ) : ℝ) • f.toFun i y) pairTwist := fun s => by
    rcases Int.units_eq_one_or s with rfl | rfl
    · simpa using ht
    · simpa using ht.neg
  choose P hP hx h1 h2 using fun e =>
    (hT e).isNeckSystem.exists_sign (hT e).isLoopSum (σ e) (he (σ e)) (ht' (σ e))
  obtain ⟨S, X, hS, hX, h3, h4, h5⟩ := SliceTerm.exists_isNeckSystem_union (hf := g.isFrame)
    (ht := ht₁) hφ hb hP hx
  exact ⟨S, X, hS, hX, fun D e i y => (h3 e D i y).trans (by rw [h1]),
    fun D d e i y => (h4 e D d i y).trans (by rw [h2]), fun k e i y => h5 k e i y⟩

variable {δ : ℝ} {κ : Type*} [Finite κ] {Ψ : κ → TorusColumn (𝓡 3) N (Fin 2 → ℤˣ)} [Finite K]

/-- **Finitely many halves whose slices are copies of `N`** have data in general position, with any
large number of paths and any late start of the necks.  With their solutions they are pieces of
nets. -/
theorem TwistedHalf.exists_forall_isRegular_netPiece {ι : Type*} [Finite ι]
    {A : ι → M → Matrix (Fin 4) (Fin 4) ℝ} {c : ι → M → ℍ[ℝ]}
    {L : ∀ i, TwistedHalf g.toFun (A i) (c i)} [∀ i, MeasurableSpace (L i).toPiece]
    [∀ i, BorelSpace (L i).toPiece]
    (hφ : ∀ e, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ)
      (fun i y => ((σ e : ℤ) : ℝ) • f.toFun i y) g.toFun (φ e))
    (hb : Bijective fun p : Σ _ : E, N => φ p.1 p.2) (ht₁ : IsTwist g.toFun pairTwist)
    (hT : ∀ e, (T e).IsRegular ht V K₀) (hK₀ : K₀ ∈ symmOps _)
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    (hΨ : IsColumnSystem V Ψ) (hV : IsOpen V) (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V)
    (hL : ∀ i y, ∃ z, (L i).neck (1, z) ∈ connectedComponent y)
    {l : ∀ i, List (Place (L i).toPiece)} (hl : ∀ i, IsSeparated (l i))
    (hlV : ∀ i, ∀ p ∈ l i, p.zeros ⊆ (L i).startPart (⋃ e, φ e '' V))
    (hlz : ∀ i, ∀ p ∈ l i, ∃ z, p.zeros ⊆ connectedComponent z) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ b₀ : ℝ≥0, ∀ r ≥ b₀, ∀ i,
      ∃ (P : Perturbation (I := 𝓡 4) (L i).toPiece.frame pairTwist)
        (C : Insertions (L i).toPiece.frame (Fin 2 → ℤˣ) (Fin (l i).length) (Fin n) ℂ) (Z : Type)
        (_ : Fintype Z) (k : Z → E → K) (z : _) (ξ : _) (w : _),
        ((L i).netPiece g.isFrame φ P C k z ξ w).IsRegular r σ T V
          (∑ e, SliceTerm.signFlow ht K₀ δ (σ e) - (L i).degree δ) := by
  obtain ⟨S, X, hS, hX, h1, h2, h3⟩ := NeckTerm.exists_copies (ht₁ := ht₁) hφ hb hT
  have hV₁ : IsOpen (⋃ e, φ e '' V) := isOpen_iUnion fun e =>
    (hφ e).isLocalDiffeomorph.isLocalHomeomorph.isOpenMap _ hV
  have hVG₁ : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ ⋃ e, φ e '' V, g • y ∈ ⋃ e, φ e '' V := fun g y hy => by
    obtain ⟨e, z, hz, rfl⟩ := mem_iUnion.1 hy
    exact mem_iUnion.2 ⟨e, g • z, hVG g z hz, (hφ e).map_smul g z⟩
  choose n₀ h4 using fun i => TwistedHalf.exists_forall_isRegularData_copies (ι := Unit)
    (L := fun _ => L i) (T := fun e => (T e).term) (x := fun e => (T e).point)
    (m := fun e => (T e).level) hφ hb h2 hδ
    (SliceTerm.injective_sliceOperator_copies (ht₁ := ht₁) hφ hb hδ) hK₀
    (fun e k => (hT e).hasNoKernel k) (fun e k => (hT e).level_eq k) h3 hX hS
    (isColumnSystem_union hφ hb fun _ => hΨ) hV₁ hVG₁ (fun _ => hL i) (l := fun _ => l i)
    (fun _ => hl i) (fun _ => hlV i) fun _ => hlz i
  obtain ⟨n₁, hn₁⟩ := (finite_range n₀).bddAbove
  refine ⟨n₁, fun n hn => ?_⟩
  choose P C b₀ h5 using fun i => h4 i n ((hn₁ ⟨i, rfl⟩).trans hn)
  obtain ⟨b₁, hb₁⟩ := (finite_range b₀).bddAbove
  refine ⟨b₁, fun r hr i => ?_⟩
  obtain ⟨Z, _, k, z, ξ, w, h6⟩ := (h5 i () r ((hb₁ ⟨i, rfl⟩).trans hr)).exists_isSolutionFamily hX
    ht₁ fun U hU => exists_one_lt_endTime_later (hL i) r hU
  exact ⟨P i (), C i (), Z, ‹_›, k, z, ξ, w, S, X, ⟨h1, h2, h3⟩, ⟨ht₁, hS⟩, hX, h6⟩

end FurtherProofs.PropertyP
