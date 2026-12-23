/-
The number of solutions on spaces with necks of genus two, as entries of products of matrices.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.ChainMatrix
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.ChainFormula
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ChainRelative

/-!
# Necks of genus two and matrices

A twisted space contains necks around surfaces of genus two, with several parallel copies of the
surface in each.  Then the number of solutions is a sum of entries of products of matrices, with one
matrix for each copy.  These matrices and the signs in the sum are the same for all numbers of
copies and for all spaces.

## Main definition

* `FurtherProofs.PropertyP.NetPiece.IsRest`: the rest of a space with several necks.

## Main result

* `FurtherProofs.PropertyP.SurfaceNeck.IsCylinder.exists_matrices`
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate NNReal
open Set Function Manifold Filter
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

section Rest

variable {ϑ N K E ι : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [MulAction (Fin 2 → ℤˣ) N] {M : SurfaceNeck}

/-- The half of `o` is the rest of the space `X` without the necks `e a`.  These are tubes over the
framed manifold `N` with the rotation `A a` of the frame and the complex structure `c a`. -/
structure NetPiece.IsRest (o : NetPiece ϑ N E K) (f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y)
    (A : ι → N → Matrix (Fin 4) (Fin 4) ℝ) (c : ι → N → ℍ[ℝ]) (η : E ≃ ι × ℤˣ)
    (Φ : ℝ × N → M.piece) {X : TwistedSpace} (e : ι → M.piece → X.toPiece)
    (g : o.half.toPiece → X.toPiece) (ε : ℤˣ) : Prop where
  isConnected : X.IsConnected
  isPart (a : ι) : Piece.IsPart (e a)
  disjoint : Pairwise (Disjoint on fun a => range (e a))
  hasEnds : o.HasEnds f (fun e => (η e).2) (fun e => A (η e).1) fun e => c (η e).1
  region_subset : ∀ l ∈ o.places, l.region ⊆ {x | o.half.neckTime x < 1 / 2}
  exists_isRest : ∃ (Q : Type) (_ : TopologicalSpace Q)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q) (_ : MulAction (Fin 2 → ℤˣ) Q)
    (f' : Fin 3 → (y : Q) → TangentSpace (𝓡 3) y) (A' : Q → Matrix (Fin 4) (Fin 4) ℝ)
    (c' : Q → ℍ[ℝ]) (π : ι → N → Q) (φ : ℤˣ → Q → o.slices) (Ψ : ℝ × Q → X.toPiece),
    (∀ a, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ) f f' (π a)) ∧
    (Bijective fun p : ι × N => π p.1 p.2) ∧ (∀ a y, A' (π a y) = A a y) ∧
    (∀ a y, c' (π a y) = c a y) ∧ (∀ t a y, Ψ (t, π a y) = e a (Φ (t, y))) ∧
    o.half.IsRest f' A' c' φ X Ψ g ε ∧ ∀ e y, φ (η e).2 (π (η e).1 y) = o.copy e y

end Rest

variable {ϑ N K κ D Y : Type} {ι E : Y → Type} [Fintype ϑ] [Fintype K] [DecidableEq K]
  [∀ y, Fintype (ι y)] [∀ y, Nonempty (ι y)] [∀ y, DecidableEq (ι y)] [∀ y, Fintype (E y)]
  [∀ y, DecidableEq (E y)] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [MulAction (Fin 2 → ℤˣ) N] [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [T2Space N] [Nonempty N]
  [MeasurableSpace N] [BorelSpace N] {o₁ : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o₁}
  {A : D → N → Matrix (Fin 4) (Fin 4) ℝ} {c : D → N → ℍ[ℝ]} {M : SurfaceNeck} {Φ : ℝ × N → M.piece}
  {η : ∀ y, E y ≃ ι y × ℤˣ} {o : ∀ y, NetPiece ϑ N (E y) K} {X : Y → TwistedSpace}
  {e : ∀ y, ι y → M.piece → (X y).toPiece} {g : ∀ y, (o y).half.toPiece → (X y).toPiece}
  {ε : Y → ℤˣ} {p : κ → NetPiece ϑ N ℤˣ K} {t : D → NetPiece ϑ N ℤˣ K}
  {T : D → NeckTerm f.isFrame K} {d₀ : ∀ y, ι y × ℤˣ → D} {d : κ → ℤˣ → D} {V : Set N} {r r' : ℝ≥0}
  {δ : ℝ} {J : Set κ} {σ : ∀ k, (p k).solutions → ℤ} {U : Ultrafilter ℝ}

open LabelledHalf in
open scoped Classical in
/-- **The number of solutions on spaces with necks of genus two** is a sum of entries of products of
matrices.  The word `w a` of letters in the neck `a` belongs to the copies of the surface there.
The signs in the matrices are those of nets of words.  If relative signs `σ` of the solutions on
some letters are known, then they are those in the matrices. -/
theorem SurfaceNeck.IsCylinder.exists_matrices {ht : IsTwist f.toFun pairTwist}
    (hM : M.IsCylinder Φ f.toFun) (hA : ∀ k, A (d k (-1)) = A (d k 1))
    (hc : ∀ k, c (d k (-1)) = c (d k 1)) (hA₀ : ∀ y a, A (d₀ y (a, -1)) = A (d₀ y (a, 1)))
    (hc₀ : ∀ y a, c (d₀ y (a, -1)) = c (d₀ y (a, 1)))
    (ho : ∀ y, (o y).IsRest f.toFun (fun a => A (d₀ y (a, 1))) (fun a => c (d₀ y (a, 1))) (η y) Φ
      (e y) (g y) (ε y))
    (hp : ∀ k, (p k).IsTube f.toFun (A (d k 1)) (c (d k 1)) [fun z => conj (M.plane (Φ z)) + 1])
    (hq : ∀ b, (t b).IsTube f.toFun (A b) (c b) [])
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    (G : ℤˣ → ℝ) (hT : ∀ b, (T b).term.IsLoopSum ht V)
    (hor : ∀ y, (o y).IsRegular r (fun e => (η y e).2) (fun e => T (d₀ y (η y e))) V
      (∑ e, G (η y e).2 - (o y).half.degree δ))
    (hpr : ∀ k, (p k).IsRegular r (fun s => -s) (fun s => T (d k s)) V
      (∑ s, G (-s) - (p k).half.degree δ))
    (hqr : ∀ b, (t b).IsRegular r' (fun s => -s) (fun _ => T b) V
      (-∑ s, G s - (t b).half.degree (-δ)))
    (τ : ∀ b, K ≃ (t b).solutions) (hτ : ∀ b x, (t b).point (τ b x) = fun _ => x)
    (hU : (U : Filter ℝ) ≤ atTop) (hJ : ∀ k ∈ J, (p k).HasSigns (σ k)) :
    ∃ (δ' : ∀ k, (p k).solutions → ℤˣ) (ζ : ∀ y, (o y).solutions → ℤˣ),
      (∀ k ∈ J, ∀ z z', (p k).point z = (p k).point z' →
        (δ' k z * δ' k z' : ℤ) = σ k z * σ k z') ∧
      (∀ y v (w : ι y → List (Σ k, (p k).solutions)),
        (∀ a, Leads (SolvedChain.point p d) (d₀ y (a, 1), (o y).point v ((η y).symm (a, 1))) (w a)
          (d₀ y (a, -1), (o y).point v ((η y).symm (a, -1)))) →
        (∀ a, ∀ k ∈ w a, ∃ v', Leads (SolvedChain.point p d)
          (SolvedChain.point p d k (-1)) v' (SolvedChain.point p d k 1)) →
        HasNetSign U (wordLeft (fun k => (p k.1).labelled r k.2) (SolvedChain.point p d)
            (((o y).labelled r v).map (η y)) (fun a => (d₀ y a, (o y).point v ((η y).symm a)))
              wordLabel w)
          (wordRight (fun b => (t b.1).labelled r' (τ b.1 b.2)) (SolvedChain.point p d)
            (fun a => (d₀ y a, (o y).point v ((η y).symm a))) wordLabel w)
          (ζ y v * ∏ a, ((w a).map fun k => δ' k.1 k.2).prod : ℤˣ)) ∧
      ∀ y, ∃ b : ℕ, ∀ w : ι y → List κ,
        (∀ a, IsWalk (d · 1) (d · (-1)) (d₀ y (a, 1)) (w a) (d₀ y (a, -1))) →
        (∀ a (v : List (Σ k, (p k).solutions)) x x', v.map Sigma.fst = w a →
          Leads (SolvedChain.point p d) x v x' → ∀ k ∈ v, ∃ v', Leads (SolvedChain.point p d)
            (SolvedChain.point p d k (-1)) v' (SolvedChain.point p d k 1)) →
        b * Nat.card (signFunctions (o y).half.toPiece) =
          2 * Nat.card (signFunctions N) ^ Fintype.card (ι y) ∧
        ∀ l l₁ : List (Place (X y).toPiece), List.Forall₂ (Place.IsImage (g y)) (o y).places l₁ →
          List.Forall₂ (fun p p' => p.zeros = p'.zeros ∧ p.IsMove p') l l₁ → IsSeparated l →
          (∀ p ∈ l, ∀ a, Disjoint p.zeros (range (e y a))) →
          number (X y) (M.allPlaces (ho y).isPart (fun a => (w a).length) ++ l) =
            ε y * (b * ∑ v with HasTrivialEnds (o y).half.toPiece.frame pairTwist (o y).half.time
              ((o y).value v).1, ζ y v * ∏ a, ((w a).map fun k => letterMatrix (p k).point
                fun z => (δ' k z : ℤ)).prod ((o y).point v ((η y).symm (a, 1)))
                  ((o y).point v ((η y).symm (a, -1)))) := by
  have key : ∀ y (m : ι y → ℕ) (k : (Σ a, Fin (m a)) → κ) (b : (Σ a, Fin (m a + 1)) → D),
      (∀ e, b (chainJoint (η y) m ⟨none, e⟩).1 = d₀ y (η y e)) →
      (∀ a s, b (chainJoint (η y) m ⟨some a, s⟩).1 = d (k a) s) →
      ∃ (s : (∀ a, (NetPiece.chain (o y) (fun a => p (k a)) a).solutions) →
        (∀ r, (t (b r)).solutions) → ℤ) (n : ℕ),
        (∀ v v', (∀ a e, (NetPiece.chain (o y) (fun a => p (k a)) a).point (v a) e =
            (t _).point (v' (chainJoint (η y) m ⟨a, e⟩).1) (chainJoint (η y) m ⟨a, e⟩).2) →
          (s v v' = 1 ∨ s v v' = -1) ∧ HasNetSign U
            (Finset.univ.val.map fun a => ((NetPiece.chain (o y) (fun a => p (k a)) a).labelled r
              (v a)).map fun e => chainJoint (η y) m ⟨a, e⟩)
            (Finset.univ.val.map fun b' => ((t (b b')).labelled r' (v' b')).map (Prod.mk b'))
              (s v v')) ∧
        (∀ v v', (∃ a e, (NetPiece.chain (o y) (fun a => p (k a)) a).point (v a) e ≠
          (t _).point (v' (chainJoint (η y) m ⟨a, e⟩).1) (chainJoint (η y) m ⟨a, e⟩).2) →
            s v v' = 0) ∧
        NetPiece.HasNets U r r' (NetPiece.chain (o y) fun a => p (k a)) (fun b' => t (b b'))
          (chainJoint (η y) m) ∧
        n * Nat.card (signFunctions (o y).half.toPiece) =
          2 * Nat.card (signFunctions N) ^ Fintype.card (ι y) ∧
        ∀ l l₁ : List (Place (X y).toPiece), List.Forall₂ (Place.IsImage (g y)) (o y).places l₁ →
          List.Forall₂ (fun p p' => p.zeros = p'.zeros ∧ p.IsMove p') l l₁ → IsSeparated l →
          (∀ p ∈ l, ∀ a, Disjoint p.zeros (range (e y a))) →
          number (X y) (M.allPlaces (ho y).isPart m ++ l) = ε y * (n * ∑ v with
            HasTrivialEnds (o y).half.toPiece.frame pairTwist (o y).half.time
              ((o y).value (v none)).1, ∑ v', s v v') := by
    intro y m k b hb hb'
    have h0 : ∀ r, A (b r) = A (d₀ y (r.1, 1)) ∧ c (b r) = c (d₀ y (r.1, 1)) := by
      rintro ⟨i, j⟩
      induction j using Fin.induction with
      | zero =>
        have h1 := hb ((η y).symm (i, 1))
        change b (outerTube m _).1 = _ at h1
        rw [(η y).apply_symm_apply] at h1
        exact ⟨congrArg A h1, congrArg c h1⟩
      | succ j h =>
        have h1 := hb' ⟨i, j⟩ (-1 : ℤˣ)
        change b ⟨i, if (-1 : ℤˣ) = 1 then j.castSucc else j.succ⟩ = _ at h1
        rw [if_neg (by decide)] at h1
        rw [show b ⟨i, j.castSucc⟩ = d (k ⟨i, j⟩) 1 from hb' ⟨i, j⟩ (1 : ℤˣ), ← hA, ← hc] at h
        rwa [h1]
    have hp' : ∀ a, (p (k a)).IsTube f.toFun (A (d₀ y (a.1, 1))) (c (d₀ y (a.1, 1)))
        [fun z => conj (M.plane (Φ z)) + 1] := fun a => by
      obtain ⟨h1, h2⟩ := h0 ⟨a.1, a.2.castSucc⟩
      rw [← h1, ← h2, show b ⟨a.1, a.2.castSucc⟩ = d (k a) 1 from hb' a (1 : ℤˣ)]
      exact hp _
    have hq' : ∀ r, (t (b r)).IsTube f.toFun (A (d₀ y (r.1, 1))) (c (d₀ y (r.1, 1))) [] :=
      fun r => by
        rw [← (h0 r).1, ← (h0 r).2]
        exact hq _
    obtain ⟨Q, _, _, _, f', A', c', π, φ₁, Ψ, hπ, hπb, hA, hc, hΨ, h, hφ₁⟩ := (ho y).exists_isRest
    have hβ : Nonempty (Σ a, Fin (m a + 1)) := ⟨⟨Classical.arbitrary (ι y), 0⟩⟩
    obtain ⟨L, R, φ, φ', j, j', hL, hR, hφ, hφ'⟩ := NetPiece.exists_isSum (f := f.toFun)
      (p := NetPiece.chain (o y) fun a => p (k a)) (q := fun b' => t (b b'))
      (μ := chainJoint (η y) m) (A := fun r => A (d₀ y (r.1, 1))) (c := fun r => c (d₀ y (r.1, 1)))
      (fun | none => (ho y).hasEnds | some a => (hp' a).hasEnds) fun r => (hq' r).hasEnds
    borelize (Sheets ((Σ a, Fin (m a + 1)) × ℤˣ) N)
    have hA' : ∀ a, (fun z => A' (π a z)) = A (d₀ y (a, 1)) := fun a => funext (hA a)
    have hc' : ∀ a, (fun z => c' (π a z)) = c (d₀ y (a, 1)) := fun a => funext (hc a)
    have g1 : (o y).HasEnds f.toFun (fun e => (η y e).2) (fun e z => A' (π (η y e).1 z))
        fun e z => c' (π (η y e).1 z) := by
      have h1 := (ho y).hasEnds
      rwa [← funext fun e => hA' (η y e).1, ← funext fun e => hc' (η y e).1] at h1
    have g2 : ∀ a, (p (k a)).IsTube f.toFun (fun y => A' (π a.1 y)) (fun y => c' (π a.1 y))
        [fun z => conj (M.plane (Φ z)) + 1] := fun a => by
      rw [hA', hc']
      exact hp' a
    have g3 : ∀ a, (t (b a)).IsTube f.toFun (fun y => A' (π a.1 y)) (fun y => c' (π a.1 y)) [] :=
      fun a => by
        rw [hA', hc']
        exact hq' a
    have g4 : ∀ a, (NetPiece.chain (o y) (fun a => p (k a)) a).IsRegular r
        (fun e => (chainJoint (η y) m ⟨a, e⟩).2) (fun e => T (b (chainJoint (η y) m ⟨a, e⟩).1)) V
        (∑ e, G (chainJoint (η y) m ⟨a, e⟩).2 -
          (NetPiece.chain (o y) (fun a => p (k a)) a).half.degree δ)
      | none => by
        have h1 := hor y
        rw [show (fun e => T (d₀ y (η y e))) = fun e => T (b (chainJoint (η y) m ⟨none, e⟩).1) from
          funext fun e => congrArg T (hb e).symm] at h1
        exact h1
      | some a => by
        have h1 := hpr (k a)
        rw [show (fun e => T (d (k a) e)) = fun e => T (b (chainJoint (η y) m ⟨some a, e⟩).1) from
          funext fun e => congrArg T (hb' a e).symm] at h1
        exact h1
    obtain ⟨s, n, h1, h2, h3, h4⟩ := hM.exists_forall_number_eq (T := fun b' => T (b b'))
      (r := r) (r' := r') (V := V) hL hR
      (fun a e y => (hφ a e y).trans (hφ' _ _ y).symm) (ho y).isConnected (ho y).isPart
      (ho y).disjoint hπ hπb hΨ h hφ₁ g1 (ho y).region_subset g2 g3 hδ G g4 (fun a => hqr (b a))
      (isLocalFrameOn_sheetsFrame f.isFrame) (isTwist_sheetsFrame ht) hU
    refine ⟨s, n, fun v v' h5 => ⟨(h1 v v' h5).1, ?_⟩, h2,
      NetPiece.hasNets (fun a e y => (hφ a e y).trans (hφ' _ _ y).symm) h1, h3, h4⟩
    exact NetPiece.hasNetSign (fun a e y => (hφ a e y).trans (hφ' _ _ y).symm) (h1 v v' h5).2
  have h0 : ∀ y (a : ι y × ℤˣ), A (d₀ y (a.1, 1)) = A (d₀ y a) ∧
      c (d₀ y (a.1, 1)) = c (d₀ y a) := by
    rintro y ⟨a, s⟩
    rcases Int.units_eq_one_or s with rfl | rfl
    exacts [⟨rfl, rfl⟩, ⟨(hA₀ y a).symm, (hc₀ y a).symm⟩]
  have h0' : ∀ k (s : ℤˣ), A (d k 1) = A (d k s) ∧ c (d k 1) = c (d k s) := fun k s => by
    rcases Int.units_eq_one_or s with rfl | rfl
    exacts [⟨rfl, rfl⟩, ⟨(hA k).symm, (hc k).symm⟩]
  obtain ⟨δ', ζ, hζ, hs, hδ'⟩ := SolvedChain.exists_signs_mul_eq (A := A) (c := c) hT hor
    (fun y => by
      rw [← funext fun e => (h0 y (η y e)).1, ← funext fun e => (h0 y (η y e)).2]
      exact (ho y).hasEnds) hpr
    (fun k => by
      rw [← funext fun s => (h0' k s).1, ← funext fun s => (h0' k s).2]
      exact (hp k).hasEnds) hqr (fun b => (hq b).hasEnds) τ hτ hU hJ fun y m k b hb hb' => by
      obtain ⟨s, n, -, -, h1, -⟩ := key y m k b hb hb'
      exact h1
  refine ⟨fun k z => δ' ⟨k, z⟩, fun y v => ζ ⟨y, v⟩, hδ', hζ, fun y =>
    ⟨2 * Nat.card (signFunctions N) ^ Fintype.card (ι y) /
      Nat.card (signFunctions (o y).half.toPiece), fun w hw hwb => ?_⟩⟩
  have hn : (-1 : ℤˣ) ≠ 1 := by decide
  choose P hP hP' hPw using fun a => isWalk_ofFn.1 ((List.ofFn_get (w a)).symm ▸ hw a)
  let m := fun a => (w a).length
  let k : (Σ a, Fin (m a)) → κ := fun a => (w a.1).get a.2
  let b : (Σ a, Fin (m a + 1)) → D := fun a => P a.1 a.2
  have hb : ∀ e, b (chainJoint (η y) m ⟨none, e⟩).1 = d₀ y (η y e) := fun e => by
    obtain ⟨⟨a, s⟩, rfl⟩ := (η y).symm.surjective e
    change b (outerTube m _).1 = _
    rw [(η y).apply_symm_apply]
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact hP a
    · exact hP' a
  have hb' : ∀ a (s : ℤˣ), b (chainJoint (η y) m ⟨some a, s⟩).1 = d (k a) s := fun a s => by
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact (hPw a.1 a.2).1.symm
    · exact (hPw a.1 a.2).2.symm
  obtain ⟨s, n, h1, h2, -, h3, h4⟩ := key y m k b hb hb'
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have := finite_signFunctions N
  have h5 : 0 < 2 * Nat.card (signFunctions N) ^ Fintype.card (ι y) :=
    Nat.mul_pos two_pos (pow_pos Nat.card_pos _)
  have h6 : 0 < Nat.card (signFunctions (o y).half.toPiece) :=
    Nat.pos_of_ne_zero fun h => h5.ne' (by rw [← h3, h, mul_zero])
  rw [Nat.div_eq_of_eq_mul_left h6 h3.symm]
  refine ⟨h3, fun l l₁ hl hll₁ hls hle => ?_⟩
  rw [h4 l l₁ hl hll₁ hls hle]
  refine congrArg _ (congrArg _ ((NetPiece.sum_chain_eq (o := o y) (p := fun a => p (k a))
    (q := fun r => t (b r)) (k := fun r => τ (b r)) (fun r c => hτ _ _)
    (δ := fun v => (ζ ⟨y, v⟩ : ℤ)) (ε := fun a z => (δ' ⟨k a, z⟩ : ℤ)) (fun v v' hv => ?_) h2
    fun v => HasTrivialEnds (o y).half.toPiece.frame pairTwist (o y).half.time
      ((o y).value v).1).trans (Finset.sum_congr rfl fun v _ => ?_)))
  · let C : SolvedChain (η y) (o y) p t (d₀ y) d := ⟨m, k, b, v, v', hb, hb', hv⟩
    have h7 := hs y C (fun a => ?_) _ (h1 v v' hv).2
    · rw [h7]
      push_cast
      rfl
    · let P' : (Σ a, Fin (m a + 1)) → D × K := fun r => (b r, (τ (b r)).symm (v' r))
      have h8 : ∀ r s, (t (b r)).point (v' r) s = (P' r).2 := fun r s => by
        conv_lhs => rw [← (τ (b r)).apply_symm_apply (v' r)]
        exact congrFun (hτ _ _) s
      have h9 : ∀ i (s : ℤˣ), SolvedChain.point p d ⟨k ⟨a.1, i⟩, v (some ⟨a.1, i⟩)⟩ s =
          P' (chainJoint (η y) m ⟨some ⟨a.1, i⟩, s⟩).1 := fun i s =>
        Prod.ext (hb' ⟨a.1, i⟩ s).symm ((hv (some ⟨a.1, i⟩) s).trans (h8 _ _))
      refine hwb a.1 (List.ofFn fun i => ⟨k ⟨a.1, i⟩, v (some ⟨a.1, i⟩)⟩) _ _ ?_
        (isWalk_ofFn.2 ⟨fun i => P' ⟨a.1, i⟩, rfl, rfl, fun i => ⟨h9 i 1, h9 i (-1)⟩⟩) _
        (List.mem_ofFn.2 ⟨a.2, rfl⟩)
      rw [List.map_ofFn]
      exact List.ofFn_get (w a.1)
  · refine congrArg _ (Finset.prod_congr rfl fun a _ => ?_)
    have h7 := congrArg (List.map fun k => letterMatrix (p k).point fun z => (δ' ⟨k, z⟩ : ℤ))
      (List.ofFn_get (w a))
    rw [List.map_ofFn] at h7
    exact congrArg (fun l : List (Matrix K K ℤ) => l.prod _ _) h7

end FurtherProofs.PropertyP
