/-
The number of solutions on spaces with chains of tubes, as a sum of signs.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.ChainPlaces
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ChainNet
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NetDegree

/-!
# Signs for chains of tubes

A twisted space contains necks around surfaces of genus two, with several parallel copies of the
surface in each.  The number of solutions is the sum of signs over all families of solutions on the
rest of the space and on tubes with one copy of the surface each, which have the same limits.

## Main result

* `FurtherProofs.PropertyP.SurfaceNeck.IsCylinder.exists_forall_number_eq`
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate NNReal
open Set Function Manifold Filter
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- Connections on halves without torus ends have trivial torus ends. -/
theorem TwistedHalf.hasTrivialEnds_of_card_eq_zero {E' H' N : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N]
    [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace J y}
    {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]} {L : TwistedHalf f A c}
    [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] (hL : L.card = 0)
    (B : Fin 4 → L.toPiece → ℍ[ℝ]) : HasTrivialEnds L.toPiece.frame pairTwist L.time B := by
  have h : {x | 0 < L.time x} = ∅ := eq_empty_of_forall_notMem fun x hx => by
    obtain ⟨n, -⟩ := L.exists_toFun_eq x hx
    exact (Fin.cast hL n).elim0
  refine ⟨1, 0, fun x hx => (h.subset hx).elim, ?_, 0, fun x hx => (h.subset hx).elim⟩
  rw [h, MeasureTheory.Measure.restrict_empty]
  exact MeasureTheory.memLp_measure_zero

variable {ϑ N K Q ι E : Type} {m : ι → ℕ} [Fintype ϑ] [Fintype K] [Fintype ι] [DecidableEq ι]
  [Fintype E] [DecidableEq E] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [MulAction (Fin 2 → ℤˣ) N] [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [T2Space N]
  [MeasurableSpace N] [BorelSpace N] {o₁ : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o₁}
  [TopologicalSpace Q] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q] [MulAction (Fin 2 → ℤˣ) Q]
  {f₁ : Fin 3 → (y : Q) → TangentSpace (𝓡 3) y} {A : Q → Matrix (Fin 4) (Fin 4) ℝ} {c : Q → ℍ[ℝ]}
  {π : ι → N → Q} {η : E ≃ ι × ℤˣ} {o : NetPiece ϑ N E K}
  {p : (Σ a, Fin (m a)) → NetPiece ϑ N ℤˣ K} {q : (Σ a, Fin (m a + 1)) → NetPiece ϑ N ℤˣ K}
  {T : (Σ a, Fin (m a + 1)) → NeckTerm f.isFrame K} {V : Set N}
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) S]
  [MulAction (Fin 2 → ℤˣ) S] [IsManifold (𝓡 3) ∞ S] [MeasurableSpace S] [BorelSpace S] [T2Space S]
  [CompactSpace S] [Nonempty S] {F : Fin 3 → (y : S) → TangentSpace (𝓡 3) y}
  {B : S → Matrix (Fin 4) (Fin 4) ℝ} {b : S → ℍ[ℝ]} {L : TwistedHalf F B b}
  {R : TwistedHalf (fun i y => -F i y) (fun y => -B y) b}
  {φ : ∀ a, (NetPiece.chain o p a).slices → S}
  {j : ∀ a, (NetPiece.chain o p a).half.toPiece → L.toPiece} {φ' : ∀ r, (q r).slices → S}
  {j' : ∀ r, (q r).half.toPiece → R.toPiece} {r r' : ℝ≥0} {ht : IsTwist f.toFun pairTwist} {δ : ℝ}
  {M : SurfaceNeck} {Φ : ℝ × N → M.piece} {X : TwistedSpace} {e : ι → M.piece → X.toPiece}
  {φ₁ : ℤˣ → Q → o.slices} {Ψ : ℝ × Q → X.toPiece} {g : o.half.toPiece → X.toPiece} {ε : ℤˣ}

open scoped Classical in
/-- **The number of solutions on a space with necks of genus two** `e a`, which contain `m a` copies
of the surface each.  The half `o` is the rest of the space.  The sign `s v v'` of a family of
solutions is that of the solution which is glued from them. -/
theorem SurfaceNeck.IsCylinder.exists_forall_number_eq (hM : M.IsCylinder Φ f.toFun)
    (hL : L.IsSum (fun a => (NetPiece.chain o p a).half) φ j)
    (hR : R.IsSum (fun r => (q r).half) φ' j')
    (hφ : ∀ a e y, φ a ((NetPiece.chain o p a).copy e y) =
      φ' (chainJoint η m ⟨a, e⟩).1 ((q _).copy (chainJoint η m ⟨a, e⟩).2 y))
    -- the space and its necks
    (hX : X.IsConnected) (he : ∀ a, Piece.IsPart (e a))
    (hed : Pairwise (Disjoint on fun a => range (e a)))
    (hπ : ∀ a, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ) f.toFun f₁ (π a))
    (hπb : Bijective fun p : ι × N => π p.1 p.2) (hΨ : ∀ t a y, Ψ (t, π a y) = e a (Φ (t, y)))
    (h : o.half.IsRest f₁ A c φ₁ X Ψ g ε)
    (hφ₁ : ∀ e y, φ₁ (η e).2 (π (η e).1 y) = o.copy e y)
    (ho : o.HasEnds f.toFun (fun e => (η e).2) (fun e y => A (π (η e).1 y))
      fun e y => c (π (η e).1 y))
    (ho' : ∀ l ∈ o.places, l.region ⊆ {x | o.half.neckTime x < 1 / 2})
    (hp : ∀ a, (p a).IsTube f.toFun (fun y => A (π a.1 y)) (fun y => c (π a.1 y))
      [fun z => conj (M.plane (Φ z)) + 1])
    (hq : ∀ r, (q r).IsTube f.toFun (fun y => A (π r.1 y)) (fun y => c (π r.1 y)) [])
    -- the data
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    (G : ℤˣ → ℝ)
    (hpr : ∀ a, (NetPiece.chain o p a).IsRegular r (fun e => (chainJoint η m ⟨a, e⟩).2)
      (fun e => T (chainJoint η m ⟨a, e⟩).1) V
      (∑ e, G (chainJoint η m ⟨a, e⟩).2 - (NetPiece.chain o p a).half.degree δ))
    (hqr : ∀ r, (q r).IsRegular r' (fun s => -s) (fun _ => T r) V
      (-∑ s, G s - (q r).half.degree (-δ)))
    (hF : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ F univ) (hFt : IsTwist F pairTwist)
    {U : Ultrafilter ℝ} (hU : (U : Filter ℝ) ≤ atTop) :
    ∃ (s : (∀ a, (NetPiece.chain o p a).solutions) → (∀ r, (q r).solutions) → ℤ) (d : ℕ),
      (∀ v v', (∀ a e, (NetPiece.chain o p a).point (v a) e =
          (q _).point (v' (chainJoint η m ⟨a, e⟩).1) (chainJoint η m ⟨a, e⟩).2) →
        (s v v' = 1 ∨ s v v' = -1) ∧
        ∃ (L' : SolvedHalf ϑ F B b) (R' : SolvedHalf ϑ (fun i y => -F i y) (fun y => -B y) b)
          (j : _) (g : _) (j' : _) (g' : _),
          L'.IsSum (fun a => (NetPiece.chain o p a).solved r (v a)) φ j g ∧
          R'.IsSum (fun r => (q r).solved r' (v' r)) φ' j' g' ∧
          (∃ (hF : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ F univ)
            (Q : SliceTerm hF pairTwist) (V : Set S), L'.IsRegular Q V) ∧
          (∃ (hF : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun i y => -F i y) univ)
            (Q : SliceTerm hF pairTwist) (V : Set S), R'.IsRegular Q V) ∧ L'.Glues R' ∧
          SolvedHalf.HasSign U L' R' (s v v')) ∧
      (∀ v v', (∃ a e, (NetPiece.chain o p a).point (v a) e ≠
          (q _).point (v' (chainJoint η m ⟨a, e⟩).1) (chainJoint η m ⟨a, e⟩).2) → s v v' = 0) ∧
      d * Nat.card (signFunctions o.half.toPiece) =
        2 * Nat.card (signFunctions N) ^ Fintype.card ι ∧
      ∀ l l₁ : List (Place X.toPiece), List.Forall₂ (Place.IsImage g) o.places l₁ →
        List.Forall₂ (fun p p' => p.zeros = p'.zeros ∧ p.IsMove p') l l₁ → IsSeparated l →
        (∀ p ∈ l, ∀ a, Disjoint p.zeros (range (e a))) →
        number X (M.allPlaces he m ++ l) = ε * (d * ∑ v with
          HasTrivialEnds o.half.toPiece.frame pairTwist o.half.time (o.value (v none)).1,
          ∑ v', s v v') := by
  have hs : (-1 : ℤˣ) ≠ 1 := by decide
  have key : ∀ a e z, chainJoint η m ⟨a, e⟩ = z → ∀ y,
      φ' z.1 ((q z.1).copy z.2 y) = φ a ((NetPiece.chain o p a).copy e y) := by
    rintro a e _ rfl y
    exact (hφ a e y).symm
  choose τ w hw hwl using fun a => (hp a).exists_isTube
  choose τ' w' hw' hwl' using fun r => (hq r).exists_isTube
  have h0 : ∀ a s y, φ₁ s (π a y) = o.copy (η.symm (a, s)) y := fun a s y => by
    rw [← hφ₁, η.apply_symm_apply]
  have h1 : ∀ a y, φ' ⟨a, 0⟩ ((q _).copy 1 y) = φ none (φ₁ 1 (π a y)) := fun a y => by
    rw [h0]
    exact key none (η.symm (a, 1)) (⟨a, 0⟩, 1)
      ((congrArg (outerTube m) (η.apply_symm_apply (a, 1))).trans (by simp [outerTube])) y
  have h2 : ∀ a y, φ' ⟨a, Fin.last _⟩ ((q _).copy (-1) y) = φ none (φ₁ (-1) (π a y)) :=
    fun a y => by
      rw [h0]
      exact key none (η.symm (a, -1)) (⟨a, Fin.last _⟩, -1)
        ((congrArg (outerTube m) (η.apply_symm_apply (a, -1))).trans (by simp [outerTube, hs])) y
  have h3 : ∀ a i y, φ' ⟨a, i.castSucc⟩ ((q _).copy (-1) y) =
      φ (some ⟨a, i⟩) ((p ⟨a, i⟩).copy 1 y) := fun a i y =>
    key (some ⟨a, i⟩) (1 : ℤˣ) (⟨a, i.castSucc⟩, -1) (by simp [chainJoint, chainTube]) y
  have h4 : ∀ a i y, φ' ⟨a, i.succ⟩ ((q _).copy 1 y) =
      φ (some ⟨a, i⟩) ((p ⟨a, i⟩).copy (-1) y) := fun a i y =>
    key (some ⟨a, i⟩) (-1 : ℤˣ) (⟨a, i.succ⟩, 1) (by simp [chainJoint, chainTube, hs]) y
  obtain ⟨Z, i, k, hZ⟩ := L.exists_isUnion R (le_refl (1 : ℝ))
  have hZc := (hL.exists_number_rest hR hπ (hπb.comp (Equiv.sigmaEquivProd ι N).bijective) hw hw'
    h1 h2 h3 h4 hX h hZ).1
  have hpe : ∀ a, (NetPiece.chain o p a).HasEnds f.toFun (fun e => (chainJoint η m ⟨a, e⟩).2)
      (fun e y => A (π (chainJoint η m ⟨a, e⟩).1.1 y))
      fun e y => c (π (chainJoint η m ⟨a, e⟩).1.1 y)
    | none => ho
    | some a => (hp a).hasEnds
  have hi := NetPiece.hasUnionIndex (μ := chainJoint η m) (A := fun r y => A (π r.1 y))
    (c := fun r y => c (π r.1 y)) hL hR hpe (fun r => (hq r).hasEnds) hF hδ G r r'
  have hql : ∀ r, (q r).places = [] := fun r => List.forall₂_nil_left_iff.1 (hwl' r)
  have hpl : ∀ a, ∃ l, (p a).places = [l] ∧ l.region = w a '' {z | z.1 ∈ Ioo (-1) 1} ∧
      ∀ z, l.toFun (w a z) = conj (M.plane (Φ z)) + 1 := fun a => by
    obtain ⟨l, l', hl, hl', hll'⟩ := List.forall₂_cons_left_iff.1 (hwl a)
    exact ⟨l, hll'.trans (congrArg _ (List.forall₂_nil_left_iff.1 hl')), hl⟩
  have hN : ∀ a, ∀ l ∈ (NetPiece.chain o p a).places,
      l.region ⊆ {x | (NetPiece.chain o p a).half.neckTime x < 1 / 2}
    | none => ho'
    | some a => fun l hl => by
      obtain ⟨l', hl', hlr, -⟩ := hpl a
      obtain rfl : l = l' := List.mem_singleton.1 (hl' ▸ hl)
      rw [hlr]
      rintro _ ⟨z, hz, rfl⟩
      have h5 := abs_lt.2 hz
      refine ((hw a).neckTime_coord _ _).trans_lt ?_
      rw [lineEndTime_lt_iff (by norm_num)]
      linarith
  obtain ⟨s, d, h5, h6, hd, h7⟩ := NetPiece.exists_forall_number_eq (μ := chainJoint η m) (T := T)
    hL hR (fun r => (hq r).hasEnds.bijective) hφ (fun _ _ => rfl) hpr hqr hF hFt hZ hZc hi
    (fun a l hl x hx => lt_trans (b := (1 / 2 : ℝ)) (hN a l hl hx) (by norm_num))
    (fun r l hl => by simp [hql] at hl) hU
  refine ⟨s, d, h5, h6, ?_, fun l l₁ hl₁ hll₁ hl hle => ?_⟩
  · have h8 : ∀ r, Nat.card (signFunctions (q r).slices) = Nat.card (signFunctions N) ^ 2 :=
      fun r => by
        have h9 := fun s => ((hq r).hasEnds.isFrameEmbedding s)
        rw [card_signFunctions_sigma (M := fun _ : ℤˣ => N) (j := (q r).copy) (fun s =>
          .of_continuous_injective_isOpenMap (h9 s).isLocalDiffeomorph.contMDiff.continuous
            (h9 s).injective (h9 s).isLocalDiffeomorph.isOpenMap)
          ((hq r).hasEnds.bijective.comp (Equiv.sigmaEquivProd _ _).bijective)
          fun s g y => (h9 s).map_smul g y]
        simp
    have h10 := fun a => (hw a).card_signFunctions
    have h11 := fun r => (hw' r).card_signFunctions
    simp only [hR.card_signFunctions_slice, Fintype.prod_option] at hd
    change d * (Nat.card (signFunctions o.half.toPiece) *
      ∏ a, Nat.card (signFunctions (p a).half.toPiece)) * _ = _ at hd
    have h12 : Fintype.card (Σ a, Fin (m a + 1)) =
        Fintype.card (Σ a, Fin (m a)) + Fintype.card ι := by
      simp [Finset.sum_add_distrib]
    have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
    have := finite_signFunctions N
    have h13 : 0 < Nat.card (signFunctions N) := Nat.card_pos
    simp only [h8, h10, h11, Finset.prod_const, Finset.card_univ, h12] at hd
    refine Nat.eq_of_mul_eq_mul_right (pow_pos h13 (Fintype.card (Σ a, Fin (m a)) +
      (Fintype.card (Σ a, Fin (m a)) + Fintype.card ι))) (Eq.trans ?_ (hd.trans ?_)) <;> ring
  · obtain ⟨-, n, n₀, hn, hn₀, hns, hnX⟩ := hM.exists_number_chain
      (l := fun a => (NetPiece.chain o p a).places) hL hR hπ hπb hw hw' h1 h2 h3 h4 hX h hZ he hed
      hΨ (fun a => have ⟨l, h, h', h''⟩ := hpl a; ⟨l, h, h', fun t y => h'' (t, y)⟩) ho' hl₁ hll₁
      hl hle
    have h8 := fun a => TwistedHalf.hasTrivialEnds_of_card_eq_zero (hw a).card_eq
    have h9 := fun r => TwistedHalf.hasTrivialEnds_of_card_eq_zero (hw' r).card_eq
    rw [hnX, h7 Z i k 1 hZ n (fun _ => []) n₀ hn (fun r => hql r ▸ .nil) (by simp [hn₀]) hns]
    refine congrArg _ (congrArg _ (Finset.sum_congr (Finset.filter_congr fun v _ =>
      Option.forall.trans (and_iff_left fun a => h8 a _)) fun v _ => ?_))
    rw [Finset.filter_true_of_mem fun v' _ r => h9 r _]

end FurtherProofs.PropertyP
