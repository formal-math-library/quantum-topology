/-
Letters from models of their solutions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TurnedLetters
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Proofs.LineQuiet
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ConstantEnd
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ListedPiece
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.Proofs.ConstantEnds

/-!
# Letters from models

A tube over the neck of genus two has one insertion, and the terms at its ends are opposite.  Let
the charges of the solutions be twice natural numbers.  Then a solution at which the insertion holds
has index at least two, and those of index two are in the classes of models, which are constant at
both ends.  So lists of the solutions in these classes give a piece of a net with the same signs.

## Main results

* `FurtherProofs.PropertyP.two_le_index`: the index of a solution with an insertion.
* `FurtherProofs.PropertyP.TwistedHalf.IsTube.exists_isRegular_hasSigns`: the piece of a net.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Filter Function MeasureTheory
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (Form OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- **The index of a solution with an insertion** is at least two. If it is two, then the critical
points are those of a letter, and the charge `n` is given by the signs. -/
theorem two_le_index {p q : Fin 3 → ℤˣ} {σ : ℤˣ} {n : ℕ} (hn : Even n ↔ p 2 = q 2)
    (h0 : n = 0 → p = q ∧ p 0 = -σ ∧ p 1 = -σ) :
    2 ≤ (4 * n + Finset.card {k : Fin 2 | q (![1, 0] k) = -σ} -
      Finset.card {k : Fin 2 | p (![1, 0] k) = σ} : ℤ) ∧
    ((4 * n + Finset.card {k : Fin 2 | q (![1, 0] k) = -σ} -
      Finset.card {k : Fin 2 | p (![1, 0] k) = σ} : ℤ) = 2 →
        p 1 = p 0 ∧ q = nextSigns σ (-σ) p ∧ n = if p 0 = σ then 1 else 0) := by
  have h1 : Finset.card {k : Fin 2 | p (![1, 0] k) = σ} ≤ 2 := Finset.card_le_univ _
  have h2 : ∀ (p : Fin 3 → ℤˣ) (σ : ℤˣ), p 0 = -σ → p 1 = -σ →
      Finset.card {k : Fin 2 | p (![1, 0] k) = -σ} = 2 ∧
        Finset.card {k : Fin 2 | p (![1, 0] k) = σ} = 0 ∧ p = nextSigns σ (-σ) p ∧ p 0 ≠ σ := by
    decide
  have h3 : ∀ (p q : Fin 3 → ℤˣ) (σ : ℤˣ), p 2 ≠ q 2 →
      Finset.card {k : Fin 2 | q (![1, 0] k) = -σ} = 0 →
        Finset.card {k : Fin 2 | p (![1, 0] k) = σ} = 2 →
          p 1 = p 0 ∧ q = nextSigns σ (-σ) p ∧ p 0 = σ := by
    decide
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · obtain ⟨rfl, h4, h5⟩ := h0 rfl
    obtain ⟨h6, h7, h8, h9⟩ := h2 p σ h4 h5
    exact ⟨by omega, fun _ => ⟨by rw [h4, h5], h8, (if_neg h9).symm⟩⟩
  · refine ⟨by omega, fun h => ?_⟩
    obtain rfl : n = 1 := by omega
    obtain ⟨h4, h5, h6⟩ := h3 p q σ (fun h => by simpa using hn.2 h) (by omega) (by omega)
    exact ⟨h4, h5, (if_pos h6).symm⟩

section Same

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] [Fintype G]
  {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ} {P P' : Perturbation (I := I) e q}
  {ι κ Φ α : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  {C : Insertions e G ι κ Φ} {A₀ : Fin 4 → M → ℍ[ℝ]} {B : α → Fin 4 → M → ℍ[ℝ]} {y : α → ι → M}
  {ε : α → ℤ}

/-- Complete lists only depend on the values of the perturbation. -/
private theorem IsSignedList.congr_perturbation (hs : IsSignedList he P C A₀ B y ε)
    (h : ∀ {A : Fin 4 → M → ℍ[ℝ]}, IsConnection I q A → P'.toFun A = P.toFun A)
    (ht : IsTwist e q) {K₀ : ℝ≥0} (hK₀ : IsEmbedded he q K₀)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    (hm : ∀ k, MemLp (deformationPotential he (B k)) ⊤ (frameVolume e)) :
    IsSignedList he P' C A₀ B y ε := by
  have hA := fun k => (hs.mem k).1.1.isConnection
  have h1 : ∀ k {D l}, IsInsertionLinearization P' C (B k) (y k) D l →
      IsInsertionLinearization P C (B k) (y k) D l := fun k D l hl =>
    ⟨(isLinearization_congr h ht hK₀ hd (hA k) (hm k)).1 hl.1, hl.2⟩
  exact ⟨fun k => ⟨⟨(isSolution_congr h).2 (hs.mem k).1.1, (hs.mem k).1.2⟩, (hs.mem k).2⟩,
    fun k => (isRegularInsertion_congr h ht hK₀ hd (hA k) (hm k)).2 (hs.isRegularInsertion k),
    fun hz => hs.existsUnique ⟨⟨(isSolution_congr h).1 hz.1.1, hz.1.2⟩, hz.2⟩,
    fun k m D D' l l' hl hl' => hs.relSign_eq k m (h1 k hl) (h1 m hl')⟩

end Same

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  [MulAction (Fin 2 → ℤˣ) N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
  [MulAction (Fin 2 → ℤˣ) M] {o₁ : Manifold.Orientation (𝓡 3) M} {g : OrientedFrame o₁}
  {ht : IsTwist f.toFun pairTwist} {V : Set N}
  {K₀ : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
    ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))} {δ : ℝ}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]} {B : M → Matrix (Fin 4) (Fin 4) ℝ}
  {b : M → ℍ[ℝ]} {φ : ℤˣ → N → M} {R : TwistedHalf g.toFun B b} {τ : R.toPiece → ℝ}
  {j : OpenPartialHomeomorph (ℝ × N) R.toPiece} [MeasurableSpace R.toPiece] [BorelSpace R.toPiece]
  {σ : ℤˣ} {κ₀ : Type*} [Finite κ₀] {Ψ : κ₀ → TorusColumn (𝓡 3) N (Fin 2 → ℤˣ)}
  {T : ℤˣ → NeckTerm f.isFrame (Fin 3 → ℤˣ)} {S : SliceTerm g.isFrame pairTwist}
  {X : (ℤˣ → Fin 3 → ℤˣ) → Fin 3 → M → ℍ[ℝ]} {P : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist}
  {l : List (Place R.toPiece)} [Unique (Fin l.length)] {ν : Type} [Fintype ν]
  {C : Insertions R.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) ν ℂ}
  {a : (Fin 3 → ℤˣ) → ℤ}

omit [T2Space N] [CompactSpace N] in
/-- The levels of the critical points at both ends. -/
private theorem HasSignLevels.sum_level (hT : HasSignLevels T) (k : ℤˣ → Fin 3 → ℤˣ) :
    ∑ s : ℤˣ, (((-s : ℤˣ) : ℤ) : ℝ) * (T (s * σ)).level (k s) =
      Finset.card {m : Fin 2 | k (-1) (![1, 0] m) = -σ} -
        Finset.card {m : Fin 2 | k 1 (![1, 0] m) = σ} := by
  obtain ⟨c₀, hc₀⟩ := hT.exists_level_eq
  rw [UnitsInt.univ, Finset.sum_pair (by decide)]
  simp only [hc₀, one_mul, neg_mul, neg_neg]
  push_cast
  ring

theorem TwistedHalf.IsTube.exists_isRegular_hasSigns [ConnectedSpace N]
    (h : R.IsTube f.toFun A c φ τ j)
    (ht₁ : IsTwist g.toFun pairTwist) (hB : ∀ (s : ℤˣ) y, B (φ s y) = -((s : ℤ) : ℝ) • A y)
    (hφ : ∀ s : ℤˣ, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ)
      (fun i y => (((-s : ℤˣ) : ℤ) : ℝ) • f.toFun i y) g.toFun (φ s))
    (hΨ : IsColumnSystem V Ψ) (hV : IsOpen V)
    (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V) (hK₀ : K₀ ∈ symmOps _)
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    (hu : ∑ s, SliceTerm.signFlow ht K₀ δ (-s) - (R.degree δ : ℝ) = 0) (hT : HasSignLevels T)
    (hTr : ∀ s, (T s).IsRegular ht V K₀)
    (hX : S.IsNeckSystem (⋃ e, φ e '' V) X
      (fun k => ∑ s : ℤˣ, (((-s : ℤˣ) : ℤ) : ℝ) * (T (s * σ)).level (k s)))
    (hSl : S.IsLoopSum ht₁ (⋃ e, φ e '' V))
    (hSf : ∀ D e i y, S.toFun D i (φ e y) =
      (T (e * σ)).term.toFun (fun i y => (((-e : ℤˣ) : ℤ) : ℝ) • D i (φ e y)) i y)
    (hSd : ∀ D d e i y, S.deriv D d i (φ e y) =
      (T (e * σ)).term.deriv (fun i y => (((-e : ℤˣ) : ℤ) : ℝ) • D i (φ e y))
        (fun i y => (((-e : ℤˣ) : ℤ) : ℝ) • d i (φ e y)) i y)
    (hXφ : ∀ k e i y, X k i (φ e y) = (((-e : ℤˣ) : ℤ) : ℝ) • (T (e * σ)).point (k e) i y)
    (hP : (R.later 0).IsStartTerm S (⋃ e, φ e '' V) P)
    (hC : C.IsAdmissible P) (hCl : C.IsAt l) (hCb : ∀ i, C.base i ∈ C.region i)
    (hCr : ∀ i k, (C.path i k).RunsIn (C.region i)) (hCT : ∀ i, ∀ z ∈ C.region i, R.neckTime z < 2)
    -- charges
    (hch : ∀ {D k}, IsSolution R.toPiece.isLocalFrameOn P D →
      IsAsymptotic pairTwist g.isFrame B R.neck D (X k) →
        ∃ n : ℕ, charge R.toPiece.isLocalFrameOn D = 2 * n ∧ (Even n ↔ k 1 2 = k (-1) 2) ∧
          ∀ z, (∀ i, z i ∈ C.domain i) → C.value pairTwist D z = 0 → n = 0 →
            k 1 = k (-1) ∧ k 1 0 = -σ ∧ k 1 1 = -σ)
    -- models
    (hM : ∀ s : Fin 3 → ℤˣ, s 1 = s 0 → ∃ (Q : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist)
      (A₀ : Fin 4 → R.toPiece → ℍ[ℝ]) (y : ℤˣ → Form N) (α : Type) (_ : Fintype α) (_ : Nonempty α)
      (D : α → Fin 4 → R.toPiece → ℍ[ℝ]) (p : α → Fin l.length → R.toPiece) (η : α → ℤ),
      (∀ {A}, IsConnection (𝓡 4) pairTwist A → P.toFun A = Q.toFun A) ∧
      IsConnection (𝓡 4) pairTwist A₀ ∧
      charge R.toPiece.isLocalFrameOn A₀ = 2 * (if s 0 = σ then 1 else 0 : ℕ) ∧
      (∀ u : ℤˣ, ∀ᶠ t in atTop, IsConstantAt A j A₀ (y u) (-((u : ℤ) : ℝ) * t)) ∧
      (∀ u : ℤˣ, IsGaugeEquivalent f.toFun pairTwist (y u)
        ((T (u * σ)).point (if u = 1 then s else nextSigns σ (-σ) s))) ∧
      IsSignedList R.toPiece.isLocalFrameOn Q C A₀ D p η ∧ ∑ k, η k = a s) :
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (P : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist)
        (C : Insertions R.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) (Fin n) ℂ) (Z : Type)
        (_ : Fintype Z) (k : Z → ℤˣ → Fin 3 → ℤˣ)
        (z : Z → (Fin 4 → R.toPiece → ℍ[ℝ]) × (Fin l.length → R.toPiece))
        (ξ : Z → Fin 4 → R.toPiece → ℍ[ℝ]) (v : Z → M → ℍ[ℝ]) (η : Z → ℤ),
        (R.netPiece g.isFrame φ P C k z ξ v).HasSigns η ∧
        (∀ q, q 1 = q 0 → ∑ u with k u 1 = q, η u = a q) ∧ ∃ b₀ : ℝ≥0, ∀ r ≥ b₀,
        (R.netPiece g.isFrame φ P C k z ξ v).IsRegular r (fun s => -s) (fun s => T (s * σ)) V
          (∑ s, SliceTerm.signFlow ht K₀ δ (-s) - R.degree δ) := by
  have hneg : ∀ s : ℤˣ, -((s : ℤ) : ℝ) = ((-s : ℤˣ) : ℤ) := fun s => by
    rw [Units.val_neg, Int.cast_neg]
  have : PreconnectedSpace R.toPiece := h.isProductPart.preconnectedSpace
  obtain ⟨C₁, hC₁⟩ := R.exists_isSobolevPiece_univ
  have hK := R.isExhaustion.isEmbedded R.toPiece.isLocalFrameOn hC₁ pairTwist
  have hd := denseRange_smoothJet (he := R.toPiece.isLocalFrameOn) R.toPiece.isTwist
    R.toPiece.isTwist.isIsometricAction_twistForm.isTwistedProjection R.isExhaustion
  obtain ⟨N₀, hN₀⟩ := R.exists_structureFunction_le
  choose Q A₀ y α hα hα' D p η hQP h1 h2 h3 h4 h5 h6 using hM
  let k₀ : {s : Fin 3 → ℤˣ // s 1 = s 0} → ℤˣ → Fin 3 → ℤˣ := fun s u =>
    if u = 1 then s else nextSigns σ (-σ) s
  have hinj : Injective k₀ := fun s s' h => Subtype.ext (congrFun h 1)
  choose β hβ hβA using fun s => h.exists_isConstantAt hB (fun s => by simpa only [hneg] using hφ s)
    (h3 s.1 s.2) (h4 s.1 s.2) (Y := X (k₀ s)) fun u i z => by rw [hXφ, hneg]
  have hQ := isEndTerm_later (L := R.later 0) hP.isEndTerm (fun t ht => startCut_eq_one ht) 0
  have hb := fun s => exists_norm_le_of_isConstantAt (h1 s.1 s.2) (hβA s) h.card_eq
  obtain ⟨n₀, hn₀⟩ := hP.exists_isRegular_hasSigns hφ h.bijective_slices (fun _ => hTr _) hK₀ hδ hX
    hSd hXφ h.card_eq hSl hSf hΨ hV hVG hC hCl hCb hCr hCT (fun {D k} hD _ hk => by
      obtain ⟨n, h7, -⟩ := hch hD hk
      have h8 : (Finset.card {m : Fin 2 | k 1 (![1, 0] m) = σ} : ℝ) ≤ 2 :=
        mod_cast Finset.card_le_univ _
      linarith [hT.sum_level (σ := σ) k, n.cast_nonneg (α := ℝ),
        (Finset.card {m : Fin 2 | k (-1) (![1, 0] m) = -σ}).cast_nonneg (α := ℝ)])
    (fun {k b z} hz => by
      obtain ⟨n, h7, h8, h9⟩ := hch hz.1 hz.2.2.1
      have h10 := two_le_index h8 fun hn => h9 z.2 hz.2.2.2.2.1 hz.2.2.2.2.2 hn
      have h11 : 2 * b + ∑ s : ℤˣ, (((-s : ℤˣ) : ℤ) : ℝ) * (T (s * σ)).level (k s) -
          (∑ s, SliceTerm.signFlow ht K₀ δ (-s) - R.degree δ) =
          ((4 * n + Finset.card {m : Fin 2 | k (-1) (![1, 0] m) = -σ} -
            Finset.card {m : Fin 2 | k 1 (![1, 0] m) = σ} : ℤ) : ℝ) := by
        have h12 := hz.2.2.2.1
        simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
        linarith [hT.sum_level (σ := σ) k]
      refine ⟨h11.ge.trans' (mod_cast h10.1), fun h12 => ?_⟩
      obtain ⟨h13, h14, h15⟩ := h10.2 (mod_cast h11.symm.trans h12)
      have h16 : k₀ ⟨k 1, h13⟩ = k := funext fun u => by
        rcases Int.units_eq_one_or u with rfl | rfl
        · exact if_pos rfl
        · exact (if_neg (by decide)).trans h14.symm
      exact ⟨⟨k 1, h13⟩, inClass_of_isConstantAt (L := (R.later 0).later 0) ht₁ hX.isQuietSystem
        (h1 _ h13) (hβ ⟨_, h13⟩) (eventually_isConstantAt_later (eventually_isConstantAt_later
          (hβA ⟨_, h13⟩) 0) 0) h.card_eq hQ hz.1
        ((isAsymptotic_later (L := R.later 0) hz.1.isConnection 0).2
          ((isAsymptotic_later hz.1.isConnection 0).2 (h16.symm ▸ hz.2.2.1)))
        (h7.trans ((congrArg (fun n : ℕ => (2 * n : ℝ)) h15).trans (h2 _ h13).symm))⟩) hb
    (fun s => h1 s.1 s.2) hinj
    (fun s => isAsymptotic_of_isConstantAt ht₁ hX.isQuietSystem (h1 s.1 s.2) (hβ s) (hβA s))
    fun s => ⟨_, _, (h5 s.1 s.2).congr_perturbation (hQP s.1 s.2) R.toPiece.isTwist hK hd
      fun k => by
        have h7 := ((h5 s.1 s.2).mem k).1
        exact memLp_top_deformationPotential (fun i => (h7.1.isConnection i).1.continuous) hN₀
          (h7.2.exists_norm_le_of_bounded (hb s)).choose_spec⟩
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨P', C', z, ξ, w, hsig, hreg⟩ := hn₀ n hn
  refine ⟨P', C', _, inferInstance, _, z, _, _, _, hsig, fun q hq => ?_, hreg⟩
  rw [Finset.sum_filter, Fintype.sum_sigma]
  refine (Fintype.sum_eq_single (⟨q, hq⟩ : {s : Fin 3 → ℤˣ // s 1 = s 0}) fun s hs =>
    Finset.sum_eq_zero fun i _ => if_neg fun h => hs (Subtype.ext h)).trans
      ((Finset.sum_congr rfl fun i _ => if_pos rfl).trans (h6 q hq))

end FurtherProofs.PropertyP
