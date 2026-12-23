/-
Pieces of nets with given solutions and signs.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CopiesPiece
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LetterSigns
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ListedFamily

/-!
# Pieces of nets with given solutions

Let the slices of a half without torus ends be copies of a three-manifold, and let the solutions of
the smallest index be listed with signs.  Then there are data in general position for which the half
is a piece of a net, and its solutions have these signs.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.later_later`: two later starts of the neck.
* `FurtherProofs.PropertyP.TwistedHalf.hasIndexFormula_copies`: the index formula.
* `FurtherProofs.PropertyP.TwistedHalf.IsStartTerm.exists_isRegular_hasSigns`
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Function
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

section Later

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N] [Nonempty N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- Two later starts of the neck are one. -/
theorem later_later (L : TwistedHalf f A c) (d b : ℝ≥0) :
    (L.later d).later b = L.later (b + 2 + d) := by
  have h1 : ∀ {α : Type _} {p q : α → Prop} (hp : ∃ x, p x) (hq : ∃ x, q x), p = q →
      hp.choose = hq.choose := by
    rintro α p _ hp hq rfl
    rfl
  have h2 : ∀ x, lateTime (lateTime (L.neckTime x - d) - b) =
      lateTime (L.neckTime x - ((b + 2 + d : ℝ≥0) : ℝ)) := fun x => by
    push_cast
    rcases le_total (L.neckTime x - d) 2 with h | h
    · rw [lateTime_of_nonpos (by linarith [lateTime_nonpos h, b.2]),
        lateTime_of_nonpos (by linarith [b.2])]
    · rw [lateTime_of_ge h]
      congr 1
      ring
  unfold later
  congr 1
  · exact funext h2
  · refine h1 _ _ (funext fun n => ?_)
    have h3 : ∀ t y, (L.isProductEnd.exists_later d).choose (t + 2 + b, y) =
        L.neck (t + 2 + ((b + 2 + d : ℝ≥0) : ℝ), y) := fun t y =>
      (L.later_neck d _ y).trans (congrArg (fun s => L.neck (s, y)) (by push_cast; ring))
    simp only [h2, h3]

end Later

variable {N E K M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [MulAction (Fin 2 → ℤˣ) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [Nonempty M] [CompactSpace M]
  [T2Space M] [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
  [T2Space N] [MulAction (Fin 2 → ℤˣ) N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {ht : IsTwist f.toFun pairTwist} {V : Set N}
  {K₀ : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
    ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))}
  [Fintype E] {o₁ : Manifold.Orientation (𝓡 3) M} {g : OrientedFrame o₁}
  {ht₁ : IsTwist g.toFun pairTwist} {φ : E → N → M} {σ : E → ℤˣ} {T : E → NeckTerm f.isFrame K}
  {δ : ℝ} {S : SliceTerm g.isFrame pairTwist} {X : (E → K) → Fin 3 → M → ℍ[ℝ]}
  {A : M → Matrix (Fin 4) (Fin 4) ℝ} {c : M → ℍ[ℝ]} {L : TwistedHalf g.toFun A c}
  [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]

section Index

variable (hφ : ∀ e, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ)
    (fun i y => ((σ e : ℤ) : ℝ) • f.toFun i y) g.toFun (φ e))
  (hb : Bijective fun p : Σ _ : E, N => φ p.1 p.2) (hT : ∀ e, (T e).IsRegular ht V K₀)
  (hK₀ : K₀ ∈ symmOps _)
  (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
    f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
  (hX : S.IsNeckSystem (⋃ e, φ e '' V) X (fun k => ∑ e, ((σ e : ℤ) : ℝ) * (T e).level (k e)))
  (hSd : ∀ D d e i y, S.deriv D d i (φ e y) =
    (T e).term.deriv (fun i y => ((σ e : ℤ) : ℝ) • D i (φ e y))
      (fun i y => ((σ e : ℤ) : ℝ) • d i (φ e y)) i y)
  (hXφ : ∀ k e i y, X k i (φ e y) = ((σ e : ℤ) : ℝ) • (T e).point (k e) i y)
include hφ hb hT hK₀ hδ hX hSd hXφ

/-- **The index formula** on a half whose slices are copies of a three-manifold. -/
theorem hasIndexFormula_copies (ht₁ : IsTwist g.toFun pairTwist) : L.HasIndexFormula S X
    (fun k => ∑ e, ((σ e : ℤ) : ℝ) * (T e).level (k e))
      (∑ e, SliceTerm.signFlow ht K₀ δ (σ e) - L.degree δ) := by
  have h1 : ∀ k, S.HasNoKernel ht₁ (hX.isQuietSystem.isCritical k).1 ∧
      ∑ e, ((σ e : ℤ) : ℝ) * (T e).level (k e) = S.level ht₁ (δ • ContinuousLinearMap.id ℝ _)
        (hX.isQuietSystem.isCritical k).1 + ∑ e, SliceTerm.signFlow ht K₀ δ (σ e) := fun k => by
    simp only [(hT _).level_eq]
    exact SliceTerm.sum_level_copies hφ hb hSd (hXφ k) _ (fun e => (hT e).hasNoKernel (k e)) hδ hK₀
  intro b P B k D hP hB hB' hk hD
  obtain ⟨h2, h3⟩ := L.hasIndexFormula
    (SliceTerm.injective_sliceOperator_copies (ht₁ := ht₁) hφ hb hδ) hX.isQuietSystem
    (fun k => (h1 k).1) hP hB hB' hk hD
  refine ⟨h2, h3.trans ?_⟩
  beta_reduce
  rw [(h1 k).2]
  ring

variable {κ : Type*} [Finite κ] {Ψ : κ → TorusColumn (𝓡 3) N (Fin 2 → ℤˣ)} [Finite K] {d : ℝ≥0}
  {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist} {l : List (Place L.toPiece)}
  [Unique (Fin l.length)] {ϑ : Type} [Fintype ϑ]
  {C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) ϑ ℂ} {β : Type} {α : β → Type}
  [Fintype β] [∀ j, Fintype (α j)] [∀ j, Nonempty (α j)] {A₀ : β → Fin 4 → L.toPiece → ℍ[ℝ]}
  {ε : ∀ j, α j → ℤ} {k₀ : β → E → K} [PreconnectedSpace L.toPiece]

/-- **Pieces of nets with given solutions and signs.**  If the solutions of the smallest index are
listed with the signs `ε j` in the classes of the connections `A₀ j`, whose limits `k₀ j` are
different, then there are data in general position for which the half is a regular piece of a net
with these limits and signs. -/
theorem IsStartTerm.exists_isRegular_hasSigns
    (hP : (L.later d).IsStartTerm S (⋃ e, φ e '' V) P) (h0 : L.card = 0)
    (hSl : S.IsLoopSum ht₁ (⋃ e, φ e '' V))
    (hSf : ∀ D e i y, S.toFun D i (φ e y) =
      (T e).term.toFun (fun i y => ((σ e : ℤ) : ℝ) • D i (φ e y)) i y)
    (hΨ : IsColumnSystem V Ψ) (hV : IsOpen V) (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V)
    (hC : C.IsAdmissible P) (hCl : C.IsAt l) (hCb : ∀ i, C.base i ∈ C.region i)
    (hCr : ∀ i k, (C.path i k).RunsIn (C.region i)) {T₀ : ℝ}
    (hCT : ∀ i, ∀ y ∈ C.region i, L.neckTime y < T₀)
    (h4 : ∀ {B k}, IsSolution L.toPiece.isLocalFrameOn P B → (∃ b, ∀ i y, ‖B i y‖ ≤ b) →
      IsAsymptotic pairTwist g.isFrame A L.neck B (X k) →
        -4 ≤ 2 * charge L.toPiece.isLocalFrameOn B +
          ∑ e, ((σ e : ℤ) : ℝ) * (T e).level (k e) -
            (∑ e, SliceTerm.signFlow ht K₀ δ (σ e) - L.degree δ))
    (h2 : ∀ {k b z},
      z ∈ insertionsToward L.toPiece.isLocalFrameOn P g.isFrame A L.neck C (X k) b →
        2 ≤ 2 * b + ∑ e, ((σ e : ℤ) : ℝ) * (T e).level (k e) -
          (∑ e, SliceTerm.signFlow ht K₀ δ (σ e) - L.degree δ) ∧
          (2 * b + ∑ e, ((σ e : ℤ) : ℝ) * (T e).level (k e) -
            (∑ e, SliceTerm.signFlow ht K₀ δ (σ e) - L.degree δ) = 2 →
              ∃ j, InClass L.toPiece.frame pairTwist (A₀ j) z.1))
    (hA₀ : ∀ j, ∃ b, ∀ i y, ‖A₀ j i y‖ ≤ b) (hA₀c : ∀ j, IsConnection (𝓡 4) pairTwist (A₀ j))
    (hk₀ : Injective k₀) (hk : ∀ j, IsAsymptotic pairTwist g.isFrame A L.neck (A₀ j) (X (k₀ j)))
    (hs : ∀ j, ∃ B y, IsSignedList L.toPiece.isLocalFrameOn P C (A₀ j) B y (ε j)) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (P' : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist)
      (C' : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) (Fin n) ℂ)
      (z : (Σ j, α j) → (Fin 4 → L.toPiece → ℍ[ℝ]) × (Fin l.length → L.toPiece))
      (ξ : β → Fin 4 → L.toPiece → ℍ[ℝ]) (w : β → M → ℍ[ℝ]),
      (L.netPiece g.isFrame φ P' C' (fun s : Σ j, α j => k₀ s.1) z (fun s => ξ s.1)
        fun s => w s.1).HasSigns (fun s => ε s.1 s.2) ∧ ∃ b₀ : ℝ≥0, ∀ r ≥ b₀,
      (L.netPiece g.isFrame φ P' C' (fun s : Σ j, α j => k₀ s.1) z (fun s => ξ s.1)
        fun s => w s.1).IsRegular r σ T V
          (∑ e, SliceTerm.signFlow ht K₀ δ (σ e) - L.degree δ) := by
  have hV₁ : IsOpen (⋃ e, φ e '' V) := isOpen_iUnion fun e =>
    (hφ e).isLocalDiffeomorph.isLocalHomeomorph.isOpenMap _ hV
  have hVG₁ : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ ⋃ e, φ e '' V, g • y ∈ ⋃ e, φ e '' V := fun g y hy => by
    obtain ⟨e, z, hz, rfl⟩ := mem_iUnion.1 hy
    exact mem_iUnion.2 ⟨e, g • z, hVG g z hz, (hφ e).map_smul g z⟩
  have hi := (L.later d).hasIndexFormula_copies hφ hb hT hK₀ hδ hX hSd hXφ ht₁
  rw [L.degree_later (SliceTerm.injective_sliceOperator_copies (ht₁ := ht₁) hφ hb hδ)] at hi
  obtain ⟨n₀, hn₀⟩ := hP.exists_isSolutionFamily h0 hX hi hSl
    (isColumnSystem_union hφ hb fun _ => hΨ) hV₁ hVG₁ hC hCl hCb hCr
    (T₀ := lateTime (T₀ - d) + 1)
    (fun i y hy => (monotone_lateTime (sub_le_sub_right (hCT i y hy).le _)).trans_lt (lt_add_one _))
    (fun hB hb hk => h4 hB hb ((isAsymptotic_later (L := L) hB.isConnection d).1 hk))
    (fun hz => h2 ⟨hz.1, hz.2.1, (isAsymptotic_later (L := L) hz.1.isConnection d).1 hz.2.2.1,
      hz.2.2.2⟩)
    hA₀ hA₀c hk₀ (fun j => (isAsymptotic_later (hA₀c j) d).2 (hk j)) hs
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨P', C', b₀, z, ξ, w, hfam, hsig⟩ := hn₀ n hn
  refine ⟨P', C', z, ξ, w, ?_, b₀ + 2 + d, fun r hr =>
    ⟨S, X, ⟨hSf, hSd, hXφ⟩, ⟨ht₁, hSl⟩, hX, ?_⟩⟩
  · exact {
      eq_one_or := fun ⟨j, i⟩ => by
        obtain ⟨⟨D, l'⟩, h1, -⟩ :=
          ((hfam b₀ le_rfl).hasRegularLimit ⟨j, i⟩).isRegularToward.isRegular
        have h2 := ((hsig j i i).2 h1 h1).2.2.2
        rw [relSign_self] at h2
        exact Int.isUnit_iff.1 (.of_mul_eq_one _ h2.symm)
      limit_eq := fun h => congrArg ξ (hk₀ h)
      gauge_eq := fun h => congrArg w (hk₀ h)
      isNear := by
        rintro ⟨j, i⟩ ⟨j', i'⟩ h
        obtain rfl := hk₀ h
        exact (hsig j i i').1
      relSign_eq := by
        rintro ⟨j, i⟩ ⟨j', i'⟩ D D' l l' h h1 h2
        obtain rfl := hk₀ h
        exact ((hsig j i i').2 h1 h2).2.2.2 }
  · obtain ⟨t, rfl⟩ := exists_add_of_le hr
    have h := hfam (b₀ + t) (le_add_right le_rfl)
    have h1 : (L.later (b₀ + 2 + d + t)).IsSolutionFamily S (⋃ e, φ e '' V) X
        (fun k => ∑ e, ((σ e : ℤ) : ℝ) * (T e).level (k e))
        (∑ e, SliceTerm.signFlow ht K₀ δ (σ e) - L.degree δ) P' C' (fun s : Σ j, α j => k₀ s.1) z
        (fun s => ξ s.1) (fun s => w s.1) := by
      convert h using 1
      exact (congrArg L.later (by ring)).trans (L.later_later d _).symm
    exact h1

end Index

end FurtherProofs.PropertyP.TwistedHalf
