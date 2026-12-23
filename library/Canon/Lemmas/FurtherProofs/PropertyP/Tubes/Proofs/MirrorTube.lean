/-
The signs of rings of tubes with constant solutions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NetLabels
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NetSign
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.Proofs.PlainTube

/-!
# Rings of plain tubes

Tubes over a three-manifold with constant solutions are joined to rings.  If a gauge transformation
which is defined up to sign carries one critical point to another one, possibly for another term,
and the linearised equation along, then the rings at these two critical points have the same sign.

## Main result

* `FurtherProofs.PropertyP.NetPiece.exists_forall_isTube`: plain tubes for finitely many terms.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Function Filter
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MulAction (Fin 2 → ℤˣ) M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M} {f : OrientedFrame o}
  {A : M → Matrix (Fin 4) (Fin 4) ℝ} {c : M → ℍ[ℝ]} {ϑ κ D : Type} [Fintype ϑ] [Fintype κ]
  {T : D → NeckTerm f.isFrame κ} {V : Set M}

section Copies

variable {N K α : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MulAction (Fin 2 → ℤˣ) N] [MeasurableSpace N] [BorelSpace N]
  [Nonempty N] [CompactSpace N] [T2Space N] [TopologicalSpace K]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) K] [IsManifold (𝓡 3) ∞ K] [MulAction (Fin 2 → ℤˣ) K]
  [MeasurableSpace K] [BorelSpace K] [Fintype α] [Nonempty α]
  {g : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {B : N → Matrix (Fin 4) (Fin 4) ℝ} {b : N → ℍ[ℝ]}
  {φ : ℤˣ → M → N} {R : TwistedHalf g B b} {τ : R.toPiece → ℝ}
  {j : OpenPartialHomeomorph (ℝ × M) R.toPiece} [MeasurableSpace R.toPiece] [BorelSpace R.toPiece]
  {F : Fin 3 → (y : K) → TangentSpace (𝓡 3) y} {B' : K → Matrix (Fin 4) (Fin 4) ℝ} {b' : K → ℍ[ℝ]}
  {L : TwistedHalf F B' b'} [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] {r : ℝ≥0}
  {ψ : α → N → K} {i : α → R.toPiece → L.toPiece} {ρ : ℝ → ℝ}
  {P : D → Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist} {X : D → κ → Fin 4 → R.toPiece → ℍ[ℝ]}
  {hF : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ F univ} {S : D → SliceTerm hF pairTwist}
  {hg : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ g univ} {u : ℝ}

/-- **Copies of a plain tube** with the same solution on each of them. -/
private theorem exists_copies_plain (h : R.IsTube f.toFun A c φ τ j)
    (ht : IsTwist f.toFun pairTwist) (hL : L.IsSum (fun _ => R.later r) ψ i)
    (hS : ∀ d D a (s : ℤˣ) i y, (S d).toFun D i (ψ a (φ s y)) =
      (T d).term.toFun (fun i y => (((-s : ℤˣ) : ℤ) : ℝ) • D i (ψ a (φ s y))) i y)
    (hS' : ∀ d D D' a (s : ℤˣ) i y, (S d).deriv D D' i (ψ a (φ s y)) =
      (T d).term.deriv (fun i y => (((-s : ℤˣ) : ℤ) : ℝ) • D i (ψ a (φ s y)))
        (fun i y => (((-s : ℤˣ) : ℤ) : ℝ) • D' i (ψ a (φ s y))) i y)
    (hP : ∀ d, (P d).IsProductTerm (T d).term A j ρ)
    (hX : ∀ d k, IsConnection (𝓡 4) pairTwist (X d k) ∧
      ∀ t, IsConstantAt A j (X d k) ((T d).point k) t)
    (hreg : ∀ d, (R.netPiece (ϑ := ϑ) (l := []) hg φ (P d) default (fun k _ => k)
      (fun k => (X d k, isEmptyElim)) (X d) 1).IsRegular r (fun s => -s) (fun _ => T d) V u) :
    ∃ (P' : D → κ → Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist)
      (X' : D → κ → Fin 4 → L.toPiece → ℍ[ℝ]),
      (∀ d k, (∃ g, (L.plain ϑ (P' d k) (X' d k)).IsSum
        (fun _ => (R.later r).plain ϑ (P d) (X d k)) ψ i g) ∧
        ∃ W, (L.plain ϑ (P' d k) (X' d k)).IsRegular (S d) W) ∧
      (∀ d k n a (s : ℤˣ) t y, 0 < t →
        X' d k n (L.neck (t, ψ a (φ s y))) = X d k n (j (0, y))) ∧
      ∀ {d d' k k' w}, IsSignedField (𝓡 3) pairTwist univ w →
        signedTransform f.toFun w ((T d).point k) = (T d').point k' →
        (∀ a, IsConnection (𝓡 3) pairTwist a → ∀ i y, (T d').term.deriv ((T d').point k')
          (fun i y => (w y)⁻¹ * a i y * w y) i y =
            (w y)⁻¹ * (T d).term.deriv ((T d).point k) a i y * w y) →
        ∃ W, IsLinearGauge (P' d k) (P' d' k') W (X' d k) (X' d' k') ∧
          ∀ a (s : ℤˣ) t y, 0 < t → W (L.neck (t, ψ a (φ s y))) = w y := by
  have h1 : ∀ d k, ∃ (P' : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist)
      (X' : Fin 4 → L.toPiece → ℍ[ℝ]) (g : _) (W : _),
      (L.plain ϑ P' X').IsSum (fun _ => (R.later r).plain ϑ (P d) (X d k)) ψ i g ∧
        (L.plain ϑ P' X').IsRegular (S d) W := fun d k => by
    obtain ⟨S₀, Y, h1, -, -, h2⟩ := hreg d
    obtain ⟨P', X', g, h3, h4⟩ := TwistedHalf.IsSum.exists_plain (ϑ := ϑ) (S := S d)
      (M := fun _ => R.later r) (S' := fun _ => S₀) (P := fun _ => P d) (D := fun _ => X d k) hL
      (fun a D i z => by
        obtain ⟨s, y, rfl⟩ := h.exists_eq z
        exact (hS d D a s i y).trans (h1.toFun_eq (fun i y => D i (ψ a y)) s i y).symm)
      (fun a D D' i z => by
        obtain ⟨s, y, rfl⟩ := h.exists_eq z
        exact (hS' d D D' a s i y).trans (h1.deriv_eq (fun i y => D i (ψ a y))
          (fun i y => D' i (ψ a y)) s i y).symm) fun _ => h2.isRegular k
    exact ⟨P', X', g, _, h3, h4⟩
  choose P' X' g W hsum hW using h1
  have h2 : ∀ a (s : ℤˣ) t y, 0 < t → ∃ t', L.neck (t, ψ a (φ s y)) = i a (j (t', y)) :=
    fun a s t y ht => ⟨_, by
      rw [hL.neck_eq a t _ ht, TwistedHalf.later_neck, h.neck_eq s _ y (by positivity)]⟩
  refine ⟨P', X', fun d k => ⟨⟨g d k, hsum d k⟩, W d k, hW d k⟩, fun d k n a s t y ht => ?_,
    fun {d d' k k' w} hw hx hD => ?_⟩
  · obtain ⟨t', h3⟩ := h2 a s t y ht
    rw [h3]
    exact ((hsum d k).form_eq a n _).trans
      ((h.isProductPart.apply_eq_of_isConstantAt ((hX d k).2 t') y n).trans
        (h.isProductPart.apply_eq_of_isConstantAt ((hX d k).2 0) y n).symm)
  · have h3 := h.isProductPart.isLinearGauge R.toPiece.isLocalFrameOn R.toPiece.isTwist ht (hP d)
      (hP d') hw hx hD (hX d k).1 (hX d' k').1 (hX d k).2 (hX d' k').2
    have h4 := Piece.sigmaElim_apply hL.bijective fun _ z => w (j.symm z).2
    refine ⟨Piece.sigmaElim hL.bijective fun _ z => w (j.symm z).2, .of_sigma hL.isEmbedding
      hL.bijective (hsum d k).perturbation (hsum d' k').perturbation fun a => ?_,
      fun a s t y ht => ?_⟩
    · have h5 : (fun n x => X' d k n (i a x)) = X d k := funext₂ fun n x => (hsum d k).form_eq a n x
      have h6 : (fun n x => X' d' k' n (i a x)) = X d' k' := funext₂ fun n x =>
        (hsum d' k').form_eq a n x
      rw [h5, h6, funext (h4 a)]
      exact h3
    · obtain ⟨t', h5⟩ := h2 a s t y ht
      rw [h5, h4, j.left_inv (h.isProductPart.mem_source (mem_univ t'))]

end Copies

variable [CompactSpace M] [ConnectedSpace M] [Nonempty κ] [Finite D]
  {ht : IsTwist f.toFun pairTwist} {δ : ℝ}
  {K₀ : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
    ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))}

/-- **Plain tubes for finitely many terms**, with one solution for each critical point.  The tubes
are joined to rings: the end `s` of the tube `a` on the left is the end `ν ⟨a, s⟩` of a tube on the
right.  If a gauge transformation which is defined up to sign carries one critical point to another
one, and the derivative of the term along, then the rings at both have the same sign. -/
theorem NetPiece.exists_forall_isTube (hA : ∀ i k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => A y i k)
    (hA' : ∀ y, A y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hAg : ∀ (g : Fin 2 → ℤˣ) y, A (g • y) = A y) (hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c)
    (hc' : ∀ y, c y * c y = -1) (hcg : ∀ (g : Fin 2 → ℤˣ) y, c (g • y) = c y)
    (hT : ∀ d, (T d).term.IsFlatSystem (T d).point (T d).level) (hTr : ∀ d, (T d).IsRegular ht V K₀)
    (hK₀ : K₀ ∈ symmOps _)
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    (hV : IsOpen V) (hV' : V.Nonempty) (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V) :
    ∃ (q : D → NetPiece ϑ M ℤˣ κ) (e : ∀ d, κ ≃ (q d).solutions),
      (∀ d, (q d).IsTube f.toFun A c [] ∧ ∀ r,
        (q d).IsRegular r (fun s => -s) (fun _ => T d) V
          (-∑ s, SliceTerm.signFlow ht K₀ δ s - (q d).half.degree (-δ)) ∧
        (q d).IsRegular r (fun s => -s) (fun _ => T d) V
          (∑ s, SliceTerm.signFlow ht K₀ δ (-s) - (q d).half.degree δ)) ∧
      (∀ d k, (q d).point (e d k) = fun _ => k) ∧
      ∀ {β : Type} [Fintype β] [Nonempty β] {ν : (Σ _ : β, ℤˣ) ≃ β × ℤˣ},
        (∀ a s, (ν ⟨a, s⟩).2 = -s) → ∀ {d d' k k' w}, IsSignedField (𝓡 3) pairTwist univ w →
        signedTransform f.toFun w ((T d).point k) = (T d').point k' →
        (∀ a, IsConnection (𝓡 3) pairTwist a → ∀ i y, (T d').term.deriv ((T d').point k')
          (fun i y => (w y)⁻¹ * a i y * w y) i y =
            (w y)⁻¹ * (T d).term.deriv ((T d).point k) a i y * w y) →
        ∀ r r' {U : Ultrafilter ℝ}, (U : Filter ℝ) ≤ atTop → ∃ s : ℤˣ,
          HasNetSign U (Finset.univ.val.map fun a => ((q d).labelled r (e d k)).map
              fun s => ν ⟨a, s⟩)
            (Finset.univ.val.map fun b => ((q d).labelled r' (e d k)).map (Prod.mk b)) s ∧
          HasNetSign U (Finset.univ.val.map fun a => ((q d').labelled r (e d' k')).map
              fun s => ν ⟨a, s⟩)
            (Finset.univ.val.map fun b => ((q d').labelled r' (e d' k')).map (Prod.mk b)) s := by
  have hneg : ∀ s : ℤˣ, -((s : ℤ) : ℝ) = ((-s : ℤˣ) : ℤ) := fun s => by
    rw [Units.val_neg, Int.cast_neg]
  have hb (ι : Type) : Bijective fun z : ι × M => Sheets.mk z.1 z.2 :=
    ⟨fun _ _ hz => Prod.ext (congrArg Sheets.index hz) (congrArg Sheets.proj hz),
      fun y => ⟨(Sheets.index y, Sheets.proj y), rfl⟩⟩
  have hφ := isFrameEmbedding_sheetsMk (f := f.toFun) (J := 𝓡 3) (G := Fin 2 → ℤˣ)
    fun s : ℤˣ => -s
  have ht₁ : IsTwist (sheetsFrame (fun s : ℤˣ => -s) f.toFun) pairTwist := isTwist_sheetsFrame ht
  obtain ⟨o₁, g, hg⟩ := exists_orientedFrame
    (isLocalFrameOn_sheetsFrame (ε := fun s : ℤˣ => -s) f.isFrame)
  rw [← hg] at hφ ht₁
  have hφ' : ∀ s : ℤˣ, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ)
      (fun i y => -((s : ℤ) : ℝ) • f.toFun i y) g.toFun (Sheets.mk s) := fun s => by
    simpa only [hneg] using hφ s
  obtain ⟨R, τ, j, h⟩ := TwistedHalf.exists_isTube (g := g.toFun)
    (B := sheetsTurn (fun s : ℤˣ => -s) A) (b := fun y => c (Sheets.proj y)) (by simp) f.isFrame ht
    hA hA' hAg hc hc' hcg hφ' (hb _) (fun s y => by rw [hneg]; rfl) fun s y => rfl
  let _ : MeasurableSpace R.toPiece := borel _
  have : BorelSpace R.toPiece := ⟨rfl⟩
  let _ : MeasurableSpace (Sheets ℤˣ M) := borel _
  have : BorelSpace (Sheets ℤˣ M) := ⟨rfl⟩
  have : Nonempty (Sheets ℤˣ M) := ⟨Sheets.mk 1 (Classical.arbitrary M)⟩
  obtain ⟨ρ, P, X, hP, hX, hreg⟩ := h.exists_forall_isRegular (ϑ := ϑ) ht₁
    (fun s y => by rw [hneg]; rfl) hφ' hT hTr hV hVG
  let q : D → NetPiece ϑ M ℤˣ κ := fun d => R.netPiece (l := []) g.isFrame Sheets.mk (P d) default
    (fun k _ => k) (fun k => (X d k, isEmptyElim)) (X d) 1
  have hq : ∀ d, (q d).HasEnds f.toFun (fun s => -s) (fun _ => A) fun _ => c := fun d =>
    ⟨hφ, hb _, fun s y => rfl, fun s y => rfl⟩
  refine ⟨q, fun d => .refl _, fun d => ⟨⟨hq d, τ, j, h, .nil⟩, fun r => ?_⟩, fun d k => rfl,
    fun {β _ _ ν} hν {d d' k k' w} hw hx hD r r' U hU => ?_⟩
  · obtain ⟨S, -, -, -, h1, h2, -⟩ := NeckTerm.exists_copies (ht₁ := ht₁) (T := fun _ => T d) hφ
      h.bijective_slices fun _ => hTr d
    simp only [← hneg] at h1 h2
    have h3 := h.neg_sum_signFlow_sub_degree (fun s y => by rw [hneg]; rfl) hφ' (hT d)
      (hTr d).isLoopSum hV hVG h1 h2 hV' hδ hK₀ ht₁
    have h4 := h.degree_eq (fun s y => by rw [hneg]; rfl) hφ' (hT d) (hTr d).isLoopSum hV hVG h1 h2
      hV' hδ hK₀ ht₁
    exact ⟨h3 ▸ hreg d r, (sub_eq_zero.2 h4.symm) ▸ hreg d r⟩
  -- the halves of the ring
  obtain ⟨L, R', φ, φ', i, i', hL, hR, hLφ, hRφ⟩ := NetPiece.exists_isSum (p := fun _ : β => q d)
    (q := fun _ : β => q d) (μ := ν) (A := fun _ => A) (c := fun _ => c)
    (fun _ => by simpa only [hν] using hq d) fun _ => hq d
  replace hLφ : ∀ a (s : ℤˣ) y, φ a (Sheets.mk s y) = Sheets.mk (ν ⟨a, s⟩) y := hLφ
  replace hRφ : ∀ b (s : ℤˣ) y, φ' b (Sheets.mk s y) = Sheets.mk (b, s) y := hRφ
  have h1 : ∀ y, (∃ a s, φ a (Sheets.mk s (Sheets.proj y)) = y) ∧
      ∃ b s, φ' b (Sheets.mk s (Sheets.proj y)) = y := fun y =>
    ⟨⟨(ν.symm (Sheets.index y)).1, (ν.symm (Sheets.index y)).2, by
      rw [hLφ, Sigma.eta, Equiv.apply_symm_apply]
      rfl⟩, (Sheets.index y).1, (Sheets.index y).2, hRφ _ _ _⟩
  have : Nonempty (Sheets (β × ℤˣ) M) := ⟨Sheets.mk (Classical.arbitrary β, 1)
    (Classical.arbitrary M)⟩
  let _ : MeasurableSpace (Sheets (β × ℤˣ) M) := borel _
  have : BorelSpace (Sheets (β × ℤˣ) M) := ⟨rfl⟩
  let _ : MeasurableSpace (L.later r).toPiece := borel _
  have : BorelSpace (L.later r).toPiece := ⟨rfl⟩
  let _ : MeasurableSpace (R'.later r').toPiece := borel _
  have : BorelSpace (R'.later r').toPiece := ⟨rfl⟩
  obtain ⟨o₂, ⟨F, hF, hF'⟩, hF₁⟩ := exists_orientedFrame
    (isLocalFrameOn_sheetsFrame (ε := (Prod.snd : β × ℤˣ → ℤˣ)) f.isFrame)
  obtain rfl : F = _ := hF₁
  choose S _ _ _ hS hS' _ using fun d => NeckTerm.exists_copies (g := ⟨_, hF, hF'⟩)
    (ht₁ := isTwist_sheetsFrame ht) (T := fun _ => T d) (isFrameEmbedding_sheetsMk (f := f.toFun)
      (J := 𝓡 3) (G := Fin 2 → ℤˣ) (Prod.snd : β × ℤˣ → ℤˣ))
    ((hb _).comp (Equiv.sigmaEquivProd _ _).bijective) fun _ => hTr d
  obtain ⟨P₁, X₁, h2, h3, h4⟩ := exists_copies_plain (R := R) (L := L.later r) (ψ := φ) (i := i)
    (S := S) h ht (hL.later r) (fun d D a s i y => by
      simp only [hLφ, ← hν a s]
      exact hS d D (ν ⟨a, s⟩) i y) (fun d D D' a s i y => by
      simp only [hLφ, ← hν a s]
      exact hS' d D D' (ν ⟨a, s⟩) i y) hP hX fun d => hreg d r
  obtain ⟨P₂, X₂, g2, g3, g4⟩ := exists_copies_plain (R := R) (L := R'.later r') (ψ := φ')
    (i := i') (S := fun d => (S d).reverse (isLocalFrameOn_neg_fun hF)) h ht (hR.later r')
    (fun d D a s i y => by
      simp only [hRφ]
      exact (hS d (-D) (a, s) i y).trans (by simp)) (fun d D D' a s i y => by
      simp only [hRφ]
      exact (hS' d (-D) (-D') (a, s) i y).trans (by simp)) hP hX fun d => hreg d r'
  have h5 : ∀ d k n t t' y, 1 ≤ t → 1 ≤ t' →
      X₁ d k n ((L.later r).neck (t, y)) = X₂ d k n ((R'.later r').neck (t', y)) :=
    fun d k n t t' y ht ht' => by
      obtain ⟨⟨a, s, ha⟩, b, s', hb⟩ := h1 y
      conv_lhs => rw [← ha, h3 _ _ _ _ _ _ _ (one_pos.trans_le ht)]
      conv_rhs => rw [← hb, g3 _ _ _ _ _ _ _ (one_pos.trans_le ht')]
  have h6 : ∀ d k {s : ℤˣ}, SolvedHalf.HasSign U ((L.later r).plain ϑ (P₁ d k) (X₁ d k))
      ((R'.later r').plain ϑ (P₂ d k) (X₂ d k)) s → HasNetSign U
        (Finset.univ.val.map fun a => ((q d).labelled r k).map fun s => ν ⟨a, s⟩)
        (Finset.univ.val.map fun b => ((q d).labelled r' k).map (Prod.mk b)) s := fun d k s hs => by
    obtain ⟨⟨_, h6⟩, _, h7⟩ := h2 d k
    obtain ⟨⟨_, h8⟩, _, h9⟩ := g2 d k
    exact ⟨_, _, _, _, inferInstance, _, inferInstance, inferInstance, _, _, _, _, _, Sheets.mk,
      NetPiece.isNet (p := fun _ => q d) (v := fun _ => k) h6 hLφ,
      NetPiece.isNet (p := fun _ => q d) (v := fun _ => k) h8 hRφ, ⟨_, _, _, h7⟩, ⟨_, _, _, h9⟩,
      TwistedHalf.glues_plain h7 h9 (h5 d k), hs⟩
  obtain ⟨W, hW, hW'⟩ := h4 hw hx hD
  obtain ⟨W₂, hW₂, hW₂'⟩ := g4 hw hx hD
  obtain ⟨s, hs, hs'⟩ := TwistedHalf.exists_hasSign_plain (h2 d k).2.choose_spec
    (g2 d k).2.choose_spec (h5 d k) (h2 d' k').2.choose_spec (g2 d' k').2.choose_spec (h5 d' k') hW
    hW₂ (fun t t' y ht ht' => .inl (by
      obtain ⟨⟨a, s, ha⟩, b, s', hb⟩ := h1 y
      conv_lhs => rw [← ha, hW' _ _ _ _ (one_pos.trans_le ht)]
      conv_rhs => rw [← hb, hW₂' _ _ _ _ (one_pos.trans_le ht')])) hU
  exact ⟨s, h6 _ _ hs, h6 _ _ hs'⟩

end FurtherProofs.PropertyP
