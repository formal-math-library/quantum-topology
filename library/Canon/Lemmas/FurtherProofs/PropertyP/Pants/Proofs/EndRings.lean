/-
Rings of solutions over the slices of the ends of the product of pants and a surface.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CutSpace
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SumExchange
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.ClosedNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.LetterCopies
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.MiddleRing
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.PolarPoints
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CarriedRest
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ConnectedRest
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.PairUnion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.RingNumbers
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Proofs.EndCopy
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Proofs.EndNeck

/-!
# Rings over the ends of the pants

The double of the product of pants and a surface has a middle part between the two copies of each
end.  A neck of the surface is closed up to a ring, and the neck is replaced by the middle part.  So
the middle part is closed up by another half, and the numbers are those of the ring.

## Main result

* `FurtherProofs.PropertyP.IsFramedDoubleTorus.exists_hasRingNumbers`
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

section Turn

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [MulAction (Fin 2 → ℤˣ) N] [IsManifold (𝓡 3) ∞ N] [Nonempty N]
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {O : TwistedHalf (sheetsFrame id f) (lineEndTurn A) fun y => c (Sheets.proj y)}
  {L : TwistedHalf (fun i y => -sheetsFrame id f i y) (fun y => -lineEndTurn A y)
    fun y => c (Sheets.proj y)} {ρ : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N} {u v : N → ℍ[ℝ]} {b b' : ℝ≥0}

/-- One end of each of two halves with opposite frames is turned round. -/
private theorem exists_isTurned_pair [PreconnectedSpace O.toPiece] [PreconnectedSpace L.toPiece]
    (hO : 0 < O.card) (hL : 0 < L.card)
    (h : IsNeckTurn (fun i y => -f i y) (fun y => -A y) c f A c ρ u v)
    (hA : ∀ i k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => A y i k)
    (hA' : ∀ y, A y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (hb : 0 < b) (hb' : 0 < b') :
    ∃ (P : ∀ s : ℤˣ, TwistedHalf (sheetsFrame (fun _ => s) f)
        (fun y => ((s : ℤ) : ℝ) • A (Sheets.proj y)) fun y : Sheets ℤˣ N => c (Sheets.proj y))
      (κ : (P 1).toPiece → O.toPiece) (ι : (P (-1)).toPiece → L.toPiece),
      O.IsTurned (P 1) (copyDiffeomorph ρ (-1)) b κ ∧
        L.IsTurned (P (-1)) (copyDiffeomorph ρ (-1)) b' ι := by
  obtain ⟨u', v', h1⟩ := h.copy hA hA' (-1)
  have h2 := h1.neg
  have h3 : (fun i y => -sheetsFrame (fun _ : ℤˣ => -1) f i y) = sheetsFrame (fun _ => 1) f :=
    funext₂ fun i y => by simp [sheetsFrame]
  have h4 : (fun y : Sheets ℤˣ N => -((((-1 : ℤˣ) : ℤ) : ℝ) • A (Sheets.proj y))) =
      fun y => (((1 : ℤˣ) : ℤ) : ℝ) • A (Sheets.proj y) := funext fun y => by simp
  simp only [neg_neg] at h2
  rw [h3, h4] at h2
  have key (s : ℤˣ) : ∃ Q : TwistedHalf (sheetsFrame (fun _ => s) f)
      (fun y => ((s : ℤ) : ℝ) • A (Sheets.proj y)) fun y : Sheets ℤˣ N => c (Sheets.proj y),
      (s = 1 → ∃ κ, O.IsTurned Q (copyDiffeomorph ρ (-1)) b κ) ∧
      (s = -1 → ∃ ι, L.IsTurned Q (copyDiffeomorph ρ (-1)) b' ι) := by
    rcases Int.units_eq_one_or s with rfl | rfl
    · obtain ⟨V, hV⟩ := TwistedHalf.exists_isTurned hO hb h2
      exact ⟨V, fun _ => hV, fun h => absurd h (by decide)⟩
    · obtain ⟨M, hM⟩ := TwistedHalf.exists_isTurned hL hb' h1
      exact ⟨M, fun h => absurd h (by decide), fun _ => hM⟩
  choose P hP hP' using key
  obtain ⟨κ, hκ⟩ := hP 1 rfl
  obtain ⟨ι, hι⟩ := hP' (-1) rfl
  exact ⟨P, κ, ι, hκ, hι⟩

end Turn

variable {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R]
  [T2Space R] [CompactSpace R] [Nonempty R] {α : Fin 2 → C(R, Circle)} {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r} {up low : ℂ → R}

/-- **The middle part of the double is closed up to a ring**, if the necks of surfaces of genus two
are parts of rings. -/
theorem IsFramedDoubleTorus.exists_hasRingNumbers (h : IsFramedDoubleTorus up low α n u)
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) R) (hR : Surface.IsOfType R 2 0 0)
    (hC : ∀ K : SurfaceNeck, K.complexity = 2 → HasOddFibre K.left K.right → K.HasClosure 16)
    (l : Fin 3) {b : ℝ} (hb : b < 0) :
    ∃ (P : ∀ s : ℤˣ, TwistedHalf (sheetsFrame (fun _ => s)
          ((circleProductRoots α l).liftFrame (circleProductFrame n u)))
        (fun y => ((s : ℤ) : ℝ) • circleRotation α l n (Sheets.proj y))
        fun y : Sheets ℤˣ (circleProductRoots α l).Cover => circleNormal α l n (Sheets.proj y))
      (W : TwistedHalf (fun i y => -sheetsFrame id
          ((circleProductRoots α l).liftFrame (circleProductFrame n u)) i y)
        (fun y => -lineEndTurn (circleRotation α l n) y)
        fun y => circleNormal α l n (Sheets.proj y)) (τ : W.toPiece → ℝ)
      (k : OpenPartialHomeomorph (ℝ × (circleProductRoots α l).Cover) W.toPiece) (m : Fin 2 → ℤ)
      (φ : (torusHalf (.whole 1) m).toPiece → W.toPiece) (L : _) (j : _) (ψ : _)
      (ι : (P (-1)).toPiece → L.toPiece),
      TwistedHalf.IsHoledLine (circleNormal α l n) W τ k φ L j ψ ∧
      L.IsTurned (P (-1)) (copyDiffeomorph (coverReflection α l) (-1)) 1 ι ∧
      PreconnectedSpace (P 1).toPiece ∧ HasRingNumbers P fun z =>
        neckRadius (b * z.1) * ((circleProductRoots α l).proj z.2).1 + 1 := by
  obtain ⟨K, d, hK, hK2, hKo⟩ := h.exists_isCopy o hR l
  obtain ⟨X₀, k₀, hk₀, hX₀, hcut, hne⟩ := hC K hK2 hKo
  have hn := h.isStableFrame
  have hp : ContMDiff (𝓡 3) (𝓡 3) ∞ (circleProductRoots α l).proj := RootData.contMDiff_proj
  have hf := RootData.isLocalFrameOn_liftFrame (a := circleProductRoots α l)
    (isLocalFrameOn_circleProductFrame hn)
  have ht := (circleProductRoots α l).isTwist (circleProductFrame n u)
  have hA (i k : Fin 4) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => circleRotation α l n y i k :=
    (contMDiff_endRotation hn i k).comp
      ((EndSlices.isLocalDiffeomorph_copy l).contMDiff.comp hp)
  have hA' (y) : circleRotation α l n y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ :=
    endRotation_mem hn _
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (circleNormal α l n) :=
    hn.contMDiff_normalField.comp (contMDiff_snd.comp ((CircleProduct.toProd R).contMDiff.comp hp))
  -- the middle of the neck does not separate the space
  have hjoin₀ (x : X₀.toPiece) (hx : x ∉ k₀ '' {x | ‖K.plane x‖ = 1}) (y : X₀.toPiece)
      (hy : y ∉ k₀ '' {x | ‖K.plane x‖ = 1}) : ∃ g : Fin 2 → ℤˣ,
        JoinedIn (k₀ '' {x | ‖K.plane x‖ = 1})ᶜ x (endRelabel l g • y) := by
    obtain ⟨g, hg⟩ := hcut.exists_joined ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨g, rfl⟩ := (endRelabel l).surjective g
    exact ⟨g, (joinedIn_iff_joined hx (K.smul_mem_outside hk₀.isPart _ y hy)).2 hg⟩
  -- the neck
  obtain ⟨Φ, κ, hκ, hΦ, hΦs, hΦb, hΦA⟩ := hK.exists_isCylinderMap hn
  have hΦp (p) : K.plane (Φ p) = endSense l * neckRadius (endSense l * κ * p.1) *
      endDirection l ((circleProductRoots α l).proj p.2).1 := congrArg Prod.fst (hΦb p)
  have hk := hk₀.isPart.relabel (endRelabel l)
  have hZ := hX₀.relabel (endRelabel l)
  set Z := X₀.relabel (endRelabel l)
  let Ψ (p : ℝ × (circleProductRoots α l).Cover) : Z.toPiece := k₀ (Φ p)
  have hΨ : IsCylinderMap (𝓡 4) (𝓡 3) (Fin 2 → ℤˣ) univ Ψ := hk.isCylinderMap_comp hΦ isOpen_univ
  have hs : |endSense l| = 1 := by
    fin_cases l <;> simp [endSense]
  have hD : Ψ '' {p | p.1 = 0} = k₀ '' {x | ‖K.plane x‖ = 1} := by
    have h1 (p) : ‖K.plane (Φ p)‖ = 1 ↔ p.1 = 0 := by
      rw [hΦp, norm_mul, norm_mul, norm_endDirection_eq_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, hs, Real.norm_of_nonneg (neckRadius_pos _).le, one_mul, mul_one,
        ← neckRadius_zero, injective_neckRadius.eq_iff]
      simp [hκ.ne', abs_ne_zero.1 (hs.trans_ne one_ne_zero)]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨Φ p, (h1 p).2 hp, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨p, rfl⟩ := hΦs x
      exact ⟨p, (h1 p).1 hx, rfl⟩
  have hjoin : ∀ x ∉ Ψ '' {p | p.1 = 0}, ∀ y ∉ Ψ '' {p | p.1 = 0},
      ∃ g : Fin 2 → ℤˣ, JoinedIn (Ψ '' {p | p.1 = 0})ᶜ x (g • y) := hD ▸ hjoin₀
  obtain ⟨O, g, ε, hO⟩ := TwistedSpace.exists_isRest_of_carriesField hZ (by simp) hf ht hA hA'
    (fun _ _ => rfl) hc (fun y => hn.normalField_mul_self _) (fun _ _ => rfl) hΨ
    (fun P τ k' hk' => ⟨hk.comp (hΦA hk').1, ((hk₀.carriesField.relabel (endRelabel l)).comp
      (hΦA hk').2 hk (hΦA hk').1)⟩) fun x hx t => by
        obtain ⟨y, hy⟩ := TwistedSpace.exists_notMem_of_isCompact hZ.1
          ((Z.isEndSystem.isCompact_le t).union
            (hD ▸ K.isCompact_middle.image hk₀.isPart.contMDiff.continuous))
        obtain ⟨g, hg⟩ := hjoin x hx y fun h => hy (.inr h)
        exact ⟨g • y, (not_le.1 fun h => hy (.inl h)).trans_eq (Z.isEndSystem.smul g y).symm, hg⟩
  obtain ⟨_, _, _, _, hN, -⟩ := h.exists_isFramedNeck l
  have := hN.preconnectedSpace
  have : ConnectedSpace (circleProductRoots α l).Cover := ⟨inferInstance⟩
  obtain ⟨_, hO₀⟩ := hO.preconnectedSpace hZ hjoin
  -- the two halves of the ring
  obtain ⟨W, τ, k, m, φ, L, j, ψ, hL, -⟩ := h.exists_middlePart l
  have := hL.preconnectedSpace
  obtain ⟨P, κ', ι, hV, hM⟩ := exists_isTurned_pair hO₀ (hL.card_eq ▸ one_pos)
    (isNeckTurn_coverReflection α l hn) hA hA' (b := 1 + 2) (b' := 1) (by positivity) one_pos
  have hPc (s) : PreconnectedSpace (P s).toPiece := by
    rcases Int.units_eq_one_or s with rfl | rfl
    exacts [hV.preconnectedSpace, hM.preconnectedSpace]
  -- the ring
  obtain ⟨S, _, _, _, e, B, v, U, χ, q, R', τ', j', X, i, k', hU, hR', hX', hX⟩ :=
    TwistedHalf.exists_isUnion_pair hf ht hA hA' (fun _ _ => rfl) hc
      (fun y => hn.normalField_mul_self _) (fun _ _ => rfl) P hPc ⟨1, hV.card_eq ▸ hO₀⟩
  obtain ⟨G, θ, ε', hG, hθ, hGk, hGn⟩ := hO.exists_number_ring hZ hL hV hM hU hR' hX' hX
  refine ⟨P, W, τ, k, m, φ, L, j, ψ, ι, hL, hM, hPc 1, S, _, _, _, e, B, v, U, χ, q, R', τ', j',
    X, i, k', 1, fun a => ε' * number X₀ (K.places hk₀.isPart a), hU, hR', hX', hX,
    ⟨16, by norm_num, mul_ne_zero ε'.ne_zero hne⟩, fun a p hp => ?_⟩
  refine (hGn _ _ hp.1 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun p _ =>
    p.isImage_map hG)) fun q hq => ?_).trans (congrArg (_ * ·)
      (SurfaceNeck.number_map_of_hasLetters hX₀ hk₀.isPart hΦ hΦs hκ hΦp hG hθ
        (w := fun z => k' (j' z)) hGk hb hp))
  obtain ⟨p', hp', hpl⟩ := hp.2
  obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 (hp'.subst (motive := (q ∈ ·)) (Multiset.mem_coe.2 hq))
  obtain ⟨t, r, -, htr, hreg, -⟩ := hpl x
  rintro z ⟨hz, -⟩
  obtain ⟨y, hy, rfl⟩ := hreg.subset hz
  have h1 : |y.1 - t| < r := hy
  have h2 : |y.1| < 2 := by linarith [abs_sub_abs_le_abs_sub y.1 t]
  exact ⟨(y.1, Sheets.mk x.1 y.2), h2, rfl⟩

end FurtherProofs.PropertyP
