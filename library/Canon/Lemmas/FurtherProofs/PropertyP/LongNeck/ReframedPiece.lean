/-
Tubes in nets with another rotation of the frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.Degree
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ChainNet
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ReframedFamily
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ReframedSigns
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.TubeReframing

/-!
# Tubes with another rotation of the frame

The frames on the necks of a net differ from the frame of a product by rotations, which may be
different for different twisted spaces.  The solutions on a tube with one rotation correspond to
those on a tube with another one, with the same limits and the same signs.

## Main result

* `FurtherProofs.PropertyP.NetPiece.IsTube.exists_turn`
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The image of a place under a diffeomorphism. -/
private theorem Place.exists_image {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y : Piece G q}
    {φ : X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ Y} (hφ : ∀ (g : G) x, φ (g • x) = g • φ x) (p : Place X) :
    ∃ p' : Place Y, p'.region = φ '' p.region ∧ ∀ x, p'.toFun (φ x) = p.toFun x := by
  have hφ' : ∀ (g : G) y, φ.symm (g • y) = g • φ.symm y := fun g y => by
    rw [← φ.symm_apply_apply (g • φ.symm y), hφ, φ.apply_symm_apply]
  have h1 : ∀ S : Set X, φ.symm ⁻¹' S = φ '' S := fun S => (φ.toEquiv.image_eq_preimage_symm S).symm
  exact ⟨
    { region := φ.symm ⁻¹' p.region
      toFun := fun y => p.toFun (φ.symm y)
      isOpen_region := p.isOpen_region.preimage φ.symm.continuous
      smul_mem := fun g y hy => by
        rw [mem_preimage, hφ']
        exact p.smul_mem g hy
      apply_smul := fun g y hy => by rw [hφ', p.apply_smul g hy]
      contMDiffOn := p.contMDiffOn.comp φ.symm.contMDiff.contMDiffOn subset_rfl
      isCompact := φ.symm.toHomeomorph.isCompact_preimage.2 p.isCompact }, h1 _,
    fun x => congrArg p.toFun (φ.symm_apply_apply x)⟩

variable {ϑ N K : Type} [Fintype ϑ] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [MulAction (Fin 2 → ℤˣ) N] [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [T2Space N] [Nonempty N]
  [MeasurableSpace N] [BorelSpace N] {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
  {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ}
  {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c c' : N → ℍ[ℝ]} {h : List (ℝ × N → ℂ)}
  {p : NetPiece ϑ N ℤˣ K} {r : ℝ≥0} {σ : ℤˣ → ℤˣ} {T : ℤˣ → NeckTerm hf K} {V : Set N} {u : ℝ}

/-- **Tubes with another rotation of the frame** and another complex structure have solutions with
the same limits and signs. -/
theorem NetPiece.IsTube.exists_turn (hp : p.IsTube f A c h) (hr : p.IsRegular r σ T V u)
    (ht : IsTwist f pairTwist) (hA : ∀ i k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => A' y i k)
    (hA' : ∀ y, A' y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hAg : ∀ (g : Fin 2 → ℤˣ) y, A' (g • y) = A' y) (hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ c')
    (hc' : ∀ y, c' y * c' y = -1) (hcg : ∀ (g : Fin 2 → ℤˣ) y, c' (g • y) = c' y) :
    ∃ (p' : NetPiece ϑ N ℤˣ K) (e : p'.solutions ≃ p.solutions) (r₀ : ℝ≥0), p'.IsTube f A' c' h ∧
      (∀ r' ≥ r₀, p'.IsRegular r' σ T V u) ∧ (∀ s, p'.point s = p.point (e s)) ∧
      (∀ ε, p.HasSigns ε → p'.HasSigns (fun s => ε (e s))) ∧
      ∀ δ, (p.half.weightedOperator δ).IsFredholm → p'.half.degree δ = p.half.degree δ := by
  have hneg : ∀ s : ℤˣ, -((s : ℤ) : ℝ) = ((-s : ℤˣ) : ℤ) := fun s => by
    rw [Units.val_neg, Int.cast_neg]
  obtain ⟨τ, w, hw, hwp⟩ := hp.exists_isTube
  -- the other tube
  let E := Equiv.ofBijective _ hp.hasEnds.bijective
  have hE : ∀ s y, E.symm (p.copy s y) = (s, y) := fun s y => E.symm_apply_apply (s, y)
  obtain ⟨R, τ', w', hw'⟩ := TwistedHalf.exists_isTube (g := p.frame) (φ := p.copy)
    (B := fun y => -(((E.symm y).1 : ℤ) : ℝ) • A' (E.symm y).2) (b := fun y => c' (E.symm y).2)
    (by simp) hf ht hA hA' hAg hc hc' hcg
    (fun s => by simpa only [hneg] using hp.hasEnds.isFrameEmbedding s) hp.hasEnds.bijective
    (fun s y => by rw [hE]) fun s y => by rw [hE]
  let _ : MeasurableSpace R.toPiece := borel _
  have : BorelSpace R.toPiece := ⟨rfl⟩
  obtain ⟨e', ψ, hψ, hψw⟩ := hw.exists_isReframing hw' hf
  choose g hg hg' using Place.exists_image (φ := ψ) hψ.map_smul
  have hl : List.Forall₂ (Place.IsImage ψ) p.places (p.places.map g) :=
    List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun l _ => ⟨hg l, fun x _ => hg' l x⟩)
  obtain ⟨S, X, h1, ⟨ht', h2⟩, h3, h4⟩ := hr
  obtain ⟨P', r₀, h5, -, h6⟩ := hψ.exists_isSolutionFamily hl h2 h4
  refine ⟨R.netPiece p.isFrame p.copy P' (hψ.insertions hl p.insertions) p.point
    (fun s => TwistedHalf.pushSolution e' hl (p.value s))
    (fun s => pushForm p.half.toPiece.isLocalFrameOn e' ψ (p.limit s)) p.gauge, .refl _, r₀,
    ?_, fun r' hr' => ⟨S, X, ?_, ⟨ht', h2⟩, h3, h6 r' hr'⟩, fun s => rfl, fun ε hε => ?_,
    fun δ hδ => ?_⟩
  · refine ⟨⟨hp.hasEnds.isFrameEmbedding, hp.hasEnds.bijective, fun s y => ?_, fun s y => ?_⟩,
      τ', w', hw', List.forall₂_map_right_iff.2 (hwp.imp fun a l hl => ⟨?_, fun z => ?_⟩)⟩
    · show -(((E.symm (p.copy s y)).1 : ℤ) : ℝ) • A' (E.symm (p.copy s y)).2 = _
      rw [hE, hneg]
    · show c' (E.symm (p.copy s y)).2 = _
      rw [hE]
    · rw [hg, hl.1, image_image]
      exact image_congr fun z _ => hψw z
    · rw [← hψw, hg', hl.2]
  · exact ⟨h1.toFun_eq, h1.deriv_eq, h1.form_eq⟩
  · exact hψ.hasSigns hw.card_eq h4 h5 _ hε
  · exact hψ.degree_eq hψ.isLocalFrameOn hψ.isTwist hψ.isBoundedFunction hψ.neckTime_eq hδ

end FurtherProofs.PropertyP
