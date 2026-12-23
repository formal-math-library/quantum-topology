/-
Tubes with one surface in the middle slice, as pieces of nets.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CopiesFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.Proofs.TubePiece

/-!
# Letters

A surface lies in the middle slice of a tube: it is the set of zeros of a function on the product of
the line and a framed three-manifold.  With data in general position the tube is a piece of a net,
a letter.  Any terms may be given at its two ends.

## Main definition

* `FurtherProofs.PropertyP.IsMiddleSurface h`: the zeros of `h` lie in the middle slice.

## Main results

* `FurtherProofs.PropertyP.IsMiddleSurface.exists_place`: the surface in a tube.
* `FurtherProofs.PropertyP.IsMiddleSurface.exists_letters`
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Function
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N K Y : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [MulAction (Fin 2 → ℤˣ) N] {h : ℝ × N → ℂ}

variable (h) in
/-- The zeros of `h` are a surface in the middle slice of a tube over `N`. -/
structure IsMiddleSurface : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ h
  apply_smul (g : Fin 2 → ℤˣ) (t : ℝ) (y : N) : h (t, g • y) = h (t, y)
  eq_zero {t : ℝ} {y : N} : h (t, y) = 0 → t = 0

namespace IsMiddleSurface

variable (hh : IsMiddleSurface h)

include hh

/-- **The surface in the middle slice of a tube.** -/
theorem exists_place [CompactSpace N] {X : Piece (Fin 2 → ℤˣ) pairTwist}
    {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {τ : X → ℝ}
    {w : OpenPartialHomeomorph (ℝ × N) X}
    (hw : IsProductPart (Fin 2 → ℤˣ) f X.frame univ τ A w) :
    ∃ p : Place X, p.region = w '' {p | p.1 ∈ Ioo (-1) 1} ∧
      ∀ t y, p.toFun (w (t, y)) = h (t, y) := by
  have h1 : w.source = univ := by rw [hw.source_eq, univ_prod_univ]
  have h2 : ∀ p, w.symm (w p) = p := fun p => w.left_inv (h1.superset trivial)
  have h3 : ∀ (g : Fin 2 → ℤˣ) (p : ℝ × N), g • w p = w (p.1, g • p.2) := fun g p =>
    (hw.smul g p.1 p.2 trivial).symm
  refine ⟨⟨w '' {p | p.1 ∈ Ioo (-1) 1}, fun x => h (w.symm x), ?_, ?_, ?_, ?_, ?_⟩, rfl,
    fun t y => congrArg h (h2 (t, y))⟩
  · exact w.isOpen_image_of_subset_source (isOpen_Ioo.preimage continuous_fst)
      (h1.superset.trans' (subset_univ _))
  · rintro g _ ⟨p, hp, rfl⟩
    exact ⟨(p.1, g • p.2), hp, (h3 g p).symm⟩
  · rintro g _ ⟨p, hp, rfl⟩
    rw [h3, h2, h2]
    exact hh.apply_smul g p.1 p.2
  · exact hh.contMDiff.comp_contMDiffOn
      (hw.contMDiffOn_symm.mono fun x _ => hw.target_eq.superset trivial)
  · have h4 : {x | x ∈ w '' {p | p.1 ∈ Ioo (-1) 1} ∧ h (w.symm x) = 0} =
        w '' ({0} ×ˢ {y | h (0, y) = 0}) := by
      ext x
      constructor
      · rintro ⟨⟨⟨t, y⟩, ht, rfl⟩, h0⟩
        rw [h2] at h0
        obtain rfl := hh.eq_zero h0
        exact ⟨(0, y), ⟨rfl, h0⟩, rfl⟩
      · rintro ⟨⟨t, y⟩, ⟨rfl, hy⟩, rfl⟩
        exact ⟨⟨(0, y), by simp, rfl⟩, by rwa [h2]⟩
    rw [h4]
    refine (isCompact_singleton.prod (IsClosed.isCompact ?_)).image_of_continuousOn
      (hw.contMDiffOn.continuousOn.mono fun p _ => h1.superset trivial)
    exact isClosed_eq (hh.contMDiff.continuous.comp (Continuous.prodMk_right 0)) continuous_const

variable [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N]
  {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o} {ht : IsTwist f.toFun pairTwist}
  {V : Set N}
  {K₀ : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
    ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))}
  {δ : ℝ} {κ : Type*} [Finite κ] {Ψ : κ → TorusColumn (𝓡 3) N (Fin 2 → ℤˣ)} [Finite K]
  {A : Y → N → Matrix (Fin 4) (Fin 4) ℝ} {c : Y → N → ℍ[ℝ]} {T : Y → ℤˣ → NeckTerm f.isFrame K}

/-- **Letters**: finitely many tubes with a surface in the middle have data in general position.
The constant for the index is zero. -/
theorem exists_letters [Finite Y] [ConnectedSpace N] [Nonempty K]
    (hA : ∀ y i k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun z => A y z i k)
    (hA' : ∀ y z, A y z ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hAg : ∀ y (g : Fin 2 → ℤˣ) z, A y (g • z) = A y z)
    (hc : ∀ y, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (c y)) (hc' : ∀ y z, c y z * c y z = -1)
    (hcg : ∀ y (g : Fin 2 → ℤˣ) z, c y (g • z) = c y z)
    (hTf : ∀ y s, (T y s).term.IsFlatSystem (T y s).point (T y s).level)
    (hT : ∀ y s, (T y s).IsRegular ht V K₀) (hK₀ : K₀ ∈ symmOps _)
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    (hΨ : IsColumnSystem V Ψ) (hV : IsOpen V) (hV' : V.Nonempty)
    (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ r₀ : ℝ≥0, ∀ r ≥ r₀, ∃ p : Y → NetPiece (Fin n) N ℤˣ K, ∀ y,
      (p y).IsTube f.toFun (A y) (c y) [h] ∧
      (p y).IsRegular r (fun s => -s) (T y) V 0 ∧
      ∑ s, SliceTerm.signFlow ht K₀ δ (-s) - (p y).half.degree δ = 0 := by
  have hneg : ∀ s : ℤˣ, -((s : ℤ) : ℝ) = ((-s : ℤˣ) : ℤ) := fun s => by
    rw [Units.val_neg, Int.cast_neg]
  have hφ := isFrameEmbedding_sheetsMk (f := f.toFun) (J := 𝓡 3) (G := Fin 2 → ℤˣ)
    fun s : ℤˣ => -s
  have ht₁ : IsTwist (sheetsFrame (fun s : ℤˣ => -s) f.toFun) pairTwist := isTwist_sheetsFrame ht
  obtain ⟨o₁, g, hg⟩ := exists_orientedFrame
    (isLocalFrameOn_sheetsFrame (ε := fun s : ℤˣ => -s) f.isFrame)
  rw [← hg] at hφ ht₁
  choose R τ j hR using fun y => TwistedHalf.exists_isTube (g := g.toFun)
    (B := sheetsTurn (fun s : ℤˣ => -s) (A y)) (b := fun z => c y (Sheets.proj z)) (by simp)
    f.isFrame ht (hA y) (hA' y) (hAg y) (hc y) (hc' y) (hcg y) (φ := Sheets.mk)
    (fun s => by simpa only [hneg] using hφ s)
    ⟨fun x y hxy => Prod.ext (congrArg Sheets.index hxy) (congrArg Sheets.proj hxy),
      fun y => ⟨(Sheets.index y, Sheets.proj y), rfl⟩⟩
    (fun s y => by rw [hneg]; rfl) fun s y => rfl
  let _ : ∀ y, MeasurableSpace (R y).toPiece := fun y => borel _
  have : ∀ y, BorelSpace (R y).toPiece := fun y => ⟨rfl⟩
  let _ : MeasurableSpace (Sheets ℤˣ N) := borel _
  have : BorelSpace (Sheets ℤˣ N) := ⟨rfl⟩
  have : Nonempty (Sheets ℤˣ N) := ⟨Sheets.mk 1 (Classical.arbitrary N)⟩
  choose l hl hl' using fun y => hh.exists_place (hR y).isProductPart
  have hc0 : ∀ y (x x' : (R y).toPiece), x ∈ connectedComponent x' := fun y x x' => by
    obtain ⟨z, hz⟩ := (hR y).isProductPart.exists_eq (mem_univ (τ y x))
    obtain ⟨z', hz'⟩ := (hR y).isProductPart.exists_eq (mem_univ (τ y x'))
    exact (isPreconnected_range (hR y).isProductPart.continuous_line).subset_connectedComponent
      ⟨_, hz'⟩ ⟨_, hz⟩
  obtain ⟨n₀, H⟩ := TwistedHalf.exists_forall_isRegular_family (L := R) (E := fun _ => ℤˣ)
    (S := fun _ => Sheets ℤˣ N) (φ := fun _ => Sheets.mk) (σ := fun _ s => -s) (T := T)
    (l := fun y => [l y]) (fun _ => g.isFrame) (fun _ => hφ) (fun y => (hR y).bijective_slices)
    (fun _ => ht₁) hT hK₀ hδ hΨ hV hVG (fun y x => ⟨Sheets.mk 1 (Classical.arbitrary N), hc0 _ _ _⟩)
    (fun y => List.pairwise_singleton _ _) (fun y p hp => by
      obtain rfl := List.mem_singleton.1 hp
      refine ⟨?_, j y (0, Classical.arbitrary N), fun x _ => hc0 _ _ _⟩
      rw [hl]
      rintro _ ⟨z, hz, rfl⟩
      have h5 := abs_lt.2 hz
      refine ((hR y).neckTime_coord _ _).trans_lt ?_
      rw [lineEndTime_lt_iff (by norm_num)]
      linarith)
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨r₀, H⟩ := H n hn
  refine ⟨r₀, fun r hr => ?_⟩
  choose P C Z _ k z ξ w H using H r hr
  refine ⟨fun y => (R y).netPiece g.isFrame Sheets.mk (P y) (C y) (k y) (z y) (ξ y) (w y),
    fun y => ?_⟩
  obtain ⟨S', X, -, -, h1, h2, -⟩ := NeckTerm.exists_copies (σ := fun s : ℤˣ => -s) (ht₁ := ht₁)
    (T := fun _ => T y 1) hφ (hR y).bijective_slices fun _ => hT y 1
  simp only [← hneg] at h1 h2
  have h3 := (hR y).degree_eq (fun s z => by rw [hneg]; rfl)
    (fun s => by simpa only [hneg] using hφ s) (hTf y 1) (hT y 1).isLoopSum hV hVG h1 h2 hV' hδ hK₀
    ht₁
  have h4 := H y
  rw [h3, sub_self] at h4
  refine ⟨⟨⟨hφ, ?_, ?_, ?_⟩, τ y, j y, hR y, .cons ⟨hl y, fun z => hl' y z.1 z.2⟩ .nil⟩, h4,
    sub_eq_zero.2 h3.symm⟩
  · exact ⟨fun x y hxy => Prod.ext (congrArg Sheets.index hxy) (congrArg Sheets.proj hxy),
      fun y => ⟨(Sheets.index y, Sheets.proj y), rfl⟩⟩
  · exact fun s y => rfl
  · exact fun s y => rfl

end IsMiddleSurface

end FurtherProofs.PropertyP
