/-
The rest of a twisted space without its necks of genus two, with data and solutions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.NeckMatrix
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CopiesPiece

/-!
# Rests of spaces with data

The rest of a twisted space without its necks of genus two gets a term and finitely many solutions.
Then the numbers of solutions on the space are those of `SurfaceNeck.IsCylinder.exists_matrices`.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsRest.netPiece`: one neck.
* `FurtherProofs.PropertyP.TwistedHalf.IsRest.netPiece_sheets`: several necks.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {ϑ N K E ι Z : Type} [Fintype Z] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [MulAction (Fin 2 → ℤˣ) N]
  [CompactSpace N] [T2Space N] {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {M : SurfaceNeck}
  {Φ : ℝ × N → M.piece} {X : TwistedSpace} {ε : ℤˣ}

/-- **The rest of a space without one neck**, with data and solutions. -/
theorem TwistedHalf.IsRest.netPiece {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
    [MeasurableSpace (Sheets ℤˣ N)] [BorelSpace (Sheets ℤˣ N)] [Nonempty (Sheets ℤˣ N)]
    {O : TwistedHalf (sheetsFrame id f) (lineEndTurn A) fun y => c (Sheets.proj y)}
    [MeasurableSpace O.toPiece] [BorelSpace O.toPiece]
    {k : M.piece → X.toPiece} {g : O.toPiece → X.toPiece}
    (h : O.IsRest f A c Sheets.mk X (k ∘ Φ) g ε) (hX : X.IsConnected) (hk : Piece.IsPart k)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (sheetsFrame (id : ℤˣ → ℤˣ) f) univ)
    {l : List (Place O.toPiece)} (hl : ∀ p ∈ l, p.region ⊆ {x | O.neckTime x < 1 / 2})
    {P : Perturbation (I := 𝓡 4) O.toPiece.frame pairTwist}
    {C : Insertions O.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) ϑ ℂ} {p : Z → ℤˣ → K}
    {z : Z → (Fin 4 → O.toPiece → ℍ[ℝ]) × (Fin l.length → O.toPiece)}
    {ξ : Z → Fin 4 → O.toPiece → ℍ[ℝ]} {w : Z → Sheets ℤˣ N → ℍ[ℝ]} :
    (O.netPiece hf Sheets.mk P C p z ξ w).IsRest f (fun _ => A) (fun _ => c)
      (Equiv.uniqueProd ℤˣ Unit).symm Φ (fun _ => k) g ε where
  isConnected := hX
  isPart _ := hk
  disjoint := Subsingleton.pairwise
  hasEnds := ⟨isFrameEmbedding_sheetsFrame, ⟨fun x y hxy => Prod.ext (congrArg Sheets.index hxy)
    (congrArg Sheets.proj hxy), fun y => ⟨(Sheets.index y, Sheets.proj y), rfl⟩⟩,
      fun _ _ => rfl, fun _ _ => rfl⟩
  region_subset := hl
  exists_isRest := ⟨N, _, _, _, f, A, c, fun _ => id, Sheets.mk, k ∘ Φ, fun _ =>
    ⟨(Diffeomorph.refl (𝓡 3) N ∞).isLocalDiffeomorph, injective_id, fun _ _ => rfl,
      fun i y => by simp⟩, (Equiv.uniqueProd N Unit).bijective, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ => rfl, h, fun _ _ => rfl⟩

/-- **The rest of a space without several necks** `e a`, with data and solutions. -/
theorem TwistedHalf.IsRest.netPiece_sheets [Finite E] [MeasurableSpace (Sheets E N)]
    [BorelSpace (Sheets E N)] [Nonempty (Sheets E N)] {η : E ≃ ι × ℤˣ}
    {A : ι → N → Matrix (Fin 4) (Fin 4) ℝ} {c : ι → N → ℍ[ℝ]}
    {B : Sheets E N → Matrix (Fin 4) (Fin 4) ℝ} {b : Sheets E N → ℍ[ℝ]}
    {O : TwistedHalf (sheetsFrame (fun a => (η a).2) f) B b} [MeasurableSpace O.toPiece]
    [BorelSpace O.toPiece] {e : ι → M.piece → X.toPiece}
    {A₁ : Sheets ι N → Matrix (Fin 4) (Fin 4) ℝ} {c₁ : Sheets ι N → ℍ[ℝ]}
    {g : O.toPiece → X.toPiece} {φ : ℤˣ → Sheets ι N → Sheets E N}
    (h : O.IsRest (sheetsFrame (fun _ => 1) f) A₁ c₁ φ X
      (fun q => e (Sheets.index q.2) (Φ (q.1, Sheets.proj q.2))) g ε)
    (hφ : ∀ a y, φ (η a).2 (Sheets.mk (η a).1 y) = Sheets.mk a y)
    (hA₁ : ∀ i y, A₁ (Sheets.mk i y) = A i y) (hc₁ : ∀ i y, c₁ (Sheets.mk i y) = c i y)
    (hB : ∀ a y, B (Sheets.mk a y) = (((η a).2 : ℤ) : ℝ) • A (η a).1 y)
    (hb : ∀ a y, b (Sheets.mk a y) = c (η a).1 y) (hX : X.IsConnected)
    (he : ∀ i, Piece.IsPart (e i)) (hed : Pairwise (Disjoint on fun i => range (e i)))
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (sheetsFrame (fun a => (η a).2) f) univ)
    {l : List (Place O.toPiece)} (hl : ∀ p ∈ l, p.region ⊆ {x | O.neckTime x < 1 / 2})
    {P : Perturbation (I := 𝓡 4) O.toPiece.frame pairTwist}
    {C : Insertions O.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) ϑ ℂ} {p : Z → E → K}
    {z : Z → (Fin 4 → O.toPiece → ℍ[ℝ]) × (Fin l.length → O.toPiece)}
    {ξ : Z → Fin 4 → O.toPiece → ℍ[ℝ]} {w : Z → Sheets E N → ℍ[ℝ]} :
    (O.netPiece hf Sheets.mk P C p z ξ w).IsRest f A c η Φ e g ε where
  isConnected := hX
  isPart := he
  disjoint := hed
  hasEnds := ⟨isFrameEmbedding_sheetsFrame, ⟨fun x y hxy => Prod.ext
    (congrArg Sheets.index hxy) (congrArg Sheets.proj hxy),
      fun y => ⟨(Sheets.index y, Sheets.proj y), rfl⟩⟩, hB, hb⟩
  region_subset := hl
  exists_isRest := ⟨Sheets ι N, _, _, _, sheetsFrame (fun _ => 1) f, A₁, c₁, Sheets.mk, φ,
    fun q => e (Sheets.index q.2) (Φ (q.1, Sheets.proj q.2)), fun a => by
      simpa using isFrameEmbedding_sheetsFrame (ε := fun _ : ι => 1) (f := f) a,
    ⟨fun x y hxy => Prod.ext (congrArg Sheets.index hxy) (congrArg Sheets.proj hxy),
      fun y => ⟨(Sheets.index y, Sheets.proj y), rfl⟩⟩, hA₁, hc₁, fun _ _ _ => rfl, h, hφ⟩

end FurtherProofs.PropertyP
