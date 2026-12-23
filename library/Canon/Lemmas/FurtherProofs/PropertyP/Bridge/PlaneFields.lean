/-
Complex structures of parts over the plane.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartInverse
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PlaneUnion
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.DisjointParts

/-!
# Complex structures of parts over the plane

A part of a space which is a covering of the product of the plane and a surface may have the complex
structure of the product over some part of the plane only.

## Main definitions

* `FurtherProofs.PropertyP.SurfaceNeck.CarriesPlane`

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.IsPlaneCopy.carriesPlane`: the complex structure comes from
  a copy.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- The complex structure on disjoint open parts. -/
theorem Piece.carriesField_of_disjoint {G A : Type} [Group G] {q : G → ℍ[ℝ]} {W Y : Piece G q}
    {σ : W → Y} (hσ : IsPart σ) {O : A → Opens W} (hO : ∀ a (g : G), ∀ x ∈ O a, g • x ∈ O a)
    (hOd : ∀ a b x, x ∈ O a → x ∈ O b → a = b) {U : Opens W}
    (hU : ∀ (g : G), ∀ x ∈ U, g • x ∈ U) (hUO : ∀ x, x ∈ U ↔ ∃ a, x ∈ O a) {s : W → ℍ[ℝ]}
    {s' : Y → ℍ[ℝ]} (hs : ∀ a, CarriesField (X := W.restrict (O a) (hO a)) (fun x : O a => σ x)
      (fun x : O a => s x) s') :
    CarriesField (X := W.restrict U hU) (fun x : U => σ x) (fun x : U => s x) s' := by
  obtain ⟨m, -, hm, hmσ⟩ := exists_map_of_disjoint (hO := hO) hOd hU hUO
    (φ := fun a (x : O a) => σ x) (fun a => hσ.comp (isEmbedding_val (O a) (hO a)).isPart)
    (fun a b (x : O a) (y : O b) hxy => hOd a b x x.2 (by rw [hσ.injective hxy]; exact y.2)) hs
  have h1 : (fun x : U => σ x) = m := funext fun x => by
    obtain ⟨a, ha⟩ := (hUO x).1 x.2
    exact (hmσ a x ha x.2).symm
  exact h1 ▸ hm

namespace SurfaceNeck

variable {K : SurfaceNeck} {F F' : Fin 2 → ℂ → ℂ} {O O' : Opens ℂ} {h : IsPlaneLabelling F O}
  {h' : IsPlaneLabelling F' O'} {X Y : Piece (Fin 2 → ℤˣ) pairTwist}

/-- Over the part `P` of the plane, the part `σ` has the complex structure of the product. -/
def CarriesPlane (σ : K.planePiece h → X) (s : X → ℍ[ℝ]) (P : Set ℂ) : Prop :=
  ∀ (U : Opens (K.planePiece h)) (hU : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U),
    (∀ x ∈ U, (K.planeBase h x).1 ∈ P) →
    Piece.CarriesField (X := (K.planePiece h).restrict U hU) (fun x : U => σ x)
      (fun x : U => normalField K.normal (K.planeBase h x).2) s

/-- The points over an open part of the plane. -/
def planePart (h : IsPlaneLabelling F O) (P : Opens ℂ) : Opens (K.planePiece h) :=
  ⟨{x | (K.planeBase h x).1 ∈ P},
    P.2.preimage (continuous_fst.comp K.contMDiff_planeBase.continuous)⟩

theorem smul_mem_planePart (P : Opens ℂ) (g : Fin 2 → ℤˣ) (x : K.planePiece h)
    (hx : x ∈ planePart h P) : g • x ∈ planePart h P := by
  show (K.planeBase h (g • x)).1 ∈ P
  rwa [planeBase_smul]

/-- The complex structure of the product. -/
theorem isField_planePiece (h : IsPlaneLabelling F O) :
    Piece.IsField (X := K.planePiece h) fun x => normalField K.normal (K.planeBase h x).2 :=
  ⟨K.isStableFrame.contMDiff_normalField.comp (contMDiff_snd.comp K.contMDiff_planeBase),
    fun _ => K.isStableFrame.normal_mul_self _, fun g x => by rw [planeBase_smul]⟩

theorem carriesPlane_of_carriesField {σ : K.planePiece h → X} {s : X → ℍ[ℝ]}
    (H : Piece.CarriesField σ (fun x => normalField K.normal (K.planeBase h x).2) s)
    (hσ : Piece.IsPart σ) (P : Set ℂ) : CarriesPlane σ s P := fun U hU _ =>
  H.comp ((Piece.isEmbedding_val U hU).carriesField fun _ => rfl) hσ
    (Piece.isEmbedding_val U hU).isPart

namespace CarriesPlane

variable {σ : K.planePiece h → X} {s : X → ℍ[ℝ]} {P P' : Set ℂ}

theorem mono (H : CarriesPlane σ s P) (hP : P' ⊆ P) : CarriesPlane σ s P' := fun U hU hUP =>
  H U hU fun x hx => hP (hUP x hx)

theorem carriesField (H : CarriesPlane σ s univ) (hσ : Piece.IsPart σ) :
    Piece.CarriesField σ (fun x => normalField K.normal (K.planeBase h x).2) s := by
  have h1 : ∀ x : K.planePiece h, x ∈ (⊤ : Opens (K.planePiece h)) := fun _ => trivial
  let w : K.planePiece h → ℍ[ℝ] := fun x => normalField K.normal (K.planeBase h x).2
  obtain ⟨h2, h3⟩ := Piece.IsPart.id.codRestrict (s := w) (s' := w)
    (Piece.IsEmbedding.id.carriesField fun _ => rfl) ⊤ (fun _ _ _ => h1 _) h1
  exact (H ⊤ (fun _ _ _ => h1 _) fun _ _ => trivial).comp h3
    (hσ.comp (Piece.isEmbedding_val ⊤ fun _ _ _ => h1 _).isPart) h2

theorem map (H : CarriesPlane σ s P) (hσ : Piece.IsPart σ) {g : X → Y} (hg : Piece.IsPart g)
    {s' : Y → ℍ[ℝ]} {V : Opens X} {hV : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ V, g • x ∈ V}
    (hgV : Piece.CarriesField (X := X.restrict V hV) (fun x : V => g x) (fun x : V => s x) s')
    (hσV : ∀ x, (K.planeBase h x).1 ∈ P → σ x ∈ V) : CarriesPlane (g ∘ σ) s' P :=
  fun U hU hUP => by
  obtain ⟨h1, h2⟩ := (hσ.comp (Piece.isEmbedding_val U hU).isPart).codRestrict (H U hU hUP) V hV
    fun x : U => hσV x (hUP x x.2)
  exact hgV.comp h2 (hg.comp (Piece.isEmbedding_val V hV).isPart) h1

theorem union (H : CarriesPlane σ s P) (H' : CarriesPlane σ s P') (hσ : Piece.IsPart σ)
    (hP : IsOpen P) (hP' : IsOpen P') (hd : Disjoint P P') : CarriesPlane σ s (P ∪ P') :=
  fun U hU hUP => by
  let O₀ : Bool → Opens ℂ := fun i => cond i ⟨P, hP⟩ ⟨P', hP'⟩
  have h1 : ∀ i (g : Fin 2 → ℤˣ), ∀ x ∈ U ⊓ planePart h (O₀ i), g • x ∈ U ⊓ planePart h (O₀ i) :=
    fun i g x hx => ⟨hU g x hx.1, smul_mem_planePart _ g x hx.2⟩
  refine Piece.carriesField_of_disjoint (s := fun x => normalField K.normal (K.planeBase h x).2) hσ
    h1 (fun i j x hi hj => ?_) hU (fun x => ?_) fun i => ?_
  · rcases i with _ | _ <;> rcases j with _ | _
    exacts [rfl, (disjoint_left.1 hd hj.2 hi.2).elim, (disjoint_left.1 hd hi.2 hj.2).elim, rfl]
  · refine ⟨fun hx => ?_, fun ⟨_, hx⟩ => hx.1⟩
    rcases hUP x hx with h2 | h2
    exacts [⟨true, hx, h2⟩, ⟨false, hx, h2⟩]
  · rcases i with _ | _
    exacts [H' _ (h1 false) fun x hx => hx.2, H _ (h1 true) fun x hx => hx.2]

end CarriesPlane

namespace IsPlaneCopy

variable {σ : K.planePiece h → X} {χ : K.planePiece h' → X} {φ : ℂ → ℂ} {P : Set ℂ}
  (H : IsPlaneCopy σ χ φ P)

include H

theorem map (g : X → Y) : IsPlaneCopy (g ∘ σ) (g ∘ χ) φ P := fun U hU hP =>
  (H U hU hP).imp fun _ hκ => ⟨hκ.1, hκ.2.1, fun x =>
    ⟨(hκ.2.2 x).1, congrArg g (hκ.2.2 x).2⟩⟩

theorem exists_eq (hP : IsOpen P) {x : K.planePiece h} (hx : (K.planeBase h x).1 ∈ P) :
    ∃ y, χ y = σ x ∧ K.planeBase h' y = (φ (K.planeBase h x).1, (K.planeBase h x).2) := by
  obtain ⟨κ, -, -, hκ⟩ := H _ (smul_mem_planePart ⟨P, hP⟩) fun _ => id
  exact ⟨κ ⟨x, hx⟩, (hκ ⟨x, hx⟩).2, (hκ ⟨x, hx⟩).1⟩

theorem exists_eq_copy (hσ : Piece.IsPart σ) (hχ : Piece.IsPart χ) (hP : IsOpen P) {w : ℂ}
    (hw : w ∈ O) (hwP : w ∈ P) {y : K.planePiece h'} (hy : φ w = (K.planeBase h' y).1) :
    ∃ x, σ x = χ y ∧ K.planeBase h x = (w, (K.planeBase h' y).2) := by
  obtain ⟨x, hx⟩ := exists_planeBase_eq (K := K) (h := h) (p := (w, (K.planeBase h' y).2)) hw
  obtain ⟨z, hz, hzb⟩ := H.exists_eq hP (x := x) (by rwa [hx])
  rw [hx] at hzb
  obtain ⟨g, hg⟩ := planeBase_eq_iff.1 (hzb.trans (Prod.ext hy rfl))
  exact ⟨g • x, by rw [hσ.map_smul, ← hz, ← hg, hχ.map_smul], by rw [planeBase_smul, hx]⟩

/-- The complex structure of the copy gives that of the part. -/
theorem carriesPlane (hχ : Piece.IsPart χ) {s : X → ℍ[ℝ]} {E : Opens ℂ}
    (h₁ : CarriesPlane χ s E) {P' : Set ℂ} (hP' : ∀ w ∈ O, w ∈ P' → w ∈ P ∧ φ w ∈ E) :
    CarriesPlane σ s P' := fun U hU hUP => by
  obtain ⟨κ, hκ, hκs, hκb⟩ := H U hU fun x hx => (hP' _ (planeBase_mem x) (hUP x hx)).1
  have h1 : ∀ x : U, κ x ∈ planePart h' E := fun x => by
    show (K.planeBase h' (κ x)).1 ∈ E
    rw [(hκb x).1]
    exact (hP' _ (planeBase_mem x.1) (hUP x x.2)).2
  obtain ⟨h2, h3⟩ := hκ.codRestrict hκs _ (smul_mem_planePart E) h1
  have h4 := (h₁ _ (smul_mem_planePart E) fun _ => id).comp h3
    (hχ.comp (Piece.isEmbedding_val _ (smul_mem_planePart E)).isPart) h2
  exact (congrArg (Piece.CarriesField (X := (K.planePiece h).restrict U hU) · _ s)
    (funext fun x => (hκb x).2)).mp h4

/-- The complex structure of the part gives that of the copy. -/
theorem carriesPlane_copy (hσ : Piece.IsPart σ) (hP : IsOpen P) {s : X → ℍ[ℝ]}
    (h₁ : CarriesPlane σ s P) {E : Set ℂ} (hE : ∀ w ∈ O', w ∈ E → ∃ w' ∈ O, w' ∈ P ∧ φ w' = w) :
    CarriesPlane χ s E := fun U hU hUE => by
  obtain ⟨κ, hκ, hκs, hκb⟩ := H _ (smul_mem_planePart ⟨P, hP⟩) fun _ => id
  obtain ⟨l, hl, hl', hls⟩ := hκ.exists_inverse hκs U hU fun x hx => by
    obtain ⟨w, hw, hwP, hwx⟩ := hE _ (planeBase_mem x) (hUE x hx)
    obtain ⟨y, hy⟩ := exists_planeBase_eq (K := K) (h := h) (p := (w, (K.planeBase h' x).2)) hw
    have hyP : y ∈ planePart h ⟨P, hP⟩ := by
      show (K.planeBase h y).1 ∈ P
      rwa [hy]
    have h2 : K.planeBase h' (κ ⟨y, hyP⟩) = K.planeBase h' x := by
      rw [(hκb _).1, hy]
      exact Prod.ext hwx rfl
    obtain ⟨g, hg⟩ := planeBase_eq_iff.1 h2
    exact ⟨_, (hκ.map_smul g _).trans hg⟩
  have h3 := (h₁ _ (smul_mem_planePart ⟨P, hP⟩) fun _ => id).comp hls
    (hσ.comp (Piece.isEmbedding_val _ _).isPart) hl'
  have h4 : (fun x => σ x.1) ∘ l = fun x : U => χ x := funext fun x =>
    (hκb (l x)).2.symm.trans (congrArg χ (hl x))
  exact (congrArg (Piece.CarriesField (X := (K.planePiece h').restrict U hU) · _ s) h4).mp h3

end IsPlaneCopy

end SurfaceNeck

end FurtherProofs.PropertyP
