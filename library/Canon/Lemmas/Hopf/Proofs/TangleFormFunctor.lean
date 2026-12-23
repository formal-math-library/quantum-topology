import Canon.Lemmas.Hopf.Proofs.LyubashenkoNumber
import Canon.Lemmas.FurtherNotions.UndirectedTangle.Drawn
import Canon.Lyubashenko.Proofs.Contraction.Opening

/-!
# The tangle form of a diagram and the ribbon functor

Let `A` be a finite-dimensional ribbon Hopf algebra with universal R-matrix `R` and pivotal element
`κ`.  The linear form `Hopf.tangleForm ρ R κ T` of a diagram `T` of a bottom tangle is the morphism
that the ribbon functor of the modules of `A` assigns to the tangle that `T` draws.

## Main results

* `TangleB.FramedHom.HasSameFraming.eq_of_noCircles`: the directions of a framed tangle without
  closed components are determined by those at its ends.
* `Hopf.exists_cutTangle_apply_eq_tangleForm`: the tangle form is the value of the ribbon functor.
-/

open CategoryTheory MonoidalCategory TensorProduct Canon Canon.SlicedTangle
open Autonomous Autonomous.WordCat TangleB TangleB.RibbonCat
open Diagram Diagram.Sliced Lyubashenko Lyubashenko.Contraction
open FurtherTheory.CylinderValues (slabPicture)
open FurtherNotions (UndirectedTangle)
open FurtherNotions.UndirectedTangle (pictures rowPictures wider)

/-- Two classes of framed tangles without closed components that have the same framing and the same
directions at their ends are equal. -/
theorem TangleB.FramedHom.HasSameFraming.eq_of_noCircles {v w : List Bool} {f f' : FramedHom v w}
    (h : f.HasSameFraming f') (hf : f.NoCircles) : f' = f := by
  obtain ⟨a, T, hT⟩ := hf
  obtain ⟨r, hr⟩ := h.exists_isClassOf_reverse_circles hT
  obtain rfl : r = fun _ => false := funext fun j => j.elim0
  exact FramedHom.IsClassOf.eq hr hT

namespace Hopf

universe u v

section Pictures

variable {κ : Type*}

/-- The picture of a slice without directions and colours. -/
def slicePicture (x : Slice κ (NoCoupon κ)) : ℕ × (Bool ⊕ Bool) × ℕ :=
  (x.left.length, (match x.gen with
    | .crossing _ _ o => .inl o
    | .cup _ => .inr true
    | .cap _ => .inr false
    | .coupon box => nomatch box), x.right.length)

/-- A word of slabs with the events of a word of slices has its pictures. -/
theorem map_slabPicture_eq_map_slicePicture : ∀ {w : List (Slice κ (NoCoupon κ))}
    {s : List (TangleEnd κ)} {W : List (Slab sig)} {v : List Bool}, SlicedTangle.IsPath s w [] →
      WordCat.IsPath v W [] → v.length = s.length → W.map evOfSlab = evs w →
        W.map slabPicture = w.map slicePicture
  | [], _, W, _, _, _, _, e => by
    rw [List.map_eq_nil_iff.1 e]
    rfl
  | ⟨l, g, r⟩ :: w, _, [], _, _, _, _, e => by cases g <;> simp [evs, evOf] at e
  | ⟨l, g, r⟩ :: w, _, ⟨l', g', r'⟩ :: W, _, ⟨rfl, h⟩, ⟨rfl, h'⟩, hl, e => by
    obtain ⟨e₁, e₂⟩ := List.cons.inj e
    suffices H : (Slab.tgt ⟨l', g', r'⟩).length = (Slice.tgt ⟨l, g, r⟩).length ∧
        slabPicture ⟨l', g', r'⟩ = slicePicture ⟨l, g, r⟩ by
      rw [List.map_cons, List.map_cons, H.2, map_slabPicture_eq_map_slicePicture h h' H.1 e₂]
    cases g with
    | coupon box => exact nomatch box
    | _ =>
      rcases g' with ⟨p, c, d⟩ | c | c <;> simp [evOf, evOfSlab] at e₁
      simp [e₁, Slab.src, Slice.src, Gen.dom, Generator.src] at hl
      simp [e₁, hl, Slab.tgt, Slice.tgt, Gen.cod, Generator.tgt, slabPicture, slicePicture]

/-- The slices of a piece have its picture. -/
theorem map_slicePicture_slices (dir : ℕ × ℕ → TangleEnd κ) (P : Piece) :
    (P.slices dir).map slicePicture =
      (rowPictures [P.kind]).map (wider (simpleEnds P.left false) (simpleEnds P.right true)) := by
  obtain ⟨j, l, e, r⟩ := P
  cases e <;> simp [Piece.slices, Piece.gen, rowPictures, slicePicture, wider, Piece.leftPoints,
    Piece.rightPoints] <;> rfl

/-- The slices of a row have its pictures. -/
theorem map_slicePicture_rowPieces (dir : ℕ × ℕ → TangleEnd κ) (j : ℕ) : ∀ s₁ s : List Elementary,
    (toSlices dir (rowPieces j s₁ s)).map slicePicture =
      (rowPictures s).map (wider (simpleEnds s₁ false) 0)
  | s₁, [] => rfl
  | s₁, e :: s => by
    have ih := map_slicePicture_rowPieces dir j (s₁ ++ [e]) s
    rw [toSlices] at ih
    rw [rowPieces, toSlices, List.flatMap_append, List.map_append, ih, List.flatMap_singleton,
      map_slicePicture_slices, show rowPictures (e :: s) = _ from
        FurtherNotions.UndirectedTangle.rowPictures_append [e] s]
    simp [Function.comp_def, FurtherNotions.UndirectedTangle.wider_wider, simpleEnds]

/-- The slices of a diagram in rows have its pictures. -/
theorem map_slicePicture_wordPieces (dir : ℕ × ℕ → TangleEnd κ) :
    ∀ (j : ℕ) (T : List (List Elementary)),
      (toSlices dir (wordPieces j T)).map slicePicture = pictures T
  | _, [] => rfl
  | j, s :: T => by
    have ih := map_slicePicture_wordPieces dir (j + 1) T
    have h := map_slicePicture_rowPieces dir j [] s
    simp only [toSlices] at ih h
    simp [wordPieces, toSlices, ih, h, pictures, simpleEnds, FurtherNotions.UndirectedTangle.wider_zero]

end Pictures

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A] [Module.Finite k A]
  [BraidedCategory (FDRep k A)] {R : A ⊗[k] A} {κ : A}

attribute [local instance] FDRep.rigidCategory

/-- **`Hopf.tangleForm` is the value of the ribbon functor.**  Let `(A, R, κ)` be a
finite-dimensional ribbon Hopf algebra and `C` the category of its finite-dimensional modules, with
the braiding of `R` and the twist `θ` by which `ν = ∑ R'' κ R'` acts.  A diagram `T` of a bottom
tangle draws exactly one framed tangle `t` whose ends have the directions of a tangle cut out of a
link, and `t` is cut out of a framed link.  Colour its strands by a module `X`, and let `x` and `b`
be dual bases of `X` and `X∨`.  The morphism `X ⊗ X∨ ⊗ ⋯ ⊗ X ⊗ X∨ ⟶ 𝟙` that the ribbon functor of
`C` assigns to `t` takes `x (a 1) ⊗ b (c 1) ⊗ ⋯ ⊗ x (a m) ⊗ b (c m)` to the entry of
`Hopf.tangleForm ρ R κ T` at `a` and `c`, where `ρ` is the matrix representation of `X∨` in the
basis `b`. -/
theorem exists_cutTangle_apply_eq_tangleForm (hR : IsUniversalRMatrix k R)
    (hκ : IsPivotalElem k κ)
    (hβ : ∀ X Y : FDRep k A, (β_ X Y).hom.1 =
      (TensorProduct.comm k X.V Y.V).toLinearMap ∘ₗ FDRep.tensorAction X Y R)
    {θ : 𝟭 (FDRep k A) ≅ 𝟭 (FDRep k A)} (hθ : TensorCat.IsRibbon θ)
    (ht : ∀ X, (θ.hom.app X).1 = X.ρ (twistElement k R κ)) {T : List (List Elementary)} {m : ℕ}
    (hT : IsBottomTangle T m) :
    ∃ (K : Knot.FramedLink (ℝ × ℝ × ℝ) m) (t : FT.of (cutWord m) ⟶ FT.of [])
      (h : IsCutTangle t K),
      (∀ f : FramedHom (cutWord m) [],
        UndirectedTangle.ofClass f (length_cutWord m) rfl = UndirectedTangle.ofRows T hT.1 ↔
          f = t) ∧
      ∀ (X : FDRep k A) (n : ℕ) (b : Module.Basis (Fin n) k (ᘁX : FDRep k A).V) (x : Fin n → X.V),
        (∀ i (φ : Module.Dual k X.V), b.coord i φ = φ (x i)) → ∀ a c : Fin m → Fin n,
          (cTangleMorphism hθ h fun _ => X).1
              (FDRep.cutTensor m (fun _ => X) fun j => x (a j) ⊗ₜ[k] b (c j)) =
            tangleForm (toMatrixRep b) R κ T
              ((List.finRange m).flatMap fun j => [(false, a j), (true, c j)]) := by
  obtain rfl := FDRep.eq_braidedCategory hR _ hβ
  obtain ⟨W, h, K, hW, hf⟩ := exists_isCutTangle_bottomTangle hT.toDiagram
  refine ⟨K, _, hf, fun f => ?_, fun X n b x hx a c =>
    cTangleMorphism_cutTensor_eq_tangleForm hR hκ hθ ht hx hf h rfl a c hT.1 hW⟩
  have e := UndirectedTangle.ofRows_eq hT.1
    ((map_slabPicture_eq_map_slicePicture hT.toDiagram.diagram.isPath h
      (by simp [length_cutWord, Nat.mul_comm]) hW).trans (map_slicePicture_wordPieces _ 0 T)) h
    (length_cutWord m) rfl
  refine (iff_of_eq (congrArg (_ = ·) e)).trans (UndirectedTangle.ofClass_eq_iff.trans
    ⟨fun H => H.symm.eq_of_noCircles hf.1, ?_⟩)
  rintro rfl
  exact .refl _

end Hopf
