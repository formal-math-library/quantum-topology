import Canon.Bridge.Proofs.Skein.SpaceBracket
import Canon.Lemmas.Links2.Proofs.FramedLink.Basic
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Separation

/-!
# Links of space are multiples of the empty link

`Canon.BHMVPlanar.SpanSpace` says that every framed link of `ℝ³` is a multiple of the empty link in
the skein module of curves with a vector field.  In the official skein module of `ℝ³` this is the
statement that the class of the empty link spans, which holds by `Skein.SkeinModule.span_mk_empty`.
-/

open Skein.OtherBridge
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.BHMV

/-- The empty union of annuli thickens the link without components. -/
theorem thickens_empty {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] :
    FramedLink.Thickens (∅ : Skein.FramedLink I M) (Canon.FramedLink.emptyLink I M) := by
  refine ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0⟩, ?_, fun i => i.elim0⟩
  refine (Set.eq_empty_of_forall_notMem fun x hx => ?_).symm
  obtain ⟨i, -⟩ := hx
  exact i.elim0

/-- The framed links of `ℝ³` are multiples of the empty link exactly when the class of the empty
link spans the official skein module of `ℝ³`. -/
theorem spanSpace_iff (R : Type*) [CommRing R] (A : Rˣ) :
    Canon.BHMVPlanar.SpanSpace R A ↔
      Submodule.span R {Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) R A ∅} = ⊤ := by
  have h0 := spaceEquivOther_mk A (thickens_empty (I := 𝓡 3)
    (M := EuclideanSpace ℝ (Fin 3))).linkClass_eq
  constructor
  · intro h
    rw [eq_top_iff, ← Skein.SkeinModule.span_range_mk, Submodule.span_le]
    rintro _ ⟨K, rfl⟩
    obtain ⟨L, hL⟩ := FramedLink.exists_thickened K
    obtain ⟨t, ht⟩ := h L
    refine Submodule.mem_span_singleton.2 ⟨t, ?_⟩
    rw [← spaceEquivOther_mk A hL.linkClass_eq, ht, map_smul, h0]
  · intro h L
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1
      (h ▸ Submodule.mem_top (x := spaceEquivOther A (Canon.SkeinModule.mk _ R A L)))
    refine ⟨t, (spaceEquivOther A).injective ?_⟩
    rw [map_smul, h0, ht]

end Published2.Links.BHMV
