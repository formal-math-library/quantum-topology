/-
Simple `C_k`-moves between classes of string links and between the links that they trace.
-/
import Canon.Clasper.StringLinkFiltration
import Canon.Lemmas.Clasper.VerticalSurgery
import Canon.Lemmas.Links2.Proofs.Clasper.SimpleCkMove
import Canon.Lemmas.Links2.Proofs.StringLink.Isotopy

/-!
# `C_k`-moves between classes of string links

The monoid of string links in a thickened surface consists of the isotopy classes of string links in
vertical position, and a simple `C_k`-move between two classes is surgery on a clasper between
representatives. These moves generate the same relation as the simple `C_k`-moves and the ambient
isotopies between all links with the same end points.

## Main results

* `Published2.Links.VerticalStringLink.exists_equivalent_toStringLink`: every string link is
  equivalent to one in vertical position.
* `Published2.Links.Clasper.eqvGen_isSimpleCStep_iff`: the two relations agree.
-/

open Set Filter Clasper
open scoped Manifold ContDiff Topology

namespace Published2.Links

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [T2Space S] [ChartedSpace H S] [IsManifold I ∞ S] {n : ℕ} {x : Fin n ↪ I.interior S}

namespace VerticalStringLink

open Clasper.CylinderLink

/-- Every string link over a surface is equivalent to one in vertical position. -/
theorem exists_equivalent_toStringLink (hE : Module.finrank ℝ E = 2)
    (L : StringLink I fun i => (x i : S)) :
    ∃ γ : Clasper.VerticalStringLink I x, L.Equivalent γ.toStringLink := by
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := ContinuousLinearEquiv.ofFinrankEq (by simp [hE])
  have hy : ∀ i, (I.transContinuousLinearEquiv e).IsInteriorPoint (x i : S) := fun i =>
    isInteriorPoint_transContinuousLinearEquiv e (x i).2
  have hxi : Function.Injective fun i => (x i : S) := fun i j hij => x.injective (Subtype.ext hij)
  obtain ⟨g, hg, he⟩ := exists_equivalent_straight hy hxi (carried e L)
  obtain ⟨L', hL'⟩ := Link.exists_mapDiffeomorph_eq (cylinderDiffeomorph I e)
    (P := fun p : Fin n × Bool => ((x p.1 : S), if p.2 then 1 else 0)) (fun _ => rfl)
    (ofSurface hy g)
  have hc : carried e L' = ofSurface hy g := hL'
  obtain ⟨η, hη, hη2, hb, ht⟩ :=
    Canon.SurfaceStringLink.exists_straight_of_isStraightNearEnds (γ := g.arcs) hg
  obtain ⟨γ, rfl⟩ := exists_toStringLink_eq L' hη fun i t h => by
    have h0 : L'.arc i t = g.arcs i t := congrFun (congrFun (congrArg Link.arc hL') i) t
    have h1 : Canon.SurfaceStringLink.cylinderPoint (x i : S) t = ((x i : S), t) :=
      Prod.ext rfl (projIcc_val zero_le_one t)
    rw [h0, ← h1]
    exact h.elim (fun h => hb i t ⟨t.2.1, h⟩) fun h => ht i t ⟨h, t.2.2⟩
  exact ⟨γ, (carried_equivalent_iff e).1 (hc ▸ he)⟩

end VerticalStringLink

namespace Clasper

open Published2.Links.VerticalStringLink (isotopic_iff_equivalent exists_equivalent_toStringLink)

variable (o : Manifold.Orientation I S)

/-- A simple `C_k`-move on the link of a string link in vertical position is a move of classes. -/
theorem exists_isSimpleCStep {k : ℕ} {γ : VerticalStringLink I x}
    {η : StringLink I fun i => (x i : S)}
    (h : γ.toStringLink.IsSimpleCMove (o.prod (Manifold.Orientation.icc 0 1)) k η) :
    ∃ γ' : VerticalStringLink I x, StringLinkClass.IsSimpleCStep o k (.mk γ) (.mk γ') ∧
      γ'.toStringLink.Equivalent η := by
  obtain ⟨T, η₁, ht, hst, hsi, hk, ⟨f, hf, harc, -⟩, he⟩ := h
  obtain ⟨γ', hs, harc'⟩ := γ.exists_isSurgery_of_isSurgeryMap hf
  refine ⟨γ', ⟨γ, γ', T, rfl, rfl, ht, hst, hsi, hk, hs⟩, ?_⟩
  rwa [show γ'.toStringLink = η₁ from
    Link.ext (fun i t => (harc' i t).trans (harc i t).symm) fun j => j.elim0]

/-- **`C_k`-equivalence of string links.** The classes of two string links in vertical position are
joined by simple `C_k`-moves of classes exactly when the links are joined by simple `C_k`-moves and
ambient isotopies of links. -/
theorem eqvGen_isSimpleCStep_iff [hE : Fact (Module.finrank ℝ E = 2)] (k : ℕ)
    (γ γ' : VerticalStringLink I x) :
    Relation.EqvGen (StringLinkClass.IsSimpleCStep o k) (StringLinkClass.mk γ)
        (StringLinkClass.mk γ') ↔
      γ.toStringLink.SimpleCEquivalent (o.prod (Manifold.Orientation.icc 0 1)) k
        γ'.toStringLink := by
  have hiso : ∀ {δ δ' : VerticalStringLink I x}, StringLinkClass.mk δ = StringLinkClass.mk δ' ↔
      δ.toStringLink.Equivalent δ'.toStringLink :=
    StringLinkClass.mk_eq_mk_iff.trans (isotopic_iff_equivalent hE.out)
  constructor
  · suffices key : ∀ a b, Relation.EqvGen (StringLinkClass.IsSimpleCStep o k) a b →
        ∀ γ γ' : VerticalStringLink I x, .mk γ = a → .mk γ' = b →
          γ.toStringLink.SimpleCEquivalent (o.prod (Manifold.Orientation.icc 0 1)) k
            γ'.toStringLink from fun h => key _ _ h γ γ' rfl rfl
    intro a b h
    induction h with
    | rel a b h =>
      rintro γ γ' hγ hγ'
      obtain ⟨δ, δ', T, hδ, hδ', ht, hst, hsi, hk, hs⟩ := h
      exact .trans _ _ _ (.rel _ _ (.inr (hiso.1 (hγ.trans hδ.symm)))) (.trans _ _ _
        (.rel _ _ (.inl ⟨T, δ'.toStringLink, ht, hst, hsi, hk, hs, Link.Equivalent.refl _⟩))
          (.rel _ _ (.inr (hiso.1 (hδ'.trans hγ'.symm)))))
    | refl a => exact fun γ γ' hγ hγ' => .rel _ _ (.inr (hiso.1 (hγ.trans hγ'.symm)))
    | symm a b _ ih => exact fun γ γ' hγ hγ' => .symm _ _ (ih γ' γ hγ' hγ)
    | trans a b c _ _ ih ih' =>
      intro γ γ' hγ hγ'
      obtain ⟨δ, hδ⟩ := StringLinkClass.exists_mk_eq b
      exact .trans _ _ _ (ih γ δ hγ hδ) (ih' δ γ' hδ hγ')
  · suffices key : ∀ η η' : StringLink I fun i => (x i : S),
        η.SimpleCEquivalent (o.prod (Manifold.Orientation.icc 0 1)) k η' →
          ∀ γ γ' : VerticalStringLink I x, γ.toStringLink.Equivalent η →
            γ'.toStringLink.Equivalent η' →
              Relation.EqvGen (StringLinkClass.IsSimpleCStep o k) (.mk γ) (.mk γ') from
      fun h => key _ _ h γ γ' (Link.Equivalent.refl _) (Link.Equivalent.refl _)
    intro η η' h
    induction h with
    | rel η η' h =>
      intro γ γ' hγ hγ'
      rcases h with h | h
      · obtain ⟨δ, hδ, he⟩ := exists_isSimpleCStep o
          (SimpleCkMove.isSimpleCMove_of_equivalent h hγ.symm)
        exact hiso.2 (he.trans hγ'.symm) ▸ .rel _ _ hδ
      · exact hiso.2 (hγ.trans (h.trans hγ'.symm)) ▸ .refl _
    | refl η => exact fun γ γ' hγ hγ' => hiso.2 (hγ.trans hγ'.symm) ▸ .refl _
    | symm η η' _ ih => exact fun γ γ' hγ hγ' => .symm _ _ (ih γ' γ hγ' hγ)
    | trans η₁ η₂ η₃ _ _ ih ih' =>
      intro γ γ' hγ hγ'
      obtain ⟨δ, hδ⟩ := exists_equivalent_toStringLink hE.out η₂
      exact .trans _ _ _ (ih γ δ hγ hδ.symm) (ih' δ γ' hδ.symm hγ')

end Clasper

end Published2.Links
