import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian
import Canon.Lemmas.InfinityCat.FinalOfHomotopyBijective
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.LocalObjects.Orth
import Canon.Lemmas.InfinityCat.Representability.SquareExtension

/-!
# Contractible fibres from a final object over a final object

Let `q : E ⟶ C` lift homotopies from the end `1`. If a strongly final vertex of `E` lies over a
strongly final vertex of `C`, all spheres in the fibres of `q` fill. Taking `E = F / d` this turns
representability in homotopy categories into contractibility of mapping spaces: if `C` has a
final object `z` with an edge `F z ⟶ d` through which all arrows `F a ⟶ d` factor, the spaces
of morphisms `F a ⟶ d` are contractible.

## Main results

* `InfinityCat.exists_fibre_filler`: the filling.
* `InfinityCat.exists_filler_of_homMk`: the case of arrows out of the values of a functor.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- Spheres in the fibres of a map that lifts homotopies from the end `1` fill, when a strongly
final vertex lies over a strongly final vertex. -/
theorem exists_fibre_filler {E C : SSet.{u}} {q : E ⟶ C} (hq : LiftsHomotopiesFromOne q)
    {e : E _⦋0⦌} (he : IsStronglyFinal e) (hz : IsStronglyFinal (q.app _ e)) {a : C _⦋0⦌}
    {m : ℕ} (f : (∂Δ[m] : SSet.{u}) ⟶ E) (hf : f ≫ q = SSet.const a) :
    ∃ F : Δ[m] ⟶ E, ∂Δ[m].ι ≫ F = f ∧ F ≫ q = SSet.const a := by
  have hconst : ∀ {B : SSet.{u}} (x : C _⦋0⦌) (b : B _⦋0⦌),
      (SSet.const x : B ⟶ C).app _ b = x := fun x b => InitialVertex.const_app_zero x b
  obtain ⟨g⟩ := exists_hom_bot_tensor (∂Δ[m] : SSet.{u}) Δ[1] E
  obtain ⟨G, G₀, G₁, -⟩ := he.exists_extension_ends g f (SSet.const e)
    (Subcomplex.isInitialBot.hom_ext _ _) (Subcomplex.isInitialBot.hom_ext _ _)
    fun n b _ => InitialVertex.const_app_zero e _
  obtain ⟨H, H₀, H₁, HS⟩ := hz.exists_extension_ends (S := (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex))
    (G ≫ q) (SSet.const a) (SSet.const (q.app _ e))
    (by rw [reassoc_of% G₀, hf, comp_const]) (by rw [reassoc_of% G₁, const_comp, comp_const])
    fun n b _ => hconst _ _
  obtain ⟨L, LS, -, Lq⟩ := hq (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex) H G (SSet.const e) HS.symm
    (by rw [H₁, const_comp]) (by rw [G₁, comp_const])
  refine ⟨ι₀ ≫ L, ?_, by rw [Category.assoc, Lq, H₀]⟩
  rw [← G₀, ← LS, ι₀_comp_assoc]

/-- If arrows from the values of `F` to `d` factor in the homotopy category through an arrow out
of the value at a strongly final vertex, the spaces of morphisms from those values to `d` are
contractible, `C` having and `F` preserving colimits of boundaries. -/
theorem exists_filler_of_homMk {C D : SSet.{u}} [Quasicategory C] [Quasicategory D] (F : C ⟶ D)
    (hC : ∀ n : ℕ, HasColimitsOfShape (∂Δ[n + 1] : SSet.{u}) C)
    (hF : ∀ n : ℕ, PreservesColimitsOfShape (∂Δ[n + 1] : SSet.{u}) F)
    {d : D _⦋0⦌} {z : C _⦋0⦌} (hz : IsStronglyFinal z) (ε : Edge (F.app _ z) d)
    (hsurj : ∀ (x : C _⦋0⦌) (δ : Edge (F.app _ x) d), ∃ f : Edge x z,
      Truncated.HomotopyCategory.homMk (f.map F).toTruncated ≫
        Truncated.HomotopyCategory.homMk ε.toTruncated =
          Truncated.HomotopyCategory.homMk δ.toTruncated)
    (a : C _⦋0⦌) {m : ℕ} (s : (∂Δ[m] : SSet.{u}) ⟶ altSliceOver (SSet.yonedaEquiv.symm d))
    (hs : s ≫ altSliceOver.forget (SSet.yonedaEquiv.symm d) = SSet.const (F.app _ a)) :
    ∃ G : Δ[m] ⟶ altSliceOver (SSet.yonedaEquiv.symm d), ∂Δ[m].ι ≫ G = s ∧
      G ≫ altSliceOver.forget (SSet.yonedaEquiv.symm d) = SSet.const (F.app _ a) := by
  have sq := IsPullback.of_hasPullback F (altSliceOver.forget (SSet.yonedaEquiv.symm d))
  have hq := (LiftsHomotopiesFromOne.altSliceOver_forget d).of_isPullback sq.flip
  have he : IsStronglyFinal (SSet.yonedaEquiv (overObjects.pointOfEdge ε)) :=
    isStronglyFinal_of_isIso_endomorphism
      (fun n => hasColimitsOfShape_of_isPullback sq (hC n) (hF n)) hq
      (overObjects.nonempty_edge_pointOfEdge ε hsurj)
      (overObjects.isIso_map_base ε fun f _ =>
        (isInvertibleEdge_iff_isIso_class f).1 (hz.isInvertibleEdge hz f))
  have hbase : IsStronglyFinal
      ((overObjects.base F d).app _ (SSet.yonedaEquiv (overObjects.pointOfEdge ε))) := by
    rwa [← SSet.yonedaEquiv_comp, overObjects.pointOfEdge_base, Equiv.apply_symm_apply]
  obtain ⟨G, hG, hGq⟩ := exists_fibre_filler hq he hbase
    (Limits.pullback.lift (SSet.const a) s (by rw [const_comp, hs])) (Limits.pullback.lift_fst _ _ _)
  refine ⟨G ≫ Limits.pullback.snd _ _, ?_, ?_⟩
  · rw [← Category.assoc, hG, Limits.pullback.lift_snd]
  · rw [Category.assoc, ← sq.w, ← Category.assoc,
      show G ≫ Limits.pullback.fst _ _ = _ from hGq, const_comp]

end InfinityCat
