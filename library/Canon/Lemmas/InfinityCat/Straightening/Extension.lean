import Canon.Lemmas.InfinityCat.LeftStraighten.Extension
import Canon.Lemmas.InfinityCat.Straightening.Basic
import Canon.Lemmas.InfinityCat.Straightening.ExtensionAlong

/-!
# Extending a coCartesian family along a monomorphism

A coCartesian family over a simplicial subset, with a map to the restriction of a coCartesian
family that preserves coCartesian edges and is bijective over the vertices, extends exactly to a
coCartesian family over the whole; maps into the given family lift to it relative to prescribed
lifts over the subset.

## Main results

* `InfinityCat.Straightening.isCoCartesianFamily_ofMap`: the fibres of a coCartesian fibration
  form a coCartesian family.
* `InfinityCat.Straightening.exists_extension`: the extension.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory Limits SSet

namespace InfinityCat.Straightening

open LeftStraighten Family

/-- The fibres of a coCartesian fibration form a coCartesian family. -/
theorem isCoCartesianFamily_ofMap {X B : SSet.{u}} {p : X ⟶ B} (hp : IsCoCartesianFibration p) :
    IsCoCartesianFamily (ofMap p) :=
  IsCoCartesianFibration.of_isPullback
    (IsPullback.of_horiz_isIso (⟨(ofMapIso_hom_comp p).trans (Category.comp_id _).symm⟩ :
      CommSq (ofMapIso p).hom (ofMap p).proj p (𝟙 B))) hp

/-- **Extension of coCartesian families along a monomorphism.** -/
theorem exists_extension {B' B : SSet.{u}} (i : B' ⟶ B) [Mono i] {e' : Family B'}
    (he' : IsCoCartesianFamily e') {G : Family B} (hG : IsCoCartesianFamily G)
    (θ : Hom e' (G.pull i))
    (hθc : ∀ z, IsCoCartesianEdge e'.proj z → IsCoCartesianEdge (G.pull i).proj (θ.totalMap.app _ z))
    (hθ : ∀ (a : B'.obj (op ⦋0⦌)) (d : SimplexCategoryᵒᵖ),
      Function.Bijective (θ.app (constSimplex a d))) :
    ∃ (e : Family B) (h : e.pull i = e'), IsCoCartesianFamily e ∧
      ∀ {K L : SSet.{u}} (k : L ⟶ K) [Mono k] (κ : K ⟶ G.total) (l₀ : L ⟶ e'.total),
        l₀ ≫ θ.totalMap ≫ G.pullMap i = k ≫ κ →
          ∃ l : K ⟶ e.total, l ≫ e.proj = κ ≫ G.proj ∧
            k ≫ l = l₀ ≫ eqToHom (congrArg total h.symm) ≫ e.pullMap i ∧
            ∀ z : K _⦋1⦌, IsCoCartesianEdge G.proj (κ.app _ z) →
              IsCoCartesianEdge e.proj (l.app _ z) := by
  have hbij : ∀ (v : B'.obj (op ⦋0⦌)) (n : ℕ) (s : Δ[n] ⟶ G.total),
      s ≫ G.proj = SSet.const (i.app _ v) → ∃! x : Δ[n] ⟶ e'.total,
        x ≫ e'.proj = SSet.const v ∧ x ≫ θ.totalMap ≫ G.pullMap i = s := by
    intro v n s hs
    obtain ⟨x, ⟨hx₁, hx₂⟩, hu⟩ := existsUnique_of_bijective i θ v (hθ v (op ⦋n⦌))
      (SSet.yonedaEquiv s) (by
        rw [← SSet.yonedaEquiv_comp, hs]
        exact (NatTrans.naturality_apply i _ v).symm)
    refine ⟨SSet.yonedaEquiv.symm x, ⟨?_, ?_⟩, fun y hy => ?_⟩
    · exact SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; exact hx₁)
    · exact SSet.yonedaEquiv.injective (by rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hx₂])
    · refine SSet.yonedaEquiv.injective ((hu _ ⟨?_, ?_⟩).trans (Equiv.apply_symm_apply _ _).symm)
      · rw [← SSet.yonedaEquiv_comp, hy.1]
        rfl
      · rw [← SSet.yonedaEquiv_comp, hy.2]
  obtain ⟨E', π, j, hπ, hjπ, hjinj, hjsurj, hlift⟩ :=
    exists_extension_along he' hG i (θ.totalMap ≫ G.pullMap i)
      (by rw [Category.assoc, pullMap_proj, Hom.totalMap_proj_assoc])
      (fun z hz => (isCoCartesianEdge_app_iff_of_isPullback hG (isPullback_pullMap G i) _).2
        (hθc z hz)) hbij
  obtain ⟨e, he, ψ, F, hFiso, hF, hjF⟩ := exists_pull_eq_of_total i e' π j hjπ hjinj hjsurj
  refine ⟨e, he, (isCoCartesianFamily_ofMap hπ).of_iso ψ, fun {K L} k _ κ l₀ hκ => ?_⟩
  obtain ⟨l, hl, hkl, hlc⟩ := hlift k κ l₀ hκ
  refine ⟨l ≫ F, by rw [Category.assoc, hF, hl],
    by rw [← Category.assoc, hkl, Category.assoc, hjF], fun z hz => ?_⟩
  exact (isCoCartesianEdge_app_iff_of_isPullback ((isCoCartesianFamily_ofMap hπ).of_iso ψ)
    (IsPullback.of_horiz_isIso ⟨hF.trans (Category.comp_id π).symm⟩) (l.app _ z)).2 (hlc z hz)

end InfinityCat.Straightening
