import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.System
import Canon.Lemmas.ClassicalLanglands.SquareRoot.DualPullback

/-!
# Lifts of `1` to an extension of the structure sheaf

An extension of the structure sheaf by a quasi-coherent module has lifts of `1` over affine opens.
On two affine opens covering the scheme their difference is no Čech difference when the extension is
not split.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_splitting`: a global lift splits the extension.
* `AlgebraicGeometry.Scheme.Modules.exists_lift_sub`: the difference.
-/

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {L W : X.Modules}

/-- A global lift of `1` splits a map to the structure sheaf. -/
theorem exists_splitting {π : W ⟶ structureModule X} (w : Γ(W, ⊤))
    (hw : π.app ⊤ w = (show Γ(structureModule X, ⊤) from (1 : Γ(X, ⊤)))) :
    ∃ s : structureModule X ⟶ W, s ≫ π = 𝟙 _ := by
  refine ⟨homOfSections (M := structureModule X)
    (fun U ↦ AddMonoidHom.mk' (fun t : Γ(X, U) ↦ t • sectionRes W le_top w)
      fun t t' ↦ add_smul (R := Γ(X, U)) t t' _)
    (fun {U V} h t ↦ ?_) (fun U r t ↦ mul_smul (α := Γ(X, U)) r t _), ?_⟩
  · change resRing h t • sectionRes W le_top w = sectionRes W h ((show Γ(X, U) from t) • _)
    rw [sectionRes_smul, sectionRes_sectionRes]
  · refine hom_ext _ _ fun U ↦ ?_
    ext t
    change π.app U ((show Γ(X, U) from t) • sectionRes W le_top w) = t
    rw [Hom.app_smul, app_sectionRes, hw]
    exact (congrArg ((show Γ(X, U) from t) * ·) (map_one (resRing (le_top : U ≤ ⊤)))).trans
      (mul_one _)

/-- **Lifts of `1` over two affine opens** to an extension of the structure sheaf that is not split
differ by a section on the intersection that is no Čech difference. -/
theorem exists_lift_sub {i : L ⟶ W} {π : W ⟶ structureModule X} {hz : i ≫ π = 0}
    (hS : (ShortComplex.mk i π hz).ShortExact) [L.IsQuasicoherent]
    (hsplit : IsEmpty {s : structureModule X ⟶ W // s ≫ π = 𝟙 (structureModule X)})
    {U₀ U₁ : X.Opens} (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁) (hcov : U₀ ⊔ U₁ = ⊤) :
    ∃ (w₀ : Γ(W, U₀)) (w₁ : Γ(W, U₁)) (q : Γ(L, U₀ ⊓ U₁)),
      π.app U₀ w₀ = (show Γ(structureModule X, U₀) from (1 : Γ(X, U₀))) ∧
      π.app U₁ w₁ = (show Γ(structureModule X, U₁) from (1 : Γ(X, U₁))) ∧
      sectionRes W inf_le_left w₀ = sectionRes W inf_le_right w₁ + i.app _ q ∧
      ∀ q₀ q₁, sectionRes L inf_le_left q₀ - sectionRes L inf_le_right q₁ ≠ q := by
  have hlift {U : X.Opens} (hU : IsAffineOpen U) : ∃ w : Γ(W, U),
      π.app U w = (show Γ(structureModule X, U) from (1 : Γ(X, U))) :=
    app_surjective_of_openCohomology_eq_zero hS (isAcyclicOn_of_isAffineOpen hU 0) _
  obtain ⟨w₀, hw₀⟩ := hlift h₀
  obtain ⟨w₁, hw₁⟩ := hlift h₁
  have : Mono i := hS.mono_f
  obtain ⟨q, hq⟩ := exists_app_eq_of_exact hS.exact (U₀ ⊓ U₁)
    (sectionRes W inf_le_left w₀ - sectionRes W inf_le_right w₁) (by
      change π.app _ _ = 0
      rw [map_sub, app_sectionRes, app_sectionRes, hw₀, hw₁]
      exact sub_eq_zero.2 ((map_one (resRing inf_le_left)).trans (map_one (resRing _)).symm))
  refine ⟨w₀, w₁, q, hw₀, hw₁, (add_eq_of_eq_sub' hq).symm, fun q₀ q₁ h ↦ ?_⟩
  have hπi {U : X.Opens} (x : Γ(L, U)) : π.app U (i.app U x) = 0 :=
    congrArg (fun φ : L ⟶ structureModule X ↦ φ.app U x) hz
  obtain ⟨w, ⟨hwa, hwb⟩, -⟩ := exists_app_eq_glue U₀ U₁ (w₀ - i.app U₀ q₀) (w₁ - i.app U₁ q₁) (by
    change sectionRes W _ _ = sectionRes W _ _
    rw [map_sub, map_sub, ← app_sectionRes, ← app_sectionRes, sub_eq_sub_iff_sub_eq_sub, ← map_sub,
      h]
    exact hq.symm)
  obtain ⟨s, hs⟩ := exists_splitting (π := π) (sectionRes W hcov.ge w) (by
    refine TopCat.Sheaf.eq_of_locally_eq₂ (⟨_, (structureModule X).isSheaf⟩ : TopCat.Sheaf Ab X)
      (homOfLE le_top) (homOfLE le_top) hcov.ge _ _ ?_ ?_
    · refine (app_sectionRes π (le_top : U₀ ≤ ⊤) _).symm.trans ?_
      rw [sectionRes_sectionRes, show sectionRes W _ w = _ from hwa, map_sub, hπi, sub_zero, hw₀]
      exact (map_one (resRing (le_top : U₀ ≤ ⊤))).symm
    · refine (app_sectionRes π (le_top : U₁ ≤ ⊤) _).symm.trans ?_
      rw [sectionRes_sectionRes, show sectionRes W _ w = _ from hwb, map_sub, hπi, sub_zero, hw₁]
      exact (map_one (resRing (le_top : U₁ ≤ ⊤))).symm)
  exact hsplit.false ⟨s, hs⟩

end AlgebraicGeometry.Scheme.Modules
