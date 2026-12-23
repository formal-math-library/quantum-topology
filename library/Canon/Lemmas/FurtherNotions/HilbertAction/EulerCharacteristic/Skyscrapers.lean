/-
The Euler characteristics of the skyscraper sheaves on the Hilbert schemes of the plane.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.EulerCharacteristic.Characteristic
import Canon.Lemmas.FurtherNotions.HilbertAction.PointCharacters
import Canon.Lemmas.FurtherNotions.HilbertAction.SkyscraperImages

/-!
# The Euler characteristics of the skyscraper sheaves

## Main results

* `Supplements.HilbertKTheory.eulerDimension_eq_finrank`: the case of a sheaf with sections over
  only one open set of the cover.
* `Supplements.HilbertKTheory.eulerCharacteristic_skyscraper`: the Euler characteristic of the
  skyscraper sheaf of a fixed point is `1`.
-/

noncomputable section

open CategoryTheory

namespace Supplements.HilbertKTheory

open Functions Site GradedModule Degree

attribute [local instance] frameOrder

variable {n : ℕ} {F : Site {n} ⥤ ModuleCat.{0} ℂ}

section single

variable {j : Frame n} {v : Degree (basePiece n)}

variable (F v) in
/-- The value of a cochain over one open set of the cover. -/
def cochainValue (j : Frame n) : ((FinsetComplex.complex (frameSystem F)).X 0).obj v →ₗ[ℂ]
    F.obj (frameSite {j} (Finset.singleton_nonempty j) v.val) :=
  LinearMap.proj ⟨Finset.singleton_nonempty j⟩ ∘ₗ
    ((FinsetComplex.proj (frameSystem F) 0 {j}).app v).hom

theorem cochainValue_bijective
    (h : ∀ k, k ≠ j → Subsingleton (F.obj (frameSite {k} (Finset.singleton_nonempty k) v.val))) :
    Function.Bijective (cochainValue F v j) := by
  constructor
  · refine fun x y hxy => CechFamilies.ext fun S hS => ?_
    obtain ⟨k, rfl⟩ := Finset.card_eq_one.1 hS
    refine funext fun hS' => ?_
    by_cases hk : k = j
    · subst hk
      exact hxy
    · have := h k hk
      exact Subsingleton.elim _ _
  · intro y
    let x : ∀ S, ((frameSystem F).obj S).obj v := Pi.single {j} fun _ => y
    obtain ⟨z, hz⟩ := CechFamilies.exists_proj_app_eq (i := 0) x
    exact ⟨z, congrFun ((hz {j} rfl).trans (Pi.single_eq_same _ _)) _⟩

/-- The Euler characteristic of a sheaf with sections over only one open set of the cover. -/
theorem eulerDimension_eq_finrank (j : Frame n) (w : ℤ × ℤ)
    (h : ∀ S hS, S ≠ {j} → Subsingleton (F.obj (frameSite S hS w))) :
    eulerDimension F w =
      Module.finrank ℂ (F.obj (frameSite {j} (Finset.singleton_nonempty j) w)) := by
  have h1 (i : ℕ) (hi : i ≠ 0) : Subsingleton ((cohomology i F).obj ⟨w⟩) :=
    subsingleton_cohomology fun S hS hcard => h S hS fun h2 => hi (by simpa [h2] using hcard)
  rw [eulerDimension, finsum_eq_single _ 0 fun i hi => by
    have := h1 i hi
    rw [dimension, Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero], pow_zero, one_mul]
  refine congrArg Nat.cast ?_
  have hX : Subsingleton ((partComplex F w).X 1) := subsingleton_of_forall_eq 0 fun x =>
    CechFamilies.ext (H := frameSystem F) (i := 1) fun S hS => funext fun hS' => by
      have := h S hS'.down fun h2 => by simp [h2] at hS
      exact Subsingleton.elim _ _
  have hd : (partComplex F w).d 0 1 = 0 := ModuleCat.hom_ext <| LinearMap.ext fun x =>
    Subsingleton.elim _ _
  exact ((cohomologyPartIso F 0 w).symm ≪≫ (partComplex F w).isoHomologyπ₀.symm ≪≫
    (partComplex F w).iCyclesIso 0 1 (by simp) hd).toLinearEquiv.finrank_eq.trans
      (LinearEquiv.ofBijective (cochainValue F ⟨w⟩ j) (cochainValue_bijective fun k hk =>
        h {k} _ fun h2 => hk (Finset.singleton_injective h2))).finrank_eq

end single

variable {K : Type*} [Field K] [CharZero K] {q t : K}

theorem frameSite_cellsFrame (ν : YoungDiagram.ofCard n) (w : ℤ × ℤ) :
    frameSite {cellsFrame ν} (Finset.singleton_nonempty _) w = (diagramFlag ν).site w :=
  Prod.ext (Subtype.ext (frames_diagramFlag ν).symm) rfl

/-- **The Euler characteristic of the skyscraper sheaf of a fixed point** is `1`. -/
theorem eulerCharacteristic_skyscraper (hqt : AlgebraicIndependent ℚ ![q, t])
    (ν : YoungDiagram.ofCard n) : eulerCharacteristic q t (diagramFlag ν).skyscraper = 1 := by
  have hF := (diagramFlag ν).isCoherent_skyscraper
  have h1 (w : ℤ × ℤ) := eulerDimension_eq_finrank (F := (diagramFlag ν).skyscraper)
    (cellsFrame ν) w fun S hS hne => subsingleton_of_forall_eq 0 fun y => by
      obtain ⟨y, rfl⟩ := (diagramFlag ν).isSubsheaf_vanishing.proj_surjective _ y
      refine (diagramFlag ν).isSubsheaf_vanishing.proj_eq_zero.2 fun h => (hne ?_).elim
      refine Finset.eq_singleton_iff_nonempty_unique_mem.2 ⟨hS, fun k hk => Subtype.ext ?_⟩
      exact Finset.mem_singleton.1 (frames_diagramFlag ν ▸ h (Finset.mem_image_of_mem _ hk))
  have h2 : eulerDimension (diagramFlag ν).skyscraper =
      (1 : AddMonoidAlgebra ℤ (ℤ × ℤ)).coeff := funext fun w => by
    rw [h1, frameSite_cellsFrame, AddMonoidAlgebra.one_def]
    obtain rfl | hw := eq_or_ne w 0
    · rw [(diagramFlag ν).finrank_skyscraper]
      simp
    · have := (diagramFlag ν).subsingleton_skyscraper hw
      rw [Module.finrank_zero_of_subsingleton]
      simp [hw.symm]
  refine (hasCharacter_eulerCharacteristic hqt hF).unique (hqt.ne_zero 0) (hqt.ne_zero 1) ?_
  have h3 := HasCharacter.of_finsupp (q := q) (t := t) 1
  rwa [← h2, AddMonoidAlgebra.one_def, laurentValue_single, Int.cast_one, one_mul, Prod.fst_zero,
    Prod.snd_zero, neg_zero, zpow_zero, zpow_zero, one_mul] at h3

end Supplements.HilbertKTheory

end
