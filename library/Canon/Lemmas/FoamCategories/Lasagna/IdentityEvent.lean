/-
The identity as the map of the constant isotopy, and signs of renumbering.
-/
import Canon.FoamCategories.Lasagna.MovieMap
import Canon.Knot.CobordismCylinder
import Canon.Lemmas.FoamCategories.Lasagna.CarriedDiagram
import Canon.Lemmas.FoamCategories.Lasagna.ProductFoam
import Canon.Lemmas.FoamCategories.Lasagna.TracingEvent

/-!
# The identity event

The constant isotopy of a drawn diagram, crossings keeping their numbers, has the identity as its
chain map, so the product cobordism of a drawn link has the identity among its movie maps.
Exchanging the numbers of two consecutive crossings changes the sign exactly where both choices
are one.

## Main results

* `FoamCat.exists_isotopyMap_refl`: the identity is the map of the constant isotopy.
* `FoamCat.isMovieMap_cylinder`: the identity is a movie map of the product cobordism.
* `FoamCat.renumberSign_adjacent`: the sign of exchanging two consecutive numbers.
-/

open GlFoam Knot TensorProduct
open scoped Manifold ContDiff

namespace FoamCat

set_option maxSynthPendingDepth 3

variable {N : ℕ} {D D' : DrawnDiagram}

/-- Keeping the numbers gives no sign. -/
theorem renumberSign_refl (r : D.State) : renumberSign (Equiv.refl _) r = 1 := by
  classical
  unfold renumberSign
  rw [Finset.sum_eq_zero fun x hx => ?_]
  · simp
  · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hx
    exact absurd h2 (lt_asymm h1)

/-- A renumbering that reverses the order of the crossings `a` and `b` alone has the sign of the
product of their two choices. -/
theorem renumberSign_of_single_inversion (σ : Fin D.numCrossings ≃ Fin D'.numCrossings)
    (r : D.State) {a b : Fin D.numCrossings}
    (h : ∀ x y, x < y ∧ σ y < σ x ↔ x = a ∧ y = b) :
    renumberSign σ r = ((Int.negOnePow ((r a : ℕ) * (r b : ℕ) : ℕ) : ℤˣ) : ℤ) := by
  classical
  have hs : (Finset.univ.filter fun x : Fin D.numCrossings × Fin D.numCrossings =>
      x.1 < x.2 ∧ σ x.2 < σ x.1) = {(a, b)} := by
    ext ⟨x, y⟩
    simp [h x y]
  simp only [renumberSign, hs, Finset.sum_singleton]

/-- Exchanging the numbers of two consecutive crossings of an uncoloured diagram gives the sign
`-1` exactly at the states with both choices one. -/
theorem renumberSign_adjacent (hD : D.IsUncoloured) (r : D.State)
    (σ : Fin D.numCrossings ≃ Fin D'.numCrossings) {a b : Fin D.numCrossings}
    (hab : (b : ℕ) = a + 1) (hσ : ∀ x, (σ x : ℕ) = Equiv.swap a b x) :
    renumberSign σ r = if (r a : ℕ) = 1 ∧ (r b : ℕ) = 1 then -1 else 1 := by
  rw [renumberSign_of_single_inversion σ r (a := a) (b := b) fun x y => ?_]
  · have h1 : ∀ c, (r c : ℕ) ≤ 1 := fun c => by
      have := (r c).2
      have e1 : D.leftColour c = 1 := hD _
      have e2 : D.rightColour c = 1 := hD _
      omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (h1 a) with ha | ha <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (h1 b) with hb | hb <;> simp [ha, hb]
  · simp only [Fin.lt_def, hσ, Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> omega

/-- The map on homology of a chain map that is the identity in every degree is the identity. -/
theorem homologyMap_eq_id (k : Type) [CommRing k] (F : GradedChainMap N D D 0)
    (hF : ∀ i, F.toFun i = LinearMap.id) : F.homologyMap k = LinearMap.id := by
  have hs : ∀ i (x : D.SpecialChain N ℤ k i), F.specialMap k i x = x := fun i x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | tmul a y =>
      induction y using Submodule.Quotient.induction_on with
      | _ y => rw [GradedChainMap.specialMap_tmul_mk, hF]; rfl
  refine KhR.hom_ext fun i j x => ?_
  rw [F.homologyMap_of, LinearMap.id_apply]
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    have key : ∀ (j' : ℤ) (y : ↥(D.specialPart N ℤ k i j' ⊓
        LinearMap.ker (D.specialDifferential N ℤ k i (i + 1)))), j' = j → y.1 = x.1 →
        KhR.of N k D i j' (Submodule.Quotient.mk y) =
          KhR.of N k D i j (Submodule.Quotient.mk x) := by
      rintro _ y rfl e
      obtain rfl := Subtype.ext e
      rfl
    exact key (j + 0) (F.cycleMap k i j x) (add_zero _) (hs i x.1)

/-- The constant isotopy of an uncoloured diagram, crossings keeping their numbers, has the
identity as its chain map. -/
theorem exists_isotopyMap_refl (hD : D.IsUncoloured) :
    ∃ F : GradedChainMap N D D 0, IsTracingMap PlaneIsotopy.refl (Equiv.refl _) F ∧
      ∀ i, F.toFun i = LinearMap.id := by
  classical
  refine ⟨⟨fun _ => LinearMap.id, fun i i' => by simp, fun i j x hx => by simpa using hx⟩,
    ⟨hD, hD, carriesDiagram_refl, fun r r' => ⟨?_, ?_⟩⟩, fun _ => rfl⟩
  · rintro ⟨c, hc⟩
    have hne : r ≠ r' := fun h => hc (by rw [h]; rfl)
    unfold GradedChainMap.component
    split_ifs with h
    · refine LinearMap.ext fun x => ?_
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_proj, Function.eval,
        LinearMap.coe_single, LinearMap.zero_apply]
      exact Pi.single_eq_of_ne (fun e => hne (congrArg Subtype.val e).symm) _
    · rfl
  · intro h
    obtain rfl : r' = r := funext fun c => Fin.ext (h c).symm
    obtain ⟨W, hW, hWm⟩ := exists_traceFoam_refl (D.resolution r')
    refine ⟨W, hW, ?_⟩
    rw [renumberSign_refl, hWm N ℤ, one_smul]
    unfold GradedChainMap.component
    rw [dif_pos rfl]
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_proj, Function.eval,
      LinearMap.coe_single]
    exact Pi.single_eq_same _ _

/-- The identity is a movie map of the product cobordism of a drawn link. -/
theorem isMovieMap_cylinder (k : Type) [CommRing k] (X : DrawnLink) :
    IsMovieMap N k X X (LinkCobordism.cylinder X.link) LinearMap.id := by
  obtain ⟨F, hF, hid⟩ := exists_isotopyMap_refl (N := N) X.uncoloured
  refine .event (E := LinkCobordism.cylinder X.link)
    (Or.inl ⟨PlaneIsotopy.refl, Equiv.refl _, F, fun _ => X.link, fun _ => X.chart,
      hF.isIsotopyMap, (homologyMap_eq_id k F hid).symm, ⟨fun i => ?_, fun t _ x => Iff.rfl⟩,
      X.chart.continuous.comp continuous_snd, fun t _ => X.draws, fun x _ => rfl, fun x _ => rfl⟩)
    ⟨fun _ => Diffeomorph.refl _ _ _, contDiff_snd, fun _ => rfl, fun _ _ _ => rfl, Set.image_id _,
      fun V φ hφ => hφ⟩
  exact (contMDiff_iff_contDiff.1 (X.link.contMDiff i)).comp contDiff_snd

end FoamCat
