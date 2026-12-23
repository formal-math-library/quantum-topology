import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.Descent
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.MoveNaturality

/-!
# Open parts of connected covers

Let a space be a connected cover of a quotient stack. The open part of the space where a function is
invertible is a connected cover of an open substack, if the points of the open substack come locally
from it.

## Main results

* `WebsterWilliamson.QuotientStack.Map.IsUniversal.away`: the fibre products of the open part.
* `WebsterWilliamson.QuotientStack.Map.IsConnectedCover.restrict`: open parts of connected covers.
-/

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [CommRing k]

/-- The universal property of the localisation at one element, for maps of algebras. -/
theorem existsUnique_comp_away {B C : Type} [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
    (c : B) (g : B →ₐ[k] C) (hc : IsUnit (g c)) : ∃! g' : Localization.Away c →ₐ[k] C,
      g'.comp (IsScalarTower.toAlgHom k B (Localization.Away c)) = g :=
  ⟨IsLocalization.liftAlgHom (M := .powers c) (f := g) (by
      rintro ⟨_, n, rfl⟩
      exact (map_pow g c n).symm ▸ hc.pow n), AlgHom.ext fun b ↦ IsLocalization.lift_eq _ b,
    fun g' h ↦ Localization.algHom_ext _ (AlgHom.ext fun b ↦
      congr($h b).trans (IsLocalization.lift_eq _ b).symm)⟩

variable {T S : QuotientStack k} {φ : Map T S} {f : SemiInvariant T} {V : OpenPart S}
  (hV : ∀ (A : Type) [CommRing A] [Algebra k A], ∀ x ∈ f.openPart.1 A, φ.onPoints x ∈ V.1 A)

/-- The restriction of a point to the open part of its spectrum where a function is invertible. -/
def awayPoint (f : SemiInvariant T) {B : Type} [CommRing B] [Algebra k B] (x : T.Points B) :
    (Weil.openSubstack f.openPart).Points (Localization.Away (f.value x)) :=
  ⟨mapPoint (IsScalarTower.toAlgHom k B _) x, by
    have h := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (f.value x)) (f.value x)
    exact (congrArg IsUnit (f.map_value (IsScalarTower.toAlgHom k B _) x)).mp h⟩

variable {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [Algebra A B]
  [IsScalarTower k A B] {y : S.Points A} {x : T.Points B} {t : S.Group B}

/-- The fibre products of the open part where a function is invertible are open parts of the fibre
products. -/
theorem Map.IsUniversal.away (hx : φ.IsUniversal y x t) (hy : y ∈ V.1 A) :
    (φ.restrict hV).IsUniversal (S := Weil.openSubstack f.openPart) (T := Weil.openSubstack V)
      (B := Localization.Away (f.value x)) ⟨y, hy⟩ (awayPoint f x)
      (mapGroup (S := S) (IsScalarTower.toAlgHom k B (Localization.Away (f.value x))) t) where
  smul_onPoints := Subtype.ext <| by
    let i := IsScalarTower.toAlgHom k B (Localization.Away (f.value x))
    change mapGroup i t • φ.onPoints (mapPoint i x) = mapPoint (IsScalarTower.toAlgHom k A _) y
    rw [φ.onPoints_mapPoint, ← mapPoint_smul, hx.smul_onPoints, ← mapPoint_comp]
    exact congrArg (mapPoint · y) (AlgHom.ext fun a ↦
      (IsScalarTower.algebraMap_apply A B (Localization.Away (f.value x)) a).symm)
  existsUnique {C} _ _ g x' t' h := by
    let i := IsScalarTower.toAlgHom k B (Localization.Away (f.value x))
    have hi : i.comp (IsScalarTower.toAlgHom k A B) = IsScalarTower.toAlgHom k A _ :=
      AlgHom.ext fun a ↦ (IsScalarTower.algebraMap_apply A B (Localization.Away (f.value x)) a).symm
    obtain ⟨⟨σ, s⟩, ⟨h₁, h₂, h₃⟩, h₄⟩ := hx.existsUnique g x'.1 t' congr(($h).1)
    have hσ : IsUnit (σ (f.value x)) := by
      rw [f.map_value, ← h₂]
      exact (f.associated_value_smul s x'.1).isUnit_iff.2 x'.2
    obtain ⟨σ', rfl, h₅⟩ := existsUnique_comp_away _ σ hσ
    refine ⟨(σ', s), ⟨?_, Subtype.ext ?_, ?_⟩, fun ⟨τ, u⟩ ⟨e₁, e₂, e₃⟩ ↦ ?_⟩
    · rw [← h₁, ← hi, AlgHom.comp_assoc]
    · exact h₂.trans (mapPoint_comp σ' i x)
    · exact (congrArg (· * φ.onGroup C s) (mapGroup_comp (S := S) σ' i t).symm).trans h₃
    · have h₆ := h₄ (τ.comp i, u) ⟨?_, ?_, ?_⟩
      · exact Prod.ext (h₅ τ congr(($h₆).1)) congr(($h₆).2)
      · rw [AlgHom.comp_assoc, hi, e₁]
      · exact congr(($e₂).1).trans (mapPoint_comp τ i x).symm
      · exact (congrArg (· * φ.onGroup C u) (mapGroup_comp (S := S) τ i t)).trans e₃

include hV in
/-- The open part of a connected cover where a function is invertible is a connected cover of an
open substack, if the points of the open substack come locally from it. -/
theorem Map.IsConnectedCover.restrict {F : Type} [CommRing F] [Algebra k F]
    (h : φ.IsConnectedCover F) (hs : ∀ (A : Type) [CommRing A] [Algebra k A] [Algebra F A]
      [IsScalarTower k F A], ∀ y ∈ V.1 A, ∀ P : PrimeSpectrum A, ∃ c ∉ P.asIdeal,
        ∃ x ∈ f.openPart.1 (Localization.Away c), ∃ t : S.Group (Localization.Away c),
          t • φ.onPoints x = mapPoint (IsScalarTower.toAlgHom k A (Localization.Away c)) y) :
    (φ.restrict hV).IsConnectedCover F where
  exists_isUniversal A _ _ y := by
    obtain ⟨B, _, _, _, _, x, t, _, hx⟩ := h.exists_isUniversal A y.1
    have : Algebra.Smooth B (Localization.Away (f.value x)) := .of_isLocalization_Away (f.value x)
    exact ⟨Localization.Away (f.value x), _, _, _, inferInstance, _, _, .comp A B _,
      hx.away hV y.2⟩
  exists_path L _ _ x y t h' := by
    obtain ⟨D, _, _, _, i, z, s, a, b, hs, ha, hb, haz, has, hbz, hbs⟩ :=
      h.exists_path L x.1 y.1 t congr(($h').1)
    have ha' : IsUnit (a (f.value z)) := by
      rw [f.map_value, haz]
      exact x.2
    have hb' : IsUnit (b (f.value z)) := by
      rw [f.map_value, hbz]
      exact y.2
    have hz : f.value z ≠ 0 := fun h ↦ ha'.ne_zero (by rw [h, map_zero])
    let j : D →ₐ[k] Localization.Away (f.value z) := IsScalarTower.toAlgHom k D _
    obtain ⟨a', haj : a'.comp j = a, -⟩ := existsUnique_comp_away _ a ha'
    obtain ⟨b', hbj : b'.comp j = b, -⟩ := existsUnique_comp_away _ b hb'
    refine ⟨Localization.Away (f.value z), _, IsLocalization.isDomain_localization
      (powers_le_nonZeroDivisors_of_noZeroDivisors hz), _, j.comp i, awayPoint f z,
        mapGroup (S := S) j s, a', b', Subtype.ext ?_, ?_, ?_, Subtype.ext ?_, ?_, Subtype.ext ?_,
          ?_⟩
    · change mapGroup j s • φ.onPoints (mapPoint j z) = φ.onPoints (mapPoint (j.comp i) x.1)
      rw [φ.onPoints_mapPoint, ← mapPoint_smul, hs, ← φ.onPoints_mapPoint, mapPoint_comp]
    · rw [← AlgHom.comp_assoc, haj, ha]
    · rw [← AlgHom.comp_assoc, hbj, hb]
    · exact (mapPoint_comp a' j z).symm.trans (haj ▸ haz)
    · exact (mapGroup_comp (S := S) a' j s).symm.trans (haj ▸ has)
    · exact (mapPoint_comp b' j z).symm.trans (hbj ▸ hbz)
    · exact (mapGroup_comp (S := S) b' j s).symm.trans (hbj ▸ hbs)
  exists_section A _ _ _ _ y P := by
    obtain ⟨c, hc, x, hx, t, ht⟩ := hs A y.1 y.2 P
    exact ⟨c, hc, ⟨x, hx⟩, t, Subtype.ext ht⟩

end WebsterWilliamson.QuotientStack
