import Canon.Lemmas.CoendAlgebra.CrossedCrossing
import Canon.Lemmas.CoendAlgebra.CrossedCharacter

/-!
# Maps from the coend of crossed sets to a group

For a group `G` the pairs of elements of `G`, under conjugation and with the first element as the
degree, form an algebra in the category of crossed `G`-sets. An equivariant function on the coend of
this category gives a map to it, and products of such maps are computed by values.

## Main definitions

* `CategoryTheory.CrossedRel.pairs G`: the algebra of pairs.
* `CategoryTheory.CrossedRel.ofValue v hv`: the map `p ↦ (|p|, v p)` of an equivariant function `v`.

## Main results

* `CategoryTheory.CrossedRel.ofValue_mul_eq_iff`: equality of two products of such maps.
-/

open CategoryTheory MonoidalCategory

namespace CategoryTheory.CrossedRel

variable {G : Type} [Group G]

variable (G) in
/-- The pairs of elements of a group under conjugation, with the first element as the degree. -/
abbrev pairs : CrossedRel G where
  α := G × G
  action :=
    { smul := fun g x => (g * x.1 * g⁻¹, g * x.2 * g⁻¹)
      one_smul := fun x => Prod.ext (by change 1 * x.1 * 1⁻¹ = x.1; group)
        (by change 1 * x.2 * 1⁻¹ = x.2; group)
      mul_smul := fun g h x => Prod.ext
        (by change g * h * x.1 * (g * h)⁻¹ = g * (h * x.1 * h⁻¹) * g⁻¹; group)
        (by change g * h * x.2 * (g * h)⁻¹ = g * (h * x.2 * h⁻¹) * g⁻¹; group) }
  deg x := x.1
  deg_smul _ _ := rfl

/-- The componentwise product of pairs. -/
def pairsMul : pairs G ⊗ pairs G ⟶ pairs G :=
  (⟨fun p x => p.1 * p.2 = x, fun h => by rw [← h]; rfl, fun g p x h => by
    subst h
    exact _root_.Prod.ext
      (by change g * p.1.1 * g⁻¹ * (g * p.2.1 * g⁻¹) = g * (p.1.1 * p.2.1) * g⁻¹; group)
      (by change g * p.1.2 * g⁻¹ * (g * p.2.2 * g⁻¹) = g * (p.1.2 * p.2.2) * g⁻¹; group)⟩ :
    Hom (tens (pairs G) (pairs G)) (pairs G))

/-- The pair of the units. -/
def pairsOne : 𝟙_ (CrossedRel G) ⟶ pairs G :=
  (⟨fun _ x => 1 = x, fun h => by rw [← h]; rfl, fun g _ x h => by
    subst h
    exact _root_.Prod.ext (by change 1 = g * 1 * g⁻¹; group) (by change 1 = g * 1 * g⁻¹; group)⟩ :
    Hom unit (pairs G))

/-- The product of pairs is given by their componentwise product. -/
theorem rel_pairsMul (p : (G × G) × (G × G)) (x : G × G) :
    Hom.rel pairsMul p x ↔ p.1 * p.2 = x := Iff.rfl

/-- The unit is the pair of the units. -/
theorem rel_pairsOne (p : PUnit) (x : G × G) : Hom.rel pairsOne p x ↔ 1 = x := Iff.rfl

/-- The pairs of elements of a group are an algebra in the category of crossed sets. -/
instance : MonObj (pairs G) where
  one := pairsOne
  mul := pairsMul
  one_mul := hom_ext fun x (y : G × G) => by
    obtain ⟨a, b⟩ := x
    simp [rel_pairsMul, rel_pairsOne, exists_tensor, -_root_.Prod.exists]
  mul_one := hom_ext fun x (y : G × G) => by
    obtain ⟨a, b⟩ := x
    simp [rel_pairsMul, rel_pairsOne, exists_tensor, -_root_.Prod.exists]
  mul_assoc := hom_ext fun x (y : G × G) => by
    obtain ⟨⟨a, b⟩, c⟩ := x
    simp [rel_pairsMul, exists_tensor, _root_.mul_assoc, -_root_.Prod.exists]

/-- The map `p ↦ (|p|, v p)` from the coend to the pairs, for an equivariant function `v`. -/
def ofValue (v : CoendPt G → G) (hv : ∀ g p, v (g • p) = g * v p * g⁻¹) : coend G ⟶ pairs G :=
  (⟨fun p x => (p.twist, v p) = x, fun h => by rw [← h], fun g p x h => by
    subst h
    exact _root_.Prod.ext (CoendPt.twist_smul g p) (hv g p)⟩ : Hom (coend G) (pairs G))

/-- The constant function `1` is equivariant. -/
theorem conj_one (g : G) (_ : CoendPt G) : (1 : G) = g * 1 * g⁻¹ := by group

variable {v w v' w' : CoendPt G → G} (hv : ∀ g p, v (g • p) = g * v p * g⁻¹)
  (hw : ∀ g p, w (g • p) = g * w p * g⁻¹) (hv' : ∀ g p, v' (g • p) = g * v' p * g⁻¹)
  (hw' : ∀ g p, w' (g • p) = g * w' p * g⁻¹)

/-- The product of two maps given by values. -/
theorem rel_ofValue_mul (p q : CoendPt G) (x : G × G) :
    Hom.rel ((ofValue v hv ⊗ₘ ofValue w hw) ≫ pairsMul) ((p, q) : CoendPt G × CoendPt G) x ↔
      (p.twist * q.twist, v p * w q) = x :=
  ⟨fun ⟨_, ⟨h₁, h₂⟩, h₃⟩ => h₃ ▸ h₁ ▸ h₂ ▸ rfl,
    fun h => ⟨((p.twist, v p), (q.twist, w q)), ⟨rfl, rfl⟩, h⟩⟩

/-- Two products of maps given by values, one of them after a bijection of points, agree if the
products of the values do. -/
theorem ofValue_mul_eq_iff {e : coend G ⊗ coend G ⟶ coend G ⊗ coend G}
    {c : CoendPt G → CoendPt G → CoendPt G × CoendPt G}
    (he : ∀ p q r, Hom.rel e ((p, q) : CoendPt G × CoendPt G) r ↔ r = c p q) :
    (ofValue v hv ⊗ₘ ofValue w hw) ≫ pairsMul =
        e ≫ (ofValue v' hv' ⊗ₘ ofValue w' hw') ≫ pairsMul ↔
      ∀ p q, v p * w q = v' (c p q).1 * w' (c p q).2 := by
  have key (p q : CoendPt G) (x : G × G) :
      Hom.rel (e ≫ (ofValue v' hv' ⊗ₘ ofValue w' hw') ≫ pairsMul)
        ((p, q) : CoendPt G × CoendPt G) x ↔
          (p.twist * q.twist, v' (c p q).1 * w' (c p q).2) = x := by
    have hd : p.twist * q.twist = (c p q).1.twist * (c p q).2.twist :=
      deg_eq e ((he p q _).2 rfl)
    rw [hd, ← rel_ofValue_mul hv' hw']
    exact ⟨fun ⟨r, hr, h⟩ => (he p q r).1 hr ▸ h, fun h => ⟨_, (he p q _).2 rfl, h⟩⟩
  refine ⟨fun h p q => ?_, fun h => hom_ext fun p x => ?_⟩
  · have h₁ := (rel_ofValue_mul hv hw p q _).2 rfl
    rw [h] at h₁
    exact (congrArg _root_.Prod.snd ((key p q _).1 h₁)).symm
  · refine (rel_ofValue_mul hv hw p.1 p.2 x).trans ?_
    rw [h]
    exact (key p.1 p.2 x).symm

end CategoryTheory.CrossedRel
