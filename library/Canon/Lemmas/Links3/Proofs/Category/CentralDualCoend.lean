import Canon.Lemmas.Links3.Category.DualCoendCentre
import Canon.Lemmas.Links3.Proofs.Category.DualCoend
import Canon.Published3.Category.CentralDualCoend

/-!
# The half-braiding of the coend of `X ⊗ X∨`: two versions that agree

A proof in the library gives its coend `Canon.DualCoend.obj` the half-braiding
`Canon.DualCoend.braiding`, which moves an object `c` from the right of the coend to its left. The
official half-braiding is described by its inverse, which moves `c` from the left to the right. They
are the same, and so are the two objects of the Drinfeld centre.

## Main results

* `Published3.Links.CentralDualCoend.existsUnique_iso`: the two ways to move an object past the
  coend are inverse to each other.
* `Published3.Links.CentralDualCoend.forall_comp_inv_eq_iff`: the two descriptions of the
  half-braiding agree.
* `Published3.Links.CentralDualCoend.isCentralDualCoend_centerObj`: in a braided category the
  proof's object of the centre, with the unit and the multiplication of the coend, is the official
  one.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory ExactPairing

namespace Published3.Links.CentralDualCoend

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [∀ X Y : C, Module.Finite k (X ⟶ Y)] [HasFiniteBiproducts C] (G : C)
  (hG : ∀ X : C, ∃ (n : ℕ) (p : Fin n → (X ⟶ G)) (s : Fin n → (G ⟶ X)), ∑ a, p a ≫ s a = 𝟙 X)

/-- The morphisms to the coend for an arbitrary left dual. -/
theorem leg_eq (Y' Y : C) [ExactPairing Y' Y] :
    Published3.DualCoend.leg (fun L => Canon.DualCoend.ι k G hG (ᘁL) L) Y' Y =
      Canon.DualCoend.ι k G hG Y' Y := by
  have h := Canon.DualCoend.ι_dinatural k G hG
    (areMates_leftDualIso_hom ‹ExactPairing Y' Y› HasLeftDual.exact)
  rwa [id_whiskerRight, Category.id_comp] at h

variable [∀ c : C, PreservesFiniteColimits (tensorRight c)]

/-- The proof's half-braiding is the official one of its coend. -/
theorem braiding_eq (c : C) : Canon.DualCoend.braiding k G hG c =
    (Published3.DualCoend.conjCoend (DualCoend.isDualCoend k G hG)).β c := by
  refine (DualCoend.isDualCoend k G hG).whiskerRight_hom_ext c cᘁ fun b => ?_
  refine (Canon.DualCoend.ι_braiding k G hG c cᘁ (ᘁb) b).trans ?_
  refine Eq.trans ?_
    (Published3.DualCoend.whiskerRight_comp_β (DualCoend.isDualCoend k G hG) c b).symm
  rw [leg_eq]
  rfl

/-- **The two ways to move an object past the coend** are inverse to each other: the morphisms that
move `c` to the left in the proof and the official ones that move `c` to the right are the
components of one isomorphism and of its inverse. -/
theorem existsUnique_iso (c : C) :
    ∃! e : Canon.DualCoend.obj k G ⊗ c ≅ c ⊗ Canon.DualCoend.obj k G,
      (∀ (c' P X : C) [ExactPairing c c'] [ExactPairing P X],
        Canon.DualCoend.ι k G hG P X ▷ c ≫ e.hom = (Canon.DualCoend.slide k G hG c c').app P X) ∧
      ∀ b : C, c ◁ Canon.DualCoend.ι k G hG (ᘁb) b ≫ e.inv =
        dualCoendSlide (fun b => Canon.DualCoend.ι k G hG (ᘁb) b) c b := by
  have h := DualCoend.isDualCoend k G hG
  refine ⟨(Published3.DualCoend.halfBraiding h).β c, ⟨fun c' P X _ _ => ?_, fun b =>
    Published3.DualCoend.whiskerLeft_comp_halfBraiding_inv h c b⟩, fun e he => Iso.ext ?_⟩
  · refine Eq.trans ?_ (Canon.DualCoend.ι_braiding k G hG c c' P X)
    rw [braiding_eq]
    rfl
  · exact Published3.DualCoend.hom_eq_β h e he.2

/-- **The half-braidings agree**: a half-braiding of the proof's coend has the official values on
the components exactly when it is the proof's half-braiding. -/
theorem forall_comp_inv_eq_iff (β : HalfBraiding (Canon.DualCoend.obj k G)) :
    (∀ c b : C, c ◁ Canon.DualCoend.ι k G hG (ᘁb) b ≫ (β.β c).inv =
        dualCoendSlide (fun b => Canon.DualCoend.ι k G hG (ᘁb) b) c b) ↔
      ∀ c, (β.β c).hom = Canon.DualCoend.braiding k G hG c := by
  have h := DualCoend.isDualCoend k G hG
  refine ⟨fun hβ c => ?_, fun hβ c b => ?_⟩
  · rw [braiding_eq]
    exact Published3.DualCoend.hom_eq_β h _ (hβ c)
  · have e : β.β c = (Published3.DualCoend.halfBraiding h).β c :=
      Iso.ext ((hβ c).trans (braiding_eq k G hG c))
    rw [e]
    exact Published3.DualCoend.whiskerLeft_comp_halfBraiding_inv h c b

/-- **The coends agree as objects of the Drinfeld centre**: in a braided category the proof's object
of the centre is the half-braided algebra of the coend, with the unit and the multiplication of the
coend. -/
theorem isCentralDualCoend_centerObj [BraidedCategory C]
    {m : Canon.DualCoend.obj k G ⊗ Canon.DualCoend.obj k G ⟶ Canon.DualCoend.obj k G}
    (hm : TensorCat.IsDualCoendMul (𝟭 C) (DualCoend.isDualCoend k G hG) m) :
    IsCentralDualCoend (Canon.DualCoend.centerObj k G hG)
      (fun b => Canon.DualCoend.ι k G hG (ᘁb) b)
      (TensorCat.coendUnit (𝟭 C) fun b => Canon.DualCoend.ι k G hG (ᘁb) b) m :=
  ⟨DualCoend.isDualCoend k G hG, rfl, hm,
    (forall_comp_inv_eq_iff k G hG (Canon.DualCoend.centerObj k G hG).2).2 fun _ => rfl⟩

end Published3.Links.CentralDualCoend
