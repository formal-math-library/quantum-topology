import Canon.Lemmas.Bicategory.HomomorphismScalar
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.Endo
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Lines
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Products of endomorphisms

Let endomorphisms of two objects of a linear 2-category be indexed by pairs of bits, with
associative products, and let a 1-morphism between the objects carry the ones to the others, all up
to isomorphism. If the isomorphisms respect the exchange of the two generators, they can be scaled
so that they respect all products: a 2-cocycle of pairs of bits that is symmetric at the generators
is a coboundary.

## Main definitions and results

* `FurtherProofs.EmergentFermions.LoopProducts`: endomorphisms with associative products.
* `FurtherProofs.EmergentFermions.LoopProducts.map`: their images under a pseudofunctor.
* `FurtherProofs.EmergentFermions.LoopProducts.prod`: pairs of them.
* `FurtherProofs.EmergentFermions.LoopProducts.exists_squares`: squares that respect products.
-/

universe w w₁ w₂ v v₁ v₂ u u₁ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions

/-- A 2-cocycle of pairs of bits that is symmetric at the generators is a coboundary. -/
theorem exists_coboundary {k : Type*} [Field k] [IsAlgClosed k]
    {c : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 → k} (h0 : ∀ v w, c v w ≠ 0)
    (hc : ∀ v w z, c v w * c (v + w) z = c w z * c v (w + z))
    (hs : c (1, 0) (0, 1) = c (0, 1) (1, 0)) :
    ∃ l : ZMod 2 × ZMod 2 → k, (∀ v, l v ≠ 0) ∧ ∀ v w, l v * l w * c v w = l (v + w) := by
  have hl (v) : c v 0 = c 0 0 := mul_right_cancel₀ (h0 v 0) (by simpa using hc v 0 0)
  have hr (v) : c 0 v = c 0 0 := (mul_right_cancel₀ (h0 0 v) (by simpa using hc 0 0 v)).symm
  obtain ⟨o, ho⟩ : ∃ o : k, o * c 0 0 = 1 := ⟨_, inv_mul_cancel₀ (h0 0 0)⟩
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (o / c (1, 0) (1, 0)) two_pos
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (o / c (0, 1) (0, 1)) two_pos
  rw [eq_div_iff (h0 _ _)] at ha hb
  have h₁ : c (1, 0) (1, 0) * c 0 0 = c (1, 0) (0, 1) * c (1, 0) (1, 1) :=
    (congrArg (_ * ·) (hr (0, 1)).symm).trans (hc (1, 0) (1, 0) (0, 1))
  have h₂ : c (1, 0) (0, 1) * c (1, 1) (1, 0) = c (1, 0) (1, 0) * c 0 0 :=
    (congrArg (· * _) hs).trans ((hc (0, 1) (1, 0) (1, 0)).trans (congrArg (_ * ·) (hl (0, 1))))
  have h₃ : c (0, 1) (0, 1) * c 0 0 = c (1, 0) (0, 1) * c (0, 1) (1, 1) :=
    (congrArg (_ * ·) (hr (1, 0)).symm).trans
      ((hc (0, 1) (0, 1) (1, 0)).trans (congrArg (· * _) hs.symm))
  have h₄ : c (1, 0) (0, 1) * c (1, 1) (0, 1) = c (0, 1) (0, 1) * c 0 0 :=
    (hc (1, 0) (0, 1) (0, 1)).trans (congrArg (_ * ·) (hl (1, 0)))
  have h₅ : c (1, 0) (0, 1) * c (1, 1) (1, 1) = c (0, 1) (1, 1) * c (1, 0) (1, 0) :=
    hc (1, 0) (0, 1) (1, 1)
  obtain ⟨l, hl0, hla, hlb, hle⟩ : ∃ l : ZMod 2 × ZMod 2 → k, l 0 = o ∧ l (1, 0) = a ∧
      l (0, 1) = b ∧ l (1, 1) = a * b * c (1, 0) (0, 1) :=
    ⟨fun v => if v.1 = 0 then if v.2 = 0 then o else b else if v.2 = 0 then a else
      a * b * c (1, 0) (0, 1), by simp⟩
  have hV (v : ZMod 2 × ZMod 2) : v = 0 ∨ v = (1, 0) ∨ v = (0, 1) ∨ v = (1, 1) := by
    revert v
    decide
  have h (v w) : l v * l w * c v w = l (v + w) := by
    obtain rfl | rfl | rfl | rfl := hV v
    · rw [hr, hl0, zero_add]
      linear_combination l w * ho
    · obtain rfl | rfl | rfl | rfl := hV w
      · rw [hl, hl0, add_zero]
        linear_combination l (1, 0) * ho
      · rw [hla, show l ((1, 0) + (1, 0)) = o from hl0]
        linear_combination ha
      · rw [hla, hlb, show l ((1, 0) + (0, 1)) = _ from hle]
      · rw [hla, hle, show l ((1, 0) + (1, 1)) = _ from hlb]
        linear_combination b * ho + b * c 0 0 * ha - a ^ 2 * b * h₁
    · obtain rfl | rfl | rfl | rfl := hV w
      · rw [hl, hl0, add_zero]
        linear_combination l (0, 1) * ho
      · rw [hla, hlb, show l ((0, 1) + (1, 0)) = _ from hle, hs]
        ring
      · rw [hlb, show l ((0, 1) + (0, 1)) = o from hl0]
        linear_combination hb
      · rw [hlb, hle, show l ((0, 1) + (1, 1)) = _ from hla]
        linear_combination a * ho + a * c 0 0 * hb - a * b ^ 2 * h₃
    · obtain rfl | rfl | rfl | rfl := hV w
      · rw [hl, hl0, add_zero]
        linear_combination l (1, 1) * ho
      · rw [hla, hle, show l ((1, 1) + (1, 0)) = _ from hlb]
        linear_combination b * ho + b * c 0 0 * ha + a ^ 2 * b * h₂
      · rw [hlb, hle, show l ((1, 1) + (0, 1)) = _ from hla]
        linear_combination a * ho + a * c 0 0 * hb + a * b ^ 2 * h₄
      · rw [hle, show l ((1, 1) + (1, 1)) = o from hl0]
        linear_combination a ^ 2 * b ^ 2 * c (1, 0) (0, 1) * h₅ -
          a ^ 2 * b ^ 2 * c (1, 0) (1, 0) * h₃ + a ^ 2 * c (1, 0) (1, 0) * c 0 0 * hb +
          o * c 0 0 * ha + o * ho
  refine ⟨l, fun v hv => ?_, h⟩
  have := h v v
  rw [hv, zero_mul, zero_mul, CharTwo.add_self_eq_zero, hl0] at this
  rw [← this, zero_mul] at ho
  exact zero_ne_one ho

/-- Endomorphisms of an object, indexed by the elements of a monoid, with associative products. -/
structure LoopProducts (V : Type*) [AddMonoid V] {B : Type u} [Bicategory.{w, v} B] (X : B) where
  /-- The endomorphism of an element. -/
  loop : V → (X ⟶ X)
  /-- The product of two endomorphisms. -/
  mul {a b c : V} (h : a + b = c) : loop a ≫ loop b ≅ loop c
  mul_assoc {a b c ab bc abc : V} (h₁ : a + b = ab) (h₂ : ab + c = abc) (h₃ : b + c = bc)
    (h₄ : a + bc = abc) :
    (mul h₁).hom ▷ loop c ≫ (mul h₂).hom =
      (α_ (loop a) (loop b) (loop c)).hom ≫ loop a ◁ (mul h₃).hom ≫ (mul h₄).hom

namespace LoopProducts

section Map

variable {V : Type*} [AddMonoid V] {B : Type u} [Bicategory.{w, v} B] {X : B}
  (S : LoopProducts V X) {D : Type u₁} [Bicategory.{w₁, v₁} D]

/-- The images under a pseudofunctor. -/
@[simps]
def map (F : B ⥤ᵖ D) : LoopProducts V (F.obj X) where
  loop a := F.map (S.loop a)
  mul h := (F.mapComp _ _).symm ≪≫ F.map₂Iso (S.mul h)
  mul_assoc {a b c ab bc abc} h₁ h₂ h₃ h₄ := by
    have h := congrArg F.map₂ (S.mul_assoc h₁ h₂ h₃ h₄)
    simp only [PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_whisker_right,
      Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_associator, Category.assoc, cancel_epi,
      Iso.inv_hom_id_assoc] at h
    simp [h]

/-- The pairs of endomorphisms of two objects. -/
@[simps]
def prod {V' : Type*} [AddMonoid V'] {Y : D} (T : LoopProducts V' Y) :
    LoopProducts (V × V') (X, Y) where
  loop a := S.loop a.1 ×ₘ T.loop a.2
  mul h := Iso.prod (S.mul (congrArg Prod.fst h)) (T.mul (congrArg Prod.snd h))
  mul_assoc _ _ _ _ := Prod.ext (S.mul_assoc _ _ _ _) (T.mul_assoc _ _ _ _)

/-- The exchange of two endomorphisms. -/
def exchange {a b c : V} (h : a + b = c) (h' : b + a = c) :
    S.loop a ≫ S.loop b ≅ S.loop b ≫ S.loop a :=
  S.mul h ≪≫ (S.mul h').symm

theorem map_exchange (F : B ⥤ᵖ D) {a b c : V} (h : a + b = c) (h' : b + a = c) :
    (S.map F).exchange h h' = F.mapSquare (S.exchange h h') := by
  ext
  change ((F.mapComp _ _).inv ≫ F.map₂ (S.mul h).hom) ≫ F.map₂ (S.mul h').inv ≫
      (F.mapComp _ _).hom =
    (F.mapComp _ _).inv ≫ F.map₂ ((S.mul h).hom ≫ (S.mul h').inv) ≫ (F.mapComp _ _).hom
  simp

end Map

section Squares

variable {k : Type w₂} [Field k] {D : Type u} [Bicategory.{w, v} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D]

/-- The multiple of an isomorphism between legs is determined by the squares. -/
theorem eq_of_legsComm_smul {a b a' b' : D} {x : a ⟶ b} {x' : a' ⟶ b'} {u u₂ : a ⟶ a'}
    {v v₂ : b ⟶ b'} {n : u ≫ x' ≅ x ≫ v} {m : u₂ ≫ x' ≅ x ≫ v₂} {e : u ≅ u₂} {t : v ⟶ v₂}
    {r r' : k} (h0 : 𝟙 (u₂ ≫ x') ≠ 0) (h : LegsComm n m (r • e.hom) t)
    (h' : LegsComm n m (r' • e.hom) t) : r = r' := by
  have h := h.trans h'.symm
  rw [cancel_mono, LocallyLinear.smul_whiskerRight, LocallyLinear.smul_whiskerRight, ← sub_eq_zero,
    ← sub_smul, smul_eq_zero, sub_eq_zero] at h
  refine h.resolve_right fun h => h0 ?_
  rw [← inv_hom_whiskerRight, h, Limits.comp_zero]

/-- Pasting of scaled squares. -/
theorem sqVPaste_unitSMul {a a' b b' c c' : D} {u : a ⟶ b} {u' : a' ⟶ b'} {v : b ⟶ c}
    {v' : b' ⟶ c'} {x : a ⟶ a'} {y : b ⟶ b'} {z : c ⟶ c'} (σ : u ≫ y ≅ x ≫ u')
    (τ : v ≫ z ≅ y ≫ v') (r r' : kˣ) :
    (sqVPaste (σ.unitSMul r) (τ.unitSMul r')).hom = (r * r' : k) • (sqVPaste σ τ).hom := by
  simp [sqVPaste, LocallyLinear.whiskerLeft_smul, LocallyLinear.smul_whiskerRight, smul_smul]

variable {V : Type*} [AddMonoid V] {X Z : D} (P : LoopProducts V X) (Q : LoopProducts V Z)
  {u : X ⟶ Z} (n : ∀ a, P.loop a ≫ u ≅ u ≫ Q.loop a) (h0 : ∀ a, 𝟙 (P.loop a ≫ u) ≠ 0)
  (hend : ∀ a (t : P.loop a ≫ u ⟶ P.loop a ≫ u), ∃ r : k, t = r • 𝟙 _)

include h0 hend in
/-- Squares respect products up to scalars. -/
theorem exists_scalar {a b c : V} (h : a + b = c) :
    ∃ r : k, r ≠ 0 ∧ LegsComm (sqVPaste (n a) (n b)) (n c) (r • (P.mul h).hom) (Q.mul h).hom := by
  obtain ⟨r, hr⟩ := hend c ((P.mul h).inv ▷ u ≫ (sqVPaste (n a) (n b)).hom ≫
    u ◁ (Q.mul h).hom ≫ (n c).inv)
  refine ⟨r, ?_, ?_⟩
  · rintro rfl
    rw [zero_smul] at hr
    refine h0 c ?_
    have h1 : ((P.mul h).inv ▷ u ≫ (sqVPaste (n a) (n b)).hom ≫ u ◁ (Q.mul h).hom ≫ (n c).inv) ≫
        (n c).hom ≫ u ◁ (Q.mul h).inv ≫ (sqVPaste (n a) (n b)).inv ≫ (P.mul h).hom ▷ u = 𝟙 _ := by
      simp
    rw [← h1, hr, Limits.zero_comp]
  · rw [LegsComm, LocallyLinear.smul_whiskerRight, Linear.smul_comp, ← Linear.comp_smul,
      ← Category.id_comp (n c).hom, ← Linear.smul_comp, ← hr]
    simp

include h0 hend in
/-- Squares respect products up to a 2-cocycle. -/
theorem exists_cocycle : ∃ r : V → V → k, (∀ a b, r a b ≠ 0) ∧
    (∀ a b c, r a b * r (a + b) c = r b c * r a (b + c)) ∧
    ∀ {a b c} (h : a + b = c), LegsComm (sqVPaste (n a) (n b)) (n c)
      (r a b • (P.mul h).hom) (Q.mul h).hom := by
  choose r hr0 hr using fun a b => exists_scalar P Q n h0 hend (a := a) (b := b) rfl
  have hr {a b c} (h : a + b = c) : LegsComm (sqVPaste (n a) (n b)) (n c)
      (r a b • (P.mul h).hom) (Q.mul h).hom := by
    subst h
    exact hr a b
  refine ⟨r, hr0, fun a b c => ?_, hr⟩
  have h₁ := (sqVPaste_assoc_legs (n a) (n b) (n c)).comp
    (((hr rfl).sqVPaste (LegsComm.refl (n c))).comp (hr (c := a + b + c) rfl))
  have h₂ := ((LegsComm.refl (n a)).sqVPaste (hr (a := b) (b := c) rfl)).comp
    (hr (c := a + b + c) (add_assoc a b c).symm)
  have hP := P.mul_assoc (a := a) (b := b) (c := c) rfl rfl rfl (add_assoc a b c).symm
  have hQ := Q.mul_assoc (a := a) (b := b) (c := c) rfl rfl rfl (add_assoc a b c).symm
  refine eq_of_legsComm_smul (n := sqVPaste (n a) (sqVPaste (n b) (n c))) (m := n (a + b + c))
    (h0 _) (e := whiskerLeftIso _ (P.mul rfl) ≪≫ P.mul (add_assoc a b c).symm)
    (t := Q.loop a ◁ (Q.mul rfl).hom ≫ (Q.mul (add_assoc a b c).symm).hom) ?_ ?_
  · convert h₁ using 1
    · simp only [Iso.trans_hom, whiskerLeftIso_hom, ← cancel_epi (α_ _ _ _).hom, ← hP,
        Linear.comp_smul, Linear.smul_comp, LocallyLinear.smul_whiskerRight]
      simp [smul_smul, mul_comm, hP]
    · simp [hQ]
  · convert h₂ using 1
    · simp [smul_smul, mul_comm, LocallyLinear.whiskerLeft_smul]
    · simp

/-- Squares that respect products up to a coboundary can be scaled to respect them. -/
theorem exists_squares_of_coboundary {r : V → V → k} {l : V → k} (hl0 : ∀ a, l a ≠ 0)
    (hl : ∀ a b, l a * l b * r a b = l (a + b))
    (hr : ∀ {a b c} (h : a + b = c), LegsComm (sqVPaste (n a) (n b)) (n c)
      (r a b • (P.mul h).hom) (Q.mul h).hom) :
    ∃ n' : ∀ a, P.loop a ≫ u ≅ u ≫ Q.loop a, ∀ {a b c} (h : a + b = c),
      LegsComm (sqVPaste (n' a) (n' b)) (n' c) (P.mul h).hom (Q.mul h).hom := by
  refine ⟨fun a => (n a).unitSMul (Units.mk0 (l a) (hl0 a)), fun {a b c} h => ?_⟩
  have h' := hr h
  unfold LegsComm at h' ⊢
  subst h
  rw [LocallyLinear.smul_whiskerRight, Linear.smul_comp] at h'
  rw [sqVPaste_unitSMul, Linear.smul_comp, ← h', smul_smul, Iso.unitSMul_hom, Linear.comp_smul]
  exact congrArg (· • _) (hl a b).symm

end Squares

section Bits

variable {k : Type w₂} [Field k] [IsAlgClosed k] {D : Type u} [Bicategory.{w, v} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D] {X Z : D}
  {u : X ⟶ Z}

/-- **Squares that respect the exchange of the generators can be scaled to respect products.** -/
theorem exists_squares (P : LoopProducts (ZMod 2 × ZMod 2) X)
    (Q : LoopProducts (ZMod 2 × ZMod 2) Z) (n : ∀ a, P.loop a ≫ u ≅ u ≫ Q.loop a)
    (h0 : ∀ a, 𝟙 (P.loop a ≫ u) ≠ 0)
    (hend : ∀ a (t : P.loop a ≫ u ⟶ P.loop a ≫ u), ∃ r : k, t = r • 𝟙 _)
    (hs : LegsComm (sqVPaste (n (1, 0)) (n (0, 1))) (sqVPaste (n (0, 1)) (n (1, 0)))
      (P.exchange (c := (1, 1)) rfl rfl).hom (Q.exchange (c := (1, 1)) rfl rfl).hom) :
    ∃ n' : ∀ a, P.loop a ≫ u ≅ u ≫ Q.loop a, ∀ {a b c} (h : a + b = c),
      LegsComm (sqVPaste (n' a) (n' b)) (n' c) (P.mul h).hom (Q.mul h).hom := by
  obtain ⟨r, hr0, hc, hr⟩ := exists_cocycle P Q n h0 hend
  have hs : r (1, 0) (0, 1) = r (0, 1) (1, 0) := by
    have h₂ := hs.comp (hr (a := (0, 1)) (b := (1, 0)) (c := (1, 1)) rfl)
    refine eq_of_legsComm_smul (h0 _) (hr (a := (1, 0)) (b := (0, 1)) (c := (1, 1)) rfl) ?_
    convert h₂ using 1
    · simp [exchange]
    · simp [exchange]
  obtain ⟨l, hl0, hl⟩ := exists_coboundary hr0 hc hs
  exact exists_squares_of_coboundary P Q n hl0 hl hr

/-- **Squares at one bit can be scaled to respect products.** -/
theorem exists_squares_of_bit (P : LoopProducts (ZMod 2) X) (Q : LoopProducts (ZMod 2) Z)
    (n : ∀ a, P.loop a ≫ u ≅ u ≫ Q.loop a) (h0 : ∀ a, 𝟙 (P.loop a ≫ u) ≠ 0)
    (hend : ∀ a (t : P.loop a ≫ u ⟶ P.loop a ≫ u), ∃ r : k, t = r • 𝟙 _) :
    ∃ n' : ∀ a, P.loop a ≫ u ≅ u ≫ Q.loop a, ∀ {a b c} (h : a + b = c),
      LegsComm (sqVPaste (n' a) (n' b)) (n' c) (P.mul h).hom (Q.mul h).hom := by
  obtain ⟨r, hr0, hc, hr⟩ := exists_cocycle P Q n h0 hend
  have h₁ : r 1 0 = r 0 0 := mul_right_cancel₀ (hr0 1 0) (by simpa using hc 1 0 0)
  have h₂ : r 0 1 = r 0 0 := (mul_right_cancel₀ (hr0 0 1) (by simpa using hc 0 0 1)).symm
  obtain ⟨l, hl0, hl⟩ := exists_coboundary (c := fun v w => r v.1 w.1) (fun _ _ => hr0 _ _)
    (fun _ _ _ => hc _ _ _) (h₁.trans h₂.symm)
  exact exists_squares_of_coboundary P Q n (l := fun a => l (a, 0)) (fun _ => hl0 _)
    (fun a b => hl (a, 0) (b, 0)) hr

end Bits

end LoopProducts

end FurtherProofs.EmergentFermions
