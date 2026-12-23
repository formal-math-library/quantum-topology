/-
Identified components at opposite marks determine squares at all 1-morphisms.
-/
import Canon.Lemmas.CategoryTheory.RetractFamily.NatTrans
import Canon.Lemmas.FurtherProofs.EmergentFermions.Recognition.Generators
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Parity

/-!
# Squares at all 1-morphisms

A half-braiding past marked objects has squares at the 1-morphisms of the class. If every mark has
an opposite one, and the components at opposite marks are identified, then these squares extend to
all 1-morphisms between marked objects, naturally and multiplicatively.

## Main results

* `FurtherProofs.EmergentFermions.Restriction.Parity.generates`: 1-morphisms are retracts of sums
  of homogeneous ones.
* `FurtherProofs.EmergentFermions.MarkedBraiding.OddFamily.exists_squares`: the squares.
-/

universe w₀ w₁ w₂ v₁ v₂ u₁ u₂ x w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Generators

variable {k : Type w₀} [Field k] {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u₂}
  [Bicategory.{w₂, v₂} D] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] [LocallyLinear k D]
  {F F' : M ⥤ᵖ D} [F.IsLinear k] [F'.IsLinear k] {y z z' : M} {s : F.obj y ⟶ F'.obj y}
  {t : F.obj z ⟶ F'.obj z} {r : F.obj z' ⟶ F'.obj z'} {I J : Type*}

include k in
/-- Natural squares at generating 1-morphisms extend to all 1-morphisms. -/
private theorem exists_squares_of_generates {p : I → (y ⟶ z)} (hp : RetractPres.Generates p)
    (n : ∀ i, F.map (p i) ≫ t ≅ s ≫ F'.map (p i))
    (hn : ∀ {i j} (θ : p i ⟶ p j), LegsComm (n i) (n j) (F.map₂ θ) (F'.map₂ θ)) :
    ∃ σ : ∀ f : y ⟶ z, F.map f ≫ t ≅ s ≫ F'.map f,
      (∀ {f g : y ⟶ z} (η : f ⟶ g), LegsComm (σ f) (σ g) (F.map₂ η) (F'.map₂ η)) ∧
        ∀ i, σ (p i) = n i := by
  have := Pseudofunctor.IsLinear.additive k (F := F) y z
  have := Pseudofunctor.IsLinear.additive k (F := F') y z
  have := postcomp_additive k (F.obj y) t
  have := precomp_additive k (F'.obj z) s
  obtain ⟨σ, hσ⟩ := hp.exists_natIso (G := F.mapFunctor y z ⋙ postcomp _ t)
    (G' := F'.mapFunctor y z ⋙ precomp _ s) n hn
  exact ⟨fun f => σ.app f, fun η => σ.hom.naturality η, fun i => Iso.ext (hσ i)⟩

include k in
/-- Zero 2-morphisms between legs commute with squares. -/
private theorem legsComm_map₂_zero {f g : y ⟶ z} (n : F.map f ≫ t ≅ s ≫ F'.map f)
    (m : F.map g ≫ t ≅ s ≫ F'.map g) : LegsComm n m (F.map₂ 0) (F'.map₂ 0) := by
  have := Pseudofunctor.IsLinear.additive k (F := F) y z
  have := Pseudofunctor.IsLinear.additive k (F := F') y z
  have h₁ : F.map₂ (0 : f ⟶ g) = 0 := (F.mapFunctor y z).map_zero f g
  have h₂ : F'.map₂ (0 : f ⟶ g) = 0 := (F'.mapFunctor y z).map_zero f g
  rw [h₁, h₂]
  exact legsComm_sum k (∅ : Finset Empty) (f := Empty.elim) (g := Empty.elim) (by simp)

variable (k F) in
include k in
omit [LocallyLinear k D] in
/-- The image of an identity that is a sum. -/
theorem sum_map₂ {p : I → (y ⟶ z)} {n : ℕ} {d : Fin n → I} {f : y ⟶ z}
    (P : RetractPres p d f) : ∑ j, F.map₂ (P.s j ≫ P.r j) = 𝟙 (F.map f) := by
  have := Pseudofunctor.IsLinear.additive k (F := F) y z
  have h := (F.mapFunctor y z).map_sum (fun j => P.s j ≫ P.r j) Finset.univ
  rw [P.sum_s_r, CategoryTheory.Functor.map_id] at h
  exact h.symm

include k in
/-- Natural squares that are multiplicative at generating 1-morphisms are multiplicative. -/
private theorem legsComm_mapComp_of_generates {p : I → (y ⟶ z)} (hp : RetractPres.Generates p)
    {q : J → (z ⟶ z')} (hq : RetractPres.Generates q)
    {σ : ∀ f : y ⟶ z, F.map f ≫ t ≅ s ≫ F'.map f} {τ : ∀ f : z ⟶ z', F.map f ≫ r ≅ t ≫ F'.map f}
    {ρ : ∀ f : y ⟶ z', F.map f ≫ r ≅ s ≫ F'.map f}
    (hσ : ∀ {f g : y ⟶ z} (η : f ⟶ g), LegsComm (σ f) (σ g) (F.map₂ η) (F'.map₂ η))
    (hτ : ∀ {f g : z ⟶ z'} (η : f ⟶ g), LegsComm (τ f) (τ g) (F.map₂ η) (F'.map₂ η))
    (hρ : ∀ {f g : y ⟶ z'} (η : f ⟶ g), LegsComm (ρ f) (ρ g) (F.map₂ η) (F'.map₂ η))
    (h : ∀ i j, LegsComm (sqVPaste (σ (p i)) (τ (q j))) (ρ (p i ≫ q j)) (F.mapComp _ _).inv
      (F'.mapComp _ _).inv) (f : y ⟶ z) (g : z ⟶ z') :
    LegsComm (sqVPaste (σ f) (τ g)) (ρ (f ≫ g)) (F.mapComp f g).inv (F'.mapComp f g).inv := by
  obtain ⟨n, d, ⟨P⟩⟩ := hp f
  obtain ⟨m, e, ⟨Q⟩⟩ := hq g
  rw [← sum_mapComp_inv k F P.s P.r Q.s Q.r (sum_map₂ k F P) (sum_map₂ k F Q),
    ← sum_mapComp_inv k F' P.s P.r Q.s Q.r (sum_map₂ k F' P) (sum_map₂ k F' Q)]
  exact legsComm_sum k _ fun i _ => legsComm_sum k _ fun j _ =>
    ((hσ (P.s i)).sqVPaste (hτ (Q.s j))).comp ((h (d i) (e j)).comp (hρ _))

end Generators

variable {M : Type u} [Bicategory.{w, v} M] [∀ a b : M, Preadditive (a ⟶ b)]
  {MC : MonoidalBicategory M} {R : Restriction.{x} MC}

/-- The 1-morphisms between two marked objects that belong to the class for one of two marks of the
target. -/
abbrev Restriction.Homogeneous {y z : M} (s : R.Mark y) (t t' : R.Mark z) :=
  {f : y ⟶ z // R.Mem s t f} ⊕ {f : y ⟶ z // R.Mem s t' f}

/-- Every 1-morphism between marked objects is a retract of a sum of homogeneous ones. -/
theorem Restriction.Parity.generates (P : R.Parity) {y z : M} (s : R.Mark y) {t t' : R.Mark z}
    (h : P.Opposite t t') : RetractPres.Generates
      (Sum.elim Subtype.val Subtype.val : Restriction.Homogeneous s t t' → (y ⟶ z)) := fun f => by
  obtain ⟨f₀, f₁, i₀, p₀, i₁, p₁, h₀, h₁, e⟩ := P.exists_parts s h f
  exact ⟨2, ![.inl ⟨f₀, h₀⟩, .inr ⟨f₁, h₁⟩], ⟨⟨Fin.cons p₀ (Fin.cons p₁ finZeroElim),
    Fin.cons i₀ (Fin.cons i₁ finZeroElim), (Fin.sum_univ_two _).trans e⟩⟩⟩

namespace MarkedBraiding

variable {k : Type w₀} [Field k] [∀ a b : M, Linear k (a ⟶ b)] {P : R.Parity} {a : M}
  {B : MarkedBraiding R a}

namespace OddFamily

variable (ν : B.OddFamily P) {y z : M} {s s' : R.Mark y} {t t' : R.Mark z}

omit [∀ a b : M, Linear k (a ⟶ b)] in
/-- The two identifications for two opposite marks are inverse to each other. -/
theorem iso_comp_symm (h : P.Opposite s s') :
    (ν.iso h).hom ≫ (ν.iso (P.symm h)).hom = 𝟙 (B.app s) := by
  rw [← ν.iso_symm h, Iso.symm_hom, Iso.hom_inv_id]

/-- The square at an odd 1-morphism. -/
private def oddSquare (h : P.Opposite t t') {f : y ⟶ z} (hf : R.Mem s t' f) :
    MC.tensorHom (𝟙 a) f ≫ B.app t ≅ B.app s ≫ MC.tensorHom f (𝟙 a) :=
  whiskerLeftIso _ (ν.iso h) ≪≫ B.square hf

omit [∀ a b : M, Linear k (a ⟶ b)] in
/-- The square at an odd 1-morphism corresponds to the one for the opposite mark. -/
private theorem squareComm_oddSquare (h : P.Opposite t t') {f : y ⟶ z} (hf : R.Mem s t' f) :
    SquareComm (ν.oddSquare h hf) (B.square hf) (𝟙 (B.app s)) (ν.iso h).hom := by
  simp [SquareComm, oddSquare]

include k in
/-- Natural squares at the 1-morphisms between two marked objects. -/
private theorem exists_square (hC : MC.IsLinear k) (s : R.Mark y) (h : P.Opposite t t') :
    ∃ σ : ∀ f : y ⟶ z, MC.tensorHom (𝟙 a) f ≫ B.app t ≅ B.app s ≫ MC.tensorHom f (𝟙 a),
      (∀ {f g : y ⟶ z} (η : f ⟶ g), LegsComm (σ f) (σ g) (leftMap₂ a η) (rightMap₂ η a)) ∧
      (∀ {f : y ⟶ z} (hf : R.Mem s t f), σ f = B.square hf) ∧
      ∀ {f : y ⟶ z} (hf : R.Mem s t' f), SquareComm (σ f) (B.square hf) (𝟙 _) (ν.iso h).hom := by
  have := hC.toLocallyLinear
  have := isLinear_tensorLeftBy hC a
  have := isLinear_tensorRightBy hC a
  obtain ⟨σ, hσ, hσ'⟩ := exists_squares_of_generates (k := k) (P.generates s h)
    (F := tensorLeftBy MC.toTensorAssociator a) (F' := tensorRightBy MC.toTensorAssociator a)
    (Sum.rec (fun f => B.square f.2) fun f => ν.oddSquare h f.2) (by
      rintro (f | f) (g | g) η
      · exact B.naturality f.2 g.2 η
      · obtain rfl : η = 0 := P.eq_zero h f.2 g.2 η
        exact legsComm_map₂_zero (k := k) _ _
      · obtain rfl : η = 0 := P.eq_zero (P.symm h) f.2 g.2 η
        exact legsComm_map₂_zero (k := k) _ _
      · exact (B.naturality f.2 g.2 η).congr_ends (Iso.refl _) (ν.iso h).symm
          (SquareComm.inv (Iso.refl _) _ (ν.squareComm_oddSquare h f.2))
          (SquareComm.inv (Iso.refl _) _ (ν.squareComm_oddSquare h g.2)))
  exact ⟨σ, hσ, fun hf => hσ' (.inl ⟨_, hf⟩), fun hf => (hσ' (.inr ⟨_, hf⟩)).symm ▸
    ν.squareComm_oddSquare h hf⟩

omit [∀ a b : M, Linear k (a ⟶ b)] in
/-- The squares at an odd 1-morphism, for two marks opposite to that of its target. -/
private theorem squareComm_of_opposite {t₁ t₂ : R.Mark z} (h₁ : P.Opposite t t₁)
    (h₂ : P.Opposite t t₂) {f : y ⟶ z} (hf₁ : R.Mem s t₁ f) (hf₂ : R.Mem s t₂ f) :
    SquareComm (B.square hf₁) (B.square hf₂) (𝟙 (B.app s))
      ((ν.iso h₁).inv ≫ (ν.iso h₂).hom) := by
  obtain ⟨s', hs⟩ := P.exists_opposite s
  have hf : R.Mem s' t f := P.mem hs (P.symm h₁) hf₁
  simpa using (SquareComm.inv _ _ (ν.naturality (P.symm hs) h₁ hf)).comp
    (ν.naturality (P.symm hs) h₂ hf)

omit [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] in
/-- Squares that correspond to those at two 1-morphisms of the class and at their composite. -/
private theorem legsComm_comp {z' : M} {r r' : R.Mark z'} {f : y ⟶ z} {g : z ⟶ z'}
    {σ : MC.tensorHom (𝟙 a) f ≫ B.app t ≅ B.app s ≫ MC.tensorHom f (𝟙 a)}
    {τ : MC.tensorHom (𝟙 a) g ≫ B.app r ≅ B.app t ≫ MC.tensorHom g (𝟙 a)}
    {ρ : MC.tensorHom (𝟙 a) (f ≫ g) ≫ B.app r ≅ B.app s ≫ MC.tensorHom (f ≫ g) (𝟙 a)}
    {hf : R.Mem s t' f} {hg : R.Mem t' r' g} {e : B.app t ⟶ B.app t'} {e' : B.app r ≅ B.app r'}
    (hσ : SquareComm σ (B.square hf) (𝟙 _) e) (hτ : SquareComm τ (B.square hg) e e'.hom)
    (hρ : SquareComm ρ (B.square (R.comp_mem hf hg)) (𝟙 _) e'.hom) :
    LegsComm (sqVPaste σ τ) ρ (leftComp a f g).inv (rightComp f g a).inv :=
  (B.comp hf hg).congr_ends (Iso.refl _) e'.symm (SquareComm.inv (Iso.refl _) e' (hσ.sqVPaste hτ))
    (SquareComm.inv (Iso.refl _) e' hρ)

/-- **Identified components at opposite marks determine squares at all 1-morphisms.** -/
theorem exists_squares (hC : MC.IsLinear k) (ν : B.OddFamily P) :
    ∃ q : B.Squares, q.Extends ν := by
  have := hC.toLocallyLinear
  have := isLinear_tensorLeftBy hC a
  have := isLinear_tensorRightBy hC a
  choose o ho using fun {y : M} (s : R.Mark y) => P.exists_opposite s
  choose σ hσ hσ₀ hσ₁ using fun {y z : M} (s : R.Mark y) (t : R.Mark z) =>
    ν.exists_square hC s (ho t)
  have hσ₂ {y z : M} {s : R.Mark y} {t t' : R.Mark z} (h : P.Opposite t t') {f : y ⟶ z}
      (hf : R.Mem s t' f) : SquareComm (σ s t f) (B.square hf) (𝟙 _) (ν.iso h).hom := by
    have hf' : R.Mem s (o t) f := P.mem (P.symm (ho s)) (ho t) (P.mem (ho s) (P.symm h) hf)
    simpa using (hσ₁ s t hf').comp (ν.squareComm_of_opposite (ho t) h hf' hf)
  have h₀ {y z : M} {s : R.Mark y} {t : R.Mark z} {f : y ⟶ z} (hf : R.Mem s t f) :
      SquareComm (σ s t f) (B.square hf) (𝟙 _) (𝟙 _) := hσ₀ s t hf ▸ SquareComm.refl _
  refine ⟨⟨σ, hσ₀ _ _, hσ, fun {y z z'} s t r f g => ?_⟩, fun {y s s'} h => ?_⟩
  · refine legsComm_mapComp_of_generates (k := k) (P.generates s (ho t)) (P.generates t (ho r))
      (F := tensorLeftBy MC.toTensorAssociator a) (F' := tensorRightBy MC.toTensorAssociator a)
      (hσ s t) (hσ t r) (hσ s r) ?_ f g
    rintro (⟨f, hf⟩ | ⟨f, hf⟩) (⟨g, hg⟩ | ⟨g, hg⟩)
    · exact legsComm_comp (e' := Iso.refl _) (h₀ hf) (h₀ hg) (h₀ _)
    · exact legsComm_comp (h₀ hf) (hσ₂ (ho r) hg) (hσ₂ (ho r) _)
    · exact legsComm_comp (hσ₂ (ho t) hf) (hσ₀ t r hg ▸ ν.naturality (ho t) (ho r) hg)
        (hσ₂ (ho r) _)
    · have h₁ := (hσ₂ (ho r) hg).comp (ν.naturality (ho t) (P.symm (ho r)) hg)
      rw [Category.id_comp, ν.iso_comp_symm] at h₁
      exact legsComm_comp (e' := Iso.refl _) (hσ₂ (ho t) hf) h₁ (h₀ _)
  · have h₁ := ν.naturality h h (R.id_mem s)
    rw [← hσ₀] at h₁
    simpa using h₁.comp (SquareComm.inv (Iso.refl _) _ (hσ₂ h (P.mem h h (R.id_mem s))))

end OddFamily

end MarkedBraiding

end FurtherProofs.EmergentFermions

end
