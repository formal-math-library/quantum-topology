/-
Trivialised double half-braidings along 1-morphisms that absorb another.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.FusionHom
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.AdjointNaturality
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Extension
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.TrivialisedRetract
import Canon.Lemmas.FurtherProofs.EmergentFermions.Recognition.Anticommuting
import Canon.Lemmas.FurtherProofs.EmergentFermions.Simples.TwoComponents

/-!
# Trivialisations along 1-morphisms that absorb another

Let `σ : X ⟶ Y` be a simple 1-morphism of the centre between simple objects, and let `ψ` be the only
nontrivial simple endomorphism of `X`. If `σ` absorbs `ψ`, then the identity and `ψ` cover the
endomorphism of the retraction that `σ` gives. So trivialisations of double half-braidings with `X`
pass to `Y` if they commute with `ψ`, and the same holds in the other direction. Trivialisations
that belong to one another commute with the same 1-morphisms.

* `FurtherProofs.EmergentFermions.exists_cover_of_absorbs`
* `FurtherProofs.EmergentFermions.exists_isCentralTrivialisation_of_absorbs`
* `FurtherProofs.EmergentFermions.exists_isCentralTrivialisation_of_absorbed`
* `FurtherProofs.EmergentFermions.squareComm_doubleSquare_iff`
-/

universe w v u

open CategoryTheory Bicategory Limits HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

section Cover

variable {M : Type u} [Bicategory.{w, v} M] {C : MonoidalBicategory M} {k : Type*} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]

/-- 2-cells commute with the double half-braidings of `W` at a 1-morphism of the centre if they do
so at 1-morphisms of the centre that cover it. -/
theorem squareComm_squareAfter_of_cover (hC : C.IsLinear k) {X Y : HalfBraided C} {f : X ⟶ Y}
    {J : Type*} {s : Finset J} {g : J → (X ⟶ Y)} (i : ∀ j, g j ⟶ f)
    (p : ∀ j, TwoHalfBraiding.Hom.hom f ⟶ TwoHalfBraiding.Hom.hom (g j))
    (h : ∑ j ∈ s, p j ≫ (i j).1 = 𝟙 _) {W : HalfBraided C}
    {t : W.braiding.app X.obj ≫ X.braiding.app W.obj ⟶ 𝟙 _}
    {t' : W.braiding.app Y.obj ≫ Y.braiding.app W.obj ⟶ 𝟙 _}
    (hg : ∀ j, SquareComm (squareAfter W (g j)) (idNat _) t t') :
    SquareComm (squareAfter W f) (idNat _) t t' := by
  have := hC.toLocallyLinear
  refine squareComm_of_cover (k := k) (s := s) (r := fun j => leftMap₂ W.obj (i j).1)
    (t := fun j => leftMap₂ W.obj (i j).1) (j := fun j => leftMap₂ W.obj (p j)) ?_
    (fun j => (braidingBack W ≫ braidingAt C W.obj).naturality_naturality (i j))
    (fun j => LegsComm.idNat _) hg
  let F := tensorLeftBy C.toTensorAssociator W.obj
  have := (isLinear_tensorLeftBy hC W.obj).additive X.obj Y.obj
  change ∑ j ∈ s, F.map₂ (p j) ≫ F.map₂ (i j).1 = 𝟙 _
  simp only [← PrelaxFunctor.map₂_comp]
  exact ((F.mapFunctor X.obj Y.obj).map_sum _ s).symm.trans ((congrArg F.map₂ h).trans
    (F.map₂_id _))

end Cover

section Adjoint

variable {B : Type u} [Bicategory.{w, v} B] {k : Type*} [Field k]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]

/-- Let the endomorphisms of a left adjoint `f` be scalars, and let `x` absorb it. The 2-morphisms
from `x` to the monad of the adjunction are multiples of one. -/
theorem exists_eq_smul_homEquiv₂ {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g)
    (hf : ∀ η : f ⟶ f, ∃ c : k, η = c • 𝟙 f) {x : a ⟶ a} (e : x ≫ f ≅ f) (u : x ⟶ f ≫ g) :
    ∃ c : k, u = c • adj.homEquiv₂ e.hom := by
  obtain ⟨c, hc⟩ := hf (e.inv ≫ adj.homEquiv₂.symm u)
  refine ⟨c, ?_⟩
  rw [← adj.homEquiv₂.apply_symm_apply u, ← e.hom_inv_id_assoc (adj.homEquiv₂.symm u), hc]
  simp [Adjunction.homEquiv₂_apply, LocallyLinear.smul_whiskerRight]

/-- A right adjoint of a simple 1-morphism to a simple object is simple. -/
theorem simple_of_adjoint [IsAlgClosed k] (hB : IsFiniteSemisimpleTwoCategory B k) {X Y : B}
    [Simple (𝟙 Y)] {f : X ⟶ Y} [Simple f] {g : Y ⟶ X} (adj : f ⊣ g) : Simple g := by
  have := (hB.isFiniteSemisimple Y X).1
  refine Reduction.simple_of_scalar_end (k := k)
    (not_isZero_of_adjoint hB adj (Simple.not_isZero f)) fun η => ?_
  obtain ⟨c, hc⟩ := exists_eq_smul_id_of_simple (hB.isFiniteSemisimple X Y)
    ((conjugateEquiv adj adj).symm η)
  have h := conjugateEquiv_id adj
  refine ⟨c, ?_⟩
  rw [← (conjugateEquiv adj adj).apply_symm_apply η, hc, ← h, conjugateEquiv_apply',
    conjugateEquiv_apply', LocallyLinear.smul_whiskerRight, LocallyLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, Linear.comp_smul]

end Adjoint

variable {M : Type u} [Bicategory.{w, v} M] {C : MonoidalBicategory M} {k : Type*} [Field k]
  [IsAlgClosed k] [CharZero k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]

/-- The adjunction below one of the centre. -/
def adjunctionVal {X Y : HalfBraided C} {f : X ⟶ Y} {g : Y ⟶ X} (adj : f ⊣ g) :
    TwoHalfBraiding.Hom.hom f ⊣ TwoHalfBraiding.Hom.hom g :=
  ⟨adj.unit.1, adj.counit.1, congrArg Subtype.val adj.left_triangle,
    congrArg Subtype.val adj.right_triangle⟩

/-- Let the simple endomorphisms of `X` be the identity and `ψ`. A simple 1-morphism `σ` of the
centre which absorbs `ψ` is the point of a retraction, and the identity and `ψ` cover its
endomorphism. -/
theorem exists_cover_of_absorbs (hC : IsFusionTwoCategory k C) {X Y : HalfBraided C}
    (hY : Simple (𝟙 Y.obj)) {ψ : X ⟶ X} (hψ : ∀ S : X.obj ⟶ X.obj, Simple S →
      Nonempty (S ≅ 𝟙 _) ∨ Nonempty (S ≅ TwoHalfBraiding.Hom.hom ψ)) (σ : X ⟶ Y)
    (hσ : Simple (TwoHalfBraiding.Hom.hom σ)) (e : ψ ≫ σ ≅ σ) :
    ∃ r : PointRetraction X Y, r.point = σ ∧ Nonempty (σ ⊣ r.back) ∧
      ∃ (N : ℕ) (g : Fin N → (X ⟶ X)) (v : ∀ j, g j ⟶ r.point ≫ r.back)
        (q : ∀ j, TwoHalfBraiding.Hom.hom (r.point ≫ r.back) ⟶ TwoHalfBraiding.Hom.hom (g j)),
        (∀ j, g j = 𝟙 _ ∨ g j = ψ) ∧ ∑ j, q j ≫ (v j).1 = 𝟙 _ := by
  have := hC.isLinear.toLocallyLinear
  obtain ⟨r, rfl, ⟨adj⟩⟩ := exists_pointRetraction_centre hC hY σ (Simple.not_isZero _)
  refine ⟨r, rfl, ⟨adj⟩, ?_⟩
  let f : X.obj ⟶ Y.obj := TwoHalfBraiding.Hom.hom r.point
  let f' : Y.obj ⟶ X.obj := TwoHalfBraiding.Hom.hom r.back
  have hf (η : f ⟶ f) : ∃ c : k, η = c • 𝟙 f :=
    exists_eq_smul_id_of_simple (hC.isFiniteSemisimpleTwoCategory.isFiniteSemisimple _ _) η
  let adj' : f ⊣ f' := adjunctionVal adj
  let e' : TwoHalfBraiding.Hom.hom ψ ≫ f ≅ f := isoVal e
  obtain ⟨N, S, b, hS, ⟨hb⟩, ⟨i⟩⟩ := (hC.isFiniteSemisimpleTwoCategory.isFiniteSemisimple X.obj
    X.obj).1.isSemisimpleObject (f ≫ f')
  have hj (j : Fin N) : ∃ (g : X ⟶ X) (v : g ⟶ r.point ≫ r.back)
      (q : f ≫ f' ⟶ TwoHalfBraiding.Hom.hom g), (g = 𝟙 _ ∨ g = ψ) ∧
        q ≫ v.1 = i.inv ≫ (b.π j ≫ b.ι j) ≫ i.hom := by
    obtain ⟨⟨q⟩⟩ | ⟨⟨q⟩⟩ := hψ (S j) (hS j)
    · obtain ⟨c, hc⟩ := exists_eq_smul_homEquiv₂ adj' hf (λ_ f) (q.inv ≫ b.ι j ≫ i.hom)
      refine ⟨𝟙 _, adj.homEquiv₂ (λ_ _).hom, c • (i.inv ≫ b.π j ≫ q.hom), .inl rfl, ?_⟩
      change (c • (i.inv ≫ b.π j ≫ q.hom)) ≫ adj'.homEquiv₂ (λ_ f).hom = _
      rw [Linear.smul_comp, ← Linear.comp_smul, ← hc]
      simp
    · obtain ⟨c, hc⟩ := exists_eq_smul_homEquiv₂ adj' hf e' (q.inv ≫ b.ι j ≫ i.hom)
      refine ⟨_, adj.homEquiv₂ e.hom, c • (i.inv ≫ b.π j ≫ q.hom), .inr rfl, ?_⟩
      change (c • (i.inv ≫ b.π j ≫ q.hom)) ≫ adj'.homEquiv₂ e'.hom = _
      rw [Linear.smul_comp, ← Linear.comp_smul, ← hc]
      simp
  choose g v q hg hq using hj
  have hi : ∑ j, i.inv ≫ (b.π j ≫ b.ι j) ≫ i.hom = 𝟙 (f ≫ f') := by
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, IsBilimit.total hb]
    simp
  exact ⟨N, g, v, q, hg, (Finset.sum_congr rfl fun j _ => hq j).trans hi⟩

/-- **Central trivialisations pass along what absorbs a 1-morphism** `ψ`, if they commute with
`ψ`. -/
theorem exists_isCentralTrivialisation_of_absorbs (hC : IsFusionTwoCategory k C)
    {X Y : HalfBraided C} (hY : Simple (𝟙 Y.obj)) {ψ : X ⟶ X} (hψ : ∀ S : X.obj ⟶ X.obj,
      Simple S → Nonempty (S ≅ 𝟙 _) ∨ Nonempty (S ≅ TwoHalfBraiding.Hom.hom ψ)) (σ : X ⟶ Y)
    (hσ : Simple (TwoHalfBraiding.Hom.hom σ)) (e : ψ ≫ σ ≅ σ) {W : HalfBraided C}
    {t : W.braiding.app X.obj ≫ X.braiding.app W.obj ≅ 𝟙 _} (ht : IsCentralTrivialisation t)
    (hs : SquareComm (squareAfter W ψ) (idNat _) t.hom t.hom) :
    ∃ t' : W.braiding.app Y.obj ≫ Y.braiding.app W.obj ≅ 𝟙 _, IsCentralTrivialisation t' ∧
      SquareComm (squareAfter W σ) (idNat _) t.hom t'.hom := by
  obtain ⟨r, rfl, -, N, g, v, q, hg, hq⟩ := exists_cover_of_absorbs hC hY hψ σ hσ e
  refine (centreLaws_of_isFusionTwoCategory hC).exists_isCentralTrivialisation_of_point r ht
    (squareComm_squareAfter_of_cover (s := Finset.univ) hC.isLinear v q hq fun j => ?_)
  obtain hj | hj := hg j <;> rw [hj]
  · exact Pseudofunctor.StrongTrans.commutes_id (θ := braidingBack W ≫ braidingAt _ W.obj)
      (θ' := 𝟙 _) (a := X) t.hom
  · exact hs

/-- **Central trivialisations pass back along what absorbs a 1-morphism** `ψ`, if they commute with
`ψ`. -/
theorem exists_isCentralTrivialisation_of_absorbed (hC : IsFusionTwoCategory k C)
    {X Y : HalfBraided C} (hX : Simple (𝟙 X.obj)) (hY : Simple (𝟙 Y.obj)) {ψ : Y ⟶ Y}
    (hψ' : Bicategory.IsEquivalence ψ) (hψ : ∀ S : Y.obj ⟶ Y.obj,
      Simple S → Nonempty (S ≅ 𝟙 _) ∨ Nonempty (S ≅ TwoHalfBraiding.Hom.hom ψ)) (σ : X ⟶ Y)
    (hσ : Simple (TwoHalfBraiding.Hom.hom σ)) (e : σ ≫ ψ ≅ σ) {W : HalfBraided C}
    {t : W.braiding.app Y.obj ≫ Y.braiding.app W.obj ≅ 𝟙 _} (ht : IsCentralTrivialisation t)
    (hs : SquareComm (squareAfter W ψ) (idNat _) t.hom t.hom) :
    ∃ t' : W.braiding.app X.obj ≫ X.braiding.app W.obj ≅ 𝟙 _, IsCentralTrivialisation t' ∧
      SquareComm (squareAfter W σ) (idNat _) t'.hom t.hom := by
  have := hC.isLinear.toLocallyLinear
  obtain ⟨r, rfl, ⟨adj⟩⟩ := exists_pointRetraction_centre hC hY σ (Simple.not_isZero _)
  obtain ⟨φ, ⟨η⟩, ⟨ε⟩⟩ := hψ'
  let E := Bicategory.Equivalence.mkOfAdjointifyCounit η ε
  let adjψ : ψ ⊣ φ := ⟨E.unit.hom, E.counit.hom, E.left_triangle_hom, E.right_triangle_hom⟩
  let e' : φ ≫ r.back ≅ r.back := conjugateIsoEquiv (adj.comp adjψ) adj e.symm
  have hφ (S : Y.obj ⟶ Y.obj) (hS : Simple S) :
      Nonempty (S ≅ 𝟙 _) ∨ Nonempty (S ≅ TwoHalfBraiding.Hom.hom φ) := by
    obtain h | ⟨⟨i⟩⟩ := hψ S hS
    · exact .inl h
    obtain ⟨⟨j⟩⟩ | ⟨⟨j⟩⟩ := hψ (TwoHalfBraiding.Hom.hom φ)
      (simple_of_isEquivalence ⟨_, ⟨isoVal ε.symm⟩, ⟨isoVal η.symm⟩⟩)
    · exact .inl ⟨i ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso _ j.symm ≪≫ isoVal η.symm⟩
    · exact .inr ⟨i ≪≫ j.symm⟩
  have hb : Simple (TwoHalfBraiding.Hom.hom r.back) :=
    simple_of_adjoint hC.isFiniteSemisimpleTwoCategory (adjunctionVal adj)
  have hs' : SquareComm (squareAfter W φ) (idNat _) t.hom t.hom :=
    Pseudofunctor.StrongTrans.commutes_of_adjunction
      (θ := braidingBack W ≫ braidingAt _ W.obj) (θ' := 𝟙 _) adjψ hs
  obtain ⟨t', ht', h⟩ := exists_isCentralTrivialisation_of_absorbs hC hX hφ r.back hb e' ht hs'
  exact ⟨t', ht', Pseudofunctor.StrongTrans.commutes_of_adjunction'
      (θ := braidingBack W ≫ braidingAt _ W.obj) (θ' := 𝟙 _) adj (A := t') (B := t) h⟩

omit [∀ a b : M, Preadditive (a ⟶ b)] in
/-- Trivialisations that belong to one another along a 1-morphism do so along its right adjoint. -/
theorem squareComm_squareAfter_of_adjunction {X Y W : HalfBraided C} {σ : X ⟶ Y} {τ : Y ⟶ X}
    (adj : σ ⊣ τ) {t : W.braiding.app X.obj ≫ X.braiding.app W.obj ≅ 𝟙 _}
    {t' : W.braiding.app Y.obj ≫ Y.braiding.app W.obj ≅ 𝟙 _}
    (h : SquareComm (squareAfter W σ) (idNat _) t.hom t'.hom) :
    SquareComm (squareAfter W τ) (idNat _) t'.hom t.hom :=
  Pseudofunctor.StrongTrans.commutes_of_adjunction (θ := braidingBack W ≫ braidingAt _ W.obj)
    (θ' := 𝟙 _) adj h

/-- **Trivialisations that belong to one another** along a 1-morphism between simple objects
**commute with the same 1-morphisms**. -/
theorem squareComm_doubleSquare_iff (hC : IsFusionTwoCategory k C) {X Y W W' : HalfBraided C}
    (hX : Simple (𝟙 X.obj)) (hY : Simple (𝟙 Y.obj)) (σ : X ⟶ Y)
    (hσ : ¬ IsZero (TwoHalfBraiding.Hom.hom σ)) (f : W ⟶ W')
    {t : W.braiding.app X.obj ≫ X.braiding.app W.obj ≅ 𝟙 _}
    {u : W'.braiding.app X.obj ≫ X.braiding.app W'.obj ≅ 𝟙 _}
    {t' : W.braiding.app Y.obj ≫ Y.braiding.app W.obj ≅ 𝟙 _}
    {u' : W'.braiding.app Y.obj ≫ Y.braiding.app W'.obj ≅ 𝟙 _}
    (ht : SquareComm (squareAfter W σ) (idNat _) t.hom t'.hom)
    (hu : SquareComm (squareAfter W' σ) (idNat _) u.hom u'.hom) :
    SquareComm (doubleSquare f X) (idNat _) t.hom u.hom ↔
      SquareComm (doubleSquare f Y) (idNat _) t'.hom u'.hom := by
  obtain ⟨r, rfl, ⟨adj⟩⟩ := exists_pointRetraction_centre hC hY σ hσ
  refine ⟨squareComm_doubleSquare_of_point r f ht hu, ?_⟩
  have := hC.isLinear.toLocallyLinear
  obtain ⟨r', hr, -⟩ := exists_pointRetraction_centre hC hX r.back
    (not_isZero_of_adjoint hC.isFiniteSemisimpleTwoCategory (adjunctionVal adj) hσ)
  have ht' := squareComm_squareAfter_of_adjunction adj ht
  have hu' := squareComm_squareAfter_of_adjunction adj hu
  rw [← hr] at ht' hu'
  exact squareComm_doubleSquare_of_point r' f ht' hu'

end FurtherProofs.EmergentFermions
