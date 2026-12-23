import Canon.CategoryTheory.Bicategory.Monoidal.Fusion.TwoCategory
import Canon.Lemmas.Bicategory.Presemisimple.DirectSum
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
import Canon.Lemmas.CategoryTheory.Bicategory.HomModule.Carrier
import Canon.Lemmas.HigherFusion.FusionTwo.Components
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.ConeSquares
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.CentralPair
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Commuting
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.TransferredSquares
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.TransposedSquares
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.UnitCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.UnitConstraint
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.UnitorInterchange

/-!
# Points that commute with a nondegenerate class

Let `N` be a fusion subcategory with trivial Müger centre of the endomorphisms of the unit of a
fusion 2-category, and `c` an object with a half-braiding. For a point `q` of `c` with right adjoint
`m`, the half-braiding of `c` makes `q ≫ m` an object half-braided with `N`, which is not orthogonal
to the unit. Since `N` is nondegenerate, some `a ⊗ b` with `a` and `b` in `N`, passed by the inverse
braiding and by the braiding, maps to `q ≫ m` by a nonzero morphism compatible with `N`. Its
transpose compares the two ways in which multiples of `q` pass the unit, and on a simple summand it
is an isomorphism.

## Main results

* `FurtherProofs.EmergentFermions.exists_commuting_retract`: every point of `c` has, after an
  endomorphism in `N`, a nonzero summand that commutes with `N`.
-/

universe w₀ w v u

open CategoryTheory Bicategory Limits TensorCat HigherFusion FarTopology.Fusion
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {B : Type u} [Bicategory.{w, v} B] {x i : B}

/-- Two endomorphisms passed through `l = u ≫ r`, with a 2-morphism to a third one. -/
theorem squareComm_passPair {A₁ u B₁ : x ⟶ x} {r t : x ⟶ i} {a b A : i ⟶ i} {P Q : x ⟶ x}
    {p : i ⟶ i} {nA : P ≫ A₁ ≅ A₁ ≫ P} {nu : P ≫ u ≅ u ≫ Q} {nB : Q ≫ B₁ ≅ B₁ ≫ Q}
    {nr : Q ≫ r ≅ r ≫ p} {na : p ≫ a ≅ a ≫ p} {nb : p ≫ b ≅ b ≫ p} {σ : p ≫ A ≅ A ≫ p}
    {nt : P ≫ t ≅ t ≫ p} {ρ : A₁ ≫ u ≫ r ⟶ (u ≫ r) ≫ a} {s : B₁ ≫ r ⟶ r ≫ b} {κ : a ≫ b ⟶ A}
    {e : (u ≫ r) ≫ A ⟶ t}
    (hρ : SquareComm (pasteNat nA (pasteNat nu nr)) (pasteNat (pasteNat nu nr) na) ρ ρ)
    (hs : SquareComm (pasteNat nB nr) (pasteNat nr nb) s s)
    (hκ : SquareComm (pasteNat na nb) σ κ κ)
    (he : SquareComm (pasteNat (pasteNat nu nr) σ) nt e e) :
    SquareComm (pasteNat (pasteNat (pasteNat nA nu) nB) nr) nt
      ((α_ (A₁ ≫ u) B₁ r).hom ≫ (A₁ ≫ u) ◁ s ≫ (α_ (A₁ ≫ u) r b).inv ≫ (α_ A₁ u r).hom ▷ b ≫
        ρ ▷ b ≫ (α_ (u ≫ r) a b).hom ≫ (u ≫ r) ◁ κ ≫ e)
      ((α_ (A₁ ≫ u) B₁ r).hom ≫ (A₁ ≫ u) ◁ s ≫ (α_ (A₁ ≫ u) r b).inv ≫ (α_ A₁ u r).hom ▷ b ≫
        ρ ▷ b ≫ (α_ (u ≫ r) a b).hom ≫ (u ≫ r) ◁ κ ≫ e) :=
  (SquareComm.associator_hom _ _ _).comp <| (hs.whiskerLeft _).comp <|
    (SquareComm.associator_inv _ _ _).comp <|
    ((SquareComm.associator_hom _ _ _).whiskerRight nb).comp <| (hρ.whiskerRight nb).comp <|
    (SquareComm.associator_hom _ _ _).comp <| (hκ.whiskerLeft _).comp he

section Nonzero

variable {k : Type w₀} [Field k] [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
  [LocallyLinear k B] {y z : B}

/-- A morphism is zero when it is so between isomorphisms. -/
theorem eq_zero_of_iso_comp {C : Type*} [Category C] [HasZeroMorphisms C] {W X Y Z : C} (s : W ≅ X)
    (t : Y ≅ Z) {φ : X ⟶ Y} (h : s.hom ≫ φ ≫ t.hom = 0) : φ = 0 := by
  simpa using congrArg (fun m => s.inv ≫ m ≫ t.inv) h

include k in
/-- The 2-morphism between two passed endomorphisms is nonzero when the given one is. -/
theorem passPair_ne_zero {A₁ u B₁ : x ⟶ x} {r t : x ⟶ i} {a b A : i ⟶ i}
    {ρ : A₁ ≫ u ≫ r ⟶ (u ≫ r) ≫ a} {s : B₁ ≫ r ⟶ r ≫ b} {κ : a ≫ b ⟶ A} {e : (u ≫ r) ≫ A ⟶ t}
    [IsIso ρ] [IsIso s] [IsIso e] (hl : IsEquivalence (u ≫ r)) (hκ : κ ≠ 0) :
    (α_ (A₁ ≫ u) B₁ r).hom ≫ (A₁ ≫ u) ◁ s ≫ (α_ (A₁ ≫ u) r b).inv ≫ (α_ A₁ u r).hom ▷ b ≫
        ρ ▷ b ≫ (α_ (u ≫ r) a b).hom ≫ (u ≫ r) ◁ κ ≫ e ≠ 0 := by
  obtain ⟨r', ⟨η⟩, ⟨ε⟩⟩ := hl
  have h : (u ≫ r) ◁ κ ≠ 0 := fun h0 => hκ <|
    (precompEquivalenceOfIso η ε i).functor.map_injective
      (h0.trans (LocallyLinear.whiskerLeft_zero k (u ≫ r) (a ≫ b) A).symm)
  simpa only [ne_eq, Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero]

include k in
/-- Transposition along two adjunctions keeps a 2-morphism nonzero. -/
theorem transpose_ne_zero {A A' u B₁ : x ⟶ x} {q : x ⟶ z} {m : z ⟶ x} (a₁ : q ⊣ m) (a₂ : A' ⊣ A)
    {f : x ⟶ y} {g : y ⟶ z} {κ : (A ≫ u) ≫ B₁ ⟶ (f ≫ g) ≫ m} (hκ : κ ≠ 0) :
    a₂.homEquiv₁.symm ((α_ A u (B₁ ≫ q)).inv ≫ (α_ (A ≫ u) B₁ q).inv ≫ a₁.homEquiv₂.symm κ) ≠
      0 := fun h => hκ <| by
  rw [Equiv.symm_apply_eq, Adjunction.homEquiv₁_apply, LocallyLinear.whiskerLeft_zero k,
    zero_comp, Iso.inv_comp_eq, Iso.inv_comp_eq, comp_zero, comp_zero, Equiv.symm_apply_eq,
    Adjunction.homEquiv₂_apply, LocallyLinear.zero_whiskerRight k, comp_zero, comp_zero,
    comp_zero] at h
  exact h

end Nonzero

end Plain

section Pair

open MonoidalCategory

/-- **An object half-braided with a nondegenerate fusion subcategory**, met by a product of two
objects, the first half-braided by the inverse braiding and the second by the
braiding. -/
theorem exists_central_pair_reverse {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {P : Type u}
    [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P] [BraidedCategory P]
    [IsFusion k P] (N : ObjectProperty P) [IsFusionSubcategory k N]
    (hN : HasTrivialMugerCenter N.FullSubcategory) {A : P} (σ : ∀ n : P, N n → (n ⊗ A ≅ A ⊗ n))
    (σ_naturality : ∀ {n n' : P} (hn : N n) (hn' : N n') (f : n ⟶ n'),
      f ▷ A ≫ (σ n' hn').hom = (σ n hn).hom ≫ A ◁ f)
    (σ_tensor : ∀ {n n' : P} (hn : N n) (hn' : N n') (h : N (n ⊗ n')),
      (σ (n ⊗ n') h).hom = (α_ n n' A).hom ≫ n ◁ (σ n' hn').hom ≫ (α_ n A n').inv ≫
        (σ n hn).hom ▷ n' ≫ (α_ A n n').hom)
    {η : 𝟙_ P ⟶ A} (hη : η ≠ 0) :
    ∃ (a b : P) (κ : a ⊗ b ⟶ A), N a ∧ N b ∧ κ ≠ 0 ∧
      ∀ (n : P) (hn : N n), n ◁ κ ≫ (σ n hn).hom =
        (α_ n a b).inv ≫ (β_ a n).inv ▷ b ≫ (α_ a n b).hom ≫ a ◁ (β_ n b).hom ≫
          (α_ a b n).inv ≫ κ ▷ n := by
  have hN' : @HasTrivialMugerCenter N.FullSubcategory _ _
      (@ObjectProperty.fullBraidedSubcategory P _ _ N _ (reverseBraiding P)) _ := fun X hX =>
    hN X fun Y hY => by
      have h : (β_ Y.obj X.obj).inv ≫ (β_ X.obj Y.obj).inv = 𝟙 _ := congrArg (·.hom) (hX Y hY)
      rw [Iso.inv_comp_eq, Category.comp_id] at h
      exact ObjectProperty.hom_ext _ ((congrArg (_ ≫ ·) h.symm).trans (Iso.hom_inv_id _))
  obtain ⟨a, b, κ, ζ, ha, hb, hζ, hκ⟩ := @exists_central_pair k _ _ _ P _ _ _ _ (reverseBraiding P)
    _ N _ hN' A σ σ_naturality σ_tensor η hη
  exact ⟨a, b, κ, ha, hb, fun h => hζ (by rw [h, comp_zero]), hκ⟩

end Pair

/-- A nonzero morphism between values of two full and faithful functors that agree up to
isomorphism on objects is an isomorphism on a simple summand of its source. -/
theorem exists_summand_isIso {k : Type w₀} [Field k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] (hC : Linear.IsFiniteSemisimple k C) {D : Type*} [Category D]
    [HasZeroMorphisms D] {F G : C ⥤ D} [F.Full] [F.Faithful] [G.Full] [G.Faithful]
    (h : ∀ x, Nonempty (G.obj x ≅ F.obj x)) {x y : C} {K : F.obj x ⟶ G.obj y} (hK : K ≠ 0) :
    ∃ (s : C) (i : Retract s x) (r : y ⟶ s), Simple s ∧ IsIso (F.map i.i ≫ K ≫ G.map r) := by
  have := hC.1
  obtain ⟨γ⟩ := h y
  obtain ⟨φ, hφ⟩ := F.map_surjective (K ≫ γ.hom)
  have hφ₀ : φ ≠ 0 := fun h0 => hK <| by
    rw [h0, F.map_zero] at hφ
    simpa using congrArg (· ≫ γ.inv) hφ.symm
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject x
  obtain ⟨j, hj⟩ : ∃ j, b.ι j ≫ e.hom ≫ φ ≠ 0 := by
    by_contra! h0
    have := SemisimpleAbelian.eq_zero_of_forall_ι_comp b.ι b.π (IsBilimit.total hb) _ h0
    exact hφ₀ (by rwa [← cancel_epi e.hom, comp_zero])
  have := hS j
  obtain ⟨δ⟩ := h (S j)
  obtain ⟨χ, hχ⟩ := G.map_surjective (δ.hom ≫ F.map (b.ι j ≫ e.hom) ≫ K)
  have hχ₀ : χ ≠ 0 := fun h0 => hj <| F.map_injective <| by
    rw [h0, G.map_zero, ← cancel_epi δ.inv, comp_zero, Iso.inv_hom_id_assoc] at hχ
    rw [← Category.assoc, F.map_comp, hφ, ← reassoc_of% hχ, zero_comp, F.map_zero]
  obtain ⟨n', S', b', hS', ⟨hb'⟩, ⟨e'⟩⟩ := IsPresemisimple.isSemisimpleObject y
  obtain ⟨l, hl⟩ : ∃ l, (χ ≫ e'.inv) ≫ b'.π l ≠ 0 := by
    by_contra! h0
    have := SemisimpleAbelian.eq_zero_of_forall_comp_π b'.ι b'.π (IsBilimit.total hb') _ h0
    exact hχ₀ (by rwa [← cancel_mono e'.inv, zero_comp])
  have := hS' l
  have := hC.isIso_of_ne_zero hl
  let r := e'.inv ≫ b'.π l ≫ inv ((χ ≫ e'.inv) ≫ b'.π l)
  have hr : χ ≫ r = 𝟙 _ := by
    simp only [r, ← Category.assoc, IsIso.hom_inv_id]
  have hδ : F.map (b.ι j ≫ e.hom) ≫ K ≫ G.map r = δ.inv := by
    rw [← cancel_epi δ.hom, ← reassoc_of% hχ, ← G.map_comp, Iso.hom_inv_id, hr, G.map_id]
  exact ⟨S j, ⟨b.ι j ≫ e.hom, e.inv ≫ b.π j, by simp⟩, r, hS j, by rw [hδ]; infer_instance⟩

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M} {c : M}

/-- The half-braiding of a half-braided object makes the endomorphisms of the unit that factor
through it half-braided. -/
theorem exists_loopSquares (θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅
      MC.tensorUnit.rApp MC.tensorUnit.unit)
    (u : TwoHalfBraiding MC MC.tensorUnit.unit) (h : TwoHalfBraiding MC c)
    (q : MC.tensorUnit.unit ⟶ c) (m : c ⟶ MC.tensorUnit.unit) :
    ∃ σ : ∀ p : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit, p ≫ q ≫ m ≅ (q ≫ m) ≫ p,
      (∀ {p p' : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit} (φ : p ⟶ p'),
        φ ▷ (q ≫ m) ≫ (σ p').hom = (σ p).hom ≫ (q ≫ m) ◁ φ) ∧
      (∀ p p', (σ (p ≫ p')).hom = EndSquare.vcomp (σ p).hom (σ p').hom) ∧
      ∃ e : (u.app MC.tensorUnit.unit ≫ MC.tensorUnit.rApp MC.tensorUnit.unit) ≫ q ≫ m ≅
          ((MC.tensorHom q (𝟙 _) ≫ h.app MC.tensorUnit.unit) ≫ MC.tensorHom (𝟙 _) m) ≫
            MC.tensorUnit.rApp MC.tensorUnit.unit,
        ∀ p, SquareComm
          (pasteNat (pasteNat (u.squares p) (UnitBraiding.rightSquare MC.tensorUnit p)) (σ p))
          (pasteNat (pasteNat (pasteNat (MC.tensorInterchange q p).symm (h.squares p))
            (MC.tensorInterchange p m)) (UnitBraiding.rightSquare MC.tensorUnit p))
          e.hom e.hom := by
  let U := MC.tensorUnit
  let I := U.unit
  let L : tensorLeftBy MC.toTensorAssociator I ⟶ Pseudofunctor.id M := u.braid ≫ U.rightUnitor.hom
  let T : tensorLeftBy MC.toTensorAssociator I ⟶ Pseudofunctor.id M :=
    ((Pseudofunctor.StrongTrans.postWhisker (sectRMap q) MC.tensor ≫ h.braid) ≫
      Pseudofunctor.StrongTrans.postWhisker (sectLMap m) MC.tensor) ≫ U.rightUnitor.hom
  obtain ⟨δu⟩ := nonempty_app_lApp_iso u
  obtain ⟨δh⟩ := nonempty_app_lApp_iso h
  obtain ⟨E, hE⟩ := u.isEquivalence I
  have hL : IsEquivalence (L.app I) :=
    (show IsEquivalence (u.braid.app I) from hE ▸ ⟨E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩).comp
      (HigherFusion.isEquivalence_app U.rightUnitor I).1
  let δ : u.app I ≫ U.rApp I ≅ U.rApp I := whiskerLeftIso _ θ.symm ≪≫ δu
  let ε : MC.tensorHom (𝟙 I) m ≫ U.rApp I ≅ U.lApp c ≫ m := whiskerLeftIso _ θ.symm ≪≫ U.lNat m
  let e : L.app I ≫ q ≫ m ≅ T.app I :=
    whiskerRightIso δ (q ≫ m) ≪≫ (α_ (U.rApp I) q m).symm ≪≫ whiskerRightIso (U.rNat q).symm m ≪≫
      whiskerRightIso (whiskerLeftIso (MC.tensorHom q (𝟙 I)) δh.symm ≪≫ (α_ _ _ _).symm) m ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso (MC.tensorHom q (𝟙 I) ≫ h.app I) ε.symm ≪≫ (α_ _ _ _).symm
  obtain ⟨σ, h₁, h₂, h₃⟩ := exists_squares_of_trans L T hL e
  refine ⟨σ, h₁, h₂, e, fun p => ?_⟩
  rw [tensorInterchange_symm_eq, tensorInterchange_eq]
  exact h₃ p

variable {k : Type w₀} [Field k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]

/-- A nonzero 2-morphism between the two ways in which multiples of a point pass the unit, from
a product of two endomorphisms of the unit that maps to the point followed by its adjoint. -/
theorem exists_passingMorphism (hM : MC.IsLinear k)
    (θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅ MC.tensorUnit.rApp MC.tensorUnit.unit)
    {N : ObjectProperty (EndMonoidal MC.tensorUnit.unit)}
    (u : TwoHalfBraiding MC MC.tensorUnit.unit) (h : TwoHalfBraiding MC c)
    {q : MC.tensorUnit.unit ⟶ c} {m : c ⟶ MC.tensorUnit.unit} (adj : q ⊣ m)
    {σ : ∀ p : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit, p ≫ q ≫ m ≅ (q ≫ m) ≫ p}
    {e : (u.app MC.tensorUnit.unit ≫ MC.tensorUnit.rApp MC.tensorUnit.unit) ≫ q ≫ m ≅
      ((MC.tensorHom q (𝟙 _) ≫ h.app MC.tensorUnit.unit) ≫ MC.tensorHom (𝟙 _) m) ≫
        MC.tensorUnit.rApp MC.tensorUnit.unit}
    (he : ∀ p, SquareComm
      (pasteNat (pasteNat (u.squares p) (UnitBraiding.rightSquare MC.tensorUnit p)) (σ p))
      (pasteNat (pasteNat (pasteNat (MC.tensorInterchange q p).symm (h.squares p))
        (MC.tensorInterchange p m)) (UnitBraiding.rightSquare MC.tensorUnit p)) e.hom e.hom)
    {a a' b : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit} (adj' : a' ⊣ a) {κ : a ≫ b ⟶ q ≫ m}
    (hκ₀ : κ ≠ 0) (hκ : ∀ p, N p → SquareComm (pasteNat (MC.tensorUnit.endSwap θ a p).symm
      (MC.tensorUnit.endSwap θ p b)) (σ p) κ κ) :
    ∃ K : u.app MC.tensorUnit.unit ≫ MC.tensorHom (𝟙 _) (b ≫ q) ⟶
        MC.tensorHom (a' ≫ q) (𝟙 _) ≫ h.app MC.tensorUnit.unit,
      K ≠ 0 ∧ ∀ p, N p →
        SquareComm (pasteNat (u.squares p) (MC.tensorInterchange p (b ≫ q)))
          (pasteNat (MC.tensorInterchange (a' ≫ q) p).symm (h.squares p)) K K := by
  let _ := hM.toLocallyLinear
  let U := MC.tensorUnit
  let I := U.unit
  obtain ⟨δ⟩ := nonempty_app_lApp_iso u
  let A : MC.tensorObj I I ⟶ MC.tensorObj I I := MC.tensorHom a (𝟙 I)
  let B : MC.tensorObj I I ⟶ MC.tensorObj I I := MC.tensorHom (𝟙 I) b
  let l := u.app I ≫ U.rApp I
  let δ' : l ≅ U.rApp I := whiskerLeftIso _ θ.symm ≪≫ δ
  let ρ : A ≫ l ⟶ l ≫ a := A ◁ δ'.hom ≫ (UnitBraiding.rightSquare U a).hom ≫ δ'.inv ▷ a
  let s : B ≫ U.rApp I ≅ U.rApp I ≫ b := UnitBraiding.leftSquare U θ b
  let κ₀ : ((A ≫ u.app I) ≫ B) ≫ U.rApp I ⟶
      ((MC.tensorHom q (𝟙 _) ≫ h.app I) ≫ MC.tensorHom (𝟙 _) m) ≫ U.rApp I :=
    (α_ (A ≫ u.app I) B (U.rApp I)).hom ≫
      (A ≫ u.app I) ◁ s.hom ≫
        (α_ (A ≫ u.app I) (U.rApp I) b).inv ≫ (α_ A (u.app I) (U.rApp I)).hom ▷ b ≫ ρ ▷ b ≫
          (α_ l a b).hom ≫ l ◁ κ ≫ e.hom
  have hκ₀' (p : I ⟶ I) (hp : N p) : SquareComm
      (pasteNat (pasteNat (pasteNat (MC.tensorInterchange a p).symm (u.squares p))
        (MC.tensorInterchange p b)) (UnitBraiding.rightSquare U p))
      (pasteNat (pasteNat (pasteNat (MC.tensorInterchange q p).symm (h.squares p))
        (MC.tensorInterchange p m)) (UnitBraiding.rightSquare U p)) κ₀ κ₀ :=
    squareComm_passPair (squareComm_rightSquare_of_iso U θ δ' _) (squareComm_leftSquare U θ p)
      (hκ p hp) (he p)
  -- the right unitor is an equivalence, so it can be cancelled
  let E := (postcompEquivalenceOfIso (U.rUnitIso I).symm (U.rCounitIso I)
    (MC.tensorObj I I)).functor
  obtain ⟨κ₁, hκ₁⟩ := E.map_surjective κ₀
  have hκ₁' (p : I ⟶ I) (hp : N p) : SquareComm
      (pasteNat (pasteNat (MC.tensorInterchange a p).symm (u.squares p))
        (MC.tensorInterchange p b))
      (pasteNat (pasteNat (MC.tensorInterchange q p).symm (h.squares p))
        (MC.tensorInterchange p m)) κ₁ κ₁ :=
    E.map_injective <| Reduction.squareComm_of_whiskerRight (UnitBraiding.rightSquare U p) <| by
      have := hκ₀' p hp
      rwa [← hκ₁] at this
  let a₁ := (tensorLeftBy MC.toTensorAssociator I).mapAdjunction adj
  let a₂ := (tensorRightBy MC.toTensorAssociator I).mapAdjunction adj'
  let κ₂ := a₁.homEquiv₂.symm κ₁
  let κ₃ := a₂.homEquiv₁.symm ((α_ A (u.app I) (B ≫ MC.tensorHom (𝟙 I) q)).inv ≫
    (α_ (A ≫ u.app I) B (MC.tensorHom (𝟙 I) q)).inv ≫ κ₂)
  let K : u.app I ≫ MC.tensorHom (𝟙 _) (b ≫ q) ⟶ MC.tensorHom (a' ≫ q) (𝟙 _) ≫ h.app I :=
    u.app I ◁ (leftComp I b q).hom ≫ κ₃ ≫ (α_ _ _ _).inv ≫ (rightComp a' q I).inv ▷ h.app I
  have hl' : IsEquivalence l :=
    .of_iso δ'.symm ⟨_, ⟨(U.rUnitIso I).symm⟩, ⟨U.rCounitIso I⟩⟩
  have : IsIso ρ := (whiskerLeftIso A δ' ≪≫ UnitBraiding.rightSquare U a ≪≫
    whiskerRightIso δ'.symm a : A ≫ l ≅ l ≫ a).isIso_hom
  have hκ₁₀ : κ₁ ≠ 0 := fun h0 => passPair_ne_zero (k := k) (ρ := ρ)
    (s := s.hom) (e := e.hom) hl' hκ₀ <|
      hκ₁.symm.trans <| (congrArg E.map h0).trans <| LocallyLinear.zero_whiskerRight k _ _ _
  refine ⟨K, fun hK => transpose_ne_zero (k := k) a₁ a₂ hκ₁₀ ?_, fun p hp => ?_⟩
  · exact eq_zero_of_iso_comp (whiskerLeftIso (u.app I) (leftComp I b q))
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (rightComp a' q I).symm (h.app I)) hK
  · have h₃ := squareComm_homEquiv₁_symm a₂ (squareComm_unit_tensorRightBy p adj') <|
      (SquareComm.associator_inv _ _ _).comp <| (SquareComm.associator_inv _ _ _).comp <|
        squareComm_homEquiv₂_symm a₁ (squareComm_counit_tensorLeftBy p adj) (hκ₁' p hp)
    exact (((leftComp_inv_interchange p b q).inv (leftComp I b q).symm
      (leftComp I b q).symm).whiskerLeft (u.squares p)).comp <| h₃.comp <|
        (SquareComm.associator_inv _ _ _).comp <|
          ((rightComp_interchange p a' q).inv _ _).whiskerRight _

/-- A nonzero 2-morphism between the two ways in which multiples of a point pass the unit is an
isomorphism on a summand, which commutes with `N`. -/
theorem exists_retract_of_passingMorphism (hC : IsFusionTwoCategory k MC)
    {N : ObjectProperty (EndMonoidal MC.tensorUnit.unit)}
    (u : TwoHalfBraiding MC MC.tensorUnit.unit) (h : TwoHalfBraiding MC c)
    {x y : MC.tensorUnit.unit ⟶ c} {K : u.app MC.tensorUnit.unit ≫ MC.tensorHom (𝟙 _) x ⟶
      MC.tensorHom y (𝟙 _) ≫ h.app MC.tensorUnit.unit} (hK : K ≠ 0)
    (hK' : ∀ p, N p → SquareComm (pasteNat (u.squares p) (MC.tensorInterchange p x))
      (pasteNat (MC.tensorInterchange y p).symm (h.squares p)) K K) :
    ∃ q₀ : MC.tensorUnit.unit ⟶ c, ¬ IsZero q₀ ∧ Nonempty (Retract q₀ x) ∧
      CommutesWith N u.squares h.squares q₀ := by
  let _ := hC.isLinear.toLocallyLinear
  have hS := hC.isFiniteSemisimpleTwoCategory
  let U := MC.tensorUnit
  let I := U.unit
  let F := (tensorLeftBy MC.toTensorAssociator I).mapFunctor I c ⋙
    precomp (MC.tensorObj I c) (u.app I)
  let G := (tensorRightBy MC.toTensorAssociator I).mapFunctor I c ⋙
    postcomp (MC.tensorObj I I) (h.app I)
  obtain ⟨e₁, he₁⟩ := u.isEquivalence I
  obtain ⟨e₂, he₂⟩ := h.isEquivalence I
  have hid (b c : M) : ((Pseudofunctor.id M).mapFunctor b c).IsEquivalence :=
    inferInstanceAs (𝟭 (b ⟶ c)).IsEquivalence
  have hF : F.IsEquivalence := by
    have h₁ : (precomp (MC.tensorObj I c) (u.app I)).IsEquivalence := by
      show (precomp _ (u.braid.app I)).IsEquivalence
      rw [← he₁]
      exact (e₁.precompEquivalence _).isEquivalence_functor
    exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _
      (FurtherTheory.isEquivalence_mapFunctor_of_equivalence U.leftUnitor I c) h₁
  have hG : G.IsEquivalence := by
    have h₁ : (postcomp (MC.tensorObj I I) (h.app I)).IsEquivalence := by
      show (postcomp _ (h.braid.app I)).IsEquivalence
      rw [← he₂]
      exact (e₂.postcompEquivalence _).isEquivalence_functor
    exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _
      (FurtherTheory.isEquivalence_mapFunctor_of_equivalence U.rightUnitor I c) h₁
  have hγ (x : I ⟶ c) : Nonempty (G.obj x ≅ F.obj x) := by
    obtain ⟨δu⟩ := nonempty_app_lApp_iso u
    obtain ⟨δh⟩ := nonempty_app_lApp_iso h
    obtain ⟨_, ⟨η⟩, ⟨ε⟩⟩ := (HigherFusion.isEquivalence_app U.leftUnitor c).1
    exact ⟨(whiskerRightIsoEquiv η ε _ _).symm <|
      α_ (MC.tensorHom x (𝟙 I)) (h.app I) (U.lApp c) ≪≫ whiskerLeftIso _ δh ≪≫ U.rNat x ≪≫
        whiskerRightIso δu.symm x ≪≫ α_ (u.app I) (U.lApp I) x ≪≫
          whiskerLeftIso _ (U.lNat x).symm ≪≫ (α_ _ _ _).symm⟩
  obtain ⟨s, i, r, hs, hi⟩ := exists_summand_isIso (hS.isFiniteSemisimple I c) hγ hK
  let L : F.obj s ≅ G.obj s := @asIso _ _ _ _ _ hi
  refine ⟨s, Simple.not_isZero s, ⟨i⟩, L.symm, fun p hp => ?_⟩
  exact SquareComm.inv L L <|
    ((tensorInterchange_squareComm' p i.i).whiskerLeft (u.squares p)).comp <|
      (hK' p hp).comp ((tensorInterchange_squareComm p r).whiskerRight (h.squares p))

variable [IsAlgClosed k] [CharZero k] [IsFusion k (EndMonoidal MC.tensorUnit.unit)]

/-- **Every point of a half-braided object has, after an endomorphism in the nondegenerate class
`N`, a summand that commutes with `N`.** -/
theorem exists_commuting_retract (hC : IsFusionTwoCategory k MC)
    (θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅ MC.tensorUnit.rApp MC.tensorUnit.unit)
    (N : ObjectProperty (EndMonoidal MC.tensorUnit.unit)) [IsFusionSubcategory k N]
    (hN : letI := UnitBraiding.endSwapBraided MC.tensorUnit θ
      HasTrivialMugerCenter N.FullSubcategory)
    (u : TwoHalfBraiding MC MC.tensorUnit.unit) {c : M} (h : TwoHalfBraiding MC c)
    {q : MC.tensorUnit.unit ⟶ c} (hq : ¬ IsZero q) :
    ∃ (a : MC.tensorUnit.unit ⟶ MC.tensorUnit.unit) (q₀ : MC.tensorUnit.unit ⟶ c), N a ∧
      ¬ IsZero q₀ ∧ Nonempty (Retract q₀ (a ≫ q)) ∧ CommutesWith N u.squares h.squares q₀ := by
  let _ := hC.isLinear.toLocallyLinear
  have hS := hC.isFiniteSemisimpleTwoCategory
  obtain ⟨m, ⟨adj⟩⟩ := (hS.hasAdjoints q).1
  obtain ⟨σ, h₁, h₂, e, he⟩ := exists_loopSquares θ u h q m
  let _ := UnitBraiding.endSwapBraided MC.tensorUnit θ
  obtain ⟨a, b, κ, -, hb, hκ₀, hκ⟩ := exists_central_pair_reverse (k := k) N hN
    (A := (q ≫ m : EndMonoidal MC.tensorUnit.unit)) (fun p _ => σ p) (fun _ _ φ => h₁ φ)
    (fun _ _ _ => h₂ _ _) (unit_ne_zero (k := k) adj hq)
  obtain ⟨a', ⟨adj'⟩⟩ := (hS.hasAdjoints a).2
  obtain ⟨K, hK, hK'⟩ := exists_passingMorphism (N := N) hC.isLinear θ u h adj he adj' hκ₀
    fun p hp => by
      simp only [SquareComm, pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
        whiskerRightIso_hom, Category.assoc]
      exact hκ p hp
  obtain ⟨q₀, hq₀⟩ := exists_retract_of_passingMorphism hC u h hK hK'
  exact ⟨b, q₀, hb, hq₀⟩

end FurtherProofs.EmergentFermions
