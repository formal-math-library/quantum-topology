/-
The braiding and the twist of the locally finite objects of Rep_q(G).
-/
import Canon.Lemmas.FurtherTheory.CharacterVariety.TwistSquare
import Canon.Lemmas.QuantumGroup.LusztigRep.LocallyFinite
import Canon.QuantumGroup.LusztigRepLocallyFinite

/-!
# The braiding and the twist of the locally finite objects of `Rep_q(G)`

Every finite set of vectors of a locally finite object lies in a subobject of finite dimension.
So the R-matrices of the objects of finite dimension extend to all locally finite objects, and
with them the braiding and its twist.

* `FurtherNotions.ModuliAlgebra.exists_linearMap_of_directed`: compatible maps on a directed cover.
* `FurtherNotions.ModuliAlgebra.braided D`: the braiding, with `FurtherNotions.ModuliAlgebra.braiding_map`.
* `FurtherNotions.ModuliAlgebra.balancing D`: the twist.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization

universe u

noncomputable section

namespace FurtherNotions.ModuliAlgebra

/-- Compatible linear maps on the members of a directed cover extend to one linear map. -/
theorem exists_linearMap_of_directed {k V W S : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {P : S → Type*} [∀ s, AddCommGroup (P s)] [∀ s, Module k (P s)]
    (e : ∀ s, P s →ₗ[k] V) (φ : ∀ s, P s →ₗ[k] W) (hc : ∀ t, ∃ s p, e s p = t)
    (hd : ∀ s s', ∃ (r : S) (a : P s →ₗ[k] P r) (b : P s' →ₗ[k] P r),
      Function.Injective (e r) ∧ e r ∘ₗ a = e s ∧ e r ∘ₗ b = e s' ∧ φ r ∘ₗ a = φ s ∧
        φ r ∘ₗ b = φ s') :
    ∃ f : V →ₗ[k] W, ∀ s p, f (e s p) = φ s p := by
  have key : ∀ s s' p p', e s p = e s' p' → φ s p = φ s' p' := fun s s' p p' h => by
    obtain ⟨r, a, b, hr, ha, hb, ha', hb'⟩ := hd s s'
    have hab : a p = b p' := hr ((LinearMap.congr_fun ha p).trans
      (h.trans (LinearMap.congr_fun hb p').symm))
    exact (LinearMap.congr_fun ha' p).symm.trans
      ((congrArg (φ r) hab).trans (LinearMap.congr_fun hb' p'))
  choose s p hp using hc
  refine ⟨{ toFun := fun t => φ (s t) (p t)
            map_add' := fun t t' => ?_
            map_smul' := fun c t => ?_ }, fun r x => key _ _ _ _ (hp _)⟩
  · obtain ⟨r, a, b, -, ha, hb, ha', hb'⟩ := hd (s t) (s t')
    rw [← LinearMap.congr_fun ha', ← LinearMap.congr_fun hb', LinearMap.comp_apply,
      LinearMap.comp_apply, ← map_add]
    refine key _ _ _ _ ((hp _).trans ?_)
    rw [map_add]
    exact congrArg₂ (· + ·) ((hp t).symm.trans (LinearMap.congr_fun ha _).symm)
      ((hp t').symm.trans (LinearMap.congr_fun hb _).symm)
  · rw [RingHom.id_apply, ← map_smul]
    exact key _ _ _ _ ((hp _).trans (by rw [map_smul, hp]))

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [Field k] {q : kˣ}

/-- Every finite set of vectors of a locally finite object lies in the image of an injective
morphism from an object of finite dimension. -/
theorem exists_free_hom (X : LocallyFiniteLusztigRep G k q) (s : Finset X.obj.V) :
    ∃ (A : FreeLusztigRep G k q) (f : A.obj ⟶ X.obj),
      Function.Injective f.1 ∧ ∀ v ∈ s, v ∈ LinearMap.range f.1 := by
  classical
  let P : Submodule k X.obj.V → Prop := fun M => FiniteDimensional k M ∧
    (∀ a, ∀ w ∈ M, X.obj.ρ a w ∈ M) ∧ ∀ y, ∀ w ∈ M, X.obj.proj y w ∈ M
  have hbot : P ⊥ := ⟨inferInstance, fun a w hw => by
      rw [(Submodule.mem_bot k).mp hw, map_zero]; exact zero_mem _,
    fun y w hw => by rw [(Submodule.mem_bot k).mp hw, map_zero]; exact zero_mem _⟩
  have hsup : ∀ A B, P A → P B → P (A ⊔ B) := fun A B ⟨hA, hA', hA''⟩ ⟨hB, hB', hB''⟩ =>
    ⟨inferInstance, fun a w hw => by
      obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.mp hw
      rw [map_add]
      exact Submodule.add_mem_sup (hA' a c hc) (hB' a d hd),
    fun y w hw => by
      obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.mp hw
      rw [map_add]
      exact Submodule.add_mem_sup (hA'' y c hc) (hB'' y d hd)⟩
  have hv : ∀ v, ∃ M, P M ∧ v ∈ M := fun v => by
    obtain ⟨N, hvN, hN, hρ, hg⟩ := X.property v
    refine ⟨N, ⟨hN, hρ, fun y w hw => ?_⟩, hvN⟩
    have hw' := hg hw
    clear hw
    induction hw' using Submodule.iSup_induction' with
    | mem x w hw =>
      by_cases hx : x = y
      · rw [← hx, X.obj.proj_of_mem hw.2]; exact hw.1
      · rw [X.obj.proj_of_mem_of_ne hw.2 hx]; exact zero_mem _
    | zero => rw [map_zero]; exact zero_mem _
    | add w w' _ _ h h' => rw [map_add]; exact add_mem h h'
  choose M hM hvM using hv
  obtain ⟨hfin, hρ, hproj⟩ : P (s.sup M) :=
    Finset.sup_induction hbot (fun A hA B hB => hsup A B hA hB) fun v _ => hM v
  exact ⟨⟨X.obj.restrict _ hρ hproj, ⟨hfin, Module.Free.of_divisionRing k _⟩⟩,
    X.obj.restrictι _ hρ hproj, Subtype.val_injective, fun v hv =>
      ⟨⟨v, Finset.le_sup (f := M) hv (hvM v)⟩, rfl⟩⟩

/-- A morphism into the image of an injective morphism factors through it. -/
theorem exists_factor {A B X : LusztigRep G k q} (f : A ⟶ X) (g : B ⟶ X)
    (hg : Function.Injective g.1) (h : LinearMap.range f.1 ≤ LinearMap.range g.1) :
    ∃ a : A ⟶ B, a ≫ g = f := by
  have h' : ∀ v, ∃ w, g.1 w = f.1 v := fun v => h ⟨v, rfl⟩
  choose a ha using h'
  let a' : A.V →ₗ[k] B.V :=
    { toFun := a
      map_add' := fun v w => hg (by rw [map_add, ha, ha, ha, map_add])
      map_smul' := fun c v => hg (by rw [map_smul, ha, ha, map_smul]; rfl) }
  refine ⟨⟨a', fun c => LinearMap.ext fun v => hg ?_, fun x v hv => ?_⟩,
    LusztigRep.hom_ext (LinearMap.ext ha)⟩
  · have h1 := LinearMap.congr_fun (f.2.1 c) v
    have h2 := LinearMap.congr_fun (g.2.1 c) (a v)
    simp only [LinearMap.comp_apply] at h1 h2 ⊢
    exact (ha _).trans (h1.trans ((congrArg _ (ha v).symm).trans h2.symm))
  · have h1 := LinearMap.congr_fun (B.comp_proj g.2.2 x) (a v)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ha, X.proj_of_mem (f.2.2 x v hv), ← ha] at h1
    have h2 := B.proj_mem x (a v)
    rwa [hg h1] at h2

/-- Two morphisms from objects of finite dimension factor through one that is injective. -/
theorem exists_common_factor (X : LocallyFiniteLusztigRep G k q) {A B : FreeLusztigRep G k q}
    (f : A.obj ⟶ X.obj) (g : B.obj ⟶ X.obj) :
    ∃ (C : FreeLusztigRep G k q) (c : C.obj ⟶ X.obj) (a : A ⟶ C) (b : B ⟶ C),
      Function.Injective c.1 ∧ a.hom ≫ c = f ∧ b.hom ≫ c = g := by
  classical
  have : Module.Finite k A.obj.V := A.property.1
  have : Module.Finite k B.obj.V := B.property.1
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top (R := k) (M := LinearMap.range f.1)).map
    (LinearMap.range f.1).subtype
  obtain ⟨T, hT⟩ := (Module.Finite.fg_top (R := k) (M := LinearMap.range g.1)).map
    (LinearMap.range g.1).subtype
  rw [Submodule.map_subtype_top] at hS hT
  obtain ⟨C, c, hc, h⟩ := exists_free_hom X (S ∪ T)
  obtain ⟨a, ha⟩ := exists_factor f c hc
    (hS ▸ Submodule.span_le.2 fun v hv => h v (Finset.mem_union_left _ hv))
  obtain ⟨b, hb⟩ := exists_factor g c hc
    (hT ▸ Submodule.span_le.2 fun v hv => h v (Finset.mem_union_right _ hv))
  exact ⟨C, c, ObjectProperty.homMk a, ObjectProperty.homMk b, hc, ha, hb⟩

/-- Every vector of a tensor product comes from objects of finite dimension. -/
theorem exists_free_tensor (X Y : LocallyFiniteLusztigRep G k q) (t : X.obj.V ⊗[k] Y.obj.V) :
    ∃ (A B : FreeLusztigRep G k q) (f : A.obj ⟶ X.obj) (g : B.obj ⟶ Y.obj)
      (s : A.obj.V ⊗[k] B.obj.V), TensorProduct.map f.1 g.1 s = t := by
  classical
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset t
  obtain ⟨A, f, -, hf⟩ := exists_free_hom X (S.image Prod.fst)
  obtain ⟨B, g, -, hg⟩ := exists_free_hom Y (S.image Prod.snd)
  refine ⟨A, B, f, g, ?_⟩
  change _ ∈ LinearMap.range (TensorProduct.map f.1 g.1)
  refine Submodule.sum_mem _ fun p hp => ?_
  obtain ⟨a, ha⟩ := hf p.1 (Finset.mem_image_of_mem _ hp)
  obtain ⟨b, hb⟩ := hg p.2 (Finset.mem_image_of_mem _ hp)
  exact ⟨a ⊗ₜ[k] b, by rw [TensorProduct.map_tmul, ha, hb]⟩

/-- A linear map that restricts to morphisms on a cover is a morphism. -/
theorem mem_homSubmodule_of_cover {X Y : LusztigRep G k q} (β : X.V →ₗ[k] Y.V)
    (h : ∀ t, ∃ (A : LusztigRep G k q) (f : A ⟶ X) (g : A ⟶ Y) (s : A.V), f.1 s = t ∧
      ∀ s, β (f.1 s) = g.1 s) :
    β ∈ LusztigRep.homSubmodule X Y := by
  refine ⟨fun a => LinearMap.ext fun t => ?_, fun x t ht => ?_⟩ <;>
    obtain ⟨A, f, g, s, rfl, hβ⟩ := h t
  · have h1 := LinearMap.congr_fun (f.2.1 a) s
    have h2 := LinearMap.congr_fun (g.2.1 a) s
    simp only [LinearMap.comp_apply] at h1 h2 ⊢
    rw [← h1, hβ, hβ, h2]
  · have h1 := LinearMap.congr_fun (A.comp_proj f.2.2 x) s
    rw [LinearMap.comp_apply, LinearMap.comp_apply, X.proj_of_mem ht] at h1
    rw [← h1, hβ]
    exact g.2.2 x _ (A.proj_mem x s)

/-- Morphisms from a tensor product are determined by objects of finite dimension. -/
theorem tensor_hom_ext {X Y : LocallyFiniteLusztigRep G k q} {Z : LusztigRep G k q}
    {φ ψ : X.obj ⊗ Y.obj ⟶ Z}
    (h : ∀ (A B : FreeLusztigRep G k q) (f : A.obj ⟶ X.obj) (g : B.obj ⟶ Y.obj),
      (f ⊗ₘ g) ≫ φ = (f ⊗ₘ g) ≫ ψ) : φ = ψ := by
  refine LusztigRep.hom_ext (LinearMap.ext fun (t : X.obj.V ⊗[k] Y.obj.V) => ?_)
  obtain ⟨A, B, f, g, s, rfl⟩ := exists_free_tensor X Y t
  exact congrArg (fun u : A.obj ⊗ B.obj ⟶ Z => u.1 s) (h A B f g)

/-- The same for a product of three objects. -/
theorem tensor_hom_ext₃ {X Y Z : LocallyFiniteLusztigRep G k q} {W : LusztigRep G k q}
    {φ ψ : (X.obj ⊗ Y.obj) ⊗ Z.obj ⟶ W}
    (h : ∀ (A B C : FreeLusztigRep G k q) (f : A.obj ⟶ X.obj) (g : B.obj ⟶ Y.obj)
      (e : C.obj ⟶ Z.obj), ((f ⊗ₘ g) ⊗ₘ e) ≫ φ = ((f ⊗ₘ g) ⊗ₘ e) ≫ ψ) : φ = ψ := by
  classical
  refine LusztigRep.hom_ext (TensorProduct.ext' fun (t : X.obj.V ⊗[k] Y.obj.V) z => ?_)
  obtain ⟨A, B, f, g, s, rfl⟩ := exists_free_tensor X Y t
  obtain ⟨C, e, -, he⟩ := exists_free_hom Z {z}
  obtain ⟨c, rfl⟩ := he z (Finset.mem_singleton_self z)
  exact congrArg (fun u : (A.obj ⊗ B.obj) ⊗ C.obj ⟶ W => u.1 (s ⊗ₜ[k] c)) (h A B C f g e)

section Exchange

variable (T : ∀ A B : FreeLusztigRep G k q, A ⊗ B ⟶ B ⊗ A)
  (hT : ∀ ⦃A A' B B' : FreeLusztigRep G k q⦄ (f : A ⟶ A') (g : B ⟶ B'),
    T A B ≫ (g ⊗ₘ f) = (f ⊗ₘ g) ≫ T A' B')

include hT in
/-- **A natural exchange of the factors of objects of finite dimension extends** to the locally
finite objects. -/
theorem exists_exchange (X Y : LocallyFiniteLusztigRep G k q) :
    ∃ β : X.obj ⊗ Y.obj ⟶ Y.obj ⊗ X.obj,
      ∀ (A B : FreeLusztigRep G k q) (f : A.obj ⟶ X.obj) (g : B.obj ⟶ Y.obj),
        (f ⊗ₘ g) ≫ β = (T A B).hom ≫ (g ⊗ₘ f) := by
  have key : ∀ {A B C D : FreeLusztigRep G k q} (a : A ⟶ C) (b : B ⟶ D) (c : C.obj ⟶ X.obj)
      (d : D.obj ⟶ Y.obj), (a.hom ⊗ₘ b.hom) ≫ (T C D).hom ≫ (d ⊗ₘ c) =
        (T A B).hom ≫ ((b.hom ≫ d) ⊗ₘ (a.hom ≫ c)) := fun {A B C D} a b c d => by
    have h := congrArg (fun f : A ⊗ B ⟶ D ⊗ C => f.hom ≫ (d ⊗ₘ c)) (hT a b)
    rw [← MonoidalCategory.tensorHom_comp_tensorHom]
    exact h.symm
  let S := Σ (A B : FreeLusztigRep G k q), (A.obj ⟶ X.obj) × (B.obj ⟶ Y.obj)
  let P : S → Type u := fun s => s.1.obj.V ⊗[k] s.2.1.obj.V
  let e : ∀ s : S, P s →ₗ[k] X.obj.V ⊗[k] Y.obj.V := fun s =>
    TensorProduct.map s.2.2.1.1 s.2.2.2.1
  let φ : ∀ s : S, P s →ₗ[k] Y.obj.V ⊗[k] X.obj.V := fun s =>
    ((T s.1 s.2.1).hom ≫ (s.2.2.2 ⊗ₘ s.2.2.1)).1
  obtain ⟨β, hβ⟩ := exists_linearMap_of_directed e φ (fun t => by
      obtain ⟨A, B, f, g, s, rfl⟩ := exists_free_tensor X Y t
      exact ⟨⟨A, B, f, g⟩, s, rfl⟩) fun s s' => by
    obtain ⟨A, B, f, g⟩ := s
    obtain ⟨A', B', f', g'⟩ := s'
    obtain ⟨C, c, a, a', hc, rfl, rfl⟩ := exists_common_factor X f f'
    obtain ⟨D, d, b, b', hd, rfl, rfl⟩ := exists_common_factor Y g g'
    exact ⟨⟨C, D, c, d⟩, TensorProduct.map a.hom.1 b.hom.1, TensorProduct.map a'.hom.1 b'.hom.1,
      TensorProduct.map_injective_of_flat_flat _ _ hc hd, (TensorProduct.map_comp ..).symm,
      (TensorProduct.map_comp ..).symm, congrArg Subtype.val (key a b c d),
      congrArg Subtype.val (key a' b' c d)⟩
  have hom : β ∈ LusztigRep.homSubmodule (X.obj ⊗ Y.obj) (Y.obj ⊗ X.obj) :=
    mem_homSubmodule_of_cover (X := X.obj ⊗ Y.obj) (Y := Y.obj ⊗ X.obj) β fun t => by
      obtain ⟨A, B, f, g, s, rfl⟩ := exists_free_tensor X Y t
      exact ⟨A.obj ⊗ B.obj, f ⊗ₘ g, (T A B).hom ≫ (g ⊗ₘ f), s, rfl, hβ ⟨A, B, f, g⟩⟩
  exact ⟨⟨β, hom⟩, fun A B f g => LusztigRep.hom_ext (LinearMap.ext (hβ ⟨A, B, f, g⟩))⟩

end Exchange

section Braided

variable [BraidedCategory (FreeLusztigRep G k q)]

/-- A braiding of the objects of finite dimension extends to the locally finite objects. -/
theorem exists_braiding (X Y : LocallyFiniteLusztigRep G k q) :
    ∃ β : X ⊗ Y ≅ Y ⊗ X,
      ∀ (A B : FreeLusztigRep G k q) (f : A.obj ⟶ X.obj) (g : B.obj ⟶ Y.obj),
        (f ⊗ₘ g) ≫ β.hom.hom = (β_ A B).hom.hom ≫ (g ⊗ₘ f) := by
  obtain ⟨β, hβ⟩ := exists_exchange (fun A B : FreeLusztigRep G k q => (β_ A B).hom)
    (fun A A' B B' f g => (BraidedCategory.braiding_naturality f g).symm) X Y
  obtain ⟨γ, hγ⟩ := exists_exchange (fun A B : FreeLusztigRep G k q => (β_ B A).inv)
    (fun A A' B B' f g => (BraidedCategory.braiding_inv_naturality f g).symm) Y X
  refine ⟨⟨ObjectProperty.homMk β, ObjectProperty.homMk γ,
    ObjectProperty.hom_ext _ (tensor_hom_ext fun A B f g => ?_),
    ObjectProperty.hom_ext _ (tensor_hom_ext fun A B f g => ?_)⟩, hβ⟩
  · change (f ⊗ₘ g) ≫ β ≫ γ = (f ⊗ₘ g) ≫ 𝟙 _
    have h := congrArg (fun u : A ⊗ B ⟶ A ⊗ B => u.hom ≫ (f ⊗ₘ g)) (β_ A B).hom_inv_id
    rw [← Category.assoc, hβ, Category.assoc, hγ, Category.comp_id, ← Category.assoc]
    exact h.trans (Category.id_comp _)
  · change (f ⊗ₘ g) ≫ γ ≫ β = (f ⊗ₘ g) ≫ 𝟙 _
    have h := congrArg (fun u : A ⊗ B ⟶ A ⊗ B => u.hom ≫ (f ⊗ₘ g)) (β_ B A).inv_hom_id
    rw [← Category.assoc, hγ, Category.assoc, hβ, Category.comp_id, ← Category.assoc]
    exact h.trans (Category.id_comp _)

/-- The extended braiding of two objects. -/
def braiding (X Y : LocallyFiniteLusztigRep G k q) : X ⊗ Y ≅ Y ⊗ X :=
  (exists_braiding X Y).choose

/-- On objects of finite dimension the extended braiding is the given one. -/
theorem tensorHom_comp_braiding {X Y : LocallyFiniteLusztigRep G k q} {A B : FreeLusztigRep G k q}
    (f : A.obj ⟶ X.obj) (g : B.obj ⟶ Y.obj) :
    (f ⊗ₘ g) ≫ (braiding X Y).hom.hom = (β_ A B).hom.hom ≫ (g ⊗ₘ f) :=
  (exists_braiding X Y).choose_spec A B f g

/-- **The braiding of the locally finite objects** that extends a braiding of the objects of
finite dimension. -/
@[reducible]
def extendedBraided : BraidedCategory (LocallyFiniteLusztigRep G k q) where
  braiding := braiding
  braiding_naturality_right X Y Z f := by
    refine ObjectProperty.hom_ext _ (tensor_hom_ext fun A B a b => ?_)
    change (a ⊗ₘ b) ≫ X.obj ◁ f.hom ≫ (braiding X Z).hom.hom =
      (a ⊗ₘ b) ≫ (braiding X Y).hom.hom ≫ f.hom ▷ X.obj
    rw [← Category.assoc, tensorHom_comp_whiskerLeft, tensorHom_comp_braiding, ← Category.assoc,
      tensorHom_comp_braiding, Category.assoc, tensorHom_comp_whiskerRight]
  braiding_naturality_left {X Y} f Z := by
    refine ObjectProperty.hom_ext _ (tensor_hom_ext fun A B a b => ?_)
    change (a ⊗ₘ b) ≫ f.hom ▷ Z.obj ≫ (braiding Y Z).hom.hom =
      (a ⊗ₘ b) ≫ (braiding X Z).hom.hom ≫ Z.obj ◁ f.hom
    rw [← Category.assoc, tensorHom_comp_whiskerRight, tensorHom_comp_braiding, ← Category.assoc,
      tensorHom_comp_braiding, Category.assoc, tensorHom_comp_whiskerLeft]
  hexagon_forward X Y Z := by
    refine ObjectProperty.hom_ext _ (tensor_hom_ext₃ fun A B C a b c => ?_)
    change ((a ⊗ₘ b) ⊗ₘ c) ≫ (α_ X.obj Y.obj Z.obj).hom ≫ (braiding X (Y ⊗ Z)).hom.hom ≫
        (α_ Y.obj Z.obj X.obj).hom =
      ((a ⊗ₘ b) ⊗ₘ c) ≫ (braiding X Y).hom.hom ▷ Z.obj ≫ (α_ Y.obj X.obj Z.obj).hom ≫
        Y.obj ◁ (braiding X Z).hom.hom
    have h := congrArg (fun u : (A ⊗ B) ⊗ C ⟶ B ⊗ (C ⊗ A) => u.hom ≫ (b ⊗ₘ (c ⊗ₘ a)))
      (BraidedCategory.hexagon_forward A B C)
    have h1 : (a ⊗ₘ (b ⊗ₘ c)) ≫ (braiding X (Y ⊗ Z)).hom.hom =
        (β_ A (B ⊗ C)).hom.hom ≫ ((b ⊗ₘ c) ⊗ₘ a) :=
      tensorHom_comp_braiding (X := X) (Y := Y ⊗ Z) (A := A) (B := B ⊗ C) a (b ⊗ₘ c)
    calc _ = (α_ A.obj B.obj C.obj).hom ≫ ((a ⊗ₘ (b ⊗ₘ c)) ≫ (braiding X (Y ⊗ Z)).hom.hom) ≫
          (α_ Y.obj Z.obj X.obj).hom := by
          rw [← Category.assoc, associator_naturality, Category.assoc, Category.assoc]
      _ = ((α_ A.obj B.obj C.obj).hom ≫ (β_ A (B ⊗ C)).hom.hom ≫ (α_ B.obj C.obj A.obj).hom) ≫
          (b ⊗ₘ (c ⊗ₘ a)) := by
          rw [h1, Category.assoc, Category.assoc, Category.assoc, associator_naturality]
      _ = ((β_ A B).hom.hom ▷ C.obj ≫ (α_ B.obj A.obj C.obj).hom ≫ B.obj ◁ (β_ A C).hom.hom) ≫
          (b ⊗ₘ (c ⊗ₘ a)) := h
      _ = (β_ A B).hom.hom ▷ C.obj ≫ ((b ⊗ₘ a) ⊗ₘ c) ≫ (α_ Y.obj X.obj Z.obj).hom ≫
          Y.obj ◁ (braiding X Z).hom.hom := by
          simp only [Category.assoc, associator_naturality_assoc, tensorHom_comp_whiskerLeft,
            tensorHom_comp_braiding, whiskerLeft_comp_tensorHom]
      _ = _ := by
          rw [← Category.assoc, whiskerRight_comp_tensorHom, ← tensorHom_comp_braiding,
            ← tensorHom_comp_whiskerRight, Category.assoc]
  hexagon_reverse X Y Z := by
    refine ObjectProperty.hom_ext _ ((cancel_epi (α_ X.obj Y.obj Z.obj).hom).1
      (tensor_hom_ext₃ fun A B C a b c => ?_))
    change ((a ⊗ₘ b) ⊗ₘ c) ≫ (α_ X.obj Y.obj Z.obj).hom ≫ (α_ X.obj Y.obj Z.obj).inv ≫
        (braiding (X ⊗ Y) Z).hom.hom ≫ (α_ Z.obj X.obj Y.obj).inv =
      ((a ⊗ₘ b) ⊗ₘ c) ≫ (α_ X.obj Y.obj Z.obj).hom ≫ X.obj ◁ (braiding Y Z).hom.hom ≫
        (α_ X.obj Z.obj Y.obj).inv ≫ (braiding X Z).hom.hom ▷ Y.obj
    have h := congrArg (fun u : A ⊗ (B ⊗ C) ⟶ (C ⊗ A) ⊗ B =>
      (α_ A.obj B.obj C.obj).hom ≫ u.hom ≫ ((c ⊗ₘ a) ⊗ₘ b)) (BraidedCategory.hexagon_reverse A B C)
    have h1 : ((a ⊗ₘ b) ⊗ₘ c) ≫ (braiding (X ⊗ Y) Z).hom.hom =
        (β_ (A ⊗ B) C).hom.hom ≫ (c ⊗ₘ (a ⊗ₘ b)) :=
      tensorHom_comp_braiding (X := X ⊗ Y) (Y := Z) (A := A ⊗ B) (B := C) (a ⊗ₘ b) c
    calc _ = (((a ⊗ₘ b) ⊗ₘ c) ≫ (braiding (X ⊗ Y) Z).hom.hom) ≫ (α_ Z.obj X.obj Y.obj).inv := by
          rw [Iso.hom_inv_id_assoc, Category.assoc]
      _ = (α_ A.obj B.obj C.obj).hom ≫ ((α_ A.obj B.obj C.obj).inv ≫ (β_ (A ⊗ B) C).hom.hom ≫
          (α_ C.obj A.obj B.obj).inv) ≫ ((c ⊗ₘ a) ⊗ₘ b) := by
          rw [h1, Category.assoc, associator_inv_naturality, Category.assoc, Category.assoc,
            Iso.hom_inv_id_assoc]
      _ = (α_ A.obj B.obj C.obj).hom ≫ (A.obj ◁ (β_ B C).hom.hom ≫ (α_ A.obj C.obj B.obj).inv ≫
          (β_ A C).hom.hom ▷ B.obj) ≫ ((c ⊗ₘ a) ⊗ₘ b) := h
      _ = (α_ A.obj B.obj C.obj).hom ≫ A.obj ◁ (β_ B C).hom.hom ≫ (a ⊗ₘ (c ⊗ₘ b)) ≫
          (α_ X.obj Z.obj Y.obj).inv ≫ (braiding X Z).hom.hom ▷ Y.obj := by
          simp only [Category.assoc, associator_inv_naturality_assoc, tensorHom_comp_whiskerRight,
            tensorHom_comp_braiding, whiskerRight_comp_tensorHom]
      _ = _ := by
          rw [← Category.assoc (A.obj ◁ _), whiskerLeft_comp_tensorHom, ← tensorHom_comp_braiding,
            ← tensorHom_comp_whiskerLeft, Category.assoc,
            ← Category.assoc (α_ A.obj B.obj C.obj).hom, ← associator_naturality, Category.assoc]

end Braided

section Twist

/-- Morphisms from a locally finite object are determined by objects of finite dimension. -/
theorem hom_ext_of_free {X : LocallyFiniteLusztigRep G k q} {Z : LusztigRep G k q}
    {φ ψ : X.obj ⟶ Z} (h : ∀ (A : FreeLusztigRep G k q) (f : A.obj ⟶ X.obj), f ≫ φ = f ≫ ψ) :
    φ = ψ := by
  refine LusztigRep.hom_ext (LinearMap.ext fun v => ?_)
  obtain ⟨A, f, -, hf⟩ := exists_free_hom X {v}
  obtain ⟨a, rfl⟩ := hf v (Finset.mem_singleton_self v)
  exact congrArg (fun u : A.obj ⟶ Z => u.1 a) (h A f)

/-- A natural endomorphism of the objects of finite dimension extends to the locally finite
objects. -/
theorem exists_endomorphism (θ : 𝟭 (FreeLusztigRep G k q) ⟶ 𝟭 (FreeLusztigRep G k q))
    (X : LocallyFiniteLusztigRep G k q) :
    ∃ t : X.obj ⟶ X.obj, ∀ (A : FreeLusztigRep G k q) (f : A.obj ⟶ X.obj),
      f ≫ t = (θ.app A).hom ≫ f := by
  have key : ∀ {A C : FreeLusztigRep G k q} (a : A ⟶ C) (c : C.obj ⟶ X.obj),
      a.hom ≫ (θ.app C).hom ≫ c = (θ.app A).hom ≫ a.hom ≫ c := fun {A C} a c =>
    congrArg (fun u : A ⟶ C => u.hom ≫ c) (θ.naturality a)
  let S := Σ A : FreeLusztigRep G k q, A.obj ⟶ X.obj
  have hcov : ∀ t : X.obj.V, ∃ (s : S) (p : s.1.obj.V), s.2.1 p = t := fun t => by
    obtain ⟨A, f, -, hf⟩ := exists_free_hom X {t}
    obtain ⟨a, ha⟩ := hf t (Finset.mem_singleton_self t)
    exact ⟨⟨A, f⟩, a, ha⟩
  obtain ⟨t, ht⟩ := exists_linearMap_of_directed (fun s : S => s.2.1)
    (fun s : S => ((θ.app s.1).hom ≫ s.2).1) hcov fun s s' => by
    obtain ⟨A, f⟩ := s
    obtain ⟨A', f'⟩ := s'
    obtain ⟨C, c, a, a', hc, rfl, rfl⟩ := exists_common_factor X f f'
    exact ⟨⟨C, c⟩, a.hom.1, a'.hom.1, hc, rfl, rfl, congrArg Subtype.val (key a c),
      congrArg Subtype.val (key a' c)⟩
  exact ⟨⟨t, mem_homSubmodule_of_cover t fun v => by
    obtain ⟨s, p, hp⟩ := hcov v
    exact ⟨s.1.obj, s.2, (θ.app s.1).hom ≫ s.2, p, hp, ht s⟩⟩,
    fun A f => LusztigRep.hom_ext (LinearMap.ext (ht ⟨A, f⟩))⟩

/-- **An automorphism of the identity functor** of the objects of finite dimension extends to the
locally finite objects. -/
theorem exists_automorphism (θ : 𝟭 (FreeLusztigRep G k q) ≅ 𝟭 (FreeLusztigRep G k q)) :
    ∃ t : 𝟭 (LocallyFiniteLusztigRep G k q) ≅ 𝟭 (LocallyFiniteLusztigRep G k q),
      ∀ (X : LocallyFiniteLusztigRep G k q) (A : FreeLusztigRep G k q) (f : A.obj ⟶ X.obj),
        f ≫ (t.hom.app X).hom = (θ.hom.app A).hom ≫ f := by
  choose t ht using exists_endomorphism θ.hom
  choose s hs using exists_endomorphism θ.inv
  refine ⟨NatIso.ofComponents (fun X => ⟨ObjectProperty.homMk (t X), ObjectProperty.homMk (s X),
    ObjectProperty.hom_ext _ (hom_ext_of_free (X := X) fun A f => ?_),
    ObjectProperty.hom_ext _ (hom_ext_of_free (X := X) fun A f => ?_)⟩)
    fun {X Y} g => ObjectProperty.hom_ext _ (hom_ext_of_free (X := X) fun A f => ?_), ht⟩
  · change f ≫ t X ≫ s X = f ≫ 𝟙 _
    have h := congrArg (fun u : A ⟶ A => u.hom ≫ f) (θ.hom_inv_id_app A)
    rw [← Category.assoc, ht, Category.assoc, hs, Category.comp_id, ← Category.assoc]
    exact h.trans (Category.id_comp f)
  · change f ≫ s X ≫ t X = f ≫ 𝟙 _
    have h := congrArg (fun u : A ⟶ A => u.hom ≫ f) (θ.inv_hom_id_app A)
    rw [← Category.assoc, hs, Category.assoc, ht, Category.comp_id, ← Category.assoc]
    exact h.trans (Category.id_comp f)
  · let g' : X.obj ⟶ Y.obj := g.hom
    change f ≫ g' ≫ t Y = f ≫ t X ≫ g'
    rw [← Category.assoc f g', ht, ← Category.assoc f (t X), ht, Category.assoc]

variable [BraidedCategory (FreeLusztigRep G k q)]

/-- The extension of a twist is a twist of the extended braiding. -/
theorem isTwist_of_extends {θ : 𝟭 (FreeLusztigRep G k q) ≅ 𝟭 (FreeLusztigRep G k q)}
    (hθ : TensorCat.IsTwist θ)
    {t : 𝟭 (LocallyFiniteLusztigRep G k q) ≅ 𝟭 (LocallyFiniteLusztigRep G k q)}
    (ht : ∀ (X : LocallyFiniteLusztigRep G k q) (A : FreeLusztigRep G k q) (f : A.obj ⟶ X.obj),
      f ≫ (t.hom.app X).hom = (θ.hom.app A).hom ≫ f) :
    letI := extendedBraided (G := G) (k := k) (q := q)
    TensorCat.IsTwist t := by
  intro X Y
  refine ObjectProperty.hom_ext _ (tensor_hom_ext fun A B a b => ?_)
  change (a ⊗ₘ b) ≫ (t.hom.app (X ⊗ Y)).hom = (a ⊗ₘ b) ≫ (braiding X Y).hom.hom ≫
    (braiding Y X).hom.hom ≫ ((t.hom.app X).hom ⊗ₘ (t.hom.app Y).hom)
  have h := congrArg (fun u : A ⊗ B ⟶ A ⊗ B => u.hom ≫ (a ⊗ₘ b)) (hθ A B)
  have h1 : (a ⊗ₘ b) ≫ (t.hom.app (X ⊗ Y)).hom = (θ.hom.app (A ⊗ B)).hom ≫ (a ⊗ₘ b) :=
    ht (X ⊗ Y) (A ⊗ B) (a ⊗ₘ b)
  calc _ = ((β_ A B).hom.hom ≫ (β_ B A).hom.hom ≫ ((θ.hom.app A).hom ⊗ₘ (θ.hom.app B).hom)) ≫
        (a ⊗ₘ b) := h1.trans h
    _ = (β_ A B).hom.hom ≫ (β_ B A).hom.hom ≫ (a ⊗ₘ b) ≫
        ((t.hom.app X).hom ⊗ₘ (t.hom.app Y).hom) := by
      simp only [Category.assoc, tensorHom_comp_tensorHom, ht]
    _ = _ := by
      rw [← Category.assoc (a ⊗ₘ b), tensorHom_comp_braiding, Category.assoc,
        ← Category.assoc (b ⊗ₘ a), tensorHom_comp_braiding, Category.assoc]

end Twist

variable (D : RibbonDatum G k q)

/-- **The braiding of the R-matrix** on the locally finite objects of `Rep_q(G)`. -/
@[reducible]
def braided : BraidedCategory (LocallyFiniteLusztigRep G k q) :=
  letI := FurtherTheory.CharacterVariety.braided (isRMatrixFamily_rFamily D)
  extendedBraided

/-- On vectors that come from objects of finite dimension the braiding is the exchange of the
factors after the R-matrix. -/
theorem braiding_map {X Y : LocallyFiniteLusztigRep G k q} {A B : FreeLusztigRep G k q}
    (f : A.obj ⟶ X.obj) (g : B.obj ⟶ Y.obj) (t : A.obj.V ⊗[k] B.obj.V) :
    letI := braided D
    (β_ X Y).hom.hom.1 (TensorProduct.map f.1 g.1 t) =
      TensorProduct.map g.1 f.1 (TensorProduct.comm k A.obj.V B.obj.V (rMatrix D A B t)) := by
  let _ := FurtherTheory.CharacterVariety.braided (isRMatrixFamily_rFamily D)
  have h := congrArg (fun u : A.obj ⊗ B.obj ⟶ Y.obj ⊗ X.obj => u.1 t)
    (tensorHom_comp_braiding f g)
  refine h.trans (congrArg (TensorProduct.map g.1 f.1) ?_)
  exact FurtherTheory.CharacterVariety.braiding_apply (isRMatrixFamily_rFamily D) A B t

/-- **The twist** of the braiding of the R-matrix on the locally finite objects. -/
def balancing : 𝟭 (LocallyFiniteLusztigRep G k q) ≅ 𝟭 (LocallyFiniteLusztigRep G k q) :=
  (exists_automorphism (FurtherTheory.CharacterVariety.braidTwist D)).choose

/-- On objects of finite dimension it is the twist of the braiding there. -/
theorem comp_balancing {X : LocallyFiniteLusztigRep G k q} {A : FreeLusztigRep G k q}
    (f : A.obj ⟶ X.obj) : f ≫ ((balancing D).hom.app X).hom =
      ((FurtherTheory.CharacterVariety.braidTwist D).hom.app A).hom ≫ f :=
  (exists_automorphism (FurtherTheory.CharacterVariety.braidTwist D)).choose_spec X A f

/-- The balancing is a twist of the braiding. -/
theorem isTwist_balancing : letI := braided D; TensorCat.IsTwist (balancing D) := by
  let _ := FurtherTheory.CharacterVariety.braided (isRMatrixFamily_rFamily D)
  exact isTwist_of_extends (FreeLusztigRep.isTwist_twist (0 : Λ →+ ZMod 2) fun _ => rfl)
    fun _ _ f => comp_balancing D f

end FurtherNotions.ModuliAlgebra

end
