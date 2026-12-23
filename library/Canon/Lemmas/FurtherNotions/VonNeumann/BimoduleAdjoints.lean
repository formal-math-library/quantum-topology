/-
Adjoint bimodules are adjoint 1-morphisms, and adjoints compose.
-/
import Canon.Lemmas.VonNeumann.AdjunctionReverse
import Canon.Lemmas.VonNeumann.AdjunctionTransport
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Adjoint bimodules

An adjunction of bimodules over von Neumann algebras is an adjunction in the bicategory of
bimodules. So adjunctions compose under Connes fusion.

## Main results

* `FurtherNotions.nonempty_adjunction_iff`: adjunctions of bimodules and of 1-morphisms.
* `FurtherNotions.counit_unique`: the unit determines the counit.
* `FurtherNotions.nonempty_adjunction_fusion`: adjunctions compose.
-/

universe u

open CategoryTheory

noncomputable section

namespace FurtherNotions

open VonNeumannAlgebra VonNeumannAlgebra.StandardForm VonNeumannAlgebra.Bimodule BimoduleBicategory

variable {H K L : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}

section Zigzag

open Bicategory

variable {W : Type*} [Bicategory W] {a b : W} {f : a ⟶ b} {g : b ⟶ a}

/-- The first zigzag identity, with unitors on the outside. -/
theorem leftZigzag_eq_iff (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    leftZigzag η ε = (λ_ f).hom ≫ (ρ_ f).inv ↔
      (λ_ f).inv ≫ η ▷ f ≫ (α_ f g f).hom ≫ f ◁ ε ≫ (ρ_ f).hom = 𝟙 f := by
  rw [Iso.inv_comp_eq, Category.comp_id, Iso.eq_comp_inv]
  simp [bicategoricalComp]

/-- The second zigzag identity, with unitors on the outside. -/
theorem rightZigzag_eq_iff (η : 𝟙 a ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 b) :
    rightZigzag η ε = (ρ_ g).hom ≫ (λ_ g).inv ↔
      (ρ_ g).inv ≫ g ◁ η ≫ (α_ g f g).inv ≫ ε ▷ g ≫ (λ_ g).hom = 𝟙 g := by
  rw [Iso.inv_comp_eq, Category.comp_id, Iso.eq_comp_inv]
  simp [bicategoricalComp]

/-- The unit of an adjunction in a bicategory determines its counit. -/
theorem counit_eq_of_zigzag {η : 𝟙 a ⟶ f ≫ g} {ε ε' : g ≫ f ⟶ 𝟙 b}
    (h : leftZigzag η ε = (λ_ f).hom ≫ (ρ_ f).inv)
    (h' : rightZigzag η ε' = (ρ_ g).hom ≫ (λ_ g).inv) : ε = ε' := by
  calc ε = 𝟙 _ ⊗≫ ((ρ_ g).hom ≫ (λ_ g).inv) ▷ f ⊗≫ ε := by bicategory
    _ = 𝟙 _ ⊗≫ rightZigzag η ε' ▷ f ⊗≫ ε := by rw [h']
    _ = 𝟙 _ ⊗≫ g ◁ η ▷ f ⊗≫ (ε' ▷ (g ≫ f) ≫ 𝟙 b ◁ ε) ⊗≫ 𝟙 _ := by
      rw [rightZigzag]; bicategory
    _ = 𝟙 _ ⊗≫ g ◁ η ▷ f ⊗≫ ((g ≫ f) ◁ ε ≫ ε' ▷ 𝟙 b) ⊗≫ 𝟙 _ := by
      rw [Bicategory.whisker_exchange]
    _ = 𝟙 _ ⊗≫ g ◁ leftZigzag η ε ⊗≫ ε' := by rw [leftZigzag]; bicategory
    _ = ε' := by rw [h]; bicategory

end Zigzag

section ChangeFusion

variable {S : StandardForm M} {T : StandardForm N} {X : Bimodule M N} {Y : Bimodule N M}

/-- The zigzag identity on bounded vectors, for other fusions. -/
theorem isTriangle_congr {XY XY' : RelativeTensorProduct T X Y}
    {YX YX' : RelativeTensorProduct S Y X} {r : XY.toBimodule ⟶ S.toBimodule}
    {s : T.toBimodule ⟶ YX.toBimodule} (h : IsTriangle XY YX r s)
    {i : XY'.toBimodule ⟶ XY.toBimodule} (hi : ∀ ξ η, i.toCLM (XY'.tmul ξ η) = XY.tmul ξ η)
    {j : YX.toBimodule ≅ YX'.toBimodule}
    (hj : ∀ ξ η, j.inv.toCLM (YX'.tmul ξ η) = YX.tmul ξ η) :
    IsTriangle XY' YX' (i ≫ r) (s ≫ j.hom) := fun ξ => by
  obtain ⟨Z, hZ, hZs⟩ := h ξ
  refine ⟨Z ∘L j.inv.toCLM, fun η m x hm => ?_, fun v => ?_⟩
  · show Z (j.inv.toCLM (YX'.tmul η x)) = _
    rw [hj]
    refine hZ η m x fun w => (hm w).trans ?_
    show r.toCLM (i.toCLM _) = _
    rw [hi]
  · show Z (j.inv.toCLM (j.hom.toCLM (s.toCLM v))) = _
    rw [show j.inv.toCLM (j.hom.toCLM (s.toCLM v)) = s.toCLM v from
      congrArg (fun f : YX.toBimodule ⟶ YX.toBimodule => f.toCLM (s.toCLM v)) j.hom_inv_id]
    exact hZs v

/-- Two fusions of the same bimodules are isomorphic by an isometry that matches the elementary
tensors. -/
theorem exists_isometricIso {S : StandardForm N} {X : Bimodule M N} {Y : Bimodule N P}
    (F G : RelativeTensorProduct S X Y) :
    ∃ i : F.toBimodule ≅ G.toBimodule, Hom.adjoint i.hom = i.inv ∧
      (∀ ξ η, i.hom.toCLM (F.tmul ξ η) = G.tmul ξ η) ∧
        ∀ ξ η, i.inv.toCLM (G.tmul ξ η) = F.tmul ξ η := by
  obtain ⟨e, he, i, hi⟩ := F.exists_iso G
  have h : ∀ ξ η, i.hom.toCLM (F.tmul ξ η) = G.tmul ξ η := fun ξ η => (hi _).trans (he ξ η)
  refine ⟨i, adjoint_hom_eq_inv i fun v => (congrArg norm (hi v)).trans (e.norm_map v), h,
    fun ξ η => ?_⟩
  rw [← h]
  exact congrArg (fun f : F.toBimodule ⟶ F.toBimodule => f.toCLM _) i.hom_inv_id

/-- An adjunction has versions with any two fusions of the bimodules. -/
theorem exists_adjunction_fusion (a : Adjunction S T X Y) (XY : RelativeTensorProduct T X Y)
    (YX : RelativeTensorProduct S Y X) :
    ∃ b : Adjunction S T X Y, b.fusion = XY ∧ b.fusion' = YX := by
  obtain ⟨i, hi, hi₁, hi₂⟩ := exists_isometricIso a.fusion XY
  obtain ⟨j, hj, hj₁, hj₂⟩ := exists_isometricIso a.fusion' YX
  refine ⟨.ofTriangle XY YX (a.unit ≫ j.hom) (i.inv ≫ a.counit)
    (isTriangle_congr a.triangle hi₂ hj₂) ?_, rfl, rfl⟩
  rw [adjoint_comp_hom, adjoint_comp_hom, hj, show Hom.adjoint i.inv = i.hom by
    rw [← hi, adjoint_adjoint_hom]]
  exact isTriangle_congr (j := i) a.triangle' hj₂ hi₂

end ChangeFusion

section Bicategory

open Bicategory

variable {A B C : Obj.{u}}

/-- The chosen associator, unitors and whiskerings give the zigzag identity of the first bimodule
of an adjunction over the chosen fusions. -/
theorem zigzag_eq_id {X : A ⟶ B} {Y : B ⟶ A} {r : X ≫ Y ⟶ 𝟙 A} {s : 𝟙 B ⟶ Y ≫ X}
    (h : Bimodule.IsTriangle (fusion X Y) (fusion Y X) r s) :
    (ρ_ X).inv ≫ X ◁ s ≫ (α_ X Y X).inv ≫ r ▷ X ≫ (λ_ X).hom = 𝟙 X :=
  h.zigzag_eq_id (rightUnitor_tmul X) (associator_tmul X Y X)
    (fun n η => leftUnitor_tmul X _ n η rfl) (whiskerLeft_tmul _ s) (whiskerRight_tmul r _)

/-- The zigzag identity of the second bimodule over the chosen fusions. -/
theorem zigzag_eq_id' {X : A ⟶ B} {Y : B ⟶ A} {r : X ≫ Y ⟶ 𝟙 A} {s : 𝟙 B ⟶ Y ≫ X}
    (h : Bimodule.IsTriangle (fusion Y X) (fusion X Y) (Hom.adjoint s) (Hom.adjoint r)) :
    (λ_ Y).inv ≫ s ▷ Y ≫ (α_ Y X Y).hom ≫ Y ◁ r ≫ (ρ_ Y).hom = 𝟙 Y := by
  have hl : IsLeftUnitor (fusion B.std.toBimodule Y) (λ_ Y) :=
    fun n η => leftUnitor_tmul Y _ n η rfl
  have hρ : IsRightUnitor (fusion Y A.std.toBimodule) (ρ_ Y) := rightUnitor_tmul Y
  have hα : Bimodule.IsAssociator (fusion Y X) (fusion X Y) (fusion (fusion Y X).toBimodule Y)
    (fusion Y (fusion X Y).toBimodule) (α_ Y X Y) := associator_tmul Y X Y
  have hs : IsWhiskerRight (fusion B.std.toBimodule Y) (fusion (fusion Y X).toBimodule Y) s
    (s ▷ Y) := whiskerRight_tmul s _
  have hr : IsWhiskerLeft (fusion Y (fusion X Y).toBimodule) (fusion Y A.std.toBimodule) r
    (Y ◁ r) := whiskerLeft_tmul _ r
  have h' := congrArg Hom.adjoint (h.zigzag_eq_id hρ hα hl hr.adjoint hs.adjoint)
  have hα' : Hom.adjoint (α_ Y X Y).inv = (α_ Y X Y).hom := by
    rw [← adjoint_hom_eq_inv _ hα.norm_map, adjoint_adjoint_hom]
  have hρ' : Hom.adjoint (ρ_ Y).inv = (ρ_ Y).hom := by
    rw [← adjoint_hom_eq_inv _ hρ.norm_map, adjoint_adjoint_hom]
  simp only [adjoint_comp_hom, adjoint_id_hom, adjoint_adjoint_hom,
    adjoint_hom_eq_inv _ hl.norm_map, hα', hρ', Category.assoc] at h'
  exact h'

/-- **Adjoint bimodules are adjoint 1-morphisms.** -/
theorem nonempty_adjunction_iff (X : A ⟶ B) (Y : B ⟶ A) :
    Nonempty (Bimodule.Adjunction A.std B.std X Y) ↔ Nonempty (Bicategory.Adjunction Y X) := by
  constructor
  · rintro ⟨a⟩
    obtain ⟨⟨XY, YX, s, r, hl, hr⟩, h₁, h₂⟩ :=
      exists_adjunction_fusion a (fusion X Y) (fusion Y X)
    subst h₁ h₂
    exact ⟨⟨s, r, (leftZigzag_eq_iff _ _).2 (zigzag_eq_id'
      (isLeftZigzag_iff_isTriangle.1 (isRightZigzag_iff_isLeftZigzag_adjoint.1 hr))),
      (rightZigzag_eq_iff _ _).2 (zigzag_eq_id (isLeftZigzag_iff_isTriangle.1 hl))⟩⟩
  · rintro ⟨a⟩
    exact ⟨⟨fusion X Y, fusion Y X, a.unit, a.counit,
      ⟨_, _, _, _, ρ_ X, α_ X Y X, λ_ X, X ◁ a.unit, a.counit ▷ X, rightUnitor_tmul X,
        associator_tmul X Y X, fun n η => leftUnitor_tmul X _ n η rfl, whiskerLeft_tmul _ _,
        whiskerRight_tmul _ _, (rightZigzag_eq_iff _ _).1 a.right_triangle⟩,
      ⟨_, _, _, _, λ_ Y, α_ Y X Y, ρ_ Y, a.unit ▷ Y, Y ◁ a.counit,
        fun n η => leftUnitor_tmul Y _ n η rfl, associator_tmul Y X Y, rightUnitor_tmul Y,
        whiskerRight_tmul _ _, whiskerLeft_tmul _ _,
        (leftZigzag_eq_iff _ _).1 a.left_triangle⟩⟩⟩

/-- The unit of an adjunction of bimodules determines its counit. -/
theorem counit_unique {S : StandardForm M} {T : StandardForm N} {X : Bimodule M N}
    {Y : Bimodule N M} (a : Bimodule.Adjunction S T X Y) (r : a.fusion.toBimodule ⟶ S.toBimodule)
    (h : IsLeftZigzag a.fusion a.fusion' r a.unit) : r = a.counit := by
  let XY : RelativeTensorProduct T X Y := fusion (P := of S) (Q := of T) (R := of S) X Y
  let YX : RelativeTensorProduct S Y X := fusion (P := of T) (Q := of S) (R := of T) Y X
  obtain ⟨i, hi, hi₁, hi₂⟩ := exists_isometricIso a.fusion XY
  obtain ⟨j, hj, hj₁, hj₂⟩ := exists_isometricIso a.fusion' YX
  have h' := isTriangle_congr (j := i) a.triangle' hj₂ hi₂
  rw [← hj, ← adjoint_comp_hom, ← adjoint_adjoint_hom i.hom, hi, ← adjoint_comp_hom] at h'
  have h1 := counit_eq_of_zigzag (W := Obj.{u})
    ((leftZigzag_eq_iff _ _).2 (zigzag_eq_id' (A := of S) (B := of T) h'))
    ((rightZigzag_eq_iff _ _).2 (zigzag_eq_id (A := of S) (B := of T)
      (isTriangle_congr (isLeftZigzag_iff_isTriangle.1 h) hi₂ hj₂)))
  exact (cancel_epi i.inv).1 h1.symm

end Bicategory

section Composition

variable {S : StandardForm M} {T : StandardForm N} {U : StandardForm P}

/-- An adjunction of bimodules carried along unitary equivalences of both. -/
theorem nonempty_adjunction_congr {X X' : Bimodule M N} {Y Y' : Bimodule N M}
    (a : Bimodule.Adjunction S T X Y) (V : X.space ≃ₗᵢ[ℂ] X'.space)
    (hVl : ∀ m v, V (X.left m v) = X'.left m (V v))
    (hVr : ∀ n v, V ((X.right n).unop v) = (X'.right n).unop (V v))
    (W : Y.space ≃ₗᵢ[ℂ] Y'.space) (hWl : ∀ n v, W (Y.left n v) = Y'.left n (W v))
    (hWr : ∀ m v, W ((Y.right m).unop v) = (Y'.right m).unop (W v)) :
    Nonempty (Bimodule.Adjunction S T X' Y') := by
  obtain ⟨b⟩ := a.nonempty_congr W hWl hWr
  obtain ⟨c⟩ := b.nonempty_symm
  obtain ⟨d⟩ := c.nonempty_congr V hVl hVr
  exact d.nonempty_symm

/-- The standard space is adjoint to itself. -/
theorem nonempty_adjunction_standard (S : StandardForm M) :
    Nonempty (Bimodule.Adjunction S S S.toBimodule S.toBimodule) :=
  (nonempty_adjunction_iff (A := of S) (B := of S) _ _).2
    ⟨Bicategory.Adjunction.id (of S)⟩

/-- **Adjunctions of bimodules compose under Connes fusion.** -/
theorem nonempty_adjunction_fusion {X : Bimodule M N} {Y : Bimodule N M} {X' : Bimodule N P}
    {Y' : Bimodule P N} (a : Bimodule.Adjunction S T X Y) (b : Bimodule.Adjunction T U X' Y')
    (F : RelativeTensorProduct T X X') (G : RelativeTensorProduct T Y' Y) :
    Nonempty (Bimodule.Adjunction S U F.toBimodule G.toBimodule) := by
  let A := of S
  let B := of T
  let C := of U
  obtain ⟨a'⟩ := (nonempty_adjunction_iff (A := A) (B := B) X Y).1 ⟨a⟩
  obtain ⟨b'⟩ := (nonempty_adjunction_iff (A := B) (B := C) X' Y').1 ⟨b⟩
  obtain ⟨c⟩ := (nonempty_adjunction_iff (A := A) (B := C) _ _).2 ⟨b'.comp a'⟩
  obtain ⟨V, -, i, hi⟩ := (fusion (P := A) (Q := B) (R := C) X X').exists_iso F
  obtain ⟨W, -, j, hj⟩ := (fusion (P := C) (Q := B) (R := A) Y' Y).exists_iso G
  refine nonempty_adjunction_congr c V (fun m v => ?_) (fun n v => ?_) W (fun n v => ?_)
    fun m v => ?_
  · rw [← hi, ← hi]; exact DFunLike.congr_fun (i.hom.comp_left m) v
  · rw [← hi, ← hi]; exact DFunLike.congr_fun (i.hom.comp_right n) v
  · rw [← hj, ← hj]; exact DFunLike.congr_fun (j.hom.comp_left n) v
  · rw [← hj, ← hj]; exact DFunLike.congr_fun (j.hom.comp_right m) v

end Composition

end FurtherNotions

end
