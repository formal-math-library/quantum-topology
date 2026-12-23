import Canon.Lemmas.InfinityCat.CompactObjects.Transport
import Canon.Lemmas.InfinityCat.LeftStraighten.VerticalPaths

/-!
# Transport of families of points along homotopies of the base

For a map `q : Y ⟶ B` two families `z z' : K ⟶ Y` over `a` are vertically homotopic when a
homotopy between them lies over the constant one at `a`, and `z` transports to `z'` along a
homotopy `η` of the base when a lift of `η` from `z` ends at a family vertically homotopic to
`z'`.  For a left fibration vertical homotopy is an equivalence relation, transports exist and are
unique up to it, and a triangle of the base composes and cancels them.

## Main definitions and results

* `SSet.VerticallyHomotopic q a z z'`, `SSet.TransportsTo q η z z'`.
* `SSet.TransportsTo.comp`, `SSet.TransportsTo.cancel`: along a triangle of the base.
* `SSet.TransportsTo.naturality`: along a square of the base.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

variable {K Y Y' B : SSet.{u}} {q : Y ⟶ B} {q' : Y' ⟶ B}

/-- A homotopy between `z` and `z'` lies over the constant homotopy at `a`. -/
def VerticallyHomotopic (q : Y ⟶ B) (a : K ⟶ B) (z z' : K ⟶ Y) : Prop :=
  ∃ H : K ⊗ Δ[1] ⟶ Y, ι₀ ≫ H = z ∧ ι₁ ≫ H = z' ∧ H ≫ q = fst _ _ ≫ a

/-- A lift of `η` from `z` ends at a family vertically homotopic to `z'`. -/
def TransportsTo (q : Y ⟶ B) (η : K ⊗ Δ[1] ⟶ B) (z z' : K ⟶ Y) : Prop :=
  ∃ H : K ⊗ Δ[1] ⟶ Y, ι₀ ≫ H = z ∧ H ≫ q = η ∧ VerticallyHomotopic q (ι₁ ≫ η) (ι₁ ≫ H) z'

variable {a : K ⟶ B} {η : K ⊗ Δ[1] ⟶ B} {z z' z'' z₁ z₂ : K ⟶ Y}

namespace leftFibrations

variable (hq : leftFibrations q)
include hq

/-- A homotopy of the base lifts from a family over its start. -/
theorem exists_lift_from_zero (η : K ⊗ Δ[1] ⟶ B) (z : K ⟶ Y) (h : z ≫ q = ι₀ ≫ η) :
    ∃ H : K ⊗ Δ[1] ⟶ Y, ι₀ ≫ H = z ∧ H ≫ q = η := by
  obtain ⟨H, hH, -, h₀⟩ := hq.exists_homotopy_lift (⊥ : K.Subcomplex).ι η
    ((⊥ : K.Subcomplex).ι ▷ _ ≫ fst _ _ ≫ z) z
    (by ext n ⟨⟨_, hx⟩, _⟩; exact hx.elim) h
    (by ext n ⟨_, hx⟩; exact hx.elim)
  exact ⟨H, h₀, hH⟩

/-- Lifts of two edges of a triangle of the base with one start give a lift of the third. -/
theorem exists_third_lift (G : K ⊗ Δ[2] ⟶ B) (H₁ H₂ : K ⊗ Δ[1] ⟶ Y)
    (h₁ : H₁ ≫ q = (K ◁ stdSimplex.δ 2) ≫ G) (h₂ : H₂ ≫ q = (K ◁ stdSimplex.δ 1) ≫ G)
    (h₀ : ι₀ ≫ H₁ = ι₀ ≫ H₂) :
    ∃ H : K ⊗ Δ[1] ⟶ Y, ι₀ ≫ H = ι₁ ≫ H₁ ∧ ι₁ ≫ H = ι₁ ≫ H₂ ∧
      H ≫ q = (K ◁ stdSimplex.δ 0) ≫ G := by
  obtain ⟨L, hL, hL₁, hL₂⟩ := hq.exists_triangle_lift₀ G H₁ H₂ h₁ h₂ h₀
  refine ⟨(K ◁ stdSimplex.δ 0) ≫ L, ?_, ?_, by rw [Category.assoc, hL]⟩
  · rw [← hL₁, ι₀_whiskerLeft_δ_triangleVertex_assoc, ι₁_whiskerLeft_δ_triangleVertex_assoc]
    rfl
  · rw [← hL₂, ι₁_whiskerLeft_δ_triangleVertex_assoc, ι₁_whiskerLeft_δ_triangleVertex_assoc]
    rfl

end leftFibrations

/-- A family over `a` is vertically homotopic to itself. -/
theorem VerticallyHomotopic.refl (h : z ≫ q = a) : VerticallyHomotopic q a z z :=
  ⟨fst _ _ ≫ z, by rw [ι₀_fst_assoc], by rw [ι₁_fst_assoc], by rw [Category.assoc, h]⟩

/-- Vertical homotopy is symmetric. -/
theorem VerticallyHomotopic.symm (hq : leftFibrations q) (h : VerticallyHomotopic q a z z') :
    VerticallyHomotopic q a z' z := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  have hz : z ≫ q = a := by rw [← h₀, Category.assoc, hH, ι₀_fst_assoc]
  obtain ⟨H', h₀', h₁', hH'⟩ := hq.exists_third_lift (fst _ _ ≫ a) H (fst _ _ ≫ z)
    (by rw [hH, whiskerLeft_fst_assoc]) (by rw [Category.assoc, hz, whiskerLeft_fst_assoc])
    (by rw [h₀, ι₀_fst_assoc])
  exact ⟨H', h₀'.trans h₁, by rw [h₁', ι₁_fst_assoc], by rw [hH', whiskerLeft_fst_assoc]⟩

/-- Vertical homotopy is transitive. -/
theorem VerticallyHomotopic.trans (hq : leftFibrations q) (h : VerticallyHomotopic q a z z')
    (h' : VerticallyHomotopic q a z' z'') : VerticallyHomotopic q a z z'' := by
  obtain ⟨H, h₀, h₁, hH⟩ := h.symm hq
  obtain ⟨H', h₀', h₁', hH'⟩ := h'
  obtain ⟨F, hF₀, hF₁, hF⟩ := hq.exists_third_lift (fst _ _ ≫ a) H H'
    (by rw [hH, whiskerLeft_fst_assoc]) (by rw [hH', whiskerLeft_fst_assoc])
    (by rw [h₀, h₀'])
  exact ⟨F, hF₀.trans h₁, hF₁.trans h₁', by rw [hF, whiskerLeft_fst_assoc]⟩

/-- A map over the base keeps vertical homotopy. -/
theorem VerticallyHomotopic.map (h : VerticallyHomotopic q a z z') {s : Y ⟶ Y'} (hs : s ≫ q' = q) :
    VerticallyHomotopic q' a (z ≫ s) (z' ≫ s) := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  exact ⟨H ≫ s, by rw [← Category.assoc, h₀], by rw [← Category.assoc, h₁],
    by rw [Category.assoc, hs, hH]⟩

/-- A map over the base keeps transports. -/
theorem TransportsTo.map (h : TransportsTo q η z z') {s : Y ⟶ Y'} (hs : s ≫ q' = q) :
    TransportsTo q' η (z ≫ s) (z' ≫ s) := by
  obtain ⟨H, h₀, hH, hv⟩ := h
  exact ⟨H ≫ s, by rw [← Category.assoc, h₀], by rw [Category.assoc, hs, hH],
    by simpa only [Category.assoc] using hv.map hs⟩

/-- A lift transports its start to its end. -/
theorem TransportsTo.of_lift (H : K ⊗ Δ[1] ⟶ Y) (hH : H ≫ q = η) :
    TransportsTo q η (ι₀ ≫ H) (ι₁ ≫ H) :=
  ⟨H, rfl, hH, .refl (by rw [Category.assoc, hH])⟩

variable (hq : leftFibrations q)
include hq

/-- Two transports of one family are vertically homotopic. -/
theorem TransportsTo.unique (h₁ : TransportsTo q η z z₁) (h₂ : TransportsTo q η z z₂) :
    VerticallyHomotopic q (ι₁ ≫ η) z₁ z₂ := by
  obtain ⟨H₁, hs₁, hH₁, hv₁⟩ := h₁
  obtain ⟨H₂, hs₂, hH₂, hv₂⟩ := h₂
  obtain ⟨H, h₀, h₁', hH⟩ := hq.exists_third_lift ((K ◁ stdSimplex.σ 1) ≫ η) H₁ H₂
    (by rw [hH₁, ← MonoidalCategory.whiskerLeft_comp_assoc, stdSimplex.δ_comp_σ_succ'
      (by decide), MonoidalCategory.whiskerLeft_id, Category.id_comp])
    (by rw [hH₂, ← MonoidalCategory.whiskerLeft_comp_assoc, stdSimplex.δ_comp_σ_self'
      (by decide), MonoidalCategory.whiskerLeft_id, Category.id_comp])
    (hs₁.trans hs₂.symm)
  refine (hv₁.symm hq).trans hq (VerticallyHomotopic.trans hq ⟨H, h₀, h₁', ?_⟩ hv₂)
  rw [hH, ← MonoidalCategory.whiskerLeft_comp_assoc, ← Category.assoc]
  congr 1
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  rw [whiskerLeft_snd, Category.assoc, ι₁_snd, comp_const]
  apply congrArg (snd K _ ≫ ·) (SSet.yonedaEquiv.injective ?_) |>.trans (comp_const _ _)
  apply stdSimplex.objEquiv.injective
  ext i
  fin_cases i <;> rfl

/-- A family vertically homotopic to the start has the same transports. -/
theorem TransportsTo.of_start (hz : VerticallyHomotopic q (ι₀ ≫ η) z z')
    (h : TransportsTo q η z' z₁) : TransportsTo q η z z₁ := by
  obtain ⟨W, hW₀, hW₁, hW⟩ := hz
  obtain ⟨H, h₀, hH⟩ := hq.exists_lift_from_zero η z
    (by rw [← hW₀, Category.assoc, hW, ι₀_fst_assoc])
  obtain ⟨H', h₀', h₁', hH'⟩ := hq.exists_third_lift ((K ◁ stdSimplex.σ 0) ≫ η) W H
    (by
      rw [hW, ← MonoidalCategory.whiskerLeft_comp_assoc, ← Category.assoc]
      congr 1
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      rw [whiskerLeft_snd, Category.assoc, ι₀_snd, comp_const]
      refine ((congrArg (snd K _ ≫ ·) (SSet.yonedaEquiv.injective ?_)).trans
        (comp_const _ _)).symm
      apply stdSimplex.objEquiv.injective
      ext i
      fin_cases i <;> rfl)
    (by rw [hH, ← MonoidalCategory.whiskerLeft_comp_assoc, stdSimplex.δ_comp_σ_succ'
      (by decide), MonoidalCategory.whiskerLeft_id, Category.id_comp])
    (hW₀.trans h₀.symm)
  have hz' : TransportsTo q η z' (ι₁ ≫ H) := by
    refine ⟨H', h₀'.trans hW₁, ?_, by rw [h₁']; exact .refl (by rw [Category.assoc, hH])⟩
    rw [hH', ← MonoidalCategory.whiskerLeft_comp_assoc, stdSimplex.δ_comp_σ_self'
      (by decide), MonoidalCategory.whiskerLeft_id, Category.id_comp]
  exact ⟨H, h₀, hH, hz'.unique hq h⟩

variable (G : K ⊗ Δ[2] ⟶ B)

/-- Transports along two edges of a triangle give one along the long edge. -/
theorem TransportsTo.comp (h₁ : TransportsTo q ((K ◁ stdSimplex.δ 2) ≫ G) z z₁)
    (h₂ : TransportsTo q ((K ◁ stdSimplex.δ 0) ≫ G) z₁ z₂) :
    TransportsTo q ((K ◁ stdSimplex.δ 1) ≫ G) z z₂ := by
  obtain ⟨H₁, hs₁, hH₁, hv₁⟩ := h₁
  obtain ⟨H₂, hs₂, hH₂⟩ := hq.exists_lift_from_zero ((K ◁ stdSimplex.δ 1) ≫ G) z (by
    rw [← hs₁, Category.assoc, hH₁, ι₀_whiskerLeft_δ_triangleVertex_assoc,
      ι₀_whiskerLeft_δ_triangleVertex_assoc]
    rfl)
  obtain ⟨H, h₀, h₁', hH⟩ := hq.exists_third_lift G H₁ H₂ hH₁ hH₂ (hs₁.trans hs₂.symm)
  have e : ι₁ ≫ (K ◁ stdSimplex.δ 2) ≫ G = ι₀ ≫ (K ◁ stdSimplex.δ 0) ≫ G := by
    rw [ι₀_whiskerLeft_δ_triangleVertex_assoc, ι₁_whiskerLeft_δ_triangleVertex_assoc]
    rfl
  have h₃ := (h₀ ▸ h₁' ▸ TransportsTo.of_lift H hH).unique hq
    (h₂.of_start hq (e ▸ hv₁))
  refine ⟨H₂, hs₂, hH₂, ?_⟩
  have e' : ι₁ ≫ (K ◁ stdSimplex.δ 1) ≫ G = ι₁ ≫ (K ◁ stdSimplex.δ 0) ≫ G := by
    rw [ι₁_whiskerLeft_δ_triangleVertex_assoc, ι₁_whiskerLeft_δ_triangleVertex_assoc]
    rfl
  rwa [e']

/-- Transports along the first and long edges of a triangle give one along the last edge. -/
theorem TransportsTo.cancel (h₁ : TransportsTo q ((K ◁ stdSimplex.δ 2) ≫ G) z z₁)
    (h₂ : TransportsTo q ((K ◁ stdSimplex.δ 1) ≫ G) z z₂) :
    TransportsTo q ((K ◁ stdSimplex.δ 0) ≫ G) z₁ z₂ := by
  obtain ⟨H₁, hs₁, hH₁, hv₁⟩ := h₁
  obtain ⟨H₂, hs₂, hH₂, hv₂⟩ := h₂
  obtain ⟨H, h₀, h₁', hH⟩ := hq.exists_third_lift G H₁ H₂ hH₁ hH₂ (hs₁.trans hs₂.symm)
  have e : ι₁ ≫ (K ◁ stdSimplex.δ 2) ≫ G = ι₀ ≫ (K ◁ stdSimplex.δ 0) ≫ G := by
    rw [ι₀_whiskerLeft_δ_triangleVertex_assoc, ι₁_whiskerLeft_δ_triangleVertex_assoc]
    rfl
  have e' : ι₁ ≫ (K ◁ stdSimplex.δ 1) ≫ G = ι₁ ≫ (K ◁ stdSimplex.δ 0) ≫ G := by
    rw [ι₁_whiskerLeft_δ_triangleVertex_assoc, ι₁_whiskerLeft_δ_triangleVertex_assoc]
    rfl
  exact TransportsTo.of_start hq ((e ▸ hv₁).symm hq)
    ⟨H, h₀, hH, h₁'.symm ▸ e' ▸ hv₂⟩

omit G in
/-- A family vertically homotopic to the end is also a transport. -/
theorem TransportsTo.of_end (h : TransportsTo q η z z₁)
    (hz : VerticallyHomotopic q (ι₁ ≫ η) z₁ z₂) : TransportsTo q η z z₂ := by
  obtain ⟨H, h₀, hH, hv⟩ := h
  exact ⟨H, h₀, hH, VerticallyHomotopic.trans hq hv hz⟩

omit G in
/-- **Transports are natural**: a square of the base moves a transport along its first side to
one along the second, between the transports of its ends along the other two. -/
theorem TransportsTo.naturality (Φ : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ B) {z₁' : K ⟶ Y}
    (h : TransportsTo q (ι₀ ≫ Φ) z z') (h₁ : TransportsTo q (ι₀ ▷ Δ[1] ≫ Φ) z z₁)
    (h₁' : TransportsTo q (ι₁ ▷ Δ[1] ≫ Φ) z' z₁') :
    TransportsTo q (ι₁ ≫ Φ) z₁ z₁' := by
  obtain ⟨H, hs, hH, hv⟩ := h
  obtain ⟨L, hL₀, hL⟩ := hq.exists_lift_from_zero Φ H hH
  have e₀ : ι₀ ≫ ι₀ ▷ Δ[1] ≫ L = z := by rw [ι₀_comp_assoc, hL₀, hs]
  have e₁ : ι₀ ≫ ι₁ ▷ Δ[1] ≫ L = ι₁ ≫ H := by rw [ι₀_comp_assoc, hL₀]
  have a₀ : ι₀ ≫ ι₁ ≫ L = ι₁ ≫ ι₀ ▷ Δ[1] ≫ L := (ι₁_comp_assoc _ _).symm
  have a₁ : ι₁ ≫ ι₁ ≫ L = ι₁ ≫ ι₁ ▷ Δ[1] ≫ L := (ι₁_comp_assoc _ _).symm
  have t₀ : TransportsTo q (ι₀ ▷ Δ[1] ≫ Φ) z (ι₁ ≫ ι₀ ▷ Δ[1] ≫ L) :=
    e₀ ▸ .of_lift (ι₀ ▷ Δ[1] ≫ L) (by rw [Category.assoc, hL])
  have t₁ : TransportsTo q (ι₁ ▷ Δ[1] ≫ Φ) (ι₁ ≫ H) (ι₁ ≫ ι₁ ▷ Δ[1] ≫ L) :=
    e₁ ▸ .of_lift (ι₁ ▷ Δ[1] ≫ L) (by rw [Category.assoc, hL])
  have t : TransportsTo q (ι₁ ≫ Φ) (ι₁ ≫ ι₀ ▷ Δ[1] ≫ L) (ι₁ ≫ ι₁ ▷ Δ[1] ≫ L) := by
    rw [← a₀, ← a₁]
    exact .of_lift (ι₁ ≫ L) (by rw [Category.assoc, hL])
  have hb : VerticallyHomotopic q (ι₁ ≫ ι₁ ▷ Δ[1] ≫ Φ) (ι₁ ≫ ι₁ ▷ Δ[1] ≫ L) z₁' :=
    t₁.unique hq (TransportsTo.of_start hq (by rw [ι₀_comp_assoc]; exact hv) h₁')
  refine TransportsTo.of_start hq ?_ (TransportsTo.of_end hq t ?_)
  · rw [show ι₀ ≫ ι₁ ≫ Φ = ι₁ ≫ ι₀ ▷ Δ[1] ≫ Φ from (ι₁_comp_assoc _ _).symm]
    exact (h₁.unique hq t₀)
  · rw [show ι₁ ≫ ι₁ ≫ Φ = ι₁ ≫ ι₁ ▷ Δ[1] ≫ Φ from (ι₁_comp_assoc _ _).symm]
    exact hb

/-- A transport along a constant homotopy is a vertical homotopy. -/
theorem TransportsTo.verticallyHomotopic (h : TransportsTo q (fst _ _ ≫ a) z z') :
    VerticallyHomotopic q a z z' := by
  obtain ⟨H, h₀, hH, hv⟩ := h
  rw [ι₁_fst_assoc] at hv
  exact VerticallyHomotopic.trans hq ⟨H, h₀, rfl, hH⟩ hv

end SSet
