import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.InfinityCat.CartesianEdgeDual
import Canon.Lemmas.InfinityCat.CoCartesianClasses
import Canon.Lemmas.InfinityCat.ColimitInterchange

/-!
# Universal arrows from coCartesian edges

Let `p : X ⟶ S` be an inner fibration and `U` a functor between the fibres over the ends of an edge
`ε : s ⟶ t`, given by Cartesian edges `U y ⟶ y` over `ε`.  A coCartesian edge `x ⟶ d` over `ε`
factors through an edge `x ⟶ U d` of the fibre over `s`.  In the homotopy categories of the fibres
this is a universal arrow to `U`.

Compare Lurie, *Higher topos theory*, Section 5.2.2.

## Main results

* `InfinityCat.isUniversalArrowTo_of_isCoCartesianEdge`: the universal arrow.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {X S : SSet.{u}} {p : X ⟶ S}

section Faces

variable [InnerFibration p] {A B : X _⦋2⦌} (h₁₂ : X.δ 2 B = X.δ 0 A) (τ : S _⦋3⦌)
  (hτ₀ : S.δ 0 τ = p.app _ B) (hτ₃ : S.δ 3 τ = p.app _ A)

include h₁₂ hτ₀ hτ₃

/-- The face with vertices `0 2 3` of a tetrahedron, from the other ones. -/
theorem exists_face_one {D : X _⦋2⦌} (h₁₃ : X.δ 1 B = X.δ 0 D) (h₀₁ : X.δ 2 D = X.δ 2 A)
    (hτ₂ : S.δ 2 τ = p.app _ D) :
    ∃ C : X _⦋2⦌, X.δ 2 C = X.δ 1 A ∧ X.δ 0 C = X.δ 0 B ∧ X.δ 1 C = X.δ 1 D ∧
      p.app _ C = S.δ 1 τ := by
  obtain ⟨ρ, rfl, rfl, rfl, rfl⟩ := exists_tetrahedron_over₁ p B D A h₁₂ h₁₃ h₀₁ τ hτ₀ hτ₂ hτ₃
  exact ⟨X.δ 1 ρ, (δ_comp_δ_apply (i := (1 : Fin 3)) (j := 2) (by decide) ρ).symm,
    δ_comp_δ_apply (i := (0 : Fin 3)) (j := 0) le_rfl ρ,
    (δ_comp_δ_apply (i := (1 : Fin 3)) (j := 1) le_rfl ρ).symm, δ_naturality_apply p 1 ρ⟩

/-- The face with vertices `0 1 3` of a tetrahedron, from the other ones. -/
theorem exists_face_two {C : X _⦋2⦌} (h₂₃ : X.δ 0 B = X.δ 0 C) (h₀₂ : X.δ 2 C = X.δ 1 A)
    (hτ₁ : S.δ 1 τ = p.app _ C) :
    ∃ D : X _⦋2⦌, X.δ 2 D = X.δ 2 A ∧ X.δ 0 D = X.δ 1 B ∧ X.δ 1 D = X.δ 1 C ∧
      p.app _ D = S.δ 2 τ := by
  obtain ⟨ρ, rfl, rfl, rfl, rfl⟩ := exists_tetrahedron_over₂ p B C A h₀₂ h₁₂ h₂₃ τ hτ₀ hτ₁ hτ₃
  exact ⟨X.δ 2 ρ, (δ_comp_δ_apply (i := (2 : Fin 3)) (j := 2) le_rfl ρ).symm,
    δ_comp_δ_apply (i := (0 : Fin 3)) (j := 1) (by decide) ρ,
    δ_comp_δ_apply (i := (1 : Fin 3)) (j := 1) le_rfl ρ, δ_naturality_apply p 2 ρ⟩

end Faces

/-- A homotopy, evaluated at an edge, is a square: two triangles with one diagonal. -/
theorem exists_square_of_homotopy {K : SSet.{u}} (P : K ⊗ Δ[1] ⟶ X) {f : Δ[1] ⟶ S}
    (hP : P ≫ p = snd _ _ ≫ f) {a b : K _⦋0⦌} (g : Edge a b) :
    ∃ B₀ B₁ : X _⦋2⦌, X.δ 2 B₀ = (ι₀ ≫ P).app _ g.edge ∧
      X.δ 0 B₀ = SSet.yonedaEquiv (lift (SSet.const b) (𝟙 Δ[1]) ≫ P) ∧
      X.δ 2 B₁ = SSet.yonedaEquiv (lift (SSet.const a) (𝟙 Δ[1]) ≫ P) ∧
      X.δ 0 B₁ = (ι₁ ≫ P).app _ g.edge ∧ X.δ 1 B₀ = X.δ 1 B₁ ∧
      p.app _ B₀ = S.σ 0 (SSet.yonedaEquiv f) ∧ p.app _ B₁ = S.σ 1 (SSet.yonedaEquiv f) := by
  let ω : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 _)
  have hp : ∀ {n} (z : (K ⊗ Δ[1] : SSet.{u}) _⦋n⦌), p.app _ (P.app _ z) = f.app _ z.2 := fun z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hP _) z
  let z₀ : (K ⊗ Δ[1] : SSet.{u}) _⦋2⦌ := (K.σ 1 g.edge, (Δ[1] : SSet.{u}).σ 0 ω)
  let z₁ : (K ⊗ Δ[1] : SSet.{u}) _⦋2⦌ := (K.σ 0 g.edge, (Δ[1] : SSet.{u}).σ 1 ω)
  have hδ : ∀ (i : Fin 3) (z : (K ⊗ Δ[1] : SSet.{u}) _⦋2⦌) {w : (K ⊗ Δ[1] : SSet.{u}) _⦋1⦌},
      K.δ i z.1 = w.1 → (Δ[1] : SSet.{u}).δ i z.2 = w.2 → X.δ i (P.app _ z) = P.app _ w :=
    fun i z w h₁ h₂ => (δ_naturality_apply P i z).symm.trans (congrArg (P.app _) (Prod.ext h₁ h₂))
  have hc : ∀ k : K _⦋0⦌, K.σ 0 k = (SSet.const k : Δ[1] ⟶ K).app _ ω := fun k =>
    congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => K.map r.op k) (Subsingleton.elim _ _)
  refine ⟨P.app _ z₀, P.app _ z₁, hδ 2 z₀ (δ_comp_σ_succ_apply 1 _) ?_,
    hδ 0 z₀ ?_ (δ_comp_σ_self_apply 0 _), hδ 2 z₁ ?_ (δ_comp_σ_succ_apply 1 _),
    hδ 0 z₁ (δ_comp_σ_self_apply 0 _) ?_,
    (hδ 1 z₀ (w := (g.edge, ω)) (δ_comp_σ_self_apply 1 _) (δ_comp_σ_succ_apply 0 _)).trans
      (hδ 1 z₁ (w := (g.edge, ω)) (δ_comp_σ_succ_apply 0 _) (δ_comp_σ_self_apply 1 _)).symm,
    (hp _).trans (σ_naturality_apply f 0 ω), (hp _).trans (σ_naturality_apply f 1 ω)⟩
  · exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
  · exact (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans
      ((congrArg (K.σ 0) g.tgt_eq).trans (hc b))
  · exact (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _).trans
      ((congrArg (K.σ 0) g.src_eq).trans (hc a))
  · exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl

/-- The faces of the tetrahedron on an edge with both ends doubled. -/
theorem faces_doubled (r : S _⦋1⦌) :
    S.δ 0 (S.σ 2 (S.σ 0 r)) = S.σ 1 r ∧ S.δ 1 (S.σ 2 (S.σ 0 r)) = S.σ 1 r ∧
      S.δ 2 (S.σ 2 (S.σ 0 r)) = S.σ 0 r ∧ S.δ 3 (S.σ 2 (S.σ 0 r)) = S.σ 0 r :=
  ⟨(δ_comp_σ_of_le_apply (i := (0 : Fin 3)) (j := (1 : Fin 2)) (Fin.zero_le _) _).trans
    (congrArg (S.σ 1) (δ_comp_σ_self_apply 0 _)),
  (δ_comp_σ_of_le_apply (i := (1 : Fin 3)) (j := (1 : Fin 2)) le_rfl _).trans
    (congrArg (S.σ 1) (δ_comp_σ_succ_apply 0 _)),
  δ_comp_σ_self_apply 2 _, δ_comp_σ_succ_apply 2 _⟩

/-- The faces of the tetrahedron on an edge with its source tripled. -/
theorem faces_tripled (r : S _⦋1⦌) :
    S.δ 0 (S.σ 0 (S.σ 0 r)) = S.σ 0 r ∧ S.δ 1 (S.σ 0 (S.σ 0 r)) = S.σ 0 r ∧
      S.δ 2 (S.σ 0 (S.σ 0 r)) = S.σ 0 r ∧ S.δ 3 (S.σ 0 (S.σ 0 r)) = S.σ 0 (S.σ 0 (S.δ 1 r)) :=
  ⟨δ_comp_σ_self_apply 0 _, δ_comp_σ_succ_apply 0 _,
  (δ_comp_σ_of_gt_apply (i := (1 : Fin 3)) (j := (0 : Fin 2)) (by decide) _).trans
    (congrArg (S.σ 0) (δ_comp_σ_succ_apply 0 _)),
  (δ_comp_σ_of_gt_apply (i := (2 : Fin 3)) (j := (0 : Fin 2)) (by decide) _).trans
    (congrArg (S.σ 0) (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _))⟩

section Transport

variable [InnerFibration p] {s t : S _⦋0⦌} {ε : Edge s t}
  {U : (fibre p t : SSet.{u}) ⟶ (fibre p s : SSet.{u})} {P : (fibre p t : SSet.{u}) ⊗ Δ[1] ⟶ X}
  (hP : P ≫ p = snd _ _ ≫ SSet.yonedaEquiv.symm ε.edge) (hP₀ : ι₀ ≫ P = U ≫ (fibre p s).ι)
  (hP₁ : ι₁ ≫ P = (fibre p t).ι) {x : (fibre p s : SSet.{u}) _⦋0⦌}
  {d y : (fibre p t : SSet.{u}) _⦋0⦌} {e : Edge x (U.app _ d)} {A : X _⦋2⦌}
  (hA₂ : X.δ 2 A = e.edge.1)
  (hA₀ : X.δ 0 A = SSet.yonedaEquiv (lift (SSet.const d) (𝟙 Δ[1]) ≫ P))
  (hA : p.app _ A = S.σ 0 ε.edge) {g : Edge d y} {w : Edge x (U.app _ y)}
  (k : Edge.CompStruct e (g.map U) w)

include hP hP₀ hP₁ hA₂ hA₀ hA k

/-- A triangle over `s t t` gives one over `s s t` with the same long side. -/
theorem exists_triangle_start {C : X _⦋2⦌} (hC₂ : X.δ 2 C = X.δ 1 A) (hC₀ : X.δ 0 C = g.edge.1)
    (hC : p.app _ C = S.σ 1 ε.edge) :
    ∃ D : X _⦋2⦌, X.δ 2 D = w.edge.1 ∧
      X.δ 0 D = SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ P) ∧ X.δ 1 D = X.δ 1 C ∧
        p.app _ D = S.σ 0 ε.edge := by
  obtain ⟨B₀, B₁, h₀₂, h₀₀, h₁₂, h₁₀, hd, h₀, h₁⟩ := exists_square_of_homotopy P hP g
  rw [Equiv.apply_symm_apply] at h₀ h₁
  rw [hP₀] at h₀₂
  rw [hP₁] at h₁₀
  obtain ⟨t₀, t₁, t₂, t₃⟩ := faces_doubled ε.edge
  obtain ⟨r₀, r₁, r₂, r₃⟩ := faces_tripled ε.edge
  obtain ⟨D, hD₂, hD₀, hD₁, hD⟩ := exists_face_two (h₁₂.trans hA₀.symm) _ (t₀.trans h₁.symm)
    (t₃.trans hA.symm) (h₁₀.trans hC₀.symm) hC₂ (t₁.trans hC.symm)
  have hk₀ : X.δ 0 k.simplex.1 = (g.map U).edge.1 := congrArg Subtype.val k.d₀
  have hk₂ : X.δ 2 k.simplex.1 = e.edge.1 := congrArg Subtype.val k.d₂
  have hk₁ : X.δ 1 k.simplex.1 = w.edge.1 := congrArg Subtype.val k.d₁
  obtain ⟨D', hD'₂, hD'₀, hD'₁, hD'⟩ := exists_face_one (p := p) (h₀₂.trans hk₀.symm) _
    (r₀.trans h₀.symm) (r₃.trans ((congrArg (fun z => S.σ 0 (S.σ 0 z)) ε.src_eq).trans
      (app_two_simplex_of_fibre k.simplex).2.symm)) (hd.trans hD₀.symm)
    (hD₂.trans (hA₂.trans hk₂.symm)) (r₂.trans (t₂.symm.trans hD.symm))
  exact ⟨D', hD'₂.trans hk₁, hD'₀.trans h₀₀, hD'₁.trans hD₁, hD'.trans r₁⟩

omit k in
/-- **A coCartesian edge gives a universal arrow**, in the homotopy categories of the fibres, to the
functor given by Cartesian edges. -/
theorem isUniversalArrowTo_of_isCoCartesianEdge [Quasicategory S]
    (hPc : ∀ y, SSet.IsCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ P)))
    (hA₁ : IsCoCartesianEdge p (X.δ 1 A)) :
    Functor.IsUniversalArrowTo (hoFunctor.map U).toFunctor (M := hoObj x) (N := hoObj d)
      (HomotopyCategory.homMk e.toTruncated) := by
  have := quasicategory_fibre p s
  have := quasicategory_fibre p t
  intro W
  obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective W
  have hd : X.δ 0 (X.δ 1 A) = d.1 :=
    (δ_comp_δ_apply (S := X) (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl A).trans
      ((congrArg (X.δ 0) hA₀).trans (MapEdge.component P hP₀ hP₁ d).tgt_eq)
  have hx : X.δ 1 (X.δ 1 A) = x.1 :=
    (δ_comp_δ_apply (S := X) (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl A).symm.trans
      ((congrArg (X.δ 1) hA₂).trans (congrArg Subtype.val e.src_eq))
  have hp : p.app _ (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ P)) = ε.edge := by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hP, lift_snd_assoc, Category.id_comp,
      Equiv.apply_symm_apply]
  have hc : p.app _ (X.δ 1 A) = ε.edge :=
    (δ_naturality_apply p 1 A).trans ((congrArg (S.δ 1) hA).trans (δ_comp_σ_succ_apply 0 _))
  let c : Edge x.1 d.1 := Edge.mk (X.δ 1 A) hx hd
  let b : Edge (U.app _ y).1 y.1 := MapEdge.component P hP₀ hP₁ y
  obtain ⟨Φ, hΦ⟩ := exists_equiv_fibre_hom_of_coCartesian_cartesian ε c b hA₁
    ((isCartesianEdge_iff_isCoCartesianEdge_op _).1 (hPc y)) hc hp
  refine (congrArg Function.Bijective (funext fun φ => ?_)).mpr Φ.symm.bijective
  obtain ⟨r, rfl⟩ := TwoCells.exists_homMk_eq φ
  obtain ⟨m, ⟨k⟩⟩ := exists_compStruct e (r.map U)
  refine ((TwoCells.nonempty_compStruct_iff e (r.map U) m).1 ⟨k⟩).trans (Φ.injective ?_)
  rw [Equiv.apply_symm_apply]
  obtain ⟨C, hC₂, hC₀, hC⟩ := exists_triangle_over p c.edge r.edge.1
    (hd.trans (congrArg Subtype.val r.src_eq).symm) (S.σ 1 ε.edge)
    ((δ_comp_σ_succ_apply 1 _).trans hc.symm)
    ((δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _).trans
      ((congrArg (S.σ 0) ε.tgt_eq).trans (app_edge_of_fibre r.edge).symm))
  obtain ⟨D, hD₂, hD₀, hD₁, hD⟩ := exists_triangle_start hP hP₀ hP₁ hA₂ hA₀ hA k hC₂ hC₀ hC
  exact hΦ m r (Edge.mk (X.δ 1 C)
      ((δ_comp_δ_apply (S := X) (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl C).symm.trans
        ((congrArg (X.δ 1) hC₂).trans hx))
      ((δ_comp_δ_apply (S := X) (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl C).trans
        ((congrArg (X.δ 0) hC₀).trans (congrArg Subtype.val r.tgt_eq))))
    ⟨Edge.CompStruct.mk D hD₂ hD₀ hD₁, hD⟩ ⟨Edge.CompStruct.mk C hC₂ hC₀ rfl, hC⟩

end Transport

end InfinityCat
