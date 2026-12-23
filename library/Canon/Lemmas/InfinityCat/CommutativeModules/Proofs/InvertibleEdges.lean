import Canon.Lemmas.InfinityCat.CatElements.StageExtension
import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.InvertibleTransformation
import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.InvertibleValues
import Canon.Lemmas.InfinityCat.InnerFibrationInverse

/-!
# Edges of modules with invertible values are invertible

An edge of modules over an invertible edge of algebras and an identity of pointed sets whose
values are all invertible is itself invertible: continued along the inverse edge of algebras, the
composites lie over identities, where invertibility is detected on values.

## Main results

* `InfinityCat.commutativeModules.isInvertibleEdge_of_invertible_values`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat.commutativeModules

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}

/-- All values of an edge of modules are invertible. -/
def EdgeHasInvertibleValues (e : (commutativeModules q) _⦋1⦌) : Prop :=
  ∀ (s : semiInertArrows.{u} _⦋0⦌)
    (hs : SSet.yonedaEquiv.symm e ≫ toFinPointed q = SSet.const s ≫ semiInertArrows.source),
    C.IsInvertibleEdge
      (SSet.yonedaEquiv (valueMap q (SSet.yonedaEquiv.symm e) (SSet.const s) hs))

/-- The components of a homotopy with invertible values have invertible values. -/
theorem HasInvertibleValues.component {K : SSet.{u}} {h : K ⊗ Δ[1] ⟶ commutativeModules q}
    (hh : HasInvertibleValues h) (k : K _⦋0⦌) :
    EdgeHasInvertibleValues (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)) := by
  intro s hs
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = SSet.yonedaEquiv.symm
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)) := ⟨_, rfl⟩
  have e : φ = lift (SSet.const k) (𝟙 Δ[1]) ≫ h := hφ.trans (Equiv.symm_apply_apply _ _)
  subst e
  revert hs
  rw [← hφ]
  exact hh k s

/-- The values of a face at a constant semi-inert map are the face of the values. -/
theorem δ_valueMap (i : Fin 3) (ρ : (commutativeModules q) _⦋2⦌) (s : semiInertArrows.{u} _⦋0⦌)
    (hs : SSet.yonedaEquiv.symm ρ ≫ toFinPointed q = SSet.const s ≫ semiInertArrows.source)
    (ha : SSet.yonedaEquiv.symm ((commutativeModules q).δ i ρ) ≫ toFinPointed q =
      SSet.const s ≫ semiInertArrows.source) :
    C.δ i (SSet.yonedaEquiv (valueMap q (SSet.yonedaEquiv.symm ρ) (SSet.const s) hs)) =
      SSet.yonedaEquiv (valueMap q (SSet.yonedaEquiv.symm ((commutativeModules q).δ i ρ))
        (SSet.const s) ha) := by
  have e : SSet.stdSimplex.δ i ≫ valueMap q (SSet.yonedaEquiv.symm ρ) (SSet.const s) hs =
      valueMap q (SSet.yonedaEquiv.symm ((commutativeModules q).δ i ρ)) (SSet.const s) ha :=
    SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦
      value_congr (ConcreteCategory.congr_hom (NatTrans.congr_app
        (InfinityCat.yonedaEquiv_symm_δ i ρ) d) z)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (comp_const (SSet.stdSimplex.δ i) s) d) z) _
  rw [← e]
  refine SSet.yonedaEquiv.symm.injective ?_
  rw [← InfinityCat.yonedaEquiv_symm_δ, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- An edge with invertible values continues along an inverse edge of algebras with an invertible
composite. -/
theorem exists_comp_invertible [IsSymmetricMonoidal q]
    {A B : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌} {f : Edge A B} {g : Edge B A}
    (σ : Edge.CompStruct f g (Edge.id A))
    (hg : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).IsInvertibleEdge g.edge) {n : ℕ}
    {x y : (commutativeModules q) _⦋0⦌} (e : Edge x y) (hea : (toAlgebras q).app _ e.edge = f.edge)
    (hep : (toFinPointed q).app _ e.edge = NFin.{u}.σ 0 (NFin.pt n))
    (hev : EdgeHasInvertibleValues e.edge) :
    ∃ (z : (commutativeModules q) _⦋0⦌) (e' : Edge y z),
      (toAlgebras q).app _ e'.edge = g.edge ∧
        (toFinPointed q).app _ e'.edge = NFin.{u}.σ 0 (NFin.pt n) ∧
        EdgeHasInvertibleValues e'.edge ∧
        IsIso (HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk e'.toTruncated) := by
  have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory C := quasicategory_of_innerFibration q
  have := innerFibration_proj q
  have : Quasicategory (commutativeModules q) := quasicategory_commutativeModules q
  obtain ⟨φ, hφa, hφp, hφ₀, hφv⟩ := exists_transformation_of_invertible g hg
  have hy : (toAlgebras q).app _ y = B := by
    rw [← e.tgt_eq, δ_naturality_apply, hea, f.tgt_eq]
  have hyp : (toFinPointed q).app _ y = NFin.pt n := by
    rw [← e.tgt_eq, δ_naturality_apply, hep]
    exact δ_comp_σ_self_apply (0 : Fin 1) _
  let y' : (commutativeModulesOver q B : SSet.{u}) _⦋0⦌ :=
    ⟨y, (vertex_mem_fibre_iff _ _ _).2 hy⟩
  let κ : Δ[1] ⟶ commutativeModules q := lift (SSet.const y') (𝟙 Δ[1]) ≫ φ
  have hκa : κ ≫ toAlgebras q = SSet.yonedaEquiv.symm g.edge := by
    rw [Category.assoc, hφa, lift_snd_assoc, Category.id_comp]
  have hκp : κ ≫ toFinPointed q = SSet.const (NFin.pt n) := by
    rw [Category.assoc, hφp, lift_fst_assoc, const_comp]
    exact congrArg SSet.const hyp
  have hκ₀ : (commutativeModules q).δ 1 (SSet.yonedaEquiv κ) = y := by
    refine (δ_naturality_apply κ (1 : Fin 2) _).symm.trans ?_
    refine Eq.trans ?_ (congrArg
      (fun h : (commutativeModulesOver q B : SSet.{u}) ⟶ commutativeModules q ↦ h.app _ y') hφ₀)
    refine congrArg (φ.app _) (Prod.ext ?_ ?_)
    · exact ConcreteCategory.congr_hom ((congrArg (commutativeModulesOver q B : SSet.{u}).map
        (Quiver.Hom.unop_inj (Subsingleton.elim _ _))).trans (CategoryTheory.Functor.map_id _ _)) y'
    · exact SSet.stdSimplex.ext _ _ fun i ↦ by fin_cases i; rfl
  let e' : Edge y ((commutativeModules q).δ 0 (SSet.yonedaEquiv κ)) :=
    Edge.mk (SSet.yonedaEquiv κ) hκ₀ rfl
  have he'p : (toFinPointed q).app _ e'.edge = NFin.{u}.σ 0 (NFin.pt n) := by
    change (toFinPointed q).app _ (SSet.yonedaEquiv κ) = _
    rw [← SSet.yonedaEquiv_comp, hκp]
    exact const_app_one (A := (Δ[1] : SSet.{u})) (NFin.pt n) (SSet.yonedaEquiv (𝟙 _))
  have he'a : (toAlgebras q).app _ e'.edge = g.edge := by
    change (toAlgebras q).app _ (SSet.yonedaEquiv κ) = _
    rw [← SSet.yonedaEquiv_comp, hκa, Equiv.apply_symm_apply]
  refine ⟨_, e', he'a, he'p, hφv.component y', ?_⟩
  let S : SSet.{u} := (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) ⊗ NFin.{u}
  let T : NFin.{u} _⦋2⦌ := (SSet.const (NFin.pt n) : (Δ[2] : SSet.{u}) ⟶ _).app _
    (stdSimplex.objEquiv.symm (𝟙 _))
  have hT : ∀ i, NFin.{u}.δ i T = NFin.{u}.σ 0 (NFin.pt n) := fun i ↦
    ((δ_naturality_apply (SSet.const (NFin.pt n) : (Δ[2] : SSet.{u}) ⟶ _) i _).symm).trans
      (const_app_one (A := (Δ[2] : SSet.{u})) _ _)
  obtain ⟨ρ, hρ₂, hρ₀, hρ⟩ := exists_triangle_over (q := proj q) e.edge e'.edge
    (e.tgt_eq.trans hκ₀.symm) ((σ.simplex, T) : S _⦋2⦌)
    (Prod.ext (σ.d₂.trans hea.symm) ((hT 2).trans hep.symm))
    (Prod.ext (σ.d₀.trans he'a.symm) ((hT 0).trans he'p.symm))
  let l : Edge x ((commutativeModules q).δ 0 (SSet.yonedaEquiv κ)) :=
    Edge.mk ((commutativeModules q).δ 1 ρ)
      (by rw [← e.src_eq, ← hρ₂]; exact (δ_comp_δ_self_apply (i := (1 : Fin 2)) ρ))
      (by rw [show SSet.yonedaEquiv κ = e'.edge from rfl, ← hρ₀]
          exact δ_comp_δ_self_apply (i := (0 : Fin 2)) ρ |>.symm)
  let cs : Edge.CompStruct e e' l := Edge.CompStruct.mk ρ hρ₂ hρ₀ rfl
  rw [HomotopyCategory.homMk_comp_homMk cs.toTruncated, ← SSet.isInvertibleEdge_iff_isIso_homMk,
    ← SSet.yonedaEquiv.apply_symm_apply l.edge]
  have hla : SSet.yonedaEquiv.symm l.edge ≫ toAlgebras q = SSet.const A := by
    refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
    rw [Equiv.apply_symm_apply]
    exact (δ_naturality_apply (toAlgebras q) 1 ρ).trans
      (((congrArg (fun w ↦ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).δ 1 w.1) hρ).trans
        σ.d₁).trans (const_app_one (A := (Δ[1] : SSet.{u})) A (SSet.yonedaEquiv (𝟙 _))).symm)
  have hlp : SSet.yonedaEquiv.symm l.edge ≫ toFinPointed q = SSet.const (NFin.pt n) := by
    refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
    rw [Equiv.apply_symm_apply]
    exact (δ_naturality_apply (toFinPointed q) 1 ρ).trans
      (((congrArg (fun w ↦ NFin.{u}.δ 1 w.2) hρ).trans (hT 1)).trans
        (const_app_one (A := (Δ[1] : SSet.{u})) (NFin.pt n) (SSet.yonedaEquiv (𝟙 _))).symm)
  refine isInvertibleEdge_of_values _ hla hlp fun s hs ↦ ?_
  have hs' : SSet.yonedaEquiv.symm ρ ≫ toFinPointed q = SSet.const s ≫ semiInertArrows.source := by
    have h₀ : (semiInertArrows.source).app _ s = NFin.pt n := by
      rw [hlp, const_comp] at hs
      have h := congrArg (fun ξ : Δ[1] ⟶ NFin.{u} ↦
        SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ ξ)) hs
      simpa only [comp_const, SSet.yonedaEquiv_const] using h.symm
    rw [const_comp, h₀]
    refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
    rw [Equiv.apply_symm_apply]
    exact congrArg Prod.snd hρ
  let V : Δ[2] ⟶ C := valueMap q (SSet.yonedaEquiv.symm ρ) (SSet.const s) hs'
  have face : ∀ (i : Fin 3) (a : (commutativeModules q) _⦋1⦌) ha,
      (commutativeModules q).δ i ρ = a → C.δ i (SSet.yonedaEquiv V) =
          SSet.yonedaEquiv (valueMap q (SSet.yonedaEquiv.symm a) (SSet.const s) ha) := by
    rintro i _ ha rfl
    exact δ_valueMap i ρ s hs' ha
  have hd : ∀ (i : Fin 3) (a : (commutativeModules q) _⦋1⦌), (commutativeModules q).δ i ρ = a →
      SSet.yonedaEquiv.symm a ≫ toFinPointed q = SSet.const s ≫ semiInertArrows.source := by
    rintro i _ rfl
    rw [← InfinityCat.yonedaEquiv_symm_δ, Category.assoc, hs', const_comp, comp_const,
      const_comp]
  exact Eq.mp (congrArg C.IsInvertibleEdge (face 1 _ hs rfl))
    (isInvertibleEdge_δ_one (SSet.yonedaEquiv V)
      ((face 2 _ (hd 2 _ hρ₂) hρ₂).symm ▸ hev s _)
      ((face 0 _ (hd 0 _ hρ₀) hρ₀).symm ▸ hφv.component y' s _))

/-- **An edge with invertible values over an invertible edge of algebras is invertible.** -/
theorem isInvertibleEdge_of_invertible_values [IsSymmetricMonoidal q] {n : ℕ}
    (e : (commutativeModules q) _⦋1⦌)
    (hea : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).IsInvertibleEdge ((toAlgebras q).app _ e))
    (hep : (toFinPointed q).app _ e = NFin.{u}.σ 0 (NFin.pt n))
    (hev : EdgeHasInvertibleValues e) : (commutativeModules q).IsInvertibleEdge e := by
  have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory (commutativeModules q) := quasicategory_commutativeModules q
  obtain ⟨I⟩ := hea
  have hf : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).IsInvertibleEdge I.inv.edge :=
    ⟨(show I.inv.InvStruct from ⟨_, I.invHomId, I.homInvId⟩).ofEq rfl⟩
  obtain ⟨z, e', h'a, h'p, h'v, hi⟩ := exists_comp_invertible I.homInvId hf (Edge.mk' e) rfl hep hev
  obtain ⟨w, e'', -, -, -, hi'⟩ := exists_comp_invertible I.invHomId ⟨I⟩ e' h'a h'p h'v
  rw [← show (Edge.mk' e).edge = e from rfl, SSet.isInvertibleEdge_iff_isIso_homMk]
  set a := HomotopyCategory.homMk (Edge.mk' e).toTruncated
  set b := HomotopyCategory.homMk e'.toTruncated
  set c := HomotopyCategory.homMk e''.toTruncated
  have : IsSplitEpi b := IsSplitEpi.mk' ⟨inv (a ≫ b) ≫ a, by rw [Category.assoc, IsIso.inv_hom_id]⟩
  have : IsSplitMono b := IsSplitMono.mk' ⟨c ≫ inv (b ≫ c), by rw [← Category.assoc, IsIso.hom_inv_id]⟩
  have : IsIso b := isIso_of_mono_of_isSplitEpi b
  exact IsIso.of_isIso_comp_right a b

end InfinityCat.commutativeModules
