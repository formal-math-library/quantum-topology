import Canon.Lemmas.InfinityCat.CartesianEdgeDual
import Canon.Lemmas.InfinityCat.CoCartesianFactor
import Canon.Lemmas.InfinityCat.HomotopyIndexFibre
import Mathlib.CategoryTheory.FiberedCategory.Cartesian

/-!
# Cartesian edges in the homotopy category

For a map to a nerve a factorisation through a Cartesian edge over a given arrow is unique in the
homotopy category.  So when some Cartesian edge has the arrow and target of an edge whose class
is a Cartesian arrow, the two differ by an invertible edge and the latter is Cartesian too.

## Main results

* `InfinityCat.IsCartesianEdge.eq_of_comp_eq`: uniqueness of factorisations.
* `InfinityCat.isCartesianEdge_of_isCartesian_homMk`: Cartesian classes give Cartesian edges.
-/

universe v u

open CategoryTheory Simplicial Opposite SSet
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {X : SSet.{u}}

/-- The filler of a horn of last index with a Cartesian last edge. -/
theorem IsCartesianEdge.exists_three_simplex {S : SSet.{u}} {p : X ⟶ S} {e : X _⦋1⦌}
    (he : SSet.IsCartesianEdge p e) (σ₀ σ₁ σ₂ : X _⦋2⦌) (h₀ : X.δ 0 σ₀ = e)
    (h₁₀ : X.δ 0 σ₁ = X.δ 0 σ₀) (h₂₀ : X.δ 0 σ₂ = X.δ 1 σ₀) (h₂₁ : X.δ 1 σ₂ = X.δ 1 σ₁)
    (τ : S _⦋3⦌) (hτ₀ : S.δ 0 τ = p.app _ σ₀) (hτ₁ : S.δ 1 τ = p.app _ σ₁)
    (hτ₂ : S.δ 2 τ = p.app _ σ₂) :
    ∃ ρ : X _⦋3⦌, X.δ 0 ρ = σ₀ ∧ X.δ 1 ρ = σ₁ ∧ X.δ 2 ρ = σ₂ ∧ p.app _ ρ = τ := by
  rw [isCartesianEdge_iff_isCoCartesianEdge_op] at he
  obtain ⟨ρ, hρ₁, hρ₂, hρ₃, hρ⟩ := he.exists_three_simplex (opObjEquiv.symm σ₂)
    (opObjEquiv.symm σ₁) (opObjEquiv.symm σ₀)
    ((δ_opObjEquiv_symm σ₀ 2).trans (congrArg opObjEquiv.symm h₀))
    ((δ_opObjEquiv_symm σ₁ 2).trans
      ((congrArg opObjEquiv.symm h₁₀).trans (δ_opObjEquiv_symm σ₀ 2).symm))
    ((δ_opObjEquiv_symm σ₂ 2).trans
      ((congrArg opObjEquiv.symm h₂₀).trans (δ_opObjEquiv_symm σ₀ 1).symm))
    ((δ_opObjEquiv_symm σ₂ 1).trans
      ((congrArg opObjEquiv.symm h₂₁).trans (δ_opObjEquiv_symm σ₁ 1).symm))
    (opObjEquiv.symm τ)
    (by rw [op_δ, Equiv.apply_symm_apply]; exact congrArg opObjEquiv.symm hτ₂)
    (by rw [op_δ, Equiv.apply_symm_apply]; exact congrArg opObjEquiv.symm hτ₁)
    (by rw [op_δ, Equiv.apply_symm_apply]; exact congrArg opObjEquiv.symm hτ₀)
  rw [op_δ, Equiv.symm_apply_eq] at hρ₁ hρ₂ hρ₃
  exact ⟨opObjEquiv ρ, hρ₃.trans (opObjEquiv.apply_symm_apply _),
    hρ₂.trans (opObjEquiv.apply_symm_apply _), hρ₁.trans (opObjEquiv.apply_symm_apply _),
    (congrArg opObjEquiv hρ).trans (opObjEquiv.apply_symm_apply _)⟩

/-- An edge with the target of a Cartesian edge factors through it over any factorisation of its
image. -/
theorem IsCartesianEdge.exists_two_simplex {S : SSet.{u}} {p : X ⟶ S} {e : X _⦋1⦌}
    (he : SSet.IsCartesianEdge p e) (f : X _⦋1⦌) (h : X.δ 0 f = X.δ 0 e) (t : S _⦋2⦌)
    (ht₀ : S.δ 0 t = p.app _ e) (ht₁ : S.δ 1 t = p.app _ f) :
    ∃ σ : X _⦋2⦌, X.δ 0 σ = e ∧ X.δ 1 σ = f ∧ p.app _ σ = t := by
  rw [isCartesianEdge_iff_isCoCartesianEdge_op] at he
  obtain ⟨σ, hσ₂, hσ₁, hσ⟩ := he.exists_two_simplex (opObjEquiv.symm f)
    (by rw [op_δ, op_δ, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact congrArg opObjEquiv.symm h)
    (opObjEquiv.symm t)
    ((δ_opObjEquiv_symm t 2).trans (congrArg opObjEquiv.symm ht₀))
    ((δ_opObjEquiv_symm t 1).trans (congrArg opObjEquiv.symm ht₁))
  rw [op_δ, Equiv.symm_apply_eq] at hσ₁ hσ₂
  exact ⟨opObjEquiv σ, hσ₂.trans (opObjEquiv.apply_symm_apply _),
    hσ₁.trans (opObjEquiv.apply_symm_apply _),
    (congrArg opObjEquiv hσ).trans (opObjEquiv.apply_symm_apply _)⟩

end InfinityCat

namespace InfinityCat

variable {D : Type u} [Category.{v} D] {X : SSet.{max u v}} {p : X ⟶ nerve D} [Quasicategory X]

/-- A factorisation through a Cartesian edge over a given arrow is unique in the homotopy
category. -/
theorem IsCartesianEdge.eq_of_comp_eq {a b c : X _⦋0⦌} {e : Edge b c}
    (he : SSet.IsCartesianEdge p e.edge) {r r' : Edge a b} (hp : arrowBelow p r = arrowBelow p r')
    (h : HomotopyCategory.homMk r.toTruncated ≫ HomotopyCategory.homMk e.toTruncated =
      HomotopyCategory.homMk r'.toTruncated ≫ HomotopyCategory.homMk e.toTruncated) :
    HomotopyCategory.homMk r.toTruncated = HomotopyCategory.homMk r'.toTruncated := by
  obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk r.toTruncated ≫ HomotopyCategory.homMk e.toTruncated)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff r e f).2 hf.symm
  obtain ⟨s'⟩ := (TwoCells.nonempty_compStruct_iff r' e f).2 (h.symm.trans hf.symm)
  have hs : p.app _ s'.simplex = p.app _ s.simplex := by
    refine nerve_ext_two ?_ ?_
    · rw [← δ_naturality_apply, ← δ_naturality_apply, s.d₂, s'.d₂]
      exact (app_edge_eq_of_arrowBelow_eq hp).symm
    · rw [← δ_naturality_apply, ← δ_naturality_apply, s.d₀, s'.d₀]
  obtain ⟨ρ, hρ₀, hρ₁, hρ₂, -⟩ := IsCartesianEdge.exists_three_simplex he s.simplex s'.simplex
    (X.σ 0 f.edge) s.d₀ (s'.d₀.trans s.d₀.symm) ((δ_comp_σ_self_apply 0 _).trans s.d₁.symm)
    ((δ_comp_σ_succ_apply 0 _).trans s'.d₁.symm) ((nerve D).σ 0 (p.app _ s.simplex))
    (δ_comp_σ_self_apply 0 _) ((δ_comp_σ_succ_apply 0 _).trans hs.symm)
    ((δ_comp_σ_of_gt_apply (n := 1) (i := 1) (j := 0) (by decide) _).trans
      ((congrArg ((nerve D).σ 0) ((δ_naturality_apply p 1 _).symm.trans
        (congrArg (p.app _) s.d₁))).trans (σ_naturality_apply p 0 _).symm))
  have c : Edge.CompStruct (Edge.id a) r r' := Edge.CompStruct.mk (X.δ 3 ρ)
    ((δ_comp_δ_apply (S := X) (i := (2 : Fin 3)) (j := (2 : Fin 3)) le_rfl ρ).trans
      ((congrArg (X.δ 2) hρ₂).trans ((δ_comp_σ_of_gt_apply (n := 0) (i := 1) (j := 0)
        (by decide) _).trans (congrArg (X.σ 0) f.src_eq))))
    ((δ_comp_δ_apply (S := X) (i := (0 : Fin 3)) (j := (2 : Fin 3)) (Fin.zero_le _) ρ).trans
      ((congrArg (X.δ 2) hρ₀).trans s.d₂))
    ((δ_comp_δ_apply (S := X) (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide) ρ).trans
      ((congrArg (X.δ 2) hρ₁).trans s'.d₂))
  exact (Category.id_comp _).symm.trans
    ((congrArg (· ≫ _) (HomotopyCategory.homMk_id _).symm).trans
      (HomotopyCategory.homMk_comp_homMk c.toTruncated))

variable [InnerFibration p]

/-- **An edge with a Cartesian class is Cartesian**, when some Cartesian edge has its arrow and
target. -/
theorem isCartesianEdge_of_isCartesian_homMk {x x' y : X _⦋0⦌} {ν : Edge x y} {e : Edge x' y}
    {R T : D} {φ : R ⟶ T} (hν : p.app _ ν.edge = ComposableArrows.mk₁ φ)
    (he : p.app _ e.edge = ComposableArrows.mk₁ φ) (hec : SSet.IsCartesianEdge p e.edge)
    [(indexFunctor p).IsCartesian φ (HomotopyCategory.homMk ν.toTruncated)] :
    SSet.IsCartesianEdge p ν.edge := by
  have hl := isHomLift_homMk p e φ he
  have hlν := isHomLift_homMk p ν φ hν
  let P := indexFunctor p
  let hm {u v : X _⦋0⦌} (w : Edge u v) := HomotopyCategory.homMk w.toTruncated
  let χ := Functor.IsCartesian.map P φ (hm ν) (hm e)
  have hχ : P.IsHomLift (𝟙 R) χ := inferInstance
  have hχf : χ ≫ hm ν = hm e := Functor.IsCartesian.fac _ _ _ _
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq χ
  -- the factorisation of `ν` through the Cartesian edge
  obtain ⟨σ, hσ₀, hσ₁, hσ⟩ := IsCartesianEdge.exists_two_simplex hec ν.edge
    (ν.tgt_eq.trans e.tgt_eq.symm) ((nerve D).σ 0 (p.app _ e.edge))
    (δ_comp_σ_self_apply 0 _) ((δ_comp_σ_succ_apply 0 _).trans (he.trans hν.symm))
  let θ : Edge x x' := Edge.mk (X.δ 2 σ)
    ((δ_comp_δ_apply (S := X) (i := (1 : Fin 2)) (j := (1 : Fin 2)) le_rfl σ).trans
      ((congrArg (X.δ 1) hσ₁).trans ν.src_eq))
    ((δ_comp_δ_apply (S := X) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le _) σ).trans
      ((congrArg (X.δ 1) hσ₀).trans e.src_eq))
  have hθf : hm θ ≫ hm e = hm ν :=
    HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk σ rfl hσ₀ hσ₁).toTruncated
  have hx : p.app _ x = nerveEquiv.symm R := by
    rw [← ν.src_eq, δ_naturality_apply, hν]
    exact (nerve.edgeMk φ).src_eq
  have hθ : P.IsHomLift (𝟙 R) (hm θ) := isHomLift_homMk p θ (𝟙 R) (by
    change p.app _ (X.δ 2 σ) = _
    rw [δ_naturality_apply, hσ]
    refine (δ_comp_σ_of_gt_apply (n := 0) (i := 1) (j := 0) (by decide) _).trans ?_
    refine (congrArg ((nerve D).σ 0) ((congrArg ((nerve D).δ 1) he).trans
      (nerve.edgeMk φ).src_eq)).trans ?_
    exact (mk₁_id_eq (nerveEquiv.symm R)).symm.trans
      (congrArg (fun r : D => ComposableArrows.mk₁ (𝟙 r)) (nerveEquiv.apply_symm_apply R)))
  have hid : hm θ ≫ χ = 𝟙 _ := by
    have : P.IsHomLift (𝟙 R) (𝟙 (HomotopyCategory.mk (V := (truncation 2).obj X) x)) :=
      IsHomLift.id (IsHomLift.domain_eq P φ (hm ν))
    have : P.IsHomLift (𝟙 R) (hm θ ≫ χ) := inferInstance
    refine Functor.IsCartesian.ext P φ (hm ν) _ _ ?_
    rw [Category.assoc, hχf, hθf, Category.id_comp]
  have hid' : χ ≫ hm θ = 𝟙 _ := by
    have : P.IsHomLift (𝟙 R) (χ ≫ hm θ) := inferInstance
    obtain ⟨r, hr⟩ := TwoCells.exists_homMk_eq (χ ≫ hm θ)
    have hr' : P.IsHomLift (𝟙 R) (HomotopyCategory.homMk r.toTruncated) := hr.symm ▸ this
    have hb : arrowBelow p r = arrowBelow p (Edge.id x') := by
      rw [arrowBelow_id, ← indexFunctor_map p r]
      obtain ⟨h₁, h₂, h₃⟩ :=
        (Arrow.mk_eq_mk_iff _ _).1 (arrowMk_eq_of_isHomLift P (𝟙 R) (hm r))
      rw [h₃]
      simp only [Category.id_comp, eqToHom_trans, eqToHom_refl]
      rfl
    rw [← hr]
    refine Eq.trans ?_ (HomotopyCategory.homMk_id _)
    refine IsCartesianEdge.eq_of_comp_eq hec hb ?_
    rw [hr, Category.assoc, hθf, hχf]
    exact ((congrArg (· ≫ hm e) (HomotopyCategory.homMk_id _)).trans (Category.id_comp _)).symm
  have : IsIso (hm θ) := ⟨χ, hid, hid'⟩
  have hinv : SSet.IsCartesianEdge p θ.edge := by
    obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk θ this
    exact isCartesianEdge_of_isInvertibleEdge inferInstance θ
      ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  rw [← hσ₁]
  exact IsCartesianEdge.long_of_triangle inferInstance σ (hσ₀ ▸ hec) hinv

end InfinityCat
