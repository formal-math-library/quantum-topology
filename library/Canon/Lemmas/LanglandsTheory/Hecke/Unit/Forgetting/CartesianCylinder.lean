import Canon.Lemmas.InfinityCat.ArrowFamily
import Canon.Lemmas.InfinityCat.NerveEdges
import Mathlib.CategoryTheory.FiberedCategory.Cartesian

/-!
# Lifting cylinders of nerves through cartesian arrows

Let `P : E ⥤ B` be a functor and let a cylinder in the nerve of `B` end at the image of a
family in the nerve of `E`.  When each arrow of the cylinder has a cartesian lift with the given
end, the cylinder lifts to one that ends at the family and is constant wherever it is constant.

## Main results

* `LanglandsTheory.exists_cartesian_cylinder`: the lift.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

namespace LanglandsTheory

variable {E B : Type (u + 1)} [Category.{u} E] [Category.{u} B] (P : E ⥤ B)

/-- The edge of a nerve is the edge of its morphism. -/
theorem mk₁_homEquiv_edge {x y : (nerve.{u, u + 1} E) _⦋0⦌} (e : SSet.Edge x y) :
    ComposableArrows.mk₁ (nerve.homEquiv e) = e.edge :=
  (nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)

/-- An arrow with the image of another is lifted by it. -/
theorem isHomLift_of_mk_eq {R S : B} {f : R ⟶ S} {a b : E} {m : a ⟶ b}
    (h : Arrow.mk (P.map m) = Arrow.mk f) : P.IsHomLift f m := by
  obtain ⟨hR, hS, e⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
  exact IsHomLift.of_fac' P f m hR hS e

/-- A lift of an arrow has that arrow as its image. -/
theorem mk₁_map_eq {R S : B} (f : R ⟶ S) {a b : E} (m : a ⟶ b) (h : P.IsHomLift f m) :
    ComposableArrows.mk₁ (P.map m) = ComposableArrows.mk₁ f := by
  have := h
  have h₀ : P.obj a = R := IsHomLift.domain_eq P f m
  have h₁ : P.obj b = S := IsHomLift.codomain_eq P f m
  have h₂ : P.map m = eqToHom h₀ ≫ f ≫ eqToHom h₁.symm := IsHomLift.fac' P f m
  exact ComposableArrows.ext₁ h₀ h₁ h₂

/-- A map between identity arrows is that map. -/
theorem mk₁_eq_of_mk_eq_id {x y x' y' : E} {m : x ⟶ y} {m' : x' ⟶ y'} {h : x ⟶ x'} {g : y ⟶ y'}
    (hm : Arrow.mk m = Arrow.mk (𝟙 y)) (hm' : Arrow.mk m' = Arrow.mk (𝟙 y'))
    (w : h ≫ m' = m ≫ g) : ComposableArrows.mk₁ h = ComposableArrows.mk₁ g := by
  obtain ⟨rfl, _, e⟩ := (Arrow.mk_eq_mk_iff _ _).1 hm
  obtain ⟨rfl, _, e'⟩ := (Arrow.mk_eq_mk_iff _ _).1 hm'
  rw [e, e'] at w
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at w
  rw [w]

variable {C : SSet.{u + 1}} (φ : C ⟶ nerve E) (H : C ⊗ Δ[1] ⟶ nerve B)

/-- **A cylinder of a nerve lifts through cartesian arrows** from a family over its end, relative
to a part where it is constant. -/
theorem exists_cartesian_cylinder (hH : ι₁ ≫ H = φ ≫ nerveMap P) (A : C.Subcomplex)
    (hA : A.ι ▷ Δ[1] ≫ H = fst _ _ ≫ A.ι ≫ φ ≫ nerveMap P)
    (hlift : ∀ c, ∃ (x : E) (m : x ⟶ nerveEquiv (φ.app (op ⦋0⦌) c)),
      P.IsStronglyCartesian (nerve.homEquiv (homotopyEdge H c)) m) :
    ∃ G : C ⊗ Δ[1] ⟶ nerve E, ι₁ ≫ G = φ ∧ G ≫ nerveMap P = H ∧
      A.ι ▷ Δ[1] ≫ G = fst _ _ ≫ A.ι ≫ φ := by
  classical
  -- the arrows, trivial on the part
  have hedge : ∀ c, c ∈ A.obj (op ⦋0⦌) → Arrow.mk (P.map (𝟙 (nerveEquiv (φ.app (op ⦋0⦌) c)))) =
      Arrow.mk (nerve.homEquiv (homotopyEdge H c)) := by
    intro c hc
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hA (op ⦋1⦌))
      (((A : SSet.{u + 1}).σ 0 ⟨c, hc⟩, SSet.yonedaEquiv (𝟙 Δ[1])) :
        ((A : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}) _⦋1⦌)
    have h₁ : (homotopyEdge H c).edge =
        (nerve B).σ 0 ((nerveMap P).app _ (φ.app _ c)) :=
      h.trans (σ_naturality_apply (φ ≫ nerveMap P) 0 c)
    have h₂ : ComposableArrows.mk₁ (nerve.homEquiv (homotopyEdge H c)) =
        ComposableArrows.mk₁ (P.map (𝟙 (nerveEquiv (φ.app (op ⦋0⦌) c)))) := by
      refine ((mk₁_homEquiv_edge _).trans h₁).trans ?_
      rw [P.map_id, show (nerveMap P).app _ (φ.app _ c) =
        ComposableArrows.mk₀ (P.obj (nerveEquiv (φ.app (op ⦋0⦌) c))) from ComposableArrows.ext₀ rfl]
      exact nerve.σ₀_mk₀_eq _
    exact (congrArg (fun z : ComposableArrows B 1 => Arrow.mk z.hom) h₂).symm
  have hex : ∀ c, ∃ (x : E) (m : x ⟶ nerveEquiv (φ.app (op ⦋0⦌) c)),
      P.IsStronglyCartesian (nerve.homEquiv (homotopyEdge H c)) m ∧
        (c ∈ A.obj (op ⦋0⦌) → Arrow.mk m = Arrow.mk (𝟙 (nerveEquiv (φ.app (op ⦋0⦌) c)))) := by
    intro c
    by_cases hc : c ∈ A.obj (op ⦋0⦌)
    · have := isHomLift_of_mk_eq P (hedge c hc)
      exact ⟨_, 𝟙 _, Functor.IsStronglyCartesian.of_isIso P _ _, fun _ => rfl⟩
    · obtain ⟨x, m, hm⟩ := hlift c
      exact ⟨x, m, hm, fun h => (hc h).elim⟩
  choose x m hm hmA using hex
  have hye : ∀ {c c' : C _⦋0⦌} (e : SSet.Edge c c'),
      P.IsHomLift (nerve.homEquiv (e.map (ι₁ ≫ H))) (nerve.homEquiv (e.map φ)) := by
    intro c c' e
    refine isHomLift_of_mk_eq P ?_
    refine Eq.trans ?_ (congrArg (fun q : C ⟶ nerve B => Arrow.mk (nerve.homEquiv (e.map q))) hH).symm
    refine congrArg Arrow.mk ?_
    exact (InfinityCat.homEquiv_map_nerveMap P (e.map φ)).symm
  have hsrc : ∀ {c c' : C _⦋0⦌} (e : SSet.Edge c c'),
      P.IsHomLift (nerve.homEquiv (e.map (ι₀ ≫ H)) ≫ nerve.homEquiv (homotopyEdge H c'))
        (m c ≫ nerve.homEquiv (e.map φ)) := by
    intro c c' e
    rw [homEquiv_map_comp_homotopyEdge H e]
    have := hye e
    have := (hm c).toIsHomLift
    infer_instance
  let χ : ∀ {c c' : C _⦋0⦌}, SSet.Edge c c' → (x c ⟶ x c') := fun {c c'} e =>
    have := hm c'
    have := hsrc e
    Functor.IsStronglyCartesian.map P (nerve.homEquiv (homotopyEdge H c')) (m c')
      (g := nerve.homEquiv (e.map (ι₀ ≫ H))) rfl (m c ≫ nerve.homEquiv (e.map φ))
  have hχ : ∀ {c c' : C _⦋0⦌} (e : SSet.Edge c c'),
      P.IsHomLift (nerve.homEquiv (e.map (ι₀ ≫ H))) (χ e) := fun {c c'} e => by
    have := hm c'
    have := hsrc e
    exact Functor.IsStronglyCartesian.map_isHomLift ..
  have hfac : ∀ {c c' : C _⦋0⦌} (e : SSet.Edge c c'),
      χ e ≫ m c' = m c ≫ nerve.homEquiv (e.map φ) := fun {c c'} e => by
    have := hm c'
    have := hsrc e
    exact Functor.IsStronglyCartesian.fac ..
  have hid : ∀ c, χ (SSet.Edge.id c) = 𝟙 (x c) := fun c => by
    have := hm c
    have := hχ (SSet.Edge.id c)
    have h₀ : nerve.homEquiv ((SSet.Edge.id c).map (ι₀ ≫ H)) = 𝟙 _ :=
      (congrArg nerve.homEquiv (SSet.Edge.map_id c _)).trans (nerve.homEquiv_id _)
    have : P.IsHomLift (nerve.homEquiv ((SSet.Edge.id c).map (ι₀ ≫ H))) (𝟙 (x c)) := by
      rw [h₀]
      exact IsHomLift.id (IsHomLift.domain_eq P (nerve.homEquiv (homotopyEdge H c)) (m c))
    refine Functor.IsStronglyCartesian.ext P (nerve.homEquiv (homotopyEdge H c)) (m c)
      (nerve.homEquiv ((SSet.Edge.id c).map (ι₀ ≫ H))) ?_
    rw [hfac, (congrArg nerve.homEquiv (SSet.Edge.map_id c φ)).trans (nerve.homEquiv_id _),
      Category.comp_id, Category.id_comp]
  have hcomp : ∀ {a b c : C _⦋0⦌} {p : SSet.Edge a b} {q : SSet.Edge b c} {r : SSet.Edge a c},
      SSet.Edge.CompStruct p q r → χ p ≫ χ q = χ r := fun {a b c p q r} t => by
    have := hm c
    have := hχ p
    have := hχ q
    have := hχ r
    have : P.IsHomLift (nerve.homEquiv (r.map (ι₀ ≫ H))) (χ p ≫ χ q) := by
      rw [← nerve.homEquiv_comp (t.map (ι₀ ≫ H))]
      infer_instance
    refine Functor.IsStronglyCartesian.ext P (nerve.homEquiv (homotopyEdge H c)) (m c)
      (nerve.homEquiv (r.map (ι₀ ≫ H))) ?_
    rw [Category.assoc, hfac, reassoc_of% (hfac p), nerve.homEquiv_comp (t.map φ), hfac]
  let L : C ⟶ nerve (Arrow E) := nerveLift (E := Arrow E) (fun c => Arrow.mk (m c))
    (fun {c c'} e => Arrow.homMk (χ e) (nerve.homEquiv (e.map φ)) (hfac e))
    (fun c => Arrow.hom_ext _ _ (hid c)
      ((congrArg nerve.homEquiv (SSet.Edge.map_id c φ)).trans (nerve.homEquiv_id _)))
    fun t => Arrow.hom_ext _ _ (hcomp t) (nerve.homEquiv_comp (t.map φ))
  have hLe : ∀ z : C _⦋1⦌, L.app _ z = ComposableArrows.mk₁
      (Arrow.homMk (χ (SSet.Edge.mk z rfl rfl)) (nerve.homEquiv ((SSet.Edge.mk z rfl rfl :
        SSet.Edge (C.δ 1 z) (C.δ 0 z)).map φ)) (hfac _) :
        Arrow.mk (m (C.δ 1 z)) ⟶ Arrow.mk (m (C.δ 0 z))) := fun z =>
    nerveLift_app_edge _ _ _ _ (SSet.Edge.mk z rfl rfl)
  have hL₀ : ∀ z : C _⦋1⦌, (L ≫ nerveMap Arrow.leftFunc).app _ z =
      ComposableArrows.mk₁ (χ (SSet.Edge.mk z rfl rfl)) := fun z =>
    (congrArg ((nerveMap _).app _) (hLe z)).trans
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have hL₁ : L ≫ nerveMap Arrow.rightFunc = φ := by
    refine hom_ext_of_app_one fun z => ?_
    let e : SSet.Edge (C.δ 1 z) (C.δ 0 z) := SSet.Edge.mk z rfl rfl
    refine Eq.trans (b := ComposableArrows.mk₁ (nerve.homEquiv (e.map φ))) ?_
      (mk₁_homEquiv_edge (e.map φ))
    refine (congrArg ((nerveMap _).app _) (hLe z)).trans ?_
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hG : ∀ c, (nerveArrowCylinder.{u + 1, u} L).app _
      (C.σ 0 c, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1}))) = ComposableArrows.mk₁ (m c) := by
    intro c
    rw [arrowCylinder_component.{u + 1, u} L c, show L.app _ c = nerveEquiv.symm (Arrow.mk (m c))
      from nerveLift_app_zero _ _ _ _ c, Equiv.apply_symm_apply]
    rfl
  have hP : ∀ {a b : E} (g : a ⟶ b), (nerveMap P).app (op ⦋1⦌) (ComposableArrows.mk₁ g) =
      ComposableArrows.mk₁ (P.map g) := fun g =>
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine ⟨nerveArrowCylinder.{u + 1, u} L, by rw [ι₁_nerveArrowCylinder, hL₁],
    cylinder_hom_ext ?_ ?_ fun c => ?_, cylinder_hom_ext ?_ ?_ fun c => ?_⟩
  · rw [← Category.assoc, ι₀_nerveArrowCylinder]
    refine hom_ext_of_app_one fun z => ?_
    refine ((congrArg ((nerveMap P).app _) (hL₀ z)).trans (hP _)).trans ?_
    exact (mk₁_map_eq P _ _ (hχ _)).trans ((nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _))
  · rw [← Category.assoc, ι₁_nerveArrowCylinder, hL₁, hH]
  · refine ((congrArg ((nerveMap P).app _) (hG c)).trans (hP _)).trans ?_
    exact (mk₁_map_eq P _ _ (hm c).toIsHomLift).trans ((nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _))
  · rw [ι₀_comp_assoc, ι₀_fst_assoc, ι₀_nerveArrowCylinder]
    refine hom_ext_of_app_one fun z => ?_
    refine (hL₀ z.1).trans (Eq.trans ?_ (mk₁_homEquiv_edge
      ((SSet.Edge.mk z.1 rfl rfl : SSet.Edge (C.δ 1 z.1) (C.δ 0 z.1)).map φ)))
    exact mk₁_eq_of_mk_eq_id (hmA _ ((A : SSet.{u + 1}).δ 1 z).2)
      (hmA _ ((A : SSet.{u + 1}).δ 0 z).2) (hfac _)
  · rw [ι₁_comp_assoc, ι₁_fst_assoc, ι₁_nerveArrowCylinder, hL₁]
  · refine (hG c.1).trans (Eq.trans ?_ (σ_naturality_apply φ 0 c.1).symm)
    obtain ⟨hx, _, e⟩ := (Arrow.mk_eq_mk_iff _ _).1 (hmA _ c.2)
    refine Eq.trans ?_ (congrArg ((nerve E).σ 0) (ComposableArrows.ext₀ rfl :
      ComposableArrows.mk₀ (nerveEquiv (φ.app (op ⦋0⦌) c.1)) = φ.app (op ⦋0⦌) c.1))
    exact (ComposableArrows.ext₁ hx rfl e : ComposableArrows.mk₁ (m c.1) =
      ComposableArrows.mk₁ (𝟙 (nerveEquiv (φ.app (op ⦋0⦌) c.1)))).trans (nerve.σ₀_mk₀_eq _).symm

end LanglandsTheory
