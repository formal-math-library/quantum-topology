import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.PartSigns

/-!
# Signs on the fibres over operations

An endomorphism of every object over an operation, constant on operations and algebras and
natural in the fibre, is an element of the centre of the fibre.  It passes along transport when it
commutes with the maps to the images.  Its loops are the loops of dg points over the operation
whose algebra is constant and whose chain is the endomorphism.

## Main definitions and results

* `LanglandsTheory.Hecke.fibreSign`
* `LanglandsTheory.Hecke.signHom`, `LanglandsTheory.Hecke.transport_map_signHom`
* `LanglandsTheory.Hecke.signLoop_chains`, `LanglandsTheory.Hecke.exists_signLoop_eq`
-/

universe u v

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Hecke

section Centre

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{v} B]
  {C : Type (u + 1)} [Category.{u} C] (p : C ⥤ B × CommAlgCat.{u} k)
  (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)

/-- An endomorphism of the objects over an operation, constant on the base, as one in the
fibre. -/
def fibreEnd {ρ : B} (a : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ) (g : a.1 ⟶ a.1)
    (hg : p.map g = 𝟙 _) : a ⟶ a :=
  ⟨g, IsHomLift.of_fac' _ _ _ a.2 a.2 ((congrArg Prod.fst hg).trans (by simp))⟩

/-- The element of the centre of a fibre of natural endomorphisms constant on the base. -/
def fibreSign {ρ : B} (ε : ∀ a : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ, a.1 ⟶ a.1)
    (hε : ∀ a, p.map (ε a) = 𝟙 _)
    (hn : ∀ {a b : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ} (φ : a ⟶ b),
      ε a ≫ φ.1 = φ.1 ≫ ε b) :
    (operationFibre p hlift hfac ρ).baseCenter :=
  ⟨{ app := fun a => fibreEnd p a (ε a) (hε a)
     naturality := fun _ _ φ => Functor.Fiber.hom_ext (hn φ).symm },
    fun a => congrArg Prod.snd (hε a)⟩

variable {p} {hlift} {hfac} {ρ σ : B}
  {ε : ∀ a : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ, a.1 ⟶ a.1}
  {hε : ∀ a, p.map (ε a) = 𝟙 _}
  {hn : ∀ {a b : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ} (φ : a ⟶ b),
    ε a ≫ φ.1 = φ.1 ≫ ε b}

/-- Endomorphisms of square one give an element of square one. -/
theorem fibreSign_mul_self (h : ∀ a, ε a ≫ ε a = 𝟙 _) :
    fibreSign p hlift hfac ε hε hn * fibreSign p hlift hfac ε hε hn = 1 :=
  Subtype.ext (NatTrans.ext (funext fun a => Functor.Fiber.hom_ext (h a)))

/-- The group of order two acting through endomorphisms of square one. -/
def signHom (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
      ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
    (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
      p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
    (ε : ∀ a : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ, a.1 ⟶ a.1)
    (hε : ∀ a, p.map (ε a) = 𝟙 _)
    (hn : ∀ {a b : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ} (φ : a ⟶ b),
      ε a ≫ φ.1 = φ.1 ≫ ε b)
    (hs : ∀ a, ε a ≫ ε a = 𝟙 _) :
    ULift.{u + 1} ℤˣ →* (operationFibre p hlift hfac ρ).baseCenter :=
  involutionHom (fibreSign p hlift hfac ε hε hn) (fibreSign_mul_self hs)

variable {hs : ∀ a, ε a ≫ ε a = 𝟙 _}

/-- At minus one it is the endomorphism. -/
theorem signHom_neg_one_app (a : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ) :
    ((signHom hlift hfac ε hε hn hs ⟨-1⟩).1.app a).1 = ε a :=
  congrArg (fun β : (operationFibre p hlift hfac ρ).baseCenter => (β.1.app a).1)
    (involutionHom_neg_one _ (fibreSign_mul_self hs))

/-- Its values are identities or the endomorphisms. -/
theorem signHom_app_cases (m : ULift.{u + 1} ℤˣ) :
    (∀ a, (signHom hlift hfac ε hε hn hs m).1.app a = 𝟙 a) ∧ m = 1 ∨
      (∀ a, ((signHom hlift hfac ε hε hn hs m).1.app a).1 = ε a) ∧ m = ⟨-1⟩ := by
  obtain ⟨e⟩ := m
  rcases Int.units_eq_one_or e with rfl | rfl
  · exact Or.inl ⟨fun a => congrArg (fun β : (operationFibre p hlift hfac ρ).baseCenter =>
      β.1.app a) (map_one _), rfl⟩
  · exact Or.inr ⟨fun a => signHom_neg_one_app a, rfl⟩

/-- An endomorphism that commutes with the maps to the images is carried to that of the
image. -/
theorem transport_map_fibreEnd (f : ρ ⟶ σ) (a : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ)
    (g : a.1 ⟶ a.1) (hg : p.map g = 𝟙 _) (g' : (transportObj p hlift f a).1 ⟶ _)
    (hg' : p.map g' = 𝟙 (p.obj (transportObj p hlift f a).1))
    (h : transportHom p hlift f a ≫ g' = g ≫ transportHom p hlift f a) :
    ((operationTransport p hlift hfac f).map (fibreEnd p a g hg)).1 = g' := by
  refine ((existsUnique_transportMap p hlift hfac f (fibreEnd p a g hg)).choose_spec.2 g'
    ⟨hg'.trans (Prod.ext ?_ ?_), h⟩).symm
  · simp
  · change _ = eqToHom _ ≫ (p.map g).2 ≫ eqToHom _
    rw [hg]
    simp

variable {ε' : ∀ a : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber σ, a.1 ⟶ a.1}
  {hε' : ∀ a, p.map (ε' a) = 𝟙 _}
  {hn' : ∀ {a b : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber σ} (φ : a ⟶ b),
    ε' a ≫ φ.1 = φ.1 ≫ ε' b}
  {hs' : ∀ a, ε' a ≫ ε' a = 𝟙 _}

/-- **Transport carries the signs of one fibre to those of the other** when the maps to the images
commute with them. -/
theorem transport_map_signHom (f : ρ ⟶ σ)
    (h : ∀ a, transportHom p hlift f a ≫ ε' (transportObj p hlift f a) =
      ε a ≫ transportHom p hlift f a)
    (m : ULift.{u + 1} ℤˣ) (a : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ) :
    (operationTransport p hlift hfac f).map ((signHom hlift hfac ε hε hn hs m).1.app a) =
      (signHom hlift hfac ε' hε' hn' hs' m).1.app ((operationTransport p hlift hfac f).obj a) := by
  rcases signHom_app_cases (hs := hs) (hn := hn) (hε := hε) (hlift := hlift) (hfac := hfac) m with
    ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩
  · refine ((congrArg (operationTransport p hlift hfac f).map (h₁ a)).trans
      ((operationTransport p hlift hfac f).map_id a)).trans ?_
    exact (congrArg (fun β : (operationFibre p hlift hfac σ).baseCenter => β.1.app _)
      (map_one _)).symm
  · refine Functor.Fiber.hom_ext ?_
    refine Eq.trans ?_ (signHom_neg_one_app (hlift := hlift) (hfac := hfac) (hε := hε')
      (hn := hn') (hs := hs') _).symm
    rw [show (signHom hlift hfac ε hε hn hs ⟨-1⟩).1.app a = fibreEnd p a (ε a) (hε a) from
      Functor.Fiber.hom_ext (h₁ a)]
    exact transport_map_fibreEnd f a _ _ _ (hε' _) (h a)

/-- Transport kills the signs when the maps to the images absorb them. -/
theorem transport_map_signHom_eq_id (f : ρ ⟶ σ)
    (h : ∀ a, transportHom p hlift f a = ε a ≫ transportHom p hlift f a)
    (m : ULift.{u + 1} ℤˣ) (a : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ) :
    (operationTransport p hlift hfac f).map ((signHom hlift hfac ε hε hn hs m).1.app a) = 𝟙 _ := by
  rcases signHom_app_cases (hs := hs) (hn := hn) (hε := hε) (hlift := hlift) (hfac := hfac) m with
    ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩
  · exact (congrArg (operationTransport p hlift hfac f).map (h₁ a)).trans
      ((operationTransport p hlift hfac f).map_id a)
  · refine Functor.Fiber.hom_ext ?_
    rw [show (signHom hlift hfac ε hε hn hs ⟨-1⟩).1.app a = fibreEnd p a (ε a) (hε a) from
      Functor.Fiber.hom_ext (h₁ a)]
    exact transport_map_fibreEnd f a _ _ _ (p.map_id _) ((Category.comp_id _).trans (h a))

end Centre

section Loops

/-- A chain that becomes a loop under a functor injective on objects is a loop. -/
theorem eq_mk₁_of_comp_eq {D E : Type*} [Category* D] [Category* E] (F : D ⥤ E) [F.Faithful]
    (hF : ∀ x y, F.obj x = F.obj y → x = y) (τ : ComposableArrows D 1) {c₀ : E} (g : c₀ ⟶ c₀)
    (hτ : τ ⋙ F = ComposableArrows.mk₁ g) (e : τ.obj 0 ⟶ τ.obj 0)
    (he : ∀ h : F.obj (τ.obj 0) = c₀, g = eqToHom h.symm ≫ F.map e ≫ eqToHom h) :
    τ = ComposableArrows.mk₁ e := by
  have h0 : F.obj (τ.obj 0) = c₀ := CategoryTheory.Functor.congr_obj hτ 0
  have h1 : F.obj (τ.obj 1) = c₀ := CategoryTheory.Functor.congr_obj hτ 1
  refine ComposableArrows.ext₁ rfl (hF _ _ (h1.trans h0.symm)) (F.map_injective ?_)
  refine (CategoryTheory.Functor.congr_hom hτ (homOfLE (Fin.zero_le 1))).trans ?_
  have key : ∀ {x y : E} (p : x = c₀) (q : c₀ = y) (r : x = F.obj (τ.obj 0))
      (r' : F.obj (τ.obj 0) = y),
      eqToHom p ≫ g ≫ eqToHom q = eqToHom r ≫ F.map e ≫ eqToHom r' := by
    intro x y p q r r'
    subst p q
    simpa using he h0
  refine (key h0 h1.symm rfl (h0.trans h1.symm)).trans ?_
  refine Eq.trans ?_ (F.map_comp _ _).symm
  refine congrArg₂ (· ≫ ·) (eqToHom_map F _).symm ?_
  exact ((F.map_comp _ _).trans (congrArg (F.map e ≫ ·) (eqToHom_map F _))).symm

variable {k : Type u} [Field k] [CharZero k]
  {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a)) (ρ : Operation π)

/-- The dg point under a point over an operation. -/
abbrev dgPointUnder :
    operationPoints (pullback.fst a (toAnimated k) ≫ ω) ρ ⟶ pullback a (toAnimated k) :=
  pullback.snd _ _

omit [CharZero k] in
/-- The chains under the comparison of spaces are those of the fibre. -/
theorem fibreSpaceIso_hom_chains :
    (fibreSpaceIso hlift hfac hc hW ρ).hom ≫ pullback.snd _ _ ≫
        pullback.fst a (toAnimated k) ≫ c =
      (Prestack.dgPoints (operationFibre p hlift hfac ρ).deRham).ι ≫ fst _ _ ≫
        fibreChains hlift hfac ρ := by
  have h₁ := operationDGPointsIso_hom_forget (a := a) hW ρ
  have h₂ : Prestack.dgPointsMap (operationFibreIso hlift hfac hc hW ρ).hom ≫
      (Prestack.dgPoints _).ι ≫ fst _ _ =
        (Prestack.dgPoints _).ι ≫ fst _ _ ≫
          Prestack.Hom.points (operationFibreIso hlift hfac hc hW ρ).hom := by
    rw [Prestack.dgPointsMap, Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_fst]
  rw [← operationDGPointsForget_snd_assoc]
  dsimp only [fibreSpaceIso]
  rw [Category.assoc, reassoc_of% h₁]
  exact ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
    ((reassoc_of% h₂) (pullback.snd _ ω ≫ c))).trans
      (congrArg (fun g => (Prestack.dgPoints _).ι ≫ fst _ _ ≫ g)
        (operationFibreIso_hom_chains hlift hfac hc hW ρ))

variable {ε : ∀ b : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ, b.1 ⟶ b.1}
  (hε : ∀ b, p.map (ε b) = 𝟙 _)
  (hn : ∀ {b d : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ} (φ : b ⟶ d),
    ε b ≫ φ.1 = φ.1 ≫ ε d)
  (hs : ∀ b, ε b ≫ ε b = 𝟙 _)

/-- The loop of minus one at a dg point of a fibre. -/
abbrev signLoop (v : (Prestack.dgPoints (operationFibre p hlift hfac ρ).deRham : SSet.{u + 1}) _⦋0⦌) :
    (Prestack.dgPoints (operationFibre p hlift hfac ρ).deRham : SSet.{u + 1}) _⦋1⦌ :=
  pointLoop (operationFibre p hlift hfac ρ).deRham (centrePoints (signHom hlift hfac ε hε hn hs))
    ⟨-1⟩ v

omit [CharZero k] in
/-- The loop has the endomorphism as chain. -/
theorem signLoop_chains
    (v : (Prestack.dgPoints (operationFibre p hlift hfac ρ).deRham : SSet.{u + 1}) _⦋0⦌) :
    c.app _ ((pullback.fst a (toAnimated k)).app _ ((dgPointUnder ρ).app _
        ((fibreSpaceIso hlift hfac hc hW ρ).hom.app _ (signLoop hlift hfac ρ hε hn hs v)))) =
      ComposableArrows.mk₁ (ε (v.1.1.1.1.obj 0)) := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (fibreSpaceIso_hom_chains hlift hfac hc hW ρ) (op ⦋1⦌))
      (signLoop hlift hfac ρ hε hn hs v)).trans ?_
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change ((signHom hlift hfac ε hε hn hs ⟨-1⟩).1.app (v.1.1.1.1.obj 0)).1 ≫
    (v.1.1.1.1.map (𝟙 0)).1 = _
  refine (congrArg₂ (· ≫ ·) (signHom_neg_one_app _)
    (congrArg Subtype.val (v.1.1.1.1.map_id 0))).trans ?_
  exact Category.comp_id _

omit [CharZero k] in
/-- The loop is constant on the dg algebras. -/
theorem signLoop_algebra
    (v : (Prestack.dgPoints (operationFibre p hlift hfac ρ).deRham : SSet.{u + 1}) _⦋0⦌) :
    (pullback.snd a (toAnimated k)).app _ ((dgPointUnder ρ).app _
        ((fibreSpaceIso hlift hfac hc hW ρ).hom.app _ (signLoop hlift hfac ρ hε hn hs v))) =
      (DGAlgebra k).σ 0 v.1.2 :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (fibreSpaceIso_hom_base hlift hfac hc hW ρ) (op ⦋1⦌)) (signLoop hlift hfac ρ hε hn hs v)

omit [CharZero k] in
/-- **Loops of constant algebra whose chain is the endomorphism are its loops.** -/
theorem exists_signLoop_eq (e : (operationPoints (pullback.fst a (toAnimated k) ≫ ω) ρ) _⦋1⦌)
    (hR : (pullback.snd a (toAnimated k)).app _ ((dgPointUnder ρ).app _ e) =
      (DGAlgebra k).σ 0 ((DGAlgebra k).δ 1
        ((pullback.snd a (toAnimated k)).app _ ((dgPointUnder ρ).app _ e))))
    (c₀ : C) (g : c₀ ⟶ c₀)
    (he : c.app _ ((pullback.fst a (toAnimated k)).app _ ((dgPointUnder ρ).app _ e)) =
      ComposableArrows.mk₁ g)
    (hg : ∀ (b : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ) (h : b.1 = c₀),
      g = eqToHom h.symm ≫ ε b ≫ eqToHom h) :
    ∃ v, (fibreSpaceIso hlift hfac hc hW ρ).hom.app _ (signLoop hlift hfac ρ hε hn hs v) = e := by
  let Y := (operationFibre p hlift hfac ρ).deRham
  let e' := (fibreSpaceIso hlift hfac hc hW ρ).inv.app _ e
  have hi : (fibreSpaceIso hlift hfac hc hW ρ).hom.app _ e' = e :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (fibreSpaceIso hlift hfac hc hW ρ).inv_hom_id (op ⦋1⦌)) e
  let v := (Prestack.dgPoints Y : SSet.{u + 1}).δ 1 e'
  refine ⟨v, (congrArg ((fibreSpaceIso hlift hfac hc hW ρ).hom.app _) ?_).trans hi⟩
  have h₂ : e'.1.2 = (DGAlgebra k).σ 0 v.1.2 := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (fibreSpaceIso_hom_base hlift hfac hc hW ρ) (op ⦋1⦌)) e'
    have h' : e'.1.2 = (pullback.snd a (toAnimated k)).app _ ((dgPointUnder ρ).app _ e) :=
      h.symm.trans (congrArg (fun q => (pullback.snd a (toAnimated k)).app _
        ((dgPointUnder ρ).app _ q)) hi)
    change e'.1.2 = (DGAlgebra k).σ 0 ((DGAlgebra k).δ 1 e'.1.2)
    rw [h']
    exact hR
  have h₁ : e'.1.1.1.2 = (animatedAlgebras k).σ 0 v.1.1.1.2 := by
    refine (e'.2 : (fst _ _ ≫ Y.proj).app _ e'.1 = (snd _ _ ≫ toAnimated k).app _ e'.1).trans ?_
    change (toAnimated k).app _ e'.1.2 = _
    rw [h₂, SSet.σ_naturality_apply]
    exact congrArg ((animatedAlgebras k).σ 0)
      (v.2 : (fst _ _ ≫ Y.proj).app _ v.1 = (snd _ _ ≫ toAnimated k).app _ v.1).symm
  refine centrePoints_loop (signHom hlift hfac ε hε hn hs) ⟨-1⟩ v e' ?_ h₁ h₂
  let τ : ComposableArrows ((p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ) 1 := e'.1.1.1.1
  have hτ : τ ⋙ Functor.Fiber.fiberInclusion = ComposableArrows.mk₁ g := by
    refine Eq.trans ?_ ((congrArg (fun q => c.app _ ((pullback.fst a (toAnimated k)).app _
      ((dgPointUnder ρ).app _ q))) hi).trans he)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (fibreSpaceIso_hom_chains hlift hfac hc hW ρ) (op ⦋1⦌)) e').symm
  refine eq_mk₁_of_comp_eq Functor.Fiber.fiberInclusion
    (fun _ _ h => Functor.Fiber.fiberInclusion_obj_inj h) τ g hτ _ fun h => ?_
  refine (hg (τ.obj 0) h).trans ?_
  exact congrArg (fun t => eqToHom h.symm ≫ t ≫ eqToHom h)
    (signHom_neg_one_app (hlift := hlift) (hfac := hfac) (hε := hε) (hn := hn) (hs := hs) _).symm

end Loops

end LanglandsTheory.Hecke

end
