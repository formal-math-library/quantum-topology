import Canon.LanglandsStatement.RootedGlobalChain
import Canon.Lemmas.LanglandsSpectral.HK.GlobalChainPush
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.LanglandsSpectral.HK.SquareRootPush

/-!
# Chains with roots are fibred in groupoids over parts and algebras

A chain with roots on the curve has an image along any map to a part and any map of algebras: the
image of the chain, with the roots pushed to the bundles of its cuts.  Every morphism of chains
with roots is such an image, as the gerbe of square roots is fibred in groupoids.

## Main definitions and results

* `LanglandsSpectral.RootedGlobalChain.push`, `LanglandsSpectral.RootedGlobalChain.toPush`
* `LanglandsSpectral.RootedGlobalChain.existsUnique_factor`: the unique factorisation.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
    LanglandsStatement

namespace LanglandsSpectral.RootedGlobalChain

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {L : StackLine (bunStack X G)}
  (A : RootedGlobalChain.{u, w} L) {ρ : ModuleOperation.{w}} (o : A.chain.operation ⟶ ρ)
  {R : CommAlgCat.{u} k} (φ : A.chain.algebra ⟶ R)

/-- A pushed root at a cut of the part. -/
theorem exists_pushRoot (c : GlobalCut ρ) :
    ∃ (N : ModuleCat.{u} ((bunStack X G).p.obj
        ((GlobalChain.push A.chain o φ).cutBundle c.1 c.2)))
      (hN : Module.Invertible _ N)
      (sq : N →ₗ[_] N →ₗ[_] L.module ((GlobalChain.push A.chain o φ).cutBundle c.1 c.2))
      (hs : Function.Surjective (TensorProduct.lift sq)),
      ∃ m : A.rootPoint (c.lift o) ⟶ (⟨_, N, hN, sq, hs⟩ : SquareRootPoint L),
        m.point = LanglandsStatement.GlobalChain.cutMap (GlobalChain.toPush A.chain o φ)
          (D := c.lift o) (c := c) le_rfl :=
  exists_squareRootPoint_push (A.rootPoint (c.lift o)) _

/-- The image of a chain with roots. -/
def push : RootedGlobalChain.{u, w} L where
  chain := GlobalChain.push A.chain o φ
  root c := (exists_pushRoot A o φ c).choose
  invertible c := (exists_pushRoot A o φ c).choose_spec.choose
  square c := (exists_pushRoot A o φ c).choose_spec.choose_spec.choose
  square_surjective c := (exists_pushRoot A o φ c).choose_spec.choose_spec.choose_spec.choose

/-- The map of roots to the image. -/
def toPushRoot (c : GlobalCut ρ) : A.rootPoint (c.lift o) ⟶ (push A o φ).rootPoint c :=
  (exists_pushRoot A o φ c).choose_spec.choose_spec.choose_spec.choose_spec.choose

/-- The map of roots to the image lies over that of bundles. -/
theorem toPushRoot_point (c : GlobalCut ρ) :
    (toPushRoot A o φ c).point = LanglandsStatement.GlobalChain.cutMap
      (GlobalChain.toPush A.chain o φ) (D := c.lift o) (c := c) le_rfl :=
  (exists_pushRoot A o φ c).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec

/-- The map of roots at a cut and any cut equal to its lift. -/
def toPushRootAt {D : GlobalCut A.chain.operation} {c : GlobalCut ρ} (h : D = c.lift o) :
    A.rootPoint D ⟶ (push A o φ).rootPoint c :=
  RootedGlobalChain.castPoint h ≫ toPushRoot A o φ c

/-- The morphism to the image. -/
def toPush : A ⟶ push A o φ where
  chain := GlobalChain.toPush A.chain o φ
  root h := toPushRootAt A o φ h
  root_point {D c} h := by
    subst h
    change (𝟙 _ ≫ toPushRoot A o φ c).point = _
    rw [Category.id_comp]
    exact toPushRoot_point A o φ c

variable {A} {C D : RootedGlobalChain.{u, w} L}

/-- Equal morphisms have equal maps of roots. -/
theorem root_congr {f g : A ⟶ C} (e : f = g) {E : GlobalCut A.chain.operation}
    {c : GlobalCut C.chain.operation} (h : E = c.lift f.chain.operation)
    (h' : E = c.lift g.chain.operation) : f.root h = g.root h' := by
  subst e
  rfl

/-- **A morphism of chains with roots factors uniquely** every morphism out of its source whose
operation and algebra factor through its own. -/
theorem existsUnique_factor (m : A ⟶ C) (l : A ⟶ D) (g : C.chain.operation ⟶ D.chain.operation)
    (ψ : C.chain.algebra ⟶ D.chain.algebra) (hg : m.chain.operation ≫ g = l.chain.operation)
    (hψ : m.chain.map ≫ ψ = l.chain.map) :
    ∃! χ : C ⟶ D, χ.chain.operation = g ∧ χ.chain.map = ψ ∧ m ≫ χ = l := by
  obtain ⟨lc, lr, lp⟩ := l
  obtain ⟨χ₀, ⟨rfl, rfl, hl⟩, huniq⟩ := GlobalChain.existsUnique_factor m.chain lc g ψ hg hψ
  subst hl
  let l₀ : A ⟶ D := ⟨LanglandsStatement.GlobalChain.Hom.comp m.chain χ₀, lr, lp⟩
  change ∃! χ : C ⟶ D, χ.chain.operation = _ ∧ χ.chain.map = _ ∧ m ≫ χ = l₀
  have hlift : ∀ c : GlobalCut D.chain.operation,
      c.lift l₀.chain.operation = (c.lift χ₀.operation).lift m.chain.operation := fun c =>
    Subtype.ext (c.1.lift_comp _ _)
  have hex : ∀ c : GlobalCut D.chain.operation,
      ∃! r : C.rootPoint (c.lift χ₀.operation) ⟶ D.rootPoint c,
        r.point = LanglandsStatement.GlobalChain.cutMap χ₀ (D := c.lift χ₀.operation) (c := c)
            le_rfl ∧
          m.root (c := c.lift χ₀.operation) (D := c.lift l₀.chain.operation) (hlift c) ≫ r =
            l₀.root (D := c.lift l₀.chain.operation) rfl := fun c => by
    let M := m.root (c := c.lift χ₀.operation) (D := c.lift l₀.chain.operation) (hlift c)
    let N : A.rootPoint (c.lift l₀.chain.operation) ⟶ D.rootPoint c := l₀.root rfl
    let π := LanglandsStatement.GlobalChain.cutMap χ₀ (D := c.lift χ₀.operation) (c := c) le_rfl
    have hMN : M.point ≫ π = N.point := by
      rw [m.root_point (hlift c), l₀.root_point rfl]
      exact (LanglandsStatement.GlobalChain.cutMap_comp m.chain χ₀ _ _ _).symm
    have hbase : (bunStack X G).p.map M.point ≫ (bunStack X G).p.map π =
        (bunStack X G).p.map N.point := by
      rw [← hMN]
      exact ((bunStack X G).p.map_comp _ _).symm
    obtain ⟨r, ⟨hr₁, hr₂⟩, huniq⟩ :=
      DerivedGeometry.ClassicalPrestack.existsUnique_factor (squareRootGerbe L) M N _ hbase
    have hrπ : r.point = π :=
      (DerivedGeometry.ClassicalPrestack.existsUnique_factor (bunStack X G) M.point N.point _
        hbase).unique
        ⟨hr₁, congrArg SquareRootPoint.Hom.point hr₂⟩ ⟨rfl, hMN⟩
    refine ⟨r, ⟨hrπ, hr₂⟩, fun r' ⟨h₁, h₂⟩ => huniq r' ⟨?_, h₂⟩⟩
    exact congrArg (bunStack X G).p.map h₁
  choose r hr hruniq using hex
  let χ : C ⟶ D :=
    { chain := χ₀
      root := fun {E c} h => RootedGlobalChain.castPoint h ≫ r c
      root_point := fun {E c} h => by
        subst h
        change (𝟙 _ ≫ r c).point = _
        rw [Category.id_comp]
        exact (hr c).1 }
  refine ⟨χ, ⟨rfl, rfl, RootedGlobalChain.Hom.ext' rfl fun {E c} h h' => ?_⟩, ?_⟩
  · subst h'
    refine congrArg SquareRootPoint.Hom.root ?_
    rw [show (m ≫ χ).root h = _ from RootedGlobalChain.Hom.comp_root m χ h (hlift c) rfl]
    change m.root _ ≫ (𝟙 _ ≫ r c) = _
    rw [Category.id_comp]
    exact (hr c).2
  · rintro χ' ⟨h₁, h₂, h₃⟩
    have e : χ'.chain = χ₀ := huniq χ'.chain ⟨h₁, h₂, congrArg RootedGlobalChain.Hom.chain h₃⟩
    refine RootedGlobalChain.Hom.ext' e fun {E c} h h' => ?_
    subst h'
    refine congrArg SquareRootPoint.Hom.root ?_
    change _ = 𝟙 _ ≫ r c
    rw [Category.id_comp]
    refine hruniq c _ ⟨?_, ?_⟩
    · rw [χ'.root_point h]
      subst e
      rfl
    · have h₀ : c.lift l₀.chain.operation = c.lift (m ≫ χ').chain.operation := by rw [h₃]
      refine (RootedGlobalChain.Hom.comp_root m χ' h₀ (hlift c) h).symm.trans ?_
      exact root_congr h₃ h₀ rfl

end LanglandsSpectral.RootedGlobalChain
