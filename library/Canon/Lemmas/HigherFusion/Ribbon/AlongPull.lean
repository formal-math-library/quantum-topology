import Canon.Lemmas.HigherFusion.Ribbon.AlongInvariance
import Canon.Lemmas.HigherFusion.Ribbon.TruncationUnique

/-!
# Comparisons of the two products pulled back along a map

A map of triple simplicial spaces induces a functor of truncations.  Comparisons of the products
along a functor out of the second truncation give comparisons along the composite, and a map of
connected Segal spaces induces a braided monoidal functor.

## Main results

* `HigherFusion.AlongComparisons.pull`: the comparisons along the composite.
* `HigherFusion.nonempty_braided_map`: maps induce braided functors of truncations.
-/

universe v u w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

variable {E : Type w} [Category.{v} E] [MonoidalCategory E]

/-- An associativity law with its morphisms replaced by equal ones. -/
theorem associator_congr {a b c ab bc x : E} {u u' : b ⊗ c ⟶ bc} {z z' : a ⊗ bc ⟶ x}
    {v v' : a ⊗ b ⟶ ab} {y y' : ab ⊗ c ⟶ x} (hu : u' = u) (hz : z' = z) (hv : v' = v)
    (hy : y' = y) (h : (α_ a b c).hom ≫ (a ◁ u) ≫ z = (v ▷ c) ≫ y) :
    (α_ a b c).hom ≫ (a ◁ u') ≫ z' = (v' ▷ c) ≫ y' := by
  rw [hu, hz, hv, hy, h]

section OneDirection

variable {X X' : SimplicialObject (NUpleSimplicialSpace.{u} 1)} (φ : X ⟶ X')

/-- A map of simplicial objects commutes with the operators on objects. -/
theorem hoCatObj_app_map {a b : SimplexCategory} (f : b ⟶ a) (t : hoCat (X.obj (op a))) :
    (hoCat.map (φ.app (op b))).obj ((hoCat.map (X.map f.op)).obj t) =
      (hoCat.map (X'.map f.op)).obj ((hoCat.map (φ.app (op a))).obj t) :=
  congrArg (fun ψ => hoCat.mk (NUpleSimplicialSpace.objMap ψ t.as)) (φ.naturality f.op)

/-- A map of simplicial objects commutes with the operators on morphisms. -/
theorem app_map_comm {a b : SimplexCategory} (f : b ⟶ a) {t t' : hoCat (X.obj (op a))}
    (ψ : t ⟶ t') :
    (hoCat.map (φ.app (op b))).map ((hoCat.map (X.map f.op)).map ψ) ≫
        eqToHom (hoCatObj_app_map φ f t') =
      eqToHom (hoCatObj_app_map φ f t) ≫
        (hoCat.map (X'.map f.op)).map ((hoCat.map (φ.app (op a))).map ψ) := by
  have e : hoCat.map (X.map f.op) ⋙ hoCat.map (φ.app (op b)) =
      hoCat.map (φ.app (op a)) ⋙ hoCat.map (X'.map f.op) := by
    rw [← hoCat.map_comp, ← hoCat.map_comp, φ.naturality]
  have hψ := Functor.congr_hom e ψ
  simp only [Functor.comp_map] at hψ
  rw [hψ, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

variable {G : hoCat (X' _⦋1⦌) ⥤ E} {τ : ProductAlong G}

/-- The associativity at a point with its faces and edges named. -/
theorem ProductAlong.AssociatorAt.named {s : hoCat (X' _⦋3⦌)} (h : τ.AssociatorAt s)
    {t₀ t₁ t₂ t₃ : hoCat (X' _⦋2⦌)} (h₀ : t₀ = (hoCat.map (X'.δ 0)).obj s)
    (h₁ : t₁ = (hoCat.map (X'.δ 1)).obj s) (h₂ : t₂ = (hoCat.map (X'.δ 2)).obj s)
    (h₃ : t₃ = (hoCat.map (X'.δ 3)).obj s) {a b c ab bc x : hoCat (X' _⦋1⦌)}
    {p₀ : b = (hoCat.map (X'.δ 2)).obj t₀} {q₀ : c = (hoCat.map (X'.δ 0)).obj t₀}
    {s₀ : (hoCat.map (X'.δ 1)).obj t₀ = bc} {p₁ : ab = (hoCat.map (X'.δ 2)).obj t₁}
    {q₁ : c = (hoCat.map (X'.δ 0)).obj t₁} {s₁ : (hoCat.map (X'.δ 1)).obj t₁ = x}
    {p₂ : a = (hoCat.map (X'.δ 2)).obj t₂} {q₂ : bc = (hoCat.map (X'.δ 0)).obj t₂}
    {s₂ : (hoCat.map (X'.δ 1)).obj t₂ = x} {p₃ : a = (hoCat.map (X'.δ 2)).obj t₃}
    {q₃ : b = (hoCat.map (X'.δ 0)).obj t₃} {s₃ : (hoCat.map (X'.δ 1)).obj t₃ = ab} :
    (α_ (G.obj a) (G.obj b) (G.obj c)).hom ≫ (G.obj a ◁ τ.at t₀ p₀ q₀ s₀) ≫ τ.at t₂ p₂ q₂ s₂ =
      (τ.at t₃ p₃ q₃ s₃ ▷ G.obj c) ≫ τ.at t₁ p₁ q₁ s₁ := by
  subst h₀ h₁ h₂ h₃ p₃ q₃ s₃ q₁ q₂ s₂
  exact h

/-- The left unit law at an edge with its degenerate point and ends named. -/
theorem ProductAlong.LeftUnitorAt.named {ε : UnitAlong G} {w : hoCat (X' _⦋1⦌)}
    (h : τ.LeftUnitorAt ε w) {v : hoCat (X' _⦋0⦌)} (hv : v = (hoCat.map (X'.δ 1)).obj w)
    {e : hoCat (X' _⦋1⦌)} (he : (hoCat.map (X'.σ (0 : Fin 1))).obj v = e) {t : hoCat (X' _⦋2⦌)}
    (ht : t = (hoCat.map (X'.σ (0 : Fin 2))).obj w) {p : e = (hoCat.map (X'.δ 2)).obj t}
    {q : w = (hoCat.map (X'.δ 0)).obj t} {s : (hoCat.map (X'.δ 1)).obj t = w} :
    (λ_ (G.obj w)).hom = ((ε.hom.app v ≫ G.map (eqToHom he)) ⊗ₘ 𝟙 (G.obj w)) ≫ τ.at t p q s := by
  subst hv he ht
  rw [eqToHom_refl, G.map_id]
  erw [Category.comp_id]
  exact h

/-- The right unit law at an edge with its degenerate point and ends named. -/
theorem ProductAlong.RightUnitorAt.named {ε : UnitAlong G} {w : hoCat (X' _⦋1⦌)}
    (h : τ.RightUnitorAt ε w) {v : hoCat (X' _⦋0⦌)} (hv : v = (hoCat.map (X'.δ 0)).obj w)
    {e : hoCat (X' _⦋1⦌)} (he : (hoCat.map (X'.σ (0 : Fin 1))).obj v = e) {t : hoCat (X' _⦋2⦌)}
    (ht : t = (hoCat.map (X'.σ (1 : Fin 2))).obj w) {p : w = (hoCat.map (X'.δ 2)).obj t}
    {q : e = (hoCat.map (X'.δ 0)).obj t} {s : (hoCat.map (X'.δ 1)).obj t = w} :
    (ρ_ (G.obj w)).hom = (𝟙 (G.obj w) ⊗ₘ (ε.hom.app v ≫ G.map (eqToHom he))) ≫ τ.at t p q s := by
  subst hv he ht
  rw [eqToHom_refl, G.map_id]
  erw [Category.comp_id]
  exact h

variable (τ)

/-- A comparison of the product, pulled back. -/
def ProductAlong.pull : ProductAlong (X := X) (hoCat.map (φ.app (op ⦋1⦌)) ⋙ G) :=
  NatIso.ofComponents
    (fun t => (G.mapIso (eqToIso (hoCatObj_app_map φ (SimplexCategory.δ 2) t)) ⊗ᵢ
      G.mapIso (eqToIso (hoCatObj_app_map φ (SimplexCategory.δ 0) t))) ≪≫
        τ.app ((hoCat.map (φ.app (op ⦋2⦌))).obj t) ≪≫
          G.mapIso (eqToIso (hoCatObj_app_map φ (SimplexCategory.δ 1) t).symm))
    fun f => τ.at_naturality ((hoCat.map (φ.app (op ⦋2⦌))).map f) _ _ _
      (app_map_comm φ _ f) (app_map_comm φ _ f) (symm_comm (app_map_comm φ _ f)).symm

/-- Its value at a point. -/
theorem ProductAlong.pull_at (t : hoCat (X _⦋2⦌)) {a b c : hoCat (X _⦋1⦌)}
    (ha : a = (hoCat.map (X.δ 2)).obj t) (hb : b = (hoCat.map (X.δ 0)).obj t)
    (hc : (hoCat.map (X.δ 1)).obj t = c) :
    (τ.pull φ).at t ha hb hc = τ.at ((hoCat.map (φ.app (op ⦋2⦌))).obj t)
      ((congrArg (hoCat.map (φ.app (op ⦋1⦌))).obj ha).trans
        (hoCatObj_app_map φ (SimplexCategory.δ 2) t))
      ((congrArg (hoCat.map (φ.app (op ⦋1⦌))).obj hb).trans
        (hoCatObj_app_map φ (SimplexCategory.δ 0) t))
      ((hoCatObj_app_map φ (SimplexCategory.δ 1) t).symm.trans
        (congrArg (hoCat.map (φ.app (op ⦋1⦌))).obj hc)) := by
  subst ha hb hc
  simp only [ProductAlong.at, eqToHom_refl, CategoryTheory.Functor.map_id, id_tensorHom_id,
    Category.id_comp]
  exact Category.comp_id _

/-- A comparison of units, pulled back. -/
def UnitAlong.pull (ε : UnitAlong G) : UnitAlong (X := X) (hoCat.map (φ.app (op ⦋1⦌)) ⋙ G) :=
  NatIso.ofComponents
    (fun v => ε.app ((hoCat.map (φ.app (op ⦋0⦌))).obj v) ≪≫
      G.mapIso (eqToIso (hoCatObj_app_map φ (SimplexCategory.σ (0 : Fin 1)) v).symm))
    fun f => (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (ε.hom.naturality
      ((hoCat.map (φ.app (op ⦋0⦌))).map f))).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) ((G.map_comp _ _).symm.trans ((congrArg G.map
          (symm_comm (app_map_comm φ (SimplexCategory.σ (0 : Fin 1)) f))).trans
            (G.map_comp _ _)))).trans (Category.assoc _ _ _).symm)))

/-- Associators are pulled back. -/
theorem ProductAlong.isAssociator_pull (h : τ.IsAssociator) : (τ.pull φ).IsAssociator := fun t =>
  associator_congr (τ.pull_at φ _ _ _ _) (τ.pull_at φ _ _ _ _) (τ.pull_at φ _ _ _ _)
    (τ.pull_at φ _ _ _ _) ((h ((hoCat.map (φ.app (op ⦋3⦌))).obj t)).named (hoCatObj_app_map φ _ t)
      (hoCatObj_app_map φ _ t) (hoCatObj_app_map φ _ t) (hoCatObj_app_map φ _ t))

/-- Left unitors are pulled back. -/
theorem ProductAlong.isLeftUnitor_pull {ε : UnitAlong G} (h : τ.IsLeftUnitor ε) :
    (τ.pull φ).IsLeftUnitor (ε.pull φ) := fun w =>
  ((h ((hoCat.map (φ.app (op ⦋1⦌))).obj w)).named (hoCatObj_app_map φ _ w)
    (hoCatObj_app_map φ (SimplexCategory.σ (0 : Fin 1)) ((hoCat.map (X.δ 1)).obj w)).symm
    (hoCatObj_app_map φ _ w)).trans
    (congrArg (((ε.pull φ).hom.app ((hoCat.map (X.δ 1)).obj w) ⊗ₘ 𝟙 _) ≫ ·)
      (τ.pull_at φ _ _ _ _).symm)

/-- Right unitors are pulled back. -/
theorem ProductAlong.isRightUnitor_pull {ε : UnitAlong G} (h : τ.IsRightUnitor ε) :
    (τ.pull φ).IsRightUnitor (ε.pull φ) := fun w =>
  ((h ((hoCat.map (φ.app (op ⦋1⦌))).obj w)).named (hoCatObj_app_map φ _ w)
    (hoCatObj_app_map φ (SimplexCategory.σ (0 : Fin 1)) ((hoCat.map (X.δ 0)).obj w)).symm
    (hoCatObj_app_map φ _ w)).trans
    (congrArg ((𝟙 _ ⊗ₘ (ε.pull φ).hom.app ((hoCat.map (X.δ 0)).obj w)) ≫ ·)
      (τ.pull_at φ _ _ _ _).symm)

end OneDirection

section TwoDirections

variable {Y Y' : NUpleSimplicialSpace.{u} (2 + 1)} (φ : Y ⟶ Y')

/-- The map along the first direction. -/
def firstDirectionMap (b : SimplexCategory) : firstDirection Y b ⟶ firstDirection Y' b :=
  Functor.whiskerRight (NUpleSimplicialSpace.curryMap φ) _

/-- The map along the second direction. -/
def secondDirectionMap (a : SimplexCategory) : secondDirection Y a ⟶ secondDirection Y' a :=
  NUpleSimplicialSpace.curryMap ((NUpleSimplicialSpace.curryMap φ).app (op a))

/-- The functor of truncations of a map. -/
abbrev truncationMap : BraidedTruncation Y ⥤ BraidedTruncation Y' :=
  hoCat.map ((firstDirectionMap φ ⦋1⦌).app (op ⦋1⦌))

variable [BraidedCategory E]

/-- An interchange with its morphisms replaced by equal ones. -/
theorem interchange_congr {a b c d ab cd ac bd x : E} {t₁ t₁' : a ⊗ b ⟶ ab}
    {t₂ t₂' : c ⊗ d ⟶ cd} {u u' : ab ⊗ cd ⟶ x} {u₁ u₁' : a ⊗ c ⟶ ac} {u₂ u₂' : b ⊗ d ⟶ bd}
    {t t' : ac ⊗ bd ⟶ x} (e₁ : t₁' = t₁) (e₂ : t₂' = t₂) (e : u' = u) (f₁ : u₁' = u₁)
    (f₂ : u₂' = u₂) (f : t' = t)
    (h : (t₁ ⊗ₘ t₂) ≫ u = tensorμ a b c d ≫ (u₁ ⊗ₘ u₂) ≫ t) :
    (t₁' ⊗ₘ t₂') ≫ u' = tensorμ a b c d ≫ (u₁' ⊗ₘ u₂') ≫ t' := by
  rw [e₁, e₂, e, f₁, f₂, f, h]

variable {G : BraidedTruncation Y' ⥤ E} {τ : ProductAlong (X := firstDirection Y' ⦋1⦌) G}
  {υ : ProductAlong (X := secondDirection Y' ⦋1⦌) G}

/-- The interchange at a square with its rows, columns and edges named. -/
theorem InterchangeAlongAt.named {t : hoCat ((firstDirection Y' ⦋2⦌).obj (op ⦋2⦌))}
    (h : InterchangeAlongAt τ υ t) {r : Fin 3 → hoCat ((firstDirection Y' ⦋1⦌).obj (op ⦋2⦌))}
    (hr : ∀ i, r i = (hoCat.map ((secondDirection Y' ⦋2⦌).map (SimplexCategory.δ i).op)).obj t)
    {k : Fin 3 → hoCat ((secondDirection Y' ⦋1⦌).obj (op ⦋2⦌))}
    (hk : ∀ i, k i = (hoCat.map ((firstDirection Y' ⦋2⦌).map (SimplexCategory.δ i).op)).obj t)
    {a b c d ab cd ac bd x : BraidedTruncation Y'}
    {p₂ : a = (hoCat.map ((firstDirection Y' ⦋1⦌).δ 2)).obj (r 2)}
    {q₂ : b = (hoCat.map ((firstDirection Y' ⦋1⦌).δ 0)).obj (r 2)}
    {s₂ : (hoCat.map ((firstDirection Y' ⦋1⦌).δ 1)).obj (r 2) = ab}
    {p₀ : c = (hoCat.map ((firstDirection Y' ⦋1⦌).δ 2)).obj (r 0)}
    {q₀ : d = (hoCat.map ((firstDirection Y' ⦋1⦌).δ 0)).obj (r 0)}
    {s₀ : (hoCat.map ((firstDirection Y' ⦋1⦌).δ 1)).obj (r 0) = cd}
    {p₁ : ac = (hoCat.map ((firstDirection Y' ⦋1⦌).δ 2)).obj (r 1)}
    {q₁ : bd = (hoCat.map ((firstDirection Y' ⦋1⦌).δ 0)).obj (r 1)}
    {s₁ : (hoCat.map ((firstDirection Y' ⦋1⦌).δ 1)).obj (r 1) = x}
    {p₂' : a = (hoCat.map ((secondDirection Y' ⦋1⦌).δ 2)).obj (k 2)}
    {q₂' : c = (hoCat.map ((secondDirection Y' ⦋1⦌).δ 0)).obj (k 2)}
    {s₂' : (hoCat.map ((secondDirection Y' ⦋1⦌).δ 1)).obj (k 2) = ac}
    {p₀' : b = (hoCat.map ((secondDirection Y' ⦋1⦌).δ 2)).obj (k 0)}
    {q₀' : d = (hoCat.map ((secondDirection Y' ⦋1⦌).δ 0)).obj (k 0)}
    {s₀' : (hoCat.map ((secondDirection Y' ⦋1⦌).δ 1)).obj (k 0) = bd}
    {p₁' : ab = (hoCat.map ((secondDirection Y' ⦋1⦌).δ 2)).obj (k 1)}
    {q₁' : cd = (hoCat.map ((secondDirection Y' ⦋1⦌).δ 0)).obj (k 1)}
    {s₁' : (hoCat.map ((secondDirection Y' ⦋1⦌).δ 1)).obj (k 1) = x} :
    (τ.at (r 2) p₂ q₂ s₂ ⊗ₘ τ.at (r 0) p₀ q₀ s₀) ≫ υ.at (k 1) p₁' q₁' s₁' =
      tensorμ (G.obj a) (G.obj b) (G.obj c) (G.obj d) ≫
        (υ.at (k 2) p₂' q₂' s₂' ⊗ₘ υ.at (k 0) p₀' q₀' s₀') ≫ τ.at (r 1) p₁ q₁ s₁ := by
  obtain rfl := funext hr
  obtain rfl := funext hk
  subst p₂ q₂ s₂ p₀ q₀ s₀ p₁ q₁ s₁'
  exact h

/-- The interchange is pulled back. -/
theorem isInterchangeAlong_pull (h : IsInterchangeAlong τ υ) :
    IsInterchangeAlong (Y := Y) (G := truncationMap φ ⋙ G) (τ.pull (firstDirectionMap φ ⦋1⦌))
      (ProductAlong.pull (X' := secondDirection Y' ⦋1⦌) (secondDirectionMap φ ⦋1⦌) υ) := fun t =>
  interchange_congr (τ.pull_at _ _ _ _ _) (τ.pull_at _ _ _ _ _)
    (ProductAlong.pull_at (X' := secondDirection Y' ⦋1⦌) _ υ _ _ _ _)
    (ProductAlong.pull_at (X' := secondDirection Y' ⦋1⦌) _ υ _ _ _ _)
    (ProductAlong.pull_at (X' := secondDirection Y' ⦋1⦌) _ υ _ _ _ _)
    (τ.pull_at _ _ _ _ _)
    ((h ((hoCat.map ((firstDirectionMap φ ⦋2⦌).app (op ⦋2⦌))).obj t)).named
      (r := fun i => (hoCat.map ((firstDirectionMap φ ⦋1⦌).app (op ⦋2⦌))).obj
        ((hoCat.map ((secondDirection Y ⦋2⦌).map (SimplexCategory.δ i).op)).obj t))
      (fun i => hoCatObj_app_map (secondDirectionMap φ ⦋2⦌) (SimplexCategory.δ i) t)
      (k := fun i => (hoCat.map ((secondDirectionMap φ ⦋1⦌).app (op ⦋2⦌))).obj
        ((hoCat.map ((firstDirection Y ⦋2⦌).map (SimplexCategory.δ i).op)).obj t))
      (fun i => hoCatObj_app_map (firstDirectionMap φ ⦋2⦌) (SimplexCategory.δ i) t))

/-- **The comparisons along the composite with the functor of a map.** -/
def AlongComparisons.pull (A : AlongComparisons G) : AlongComparisons (truncationMap φ ⋙ G) where
  tensorIso := A.tensorIso.pull (firstDirectionMap φ ⦋1⦌)
  unitIso := UnitAlong.pull (firstDirectionMap φ ⦋1⦌) A.unitIso
  stackIso :=
    ProductAlong.pull (X' := secondDirection Y' ⦋1⦌) (secondDirectionMap φ ⦋1⦌) A.stackIso
  stackUnitIso :=
    UnitAlong.pull (X' := secondDirection Y' ⦋1⦌) (secondDirectionMap φ ⦋1⦌) A.stackUnitIso
  associator_eq := A.tensorIso.isAssociator_pull _ A.associator_eq
  leftUnitor_eq := A.tensorIso.isLeftUnitor_pull _ A.leftUnitor_eq
  stackLeftUnitor_eq :=
    ProductAlong.isLeftUnitor_pull (X' := secondDirection Y' ⦋1⦌) _ _ A.stackLeftUnitor_eq
  stackRightUnitor_eq :=
    ProductAlong.isRightUnitor_pull (X' := secondDirection Y' ⦋1⦌) _ _ A.stackRightUnitor_eq
  interchange_eq := isInterchangeAlong_pull φ A.interchange_eq

end TwoDirections

/-- **A map between connected triple Segal spaces induces a braided functor of truncations.** -/
theorem nonempty_braided_truncationMap {Y Y' : NUpleSimplicialSpace.{0} (2 + 1)} (φ : Y ⟶ Y')
    (hY : IsNFoldSegal Y) (hc : IsJConnected 1 Y)
    [MonoidalCategory (BraidedTruncation Y)] [BraidedCategory (BraidedTruncation Y)]
    [m' : MonoidalCategory (BraidedTruncation Y')] [BraidedCategory (BraidedTruncation Y')]
    (B : BraidedTruncationComparisons Y) (B' : BraidedTruncationComparisons Y') :
    Nonempty (truncationMap φ).Braided := by
  let A : AlongComparisons (truncationMap φ) := B'.along.pull φ
  refine A.nonempty_braided hY hc B
    (ProductAlong.isRightUnitor_pull _ B'.along.tensorIso B'.rightUnitor_eq) fun v => ?_
  have aux : ∀ {v₁ : hoCat ((firstDirection Y' ⦋1⦌).obj (op ⦋0⦌))}
      {v₂ : hoCat ((secondDirection Y' ⦋1⦌).obj (op ⦋0⦌))} {x y : BraidedTruncation Y'}
      (v' : hoCat ((firstDirection Y' ⦋0⦌).obj (op ⦋0⦌)))
      (_ : v₁ = (hoCat.map ((secondDirection Y' ⦋0⦌).σ (0 : Fin 1))).obj v')
      (_ : v₂ = (hoCat.map ((firstDirection Y' ⦋0⦌).σ (0 : Fin 1))).obj v')
      (p : (hoCat.map ((firstDirection Y' ⦋1⦌).σ (0 : Fin 1))).obj v₁ = x)
      (q : (hoCat.map ((secondDirection Y' ⦋1⦌).σ (0 : Fin 1))).obj v₂ = y) (r : y = x),
      B'.unitIso.hom.app v₁ ≫ eqToHom p = (B'.stackUnitIso.hom.app v₂ ≫ eqToHom q) ≫ eqToHom r := by
    rintro _ _ _ _ v' rfl rfl rfl rfl r
    rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.comp_id]
    exact B'.unit_eq v'
  have h := aux ((hoCat.map ((firstDirectionMap φ ⦋0⦌).app (op ⦋0⦌))).obj v)
    (hoCatObj_app_map (secondDirectionMap φ ⦋0⦌) (SimplexCategory.σ (0 : Fin 1)) v)
    (hoCatObj_app_map (firstDirectionMap φ ⦋0⦌) (SimplexCategory.σ (0 : Fin 1)) v)
    (hoCatObj_app_map (firstDirectionMap φ ⦋1⦌) (SimplexCategory.σ (0 : Fin 1))
      ((hoCat.map ((secondDirection Y ⦋0⦌).σ (0 : Fin 1))).obj v)).symm
    (hoCatObj_app_map (secondDirectionMap φ ⦋1⦌) (SimplexCategory.σ (0 : Fin 1))
      ((hoCat.map ((firstDirection Y ⦋0⦌).σ (0 : Fin 1))).obj v)).symm
    (congrArg (truncationMap φ).obj (hoCatObj_map_comm Y _ _ v))
  exact h.trans (congrArg (_ ≫ ·) (eqToHom_map (truncationMap φ) _).symm)

end HigherFusion

end
