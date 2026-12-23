import Canon.Lemmas.InfinityCat.Operators.Diagrams
import Canon.Lemmas.LanglandsTheory.Sections.CoCartesianValues
import Canon.Lemmas.LanglandsTheory.Sections.CounitTensor
import Canon.Lemmas.LanglandsTheory.Sections.ValueArrows

/-!
# The square of counits at an output

Let two triangles of a family, over an arrow followed and preceded by an identity, share their long
side, the first short side of the first being pulled back from spaces that are the base and the
second short side of the second coCartesian.  If the vertical sides are, at an output, a counit at
one input, invertible at the others and a counit at the output, the pulled-back side has a
universal arrow between values on the base, provided pullback has a right adjoint on the objects
over `{*, 1}` with invertible projection maps.

See more: Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.4.

## Main results

* `LanglandsTheory.Sections.UnderFamily.isUniversalArrow_baseValues_of_square`.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral InfinityCat.Operators

noncomputable section

namespace LanglandsTheory.Sections

section Chase

variable {C : Type*} [Category* C] {y y' x₀ x₀' w w' v v' t : C}

/-- Two factorisations through identified objects agree at a position. -/
theorem comp_position_eq {i : y' ⟶ x₀} {q : x₀' ⟶ w} {π : w ⟶ t} {m : x₀' ⟶ v} {φ : v ⟶ t}
    {hy : y = y'} {h₀ h₀' : x₀ = x₀'} {h₁ : v = v'} {h₂ : v' = v} (hm : m ≫ φ = q ≫ π) :
    eqToHom hy ≫ i ≫ eqToHom h₀ ≫ q ≫ π =
      (eqToHom hy ≫ i ≫ (eqToHom h₀' ≫ m ≫ eqToHom h₁) ≫ eqToHom h₂) ≫ φ := by
  subst hy h₀ h₁
  simp [hm]

/-- Two factorisations through identified objects agree at the output. -/
theorem comp_output_eq {i : y' ⟶ x₀} {s : y' ⟶ w} {φ : w ⟶ t} {mA : x₀ ⟶ t} {mB : x₀' ⟶ v}
    {hy hy' : y = y'} {h₀ : x₀ = x₀'} {h₁ : v = t} {h₁' : t = v} {hw : w = w'} {hw' : w' = w}
    (hA : s ≫ φ = i ≫ mA) (hm : mA = eqToHom h₀ ≫ mB ≫ eqToHom h₁) :
    (eqToHom hy' ≫ s ≫ eqToHom hw) ≫ eqToHom hw' ≫ φ ≫ eqToHom h₁' =
      eqToHom hy ≫ i ≫ eqToHom h₀ ≫ mB := by
  subst hy h₀ h₁ hw hm
  simpa using hA

end Chase

namespace UnderFamily

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W W' K : SSet.{w}}
  [Quasicategory B] {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {ω' : W' ⟶ nerve (Operation π)} {β' : W' ⟶ B} [IsIso (lift ω' β')]
  {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B} {ρ₀ : Operation π}

/-- The chain of an identity followed by an arrow. -/
abbrev preChain (c : ComposableArrows O 1) : ComposableArrows O 2 :=
  c.whiskerLeft (SimplexCategory.σ (0 : Fin 2)).toOrderHom.monotone.functor

variable (P : UnderFamily ω β a ρ₀) (hq : IsCoCartesianFamily p)

omit [IsIso (lift ω' β')] in
include hq in
/-- The step to the last level is universal if the last side is coCartesian. -/
theorem isUniversalArrow_valueStep_lastSide {σ : ComposableArrows O 2} {s : partPoints ω σ ⟶ E}
    (hs : IsCorrespondenceSection ω β p σ s)
    (h : ∀ e, IsCoCartesianEdge p
      ((partPoints.restrict ω σ (SimplexCategory.δ (0 : Fin 3)).toOrderHom ≫ s).app (op ⦋1⦌) e))
    {r : Fin (π.obj (σ.obj 2)).card} {x : SubOperation π σ}
    (u : ρ₀ ⟶ (SubOperation.toOperation σ).obj x)
    (q : x ⟶ ⟨0, 1, 2, Fin.zero_le _, by decide, r⟩) (q' : x ⟶ ⟨2, 2, 2, le_rfl, le_rfl, r⟩)
    (f : (⟨0, 1, 2, Fin.zero_le _, by decide, r⟩ : SubOperation π σ) ⟶
      ⟨2, 2, 2, le_rfl, le_rfl, r⟩) :
    IsUniversalArrow (sectionsIndex p a) (P.valueStep hs u q q' f) := by
  have le12 : (1 : Fin 3) ≤ 2 := by decide
  let z₁ : SubOperation π σ := ⟨1, 1, 2, le_rfl, le12, r⟩
  let z₂ : SubOperation π σ := ⟨1, 2, 2, le12, le_rfl, r⟩
  let k₁ : (⟨0, 1, 2, Fin.zero_le _, le12, r⟩ : SubOperation π σ) ⟶ z₁ :=
    ⟨Fin.zero_le _, le_rfl, le_rfl, positionMap_map_self r⟩
  let k₂ : z₁ ⟶ z₂ := ⟨le_rfl, le12, le_rfl, positionMap_map_self r⟩
  let k₃ : z₂ ⟶ ⟨2, 2, 2, le_rfl, le_rfl, r⟩ := ⟨le12, le_rfl, le_rfl, positionMap_map_self r⟩
  have h₁ : IsUniversalArrow (sectionsIndex p a) (P.valueStep hs u q (q ≫ k₁) k₁) :=
    P.isUniversalArrow_values_map_of_level_eq hs hq u _ rfl
  have h₂ : IsUniversalArrow (sectionsIndex p a)
      (P.valueStep hs u (q ≫ k₁) (q ≫ k₁ ≫ k₂) k₂) :=
    P.isUniversalArrow_values_map hs hq u _ fun e he => by
      obtain ⟨e', rfl⟩ := exists_restrict_eq (SimplexCategory.δ (0 : Fin 3)).toOrderHom
        (advanceHom (σ.whiskerLeft
          (SimplexCategory.δ (0 : Fin 3)).toOrderHom.monotone.functor) r) e he
      exact h e'
  have h₃ : IsUniversalArrow (sectionsIndex p a)
      (P.valueStep hs u (q ≫ k₁ ≫ k₂) q' k₃) :=
    P.isUniversalArrow_values_map_of_level_eq hs hq u _ rfl
  have h' := (h₁.comp h₂).comp h₃
  rwa [P.valueStep_comp_valueStep hs u q (q ≫ k₁) (q ≫ k₁ ≫ k₂) k₁ k₂ (k₁ ≫ k₂),
    P.valueStep_comp_valueStep hs u q (q ≫ k₁ ≫ k₂) q' (k₁ ≫ k₂) k₃ f] at h'

variable (g : W ⟶ W') (hgω : g ≫ ω' = ω) (hgβ : g ≫ β' = β)

include hq hgω hgβ in
/-- **The square of counits at an output.** -/
theorem isUniversalArrow_baseValues_of_square
    {Γ : Colours (isOperatorCategory_sectionsIndex hq a) ⥤
      Colours (isOperatorCategory_sectionsIndex hq (𝟙 B))}
    (adj : colourFunctor (isOperatorCategory_sectionsIndex hq (𝟙 B))
      (isOperatorCategory_sectionsIndex hq a)
      (sectionsOperatorMap hq a (Category.comp_id a)) ⊣ Γ)
    (hproj : ∀ Z A, IsIso (adj.projectionMap Z A))
    {c : ComposableArrows O 1} (r : Fin (π.obj (c.obj 1)).card)
    {n : ℕ} (hn : (inputPart c r).leaves.card = n + 1) (i₀ : Fin (n + 1))
    {sA : partPoints ω (idChain c) ⟶ E} (hsA : IsCorrespondenceSection ω β p (idChain c) sA)
    {sB : partPoints ω (preChain c) ⟶ E} (hsB : IsCorrespondenceSection ω β p (preChain c) sB)
    {sε : partPoints ω' ((idChain c).whiskerLeft
      (SimplexCategory.δ (2 : Fin 3)).toOrderHom.monotone.functor) ⟶ E}
    (hsε : IsCorrespondenceSection ω' β' p _ sε)
    (hA : partPoints.restrict ω (idChain c) (SimplexCategory.δ (2 : Fin 3)).toOrderHom ≫ sA =
      partPoints.map g hgω _ ≫ sε)
    (hd : (⟨_, _, hsA.restrict ω β p (SimplexCategory.δ (1 : Fin 3)).toOrderHom⟩ :
        (correspondenceFamily ω β p).obj (op ⦋1⦌)) =
      ⟨_, _, hsB.restrict ω β p (SimplexCategory.δ (1 : Fin 3)).toOrderHom⟩)
    (hB : ∀ e, IsCoCartesianEdge p
      ((partPoints.restrict ω (preChain c) (SimplexCategory.δ (0 : Fin 3)).toOrderHom ≫ sB).app
        (op ⦋1⦌) e))
    (uA : ρ₀ ⟶ (SubOperation.toOperation (idChain c)).obj ⟨0, 0, 2, le_rfl, Fin.zero_le _, r⟩)
    (uB : ρ₀ ⟶ (SubOperation.toOperation (preChain c)).obj ⟨0, 0, 2, le_rfl, Fin.zero_le _, r⟩)
    (hpre : HEq uA.pre uB.pre) (hpost : HEq uA.post uB.post)
    (hiso : ∀ (i : Fin (n + 1)) (q₁ : (⟨0, 0, 2, le_rfl, Fin.zero_le _, r⟩ :
          SubOperation π (preChain c)) ⟶
        ⟨0, 0, 1, le_rfl, Fin.zero_le _, (inputPart c r).leaves.orderEmbOfFin hn i⟩)
      (q₀ : (⟨0, 0, 2, le_rfl, Fin.zero_le _, r⟩ : SubOperation π (preChain c)) ⟶
        ⟨0, 0, 0, le_rfl, le_rfl, (inputPart c r).leaves.orderEmbOfFin hn i⟩)
      (q : (⟨0, 0, 2, le_rfl, Fin.zero_le _, r⟩ : SubOperation π (preChain c)) ⟶
        ⟨1, 1, 1, le_rfl, le_rfl, (inputPart c r).leaves.orderEmbOfFin hn i⟩)
      (f₀ : _ ⟶ _) (f : _ ⟶ _) (φ : (P.values hsB uB).obj (Under.mk q₀) ⟶
        (P.values hsB uB).obj (Under.mk q)),
      P.valueStep hsB uB q₁ q₀ f₀ ≫ φ = P.valueStep hsB uB q₁ q f →
        (i ≠ i₀ → IsIso φ) ∧ (i = i₀ → ∀ (k : inputPart ((idChain c).whiskerLeft
            (SimplexCategory.δ (2 : Fin 3)).toOrderHom.monotone.functor) r ⟶
          ⟨0, 0, 0, le_rfl, le_rfl, (inputPart c r).leaves.orderEmbOfFin hn i⟩)
          (z : Colour (sectionsIndex p (𝟙 B)))
          (_ : z.1 = (baseValues hsε (Under.forget _)).obj (Under.mk k))
          (h : (sectionsOperatorMap hq a (Category.comp_id a)).functor.obj z.1 = _),
            IsCounitAt (sectionsOperatorMap hq a (Category.comp_id a)) z (eqToHom h ≫ φ)))
    (hcounit : ∀ (q₁ : (⟨0, 0, 2, le_rfl, Fin.zero_le _, r⟩ : SubOperation π (idChain c)) ⟶
        ⟨0, 1, 2, Fin.zero_le _, by decide, r⟩)
      (q₀ : (⟨0, 0, 2, le_rfl, Fin.zero_le _, r⟩ : SubOperation π (idChain c)) ⟶
        ⟨1, 1, 1, le_rfl, le_rfl, r⟩)
      (q : (⟨0, 0, 2, le_rfl, Fin.zero_le _, r⟩ : SubOperation π (idChain c)) ⟶
        ⟨2, 2, 2, le_rfl, le_rfl, r⟩)
      (f₀ : _ ⟶ _) (f : _ ⟶ _) (φ : (P.values hsA uA).obj (Under.mk q₀) ⟶
        (P.values hsA uA).obj (Under.mk q)),
      P.valueStep hsA uA q₁ q₀ f₀ ≫ φ = P.valueStep hsA uA q₁ q f →
        ∀ (k : inputPart ((idChain c).whiskerLeft
            (SimplexCategory.δ (2 : Fin 3)).toOrderHom.monotone.functor) r ⟶
          ⟨1, 1, 1, le_rfl, le_rfl, r⟩) (z : Colour (sectionsIndex p (𝟙 B)))
          (_ : z.1 = (baseValues hsε (Under.forget _)).obj (Under.mk k))
          (h : (sectionsOperatorMap hq a (Category.comp_id a)).functor.obj z.1 = _),
            IsCounitAt (sectionsOperatorMap hq a (Category.comp_id a)) z (eqToHom h ≫ φ))
    (f : inputPart ((idChain c).whiskerLeft
        (SimplexCategory.δ (2 : Fin 3)).toOrderHom.monotone.functor) r ⟶ ⟨1, 1, 1, le_rfl, le_rfl, r⟩) :
    IsUniversalArrow (sectionsIndex p (𝟙 B))
      ((baseValues hsε (Under.forget (inputPart ((idChain c).whiskerLeft
        (SimplexCategory.δ (2 : Fin 3)).toOrderHom.monotone.functor) r))).map
          (Under.homMk f (Subsingleton.elim (α := SubOperation.Hom _ _) _ _) :
            Under.mk (𝟙 _) ⟶ Under.mk f)) := by
  have := quasicategory_tensor_NFin B
  let R := sectionsOperatorMap hq a (Category.comp_id a)
  let δ₂ := (SimplexCategory.δ (2 : Fin 3)).toOrderHom
  let δ₁ := (SimplexCategory.δ (1 : Fin 3)).toOrderHom
  let cε := (idChain c).whiskerLeft δ₂.monotone.functor
  let b : Fin (n + 1) → Fin (π.obj (c.obj 0)).card := (inputPart c r).leaves.orderEmbOfFin hn
  have hb : ∀ i, positionMap π (c.map (homOfLE (Fin.zero_le (1 : Fin 2)))) (b i) = some r :=
    fun i => SubOperation.mem_leaves.1 (Finset.orderEmbOfFin_mem _ hn i)
  -- parts of the pulled-back edge
  let ε1 : SubOperation π cε := inputPart cε r
  have qε0 : ∀ i, ε1 ⟶ (⟨0, 0, 0, le_rfl, le_rfl, b i⟩ : SubOperation π cε) := fun i =>
    ⟨le_rfl, le_rfl, Fin.zero_le _, hb i⟩
  -- parts of the first triangle
  let xA : SubOperation π (idChain c) := ⟨0, 0, 2, le_rfl, Fin.zero_le _, r⟩
  have h12 : positionMap π ((idChain c).map (homOfLE (by decide : (1 : Fin 3) ≤ 2))) r = some r :=
    positionMap_map_self (σ := c) (l := 1) r
  have le12 : (1 : Fin 3) ≤ 2 := by decide
  let a1 : SubOperation π (idChain c) := ⟨0, 0, 1, le_rfl, Fin.zero_le _, r⟩
  let a0 : Fin (n + 1) → SubOperation π (idChain c) := fun i => ⟨0, 0, 0, le_rfl, le_rfl, b i⟩
  let aN : SubOperation π (idChain c) := ⟨1, 1, 1, le_rfl, le_rfl, r⟩
  let a12 : SubOperation π (idChain c) := ⟨0, 1, 2, Fin.zero_le _, le12, r⟩
  let aM : SubOperation π (idChain c) := ⟨2, 2, 2, le_rfl, le_rfl, r⟩
  let qa1 : xA ⟶ a1 := ⟨le_rfl, le_rfl, le12, h12⟩
  let qa12 : xA ⟶ a12 := ⟨le_rfl, Fin.zero_le _, le_rfl, positionMap_map_self _⟩
  let qa0 : ∀ i, xA ⟶ a0 i := fun i => ⟨le_rfl, le_rfl, Fin.zero_le _, hb i⟩
  let qaN : xA ⟶ aN := ⟨Fin.zero_le _, Fin.zero_le _, le12, h12⟩
  let qaM : xA ⟶ aM := ⟨Fin.zero_le _, Fin.zero_le _, le_rfl, positionMap_map_self _⟩
  let f1N : a1 ⟶ aN := ⟨Fin.zero_le _, Fin.zero_le _, le_rfl, positionMap_map_self _⟩
  let f10 : ∀ i, a1 ⟶ a0 i := fun i => ⟨le_rfl, le_rfl, Fin.zero_le _, hb i⟩
  let f12N : a12 ⟶ aN := ⟨Fin.zero_le _, le_rfl, le12, h12⟩
  let f12M : a12 ⟶ aM := ⟨Fin.zero_le _, le12, le_rfl, positionMap_map_self _⟩
  have iA : IsIso (P.valueHom hsA uA qa1) :=
    P.isIso_valueStep hsA uA hq (𝟙 xA) qa1 qa1 rfl (isIso_toFinPtd_map qa1 fun b' hb' => by
      rw [SubOperation.mem_leaves] at hb' ⊢
      exact hb')
  have iA12 : IsIso (P.valueStep hsA uA qa12 qaN f12N) :=
    P.isIso_valueStep hsA uA hq qa12 qaN f12N rfl (isIso_toFinPtd_map f12N fun b' hb' => by
      rw [SubOperation.mem_leaves] at hb' ⊢
      exact hb')
  -- parts of the second triangle
  let xB : SubOperation π (preChain c) := ⟨0, 0, 2, le_rfl, Fin.zero_le _, r⟩
  have h01 : ∀ i, positionMap π ((preChain c).map (homOfLE (Fin.zero_le (1 : Fin 3)))) (b i) =
      some (b i) := fun i => positionMap_map_self (σ := c) (l := 0) (b i)
  let b1 : Fin (n + 1) → SubOperation π (preChain c) := fun i =>
    ⟨0, 0, 1, le_rfl, Fin.zero_le _, b i⟩
  let b0 : Fin (n + 1) → SubOperation π (preChain c) := fun i => ⟨0, 0, 0, le_rfl, le_rfl, b i⟩
  let b11 : Fin (n + 1) → SubOperation π (preChain c) := fun i => ⟨1, 1, 1, le_rfl, le_rfl, b i⟩
  let b12 : SubOperation π (preChain c) := ⟨0, 1, 2, Fin.zero_le _, le12, r⟩
  let bM : SubOperation π (preChain c) := ⟨2, 2, 2, le_rfl, le_rfl, r⟩
  let qb12 : xB ⟶ b12 := ⟨le_rfl, Fin.zero_le _, le_rfl, positionMap_map_self _⟩
  let qb1 : ∀ i, xB ⟶ b1 i := fun i => ⟨le_rfl, le_rfl, le12, hb i⟩
  let qb0 : ∀ i, xB ⟶ b0 i := fun i => ⟨le_rfl, le_rfl, Fin.zero_le _, hb i⟩
  let qb11 : ∀ i, xB ⟶ b11 i := fun i => ⟨Fin.zero_le _, Fin.zero_le _, le12, hb i⟩
  let qbM : xB ⟶ bM := ⟨Fin.zero_le _, Fin.zero_le _, le_rfl, positionMap_map_self _⟩
  let g10 : ∀ i, b1 i ⟶ b0 i := fun i => ⟨le_rfl, le_rfl, Fin.zero_le _, h01 i⟩
  let g11 : ∀ i, b1 i ⟶ b11 i := fun i =>
    ⟨Fin.zero_le _, Fin.zero_le _, le_rfl, positionMap_map_self _⟩
  let g1211 : ∀ i, b12 ⟶ b11 i := fun i => ⟨Fin.zero_le _, le_rfl, le12, hb i⟩
  let g12M : b12 ⟶ bM := ⟨Fin.zero_le _, le12, le_rfl, positionMap_map_self _⟩
  have iB : ∀ i, IsIso (P.valueStep hsB uB (qb1 i) (qb0 i) (g10 i)) := fun i =>
    P.isIso_valueStep hsB uB hq (qb1 i) (qb0 i) (g10 i) rfl
      (isIso_toFinPtd_map (g10 i) fun b' hb' => by
        rw [SubOperation.mem_leaves] at hb' ⊢
        exact hb')
  -- the common long side and the arrows of the pulled-back edge
  have hdiag : ∀ {y : SubOperation π ((idChain c).whiskerLeft δ₁.monotone.functor)}
      {y' : SubOperation π ((preChain c).whiskerLeft δ₁.monotone.functor)} (_ : HEq y y')
      (k : inputPart ((idChain c).whiskerLeft δ₁.monotone.functor) r ⟶ y)
      (k' : inputPart ((preChain c).whiskerLeft δ₁.monotone.functor) r ⟶ y'),
      ∃ h₀ h₁, P.valueHom hsA uA ((SubOperation.restrict (idChain c) δ₁).map k) =
        eqToHom h₀ ≫ P.valueHom hsB uB ((SubOperation.restrict (preChain c) δ₁).map k') ≫
          eqToHom h₁ := fun hy k k' =>
    P.valueHom_restrict_congr hsA hsB δ₁ δ₁ hd (heq_part (congrArg Sigma.fst hd) rfl) hy k k'
      uA uB hpre hpost
  let V := baseValues hsε (Under.forget ε1)
  let kN : ε1 ⟶ (⟨1, 1, 1, le_rfl, le_rfl, r⟩ : SubOperation π cε) := f
  let z : Fin (n + 1) → Colour (sectionsIndex p (𝟙 B)) := fun i =>
    ⟨V.obj (Under.mk (qε0 i)), index_obj_eq_of_one hsε _ _ _ _ rfl⟩
  let N : Colour (sectionsIndex p (𝟙 B)) := ⟨V.obj (Under.mk kN), index_obj_eq_of_one hsε _ _ _ _ rfl⟩
  let y := V.obj (Under.mk (𝟙 ε1))
  have hy : (sectionsIndex p (𝟙 B)).obj y = FinPtd.of (n + 1) :=
    (index_obj_valuesAlong hsε _ _ _ _ _).trans (congrArg FinPtd.of hn)
  let π' : ∀ i, y ⟶ (z i).1 := fun i =>
    V.map (Under.homMk (qε0 i) (Subsingleton.elim (α := SubOperation.Hom _ _) _ _))
  have hlift := fun {w' : Under ε1} (φ : Under.mk (𝟙 ε1) ⟶ w')
      {ψ : FinPtd.of.{w} (n + 1) ⟶ FinPtd.of 1}
      (hw' : (sectionsIndex p (𝟙 B)).obj (V.obj w') = FinPtd.of 1) h =>
    isHomLift_valuesAlong_of_map_eq hsε _ _ _ _ φ hy hw' (ψ := ψ) h
  have hπ : IsOperatorTuple (sectionsIndex p (𝟙 B)) π' := fun i =>
    (isUniversalArrow_valuesAlong hsε (Under.forget ε1) _ (pairPoints_toOperation _)
      (pairPoints_base _) hq
      (Under.homMk (qε0 i) (Subsingleton.elim (α := SubOperation.Hom _ _) _ _) :
        Under.mk (𝟙 ε1) ⟶ Under.mk (qε0 i))
      rfl).isStronglyCocartesian (hlift (w' := Under.mk (qε0 i)) _ (z i).2
        (exists_toFinPtd_map_eq_rho (qε0 i) hn i leaves_eq_singleton))
  -- the tuple of the second triangle
  let VB := P.values hsB uB
  let z' : Fin (n + 1) → Colour (sectionsIndex p a) := fun i =>
    ⟨VB.obj (Under.mk (qb11 i)), index_obj_eq_of_one hsB _ _ _ _ rfl⟩
  let M : Colour (sectionsIndex p a) := ⟨VB.obj (Under.mk qbM), index_obj_eq_of_one hsB _ _ _ _ rfl⟩
  let x := VB.obj (Under.mk qb12)
  have hx : (sectionsIndex p a).obj x = FinPtd.of (n + 1) :=
    (P.index_obj_values hsB _ _).trans (congrArg FinPtd.of hn)
  have hliftB := fun {w' : Under xB} (φ : Under.mk qb12 ⟶ w')
      {ψ : FinPtd.of.{w} (n + 1) ⟶ FinPtd.of 1}
      (hw' : (sectionsIndex p a).obj (VB.obj w') = FinPtd.of 1) h =>
    isHomLift_valuesAlong_of_map_eq hsB _ _ _ _ φ hx hw' (ψ := ψ) h
  let π'' : ∀ i, x ⟶ (z' i).1 := fun i => P.valueStep hsB uB qb12 (qb11 i) (g1211 i)
  have hπ' : IsOperatorTuple (sectionsIndex p a) π'' := fun i =>
    (P.isUniversalArrow_values_map_of_level_eq hsB hq uB
      (Under.homMk (g1211 i) (Subsingleton.elim (α := SubOperation.Hom _ _) _ _) :
        Under.mk qb12 ⟶ Under.mk (qb11 i)) rfl).isStronglyCocartesian
      (hliftB (w' := Under.mk (qb11 i)) _ (z' i).2 (exists_toFinPtd_map_eq_rho (g1211 i) hn i leaves_eq_singleton))
  let θ' : x ⟶ M.1 := P.valueStep hsB uB qb12 qbM g12M
  have hθ' : IsUniversalArrow (sectionsIndex p a) θ' :=
    P.isUniversalArrow_valueStep_lastSide hq hsB hB uB qb12 qbM g12M
  have hθ'ψ : (sectionsIndex p a).IsHomLift
      (fun _ => some (0 : Fin 1) : FinPtd.of.{w} (n + 1) ⟶ FinPtd.of 1) θ' :=
    hliftB (w' := Under.mk qbM) _ M.2 (exists_toFinPtd_map_eq_merge g12M hn
      ((congrArg Finset.card leaves_eq_singleton).trans (Finset.card_singleton _))
      fun b' hb' => ⟨r, leaves_eq_singleton.ge (Finset.mem_singleton_self _),
        SubOperation.mem_leaves.1 hb'⟩)
  have hθψ : (sectionsIndex p (𝟙 B)).IsHomLift
      (fun _ => some (0 : Fin 1) : FinPtd.of.{w} (n + 1) ⟶ FinPtd.of 1)
      (V.map (Under.homMk kN (Subsingleton.elim (α := SubOperation.Hom _ _) _ _) :
        Under.mk (𝟙 ε1) ⟶ Under.mk kN)) :=
    hlift (w' := Under.mk kN) _ N.2 (exists_toFinPtd_map_eq_merge kN hn
      ((congrArg Finset.card leaves_eq_singleton).trans (Finset.card_singleton _))
      fun b' hb' => ⟨r, leaves_eq_singleton.ge (Finset.mem_singleton_self _),
        SubOperation.mem_leaves.1 hb'⟩)
  -- the comparisons
  obtain ⟨εN₀, εN₁, εN⟩ := P.map_baseValues_eq hsA g hgω hgβ δ₂ hsε hA kN qa1 qaN uA
  have hyA : R.functor.obj y = (P.values hsA uA).obj (Under.mk qa1) := εN₀
  have hgood : ∀ i, ∃ h : R.functor.obj (z i).1 = VB.obj (Under.mk (qb0 i)),
      R.functor.map (π' i) ≫ eqToHom h = eqToHom hyA ≫ inv (P.valueHom hsA uA qa1) ≫
        P.valueHom hsA uA (qa0 i) ≫ eqToHom (hdiag (y := ⟨0, 0, 0, le_rfl, le_rfl, b i⟩)
          (y' := ⟨0, 0, 0, le_rfl, le_rfl, b i⟩) (heq_part (congrArg Sigma.fst hd) rfl)
          ⟨le_rfl, le_rfl, Fin.zero_le _, hb i⟩
          ⟨le_rfl, le_rfl, Fin.zero_le _, hb i⟩).choose_spec.choose.symm := by
    intro i
    obtain ⟨e₀, e₁, e⟩ := P.map_baseValues_eq hsA g hgω hgβ δ₂ hsε hA (qε0 i) qa1 (qa0 i) uA
    refine ⟨e₁.symm.trans (hdiag (y := ⟨0, 0, 0, le_rfl, le_rfl, b i⟩)
      (y' := ⟨0, 0, 0, le_rfl, le_rfl, b i⟩) (heq_part (congrArg Sigma.fst hd) rfl)
      ⟨le_rfl, le_rfl, Fin.zero_le _, hb i⟩
      ⟨le_rfl, le_rfl, Fin.zero_le _, hb i⟩).choose_spec.choose.symm, ?_⟩
    refine (congrArg (· ≫ eqToHom _) e).trans ?_
    rw [← P.valueHom_comp_valueStep hsA uA qa1 (qa0 i) (f10 i)]
    simp only [Category.assoc, IsIso.inv_hom_id_assoc, eqToHom_trans]
    rfl
  let kdA : inputPart ((idChain c).whiskerLeft δ₁.monotone.functor) r ⟶
      ⟨1, 1, 1, le_rfl, le_rfl, r⟩ :=
    ⟨Fin.zero_le _, Fin.zero_le _, le_rfl, positionMap_map_self _⟩
  let kdB : inputPart ((preChain c).whiskerLeft δ₁.monotone.functor) r ⟶
      ⟨1, 1, 1, le_rfl, le_rfl, r⟩ :=
    ⟨Fin.zero_le _, Fin.zero_le _, le_rfl, positionMap_map_self _⟩
  obtain ⟨hdM₀', hdM₁', hdM'₀⟩ := hdiag (heq_part (congrArg Sigma.fst hd) rfl) kdA kdB
  have hdM₀ : (P.values hsA uA).obj (Under.mk (𝟙 xA)) = VB.obj (Under.mk (𝟙 xB)) := hdM₀'
  have hdM₁ : VB.obj (Under.mk qbM) = (P.values hsA uA).obj (Under.mk qaM) := hdM₁'
  have hdM : P.valueHom hsA uA qaM =
      eqToHom hdM₀ ≫ P.valueHom hsB uB qbM ≫ eqToHom hdM₁ := hdM'₀
  let e : R.functor.obj y ⟶ x := eqToHom hyA ≫ inv (P.valueHom hsA uA qa1) ≫ eqToHom hdM₀ ≫
    P.valueHom hsB uB qb12
  choose hz hzπ using hgood
  let φB : ∀ i, VB.obj (Under.mk (qb0 i)) ⟶ (z' i).1 := fun i =>
    inv (P.valueStep hsB uB (qb1 i) (qb0 i) (g10 i)) ≫ P.valueStep hsB uB (qb1 i) (qb11 i) (g11 i)
  have hφB := fun i => hiso i (qb1 i) (qb0 i) (qb11 i) (g10 i) (g11 i) (φB i)
    (IsIso.hom_inv_id_assoc _ _)
  have hφB' : ∀ i, (sectionsIndex p a).IsHomLift (𝟙 (FinPtd.of.{w} 1)) (eqToHom (hz i) ≫ φB i) := by
    intro i
    have h1 : (b1 i).leaves.card = 1 := card_leaves_eq_one (b i) fun a =>
      ⟨fun h => Option.some_injective _ ((positionMap_map_self (σ := c) (l := 0) a).symm.trans h),
        fun h => (positionMap_map_self (σ := c) (l := 0) a).trans (congrArg some h)⟩
    obtain ⟨e', he'⟩ := exists_index_map_eq_eqToHom hsB (Under.forget xB) _ _ _
      (Under.homMk (g10 i) (Subsingleton.elim (α := SubOperation.Hom _ _) _ _) :
        Under.mk (qb1 i) ⟶ Under.mk (qb0 i))
      (Under.homMk (g11 i) (Subsingleton.elim (α := SubOperation.Hom _ _) _ _) :
        Under.mk (qb1 i) ⟶ Under.mk (qb11 i))
      (exists_toFinPtd_map_eq_eqToHom (g10 i) h1
        ((congrArg Finset.card leaves_eq_singleton).trans (Finset.card_singleton _))
        fun a ha => ⟨b i, leaves_eq_singleton.ge (Finset.mem_singleton_self _),
          SubOperation.mem_leaves.1 ha⟩)
      (exists_toFinPtd_map_eq_eqToHom (g11 i) h1
        ((congrArg Finset.card leaves_eq_singleton).trans (Finset.card_singleton _))
        fun a ha => ⟨b i, leaves_eq_singleton.ge (Finset.mem_singleton_self _),
          SubOperation.mem_leaves.1 ha⟩)
      (φ := φB i) (IsIso.hom_inv_id_assoc _ _)
    exact IsHomLift.of_fac' _ _ _ ((R.obj_eq _).trans (z i).2) (z' i).2
      (by rw [Functor.map_comp, eqToHom_map, he']; simp)
  let cB : ∀ i, R.colour (z i) ⟶ z' i := fun i => ⟨eqToHom (hz i) ≫ φB i, hφB' i⟩
  have hec : ∀ i, e ≫ π'' i = R.op (π' i) ≫ (cB i).1 := by
    intro i
    change _ = R.functor.map (π' i) ≫ eqToHom (hz i) ≫ φB i
    rw [reassoc_of% (hzπ i)]
    obtain ⟨d₀, d₁, hd0⟩ := hdiag (y := ⟨0, 0, 0, le_rfl, le_rfl, b i⟩)
      (y' := ⟨0, 0, 0, le_rfl, le_rfl, b i⟩) (heq_part (congrArg Sigma.fst hd) rfl)
      ⟨le_rfl, le_rfl, Fin.zero_le _, hb i⟩ ⟨le_rfl, le_rfl, Fin.zero_le _, hb i⟩
    have hd0' : P.valueHom hsA uA (qa0 i) =
        eqToHom hdM₀ ≫ P.valueHom hsB uB (qb0 i) ≫ eqToHom d₁ := hd0
    have hB0 : P.valueHom hsB uB (qb0 i) ≫ φB i =
        P.valueHom hsB uB qb12 ≫ P.valueStep hsB uB qb12 (qb11 i) (g1211 i) := by
      rw [← P.valueHom_comp_valueStep hsB uB (qb1 i) (qb0 i) (g10 i), Category.assoc,
        IsIso.hom_inv_id_assoc, P.valueHom_comp_valueStep, P.valueHom_comp_valueStep]
    rw [hd0']
    simp only [e, π'', Category.assoc]
    exact comp_position_eq hB0
  let φA : (P.values hsA uA).obj (Under.mk qaN) ⟶ (P.values hsA uA).obj (Under.mk qaM) :=
    inv (P.valueStep hsA uA qa12 qaN f12N) ≫ P.valueStep hsA uA qa12 qaM f12M
  have hφA := hcounit qa12 qaN qaM f12N f12M φA (IsIso.hom_inv_id_assoc _ _)
  have hc'₀ : R.functor.obj N.1 = (P.values hsA uA).obj (Under.mk qaN) := εN₁.symm
  have hφA' : (sectionsIndex p a).IsHomLift (𝟙 (FinPtd.of.{w} 1))
      (eqToHom hc'₀ ≫ φA ≫ eqToHom hdM₁.symm) := by
    have h1 : a12.leaves.card = 1 := card_leaves_eq_one r fun a =>
      ⟨fun h => Option.some_injective _ ((positionMap_map_self (σ := c) (l := 1) a).symm.trans h),
        fun h => (positionMap_map_self (σ := c) (l := 1) a).trans (congrArg some h)⟩
    obtain ⟨e', he'⟩ := exists_index_map_eq_eqToHom hsA (Under.forget xA) _ _ _
      (Under.homMk f12N (Subsingleton.elim (α := SubOperation.Hom _ _) _ _) :
        Under.mk qa12 ⟶ Under.mk qaN)
      (Under.homMk f12M (Subsingleton.elim (α := SubOperation.Hom _ _) _ _) :
        Under.mk qa12 ⟶ Under.mk qaM)
      (exists_toFinPtd_map_eq_eqToHom f12N h1
        ((congrArg Finset.card leaves_eq_singleton).trans (Finset.card_singleton _))
        fun a ha => ⟨r, leaves_eq_singleton.ge (Finset.mem_singleton_self _),
          SubOperation.mem_leaves.1 ha⟩)
      (exists_toFinPtd_map_eq_eqToHom f12M h1
        ((congrArg Finset.card leaves_eq_singleton).trans (Finset.card_singleton _))
        fun a ha => ⟨r, leaves_eq_singleton.ge (Finset.mem_singleton_self _),
          SubOperation.mem_leaves.1 ha⟩)
      (φ := φA) (IsIso.hom_inv_id_assoc _ _)
    exact IsHomLift.of_fac' _ _ _ ((R.obj_eq _).trans N.2) M.2
      (by rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map, he']; simp)
  let c' : R.colour N ⟶ M := ⟨eqToHom hc'₀ ≫ φA ≫ eqToHom hdM₁.symm, hφA'⟩
  have hθ : R.op (V.map (Under.homMk kN (Subsingleton.elim (α := SubOperation.Hom _ _) _ _) :
      Under.mk (𝟙 ε1) ⟶ Under.mk kN)) ≫ c'.1 = e ≫ θ' := by
    refine (congrArg (· ≫ eqToHom hc'₀ ≫ φA ≫ eqToHom hdM₁.symm) εN).trans ?_
    have hA2 : P.valueStep hsA uA qa1 qaN f1N ≫ φA =
        inv (P.valueHom hsA uA qa1) ≫ P.valueHom hsA uA qaM := by
      rw [IsIso.eq_inv_comp, ← Category.assoc, P.valueHom_comp_valueStep,
        ← P.valueHom_comp_valueStep hsA uA qa12 qaN f12N, Category.assoc, IsIso.hom_inv_id_assoc,
        P.valueHom_comp_valueStep]
    refine (comp_output_eq (hy := hyA) (hw' := hc'₀) hA2 hdM).trans ?_
    simp only [e, θ', Category.assoc, P.valueHom_comp_valueStep]
  have hR₀ : ∀ V', Function.Bijective fun t : V' ⟶ z i₀ => ((colourFunctor
      (isOperatorCategory_sectionsIndex hq (𝟙 B)) (isOperatorCategory_sectionsIndex hq a) R).map t ≫
        cB i₀ : _ ⟶ z' i₀) :=
    ((hφB i₀).2 rfl (qε0 i₀) (z i₀) rfl (hz i₀) : IsCounitAt R (z i₀) (cB i₀).1).bijective _ _
  have hR₁ : ∀ V', Function.Bijective fun t : V' ⟶ N => ((colourFunctor
      (isOperatorCategory_sectionsIndex hq (𝟙 B)) (isOperatorCategory_sectionsIndex hq a) R).map t ≫
        c' : _ ⟶ M) := by
    have h := (hφA kN N rfl hc'₀).comp_isIso (eqToHom hdM₁.symm) ⟨_, eqToHom_map _ _⟩
    rw [Category.assoc] at h
    exact IsCounitAt.bijective (c := c') h _ _
  refine isUniversalArrow_of_counit_component R _ _ adj hproj hπ hy hπ' hx e cB hec i₀
    (fun i hi => ?_) hR₀ (ψ := fun _ => some (0 : Fin 1)) (fun _ => rfl) (N := N) hθψ hθ'ψ hθ' c'
    hR₁ hθ
  have := (hφB i).1 hi
  have : IsIso (cB i).1 := inferInstanceAs (IsIso (eqToHom (hz i) ≫ φB i))
  exact isIso_colourHom _

end UnderFamily

end LanglandsTheory.Sections

end
