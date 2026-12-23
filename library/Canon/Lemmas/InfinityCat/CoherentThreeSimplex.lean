import Canon.Lemmas.InfinityCat.CoherentChains
import Canon.Lemmas.InfinityCat.CoherentTriangle
import Canon.Lemmas.InfinityCat.CoherentRetract
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

/-!
# The homotopies of the faces of a tetrahedron of a coherent nerve

A 3-simplex of the homotopy coherent nerve gives a square of paths of maps from its first to its
last vertex: the two composites of the homotopies of its faces agree in the homotopy category of
the mapping object.

## Main results

* `CoherentNerve.exists_triangle_of_faces`: a 2-simplex with given edges is a triangle on them.
* `CoherentNerve.homMk_tetrahedron`: the relation.
-/

universe v u

open CategoryTheory Simplicial MonoidalCategory SimplicialCategory Opposite

noncomputable section

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The path through a middle vertex. -/
abbrev viaPath {J : Type v} [LinearOrder J] (a b c : J) (hab : a ≤ b) (hbc : b ≤ c) :
    SimplicialThickening.mk a ⟶ SimplicialThickening.mk c :=
  edgePath a b hab ≫ edgePath b c hbc

/-- The direct path maps to the one through a middle vertex. -/
def toViaPath {J : Type v} [LinearOrder J] (a b c : J) (hab : a ≤ b) (hbc : b ≤ c) :
    edgePath a c (hab.trans hbc) ⟶ viaPath a b c hab hbc := by
  refine ⟨⟨⟨?_⟩⟩⟩
  intro t ht
  rcases ht with rfl | rfl
  · exact Or.inl (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

variable {X Y Z : C}

/-- Triangles on the same vertices are equal only with equal maps and homotopies. -/
theorem triangle_eq_imp {f f' : X ⟶ Y} {g g' : Y ⟶ Z} {e e' : (sHom X Z) _⦋1⦌}
    {he : (sHom X Z).δ 0 e = homEquiv' X Z (f ≫ g)}
    {he' : (sHom X Z).δ 0 e' = homEquiv' X Z (f' ≫ g')}
    (h : triangle f g e he = triangle f' g' e' he') : f = f' ∧ g = g' ∧ e = e' := by
  have hf : ComposableArrows.mk₁ f = ComposableArrows.mk₁ f' := ofNerve_app_injective C _
    ((δ_two_triangle f g e he).symm.trans ((congrArg ((SimplicialNerve C).δ 2) h).trans
      (δ_two_triangle f' g' e' he')))
  have hg : ComposableArrows.mk₁ g = ComposableArrows.mk₁ g' := ofNerve_app_injective C _
    ((δ_zero_triangle f g e he).symm.trans ((congrArg ((SimplicialNerve C).δ 0) h).trans
      (δ_zero_triangle f' g' e' he')))
  have inj : ∀ {A B : C} {p q : A ⟶ B}, ComposableArrows.mk₁ p = ComposableArrows.mk₁ q →
      p = q := fun {A B p q} h => by
    exact (Functor.congr_hom h (homOfLE (Fin.zero_le 1 : (0 : Fin 2) ≤ 1))).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  obtain rfl := inj hf
  obtain rfl := inj hg
  exact ⟨rfl, rfl, triangle_injective f g he he' h⟩

/-- A 2-simplex with given edges is a triangle on them. -/
theorem exists_triangle_of_faces (S : (SimplicialNerve C) _⦋2⦌) (f : X ⟶ Y) (g : Y ⟶ Z)
    (h : X ⟶ Z)
    (h₂ : (SimplicialNerve C).δ 2 S = (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f))
    (h₀ : (SimplicialNerve C).δ 0 S = (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ g))
    (h₁ : (SimplicialNerve C).δ 1 S = (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ h)) :
    ∃ (e : (sHom X Z) _⦋1⦌) (he : (sHom X Z).δ 0 e = homEquiv' X Z (f ≫ g)),
      (sHom X Z).δ 1 e = homEquiv' X Z h ∧ S = triangle f g e he := by
  let S' : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 3))) C := S
  have hX : S'.obj ⟨⟨0⟩⟩ = X := congrArg (fun T : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin 2))) C => T.obj ⟨⟨0⟩⟩) h₂
  have hY : S'.obj ⟨⟨1⟩⟩ = Y := congrArg (fun T : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin 2))) C => T.obj ⟨⟨1⟩⟩) h₂
  have hZ : S'.obj ⟨⟨2⟩⟩ = Z := congrArg (fun T : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin 2))) C => T.obj ⟨⟨1⟩⟩) h₀
  subst hX hY hZ
  have inj : ∀ {A B : C} {p q : A ⟶ B}, (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ p) =
      (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ q) → p = q := fun {A B p q} h => by
    exact (Functor.congr_hom (ofNerve_app_injective C _ h)
      (homOfLE (Fin.zero_le 1 : (0 : Fin 2) ≤ 1))).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  have e₀ : S = triangle (edge₀₁ S') (edge₁₂ S') (twoCell S') (δ_zero_twoCell S') :=
    eq_triangle S'
  rw [e₀, δ_two_triangle] at h₂
  rw [e₀, δ_zero_triangle] at h₀
  rw [e₀, δ_one_triangle] at h₁
  obtain rfl := inj h₂
  obtain rfl := inj h₀
  exact ⟨twoCell S', δ_zero_twoCell S', (Equiv.symm_apply_eq _).1 (inj h₁), e₀⟩

section

variable (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 4))) C)

/-- The homotopy of the face on three vertices. -/
def cell (i j l : Fin 4) (hij : i ≤ j) (hjl : j ≤ l) :
    (sHom (S.obj ⟨⟨i⟩⟩) (S.obj ⟨⟨l⟩⟩)) _⦋1⦌ :=
  (S.map ⟨⟨i⟩⟩ ⟨⟨l⟩⟩).app (op ⦋1⦌) (ComposableArrows.mk₁
    (toViaPath (⟨i⟩ : ULift.{v} (Fin 4)) ⟨j⟩ ⟨l⟩ hij hjl))

end

/-- The image of a commutative square of a category is a relation in the homotopy category. -/
theorem homMk_square_of_nerve {J : Type v} [Category.{v} J] {W : SSet.{v}} (φ : nerve J ⟶ W)
    {i j j' l : J} (f : i ⟶ j) (g : j ⟶ l) (f' : i ⟶ j') (g' : j' ⟶ l) (hsq : f ≫ g = f' ≫ g')
    {a b c d : W _⦋0⦌} (A : SSet.Edge a b) (B : SSet.Edge b d) (A' : SSet.Edge a c)
    (B' : SSet.Edge c d) (hA : A.edge = φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f))
    (hB : B.edge = φ.app (op ⦋1⦌) (ComposableArrows.mk₁ g))
    (hA' : A'.edge = φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f'))
    (hB' : B'.edge = φ.app (op ⦋1⦌) (ComposableArrows.mk₁ g')) :
    SSet.Truncated.HomotopyCategory.homMk A.toTruncated ≫
        SSet.Truncated.HomotopyCategory.homMk B.toTruncated =
      SSet.Truncated.HomotopyCategory.homMk A'.toTruncated ≫
        SSet.Truncated.HomotopyCategory.homMk B'.toTruncated := by
  have hsrc : ∀ {p q : J} (h : p ⟶ q), W.δ 1 (φ.app (op ⦋1⦌) (ComposableArrows.mk₁ h)) =
      φ.app (op ⦋0⦌) (ComposableArrows.mk₀ p) := fun h =>
    (SSet.δ_naturality_apply φ 1 _).symm.trans (congrArg (φ.app _) (ComposableArrows.ext₀ rfl))
  have htgt : ∀ {p q : J} (h : p ⟶ q), W.δ 0 (φ.app (op ⦋1⦌) (ComposableArrows.mk₁ h)) =
      φ.app (op ⦋0⦌) (ComposableArrows.mk₀ q) := fun h =>
    (SSet.δ_naturality_apply φ 0 _).symm.trans (congrArg (φ.app _) (ComposableArrows.ext₀ rfl))
  have ha : a = φ.app (op ⦋0⦌) (ComposableArrows.mk₀ i) :=
    A.src_eq.symm.trans ((congrArg (W.δ 1) hA).trans (hsrc f))
  have hd : d = φ.app (op ⦋0⦌) (ComposableArrows.mk₀ l) :=
    B.tgt_eq.symm.trans ((congrArg (W.δ 0) hB).trans (htgt g))
  let L : SSet.Edge a d := SSet.Edge.mk (φ.app (op ⦋1⦌) (ComposableArrows.mk₁ (f ≫ g)))
    ((hsrc (f ≫ g)).trans ha.symm) ((htgt (f ≫ g)).trans hd.symm)
  have key : ∀ {j : J} (f₁ : i ⟶ j) (g₁ : j ⟶ l), f₁ ≫ g₁ = f ≫ g → ∀ {b : W _⦋0⦌}
      (A₁ : SSet.Edge a b) (B₁ : SSet.Edge b d), A₁.edge = φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f₁) →
      B₁.edge = φ.app (op ⦋1⦌) (ComposableArrows.mk₁ g₁) →
        SSet.Truncated.HomotopyCategory.homMk A₁.toTruncated ≫
          SSet.Truncated.HomotopyCategory.homMk B₁.toTruncated =
        SSet.Truncated.HomotopyCategory.homMk L.toTruncated := by
    intro j f₁ g₁ h b A₁ B₁ hA₁ hB₁
    refine SSet.Truncated.HomotopyCategory.homMk_comp_homMk (SSet.Edge.CompStruct.mk
      (φ.app (op ⦋2⦌) (ComposableArrows.mk₂ f₁ g₁)) ?_ ?_ ?_).toTruncated
    · exact (SSet.δ_naturality_apply φ 2 _).symm.trans
        ((congrArg (φ.app _) (nerve.δ₂_mk₂_eq f₁ g₁)).trans hA₁.symm)
    · exact (SSet.δ_naturality_apply φ 0 _).symm.trans
        ((congrArg (φ.app _) (nerve.δ₀_mk₂_eq f₁ g₁)).trans hB₁.symm)
    · refine (SSet.δ_naturality_apply φ 1 _).symm.trans
        ((congrArg (φ.app _) (nerve.δ₁_mk₂_eq f₁ g₁)).trans ?_)
      show _ = φ.app (op ⦋1⦌) (ComposableArrows.mk₁ (f ≫ g))
      rw [h]
  exact (key f g rfl A B hA hB).trans (key f' g' hsq.symm A' B' hA' hB').symm

/-- The homotopy of a face is the value at the path through the middle vertex. -/
theorem twoCell_face (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 4))) C)
    (θ : Fin 3 →o Fin 4) :
    twoCell ((SimplicialThickening.functor θ.uliftMap).comp SSet S) =
      (S.map ⟨⟨θ 0⟩⟩ ⟨⟨θ 2⟩⟩).app (op ⦋1⦌) (ComposableArrows.mk₁
        (toViaPath (⟨θ 0⟩ : ULift.{v} (Fin 4)) ⟨θ 1⟩ ⟨θ 2⟩ (θ.monotone (by decide))
          (θ.monotone (by decide)))) := by
  refine congrArg ((S.map ⟨⟨θ 0⟩⟩ ⟨⟨θ 2⟩⟩).app (op ⦋1⦌)) ?_
  refine Chains.ext (a := (⟨θ 0⟩ : ULift.{v} (Fin 4))) (b := ⟨θ 2⟩) fun i => ?_
  fin_cases i
  · exact Set.image_pair _ _ _
  · refine (Set.image_union _ _ _).trans ?_
    exact congrArg₂ (· ∪ ·) (Set.image_pair _ _ _) (Set.image_pair _ _ _)

/-- The map along a side of a face. -/
theorem underlying_face_edge
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 4))) C)
    (θ : Fin 3 →o Fin 4) (i j : Fin 3) (h : i ≤ j) :
    (underlying ((SimplicialThickening.functor θ.uliftMap).comp SSet S)).map
        (edgePath (⟨i⟩ : ULift.{v} (Fin 3)) ⟨j⟩ h) =
      (underlying S).map (edgePath (⟨θ i⟩ : ULift.{v} (Fin 4)) ⟨θ j⟩ (θ.monotone h)) := by
  rw [underlying_comp_map, underlying_functor_map_edgePath]
  rfl

variable {X₀ X₁ X₂ X₃ : C}

/-- **The relation of a tetrahedron.** -/
theorem homMk_tetrahedron (S : (SimplicialNerve C) _⦋3⦌) (f₀₁ : X₀ ⟶ X₁) (f₁₂ : X₁ ⟶ X₂)
    (f₂₃ : X₂ ⟶ X₃) (f₀₂ : X₀ ⟶ X₂) (f₁₃ : X₁ ⟶ X₃)
    {e₀₁₂ : (sHom X₀ X₂) _⦋1⦌} {e₀₁₃ e₀₂₃ : (sHom X₀ X₃) _⦋1⦌}
    {e₁₂₃ : (sHom X₁ X₃) _⦋1⦌}
    {h₀₁₂ : (sHom X₀ X₂).δ 0 e₀₁₂ = homEquiv' X₀ X₂ (f₀₁ ≫ f₁₂)}
    {h₀₁₃ : (sHom X₀ X₃).δ 0 e₀₁₃ = homEquiv' X₀ X₃ (f₀₁ ≫ f₁₃)}
    {h₀₂₃ : (sHom X₀ X₃).δ 0 e₀₂₃ = homEquiv' X₀ X₃ (f₀₂ ≫ f₂₃)}
    {h₁₂₃ : (sHom X₁ X₃).δ 0 e₁₂₃ = homEquiv' X₁ X₃ (f₁₂ ≫ f₂₃)}
    (h₃ : (SimplicialNerve C).δ 3 S = triangle f₀₁ f₁₂ e₀₁₂ h₀₁₂)
    (h₂ : (SimplicialNerve C).δ 2 S = triangle f₀₁ f₁₃ e₀₁₃ h₀₁₃)
    (h₁ : (SimplicialNerve C).δ 1 S = triangle f₀₂ f₂₃ e₀₂₃ h₀₂₃)
    (h₀ : (SimplicialNerve C).δ 0 S = triangle f₁₂ f₂₃ e₁₂₃ h₁₂₃)
    {a b c d : (sHom X₀ X₃) _⦋0⦌} (A : SSet.Edge a b) (B : SSet.Edge b d) (A' : SSet.Edge a c)
    (B' : SSet.Edge c d) (hA : A.edge = e₀₁₃)
    (hB : B.edge = sComp (constSimplex f₀₁ (op ⦋1⦌)) e₁₂₃) (hA' : A'.edge = e₀₂₃)
    (hB' : B'.edge = sComp e₀₁₂ (constSimplex f₂₃ (op ⦋1⦌))) :
    SSet.Truncated.HomotopyCategory.homMk A.toTruncated ≫
        SSet.Truncated.HomotopyCategory.homMk B.toTruncated =
      SSet.Truncated.HomotopyCategory.homMk A'.toTruncated ≫
        SSet.Truncated.HomotopyCategory.homMk B'.toTruncated := by
  let T : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 4))) C := S
  have hX₀ : T.obj ⟨⟨0⟩⟩ = X₀ := congrArg (fun U : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin 3))) C => U.obj ⟨⟨0⟩⟩) h₃
  have hX₁ : T.obj ⟨⟨1⟩⟩ = X₁ := congrArg (fun U : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin 3))) C => U.obj ⟨⟨1⟩⟩) h₃
  have hX₂ : T.obj ⟨⟨2⟩⟩ = X₂ := congrArg (fun U : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin 3))) C => U.obj ⟨⟨2⟩⟩) h₃
  have hX₃ : T.obj ⟨⟨3⟩⟩ = X₃ := congrArg (fun U : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin 3))) C => U.obj ⟨⟨2⟩⟩) h₀
  subst hX₀ hX₁ hX₂ hX₃
  obtain ⟨rfl, rfl, rfl⟩ := triangle_eq_imp ((eq_triangle _).symm.trans h₃)
  obtain ⟨-, rfl, rfl⟩ := triangle_eq_imp ((eq_triangle _).symm.trans h₂)
  obtain ⟨rfl, rfl, rfl⟩ := triangle_eq_imp ((eq_triangle _).symm.trans h₁)
  obtain ⟨-, -, rfl⟩ := triangle_eq_imp ((eq_triangle _).symm.trans h₀)
  let p (i j : Fin 4) (h : i ≤ j) :=
    edgePath (⟨i⟩ : ULift.{v} (Fin 4)) ⟨j⟩ h
  let w (i j l : Fin 4) (h : i ≤ j) (h' : j ≤ l) :=
    toViaPath (⟨i⟩ : ULift.{v} (Fin 4)) ⟨j⟩ ⟨l⟩ h h'
  have unique : ∀ (i j : Fin 4) (hij : i ≤ j), (∀ t, i ≤ t → t ≤ j → t = i ∨ t = j) →
      ∀ (d : SimplexCategoryᵒᵖ)
        (σ : ((SimplicialThickening.mk (⟨i⟩ : ULift.{v} (Fin 4))) ⟶[SSet] ⟨⟨j⟩⟩).obj d),
        (T.map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩).app d σ = constSimplex ((underlying T).map (p i j hij)) d :=
    fun i j hij h d σ => map_app_eq_constSimplex T _ (fun q => path_eq_edgePath_of_forall q
      fun t h₁ h₂ => (h t.down h₁ h₂).imp (ULift.ext t _) (ULift.ext t _)) d σ
  have hcomp : ∀ (i j l : Fin 4) (s : (Chains (⟨i⟩ : ULift.{v} (Fin 4)) ⟨j⟩ : SSet.{v}) _⦋1⦌)
      (s' : (Chains (⟨j⟩ : ULift.{v} (Fin 4)) ⟨l⟩ : SSet.{v}) _⦋1⦌),
      (T.map ⟨⟨i⟩⟩ ⟨⟨l⟩⟩).app (op ⦋1⦌) ((eComp SSet
          (SimplicialThickening.mk (⟨i⟩ : ULift.{v} (Fin 4))) ⟨⟨j⟩⟩ ⟨⟨l⟩⟩).app (op ⦋1⦌)
          (show ((Chains (⟨i⟩ : ULift.{v} (Fin 4)) ⟨j⟩) ⊗ Chains (⟨j⟩ : ULift.{v} (Fin 4)) ⟨l⟩ :
            SSet.{v}).obj (op ⦋1⦌) from (s, s'))) =
        sComp ((T.map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩).app (op ⦋1⦌) s) ((T.map ⟨⟨j⟩⟩ ⟨⟨l⟩⟩).app (op ⦋1⦌) s') :=
    fun i j l s s' => ConcreteCategory.congr_hom (congr_app (T.map_comp
      (SimplicialThickening.mk (⟨i⟩ : ULift.{v} (Fin 4))) (SimplicialThickening.mk ⟨j⟩)
      (SimplicialThickening.mk ⟨l⟩)) (op ⦋1⦌)) _
  let g : viaPath (⟨0⟩ : ULift.{v} (Fin 4)) ⟨1⟩ ⟨3⟩ (by decide : (0 : Fin 4) ≤ 1)
      (by decide : (1 : Fin 4) ≤ 3) ⟶ p 0 1 (by decide) ≫ viaPath (⟨1⟩ : ULift.{v} (Fin 4)) ⟨2⟩ ⟨3⟩
        (by decide : (1 : Fin 4) ≤ 2) (by decide : (2 : Fin 4) ≤ 3) := by
    refine ⟨⟨⟨?_⟩⟩⟩
    intro t ht
    change t ∈ ({⟨0⟩, ⟨1⟩} : Set (ULift.{v} (Fin 4))) ∪ (({⟨1⟩, ⟨2⟩} : Set _) ∪ {⟨2⟩, ⟨3⟩})
    change t ∈ ({⟨0⟩, ⟨1⟩} : Set (ULift.{v} (Fin 4))) ∪ {⟨1⟩, ⟨3⟩} at ht
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
    tauto
  let g' : viaPath (⟨0⟩ : ULift.{v} (Fin 4)) ⟨2⟩ ⟨3⟩ (by decide : (0 : Fin 4) ≤ 2)
      (by decide : (2 : Fin 4) ≤ 3) ⟶ p 0 1 (by decide) ≫ viaPath (⟨1⟩ : ULift.{v} (Fin 4)) ⟨2⟩ ⟨3⟩
        (by decide : (1 : Fin 4) ≤ 2) (by decide : (2 : Fin 4) ≤ 3) := by
    refine ⟨⟨⟨?_⟩⟩⟩
    intro t ht
    change t ∈ ({⟨0⟩, ⟨1⟩} : Set (ULift.{v} (Fin 4))) ∪ (({⟨1⟩, ⟨2⟩} : Set _) ∪ {⟨2⟩, ⟨3⟩})
    change t ∈ ({⟨0⟩, ⟨2⟩} : Set (ULift.{v} (Fin 4))) ∪ {⟨2⟩, ⟨3⟩} at ht
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff] at ht ⊢
    tauto
  refine homMk_square_of_nerve (T.map ⟨⟨0⟩⟩ ⟨⟨3⟩⟩) (w 0 1 3 (by decide) (by decide)) g
    (w 0 2 3 (by decide) (by decide)) g' (InducedCategory.Hom.ext (Subsingleton.elim _ _))
    A B A' B' ?_ ?_ ?_ ?_
  · exact hA.trans (twoCell_face T (SimplexCategory.δ (2 : Fin 4)).toOrderHom)
  · refine hB.trans ((congrArg₂ sComp ((congrArg (fun e => constSimplex e (op ⦋1⦌))
      (underlying_face_edge T (SimplexCategory.δ (3 : Fin 4)).toOrderHom 0 1 (by decide))).trans
        (unique 0 1 (by decide) (by decide) _ _).symm)
      (twoCell_face T (SimplexCategory.δ (0 : Fin 4)).toOrderHom)).trans
      ((hcomp 0 1 3 (ComposableArrows.mk₁ (𝟙 (p 0 1 (by decide))))
        (ComposableArrows.mk₁ (w 1 2 3 (by decide) (by decide)))).symm.trans (congrArg _ ?_)))
    exact Chains.ext fun i => by fin_cases i <;> rfl
  · exact hA'.trans (twoCell_face T (SimplexCategory.δ (1 : Fin 4)).toOrderHom)
  · refine hB'.trans ((congrArg₂ sComp (twoCell_face T (SimplexCategory.δ (3 : Fin 4)).toOrderHom)
      ((congrArg (fun e => constSimplex e (op ⦋1⦌))
        (underlying_face_edge T (SimplexCategory.δ (1 : Fin 4)).toOrderHom 1 2 (by decide))).trans
          (unique 2 3 (by decide) (by decide) _ _).symm)).trans
      ((hcomp 0 2 3 (ComposableArrows.mk₁ (w 0 1 2 (by decide) (by decide)))
        (ComposableArrows.mk₁ (𝟙 (p 2 3 (by decide))))).symm.trans (congrArg _ ?_)))
    refine Chains.ext fun i => ?_
    fin_cases i
    · rfl
    · exact Set.union_assoc _ _ _

end CoherentNerve

end
