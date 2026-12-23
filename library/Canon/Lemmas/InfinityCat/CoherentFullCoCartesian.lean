import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.CoCartesianThree
import Canon.Lemmas.InfinityCat.CoherentCoCartesian

/-!
# CoCartesian edges of a full simplicial subset of a coherent nerve

Let `C` be a simplicial category, `G` a functor from `C` that is constant on edges, and `A` a
full simplicial subset of the coherent nerve of `C`.  Let `f : X ⟶ Y` be a morphism whose edge
is coCartesian in `A`, and let `e : X ⟶ X'` be a strictly coCartesian morphism over the same
morphism as `f`, whose edge lies in `A`.  Then `f` is `e` followed by a homotopy equivalence
`g : X' ⟶ Y` (`CoherentNerve.exists_homotopyInverse_of_isCoCartesianEdge_fullSubcomplex`):
the morphism `g` with `e ≫ g = f` is given by `e`, a morphism `g'` back is given by the
universal property of the edge of `f` in dimension two, and the two homotopies by the strict
universal property of `e` and by the universal property of the edge of `f` in dimension three.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory Opposite SSet

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {D : Type (max u v)} [Category.{0} D]

/-- A 2-simplex of a nerve is determined by its first and its last edge. -/
theorem eq_mk₂_of_δ_two_of_δ_zero {E : Type u} [Category.{v} E] {a b c : E} (s : a ⟶ b)
    (t : b ⟶ c) (x : (nerve E) _⦋2⦌) (h2 : (nerve E).δ 2 x = ComposableArrows.mk₁ s)
    (h0 : (nerve E).δ 0 x = ComposableArrows.mk₁ t) : x = ComposableArrows.mk₂ s t := by
  obtain ⟨a₀, a₁, a₂, s', t', rfl⟩ := ComposableArrows.mk₂_surjective x
  rw [nerve.δ₂_mk₂_eq] at h2
  rw [nerve.δ₀_mk₂_eq] at h0
  obtain ⟨e0, e1, hs⟩ := (InfinityCat.mk₁_eq_mk₁_iff _ _).1 h2
  subst e0 e1
  obtain ⟨_, e2, ht⟩ := (InfinityCat.mk₁_eq_mk₁_iff _ _).1 h0
  subst e2
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hs ht
  rw [hs, ht]

/-- The chain of the nerve of `D` defined by the edge of a morphism `s` of `C` is the edge of
the image of `s`. -/
theorem toNerveApp_ofNerve_mk₁ {G : C ⥤ D} (hG : IsConstantOnEdges G) {P Q : C} (s : P ⟶ Q) :
    toNerveApp hG 1 ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ s)) =
      ComposableArrows.mk₁ (G.map s) :=
  (toNerveApp_ofOrderFunctor hG 1 _).trans
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- A vertex of the simplex of the coherent nerve given by a chain of morphisms is the vertex
given by an object of the chain. -/
theorem map_const_ofNerve_app {n : ℕ} (x : ComposableArrows C n) (i : Fin (n + 1)) :
    (SimplicialNerve C).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op ((ofNerve C).app (op ⦋n⦌) x) =
      (ofNerve C).app (op ⦋0⦌) (ComposableArrows.mk₀ (x.obj i)) :=
  (NatTrans.naturality_apply (ofNerve C) (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x).symm.trans
    (congrArg ((ofNerve C).app (op ⦋0⦌))
      (show (nerve C).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op x =
        ComposableArrows.mk₀ (x.obj i) from ComposableArrows.ext₀ rfl))

/-- The simplex of the coherent nerve given by a chain of morphisms lies in a full simplicial
subset as soon as the vertices given by the objects of the chain lie in the spanning set. -/
theorem ofNerve_app_mem_fullSubcomplex (A : Set ((SimplicialNerve C) _⦋0⦌)) {n : ℕ}
    (x : ComposableArrows C n)
    (hx : ∀ i : Fin (n + 1), (ofNerve C).app (op ⦋0⦌) (ComposableArrows.mk₀ (x.obj i)) ∈ A) :
    (ofNerve C).app (op ⦋n⦌) x ∈
      (InfinityCat.fullSubcomplex (SimplicialNerve C) A).obj (op ⦋n⦌) := by
  intro w
  obtain ⟨i, rfl⟩ := SimplexCategory.exists_eq_const_of_zero w
  rw [map_const_ofNerve_app]
  exact hx i

/-- A 2-simplex lies in a full simplicial subset as soon as its first and its last edge
do. -/
theorem mem_fullSubcomplex_of_δ_two_of_δ_zero {K : SSet.{u}} (P : Set (K _⦋0⦌)) (S : K _⦋2⦌)
    (h2 : K.δ 2 S ∈ (InfinityCat.fullSubcomplex K P).obj (op ⦋1⦌))
    (h0 : K.δ 0 S ∈ (InfinityCat.fullSubcomplex K P).obj (op ⦋1⦌)) :
    S ∈ (InfinityCat.fullSubcomplex K P).obj (op ⦋2⦌) := by
  have key : ∀ (k : Fin 3) (j : Fin 2), K.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op (K.δ k S) =
      K.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ (k.succAbove j)).op S := by
    intro k j
    change K.map _ (K.map _ S) = _
    rw [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp]
    rfl
  intro w
  obtain ⟨i, rfl⟩ := SimplexCategory.exists_eq_const_of_zero w
  by_cases hi : i = (2 : Fin 3)
  · have h := h0 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
    rw [key 0 1] at h
    rw [hi]
    exact h
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    have h := h2 (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)
    rw [key 2 j] at h
    exact h

/-- Composing the constant vertex at `s` with the vertex given by `t` gives the vertex of
`s ≫ t`. -/
theorem sComp_constSimplex_homEquiv' {P Q R : C} (s : P ⟶ Q) (t : Q ⟶ R) :
    sComp (constSimplex s (op ⦋0⦌)) (homEquiv' Q R t) = homEquiv' P R (s ≫ t) := by
  rw [constSimplex_zero, homEquiv'_comp]
  rfl

/-- Composing the vertex given by `s` with the constant vertex at `t` gives the vertex of
`s ≫ t`. -/
theorem sComp_homEquiv'_constSimplex {P Q R : C} (s : P ⟶ Q) (t : Q ⟶ R) :
    sComp (homEquiv' P Q s) (constSimplex t (op ⦋0⦌)) = homEquiv' P R (s ≫ t) := by
  rw [constSimplex_zero, homEquiv'_comp]
  rfl

/-- An edge of a mapping object lies over `γ` as soon as its origin does, for a functor that
is constant on edges. -/
theorem over_of_δ_one {G : C ⥤ D} (hG : IsConstantOnEdges G) {P Q : C}
    (γ : G.obj P ⟶ G.obj Q) (ε : (sHom P Q) _⦋1⦌)
    (h : G.map ((homEquiv' P Q).symm ((sHom P Q).δ 1 ε)) = γ) : Over G γ ε := by
  have h1 : (sHom P Q).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op ε = (sHom P Q).δ 1 ε := by
    rw [← SimplexCategory.δ_one_eq_const]
    rfl
  have h0 : (sHom P Q).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op ε = (sHom P Q).δ 0 ε := by
    rw [← SimplexCategory.δ_zero_eq_const]
    rfl
  intro (i : Fin 2)
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact (congrArg (fun z => G.map ((homEquiv' P Q).symm z)) h1).trans h
  · exact (congrArg (fun z => G.map ((homEquiv' P Q).symm z)) h0).trans ((hG ε).symm.trans h)

omit [SimplicialCategory C] in
/-- A composite of two morphisms that are given up to identifications of their ends is the
composite formed after the identification of the middle objects. -/
theorem eqToHom_comp_comp_comp_eqToHom {P Q R P' Q' R' : C} (s : P ⟶ Q) (m : Q' ⟶ R')
    (a : P' = P) (b : Q = Q') (c : R = R') :
    (eqToHom a ≫ s ≫ eqToHom b) ≫ m =
      eqToHom a ≫ (s ≫ eqToHom b ≫ m ≫ eqToHom c.symm) ≫ eqToHom c := by
  subst a b c
  simp

/-- In a 2-simplex of the coherent nerve whose faces opposite to the vertices `2` and `1` are
the edges of `s : P ⟶ Q` and `t : P ⟶ R`, the face opposite to the vertex `0` is the edge of a
morphism `m : Q ⟶ R`, and `t` and `s ≫ m` are the ends of an edge of the mapping object. -/
theorem exists_edge_of_two_simplex_of_faces {P Q R : C} (s : P ⟶ Q) (t : P ⟶ R)
    (S : (SimplicialNerve C) _⦋2⦌)
    (h2 : (SimplicialNerve C).δ 2 S = (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ s))
    (h1 : (SimplicialNerve C).δ 1 S = (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ t)) :
    ∃ (m : Q ⟶ R) (ε : (sHom P R) _⦋1⦌),
      (SimplicialNerve C).δ 0 S = (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ m) ∧
      (sHom P R).δ 1 ε = homEquiv' P R t ∧ (sHom P R).δ 0 ε = homEquiv' P R (s ≫ m) := by
  obtain ⟨ε, he1, he0⟩ := exists_edge_of_two_simplex S
  obtain ⟨a1, b1, k1⟩ := underlying_map_edgePath_of_eq _ _ h1
  obtain ⟨a2, b2, k2⟩ := underlying_map_edgePath_of_eq _ _ h2
  have k0' := underlying_face_map S 0
  have k1' := (underlying_face_map S 1).symm.trans k1
  have k2' := (underlying_face_map S 2).symm.trans k2
  have hm : (SimplicialNerve C).δ 0 S = (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁
      (eqToHom b2 ≫ (underlying S).map (edgePath (⟨1⟩ : ULift.{v} (Fin 3)) ⟨2⟩
        (by decide : (1 : Fin 3) ≤ 2)) ≫ eqToHom b1.symm)) := by
    refine (eq_ofOrderFunctor_mk₁ _).trans
      (congrArg (fun F => ofOrderFunctor (down.{v} 1 ⋙ F)) ?_)
    rw [k0']
    exact ((InfinityCat.mk₁_eq_mk₁_iff _ _).2 ⟨b2, b1, rfl⟩).symm
  obtain ⟨ε', h1', h0'⟩ := exists_edge_of_eqToHom a1 b1 t
    (s ≫ eqToHom b2 ≫ (underlying S).map (edgePath (⟨1⟩ : ULift.{v} (Fin 3)) ⟨2⟩
      (by decide : (1 : Fin 3) ≤ 2)) ≫ eqToHom b1.symm) ε (he1.trans k1')
    (he0.trans ((congrArg (· ≫ (underlying S).map (edgePath (⟨1⟩ : ULift.{v} (Fin 3)) ⟨2⟩
      (by decide : (1 : Fin 3) ≤ 2))) k2').trans
        (eqToHom_comp_comp_comp_eqToHom s _ a2 b2 b1)))
  exact ⟨_, ε', hm, h1', h0'⟩

/-- Let `A` be the full simplicial subset of the coherent nerve of `C` spanned by a set of
vertices, and `pG` the map to the nerve of `D` defined by a functor `G` that is constant on
edges.  Let `e : X ⟶ X'` be strictly coCartesian for `G` and `f : X ⟶ Y` a morphism, both with
their edges in `A`, such that `G f` is `G e` followed by an isomorphism `ι` with inverse `ι'`.
If the edge of `f` is coCartesian for the restriction of `pG` to `A`, then there are morphisms
`g : X' ⟶ Y` and `g' : Y ⟶ X'` with `e ≫ g = f`, an edge of the mapping object from `X'` to
`X'` from the identity to `g ≫ g'`, and an edge of the mapping object from `Y` to `Y` from the
identity to `g' ≫ g`. -/
theorem exists_homotopyInverse_of_isCoCartesianEdge_fullSubcomplex (G : C ⥤ D)
    (hG : IsConstantOnEdges G) (pG : SimplicialNerve C ⟶ nerve D)
    (hpG : ∀ (d : SimplexCategoryᵒᵖ) (S : (SimplicialNerve C).obj d),
      pG.app d S = toNerveApp hG d.unop.len S)
    (A : Set ((SimplicialNerve C) _⦋0⦌)) {X X' Y : C} (e : X ⟶ X')
    (he : IsStrictlyCoCartesian G e) (f : X ⟶ Y)
    (ι : G.obj X' ⟶ G.obj Y) (ι' : G.obj Y ⟶ G.obj X') (hι : ι ≫ ι' = 𝟙 _)
    (hι' : ι' ≫ ι = 𝟙 _) (hef : G.map e ≫ ι = G.map f)
    (heA : (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ e) ∈
      (InfinityCat.fullSubcomplex (SimplicialNerve C) A).obj (op ⦋1⦌))
    (hfA : (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∈
      (InfinityCat.fullSubcomplex (SimplicialNerve C) A).obj (op ⦋1⦌))
    (hf : InfinityCat.IsCoCartesianEdge
      ((InfinityCat.fullSubcomplex (SimplicialNerve C) A).ι ≫ pG)
      (⟨(ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f), hfA⟩ :
        (InfinityCat.fullSubcomplex (SimplicialNerve C) A : SSet) _⦋1⦌)) :
    ∃ (g : X' ⟶ Y) (g' : Y ⟶ X') (γ₁ : (sHom X' X') _⦋1⦌) (γ₂ : (sHom Y Y) _⦋1⦌),
      e ≫ g = f ∧ (sHom X' X').δ 1 γ₁ = homEquiv' X' X' (𝟙 X') ∧
      (sHom X' X').δ 0 γ₁ = homEquiv' X' X' (g ≫ g') ∧
      (sHom Y Y).δ 1 γ₂ = homEquiv' Y Y (𝟙 Y) ∧
      (sHom Y Y).δ 0 γ₂ = homEquiv' Y Y (g' ≫ g) := by
  have hpE : ∀ {P Q : C} (s : P ⟶ Q), pG.app (op ⦋1⦌)
      ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ s)) = ComposableArrows.mk₁ (G.map s) :=
    fun s => (hpG _ _).trans (toNerveApp_ofNerve_mk₁ hG s)
  have hX : (ofNerve C).app (op ⦋0⦌) (ComposableArrows.mk₀ X) ∈ A := by
    have h := hfA (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
    rwa [map_const_ofNerve_app] at h
  have hY : (ofNerve C).app (op ⦋0⦌) (ComposableArrows.mk₀ Y) ∈ A := by
    have h := hfA (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
    rwa [map_const_ofNerve_app] at h
  have hmem : ∀ {P Q : C} (s : P ⟶ Q),
      (ofNerve C).app (op ⦋0⦌) (ComposableArrows.mk₀ P) ∈ A →
      (ofNerve C).app (op ⦋0⦌) (ComposableArrows.mk₀ Q) ∈ A →
      (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ s) ∈
        (InfinityCat.fullSubcomplex (SimplicialNerve C) A).obj (op ⦋1⦌) := by
    intro P Q s hP hQ
    refine ofNerve_app_mem_fullSubcomplex A _ fun (i : Fin 2) => ?_
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact hP
    · exact hQ
  -- the morphism `g`
  obtain ⟨y, ⟨hy, hey⟩, -⟩ := he Y ι (op ⦋0⦌) (homEquiv' X Y f)
    ((over_zero_iff G _ _).2 (by rw [Equiv.symm_apply_apply, hef]))
  obtain ⟨g, rfl⟩ : ∃ g : X' ⟶ Y, homEquiv' X' Y g = y := ⟨_, Equiv.apply_symm_apply _ _⟩
  have hGg : G.map g = ι := by
    have h := (over_zero_iff G ι _).1 hy
    rwa [Equiv.symm_apply_apply] at h
  have hg : e ≫ g = f := by
    apply (homEquiv' X Y).injective
    rw [← sComp_constSimplex_homEquiv']
    exact hey
  -- the morphism `g'`
  have hsrc : ∀ {Q : C} (s : X ⟶ Q), (SimplicialNerve C).δ 1
      ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ s)) =
        (ofNerve C).app (op ⦋0⦌) (ComposableArrows.mk₀ X) := by
    intro Q s
    change (SimplicialNerve C).map (SimplexCategory.δ 1).op _ = _
    rw [SimplexCategory.δ_one_eq_const]
    exact map_const_ofNerve_app _ 0
  have hfι : G.map f ≫ ι' = G.map e := by
    rw [← hef, Category.assoc, hι, Category.comp_id]
  obtain ⟨σ, hσ2, hσ1, hσp⟩ := hf.exists_two_simplex ⟨_, heA⟩
    (Subtype.ext ((hsrc e).trans (hsrc f).symm)) (ComposableArrows.mk₂ (G.map f) ι')
    ((nerve.δ₂_mk₂_eq _ _).trans (hpE f).symm)
    ((nerve.δ₁_mk₂_eq _ _).trans ((congrArg ComposableArrows.mk₁ hfι).trans (hpE e).symm))
  obtain ⟨g', ε, hσ0, hε1, hε0⟩ := exists_edge_of_two_simplex_of_faces f e σ.1
    (congrArg Subtype.val hσ2) (congrArg Subtype.val hσ1)
  have hGg' : G.map g' = ι' := by
    have h1 : (nerve D).δ 0 (pG.app _ σ.1) = ComposableArrows.mk₁ (G.map g') := by
      rw [← SSet.δ_naturality_apply, hσ0, hpE]
    have h2 : pG.app _ σ.1 = ComposableArrows.mk₂ (G.map f) ι' := hσp
    rw [h2, nerve.δ₀_mk₂_eq] at h1
    obtain ⟨_, _, h3⟩ := (InfinityCat.mk₁_eq_mk₁_iff _ _).1 h1
    simpa using h3.symm
  -- the first homotopy
  obtain ⟨γ₁, ⟨hγ₁, heγ₁⟩, -⟩ := he X' (𝟙 _) (op ⦋1⦌) ε
    (over_of_δ_one hG _ ε (by rw [hε1, Equiv.symm_apply_apply, Category.comp_id]))
  have hface : ∀ k : Fin 2, sComp (constSimplex e (op ⦋0⦌)) ((sHom X' X').δ k γ₁) =
      (sHom X X').δ k ε := by
    intro k
    rw [← heγ₁]
    refine ((sComp_map (SimplexCategory.δ k).op _ _).trans ?_).symm
    rw [map_constSimplex]
    rfl
  have hγ₁1 : (sHom X' X').δ 1 γ₁ = homEquiv' X' X' (𝟙 X') :=
    he.eq_of_sComp_eq (hγ₁.map _)
      ((over_zero_iff G _ _).2 (by rw [Equiv.symm_apply_apply, G.map_id]))
      ((hface 1).trans (by rw [hε1, sComp_constSimplex_homEquiv', Category.comp_id]))
  have hγ₁0 : (sHom X' X').δ 0 γ₁ = homEquiv' X' X' (g ≫ g') :=
    he.eq_of_sComp_eq (hγ₁.map _)
      ((over_zero_iff G _ _).2 (by rw [Equiv.symm_apply_apply, G.map_comp, hGg, hGg', hι]))
      ((hface 0).trans (by rw [hε0, sComp_constSimplex_homEquiv', ← Category.assoc, hg]))
  -- an edge from `f` to `f ≫ g' ≫ g`
  obtain ⟨γ, hγ1, hγ0⟩ : ∃ γ : (sHom X Y) _⦋1⦌, (sHom X Y).δ 1 γ = homEquiv' X Y f ∧
      (sHom X Y).δ 0 γ = homEquiv' X Y (f ≫ g' ≫ g) := by
    refine ⟨sComp ε (constSimplex g (op ⦋1⦌)), ?_, ?_⟩
    · refine (sComp_map (SimplexCategory.δ 1).op _ _).trans ?_
      rw [map_constSimplex]
      exact (congrArg (fun z => sComp z (constSimplex g (op ⦋0⦌))) hε1).trans
        ((sComp_homEquiv'_constSimplex e g).trans (congrArg _ hg))
    · refine (sComp_map (SimplexCategory.δ 0).op _ _).trans ?_
      rw [map_constSimplex]
      exact (congrArg (fun z => sComp z (constSimplex g (op ⦋0⦌))) hε0).trans
        ((sComp_homEquiv'_constSimplex (f ≫ g') g).trans (congrArg _ (Category.assoc _ _ _)))
  have h₁0 := δ_zero_homotopySimplex γ
  have h₁1 := δ_one_homotopySimplex γ
  have h₁2 := δ_two_homotopySimplex γ
  rw [hγ1, Equiv.symm_apply_apply] at h₁1
  rw [hγ0, Equiv.symm_apply_apply] at h₁2
  -- the three 2-simplices
  have hδ : ∀ (k : Fin 3) (x : ComposableArrows C 2),
      (SimplicialNerve C).δ k ((ofNerve C).app (op ⦋2⦌) x) =
        (ofNerve C).app (op ⦋1⦌) ((nerve C).δ k x) :=
    fun k x => (SSet.δ_naturality_apply (ofNerve C) k x).symm
  have h₂2 : ∀ m : Y ⟶ Y, (SimplicialNerve C).δ 2
      ((ofNerve C).app (op ⦋2⦌) (ComposableArrows.mk₂ f m)) =
        (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
    fun m => (hδ 2 _).trans (congrArg _ (nerve.δ₂_mk₂_eq f m))
  have h₂1 : ∀ m : Y ⟶ Y, (SimplicialNerve C).δ 1
      ((ofNerve C).app (op ⦋2⦌) (ComposableArrows.mk₂ f m)) =
        (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ (f ≫ m)) :=
    fun m => (hδ 1 _).trans (congrArg _ (nerve.δ₁_mk₂_eq f m))
  have h₂0 : ∀ m : Y ⟶ Y, (SimplicialNerve C).δ 0
      ((ofNerve C).app (op ⦋2⦌) (ComposableArrows.mk₂ f m)) =
        (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ m) :=
    fun m => (hδ 0 _).trans (congrArg _ (nerve.δ₀_mk₂_eq f m))
  have hmem₂ : ∀ m : Y ⟶ Y, (ofNerve C).app (op ⦋2⦌) (ComposableArrows.mk₂ f m) ∈
      (InfinityCat.fullSubcomplex (SimplicialNerve C) A).obj (op ⦋2⦌) := by
    intro m
    refine mem_fullSubcomplex_of_δ_two_of_δ_zero A _ ?_ ?_
    · rw [h₂2]
      exact hfA
    · rw [h₂0]
      exact hmem m hY hY
  have hσ₁ : homotopySimplex γ ∈
      (InfinityCat.fullSubcomplex (SimplicialNerve C) A).obj (op ⦋2⦌) := by
    refine mem_fullSubcomplex_of_δ_two_of_δ_zero A _ ?_ ?_
    · rw [h₁2]
      exact hmem _ hX hY
    · rw [h₁0]
      exact hmem _ hY hY
  -- their images in the nerve of `D`
  have hT : ∀ (S : (SimplicialNerve C) _⦋2⦌) (a : X ⟶ Y) (b : Y ⟶ Y),
      (SimplicialNerve C).δ 2 S = (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ a) →
      (SimplicialNerve C).δ 0 S = (ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ b) →
      G.map a = G.map f → G.map b = 𝟙 _ →
      pG.app (op ⦋2⦌) S = ComposableArrows.mk₂ (G.map f) (𝟙 (G.obj Y)) := by
    intro S a b h2 h0 ha hb
    refine eq_mk₂_of_δ_two_of_δ_zero _ _ _ ?_ ?_
    · rw [← SSet.δ_naturality_apply, h2, hpE, ha]
    · rw [← SSet.δ_naturality_apply, h0, hpE, hb]
  have hGgg : G.map (g' ≫ g) = 𝟙 _ := by rw [G.map_comp, hGg', hGg, hι']
  obtain ⟨τ, hτ1, hτ2, hτ3⟩ : ∃ τ : (nerve D) _⦋3⦌,
      (nerve D).δ 1 τ = ComposableArrows.mk₂ (G.map f) (𝟙 (G.obj Y)) ∧
      (nerve D).δ 2 τ = ComposableArrows.mk₂ (G.map f) (𝟙 (G.obj Y)) ∧
      (nerve D).δ 3 τ = ComposableArrows.mk₂ (G.map f) (𝟙 (G.obj Y)) := by
    refine ⟨(nerve D).σ 2 (ComposableArrows.mk₂ (G.map f) (𝟙 (G.obj Y))), ?_,
      SSet.δ_comp_σ_self_apply 2 _, SSet.δ_comp_σ_succ_apply 2 _⟩
    refine (SSet.δ_comp_σ_of_le_apply (n := 1) (i := 1) (j := 1) le_rfl _).trans ?_
    refine eq_mk₂_of_δ_two_of_δ_zero _ _ _ ?_ ?_
    · refine (SSet.δ_comp_σ_succ_apply (1 : Fin 2) _).trans ?_
      rw [nerve.δ₁_mk₂_eq, Category.comp_id]
    · refine (SSet.δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _).trans ?_
      rw [nerve.δ₁_mk₂_eq]
      exact (congrArg ((nerve D).σ 0)
        (show (nerve D).δ 0 (ComposableArrows.mk₁ (G.map f ≫ 𝟙 (G.obj Y))) =
          ComposableArrows.mk₀ (G.obj Y) from ComposableArrows.ext₀ rfl)).trans
        (nerve.σ₀_mk₀_eq (G.obj Y))
  -- the 3-simplex and the second homotopy
  obtain ⟨ρ, hρ1, hρ2, hρ3, -⟩ := hf.exists_three_simplex ⟨homotopySimplex γ, hσ₁⟩
    ⟨_, hmem₂ (𝟙 Y)⟩ ⟨_, hmem₂ (g' ≫ g)⟩ (Subtype.ext (h₂2 (g' ≫ g)))
    (Subtype.ext ((h₂2 (𝟙 Y)).trans (h₂2 (g' ≫ g)).symm))
    (Subtype.ext (h₁2.trans (h₂1 (g' ≫ g)).symm))
    (Subtype.ext (h₁1.trans ((h₂1 (𝟙 Y)).trans (by rw [Category.comp_id])).symm)) τ
    (hτ1.trans (hT _ _ _ h₁2 h₁0 (by rw [G.map_comp, hGgg, Category.comp_id])
      (G.map_id _)).symm)
    (hτ2.trans (hT _ _ _ (h₂2 _) (h₂0 _) rfl (G.map_id _)).symm)
    (hτ3.trans (hT _ _ _ (h₂2 _) (h₂0 _) rfl hGgg).symm)
  have hρ1' : (SimplicialNerve C).δ 1 ρ.1 = homotopySimplex γ := congrArg Subtype.val hρ1
  have hρ2' : (SimplicialNerve C).δ 2 ρ.1 =
      (ofNerve C).app (op ⦋2⦌) (ComposableArrows.mk₂ f (𝟙 Y)) := congrArg Subtype.val hρ2
  have hρ3' : (SimplicialNerve C).δ 3 ρ.1 =
      (ofNerve C).app (op ⦋2⦌) (ComposableArrows.mk₂ f (g' ≫ g)) := congrArg Subtype.val hρ3
  obtain ⟨γ₂, hγ₂1, hγ₂0⟩ := (exists_two_simplex_iff (𝟙 Y) (g' ≫ g)).1
    ⟨(SimplicialNerve C).δ 0 ρ.1,
      (SSet.δ_comp_δ_apply (i := 0) (j := 0) le_rfl ρ.1).symm.trans
        ((congrArg ((SimplicialNerve C).δ 0) hρ1').trans h₁0),
      (SSet.δ_comp_δ_apply (i := 0) (j := 1) (Fin.zero_le _) ρ.1).symm.trans
        ((congrArg ((SimplicialNerve C).δ 0) hρ2').trans (h₂0 _)),
      (SSet.δ_comp_δ_apply (i := 0) (j := 2) (Fin.zero_le _) ρ.1).symm.trans
        ((congrArg ((SimplicialNerve C).δ 0) hρ3').trans (h₂0 _))⟩
  exact ⟨g, g', γ₁, γ₂, hg, hγ₁1, hγ₁0, hγ₂1, hγ₂0⟩

end CoherentNerve
