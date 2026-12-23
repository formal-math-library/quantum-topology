import Canon.Lemmas.InfinityCat.CoherentHorn

/-!
# Horns of a coherent nerve over a simplex of a nerve

For a functor `G` from a simplicial category `C` to a category `D` that is constant on edges,
a horn of the coherent nerve of `C` that lies over a simplex `τ` of the nerve of `D` gives a
partial diagram all of whose values lie over the morphisms of `τ`; a coherent diagram with
this property defines a simplex of the coherent nerve over `τ`.
-/

universe w v u

open CategoryTheory Simplicial SimplicialCategory Opposite SSet

namespace CoherentNerve

variable {C : Type (max u w)} [Category.{v} C] [SimplicialCategory C]
  {D : Type (max u v w)} [Category.{w} D]

/-- Two morphisms with the same source and the same target are equal as soon as the triples
that they form with their source and their target are equal. -/
theorem hom_eq_of_sigma_mk_eq {E : Type*} [Category E] {A B : E} {f g : A ⟶ B}
    (h : (⟨A, B, f⟩ : Σ A B : E, A ⟶ B) = ⟨A, B, g⟩) : f = g := by
  cases h
  rfl

/-- Transporting a morphism `g` along equalities of its source and of its target with other
objects does not change the triple that it forms with its source and its target. -/
theorem sigma_mk_eqToHom_comp_eq {E : Type*} [Category E] {A B A' B' : E} (hA : A = A')
    (hB : B' = B) (g : A' ⟶ B') :
    (⟨A, B, eqToHom hA ≫ g ≫ eqToHom hB⟩ : Σ A B : E, A ⟶ B) = ⟨A', B', g⟩ := by
  subst hA hB
  simp

/-- The transports of the images under a functor of two composable morphisms, along equalities
of their sources and targets with other objects, compose to the transport of the image of the
composite. -/
theorem eqToHom_map_comp_eqToHom_map {E : Type*} [Category E] {K : Type*} [Category K]
    (t : K ⥤ E) {x y z : K} (f : x ⟶ y) (g : y ⟶ z) {A B A' : E} (hA : A = t.obj x)
    (hB : B = t.obj y) (hA' : A' = t.obj z) :
    (eqToHom hA ≫ t.map f ≫ eqToHom hB.symm) ≫ eqToHom hB ≫ t.map g ≫ eqToHom hA'.symm =
      eqToHom hA ≫ t.map (f ≫ g) ≫ eqToHom hA'.symm := by
  subst hA hB hA'
  simp

/-- A vertex of the simplicial set of chains of paths from `i` to `j` is the vertex of the
mapping object of the thickening given by its path. -/
theorem Chains.vertex_eq_homEquiv' {J : Type v} [LinearOrder J] {i j : J}
    (s : (Chains i j).obj (op ⦋0⦌)) :
    s = homEquiv' (SimplicialThickening.mk i) (SimplicialThickening.mk j) (s.obj 0) :=
  ComposableArrows.ext₀ rfl

/-- A functor `G` that is constant on edges takes the same value on the value of a simplicial
functor `S` at any vertex of the chains of paths from `i` to `j` and on the value of the
underlying functor of `S` on the path with the two elements `i` and `j`. -/
theorem map_app_vertex_eq_map_edgePath {J : Type v} [LinearOrder J] {G : C ⥤ D}
    (hG : IsConstantOnEdges G) (S : EnrichedFunctor SSet.{v} (SimplicialThickening J) C)
    {i j : J} (hij : i ≤ j) (s : (Chains i j).obj (op ⦋0⦌)) :
    G.map ((homEquiv' _ _).symm ((S.map ⟨i⟩ ⟨j⟩).app _ s)) =
      G.map ((underlying S).map (edgePath i j hij)) := by
  have h : edgePath i j hij ⟶ s.obj 0 := by
    refine ⟨⟨⟨?_⟩⟩⟩
    intro t ht
    rcases ht with rfl | rfl
    · exact (s.obj 0).left
    · exact (s.obj 0).right
  have key := map_underlying_eq_of_hom hG S h
  rw [Functor.comp_map, Functor.comp_map, underlying_map (S := S) (s.obj 0)] at key
  rw [key]
  congr 3
  exact Chains.vertex_eq_homEquiv' s

/-- If a horn `Λ[n + 2, 0]` of the coherent nerve lies over the simplex `τ` of the nerve of
`D`, then the image of its face opposite to `c ≠ 0` is the face of `τ` opposite to `c`. -/
theorem toNerveApp_app_horn_face {n : ℕ}
    (σ₀ : (Λ[n + 2, 0] : SSet.{max u v w}) ⟶ SimplicialNerve C)
    (G : C ⥤ D) (hG : IsConstantOnEdges G) (pG : SimplicialNerve C ⟶ nerve D)
    (hpG : ∀ (d : SimplexCategoryᵒᵖ) (S : (SimplicialNerve C).obj d),
      pG.app d S = toNerveApp hG d.unop.len S)
    (τ : Δ[n + 2] ⟶ nerve D) (hτ : σ₀ ≫ pG = Λ[n + 2, 0].ι ≫ τ)
    (c : Fin (n + 3)) (hc : c ≠ 0) :
    toNerveApp hG (n + 1) (σ₀.app _ (horn.face 0 c hc)) =
      (nerve D).δ c (yonedaEquiv τ) := by
  have h := congrArg (fun φ => yonedaEquiv (horn.ι 0 c hc ≫ φ)) hτ
  simp only [horn.ι_ι_assoc, stdSimplex.yonedaEquiv_δ_comp] at h
  refine Eq.trans ?_ h
  refine (hpG (op ⦋n + 1⦌) (σ₀.app _ (horn.face 0 c hc))).symm.trans ?_
  rw [yonedaEquiv_comp, horn.yonedaEquiv_ι]
  rfl

/-- For a horn of the coherent nerve over the simplex `τ` with partial diagram `P`, the functor
`G` sends the value of `P` at a vertex of the chains of paths that comes from the face opposite
to `c ≠ 0` to the morphism of `τ` between the ends of the paths; the equality is one of
triples formed with the source and the target. -/
theorem sigma_map_app_push_eq {n : ℕ}
    (σ₀ : (Λ[n + 2, 0] : SSet.{max u v w}) ⟶ SimplicialNerve C)
    {obj : ULift.{v} (Fin (n + 3)) → C} (P : HornDiagram (ULift.up 0) obj)
    (hP : ∀ (c : Fin (n + 3)) (hc : c ≠ 0),
      P.IsFace (faceMap n c) (ULift.up c) (fun h => hc (congrArg ULift.down h))
        (faceMap_ne n c) (σ₀.app _ (horn.face 0 c hc)))
    (G : C ⥤ D) (hG : IsConstantOnEdges G) (pG : SimplicialNerve C ⟶ nerve D)
    (hpG : ∀ (d : SimplexCategoryᵒᵖ) (S : (SimplicialNerve C).obj d),
      pG.app d S = toNerveApp hG d.unop.len S)
    (τ : Δ[n + 2] ⟶ nerve D) (hτ : σ₀ ≫ pG = Λ[n + 2, 0].ι ≫ τ)
    (c : Fin (n + 3)) (hc : c ≠ 0) (i j : ULift.{v} (Fin (n + 2))) (hij : i ≤ j)
    (s : (Chains i j).obj (op ⦋0⦌)) :
    (⟨G.obj (obj (faceMap n c i)), G.obj (obj (faceMap n c j)),
        G.map ((homEquiv' _ _).symm (P.app (faceMap n c i) (faceMap n c j) (op ⦋0⦌)
          (Chains.push (faceMap n c) s) (ULift.up c) (fun h => hc (congrArg ULift.down h))
          (Chains.push_mem_avoid (faceMap n c) (ULift.up c) (faceMap_ne n c) s)))⟩ :
        Σ A B : D, A ⟶ B) =
      ⟨(yonedaEquiv τ : ComposableArrows D (n + 2)).obj (faceMap n c i).down,
        (yonedaEquiv τ : ComposableArrows D (n + 2)).obj (faceMap n c j).down,
        (yonedaEquiv τ : ComposableArrows D (n + 2)).map
          (homOfLE (show (faceMap n c i).down ≤ (faceMap n c j).down from
            (faceMap n c).monotone hij))⟩ := by
  have hface := toNerveApp_app_horn_face σ₀ G hG pG hpG τ hτ c hc
  have h1 := congrArg (fun z : Σ X Y : C, (sHom X Y).obj (op ⦋0⦌) =>
    (⟨G.obj z.1, G.obj z.2.1, G.map ((homEquiv' z.1 z.2.1).symm z.2.2)⟩ : Σ A B : D, A ⟶ B))
    (hP c hc i j (op ⦋0⦌) s)
  refine h1.trans ?_
  have h2 := congrArg (fun F : ComposableArrows D (n + 1) =>
    (⟨F.obj i.down, F.obj j.down, F.map (homOfLE (show i.down ≤ j.down from hij))⟩ :
      Σ A B : D, A ⟶ B)) hface
  refine Eq.trans ?_ h2
  let x : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 2)))) C :=
    σ₀.app _ (horn.face 0 c hc)
  exact congrArg (fun m : G.obj (x.obj ⟨i⟩) ⟶ G.obj (x.obj ⟨j⟩) =>
    (⟨_, _, m⟩ : Σ A B : D, A ⟶ B)) (map_app_vertex_eq_map_edgePath hG x hij s)

/-- A vertex of the chains of paths between two elements of `Fin (n + 3)` that avoids `c` is
the image of a vertex of the chains of paths of the face opposite to `c`. -/
theorem Chains.exists_push_eq_of_mem_avoid {n : ℕ} (c : Fin (n + 3))
    {a b : ULift.{v} (Fin (n + 3))} (s : (Chains a b).obj (op ⦋0⦌))
    (h : s ∈ (Chains.avoid (ULift.up c) a b).obj (op ⦋0⦌)) :
    ∃ (i j : ULift.{v} (Fin (n + 2))) (s' : (Chains i j).obj (op ⦋0⦌)),
      (⟨faceMap n c i, faceMap n c j, Chains.push (faceMap n c) s'⟩ :
        Σ a b : ULift.{v} (Fin (n + 3)), (Chains a b).obj (op ⦋0⦌)) = ⟨a, b, s⟩ := by
  have hmem : ∀ x ∈ (s.obj 0).I, ∃ k : ULift.{v} (Fin (n + 2)), faceMap n c k = x := by
    intro x hx
    have hxc : x.down ≠ c := fun e => h 0 (by rw [← e]; exact hx)
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hxc
    exact ⟨ULift.up k, congrArg ULift.up hk⟩
  obtain ⟨i, rfl⟩ := hmem a (s.obj 0).left
  obtain ⟨j, rfl⟩ := hmem b (s.obj 0).right
  have hle : ∀ k l : ULift.{v} (Fin (n + 2)), faceMap n c k ≤ faceMap n c l → k ≤ l :=
    fun k l hkl => (Fin.succAboveOrderEmb c).le_iff_le.1 hkl
  let p : SimplicialThickening.mk i ⟶ SimplicialThickening.mk j :=
    { I := faceMap n c ⁻¹' (s.obj 0).I
      left := (s.obj 0).left
      right := (s.obj 0).right
      left_le := fun k hk => hle _ _ ((s.obj 0).left_le _ hk)
      le_right := fun k hk => hle _ _ ((s.obj 0).le_right _ hk) }
  refine ⟨i, j, homEquiv' _ _ p, ?_⟩
  congr 2
  refine Chains.ext fun k => ?_
  obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  rw [Chains.push_obj]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    obtain ⟨y, rfl⟩ := hmem x hx
    exact ⟨y, hx, rfl⟩

/-- For a horn of the coherent nerve over the simplex `τ` with partial diagram `P`, the functor
`G` sends every value of `P` at a vertex of the chains of paths from `a` to `b` to the
morphism of `τ` from `a` to `b`; the equality is one of triples formed with the source and the
target. -/
theorem sigma_map_app_vertex_eq {n : ℕ}
    (σ₀ : (Λ[n + 2, 0] : SSet.{max u v w}) ⟶ SimplicialNerve C)
    {obj : ULift.{v} (Fin (n + 3)) → C} (P : HornDiagram (ULift.up 0) obj)
    (hP : ∀ (c : Fin (n + 3)) (hc : c ≠ 0),
      P.IsFace (faceMap n c) (ULift.up c) (fun h => hc (congrArg ULift.down h))
        (faceMap_ne n c) (σ₀.app _ (horn.face 0 c hc)))
    (G : C ⥤ D) (hG : IsConstantOnEdges G) (pG : SimplicialNerve C ⟶ nerve D)
    (hpG : ∀ (d : SimplexCategoryᵒᵖ) (S : (SimplicialNerve C).obj d),
      pG.app d S = toNerveApp hG d.unop.len S)
    (τ : Δ[n + 2] ⟶ nerve D) (hτ : σ₀ ≫ pG = Λ[n + 2, 0].ι ≫ τ)
    (a b : ULift.{v} (Fin (n + 3))) (hab : a ≤ b) (s : (Chains a b).obj (op ⦋0⦌))
    (c : ULift.{v} (Fin (n + 3))) (hc : c ≠ ULift.up 0)
    (h : s ∈ (Chains.avoid c a b).obj (op ⦋0⦌)) :
    (⟨G.obj (obj a), G.obj (obj b),
        G.map ((homEquiv' _ _).symm (P.app a b (op ⦋0⦌) s c hc h))⟩ : Σ A B : D, A ⟶ B) =
      ⟨(yonedaEquiv τ : ComposableArrows D (n + 2)).obj a.down,
        (yonedaEquiv τ : ComposableArrows D (n + 2)).obj b.down,
        (yonedaEquiv τ : ComposableArrows D (n + 2)).map
          (homOfLE (show a.down ≤ b.down from hab))⟩ := by
  obtain ⟨c⟩ := c
  have hc' : c ≠ 0 := fun e => hc (congrArg ULift.up e)
  obtain ⟨i, j, s', hs⟩ := Chains.exists_push_eq_of_mem_avoid c s h
  cases hs
  have hij : i ≤ j := SimplicialThickening.Path.le (s'.obj 0)
  exact sigma_map_app_push_eq σ₀ P hP G hG pG hpG τ hτ c hc' i j hij s'

/-- For a horn of the coherent nerve over the simplex `τ` with partial diagram `P`, the functor
`G` sends the object of the horn at `a` to the vertex of `τ` at `a`. -/
theorem map_obj_eq_yonedaEquiv_obj {n : ℕ}
    (σ₀ : (Λ[n + 2, 0] : SSet.{max u v w}) ⟶ SimplicialNerve C)
    {obj : ULift.{v} (Fin (n + 3)) → C} (P : HornDiagram (ULift.up 0) obj)
    (hP : ∀ (c : Fin (n + 3)) (hc : c ≠ 0),
      P.IsFace (faceMap n c) (ULift.up c) (fun h => hc (congrArg ULift.down h))
        (faceMap_ne n c) (σ₀.app _ (horn.face 0 c hc)))
    (G : C ⥤ D) (hG : IsConstantOnEdges G) (pG : SimplicialNerve C ⟶ nerve D)
    (hpG : ∀ (d : SimplexCategoryᵒᵖ) (S : (SimplicialNerve C).obj d),
      pG.app d S = toNerveApp hG d.unop.len S)
    (τ : Δ[n + 2] ⟶ nerve D) (hτ : σ₀ ≫ pG = Λ[n + 2, 0].ι ≫ τ) (a : Fin (n + 3)) :
    G.obj (obj (ULift.up a)) = (yonedaEquiv τ : ComposableArrows D (n + 2)).obj a := by
  obtain ⟨c, hc, hca⟩ : ∃ c : Fin (n + 3), c ≠ 0 ∧ a ≠ c := by
    by_cases h : a = ⟨1, by omega⟩
    · refine ⟨⟨2, by omega⟩, fun e => ?_, fun e => ?_⟩
      · exact absurd (congrArg Fin.val e) (by simp)
      · rw [h] at e
        exact absurd (congrArg Fin.val e) (by simp)
    · exact ⟨⟨1, by omega⟩, fun e => absurd (congrArg Fin.val e) (by simp), h⟩
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hca
  exact congrArg Sigma.fst (sigma_map_app_push_eq σ₀ P hP G hG pG hpG τ hτ c hc (ULift.up k)
    (ULift.up k) le_rfl (Chains.id _ _))

/-- Let `pG` be the map from the coherent nerve of `C` to the nerve of `D` defined by a functor
`G` that is constant on edges.  If a horn `Λ[n + 2, 0]` of the coherent nerve lies over the
simplex `τ` of the nerve of `D`, then there is a compatible family of morphisms `T a b` of `D`
between the images of the objects of the horn such that all values of the partial diagram of
the horn lie over it, and such that every coherent diagram with these objects all of whose
values lie over it defines a simplex over `τ`. -/
theorem exists_over_of_comp_eq {n : ℕ}
    (σ₀ : (Λ[n + 2, 0] : SSet.{max u v w}) ⟶ SimplicialNerve C)
    {obj : ULift.{v} (Fin (n + 3)) → C} (P : HornDiagram (ULift.up 0) obj)
    (hP : ∀ (c : Fin (n + 3)) (hc : c ≠ 0),
      P.IsFace (faceMap n c) (ULift.up c) (fun h => hc (congrArg ULift.down h))
        (faceMap_ne n c) (σ₀.app _ (horn.face 0 c hc)))
    (G : C ⥤ D) (hG : IsConstantOnEdges G) (pG : SimplicialNerve C ⟶ nerve D)
    (hpG : ∀ (d : SimplexCategoryᵒᵖ) (S : (SimplicialNerve C).obj d),
      pG.app d S = toNerveApp hG d.unop.len S)
    (τ : Δ[n + 2] ⟶ nerve D) (hτ : σ₀ ≫ pG = Λ[n + 2, 0].ι ≫ τ) :
    ∃ T : ∀ a b : ULift.{v} (Fin (n + 3)), a ≤ b → (G.obj (obj a) ⟶ G.obj (obj b)),
      (∀ (a c b : ULift.{v} (Fin (n + 3))) (h₁ : a ≤ c) (h₂ : c ≤ b),
        T a c h₁ ≫ T c b h₂ = T a b (h₁.trans h₂)) ∧
      (∀ (a b : ULift.{v} (Fin (n + 3))) (hab : a ≤ b) (d : SimplexCategoryᵒᵖ)
        (s : (Chains a b).obj d) (c : ULift.{v} (Fin (n + 3))) (hc : c ≠ ULift.up 0)
        (h : s ∈ (Chains.avoid c a b).obj d), Over G (T a b hab) (P.app a b d s c hc h)) ∧
      ∀ F : Diagram obj,
        (∀ (a b : ULift.{v} (Fin (n + 3))) (hab : a ≤ b) (d : SimplexCategoryᵒᵖ)
          (s : (Chains a b).obj d), Over G (T a b hab) (F.app a b d s)) →
        SSet.yonedaEquiv.symm (F.toFunctor : (SimplicialNerve C) _⦋n + 2⦌) ≫ pG = τ := by
  have hobj := fun a : Fin (n + 3) => map_obj_eq_yonedaEquiv_obj σ₀ P hP G hG pG hpG τ hτ a
  refine ⟨fun a b hab => eqToHom (hobj a.down) ≫
    (yonedaEquiv τ : ComposableArrows D (n + 2)).map
      (homOfLE (show a.down ≤ b.down from hab)) ≫ eqToHom (hobj b.down).symm, ?_, ?_, ?_⟩
  · intro a c b h₁ h₂
    exact eqToHom_map_comp_eqToHom_map (yonedaEquiv τ : ComposableArrows D (n + 2))
      (homOfLE (show a.down ≤ c.down from h₁)) (homOfLE (show c.down ≤ b.down from h₂))
      (hobj a.down) (hobj c.down) (hobj b.down)
  · intro a b hab d s c hc h k
    have hmap := P.app_map a b (SimplexCategory.const ⦋0⦌ d.unop k).op s c hc h
    rw [← hmap]
    exact hom_eq_of_sigma_mk_eq
      ((sigma_map_app_vertex_eq σ₀ P hP G hG pG hpG τ hτ a b hab _ c hc _).trans
        (sigma_mk_eqToHom_comp_eq (hobj a.down) (hobj b.down).symm _).symm)
  · intro F hF
    refine (SSet.yonedaEquiv_symm_comp _ _).trans ?_
    refine yonedaEquiv.symm_apply_eq.2 ?_
    refine (hpG (op ⦋n + 2⦌) F.toFunctor).trans ?_
    refine CategoryTheory.Functor.ext (fun a => hobj a) (fun a b f => ?_)
    have hab : (ULift.up a : ULift.{v} (Fin (n + 3))) ≤ ULift.up b := (leOfHom f : a ≤ b)
    have h := hF (ULift.up a) (ULift.up b) hab (op ⦋0⦌)
      (homEquiv' _ _ (edgePath (ULift.up a) (ULift.up b) hab)) 0
    have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
    rw [show (SimplexCategory.const ⦋0⦌ (unop (op ⦋0⦌)) 0) = 𝟙 _ from h0, op_id,
      CategoryTheory.Functor.map_id] at h
    refine Eq.trans ?_ h
    change G.map ((underlying F.toFunctor).map (edgePath (ULift.up a) (ULift.up b) _)) = _
    rw [underlying_map]
    rfl

end CoherentNerve
