import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Groupoid

/-!
# Nerves of categories

Three groups of facts on the nerve of a category, over Mathlib alone.

* Edges: the edges of the nerve are the morphisms of the category, and the map of nerves
  induced by a functor acts on edges as the functor acts on morphisms.
* Homotopies: for functors `F G : C ⥤ D` and a natural transformation `α : F ⟶ G`, the maps
  `nerveMap F` and `nerveMap G` are simplicially homotopic. The homotopy sends a pair
  consisting of a chain `x : Fin (n + 1) ⥤ C` and a monotone map `t : Fin (n + 1) → Fin 2` to
  the chain of `D` that applies `F` where `t = 0`, applies `G` where `t = 1`, and crosses from
  the one to the other with `α`.
* Kan complexes: the nerve of a groupoid is a Kan complex. Any two vertices of a chain in a
  groupoid are joined by a morphism, and a chain is the same thing as its family of vertices,
  each joined to one base vertex. A horn therefore extends to a simplex: all faces of the horn
  contain the vertex opposite to the missing face, so every vertex of the simplex to be built
  is joined to that one inside some face of the horn, and the faces agree with each other
  where they overlap.

## Main results

* `HigherCat.bijective_edge_map_nerveMap_iff`: bijectivity on edges between two vertices.
* `HigherCat.nerveHomotopy α : SSet.Homotopy (nerveMap F) (nerveMap G)`.
* `HigherCat.exists_horn_filler`: the extension of a compatible family of faces.
* `HigherCat.kanComplex_nerve_of_groupoid`: the nerve of a groupoid is a Kan complex.
-/

universe v u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-! ### Edges of nerves and functors -/

section Edge

variable {C : Type u} [Category.{v} C] {D : Type u} [Category.{v} D]

/-- The map of nerves induced by a functor acts on vertices as the functor acts on objects. -/
theorem nerveMap_app_nerveEquiv_symm (F : C ⥤ D) (c : C) :
    (nerveMap F).app (op ⦋0⦌) (nerveEquiv.symm c) = nerveEquiv.symm (F.obj c) := by
  apply nerveEquiv.injective
  rfl

/-- The map of nerves induced by a functor acts on edges as the functor acts on morphisms. -/
theorem homEquiv_map_nerveMap (F : C ⥤ D) {x y : ComposableArrows C 0}
    (e : (nerve C).Edge x y) :
    nerve.homEquiv (e.map (nerveMap F)) = F.map (nerve.homEquiv e) := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ := nerve.edgeMk_surjective e
  rw [nerve.homEquiv_edgeMk]
  exact nerve.homEquiv_edgeMk_map_nerveMap f F

/-- The map of nerves induced by a functor is bijective on the edges between two vertices
exactly when the functor is bijective on the morphisms between the corresponding objects. -/
theorem bijective_edge_map_nerveMap_iff (F : C ⥤ D) (x y : ComposableArrows C 0) :
    Function.Bijective (fun e : (nerve C).Edge x y => e.map (nerveMap F)) ↔
      Function.Bijective (F.map : (nerveEquiv x ⟶ nerveEquiv y) → _) := by
  have key : ∀ e : (nerve C).Edge x y,
      nerve.homEquiv (e.map (nerveMap F)) = F.map (nerve.homEquiv e) :=
    homEquiv_map_nerveMap F
  constructor
  · rintro ⟨hi, hs⟩
    refine ⟨fun f g hfg => ?_, fun g => ?_⟩
    · have h := hi (a₁ := nerve.homEquiv.symm f) (a₂ := nerve.homEquiv.symm g)
        (nerve.homEquiv.injective (by
          rw [key, key, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hfg))
      exact nerve.homEquiv.symm.injective h
    · obtain ⟨e, he⟩ := hs (nerve.homEquiv.symm g)
      refine ⟨nerve.homEquiv e, ?_⟩
      rw [← key]
      exact (congrArg nerve.homEquiv he).trans (Equiv.apply_symm_apply _ _)
  · rintro ⟨hi, hs⟩
    refine ⟨fun e e' h => ?_, fun e' => ?_⟩
    · apply nerve.homEquiv.injective
      apply hi
      rw [← key, ← key]
      exact congrArg nerve.homEquiv h
    · obtain ⟨f, hf⟩ := hs (nerve.homEquiv e')
      refine ⟨nerve.homEquiv.symm f, nerve.homEquiv.injective ?_⟩
      refine (key _).trans ?_
      rw [Equiv.apply_symm_apply]
      exact hf

/-- A functor is an equivalence exactly when every object of the target is isomorphic to the
image of an object of the source and the functor is bijective on every set of morphisms. -/
theorem isEquivalence_iff_essSurj_and_bijective (F : C ⥤ D) :
    F.IsEquivalence ↔ (∀ d : D, ∃ c : C, Nonempty (F.obj c ≅ d)) ∧
      ∀ c c' : C, Function.Bijective (F.map : (c ⟶ c') → _) := by
  constructor
  · intro h
    exact ⟨fun d => ⟨F.objPreimage d, ⟨F.objObjPreimageIso d⟩⟩,
      fun c c' => ⟨F.map_injective, F.map_surjective⟩⟩
  · rintro ⟨h₁, h₂⟩
    exact { faithful := ⟨fun {c c'} => (h₂ c c').1⟩
            full := ⟨fun {c c'} => (h₂ c c').2⟩
            essSurj := ⟨fun d => h₁ d⟩ }

end Edge

/-! ### Natural transformations give simplicial homotopies -/

section Homotopy

open MonoidalCategory

variable {C D : Type u} [Category.{v} C] [Category.{v} D] {F G : C ⥤ D}

/-- The functor `Fin 2 × C ⥤ D` attached to a natural transformation `α : F ⟶ G`: it is `F` on
`{0} × C`, it is `G` on `{1} × C`, and the arrow `0 ⟶ 1` acts by `α`. -/
def natTransCylinder (α : F ⟶ G) : Fin 2 × C ⥤ D :=
  Functor.uncurry.obj (ComposableArrows.mk₁ α)

/-- Over the object `0` of `Fin 2` the cylinder of a natural transformation `F ⟶ G` is `F`. -/
lemma natTransCylinder_map_zero (α : F ⟶ G) {c c' : C} (g : c ⟶ c') (h : (0 : Fin 2) ⟶ 0) :
    (natTransCylinder α).map (X := (0, c)) (Y := (0, c')) (h, g) = F.map g := by
  obtain rfl : h = 𝟙 _ := Subsingleton.elim _ _
  simp only [natTransCylinder, Functor.uncurry_obj_map]
  exact Category.id_comp _

/-- Over the object `1` of `Fin 2` the cylinder of a natural transformation `F ⟶ G` is `G`. -/
lemma natTransCylinder_map_one (α : F ⟶ G) {c c' : C} (g : c ⟶ c') (h : (1 : Fin 2) ⟶ 1) :
    (natTransCylinder α).map (X := (1, c)) (Y := (1, c')) (h, g) = G.map g := by
  obtain rfl : h = 𝟙 _ := Subsingleton.elim _ _
  simp only [natTransCylinder, Functor.uncurry_obj_map]
  exact Category.id_comp _

/-- The value on a simplex of the homotopy attached to a natural transformation: the pair of a
chain `x` of `C` and a simplex `t` of `Δ[1]` goes to the chain `(t, x) ⋙ natTransCylinder α`
of `D`. -/
def nerveHomotopyApp (α : F ⟶ G) (n : SimplexCategoryᵒᵖ)
    (p : (nerve C ⊗ (Δ[1] : SSet.{max u v})).obj n) : (nerve D).obj n :=
  (Functor.prod' (SimplexCategory.toCat.map (SSet.stdSimplex.objEquiv p.2)).toFunctor p.1) ⋙
    natTransCylinder α

/-- The map `nerve C ⊗ Δ[1] ⟶ nerve D` attached to a natural transformation `α : F ⟶ G`. -/
def nerveHomotopyMap (α : F ⟶ G) : nerve C ⊗ (Δ[1] : SSet.{max u v}) ⟶ nerve D where
  app n := ↾(nerveHomotopyApp α n)
  naturality n m f := by
    ext p
    rfl

/-- At the end `0` of the cylinder, the map attached to `α : F ⟶ G` is `nerveMap F`. -/
lemma nerveHomotopyMap_ι₀ (α : F ⟶ G) : SSet.ι₀ ≫ nerveHomotopyMap α = nerveMap F := by
  ext n x
  exact CategoryTheory.Functor.hext (fun i => rfl)
    (fun i j f => heq_of_eq (natTransCylinder_map_zero α (x.map f) _))

/-- At the end `1` of the cylinder, the map attached to `α : F ⟶ G` is `nerveMap G`. -/
lemma nerveHomotopyMap_ι₁ (α : F ⟶ G) : SSet.ι₁ ≫ nerveHomotopyMap α = nerveMap G := by
  ext n x
  exact CategoryTheory.Functor.hext (fun i => rfl)
    (fun i j f => heq_of_eq (natTransCylinder_map_one α (x.map f) _))

/-- A natural transformation `α : F ⟶ G` between functors induces a simplicial homotopy from
`nerveMap F` to `nerveMap G`. -/
noncomputable def nerveHomotopy (α : F ⟶ G) : SSet.Homotopy (nerveMap F) (nerveMap G) where
  h := nerveHomotopyMap α
  h₀ := nerveHomotopyMap_ι₀ α
  h₁ := nerveHomotopyMap_ι₁ α
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

end Homotopy

/-! ### The nerve of a groupoid is a Kan complex -/

section Kan

variable {G : Type u} [Groupoid.{v} G]

/-- The morphism joining the vertex `a` to the vertex `b` of a chain in a groupoid: go back
from `a` to the initial vertex, then forward to `b`. -/
noncomputable def chainConn {m : ℕ} (s : Fin (m + 1) ⥤ G) (a b : Fin (m + 1)) :
    s.obj a ⟶ s.obj b :=
  inv (s.map (homOfLE (Fin.zero_le a))) ≫ s.map (homOfLE (Fin.zero_le b))

/-- Between two ordered vertices the joining morphism is the one that the chain provides. -/
lemma chainConn_eq_map {m : ℕ} (s : Fin (m + 1) ⥤ G) {a b : Fin (m + 1)} (f : a ⟶ b) :
    chainConn s a b = s.map f := by
  have : homOfLE (Fin.zero_le b) = homOfLE (Fin.zero_le a) ≫ f := Subsingleton.elim _ _
  simp [chainConn, this]

/-- A vertex is joined to itself by the identity. -/
@[simp]
lemma chainConn_self {m : ℕ} (s : Fin (m + 1) ⥤ G) (a : Fin (m + 1)) :
    chainConn s a a = 𝟙 _ := by
  simp [chainConn]

/-- The joining morphisms of a chain compose. -/
@[simp]
lemma chainConn_trans {m : ℕ} (s : Fin (m + 1) ⥤ G) (a b c : Fin (m + 1)) :
    chainConn s a b ≫ chainConn s b c = chainConn s a c := by
  simp [chainConn]

/-- The joining morphisms of a chain restricted along a functor `θ` between finite ordinals are
those of the chain between the images under `θ`. -/
lemma chainConn_whisker {m m' : ℕ} (θ : Fin (m' + 1) ⥤ Fin (m + 1)) (s : Fin (m + 1) ⥤ G)
    (a b : Fin (m' + 1)) :
    chainConn (θ ⋙ s) a b = chainConn s (θ.obj a) (θ.obj b) := by
  have h : ∀ c : Fin (m' + 1), s.map (homOfLE (Fin.zero_le (θ.obj c))) =
      s.map (homOfLE (Fin.zero_le (θ.obj 0))) ≫ s.map (θ.map (homOfLE (Fin.zero_le c))) := by
    intro c
    rw [← s.map_comp]
    exact congrArg s.map (Subsingleton.elim _ _)
  simp only [chainConn, Functor.comp_map, h a, h b, IsIso.inv_comp, Category.assoc,
    IsIso.inv_hom_id_assoc]

/-- A vertex `p` of a chain in a groupoid, together with the morphism joining the base vertex
`c` to it, where the base vertex is identified with a fixed object `B`. -/
noncomputable def chainPoint {B : G} {m : ℕ} (s : Fin (m + 1) ⥤ G) (c : Fin (m + 1))
    (h : s.obj c = B) (p : Fin (m + 1)) : Σ g : G, (B ⟶ g) :=
  ⟨s.obj p, eqToHom h.symm ≫ chainConn s c p⟩

/-- The based vertices of a restricted chain are based vertices of the chain. -/
lemma chainPoint_whisker {B : G} {m m' : ℕ} (θ : Fin (m' + 1) ⥤ Fin (m + 1))
    (s : Fin (m + 1) ⥤ G) (c : Fin (m' + 1)) (h : s.obj (θ.obj c) = B) (p : Fin (m' + 1)) :
    chainPoint (θ ⋙ s) c h p = chainPoint s (θ.obj c) h (θ.obj p) := by
  simp only [chainPoint, chainConn_whisker]
  rfl

/-- Equal chains with equal base vertices have the same based vertices. -/
lemma chainPoint_congr {B : G} {m : ℕ} {s s' : Fin (m + 1) ⥤ G} (hs : s = s')
    {c c' : Fin (m + 1)} (hc : c = c') (h : s.obj c = B) (h' : s'.obj c' = B)
    (p : Fin (m + 1)) :
    chainPoint s c h p = chainPoint s' c' h' p := by
  subst hs hc
  rfl

/-- A chain is recovered from its based vertices: the morphism from the vertex `p` to the
vertex `q` goes back to the base object and forward again. -/
lemma chainPoint_inv_comp {B : G} {m : ℕ} (s : Fin (m + 1) ⥤ G) (c : Fin (m + 1))
    (h : s.obj c = B) {p q : Fin (m + 1)} (f : p ⟶ q) :
    inv (chainPoint s c h p).2 ≫ (chainPoint s c h q).2 = s.map f := by
  simp only [chainPoint, IsIso.inv_comp, inv_eqToHom, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  rw [← chainConn_eq_map s f, ← chainConn_trans s p c q]
  congr 1
  rw [← cancel_mono (chainConn s c p)]
  simp

/-- The functor from a preorder to a groupoid given by a family of objects, each joined to a
fixed object `B`: the morphism between two of them goes back to `B` and forward again. -/
noncomputable def functorOfPoints {B : G} {P : Type*} [Preorder P]
    (d : P → Σ g : G, (B ⟶ g)) : P ⥤ G where
  obj v := (d v).1
  map {v w} _ := inv (d v).2 ≫ (d w).2

/-- The composite through the base object depends only on the two based objects. -/
lemma heq_inv_comp {B : G} {d d' e e' : Σ g : G, (B ⟶ g)} (hd : d = d') (he : e = e') :
    HEq (inv d.2 ≫ e.2) (inv d'.2 ≫ e'.2) := by
  subst hd he
  rfl

/-- The functor `Fin (m + 1) ⥤ Fin (m + 2)` of the `j`-th coface map, which misses `j`. -/
abbrev cofaceFunctor {m : ℕ} (j : Fin (m + 2)) : Fin (m + 1) ⥤ Fin (m + 2) :=
  (SimplexCategory.toCat.map (SimplexCategory.δ j)).toFunctor

/-- On objects the `j`-th coface functor is `Fin.succAbove j`. -/
lemma cofaceFunctor_obj {m : ℕ} (j : Fin (m + 2)) (p : Fin (m + 1)) :
    (cofaceFunctor j).obj p = j.succAbove p := rfl

/-- The cosimplicial identity for two coface functors, missing `j < k`. -/
lemma cofaceFunctor_comp {m : ℕ} (j k : Fin (m + 3)) (hjk : j < k) :
    cofaceFunctor (k.pred (Fin.ne_zero_of_lt hjk)) ⋙ cofaceFunctor j =
      cofaceFunctor (j.castPred (Fin.ne_last_of_lt hjk)) ⋙ cofaceFunctor k := by
  have h := SimplexCategory.δ_comp_δ' (i := j.castPred (Fin.ne_last_of_lt hjk)) (j := k)
    (by simpa using hjk)
  simp only [Fin.castSucc_castPred] at h
  have h2 := congrArg (fun f => (SimplexCategory.toCat.map f).toFunctor) h
  simp only [Functor.map_comp] at h2
  exact h2.symm

/-- A vertex that lies in the `j`-th and in the `k`-th face of a simplex, `j < k`, lies in
their common face. -/
lemma exists_common_face {m : ℕ} (j k : Fin (m + 3)) (hjk : j < k) (p p' : Fin (m + 2))
    (h : j.succAbove p = k.succAbove p') :
    ∃ r : Fin (m + 1), p = (k.pred (Fin.ne_zero_of_lt hjk)).succAbove r ∧
      p' = (j.castPred (Fin.ne_last_of_lt hjk)).succAbove r := by
  have hp : p ≠ k.pred (Fin.ne_zero_of_lt hjk) := by
    rintro rfl
    rw [Fin.succAbove_pred_of_lt _ _ hjk] at h
    exact Fin.ne_succAbove _ _ h
  obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hp
  refine ⟨r, rfl, ?_⟩
  have h3 := congrArg (fun F => F.obj r) (cofaceFunctor_comp j k hjk)
  simp only [Functor.comp_obj, cofaceFunctor_obj] at h3
  rw [h3] at h
  exact (Fin.succAbove_right_injective h).symm

section Filler

variable {m : ℕ} {i : Fin (m + 3)} (x : ∀ j : Fin (m + 3), j ≠ i → (Fin (m + 2) ⥤ G))
  (hx : ∀ (j k : Fin (m + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k),
    cofaceFunctor (k.pred (Fin.ne_zero_of_lt hjk)) ⋙ x j hj =
      cofaceFunctor (j.castPred (Fin.ne_last_of_lt hjk)) ⋙ x k hk)

include hx in
/-- In a family of chains that is compatible as the faces of a horn, a vertex of the simplex
that lies in two faces is the same object in both. -/
lemma horn_obj_compat (j k : Fin (m + 3)) (hj : j ≠ i) (hk : k ≠ i) (p p' : Fin (m + 2))
    (h : j.succAbove p = k.succAbove p') : (x j hj).obj p = (x k hk).obj p' := by
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · obtain ⟨r, rfl, rfl⟩ := exists_common_face j k hjk p p' h
    exact congrArg (fun F => F.obj r) (hx j k hj hk hjk)
  · obtain rfl := Fin.succAbove_right_injective h
    rfl
  · obtain ⟨r, rfl, rfl⟩ := exists_common_face k j hkj p' p h.symm
    exact (congrArg (fun F => F.obj r) (hx k j hk hj hkj)).symm

include hx in
/-- Horn filling in the nerve of a groupoid, in terms of chains: a family of chains
`x j : Fin (m + 2) ⥤ G`, one for each `j ≠ i`, that agree on common faces, is the family of
faces of a chain `y : Fin (m + 3) ⥤ G`. -/
theorem exists_horn_filler :
    ∃ y : Fin (m + 3) ⥤ G, ∀ (j : Fin (m + 3)) (hj : j ≠ i), cofaceFunctor j ⋙ y = x j hj := by
  obtain ⟨j₀, hj₀⟩ := exists_ne i
  have hb : ∀ (j : Fin (m + 3)) (hj : j ≠ i), ∃ b, j.succAbove b = i :=
    fun j hj => Fin.exists_succAbove_eq hj.symm
  choose b hb using hb
  let B : G := (x j₀ hj₀).obj (b j₀ hj₀)
  have hB : ∀ (j : Fin (m + 3)) (hj : j ≠ i), (x j hj).obj (b j hj) = B := fun j hj =>
    horn_obj_compat x hx j j₀ hj hj₀ _ _ ((hb j hj).trans (hb j₀ hj₀).symm)
  let vdat : ∀ (j : Fin (m + 3)) (_ : j ≠ i), Fin (m + 2) → Σ g : G, (B ⟶ g) :=
    fun j hj p => chainPoint (x j hj) (b j hj) (hB j hj) p
  have aux : ∀ (j k : Fin (m + 3)) (hj : j ≠ i) (hk : k ≠ i) (_ : j < k) (p p' : Fin (m + 2)),
      j.succAbove p = k.succAbove p' → vdat j hj p = vdat k hk p' := by
    intro j k hj hk hjk p p' h
    obtain ⟨r, rfl, rfl⟩ := exists_common_face j k hjk p p' h
    obtain ⟨s, hs, hs'⟩ := exists_common_face j k hjk (b j hj) (b k hk)
      ((hb j hj).trans (hb k hk).symm)
    have h1 : (x j hj).obj ((cofaceFunctor (k.pred (Fin.ne_zero_of_lt hjk))).obj s) = B := by
      rw [cofaceFunctor_obj, ← hs]; exact hB j hj
    have h2 : (x k hk).obj ((cofaceFunctor (j.castPred (Fin.ne_last_of_lt hjk))).obj s) = B := by
      rw [cofaceFunctor_obj, ← hs']; exact hB k hk
    calc vdat j hj _ = chainPoint (x j hj) _ h1
            ((cofaceFunctor (k.pred (Fin.ne_zero_of_lt hjk))).obj r) :=
          chainPoint_congr rfl hs _ _ _
      _ = chainPoint (cofaceFunctor (k.pred (Fin.ne_zero_of_lt hjk)) ⋙ x j hj) s h1 r :=
          (chainPoint_whisker _ _ _ _ _).symm
      _ = chainPoint (cofaceFunctor (j.castPred (Fin.ne_last_of_lt hjk)) ⋙ x k hk) s h2 r :=
          chainPoint_congr (hx j k hj hk hjk) rfl _ _ _
      _ = chainPoint (x k hk) _ h2 ((cofaceFunctor (j.castPred (Fin.ne_last_of_lt hjk))).obj r) :=
          chainPoint_whisker _ _ _ _ _
      _ = vdat k hk _ := chainPoint_congr rfl hs'.symm _ _ _
  have hV : ∀ (j k : Fin (m + 3)) (hj : j ≠ i) (hk : k ≠ i) (p p' : Fin (m + 2)),
      j.succAbove p = k.succAbove p' → vdat j hj p = vdat k hk p' := by
    intro j k hj hk p p' h
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · exact aux j k hj hk hjk p p' h
    · obtain rfl := Fin.succAbove_right_injective h
      rfl
    · exact (aux k j hk hj hkj p' p h.symm).symm
  classical
  let dat : Fin (m + 3) → Σ g : G, (B ⟶ g) := fun v =>
    if h : ∃ (j : Fin (m + 3)) (hj : j ≠ i) (p : Fin (m + 2)), j.succAbove p = v then
      vdat h.choose h.choose_spec.choose h.choose_spec.choose_spec.choose
    else ⟨B, 𝟙 B⟩
  have hdat : ∀ (j : Fin (m + 3)) (hj : j ≠ i) (p : Fin (m + 2)),
      dat (j.succAbove p) = vdat j hj p := by
    intro j hj p
    have h : ∃ (j' : Fin (m + 3)) (hj' : j' ≠ i) (p' : Fin (m + 2)),
        j'.succAbove p' = j.succAbove p := ⟨j, hj, p, rfl⟩
    simp only [dat, dif_pos h]
    exact hV _ _ _ _ _ _ h.choose_spec.choose_spec.choose_spec
  refine ⟨functorOfPoints dat, fun j hj => ?_⟩
  refine CategoryTheory.Functor.hext (fun p => congrArg Sigma.fst (hdat j hj p)) (fun p q f => ?_)
  exact (heq_inv_comp (hdat j hj p) (hdat j hj q)).trans
    (heq_of_eq (chainPoint_inv_comp _ _ _ f))

end Filler

/-- The `j`-th face of a simplex of a nerve is the chain restricted along the `j`-th coface
functor. -/
lemma nerve_δ_eq {m : ℕ} (j : Fin (m + 2)) (y : (nerve G) _⦋m + 1⦌) :
    (nerve G).δ j y = cofaceFunctor j ⋙ y := rfl

/-- The nerve of a groupoid is a Kan complex. -/
theorem kanComplex_nerve_of_groupoid (G : Type u) [Groupoid.{v} G] :
    SSet.KanComplex (nerve G) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  cases n with
  | zero =>
    obtain ⟨j, hj⟩ := exists_ne i
    refine ⟨SSet.stdSimplex.σ 0 ≫ f j hj, fun k hk => ?_⟩
    obtain rfl : k = j := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
    have h0 : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.σ (0 : Fin 1) = 𝟙 _ :=
      CosimplicialObject.δ_comp_σ_self SSet.stdSimplex (i := (0 : Fin 1))
    have h1 : SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.σ (0 : Fin 1) = 𝟙 _ :=
      CosimplicialObject.δ_comp_σ_succ SSet.stdSimplex (i := (0 : Fin 1))
    fin_cases k
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ f _ hj) h0).trans (Category.id_comp _))
    · exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ f _ hj) h1).trans (Category.id_comp _))
  | succ m =>
    obtain ⟨y, hy⟩ := exists_horn_filler (i := i) (fun j hj => SSet.yonedaEquiv (f j hj))
      (fun j k hj hk hjk => by
        have h := congrArg SSet.yonedaEquiv (hf j k hj hk hjk)
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at h
        exact h)
    let y' : (nerve G) _⦋m + 1 + 1⦌ := y
    refine ⟨SSet.yonedaEquiv.symm y', fun j hj => ?_⟩
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp]
    have e : SSet.yonedaEquiv (SSet.yonedaEquiv.symm y') = y' :=
      Equiv.apply_symm_apply _ _
    exact (congrArg ((nerve G).δ j) e).trans (hy j hj)

end Kan

end HigherCat
