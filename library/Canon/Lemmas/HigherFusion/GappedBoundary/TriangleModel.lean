import Canon.HigherCat.HomSpace
import Canon.Lemmas.HigherCat.DiscreteFibre
import Canon.TensorCat.TC.Presentation

/-!
# A triangle with two long edges

The category with arrows `0 ⟶ 1 ⟶ 2` and one further arrow `0 ⟶ 2`, as a 3-uple simplicial space
with discrete levels, constant in two directions. The spaces of arrows of the two short edges are
points, that of the long edges has two labels.

## Main results

* `HigherFusion.Triangle.nonempty_isTerminal_short`: the short edges.
* `HigherFusion.Triangle.exists_label`: both labels occur on long edges.
-/

noncomputable section

namespace HigherFusion.Triangle

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace

/-- The objects of the triangle. -/
def Vertices : Type := Fin 3

instance : SmallCategory Vertices where
  Hom a b := {u : Bool // (show Fin 3 from a) ≤ b ∧
    (u = true → (show Fin 3 from a) = 0 ∧ (show Fin 3 from b) = 2)}
  id a := ⟨false, le_rfl, nofun⟩
  comp {a b c} u v := ⟨u.1 || v.1, u.2.1.trans v.2.1, fun h => by
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact ⟨(u.2.2 h).1, le_antisymm (Fin.le_last _) ((u.2.2 h).2.ge.trans v.2.1)⟩
    · exact ⟨le_antisymm (u.2.1.trans (v.2.2 h).1.le) (Fin.zero_le _), (v.2.2 h).2⟩⟩
  id_comp _ := Subtype.ext (Bool.false_or _)
  comp_id _ := Subtype.ext (Bool.or_false _)
  assoc _ _ _ := Subtype.ext (Bool.or_assoc _ _ _)

/-- The cells of the nerve, by their first index. -/
abbrev cells : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Type :=
  (Pi.eval (fun _ : Fin 3 => SimplexCategory) 0).op ⋙ nerve Vertices

/-- The triangle as a 3-uple simplicial space. -/
abbrev space : NUpleSimplicialSpace.{0} 3 :=
  cells ⋙ discrete

/-- A vertex as an object. -/
abbrev vertex (a : Fin 3) : space.Obj :=
  (ComposableArrows.mk₀ (show Vertices from a) : ComposableArrows Vertices 0)

/-- The label of an arrow. -/
def arrowLabel : space.curry _⦋1⦌ ⟶ NUpleSimplicialSpace.const 2 (discrete.obj Bool) where
  app K := discrete.map (↾fun (s : ComposableArrows Vertices 1) => (s.map' 0 1).1)
  naturality K K' φ := by
    refine Eq.trans ?_ (Category.comp_id _).symm
    change discrete.map _ ≫ discrete.map _ = _
    rw [← discrete.map_comp]
    rfl

/-- The label of an arrow between two objects. -/
def homLabel (x y : space.Obj) :
    space.homSpace x y ⟶ NUpleSimplicialSpace.const 2 (discrete.obj Bool) :=
  TensorCat.TCPresentation.homSpaceArrow space x y ≫ arrowLabel

variable (a b : Fin 3) (K : (Fin 2 → SimplexCategory)ᵒᵖ)

/-- The ends of the edges in the level `K`. -/
abbrev ends : (space.curry _⦋1⦌).obj K ⟶ (space.curry _⦋0⦌ ⊗ space.curry _⦋0⦌).obj K :=
  (lift (space.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (space.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app K

/-- The pair of vertices in the level `K`. -/
abbrev pair : Δ[0] ⟶ (space.curry _⦋0⦌ ⊗ space.curry _⦋0⦌).obj K :=
  (lift (space.objPoint (vertex a)) (space.objPoint (vertex b))).app K

/-- Pairs of vertices have only constant paths. -/
theorem hasConstantPaths_pairs :
    HasConstantPaths ((space.curry _⦋0⦌ ⊗ space.curry _⦋0⦌).obj K) :=
  (hasConstantPaths_discrete _).tensor (hasConstantPaths_discrete _)

/-- The elements of the fibre over a pair are the edges between the two vertices. -/
theorem mem_fibre_iff (s : ComposableArrows Vertices 1) :
    (ends K).app (op ⦋0⦌) s = (pair a b K).app (op ⦋0⦌) pointVertex ↔
      s.obj 0 = a ∧ s.obj 1 = b := by
  constructor
  · intro h
    exact ⟨congrArg (fun t : ComposableArrows Vertices 0 => t.obj 0) (congrArg Prod.fst h),
      congrArg (fun t : ComposableArrows Vertices 0 => t.obj 0) (congrArg Prod.snd h)⟩
  · rintro ⟨h₀, h₁⟩
    exact Prod.ext (ComposableArrows.ext₀ h₀) (ComposableArrows.ext₀ h₁)

/-- Two edges with the same ends and label are equal. -/
theorem edge_ext {s t : ComposableArrows Vertices 1} (h₀ : s.obj 0 = t.obj 0)
    (h₁ : s.obj 1 = t.obj 1) (h : (s.map' 0 1).1 = (t.map' 0 1).1) : s = t := by
  obtain ⟨p, q, f, rfl⟩ := ComposableArrows.mk₁_surjective s
  obtain ⟨p', q', g, rfl⟩ := ComposableArrows.mk₁_surjective t
  obtain rfl : p = p' := h₀
  obtain rfl : q = q' := h₁
  exact congrArg _ (Subtype.ext h)

/-- Between the two vertices of a short edge the arrows form a point. -/
theorem nonempty_isTerminal_short (hab : a ≤ b) (hne : ¬ (a = 0 ∧ b = 2))
    (x y : space.Obj) (hx : x = vertex a) (hy : y = vertex b) :
    Nonempty (IsTerminal ((space.homSpace x y).obj K)) := by
  subst hx hy
  let f := ends K
  let g := pair a b K
  have hunique : ∀ s t : discreteFibre f g, s = t := fun s t => by
    obtain ⟨s₀, s₁⟩ := (mem_fibre_iff a b K s.1).1 s.2
    obtain ⟨t₀, t₁⟩ := (mem_fibre_iff a b K t.1).1 t.2
    refine Subtype.ext (edge_ext (s₀.trans t₀.symm) (s₁.trans t₁.symm) ?_)
    have hf : ∀ u : ComposableArrows Vertices 1, u.obj 0 = a → u.obj 1 = b →
        (u.map' 0 1).1 = false := fun u u₀ u₁ => Bool.eq_false_iff.2 fun e =>
      hne ⟨u₀.symm.trans ((u.map' 0 1).2.2 e).1, u₁.symm.trans ((u.map' 0 1).2.2 e).2⟩
    exact (hf s.1 s₀ s₁).trans (hf t.1 t₀ t₁).symm
  let e : ComposableArrows Vertices 1 :=
    ComposableArrows.mk₁ (X₀ := (show Vertices from a)) (X₁ := (show Vertices from b))
      ⟨false, hab, nofun⟩
  let s₀ : discreteFibre f g := ⟨e, (mem_fibre_iff a b K e).2 ⟨rfl, rfl⟩⟩
  let i := discreteFibreIso (hasConstantPaths_pairs K) f g
  refine ⟨IsTerminal.ofIso (IsTerminal.ofUniqueHom
    (fun _ => SSet.const (Y := discrete.obj (discreteFibre f g)) s₀) fun _ m =>
      discrete_hom_ext fun _ => hunique _ _) i.symm⟩

/-- The long edges carry both labels. -/
theorem exists_label (β : Bool) :
    ∃ q : (space.homSpace (vertex 0) (vertex 2)).Obj,
      objMap (homLabel (vertex 0) (vertex 2)) q = β := by
  let K : (Fin 2 → SimplexCategory)ᵒᵖ := op (zeroIndex 2)
  let e : ComposableArrows Vertices 1 :=
    ComposableArrows.mk₁ (X₀ := (show Vertices from (0 : Fin 3)))
      (X₁ := (show Vertices from (2 : Fin 3))) ⟨β, Fin.zero_le _, fun _ => ⟨rfl, rfl⟩⟩
  let s : discreteFibre (ends K) (pair 0 2 K) := ⟨e, (mem_fibre_iff 0 2 K e).2 ⟨rfl, rfl⟩⟩
  refine ⟨(discreteFibre.vertexEquiv (hasConstantPaths_pairs K) _ _).symm s, ?_⟩
  change (arrowLabel.app K).app (op ⦋0⦌) ((hoPullback.fst (ends K) (pair 0 2 K)).app (op ⦋0⦌) _) = β
  exact congrArg (fun u : ComposableArrows Vertices 1 => (u.map' 0 1).1)
    (discreteFibre.fst_vertexEquiv_symm (hasConstantPaths_pairs K) _ _ s)

/-- Arrows keep the order of vertices. -/
theorem le_of_arrow (x y : space.Obj) (k : (space.homSpace x y).Obj) :
    (show Fin 3 from (x : ComposableArrows Vertices 0).obj 0) ≤
      (y : ComposableArrows Vertices 0).obj 0 := by
  obtain ⟨a, rfl⟩ : ∃ a, vertex a = x :=
    ⟨(x : ComposableArrows Vertices 0).obj 0, ComposableArrows.ext₀ rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b, vertex b = y :=
    ⟨(y : ComposableArrows Vertices 0).obj 0, ComposableArrows.ext₀ rfl⟩
  let K : (Fin 2 → SimplexCategory)ᵒᵖ := op (zeroIndex 2)
  let s := discreteFibre.vertexEquiv (hasConstantPaths_pairs K) (ends K) (pair a b K) k
  obtain ⟨h₀, h₁⟩ := (mem_fibre_iff a b K s.1).1 s.2
  have h := ((show ComposableArrows Vertices 1 from s.1).map' 0 1).2.1
  exact (le_of_eq (α := Fin 3) h₀.symm).trans (h.trans (le_of_eq (α := Fin 3) h₁))

/-- Composition witnesses on the two short edges exist. -/
theorem nonempty_compSpace : Nonempty (space.compSpace (vertex 0) (vertex 1) (vertex 2)).Obj := by
  let K : (Fin 2 → SimplexCategory)ᵒᵖ := op (zeroIndex 2)
  let t : ComposableArrows Vertices 2 :=
    ComposableArrows.mk₂ (X₀ := (show Vertices from (0 : Fin 3)))
      (X₁ := (show Vertices from (1 : Fin 3))) (X₂ := (show Vertices from (2 : Fin 3)))
      ⟨false, by decide, nofun⟩ ⟨false, by decide, nofun⟩
  let f := (lift (space.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
    (lift (space.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
      (space.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op))).app K
  let g := (lift (space.objPoint (vertex 0))
    (lift (space.objPoint (vertex 1)) (space.objPoint (vertex 2)))).app K
  have hZ : HasConstantPaths
      ((space.curry _⦋0⦌ ⊗ (space.curry _⦋0⦌ ⊗ space.curry _⦋0⦌)).obj K) :=
    (hasConstantPaths_discrete _).tensor
      ((hasConstantPaths_discrete _).tensor (hasConstantPaths_discrete _))
  let s : discreteFibre f g := ⟨t, Prod.ext (ComposableArrows.ext₀ rfl)
    (Prod.ext (ComposableArrows.ext₀ rfl) (ComposableArrows.ext₀ rfl))⟩
  exact ⟨(discreteFibre.vertexEquiv hZ f g).symm s⟩

end HigherFusion.Triangle

end
