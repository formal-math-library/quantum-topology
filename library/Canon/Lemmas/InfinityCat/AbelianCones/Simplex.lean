import Canon.Lemmas.InfinityCat.AbelianCones.Basic
import Canon.Lemmas.InfinityCat.CoherentExtension
import Canon.Lemmas.InfinityCat.CoherentHorn
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Extending cones over a simplex

Let `D ⟶ D'` be a map of diagrams of simplicial abelian groups on the simplex with vertices
`0, …, n` and let a cone be given on the faces that omit some vertex in a set `S`, which contains
the last vertex.  What is missing of a cone on the whole simplex is its values on the cube of
chains of paths from the apex to the last vertex; they are prescribed on the chains that avoid a
vertex in `S` or pass through a vertex before the last one.  So the cone extends, compatibly with
given parameters in `K ⊆ B` and a given cone in `D'`, as soon as this inclusion of cubes times
`K ⊆ B` lifts against the component of the map at the last vertex.

## Main definitions and results

* `CoherentNerve.Simplex n`, `CoherentNerve.faces S`, `CoherentNerve.knownPart S`;
* `CoherentNerve.AbDiagram.cones.exists_extension_simplex`.
-/

universe v

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace CoherentNerve

/-- The linear order with `n + 1` elements, as a small category in the universe `v`. -/
abbrev Simplex (n : ℕ) : Type v := AsSmall.{v} (Fin (n + 1))

variable {n : ℕ}

/-- A vertex of the simplex. -/
abbrev vertex (e : Fin (n + 1)) : Simplex.{v} n := AsSmall.up.obj e

/-- The chain in the simplex given by a map of simplices. -/
def simplexOf {m : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) : ComposableArrows (Simplex.{v} n) m :=
  (SimplexCategory.toCat.map g).toFunctor ⋙ AsSmall.up

/-- The map of simplices of a chain in the simplex. -/
def orderHomOf {m : ℕ} (σ : ComposableArrows (Simplex.{v} n) m) : ⦋m⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk
    ⟨fun i => AsSmall.down.obj (σ.obj i), fun _ _ h => leOfHom (σ.map (homOfLE h)).down⟩

/-- A chain in the simplex is given by its map of simplices. -/
theorem simplexOf_orderHomOf {m : ℕ} (σ : ComposableArrows (Simplex.{v} n) m) :
    simplexOf (orderHomOf σ) = σ :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    ULift.ext _ _ (Subsingleton.elim _ _)

/-- The chains that miss a vertex in `S`. -/
def faces (S : Set (Fin (n + 1))) : (nerve (Simplex.{v} n)).Subcomplex where
  obj _ := {σ | ∃ c ∈ S, ∀ i, AsSmall.down.obj ((σ : ComposableArrows _ _).obj i) ≠ c}
  map _ _ := fun ⟨c, hc, h⟩ => ⟨c, hc, fun _ => h _⟩

/-- The chains of paths from the apex to the last vertex on which the values of a cone are
prescribed by its values on the faces that omit a vertex in `S`. -/
def knownPart (S : Set (Fin (n + 1))) :
    (Chains (apex.{v} n) (aboveApex n ⟨Fin.last n⟩)).Subcomplex where
  obj d := {s | (∃ c ∈ S, s ∈ (Chains.avoid (aboveApex n ⟨c⟩) _ _).obj d) ∨
    ∃ e, e < Fin.last n ∧ s ∈ (Chains.through (aboveApex n ⟨e⟩) _ _).obj d}
  map θ := by
    rintro s (⟨c, hc, hs⟩ | ⟨e, he, hs⟩)
    · exact Or.inl ⟨c, hc, (Chains.avoid _ _ _).map θ hs⟩
    · exact Or.inr ⟨e, he, (Chains.through _ _ _).map θ hs⟩

/-- The map from the vertices of the cone to those of the simplex which forgets the apex. -/
def belowApex (n : ℕ) : Level.{v} (n + 1) →o Level.{v} n where
  toFun x := ⟨Fin.cases (motive := fun _ => Fin (n + 1)) 0 id x.down⟩
  monotone' := by
    rintro ⟨x⟩ ⟨y⟩ (h : x ≤ y)
    refine (?_ : Fin.cases (motive := fun _ => Fin (n + 1)) 0 id x ≤
      Fin.cases (motive := fun _ => Fin (n + 1)) 0 id y)
    induction x using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ a =>
      induction y using Fin.cases with
      | zero => exact absurd (le_antisymm h (Fin.zero_le _)) (Fin.succ_ne_zero a)
      | succ b => exact Fin.succ_le_succ_iff.1 h

/-- A vertex of a cone is the apex or lies above a vertex of the simplex. -/
theorem eq_apex_or_aboveApex (x : Level.{v} (n + 1)) :
    x = apex n ∨ ∃ e : Fin (n + 1), x = aboveApex n ⟨e⟩ := by
  obtain ⟨x⟩ := x
  induction x using Fin.cases with
  | zero => exact Or.inl rfl
  | succ e => exact Or.inr ⟨e, rfl⟩

/-- A chain of paths above the apex comes from the simplex. -/
theorem push_aboveApex_belowApex {i j : Level.{v} n} {d : SimplexCategoryᵒᵖ}
    (u : (Chains (aboveApex n i) (aboveApex n j)).obj d) :
    Chains.push (aboveApex n) (Chains.push (belowApex n) u : (Chains i j).obj d) = u := by
  refine Chains.ext fun l => ?_
  rw [Chains.push_obj]
  erw [Chains.push_obj]
  rw [← Set.image_comp]
  refine (Set.image_congr fun x hx => ?_).trans (Set.image_id _)
  rcases eq_apex_or_aboveApex x with rfl | ⟨e, rfl⟩
  · have h : aboveApex n i ≤ apex n := (u.obj l).left_le _ hx
    exact absurd (le_antisymm h (Fin.zero_le _) :) fun h' =>
      Fin.succ_ne_zero i.down (congrArg ULift.down h')
  · rfl

/-- The apex is the least vertex of a cone. -/
theorem apex_le (x : Level.{v} (n + 1)) : apex n ≤ x := Fin.zero_le x.down

/-- A chain to a vertex of a simplex that passes through a vertex is a composite there. -/
theorem exists_eq_comp {e k : Level.{v} n} (hek : e ≤ k) {d : SimplexCategoryᵒᵖ}
    (s : (Chains (apex n) (aboveApex n k)).obj d)
    (hs : s ∈ (Chains.through (aboveApex n e) _ _).obj d) :
    ∃ (s₁ : (Chains (apex n) (aboveApex n e)).obj d) (t : (Chains e k).obj d),
      s = Chains.comp s₁ (Chains.push (aboveApex n) t) := by
  refine ⟨Chains.cutLeft _ (apex_le _) s,
    Chains.push (belowApex n) (Chains.cutRight _ ((aboveApex n).monotone hek) s), ?_⟩
  exact (Chains.comp_cutLeft_cutRight (apex_le _) ((aboveApex n).monotone hek) s hs).symm.trans
    (congrArg (Chains.comp _) (push_aboveApex_belowApex _).symm)

namespace Chains

/-- Two chains with the same sets and equal ends are heterogeneously equal. -/
theorem heq_of_obj {J : Type v} [LinearOrder J] {a b a' b' : J} (ha : a = a') (hb : b = b')
    {d : SimplexCategoryᵒᵖ} {s : (Chains a b).obj d} {s' : (Chains a' b').obj d}
    (h : ∀ i, (s.obj i).I = (s'.obj i).I) : HEq s s' := by
  subst ha hb
  exact heq_of_eq (ext h)

end Chains

namespace AbDiagram

variable {D D' : AbDiagram (Simplex.{v} n)}

/-- A vertex of the simplex with an element of its group. -/
abbrev Value (D : AbDiagram (Simplex.{v} n)) (d : SimplexCategoryᵒᵖ) : Type v :=
  Σ e : Level.{v} n, (D.obj (vertex (e.down))).obj d

/-- A vertex of a simplex with a chain of paths to it from the apex. -/
abbrev Arg (m : ℕ) (d : SimplexCategoryᵒᵖ) : Type v :=
  Σ j : Level.{v} m, (Chains (apex m) (aboveApex m j)).obj d

/-- The image of a vertex with a chain under a map of simplices. -/
noncomputable def Arg.push {m l : ℕ} (f : ⦋m⦌ ⟶ ⦋l⦌) {d : SimplexCategoryᵒᵖ} (p : Arg.{v} m d) :
    Arg.{v} l d :=
  ⟨levelMap f p.1, Chains.push (coneMap f) p.2⟩

/-- Pushing is functorial. -/
theorem Arg.push_push {m l r : ℕ} (f : ⦋m⦌ ⟶ ⦋l⦌) (g : ⦋l⦌ ⟶ ⦋r⦌) {d : SimplexCategoryᵒᵖ}
    (p : Arg.{v} m d) : Arg.push g (Arg.push f p) = Arg.push (f ≫ g) p := by
  refine Sigma.ext rfl (heq_of_eq (Chains.ext fun i => ?_))
  change coneMap g '' (coneMap f '' _) = coneMap (f ≫ g) '' _
  rw [← Set.image_comp]
  refine Set.image_congr fun x _ => ?_
  obtain ⟨x⟩ := x
  induction x using Fin.cases <;> rfl

/-- A map of simplices that fixes the sets of a chain and its end fixes the chain. -/
theorem Arg.push_eq_self {f : ⦋n⦌ ⟶ ⦋n⦌} {d : SimplexCategoryᵒᵖ} (p : Arg.{v} n d)
    (hj : levelMap f p.1 = p.1)
    (hf : ∀ (i : Fin (d.unop.len + 1)) (c : Fin (n + 1)), aboveApex n ⟨c⟩ ∈ (p.2.obj i).I →
      f.toOrderHom c = c) : Arg.push f p = p := by
  refine Sigma.ext hj (Chains.heq_of_obj rfl (congrArg (aboveApex n) hj) fun i => ?_)
  change coneMap f '' _ = _
  refine (Set.image_congr fun x hx => ?_).trans (Set.image_id _)
  rcases eq_apex_or_aboveApex x with rfl | ⟨c, rfl⟩
  · rfl
  · exact congrArg (fun c => aboveApex n ⟨c⟩) (hf i c hx)

namespace cones

variable {A : (nerve (Simplex.{v} n)).Subcomplex} {B : SSet.{v}}

/-- The value of a cone at a vertex of a chain, with the vertex of the simplex. -/
def value (h : D.cones A B) {m : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) (hg : simplexOf g ∈ A.obj (op ⦋m⦌))
    {d : SimplexCategoryᵒᵖ} (b : B.obj d) (p : Arg.{v} m d) : D.Value d :=
  ⟨levelMap g p.1, h.1 m ⟨simplexOf g, hg⟩ p.1 d b p.2⟩

/-- The values of a cone are natural in the chain. -/
theorem value_push (h : D.cones A B) {m l : ℕ} (f : ⦋m⦌ ⟶ ⦋l⦌) (g : ⦋l⦌ ⟶ ⦋n⦌)
    (hg : simplexOf g ∈ A.obj (op ⦋l⦌)) {d : SimplexCategoryᵒᵖ} (b : B.obj d)
    (p : Arg.{v} m d) :
    value h g hg b (Arg.push f p) = value h (f ≫ g) (A.map f.op hg) b p :=
  Sigma.ext rfl (heq_of_eq (val_comap h f ⟨simplexOf g, hg⟩ p.1 b p.2))

/-- A map of simplices that keeps a chain can be put in front. -/
theorem value_eq_of_push_eq (h : D.cones A B) {f g g' : ⦋n⦌ ⟶ ⦋n⦌}
    (hg : simplexOf g ∈ A.obj (op ⦋n⦌)) (hg' : simplexOf g' ∈ A.obj (op ⦋n⦌)) (e : f ≫ g = g')
    {d : SimplexCategoryᵒᵖ} (b : B.obj d) (p : Arg.{v} n d) (hp : Arg.push f p = p) :
    value h g hg b p = value h g' hg' b p := by
  subst e
  conv_lhs => rw [← hp]
  exact value_push h f g hg b p

end cones

open cones

/-- Chains that agree have the same action. -/
theorem act_eq_of_sigma {e e' k k' : Level.{v} n} {d : SimplexCategoryᵒᵖ}
    {t : (Chains e k).obj d} {t' : (Chains e' k').obj d} {x : (D.obj (vertex (e.down))).obj d}
    {x' : (D.obj (vertex (e'.down))).obj d} (he : e = e') (hk : k = k') (ht : HEq t t')
    (hx : (⟨e, x⟩ : D.Value d) = ⟨e', x'⟩) :
    (⟨k, D.act (simplexOf (𝟙 ⦋n⦌)) e k d t x⟩ : D.Value d) =
      ⟨k', D.act (simplexOf (𝟙 ⦋n⦌)) e' k' d t' x'⟩ := by
  subst he hk
  obtain rfl := eq_of_heq ht
  obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 hx).2
  rfl

/-- The action along a chain in the simplex is that along the simplex. -/
theorem act_eq_act_top {m : ℕ} (σ : ComposableArrows (Simplex.{v} n) m) (i j : Level.{v} m)
    (d : SimplexCategoryᵒᵖ) (t : (Chains i j).obj d) :
    D.act σ i j d t = D.act (simplexOf (𝟙 ⦋n⦌)) (levelMap (orderHomOf σ) i)
      (levelMap (orderHomOf σ) j) d (Chains.push (levelMap (orderHomOf σ)) t) := by
  obtain ⟨g, rfl⟩ : ∃ g, σ = simplexOf g := ⟨_, (simplexOf_orderHomOf σ).symm⟩
  exact (D.act_comap g (simplexOf (𝟙 ⦋n⦌)) i j d t).symm

/-- The identity map gives a simplex in the whole nerve. -/
theorem mem_top {m : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) :
    simplexOf g ∈ (⊤ : (nerve (Simplex.{v} n)).Subcomplex).obj (op ⦋m⦌) :=
  Set.mem_univ _

namespace Extension

/-- The map of simplices that skips `c` towards `e`. -/
def skip {e c : Fin (n + 1)} (h : e ≠ c) : ⦋n⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk (skipTo e {c} (Finset.notMem_singleton.2 h))

/-- Skipping fixes the end. -/
theorem skip_self {e c : Fin (n + 1)} (h : e ≠ c) : (skip h).toOrderHom e = e :=
  skipTo_of_notMem e {c} (Finset.notMem_singleton.2 h) (Finset.notMem_singleton.2 h)

/-- Skipping `c` lands in the faces that omit `c`. -/
theorem skip_mem {S : Set (Fin (n + 1))} {e c : Fin (n + 1)} (hc : c ∈ S) (h : e ≠ c) :
    simplexOf.{v} (skip h) ∈ (faces S).obj (op ⦋n⦌) :=
  ⟨c, hc, fun i => skipTo_ne e {c} (Finset.notMem_singleton.2 h) (Finset.mem_singleton_self c) i⟩

/-- Skipping keeps a chain that avoids the skipped vertex. -/
theorem push_skip {e c : Fin (n + 1)} (h : e ≠ c) {d : SimplexCategoryᵒᵖ}
    (s : (Chains (apex.{v} n) (aboveApex n ⟨e⟩)).obj d)
    (hs : s ∈ (Chains.avoid (aboveApex n ⟨c⟩) _ _).obj d) :
    Arg.push (skip h) ⟨⟨e⟩, s⟩ = ⟨⟨e⟩, s⟩ :=
  Arg.push_eq_self _ (ULift.ext _ _ (skip_self h)) fun i _ ha =>
    skipTo_of_notMem e {c} (Finset.notMem_singleton.2 h) (Finset.notMem_singleton.2 fun hac => hs i (hac ▸ ha))

/-- A chain that avoids a vertex does not end there. -/
theorem ne_of_avoid {e c : Fin (n + 1)} {d : SimplexCategoryᵒᵖ}
    {s : (Chains (apex.{v} n) (aboveApex n ⟨e⟩)).obj d}
    (hs : s ∈ (Chains.avoid (aboveApex n ⟨c⟩) _ _).obj d) : e ≠ c :=
  fun h => hs 0 (h ▸ (s.obj 0).right)

/-- Chains to a vertex before the last avoid the last. -/
theorem mem_avoid_last {e : Fin (n + 1)} (he : e < Fin.last n) {d : SimplexCategoryᵒᵖ}
    (s : (Chains (apex.{v} n) (aboveApex n ⟨e⟩)).obj d) :
    s ∈ (Chains.avoid (aboveApex n ⟨Fin.last n⟩) _ _).obj d :=
  fun i hi => not_lt_of_ge ((s.obj i).le_right _ hi) (Fin.succ_lt_succ_iff.2 he)

variable {S : Set (Fin (n + 1))} {B : SSet.{v}} (h : D.cones (faces S) B)
variable {d : SimplexCategoryᵒᵖ}

/-- The value of a cone on faces, at a chain that avoids `c`. -/
noncomputable def face {e c : Fin (n + 1)} (hc : c ∈ S) (b : B.obj d)
    (s : (Chains (apex.{v} n) (aboveApex n ⟨e⟩)).obj d) (hec : e ≠ c) : D.Value d :=
  value h (skip hec) (skip_mem.{v} hc hec) b ⟨⟨e⟩, s⟩

/-- The value at a chain does not depend on the avoided vertex. -/
theorem face_congr {e c c' : Fin (n + 1)} (hc : c ∈ S) (hc' : c' ∈ S) (b : B.obj d)
    (s : (Chains (apex.{v} n) (aboveApex n ⟨e⟩)).obj d)
    (hs : s ∈ (Chains.avoid (aboveApex n ⟨c⟩) _ _).obj d)
    (hs' : s ∈ (Chains.avoid (aboveApex n ⟨c'⟩) _ _).obj d) :
    face h hc b s (ne_of_avoid hs) = face h hc' b s (ne_of_avoid hs') := by
  have he := ne_of_avoid hs
  have he' := ne_of_avoid hs'
  have hS : e ∉ ({c, c'} : Finset (Fin (n + 1))) := by simp [he, he']
  let r : ⦋n⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk (skipTo e {c, c'} hS)
  have hr : ∀ (a) (ha : e ≠ a), a = c ∨ a = c' → r ≫ skip ha = r := fun a ha hac => by
    ext i : 3
    exact skipTo_of_notMem e {a} (Finset.notMem_singleton.2 ha) (Finset.notMem_singleton.2 (skipTo_ne e _ hS (by
      simpa [eq_comm] using hac) i))
  have hp : Arg.push r (⟨⟨e⟩, s⟩ : Arg.{v} n d) = ⟨⟨e⟩, s⟩ :=
    Arg.push_eq_self _ (ULift.ext _ _ (skipTo_of_notMem e _ hS hS)) fun i a ha =>
      skipTo_of_notMem e _ hS (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun hac => hs i (hac ▸ ha), fun hac => hs' i (hac ▸ ha)⟩)
  have hrS : simplexOf.{v} r ∈ (faces S).obj (op ⦋n⦌) :=
    ⟨c, hc, fun i => skipTo_ne e _ hS (by simp) i⟩
  exact (value_eq_of_push_eq h (skip_mem.{v} hc he) hrS (hr c he (Or.inl rfl)) b _ hp).trans
    (value_eq_of_push_eq h (skip_mem.{v} hc' he') hrS (hr c' he' (Or.inr rfl)) b _ hp).symm

/-- The value at a chain that avoids a vertex in `S`. -/
noncomputable def known {e : Fin (n + 1)} (b : B.obj d)
    (s : (Chains (apex.{v} n) (aboveApex n ⟨e⟩)).obj d)
    (hs : ∃ c ∈ S, s ∈ (Chains.avoid (aboveApex n ⟨c⟩) _ _).obj d) :
    (D.obj (vertex e)).obj d :=
  cast (congrArg (fun q : Level.{v} n => ((D.obj (vertex (q.down))).obj d : Type v))
    (ULift.ext (face h hs.choose_spec.1 b s (ne_of_avoid hs.choose_spec.2)).1 ⟨e⟩
      (skip_self _))) (face h hs.choose_spec.1 b s (ne_of_avoid hs.choose_spec.2)).2

/-- The value at a chain is the value of any face containing it. -/
theorem known_eq {e c : Fin (n + 1)} (b : B.obj d)
    (s : (Chains (apex.{v} n) (aboveApex n ⟨e⟩)).obj d)
    (hs : ∃ c ∈ S, s ∈ (Chains.avoid (aboveApex n ⟨c⟩) _ _).obj d) (hc : c ∈ S)
    (hs' : s ∈ (Chains.avoid (aboveApex n ⟨c⟩) _ _).obj d) :
    (⟨⟨e⟩, known h b s hs⟩ : D.Value d) = face h hc b s (ne_of_avoid hs') := by
  rw [← face_congr h hs.choose_spec.1 hc b s hs.choose_spec.2 hs']
  exact Sigma.ext (ULift.ext _ _ (skip_self _)).symm (cast_heq _ _)

/-- The values on the faces commute with the simplicial operators. -/
theorem known_map {e : Fin (n + 1)} {d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (b : B.obj d)
    (s : (Chains (apex.{v} n) (aboveApex n ⟨e⟩)).obj d)
    (hs : ∃ c ∈ S, s ∈ (Chains.avoid (aboveApex n ⟨c⟩) _ _).obj d)
    (hs' : ∃ c ∈ S, (Chains _ _).map θ s ∈ (Chains.avoid (aboveApex n ⟨c⟩) _ _).obj d') :
    known h (B.map θ b) ((Chains _ _).map θ s) hs' = (D.obj (vertex e)).map θ (known h b s hs) := by
  obtain ⟨c, hc, hsc⟩ := hs
  have hsc' := (Chains.avoid _ _ _).map θ hsc
  have h₁ := known_eq h (B.map θ b) _ hs' hc hsc'
  have h₂ := known_eq h b s ⟨c, hc, hsc⟩ hc hsc
  generalize known h (B.map θ b) ((Chains _ _).map θ s) hs' = y at h₁ ⊢
  generalize known h b s ⟨c, hc, hsc⟩ = z at h₂ ⊢
  have h₃ := congrArg (fun V : D.Value d => (⟨V.1, (D.obj (vertex (V.1.down))).map θ V.2⟩ : D.Value d')) h₂
  have h₄ : face h hc (B.map θ b) ((Chains _ _).map θ s) (ne_of_avoid hsc') =
      (fun V : D.Value d => (⟨V.1, (D.obj (vertex (V.1.down))).map θ V.2⟩ : D.Value d'))
        (face h hc b s (ne_of_avoid hsc)) :=
    Sigma.ext rfl (heq_of_eq (val_map h ⟨_, skip_mem.{v} hc _⟩ ⟨e⟩ θ b s))
  exact eq_of_heq (Sigma.mk.inj_iff.1 (h₁.trans (h₄.trans h₃.symm))).2

/-- The values on the faces respect composition. -/
theorem known_comp {e k : Fin (n + 1)} (b : B.obj d)
    (s : (Chains (apex.{v} n) (aboveApex n ⟨e⟩)).obj d) (t : (Chains (⟨e⟩ : Level.{v} n) ⟨k⟩).obj d)
    {c : Fin (n + 1)} (hc : c ∈ S)
    (hst : Chains.comp s (Chains.push (aboveApex n) t) ∈
      (Chains.avoid (aboveApex n ⟨c⟩) _ _).obj d) :
    known h b (Chains.comp s (Chains.push (aboveApex n) t)) ⟨c, hc, hst⟩ =
      D.act (simplexOf (𝟙 ⦋n⦌)) ⟨e⟩ ⟨k⟩ d t
        (known h b s ⟨c, hc, Chains.mem_avoid_of_comp_left hst⟩) := by
  have hs := Chains.mem_avoid_of_comp_left hst
  have hk : k ≠ c := ne_of_avoid hst
  have hek : e ≤ k := (t.obj 0).left_le _ (t.obj 0).right
  -- skipping towards the end of the composite
  have hr : (skip hk).toOrderHom e = e :=
    skipTo_of_notMem k {c} (Finset.notMem_singleton.2 hk) (Finset.notMem_singleton.2 (ne_of_avoid hs))
  have hp : Arg.push (skip hk) (⟨⟨e⟩, s⟩ : Arg.{v} n d) = ⟨⟨e⟩, s⟩ :=
    Arg.push_eq_self _ (ULift.ext _ _ hr) fun i a ha =>
      skipTo_of_notMem k {c} (Finset.notMem_singleton.2 hk) (Finset.notMem_singleton.2 fun hac => hs i (hac ▸ ha))
  have hcomp : skip hk ≫ skip (ne_of_avoid hs) = skip hk := by
    ext i : 3
    exact skipTo_of_notMem e {c} (Finset.notMem_singleton.2 (ne_of_avoid hs)) (Finset.notMem_singleton.2
      (skipTo_ne k {c} (Finset.notMem_singleton.2 hk) (Finset.mem_singleton_self c) i))
  have he : value h (skip hk) (skip_mem.{v} hc hk) b ⟨⟨e⟩, s⟩ =
      ⟨⟨e⟩, known h b s ⟨c, hc, hs⟩⟩ :=
    (value_eq_of_push_eq h (skip_mem.{v} hc _) (skip_mem.{v} hc hk) hcomp b _ hp).symm.trans
      (known_eq h b s ⟨c, hc, hs⟩ hc hs).symm
  refine eq_of_heq (Sigma.mk.inj_iff.1 ((known_eq h b _ ⟨c, hc, hst⟩ hc hst).trans
    ((?_ : face h hc b (Chains.comp s (Chains.push (aboveApex n) t)) (ne_of_avoid hst) =
        ⟨levelMap (skip hk) ⟨k⟩, D.act (simplexOf (𝟙 ⦋n⦌)) (levelMap (skip hk) ⟨e⟩)
          (levelMap (skip hk) ⟨k⟩) d (Chains.push (levelMap (skip hk)) t)
            (h.1 n ⟨simplexOf (skip hk), skip_mem.{v} hc hk⟩ ⟨e⟩ d b s)⟩).trans
      (act_eq_of_sigma (ULift.ext _ _ hr) (ULift.ext _ _ (skip_self hk)) ?_ he)))).2
  · exact Sigma.ext rfl (heq_of_eq ((val_comp h ⟨_, skip_mem.{v} hc hk⟩ ⟨e⟩ ⟨k⟩ b s t).trans
      (DFunLike.congr_fun (D.act_comap (skip hk) (simplexOf (𝟙 ⦋n⦌)) ⟨e⟩ ⟨k⟩ d t).symm _)))
  refine Chains.heq_of_obj (ULift.ext _ _ hr) (ULift.ext _ _ (skip_self hk)) fun i => ?_
  change levelMap (skip hk) '' _ = _
  refine (Set.image_congr fun x hx => ?_).trans (Set.image_id _)
  refine ULift.ext _ _ (skipTo_of_notMem k {c} (Finset.notMem_singleton.2 hk) (Finset.notMem_singleton.2 fun hxc => ?_))
  exact hst i (Or.inr ⟨x, hx, congrArg (aboveApex n) (ULift.ext _ _ hxc)⟩)

/-- The values on the faces agree with a cone on the whole simplex with parameters in `K`. -/
theorem known_eq_of_restrict {K : B.Subcomplex} {a : D.cones ⊤ K}
    (hha : cones.restrict D le_rfl K.ι h = cones.restrict D le_top (𝟙 _) a)
    {e c : Fin (n + 1)} {d} (x : B.obj d) (hx : x ∈ K.obj d)
    (s : (Chains (apex.{v} n) (aboveApex n ⟨e⟩)).obj d) (hc : c ∈ S)
    (hs : s ∈ (Chains.avoid (aboveApex n ⟨c⟩) _ _).obj d) :
    known h x s ⟨c, hc, hs⟩ = a.1 n ⟨simplexOf (𝟙 _), mem_top _⟩ ⟨e⟩ d ⟨x, hx⟩ s := by
  refine eq_of_heq (Sigma.mk.inj_iff.1 ((known_eq h x s _ hc hs).trans ?_)).2
  refine Eq.trans ?_ (congrArg (value a (𝟙 _) (mem_top _) ⟨x, hx⟩) (push_skip (ne_of_avoid hs) s hs))
  refine Eq.trans ?_ (value_push a _ _ (mem_top _) _ _).symm
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact congrArg (fun z : D.cones (faces S) (K : SSet.{v}) =>
    z.1 n ⟨_, skip_mem.{v} hc _⟩ ⟨e⟩ d ⟨x, hx⟩ s) hha

/-- The values on the faces have the image given by a cone on the whole simplex. -/
theorem app_known_eq_of_map {f : Hom D D'} {b : D'.cones ⊤ B}
    (hhb : cones.map f h = cones.restrict D' le_top (𝟙 _) b)
    {e c : Fin (n + 1)} {d} (x : B.obj d)
    (s : (Chains (apex.{v} n) (aboveApex n ⟨e⟩)).obj d) (hc : c ∈ S)
    (hs : s ∈ (Chains.avoid (aboveApex n ⟨c⟩) _ _).obj d) :
    (f.app (vertex e)).app d (known h x s ⟨c, hc, hs⟩) =
      b.1 n ⟨simplexOf (𝟙 _), mem_top _⟩ ⟨e⟩ d x s := by
  refine eq_of_heq (Sigma.mk.inj_iff.1 ((congrArg (fun V : D.Value d =>
    (⟨V.1, (f.app _).app d V.2⟩ : D'.Value d)) (known_eq h x s _ hc hs)).trans ?_)).2
  refine Eq.trans ?_ (congrArg (value b (𝟙 _) (mem_top _) x) (push_skip (ne_of_avoid hs) s hs))
  refine Eq.trans ?_ (value_push b _ _ (mem_top _) _ _).symm
  refine Sigma.ext rfl (heq_of_eq ?_)
  exact congrArg (fun z : D'.cones (faces S) B => z.1 n ⟨_, skip_mem.{v} hc _⟩ ⟨e⟩ d x s) hhb

variable (hS : Fin.last n ∈ S)
include hS

/-- The value at a chain to the last vertex through a vertex before it. -/
noncomputable def through {e : Fin (n + 1)} (he : e < Fin.last n) (b : B.obj d)
    (s : (Chains (apex.{v} n) (aboveApex n ⟨Fin.last n⟩)).obj d) :
    (D.obj (vertex (Fin.last n))).obj d :=
  D.act (simplexOf (𝟙 ⦋n⦌)) ⟨e⟩ ⟨Fin.last n⟩ d
    (Chains.push (belowApex n) (Chains.cutRight (aboveApex n ⟨e⟩)
      ((aboveApex n).monotone
        (show (⟨e⟩ : Level.{v} n) ≤ ⟨Fin.last n⟩ from Fin.le_last e)) s))
    (known h b (Chains.cutLeft (aboveApex n ⟨e⟩) (apex_le _) s)
      ⟨_, hS, mem_avoid_last he _⟩)

/-- The value at a composite with the last vertex as end. -/
theorem through_comp {e : Fin (n + 1)} (he : e < Fin.last n) (b : B.obj d)
    (s : (Chains (apex.{v} n) (aboveApex n ⟨e⟩)).obj d)
    (t : (Chains (⟨e⟩ : Level.{v} n) ⟨Fin.last n⟩).obj d) :
    through h hS he b (Chains.comp s (Chains.push (aboveApex n) t)) =
      D.act (simplexOf (𝟙 ⦋n⦌)) ⟨e⟩ ⟨Fin.last n⟩ d t
        (known h b s ⟨_, hS, mem_avoid_last he _⟩) := by
  unfold through
  simp only [Chains.cutLeft_comp, Chains.cutRight_comp]
  refine congrArg (fun w => D.act (simplexOf (𝟙 ⦋n⦌)) ⟨e⟩ ⟨Fin.last n⟩ d w _) ?_
  refine Chains.ext fun l => ?_
  change belowApex n '' (aboveApex n '' _) = _
  rw [← Set.image_comp]
  exact (Set.image_congr fun _ _ => rfl).trans (Set.image_id _)

/-- The value at a chain that also avoids a vertex in `S`. -/
theorem through_eq_known {e c : Fin (n + 1)} (he : e < Fin.last n) (hc : c ∈ S) (b : B.obj d)
    (s : (Chains (apex.{v} n) (aboveApex n ⟨Fin.last n⟩)).obj d)
    (hse : s ∈ (Chains.through (aboveApex n ⟨e⟩) _ _).obj d)
    (hsc : s ∈ (Chains.avoid (aboveApex n ⟨c⟩) _ _).obj d) :
    through h hS he b s = known h b s ⟨c, hc, hsc⟩ := by
  obtain ⟨s₁, t, rfl⟩ :=
    exists_eq_comp (show (⟨e⟩ : Level.{v} n) ≤ ⟨Fin.last n⟩ from Fin.le_last e) s hse
  rw [through_comp, known_comp h b s₁ t hc hsc]

/-- The value at a chain does not depend on the vertex where it is cut. -/
theorem through_congr {e e' : Fin (n + 1)} (he : e < Fin.last n) (he' : e' < Fin.last n)
    (hee' : e ≤ e') (b : B.obj d)
    (s : (Chains (apex.{v} n) (aboveApex n ⟨Fin.last n⟩)).obj d)
    (hse : s ∈ (Chains.through (aboveApex n ⟨e⟩) _ _).obj d)
    (hse' : s ∈ (Chains.through (aboveApex n ⟨e'⟩) _ _).obj d) :
    through h hS he b s = through h hS he' b s := by
  obtain ⟨s₁, t, rfl⟩ :=
    exists_eq_comp (show (⟨e'⟩ : Level.{v} n) ≤ ⟨Fin.last n⟩ from Fin.le_last e') s hse'
  have hs₁ : s₁ ∈ (Chains.through (aboveApex n ⟨e⟩) _ _).obj d := fun i => by
    rcases hse i with hi | hi
    · exact hi
    · have hle := ((Chains.push (aboveApex n) t).obj i).left_le _ hi
      rw [le_antisymm ((aboveApex n).monotone (show (⟨e⟩ : Level.{v} n) ≤ ⟨e'⟩ from hee')) hle]
      exact (s₁.obj i).right
  obtain ⟨s₀, u, rfl⟩ :=
    exists_eq_comp (show (⟨e⟩ : Level.{v} n) ≤ ⟨e'⟩ from hee') s₁ hs₁
  have hassoc : Chains.comp (Chains.comp s₀ (Chains.push (aboveApex n) u))
      (Chains.push (aboveApex n) t) =
        Chains.comp s₀ (Chains.push (aboveApex n) (Chains.comp u t)) := by
    refine Chains.ext fun i => ?_
    simp only [Chains.comp_obj, Chains.push_obj, Set.image_union, Set.union_assoc]
  conv_lhs => rw [hassoc]
  rw [through_comp, through_comp, D.act_comp, known_comp h b s₀ u hS (mem_avoid_last he' _)]
  rfl

/-- The values at the last vertex: a map on the cube with the prescribed values. -/
theorem exists_lastValues (f : Hom D D') (K : B.Subcomplex) (a : D.cones ⊤ K)
    (b : D'.cones ⊤ B)
    (hha : cones.restrict D le_rfl K.ι h = cones.restrict D le_top (𝟙 _) a)
    (hhb : cones.map f h = cones.restrict D' le_top (𝟙 _) b)
    (hab : cones.map f a = cones.restrict D' le_rfl K.ι b)
    (hlift : HasLiftingProperty (K.unionProd (knownPart S)).ι
      (Functor.whiskerRight (f.app (vertex (Fin.last n))) (forget AddCommGrpCat.{v}))) :
    ∃ φ : ∀ d, B.obj d → (Chains (apex.{v} n) (aboveApex n ⟨Fin.last n⟩)).obj d →
        (D.obj (vertex (Fin.last n))).obj d,
      (∀ {d d'} (θ : d ⟶ d') (x : B.obj d) s,
        φ d' (B.map θ x) ((Chains _ _).map θ s) = (D.obj _).map θ (φ d x s)) ∧
      (∀ {c} {d} (x : B.obj d) s (hc : c ∈ S)
        (hs : s ∈ (Chains.avoid (aboveApex n ⟨c⟩) _ _).obj d),
          φ d x s = known h x s ⟨c, hc, hs⟩) ∧
      (∀ {e} (he : e < Fin.last n) {d} (x : B.obj d)
        (s : (Chains (apex.{v} n) (aboveApex n ⟨e⟩)).obj d)
        (t : (Chains (⟨e⟩ : Level.{v} n) ⟨Fin.last n⟩).obj d),
          φ d x (Chains.comp s (Chains.push (aboveApex n) t)) =
            D.act (simplexOf (𝟙 ⦋n⦌)) ⟨e⟩ ⟨Fin.last n⟩ d t
              (known h x s ⟨_, hS, mem_avoid_last he _⟩)) ∧
      (∀ {d} (x : B.obj d) (hx : x ∈ K.obj d) s,
        φ d x s = a.1 n ⟨simplexOf (𝟙 _), mem_top _⟩ ⟨Fin.last n⟩ d ⟨x, hx⟩ s) ∧
      ∀ {d} (x : B.obj d) s, (f.app _).app d (φ d x s) =
        b.1 n ⟨simplexOf (𝟙 _), mem_top _⟩ ⟨Fin.last n⟩ d x s := by
  classical
  -- the prescribed values on the cube
  let W := Chains (apex.{v} n) (aboveApex n ⟨Fin.last n⟩)
  let pre (d : SimplexCategoryᵒᵖ) (z : (K.unionProd (knownPart S)).obj d) :
      (D.obj (vertex (Fin.last n))).obj d :=
    if hx : z.1.1 ∈ K.obj d then a.1 n ⟨simplexOf (𝟙 _), mem_top _⟩ ⟨Fin.last n⟩ d ⟨z.1.1, hx⟩ z.1.2
    else if hc : ∃ c ∈ S, z.1.2 ∈ (Chains.avoid (aboveApex n ⟨c⟩) _ _).obj d then
      known h z.1.1 z.1.2 hc
    else if he : ∃ e, e < Fin.last n ∧ z.1.2 ∈ (Chains.through (aboveApex n ⟨e⟩) _ _).obj d then
      through h hS he.choose_spec.1 z.1.1 z.1.2
    else 0
  have hsplit : ∀ {e : Fin (n + 1)} {d} (s : W.obj d),
      s ∈ (Chains.through (aboveApex n ⟨e⟩) _ _).obj d →
      ∃ (s₁ : (Chains (apex n) (aboveApex n ⟨e⟩)).obj d)
        (t : (Chains (⟨e⟩ : Level.{v} n) ⟨Fin.last n⟩).obj d),
        s = Chains.comp s₁ (Chains.push (aboveApex n) t) := fun {e d} s hs =>
    exists_eq_comp (show (⟨e⟩ : Level.{v} n) ≤ ⟨Fin.last n⟩ from Fin.le_last e) s hs
  have hpreK : ∀ {d} (z : (K.unionProd (knownPart S)).obj d) (hx : z.1.1 ∈ K.obj d),
      pre d z = a.1 n ⟨simplexOf (𝟙 _), mem_top _⟩ ⟨Fin.last n⟩ d ⟨z.1.1, hx⟩ z.1.2 :=
    fun z hx => dif_pos hx
  have hpreC : ∀ {d} (z : (K.unionProd (knownPart S)).obj d) {c} (hc : c ∈ S)
      (hs : z.1.2 ∈ (Chains.avoid (aboveApex n ⟨c⟩) _ _).obj d),
      pre d z = known h z.1.1 z.1.2 ⟨c, hc, hs⟩ := by
    intro d z c hc hs
    by_cases hx : z.1.1 ∈ K.obj d
    · exact (hpreK z hx).trans (known_eq_of_restrict h hha _ hx _ hc hs).symm
    · exact (dif_neg hx).trans (dif_pos ⟨c, hc, hs⟩)
  have hpreE : ∀ {d} (z : (K.unionProd (knownPart S)).obj d) {e} (he : e < Fin.last n)
      (hs : z.1.2 ∈ (Chains.through (aboveApex n ⟨e⟩) _ _).obj d),
      pre d z = through h hS he z.1.1 z.1.2 := by
    intro d z e he hs
    by_cases hx : z.1.1 ∈ K.obj d
    · obtain ⟨s₁, t, hst⟩ := hsplit _ hs
      rw [hpreK z hx, hst, through_comp, known_eq_of_restrict h hha _ hx s₁ hS (mem_avoid_last he _)]
      exact cones.val_comp a _ ⟨e⟩ ⟨Fin.last n⟩ _ s₁ t
    by_cases hc : ∃ c ∈ S, z.1.2 ∈ (Chains.avoid (aboveApex n ⟨c⟩) _ _).obj d
    · obtain ⟨c, hc, hsc⟩ := hc
      exact (hpreC z hc hsc).trans (through_eq_known h hS he hc _ _ hs hsc).symm
    have hE : ∃ e, e < Fin.last n ∧ z.1.2 ∈ (Chains.through (aboveApex n ⟨e⟩) _ _).obj d :=
      ⟨e, he, hs⟩
    refine ((dif_neg hx).trans ((dif_neg hc).trans (dif_pos hE))).trans ?_
    rcases le_total hE.choose e with hle | hle
    · exact through_congr h hS _ he hle _ _ hE.choose_spec.2 hs
    · exact (through_congr h hS he _ hle _ _ hs hE.choose_spec.2).symm
  let g : ((K.unionProd (knownPart S)) : SSet.{v}) ⟶
      D.obj (vertex (Fin.last n)) ⋙ forget AddCommGrpCat.{v} :=
    { app := fun d => ↾(pre d)
      naturality := fun d d' θ => by
        ext ⟨⟨x, s⟩, hz⟩
        change pre d' ((K.unionProd (knownPart S) : SSet.{v}).map θ ⟨(x, s), hz⟩) =
          (D.obj _).map θ (pre d ⟨(x, s), hz⟩)
        rcases (SSet.Subcomplex.mem_unionProd_iff _ _ (x, s)).1 hz with (⟨c, hc, hs⟩ | h') | hx
        · rw [hpreC _ hc hs, hpreC ((K.unionProd (knownPart S) : SSet.{v}).map θ ⟨(x, s), hz⟩) hc ((Chains.avoid _ _ _).map θ hs)]
          exact known_map h θ x s ⟨c, hc, hs⟩ _
        · obtain ⟨e, he, hs⟩ := h'
          rw [hpreE _ he hs, hpreE ((K.unionProd (knownPart S) : SSet.{v}).map θ ⟨(x, s), hz⟩) he ((Chains.through _ _ _).map θ hs)]
          obtain ⟨s₁, t, hst⟩ := hsplit s hs
          subst hst
          have hmap : (Chains _ _).map θ (Chains.comp s₁ (Chains.push (aboveApex n) t)) =
              Chains.comp ((Chains _ _).map θ s₁)
                (Chains.push (aboveApex n) ((Chains _ _).map θ t)) := rfl
          change through h hS he (B.map θ x)
              ((Chains _ _).map θ (Chains.comp s₁ (Chains.push (aboveApex n) t))) =
            (D.obj _).map θ (through h hS he x (Chains.comp s₁ (Chains.push (aboveApex n) t)))
          rw [hmap, through_comp, through_comp, known_map h θ x s₁ ⟨_, hS, mem_avoid_last he _⟩]
          exact D.act_map _ _ _ θ _ _
        · rw [hpreK _ hx, hpreK ((K.unionProd (knownPart S) : SSet.{v}).map θ ⟨(x, s), hz⟩) (K.map θ hx)]
          exact cones.val_map a ⟨simplexOf (𝟙 _), mem_top _⟩ ⟨Fin.last n⟩ θ (⟨x, hx⟩ : (K : SSet.{v}).obj d) s }
  let τ : B ⊗ W ⟶ D'.obj (vertex (Fin.last n)) ⋙ forget AddCommGrpCat.{v} :=
    { app := fun d => ↾fun z => b.1 n ⟨simplexOf (𝟙 _), mem_top _⟩ ⟨Fin.last n⟩ d z.1 z.2
      naturality := fun d d' θ => by
        ext z
        exact cones.val_map b ⟨simplexOf (𝟙 _), mem_top _⟩ ⟨Fin.last n⟩ θ z.1 z.2 }
  have sq : CommSq g (K.unionProd (knownPart S)).ι
      (Functor.whiskerRight (f.app (vertex (Fin.last n))) (forget AddCommGrpCat.{v})) τ := ⟨by
    ext d ⟨⟨x, s⟩, hz⟩
    change (f.app _).app d (pre d ⟨(x, s), hz⟩) =
      b.1 n ⟨simplexOf (𝟙 _), mem_top _⟩ ⟨Fin.last n⟩ d x s
    rcases (SSet.Subcomplex.mem_unionProd_iff _ _ (x, s)).1 hz with (⟨c, hc, hs⟩ | h') | hx
    · rw [hpreC _ hc hs, app_known_eq_of_map h hhb x s hc hs]
    · obtain ⟨e, he, hs⟩ := h'
      rw [hpreE _ he hs]
      obtain ⟨s₁, t, hst⟩ := hsplit s hs
      subst hst
      rw [through_comp]
      refine (f.act_app _ ⟨e⟩ ⟨Fin.last n⟩ d t _).trans ?_
      rw [app_known_eq_of_map h hhb x s₁ hS (mem_avoid_last he _)]
      exact (cones.val_comp b ⟨simplexOf (𝟙 _), mem_top _⟩ ⟨e⟩ ⟨Fin.last n⟩ _ s₁ t).symm
    · rw [hpreK _ hx]
      exact congrArg (fun z : D'.cones ⊤ (K : SSet.{v}) =>
        z.1 n ⟨simplexOf (𝟙 _), mem_top _⟩ ⟨Fin.last n⟩ d ⟨x, hx⟩ s) hab⟩
  have hφ : ∀ {d} (z : (K.unionProd (knownPart S)).obj d), sq.lift.app d z.1 = pre d z :=
    fun z => ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left _) z
  refine ⟨fun d x s => sq.lift.app d ((x, s) : (B ⊗ W : SSet.{v}).obj d), fun θ x s => ?_,
    fun x s hc hs => ?_, fun {e} he {d} x s t => ?_, fun x hx s => ?_, fun x s => ?_⟩
  · exact NatTrans.naturality_apply sq.lift θ ((x, s) : (B ⊗ W : SSet.{v}).obj _)
  · exact (hφ ⟨((x, s) : (B ⊗ W : SSet.{v}).obj _), (SSet.Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl (Or.inl ⟨_, hc, hs⟩))⟩).trans (hpreC ⟨((x, s) : (B ⊗ W : SSet.{v}).obj _), _⟩ hc hs)
  · have hmem : Chains.comp s (Chains.push (aboveApex n) t) ∈
        (Chains.through (aboveApex n ⟨e⟩) _ _).obj d := Chains.comp_mem_through _ _
    exact (hφ ⟨((x, _) : (B ⊗ W : SSet.{v}).obj d), (SSet.Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl (Or.inr ⟨e, he, hmem⟩))⟩).trans
      ((hpreE ⟨((x, _) : (B ⊗ W : SSet.{v}).obj d), _⟩ he hmem).trans
        (through_comp h hS he x s t))
  · exact (hφ ⟨((x, s) : (B ⊗ W : SSet.{v}).obj _), (SSet.Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inr hx)⟩).trans (hpreK ⟨((x, s) : (B ⊗ W : SSet.{v}).obj _), _⟩ hx)
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right _)
      ((x, s) : (B ⊗ W : SSet.{v}).obj _)

/-- The values of the extended cone at all vertices of the simplex. -/
theorem exists_values (f : Hom D D') (K : B.Subcomplex) (a : D.cones ⊤ K)
    (b : D'.cones ⊤ B)
    (hha : cones.restrict D le_rfl K.ι h = cones.restrict D le_top (𝟙 _) a)
    (hhb : cones.map f h = cones.restrict D' le_top (𝟙 _) b)
    (hab : cones.map f a = cones.restrict D' le_rfl K.ι b)
    (hlift : HasLiftingProperty (K.unionProd (knownPart S)).ι
      (Functor.whiskerRight (f.app (vertex (Fin.last n))) (forget AddCommGrpCat.{v}))) :
    ∃ Φ : ∀ e d, B.obj d → (Chains (apex.{v} n) (aboveApex n ⟨e⟩)).obj d →
        (D.obj (vertex e)).obj d,
      (∀ e {d d'} (θ : d ⟶ d') (x : B.obj d) s,
        Φ e d' (B.map θ x) ((Chains _ _).map θ s) = (D.obj (vertex e)).map θ (Φ e d x s)) ∧
      (∀ e k {d} (x : B.obj d) (s : (Chains (apex.{v} n) (aboveApex n ⟨e⟩)).obj d)
        (t : (Chains (⟨e⟩ : Level.{v} n) ⟨k⟩).obj d),
        Φ k d x (Chains.comp s (Chains.push (aboveApex n) t)) =
          D.act (simplexOf (𝟙 ⦋n⦌)) ⟨e⟩ ⟨k⟩ d t (Φ e d x s)) ∧
      (∀ {e c} {d} (x : B.obj d) s (hc : c ∈ S)
        (hs : s ∈ (Chains.avoid (aboveApex n ⟨c⟩) (apex n) (aboveApex n ⟨e⟩)).obj d),
          Φ e d x s = known h x s ⟨c, hc, hs⟩) ∧
      (∀ e {d} (x : B.obj d) (hx : x ∈ K.obj d) s,
        Φ e d x s = a.1 n ⟨simplexOf (𝟙 _), mem_top _⟩ ⟨e⟩ d ⟨x, hx⟩ s) ∧
      ∀ e {d} (x : B.obj d) s, (f.app _).app d (Φ e d x s) =
        b.1 n ⟨simplexOf (𝟙 _), mem_top _⟩ ⟨e⟩ d x s := by
  classical
  obtain ⟨φ, hφmap, hφC, hφE, hφK, hφb⟩ := exists_lastValues h hS f K a b hha hhb hab hlift
  -- the values at all vertices
  have hlast : ∀ (e : Fin (n + 1)), ¬ e < Fin.last n → e = Fin.last n := fun e he =>
    le_antisymm (Fin.le_last e) (not_lt.1 he)
  let Φlast : ∀ (e : Fin (n + 1)), e = Fin.last n → ∀ (d : SimplexCategoryᵒᵖ), B.obj d →
      (Chains (apex.{v} n) (aboveApex n ⟨e⟩)).obj d → (D.obj (vertex e)).obj d :=
    fun e he => by
      subst he
      exact φ
  let Φ : ∀ (e : Fin (n + 1)) (d : SimplexCategoryᵒᵖ), B.obj d →
      (Chains (apex.{v} n) (aboveApex n ⟨e⟩)).obj d → (D.obj (vertex e)).obj d :=
    fun e d x s => if he : e < Fin.last n then known h x s ⟨_, hS, mem_avoid_last he _⟩
      else Φlast e (hlast e he) d x s
  have hΦlt : ∀ {e} (he : e < Fin.last n) {d} (x : B.obj d)
      (s : (Chains (apex.{v} n) (aboveApex n ⟨e⟩)).obj d),
      Φ e d x s = known h x s ⟨_, hS, mem_avoid_last he _⟩ := fun he _ _ _ => dif_pos he
  have hΦlast : ∀ {d} (x : B.obj d) (s : (Chains (apex.{v} n) (aboveApex n ⟨Fin.last n⟩)).obj d), Φ (Fin.last n) d x s = φ d x s :=
    fun x s => dif_neg (lt_irrefl (Fin.last n))
  have hΦavoid : ∀ {e c : Fin (n + 1)} {d} (x : B.obj d)
      (s : (Chains (apex.{v} n) (aboveApex n ⟨e⟩)).obj d) (hc : c ∈ S)
      (hs : s ∈ (Chains.avoid (aboveApex n ⟨c⟩) _ _).obj d),
      Φ e d x s = known h x s ⟨c, hc, hs⟩ := by
    intro e c d x s hc hs
    rcases (Fin.le_last e).lt_or_eq with he | rfl
    · exact hΦlt he x s
    · rw [hΦlast]
      exact hφC x s hc hs
  have hΦmap : ∀ e {d d'} (θ : d ⟶ d') (x : B.obj d)
      (s : (Chains (apex.{v} n) (aboveApex n ⟨e⟩)).obj d),
      Φ e d' (B.map θ x) ((Chains _ _).map θ s) = (D.obj (vertex e)).map θ (Φ e d x s) := by
    intro e d d' θ x s
    rcases (Fin.le_last e).lt_or_eq with he | rfl
    · rw [hΦlt he, hΦlt he]
      exact known_map h θ x s ⟨_, hS, mem_avoid_last he _⟩ _
    · rw [hΦlast, hΦlast]
      exact hφmap θ x s
  have hΦcomp : ∀ (e k : Fin (n + 1)) {d} (x : B.obj d)
      (s : (Chains (apex.{v} n) (aboveApex n ⟨e⟩)).obj d) (t : (Chains (⟨e⟩ : Level.{v} n) ⟨k⟩).obj d),
      Φ k d x (Chains.comp s (Chains.push (aboveApex n) t)) =
        D.act (simplexOf (𝟙 ⦋n⦌)) ⟨e⟩ ⟨k⟩ d t (Φ e d x s) := by
    intro e k d x s t
    rcases (Fin.le_last k).lt_or_eq with hk | rfl
    · have hst := mem_avoid_last hk (Chains.comp s (Chains.push (aboveApex n) t))
      rw [hΦavoid x _ hS hst, known_comp h x s t hS hst,
        hΦavoid x s hS (Chains.mem_avoid_of_comp_left hst)]
    rcases (Fin.le_last e).lt_or_eq with he | rfl
    · rw [hΦlast, hΦlt he]
      exact hφE he x s t
    · obtain rfl := Chains.eq_id t
      refine Eq.trans ?_ (DFunLike.congr_fun (D.act_id _ _ d) _).symm
      refine congrArg (Φ _ d x) (Chains.ext fun i => ?_)
      rw [Chains.comp_obj, Chains.push_obj, Chains.id_obj, Set.image_singleton]
      exact Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.2 (s.obj i).right)
  refine ⟨Φ, fun e => hΦmap e, hΦcomp, hΦavoid, fun e d x hx s => ?_, fun e d x s => ?_⟩
  · rcases (Fin.le_last e).lt_or_eq with he | rfl
    · exact (hΦlt he x s).trans (known_eq_of_restrict h hha x hx s hS (mem_avoid_last he _))
    · exact (hΦlast x s).trans (hφK x hx s)
  · rcases (Fin.le_last e).lt_or_eq with he | rfl
    · exact (congrArg (fun z => (f.app (vertex e)).app d z) (hΦlt he x s)).trans
        (app_known_eq_of_map h hhb x s hS (mem_avoid_last he _))
    · exact (congrArg (fun z => (f.app _).app d z) (hΦlast x s)).trans (hφb x s)

end Extension

open Extension

/-- A cone on the faces of a simplex extends if the cube relative to the prescribed part lifts
against the last component of the map of diagrams. -/
theorem cones.exists_extension_simplex {S : Set (Fin (n + 1))} (hS : Fin.last n ∈ S)
    (f : Hom D D') {B : SSet.{v}} (K : B.Subcomplex) (h : D.cones (faces S) B)
    (a : D.cones ⊤ K) (b : D'.cones ⊤ B)
    (hha : cones.restrict D le_rfl K.ι h = cones.restrict D le_top (𝟙 _) a)
    (hhb : cones.map f h = cones.restrict D' le_top (𝟙 _) b)
    (hab : cones.map f a = cones.restrict D' le_rfl K.ι b)
    (hlift : HasLiftingProperty (K.unionProd (knownPart S)).ι
      (Functor.whiskerRight (f.app (vertex (Fin.last n))) (forget AddCommGrpCat.{v}))) :
    ∃ H : D.cones ⊤ B, cones.restrict D le_top (𝟙 _) H = h ∧
      cones.restrict D le_rfl K.ι H = a ∧ cones.map f H = b := by
  classical
  obtain ⟨Φ, hΦmap, hΦcomp, hΦavoid, hΦK, hΦb⟩ := exists_values h hS f K a b hha hhb hab hlift
  let val : D.Family ⊤ B := fun m σ j d x s =>
    Φ ((orderHomOf σ.1).toOrderHom j.down) d x (Chains.push (coneMap (orderHomOf σ.1)) s)
  have hval : val ∈ D.cones ⊤ B := by
    refine ⟨fun m σ j d d' θ x s => hΦmap ((orderHomOf σ.1).toOrderHom j.down) θ x
      (Chains.push (coneMap (orderHomOf σ.1)) s), fun m l g σ j d x s => ?_,
      fun m σ i j d x s t => ?_⟩
    · exact congrArg (Φ _ d x) (eq_of_heq (Sigma.mk.inj_iff.1
        (Arg.push_push g (orderHomOf σ.1) (⟨j, s⟩ : Arg.{v} m d))).2)
    · refine Eq.trans ?_ (DFunLike.congr_fun (act_eq_act_top (D := D) σ.1 i j d t) (val m σ i d x s)).symm
      refine Eq.trans (congrArg (Φ _ d x) ?_) (hΦcomp _ _ x _ _)
      refine Chains.ext fun l => ?_
      simp only [Chains.push_obj, Chains.comp_obj, Set.image_union]
      refine congrArg (Set.union _) ?_
      rw [← Set.image_comp]
      refine Eq.trans ?_ (Set.image_image (aboveApex n) (levelMap (orderHomOf σ.1)) (t.obj l).I).symm
      rfl
  refine ⟨⟨val, hval⟩, ?_, ?_, ?_⟩
  · refine Subtype.ext (funext fun m => funext fun σ => funext fun j => funext fun d =>
      funext fun x => funext fun s => ?_)
    obtain ⟨σ, hσ⟩ := σ
    obtain ⟨g, rfl⟩ : ∃ g, σ = simplexOf g := ⟨_, (simplexOf_orderHomOf σ).symm⟩
    obtain ⟨c, hc, hg⟩ := hσ
    have hs : Chains.push (coneMap g) s ∈ (Chains.avoid (aboveApex n ⟨c⟩) _ _).obj d := by
      rintro i ⟨y, -, hy⟩
      rcases eq_apex_or_aboveApex y with rfl | ⟨y, rfl⟩
      · exact Fin.succ_ne_zero c (congrArg ULift.down hy).symm
      · exact hg y (Fin.succ_injective _ (congrArg ULift.down hy))
    refine (hΦavoid x _ hc hs).trans (eq_of_heq (Sigma.mk.inj_iff.1
      (((known_eq h x _ ⟨c, hc, hs⟩ hc hs).trans
        (value_push h g (skip (ne_of_avoid hs)) (skip_mem.{v} hc _) x (⟨j, s⟩ : Arg.{v} m d))).trans
      (?_ : _ = value h g ⟨c, hc, hg⟩ x (⟨j, s⟩ : Arg.{v} m d)))).2)
    have hgc : g ≫ skip (ne_of_avoid hs) = g := by
      ext i : 3
      exact skipTo_of_notMem _ {c} (Finset.notMem_singleton.2 (ne_of_avoid hs))
        (Finset.notMem_singleton.2 (hg i))
    simp only [hgc]
  · refine Subtype.ext (funext fun m => funext fun σ => funext fun j => funext fun d =>
      funext fun x => funext fun s => ?_)
    obtain ⟨σ, hσ⟩ := σ
    obtain ⟨g, rfl⟩ : ∃ g, σ = simplexOf g := ⟨_, (simplexOf_orderHomOf σ).symm⟩
    refine Eq.trans ?_ (cones.val_comap a g ⟨simplexOf (𝟙 _), mem_top _⟩ j x s)
    change Φ (g.toOrderHom j.down) d x.1 (Chains.push (coneMap g) s) =
      a.1 n (⟨simplexOf (𝟙 ⦋n⦌), mem_top _⟩ : (⊤ : (nerve (Simplex.{v} n)).Subcomplex).obj (op ⦋n⦌))
        (⟨g.toOrderHom j.down⟩ : Level.{v} n) d x (Chains.push (coneMap g) s)
    exact hΦK _ x.1 x.2 _
  · refine Subtype.ext (funext fun m => funext fun σ => funext fun j => funext fun d =>
      funext fun x => funext fun s => ?_)
    obtain ⟨σ, hσ⟩ := σ
    obtain ⟨g, rfl⟩ : ∃ g, σ = simplexOf g := ⟨_, (simplexOf_orderHomOf σ).symm⟩
    refine Eq.trans ?_ (cones.val_comap b g ⟨simplexOf (𝟙 _), mem_top _⟩ j x s)
    change (f.app (vertex (g.toOrderHom j.down))).app d (Φ (g.toOrderHom j.down) d x (Chains.push (coneMap g) s)) =
      b.1 n (⟨simplexOf (𝟙 ⦋n⦌), mem_top _⟩ : (⊤ : (nerve (Simplex.{v} n)).Subcomplex).obj (op ⦋n⦌))
        (⟨g.toOrderHom j.down⟩ : Level.{v} n) d x (Chains.push (coneMap g) s)
    exact hΦb _ x _

end AbDiagram

end CoherentNerve
