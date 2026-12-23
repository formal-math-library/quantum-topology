import Canon.AlgebraicTopology.SimplicialSpace.RezkTheta
import Canon.Lemmas.AlgebraicTopology.Theta.Covering
import Canon.Lemmas.HigherCat.CobarResolution
import Canon.Lemmas.HigherCat.Theta.Labelled

/-!
# The nerve of a shape

The maps from the products of simplices `(k, l₁, …, l_N)` to a shape `[m](θ₁, …, θ_m)` of `Θ_{N+1}`
are the simplices of `Δ[m]` with labels in the nerves of `θ₁, …, θ_m`.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace CategoryTheory.Theta

variable {N : ℕ}

/-- The nerve of a shape `T` of `Θ_N`: the maps from the products of simplices to `T`. -/
abbrev thetaNerve (T : Theta N) : (Fin N → SimplexCategory)ᵒᵖ ⥤ Type u :=
  (fromMultisimplex N).op ⋙ HigherCat.corepresented.{u} (op T)

/-- The map that a map of shapes gives on the nerves. -/
abbrev thetaNerve.map {S T : Theta N} (f : S ⟶ T) : thetaNerve.{u} S ⟶ thetaNerve T :=
  Functor.whiskerLeft (fromMultisimplex N).op (HigherCat.corepresented.map f.op)

section Edge

variable (T : Theta (N + 1))

/-- The edge number `i` of a shape. -/
def edge (i : Fin T.toWreath.base.unop.len) : Edge T :=
  ⟨step _ (i + 1), fun j => by
    obtain rfl | rfl := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j
    · exact ⟨0, (step_apply _ _ _).trans (if_neg (Nat.not_succ_le_zero _))⟩
    · exact ⟨Fin.last _, (step_apply _ _ _).trans (if_pos i.isLt)⟩⟩

variable {T}

theorem edge_apply_eq_one (i : Fin T.toWreath.base.unop.len)
    (x : Fin (T.toWreath.base.unop.len + 1)) : (edge T i).1.toOrderHom x = 1 ↔ (i : ℕ) < x := by
  change (if (i : ℕ) + 1 ≤ x then (1 : Fin 2) else 0) = 1 ↔ _
  split_ifs with h
  exacts [⟨fun _ => h, fun _ => rfl⟩, ⟨fun h' => absurd h' (by decide), fun h' => absurd h' h⟩]

theorem edge_apply_eq_zero (i : Fin T.toWreath.base.unop.len)
    (x : Fin (T.toWreath.base.unop.len + 1)) : (edge T i).1.toOrderHom x = 0 ↔ (x : ℕ) ≤ i := by
  change (if (i : ℕ) + 1 ≤ x then (1 : Fin 2) else 0) = 0 ↔ _
  split_ifs with h
  exacts [⟨fun h' => absurd h' (by decide), fun h' => absurd h' (not_le.2 h)⟩,
    ⟨fun _ => not_lt.1 h, fun _ => rfl⟩]

theorem edge_injective : Function.Injective (edge T) := by
  have key : ∀ i j : Fin T.toWreath.base.unop.len, edge T i = edge T j → (i : ℕ) ≤ j :=
    fun i j h => (edge_apply_eq_zero j i.castSucc).1 (h ▸ (edge_apply_eq_zero i _).2 le_rfl)
  exact fun i j h => Fin.ext (le_antisymm (key i j h) (key j i h.symm))

theorem exists_edge_eq (e : Edge T) : ∃ i, edge T i = e := by
  classical
  obtain ⟨x, hx⟩ := e.2 1
  obtain ⟨y, hy⟩ := e.2 0
  have h : ∃ k : ℕ, ∃ h : k < T.toWreath.base.unop.len + 1, e.1.toOrderHom ⟨k, h⟩ = 1 :=
    ⟨x, x.isLt, hx⟩
  obtain ⟨hk, hk'⟩ := Nat.find_spec h
  have h0 : (y : ℕ) < Nat.find h := not_le.1 fun h0 => absurd (hk'.symm.trans_le
    ((e.1.toOrderHom.monotone (Fin.le_def.2 h0)).trans_eq hy)) (by decide)
  refine ⟨⟨Nat.find h - 1, by omega⟩, Subtype.ext (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun z => ?_)))⟩
  obtain hz | hz := lt_or_ge (z : ℕ) (Nat.find h)
  · refine ((edge_apply_eq_zero _ _).2 (by dsimp only; omega)).trans ?_
    obtain h' | h' := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) (e.1.toOrderHom z)
    exacts [h'.symm, absurd ⟨z.isLt, h'⟩ (Nat.find_min h hz)]
  · exact ((edge_apply_eq_one _ _).2 (by dsimp only; omega)).trans (le_antisymm
      (hk'.symm.trans_le (e.1.toOrderHom.monotone (Fin.le_def.2 hz))) (Fin.le_last _))

theorem surjective_comp_edge_iff {k : SimplexCategory} (φ : k ⟶ T.toWreath.base.unop)
    (i : Fin T.toWreath.base.unop.len) : Function.Surjective (φ ≫ (edge T i).1).toOrderHom ↔
      (φ.toOrderHom 0 : ℕ) ≤ i ∧ (i : ℕ) < φ.toOrderHom (Fin.last _) := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h 0
    obtain ⟨y, hy⟩ := h 1
    exact ⟨(Fin.le_def.1 (φ.toOrderHom.monotone (Fin.zero_le x))).trans
      ((edge_apply_eq_zero _ _).1 hx), ((edge_apply_eq_one _ _).1 hy).trans_le
        (Fin.le_def.1 (φ.toOrderHom.monotone (Fin.le_last y)))⟩
  · intro h j
    obtain rfl | rfl := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) j
    exacts [⟨0, (edge_apply_eq_zero _ _).2 h.1⟩, ⟨Fin.last _, (edge_apply_eq_one _ _).2 h.2⟩]

end Edge

/-- The nerve of a shape of `Θ_{N+1}`, as a diagram of sets in two variables. -/
abbrev splitNerve (T : Theta (N + 1)) :
    SimplexCategoryᵒᵖ × (Fin N → SimplexCategory)ᵒᵖ ⥤ Type u :=
  (prodOpEquiv SimplexCategory).inverse ⋙ (HigherCat.consFunctor N).op ⋙ thetaNerve T

/-- The nerves of the labels of a shape. -/
abbrev labelNerve (T : Theta (N + 1)) (i : Fin T.toWreath.base.unop.len) :
    (Fin N → SimplexCategory)ᵒᵖ ⥤ Type u :=
  thetaNerve (label T (edge T i))

/-- The label of a map to a shape at an edge that it passes. -/
def labelAt {T : Theta (N + 1)} {k : SimplexCategory} {V : Theta N}
    (f : (ComplementaryLemmas.ThetaSets.chainOf V).obj k ⟶ T) (i : Fin T.toWreath.base.unop.len)
    (h : ((baseMap f).toOrderHom 0 : ℕ) ≤ i) (h' : (i : ℕ) < (baseMap f).toOrderHom (Fin.last _)) :
    V ⟶ label T (edge T i) :=
  labelMap f (d := ⟨baseMap f ≫ (edge T i).1, (surjective_comp_edge_iff _ i).2 ⟨h, h'⟩⟩) rfl

theorem labelMap_eq_labelAt {T : Theta (N + 1)} {k : SimplexCategory} {V : Theta N}
    (f : (ComplementaryLemmas.ThetaSets.chainOf V).obj k ⟶ T) {i : Fin T.toWreath.base.unop.len}
    {d : Edge ((ComplementaryLemmas.ThetaSets.chainOf V).obj k)} (h : baseMap f ≫ (edge T i).1 = d.1)
    (a : ((baseMap f).toOrderHom 0 : ℕ) ≤ i) (b : (i : ℕ) < (baseMap f).toOrderHom (Fin.last _)) :
    labelMap f h = labelAt f i a b := by
  obtain ⟨d, hd⟩ := d
  dsimp only at h
  subst h
  rfl

/-- A map from a product of simplices to a shape, as a labelled simplex. -/
def toLabelledSimplex {T : Theta (N + 1)} {p : SimplexCategoryᵒᵖ × (Fin N → SimplexCategory)ᵒᵖ}
    (x : (splitNerve.{u} T).obj p) : HigherCat.LabelledSimplex (labelNerve.{u} T) p where
  simplex := baseMap x.down.unop
  label i h h' := ⟨(labelAt (k := p.1.unop) x.down.unop i h h').op⟩

theorem toLabelledSimplex_map {T : Theta (N + 1)}
    {p q : SimplexCategoryᵒᵖ × (Fin N → SimplexCategory)ᵒᵖ} (f : p ⟶ q)
    (x : (splitNerve.{u} T).obj p) : toLabelledSimplex ((splitNerve T).map f x) =
      (HigherCat.labelledSimplices (labelNerve T)).map f (toLabelledSimplex x) := by
  refine HigherCat.LabelledSimplex.ext' ?_ fun i a b a' b' => ULift.ext _ _ (Quiver.Hom.unop_inj ?_)
  · rfl
  · exact labelMap_comp ((fromMultisimplex (N + 1)).map ((HigherCat.consFunctor N).map
      ((f.1.unop, f.2.unop) : (q.1.unop, q.2.unop) ⟶ (p.1.unop, p.2.unop)))) x.down.unop rfl rfl rfl

theorem toLabelledSimplex_bijective {T : Theta (N + 1)}
    (p : SimplexCategoryᵒᵖ × (Fin N → SimplexCategory)ᵒᵖ) :
    Function.Bijective (toLabelledSimplex : (splitNerve.{u} T).obj p → _) := by
  constructor
  · intro x y h
    have hl : ∀ {x' y' : HigherCat.LabelledSimplex (labelNerve.{u} T) p}, x' = y' →
        ∀ i a b a' b', x'.label i a b = y'.label i a' b' := by
      rintro _ _ rfl _ _ _ _ _
      rfl
    refine ULift.ext _ _ (Quiver.Hom.unop_inj (hom_ext_labels
      (congrArg HigherCat.LabelledSimplex.simplex h) fun d e he he' => ?_))
    obtain ⟨i, rfl⟩ := exists_edge_eq e
    have a : Function.Surjective (baseMap x.down.unop ≫ (edge T i).1).toOrderHom := by
      rw [he]
      exact d.2
    have a' : Function.Surjective (baseMap y.down.unop ≫ (edge T i).1).toOrderHom := by
      rw [he']
      exact d.2
    rw [surjective_comp_edge_iff] at a a'
    exact (labelMap_eq_labelAt (k := p.1.unop) x.down.unop he a.1 a.2).trans
      ((congrArg (fun z => z.down.unop) (hl h i a.1 a.2 a'.1 a'.2)).trans
        (labelMap_eq_labelAt (k := p.1.unop) y.down.unop he' a'.1 a'.2).symm)
  · intro y
    have key : ∀ (d : Edge ((fromMultisimplex (N + 1)).obj
        ((HigherCat.consFunctor N).obj (p.1.unop, p.2.unop)))) (e : Edge T),
        y.simplex ≫ e.1 = d.1 → ∃ v : (fromMultisimplex N).obj p.2.unop ⟶ label T e, ∀ i a b,
          ∀ hi : edge T i = e, (y.label i a b).down.unop ≫ eqToHom (congrArg (label T) hi) = v := by
      intro d e h
      obtain ⟨i, rfl⟩ := exists_edge_eq e
      have hd := d.2
      rw [← h] at hd
      have a := (surjective_comp_edge_iff _ i).1 hd
      refine ⟨(y.label i a.1 a.2).down.unop, fun j _ _ hj => ?_⟩
      obtain rfl := edge_injective hj
      exact Category.comp_id _
    choose v hv using key
    obtain ⟨f, hf, hfv⟩ := exists_hom_of_labels (S := (fromMultisimplex (N + 1)).obj
        ((HigherCat.consFunctor N).obj (p.1.unop, p.2.unop))) (T := T) y.simplex v
    refine ⟨⟨f.op⟩, HigherCat.LabelledSimplex.ext' hf fun i a b a' b' =>
      ULift.ext _ _ (Quiver.Hom.unop_inj ?_)⟩
    exact (hfv ⟨_, (surjective_comp_edge_iff _ i).2 ⟨a, b⟩⟩ (edge T i) rfl
      (congrArg (· ≫ (edge T i).1) hf).symm).trans
        ((hv _ _ _ i a' b' rfl).symm.trans (Category.comp_id _))

/-- **The nerve of a shape of `Θ_{N+1}`** is the diagram of simplices with labels in the nerves of
the labels. -/
noncomputable def splitNerveIso (T : Theta (N + 1)) :
    splitNerve.{u} T ≅ HigherCat.labelledSimplices (labelNerve.{u} T) :=
  NatIso.ofComponents (fun p => (Equiv.ofBijective _ (toLabelledSimplex_bijective p)).toIso)
    fun f => ConcreteCategory.hom_ext _ _ (toLabelledSimplex_map f)

section Inert

variable {S T : Theta (N + 1)}

/-- The map that a map of shapes gives on the nerves in two variables. -/
abbrev splitNerve.map (f : S ⟶ T) : splitNerve.{u} S ⟶ splitNerve T :=
  Functor.whiskerLeft (prodOpEquiv SimplexCategory).inverse
    (Functor.whiskerLeft (HigherCat.consFunctor N).op (thetaNerve.map f))

/-- The labels at an edge of `T` that come from `S`; all labels, if the edge does not. -/
def labelImage (f : S ⟶ T) (i : Fin T.toWreath.base.unop.len) : Subfunctor (labelNerve.{u} T i) :=
  ⨅ (d : Edge S) (h : baseMap f ≫ (edge T i).1 = d.1),
    Subfunctor.range (thetaNerve.map (labelMap f h))

theorem labelImage_eq_range (f : S ⟶ T) {i : Fin T.toWreath.base.unop.len} {d : Edge S}
    (h : baseMap f ≫ (edge T i).1 = d.1) :
    labelImage.{u} f i = Subfunctor.range (thetaNerve.map (labelMap f h)) := by
  refine le_antisymm (iInf₂_le d h) (le_iInf₂ fun d' h' => ?_)
  obtain rfl : d = d' := Subtype.ext (h.symm.trans h')
  exact le_rfl

theorem labelImage_eq_top (f : S ⟶ T) {i : Fin T.toWreath.base.unop.len}
    (h : ¬ Function.Surjective (baseMap f ≫ (edge T i).1).toOrderHom) : labelImage.{u} f i = ⊤ :=
  top_le_iff.1 (le_iInf₂ fun d h' => absurd (h' ▸ d.2) h)

theorem mem_labelImage (f : S ⟶ T) {i : Fin T.toWreath.base.unop.len}
    {l : (Fin N → SimplexCategory)ᵒᵖ} (y : (labelNerve.{u} T i).obj l) :
    y ∈ (labelImage f i).obj l ↔ ∀ (d : Edge S) (h : baseMap f ≫ (edge T i).1 = d.1),
      ∃ v : (fromMultisimplex N).obj l.unop ⟶ label S d, v ≫ labelMap f h = y.down.unop := by
  simp only [labelImage, Subfunctor.iInf_obj, Set.mem_iInter]
  refine forall₂_congr fun d h => ⟨?_, ?_⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z.down.unop, rfl⟩
  · rintro ⟨v, hv⟩
    exact ⟨⟨v.op⟩, ULift.ext _ _ (Quiver.Hom.unop_inj hv)⟩

/-- **The image of an inert map** is the part of the labelled simplices between its first and its
last vertex with labels that come from its source. -/
theorem range_map_comp_splitNerveIso {f : S ⟶ T} (hf : inert (N + 1) f) :
    Subfunctor.range (splitNerve.map.{u} f ≫ (splitNerveIso T).hom) =
      HigherCat.labelledSimplices.part ((baseMap f).toOrderHom 0)
        ((baseMap f).toOrderHom (Fin.last _)) (labelImage f) := by
  ext p x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨Fin.le_def.1 ((baseMap f).toOrderHom.monotone (Fin.zero_le _)),
      Fin.le_def.1 ((baseMap f).toOrderHom.monotone (Fin.le_last _)), fun i a b =>
        (mem_labelImage f _).2 fun d h => ?_⟩
    have hs := (surjective_comp_edge_iff (baseMap (y.down.unop ≫ f)) i).2 ⟨a, b⟩
    have hy : baseMap y.down.unop ≫ d.1 = baseMap (y.down.unop ≫ f) ≫ (edge T i).1 := by
      rw [← h]
      rfl
    exact ⟨labelMap y.down.unop (d := ⟨_, hs⟩) hy,
      (labelMap_comp y.down.unop f (c := ⟨_, hs⟩) hy h rfl).symm⟩
  · obtain ⟨x, rfl⟩ := (toLabelledSimplex_bijective p).2 x
    rintro ⟨h₀, h₁, hl⟩
    have key : ∃ y, y ≫ f = x.down.unop := by
      refine exists_lift_of_inert hf x.down.unop (fun v => ?_) fun c d e h h' => ?_
      · exact exists_vertex_of_inert hf
          (h₀.trans (Fin.le_def.1 ((baseMap x.down.unop).toOrderHom.monotone (Fin.zero_le v))))
          ((Fin.le_def.1 ((baseMap x.down.unop).toOrderHom.monotone (Fin.le_last v))).trans h₁)
      · obtain ⟨i, rfl⟩ := exists_edge_eq e
        have hs := c.2
        rw [← h', surjective_comp_edge_iff] at hs
        obtain ⟨v, hv⟩ := (mem_labelImage f _).1 (hl i hs.1 hs.2) d h
        exact ⟨v, hv.trans (labelMap_eq_labelAt (k := p.1.unop) x.down.unop h' hs.1 hs.2).symm⟩
    obtain ⟨y, hy⟩ := key
    exact ⟨⟨y.op⟩, congrArg toLabelledSimplex (ULift.ext _ _ (Quiver.Hom.unop_inj hy))⟩

end Inert

/-- There is a map between any two shapes. -/
theorem nonempty_hom (S T : Theta N) : Nonempty (S ⟶ T) := by
  cases N with
  | zero => exact ⟨Quiver.Hom.op (Discrete.eqToHom (Subsingleton.elim _ _))⟩
  | succ N =>
    obtain ⟨f, -⟩ := exists_hom_of_labels (S := S) (T := T) (SimplexCategory.const _ _ 0)
      fun d e h => False.elim <| by
        obtain ⟨x, hx⟩ := d.2 0
        obtain ⟨y, hy⟩ := d.2 1
        rw [← h] at hx hy
        exact absurd (hx.symm.trans hy) (by decide)
    exact ⟨f⟩

section Covering

variable {X₁ X₂ X₃ X₄ : Theta (N + 1)} {f₁₂ : X₁ ⟶ X₂} {f₁₃ : X₁ ⟶ X₃} {f₂₄ : X₂ ⟶ X₄}
  {f₃₄ : X₃ ⟶ X₄}

/-- An edge of a pushout that lies in only one side has all its labels there. -/
theorem labelImage_eq_top_of_isPushout (hP : IsPushout f₁₂ f₁₃ f₂₄ f₃₄)
    {i : Fin X₄.toWreath.base.unop.len}
    (h : ¬ Function.Surjective (baseMap f₃₄ ≫ (edge X₄ i).1).toOrderHom) :
    labelImage.{u} f₂₄ i = ⊤ := by
  obtain h₂ | h₂ := edge_cover hP (edge X₄ i)
  · rw [labelImage_eq_range f₂₄ (d := ⟨_, h₂⟩) rfl]
    have := isIso_labelMap hP (e₂ := ⟨_, h₂⟩) rfl h
    refine top_le_iff.1 fun l y _ => ⟨⟨(y.down.unop ≫ inv (labelMap f₂₄ (d := ⟨_, h₂⟩) rfl)).op⟩,
      ULift.ext _ _ (Quiver.Hom.unop_inj ?_)⟩
    exact (Category.assoc _ _ _).trans ((congrArg (y.down.unop ≫ ·) (IsIso.inv_hom_id _)).trans
      (Category.comp_id _))
  · exact absurd h₂ h

/-- Every edge of a pushout has labels that come from both sides. -/
theorem nonempty_labelImage_inf (hP : IsPushout f₁₂ f₁₃ f₂₄ f₃₄)
    (i : Fin X₄.toWreath.base.unop.len) (l : (Fin N → SimplexCategory)ᵒᵖ) :
    ((labelImage.{u} f₂₄ i ⊓ labelImage f₃₄ i).obj l).Nonempty := by
  by_cases h₂ : Function.Surjective (baseMap f₂₄ ≫ (edge X₄ i).1).toOrderHom
  · by_cases h₃ : Function.Surjective (baseMap f₃₄ ≫ (edge X₄ i).1).toOrderHom
    · have h₁ := surjective_of_both hP _ h₂ h₃
      have h₁₃ : baseMap f₁₃ ≫ baseMap f₃₄ ≫ (edge X₄ i).1 =
          baseMap f₁₂ ≫ baseMap f₂₄ ≫ (edge X₄ i).1 :=
        (congrArg (· ≫ (edge X₄ i).1) (congrArg baseMap hP.w)).symm
      obtain ⟨v⟩ := nonempty_hom ((fromMultisimplex N).obj l.unop) (label X₁ ⟨_, h₁⟩)
      have w := (isPushout_labelMap hP (e₁ := ⟨_, h₁⟩) (e₂ := ⟨_, h₂⟩) (e₃ := ⟨_, h₃⟩) rfl h₁₃ rfl
        rfl).w
      rw [labelImage_eq_range f₂₄ (d := ⟨_, h₂⟩) rfl, labelImage_eq_range f₃₄ (d := ⟨_, h₃⟩) rfl]
      refine ⟨⟨(v ≫ labelMap f₁₂ (d := ⟨_, h₁⟩) (e := ⟨_, h₂⟩) rfl ≫
        labelMap f₂₄ (d := ⟨_, h₂⟩) rfl).op⟩, ⟨⟨(v ≫ labelMap f₁₂ rfl).op⟩, ?_⟩,
          ⟨⟨(v ≫ labelMap f₁₃ h₁₃).op⟩, ?_⟩⟩
      · exact ULift.ext _ _ (Quiver.Hom.unop_inj (Category.assoc _ _ _))
      · exact ULift.ext _ _ (Quiver.Hom.unop_inj ((Category.assoc _ _ _).trans
          (congrArg (v ≫ ·) w.symm)))
    · rw [labelImage_eq_top f₃₄ h₃, labelImage_eq_top_of_isPushout hP h₃]
      obtain ⟨v⟩ := nonempty_hom ((fromMultisimplex N).obj l.unop) (label X₄ (edge X₄ i))
      exact ⟨⟨v.op⟩, trivial, trivial⟩
  · rw [labelImage_eq_top f₂₄ h₂, labelImage_eq_top_of_isPushout hP.flip h₂]
    obtain ⟨v⟩ := nonempty_hom ((fromMultisimplex N).obj l.unop) (label X₄ (edge X₄ i))
    exact ⟨⟨v.op⟩, trivial, trivial⟩

/-- A vertex of a pushout lies between the end vertices of one side. -/
theorem vertex_mem_interval (hP : IsPushout f₁₂ f₁₃ f₂₄ f₃₄) {v : ℕ}
    (hv : v ≤ X₄.toWreath.base.unop.len) :
    ((baseMap f₂₄).toOrderHom 0 : ℕ) ≤ v ∧ v ≤ (baseMap f₂₄).toOrderHom (Fin.last _) ∨
      ((baseMap f₃₄).toOrderHom 0 : ℕ) ≤ v ∧ v ≤ (baseMap f₃₄).toOrderHom (Fin.last _) := by
  have key : ∀ {S : Theta (N + 1)} (f : S ⟶ X₄), (∃ x, (baseMap f).toOrderHom x =
      ⟨v, Nat.lt_succ_of_le hv⟩) → ((baseMap f).toOrderHom 0 : ℕ) ≤ v ∧
        v ≤ (baseMap f).toOrderHom (Fin.last _) := by
    rintro S f ⟨x, hx⟩
    rw [show v = (baseMap f).toOrderHom x from (congrArg Fin.val hx).symm]
    exact ⟨Fin.le_def.1 ((baseMap f).toOrderHom.monotone (Fin.zero_le x)),
      Fin.le_def.1 ((baseMap f).toOrderHom.monotone (Fin.le_last x))⟩
  exact (vertex_cover hP ⟨v, Nat.lt_succ_of_le hv⟩).imp (key f₂₄) (key f₃₄)

/-- An edge of a pushout lies between the end vertices of one side. -/
theorem edge_mem_interval (hP : IsPushout f₁₂ f₁₃ f₂₄ f₃₄) (i : Fin X₄.toWreath.base.unop.len) :
    ((baseMap f₂₄).toOrderHom 0 : ℕ) ≤ i ∧ (i : ℕ) < (baseMap f₂₄).toOrderHom (Fin.last _) ∨
      ((baseMap f₃₄).toOrderHom 0 : ℕ) ≤ i ∧ (i : ℕ) < (baseMap f₃₄).toOrderHom (Fin.last _) :=
  (edge_cover hP (edge X₄ i)).imp (surjective_comp_edge_iff _ i).1 (surjective_comp_edge_iff _ i).1

end Covering

end CategoryTheory.Theta
