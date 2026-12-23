import Canon.Lemmas.InfinityCat.PathObjectLocalization.Powers

/-!
# Simplices between powers and vertices

Let `σ` be a simplex of the coherent nerve of a simplicial category with powers, `c` a chain of
frames and `g` a monotone choice of ends.  The powers at the vertices chosen `0` and the vertices
of `σ` at those chosen `1` form a coherent diagram: between powers it is the functor on frames,
between vertices it is `σ`, and from a power to a vertex it is the evaluation at the last zero
vertex of each path followed by `σ`.

## Main definitions

* `CoherentNerve.Powers.mixDiagram`: the coherent diagram.
-/

universe w v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite InfinityCat

namespace CoherentNerve

variable {n l : ℕ} (c : ComposableArrows (Frame.{w} n) l) (g : Fin (l + 1) →o Fin 2)

/-- The last element of a set of vertices chosen `0`, at least `a`. -/
noncomputable def lastZero (a : Fin (l + 1)) (S : Set (ULift.{v} (Fin (l + 1)))) :
    Fin (l + 1) := by
  classical
  exact (insert a (Finset.univ.filter fun s => g s = 0 ∧ ULift.up s ∈ S)).max'
    (Finset.insert_nonempty _ _)

/-- The last zero vertex is at least the start. -/
theorem le_lastZero (a : Fin (l + 1)) (S : Set (ULift.{v} (Fin (l + 1)))) :
    a ≤ lastZero g a S := by
  classical
  exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)

variable {g}

/-- The last zero vertex is chosen `0` and is in the set. -/
theorem lastZero_mem {a : Fin (l + 1)} {S : Set (ULift.{v} (Fin (l + 1)))} (ha : g a = 0)
    (haS : ULift.up a ∈ S) : g (lastZero g a S) = 0 ∧ ULift.up (lastZero g a S) ∈ S := by
  classical
  have h := Finset.max'_mem (insert a (Finset.univ.filter fun s => g s = 0 ∧ ULift.up s ∈ S))
    (Finset.insert_nonempty _ _)
  rcases Finset.mem_insert.1 h with h | h
  · exact (show lastZero g a S = a from h).symm ▸ ⟨ha, haS⟩
  · exact (Finset.mem_filter.1 h).2

/-- A zero vertex of the set is at most the last one. -/
theorem le_lastZero_of_mem (a : Fin (l + 1)) {s : Fin (l + 1)}
    {S : Set (ULift.{v} (Fin (l + 1)))} (hs : g s = 0) (hsS : ULift.up s ∈ S) :
    s ≤ lastZero g a S := by
  classical
  exact Finset.le_max' _ _
    (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs, hsS⟩))

/-- The last zero vertex is known by its properties. -/
theorem lastZero_eq {a b : Fin (l + 1)} {S : Set (ULift.{v} (Fin (l + 1)))} (hab : a ≤ b)
    (hb : g b = 0) (hbS : ULift.up b ∈ S)
    (h : ∀ s, g s = 0 → ULift.up s ∈ S → s ≤ b) : lastZero g a S = b := by
  classical
  refine le_antisymm (Finset.max'_le _ _ _ fun s hs => ?_) (le_lastZero_of_mem a hb hbS)
  rcases Finset.mem_insert.1 hs with rfl | hs
  · exact hab
  · exact h s (Finset.mem_filter.1 hs).2.1 (Finset.mem_filter.1 hs).2.2

/-- The last zero vertex grows with the set. -/
theorem lastZero_mono {a : Fin (l + 1)} {S T : Set (ULift.{v} (Fin (l + 1)))} (ha : g a = 0)
    (haS : ULift.up a ∈ S) (h : S ⊆ T) : lastZero g a S ≤ lastZero g a T :=
  le_lastZero_of_mem a (lastZero_mem ha haS).1 (h (lastZero_mem ha haS).2)

variable (g)

/-- The vertices of the frames at the elements of a set. -/
def indices (S : Set (ULift.{v} (Fin (l + 1)))) : Set (Fin (n + 1)) :=
  (fun s : ULift.{v} (Fin (l + 1)) => (c.obj s.down).index) '' S

/-- The elements of a set chosen `1`. -/
def ones (S : Set (ULift.{v} (Fin (l + 1)))) : Set (ULift.{v} (Fin (l + 1))) :=
  {s | g s.down = 1 ∧ s ∈ S}

/-- An element of `Fin 2` that is not `0` is `1`. -/
theorem eq_one_of_ne_zero {s : Fin 2} (h : s ≠ 0) : s = 1 :=
  Fin.eq_one_of_ne_zero s h

variable {g}

/-- The vertices of a chain of frames increase. -/
theorem index_le {a b : Fin (l + 1)} (h : a ≤ b) : (c.obj a).index ≤ (c.obj b).index :=
  Frame.Hom.le (c.map (homOfLE h))

/-- The morphism of frames from a zero vertex to the simplex of paths ending at a one vertex. -/
noncomputable def mixHom {a b : Fin (l + 1)} {d : SimplexCategoryᵒᵖ}
    (S : (Chains (ULift.up.{v} a) (ULift.up b)).obj d) (ha : g a = 0) (hb : g b = 1) :
    c.obj a ⟶ ⟨d.unop, (c.obj b).index⟩ where
  operator := SimplexCategory.Hom.mk
    { toFun := fun t =>
        (c.map (homOfLE (le_lastZero g a (S.obj t).I))).operator.toOrderHom 0
      monotone' := fun t t' h => by
        have hL := lastZero_mono ha (S.obj t).left (path_subset (S.map (homOfLE h)))
        dsimp only
        rw [show homOfLE (le_lastZero g a (S.obj t').I) =
            homOfLE (le_lastZero g a (S.obj t).I) ≫ homOfLE hL from rfl, Functor.map_comp]
        exact (c.map (homOfLE (le_lastZero g a (S.obj t).I))).operator.toOrderHom.monotone
          (Fin.zero_le _) }
  path t := (c.map (homOfLE (le_lastZero g a (S.obj t).I))).path 0 ∪
    indices c (ones g (S.obj t).I)
  monotone t t' h := by
    have hs := path_subset (S.map (homOfLE h))
    have hL := lastZero_mono ha (S.obj t).left hs
    refine Set.union_subset_union ?_ (Set.image_mono fun _ hz => ⟨hz.1, hs hz.2⟩)
    rw [show homOfLE (le_lastZero g a (S.obj t').I) =
        homOfLE (le_lastZero g a (S.obj t).I) ≫ homOfLE hL from rfl, Functor.map_comp]
    exact ((c.map (homOfLE (le_lastZero g a (S.obj t).I))).monotone (Fin.zero_le _)).trans
      Set.subset_union_left
  left_mem t := Or.inl ((c.map _).left_mem 0)
  right_mem t := Or.inr ⟨ULift.up b, ⟨hb, (S.obj t).right⟩, rfl⟩
  subset_Icc t := by
    refine Set.union_subset (((c.map _).subset_Icc 0).trans (Set.Icc_subset_Icc le_rfl ?_)) ?_
    · exact index_le c ((S.obj t).le_right _ (lastZero_mem ha (S.obj t).left).2 :
        ULift.up _ ≤ _)
    · rintro _ ⟨z, ⟨-, hz⟩, rfl⟩
      exact ⟨index_le c ((S.obj t).left_le z hz : a ≤ z.down),
        index_le c ((S.obj t).le_right z hz : z.down ≤ b)⟩

/-- The simplex of paths between two vertices of the frames. -/
def pushHom {a b : Fin (l + 1)} {d : SimplexCategoryᵒᵖ}
    (S : (Chains (ULift.up.{v} a) (ULift.up b)).obj d) :
    (⟨d.unop, (c.obj a).index⟩ : Frame.{w} n) ⟶ ⟨d.unop, (c.obj b).index⟩ where
  operator := 𝟙 _
  path t := indices c (S.obj t).I
  monotone t t' h := Set.image_mono (path_subset (S.map (homOfLE h)))
  left_mem t := ⟨_, (S.obj t).left, rfl⟩
  right_mem t := ⟨_, (S.obj t).right, rfl⟩
  subset_Icc t := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨index_le c ((S.obj t).left_le z hz : a ≤ z.down),
      index_le c ((S.obj t).le_right z hz : z.down ≤ b)⟩

/-- A change of dimension at a vertex. -/
def restrictHom (j : Fin (n + 1)) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') :
    (⟨d.unop, j⟩ : Frame.{w} n) ⟶ ⟨d'.unop, j⟩ where
  operator := θ.unop
  path _ := {j}
  monotone _ _ _ := le_rfl
  left_mem _ := rfl
  right_mem _ := rfl
  subset_Icc _ _ h := by
    rw [Set.mem_singleton_iff.1 h]
    exact ⟨le_rfl, le_rfl⟩

/-- Morphisms of frames out of a frame agree when the operators and the paths are, up to a
rewriting of the chain. -/
theorem map_congr_zero {a b b' : Fin (l + 1)} (h : a ≤ b) (h' : a ≤ b') (e : b = b') :
    (c.map (homOfLE h)).operator.toOrderHom 0 = (c.map (homOfLE h')).operator.toOrderHom 0 ∧
      (c.map (homOfLE h)).path 0 = (c.map (homOfLE h')).path 0 := by
  subst e
  exact ⟨rfl, rfl⟩

/-- Restricting the paths restricts the morphism. -/
theorem mixHom_map {a b : Fin (l + 1)} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (S : (Chains (ULift.up.{v} a) (ULift.up b)).obj d) (ha : g a = 0) (hb : g b = 1) :
    mixHom c ((Chains _ _).map θ S) ha hb = mixHom c S ha hb ≫ restrictHom _ θ :=
  Frame.hom_ext (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))) fun t =>
    (Set.union_eq_left.2 (Set.singleton_subset_iff.2
      ((mixHom c S ha hb).right_mem (θ.unop.toOrderHom t)))).symm

/-- A composite through a zero vertex. -/
theorem mixHom_comp_zero {a m b : Fin (l + 1)} {d : SimplexCategoryᵒᵖ}
    (S : (Chains (ULift.up.{v} a) (ULift.up m)).obj d)
    (T : (Chains (ULift.up.{v} m) (ULift.up b)).obj d) (ha : g a = 0) (hm : g m = 0)
    (hb : g b = 1) (ham : a ≤ m) :
    mixHom c (Chains.comp S T) ha hb = c.map (homOfLE ham) ≫ mixHom c T hm hb := by
  have key : ∀ t, lastZero g a ((Chains.comp S T).obj t).I = lastZero g m (T.obj t).I := fun t => by
    refine lastZero_eq (ham.trans (le_lastZero g m _)) (lastZero_mem hm (T.obj t).left).1
      (Or.inr (lastZero_mem hm (T.obj t).left).2) fun s hs hsS => ?_
    rcases hsS with h | h
    · exact ((S.obj t).le_right _ h : s ≤ m).trans (le_lastZero g m _)
    · exact le_lastZero_of_mem m hs h
  have hcomp : ∀ t, c.map (homOfLE (ham.trans (le_lastZero g m (T.obj t).I))) =
      c.map (homOfLE ham) ≫ c.map (homOfLE (le_lastZero g m (T.obj t).I)) := fun t => by
    rw [← Functor.map_comp]
    rfl
  refine Frame.hom_ext (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t => ?_)))
    fun t => ?_
  · exact (map_congr_zero c _ _ (key t)).1.trans
      (congrArg (fun φ => φ.operator.toOrderHom 0) (hcomp t))
  · refine (congrArg₂ (· ∪ ·) ((map_congr_zero c _ _ (key t)).2.trans
      (congrArg (fun φ => φ.path 0) (hcomp t))) ?_).trans (Set.union_assoc _ _ _)
    refine congrArg (indices c) (Set.ext fun z => ⟨fun hz => ⟨hz.1, ?_⟩,
      fun hz => ⟨hz.1, Or.inr hz.2⟩⟩)
    rcases hz.2 with h | h
    · have h0 := g.monotone ((S.obj t).le_right z h : z.down ≤ m)
      rw [hz.1, hm] at h0
      exact absurd h0 (by decide)
    · exact h

/-- A composite through a one vertex. -/
theorem mixHom_comp_one {a m b : Fin (l + 1)} {d : SimplexCategoryᵒᵖ}
    (S : (Chains (ULift.up.{v} a) (ULift.up m)).obj d)
    (T : (Chains (ULift.up.{v} m) (ULift.up b)).obj d) (ha : g a = 0) (hm : g m = 1)
    (hb : g b = 1) :
    mixHom c (Chains.comp S T) ha hb = mixHom c S ha hm ≫ pushHom c T := by
  have hT : ∀ t z, z ∈ (T.obj t).I → g z.down = 1 := fun t z hz => by
    have h0 := g.monotone ((T.obj t).left_le z hz : m ≤ z.down)
    rw [hm] at h0
    exact eq_one_of_ne_zero fun e => absurd (e ▸ h0) (by decide)
  have key : ∀ t, lastZero g a ((Chains.comp S T).obj t).I = lastZero g a (S.obj t).I := fun t => by
    refine lastZero_eq (le_lastZero g a _) (lastZero_mem ha (S.obj t).left).1
      (Or.inl (lastZero_mem ha (S.obj t).left).2) fun s hs hsS => ?_
    rcases hsS with h | h
    · exact le_lastZero_of_mem a hs h
    · exact absurd (hs.symm.trans (hT t _ h)) (by decide)
  refine Frame.hom_ext (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t => ?_)))
    fun t => ?_
  · exact (map_congr_zero c _ _ (key t)).1
  · refine (congrArg₂ (· ∪ ·) (map_congr_zero c _ _ (key t)).2 ?_).trans
      (Set.union_assoc _ _ _).symm
    refine (congrArg (indices c) (Set.ext fun z => ⟨?_, ?_⟩)).trans (Set.image_union _ _ _)
    · rintro ⟨hz, h | h⟩
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr h
    · rintro (⟨hz, h⟩ | h)
      · exact ⟨hz, Or.inl h⟩
      · exact ⟨hT t z h, Or.inr h⟩

/-- The paths of a composite are the unions. -/
theorem frameChain_pushHom_comp {a m b : Fin (l + 1)} {d : SimplexCategory}
    (S : (Chains (ULift.up.{v} a) (ULift.up m)).obj (op d))
    (T : (Chains (ULift.up.{v} m) (ULift.up b)).obj (op d)) :
    frameChain.{w, v} (x := ⟨d, (c.obj a).index⟩) (y := ⟨d, (c.obj b).index⟩)
        (pushHom (d := op d) c (Chains.comp S T)) =
      Chains.comp (frameChain (x := ⟨d, (c.obj a).index⟩) (y := ⟨d, (c.obj m).index⟩)
          (pushHom (d := op d) c S))
        (frameChain (x := ⟨d, (c.obj m).index⟩) (y := ⟨d, (c.obj b).index⟩)
          (pushHom (d := op d) c T)) :=
  Chains.ext fun t => (congrArg (ULift.down ⁻¹' ·)
    (Set.image_union (fun s : ULift.{v} (Fin (l + 1)) => (c.obj s.down).index)
      (S.obj t).I (T.obj t).I) :)

/-- The paths of an identity. -/
theorem frameChain_pushHom_id (a : Fin (l + 1)) (d : SimplexCategoryᵒᵖ) :
    frameChain.{w, v} (pushHom c (Chains.id (ULift.up.{v} a) d)) =
      Chains.id (ULift.up (c.obj a).index) (op d.unop) :=
  Chains.ext fun _ => Set.ext fun z =>
    ⟨fun ⟨s, (hs : s = ULift.up a), e⟩ => ULift.down_injective (e.symm.trans (by rw [hs])),
      fun (h : z = ULift.up (c.obj a).index) => ⟨ULift.up a, rfl, h ▸ rfl⟩⟩

namespace Powers

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (P : Powers C)
  (σ : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C)

/-- The object at an end: the power or the vertex. -/
noncomputable def endObj (s : Fin 2) (x : Frame.{w} n) : C :=
  match s with
  | 0 => (P.frameFunctor σ).obj x
  | 1 => σ.obj ⟨⟨x.index⟩⟩

variable (g)

/-- The value of the mixed diagram on paths, for given ends. -/
noncomputable def mixApp {a b : Fin (l + 1)} {d : SimplexCategoryᵒᵖ}
    (S : (Chains (ULift.up.{v} a) (ULift.up b)).obj d) (s t : Fin 2) (hs : g a = s)
    (ht : g b = t) : (sHom (P.endObj σ s (c.obj a)) (P.endObj σ t (c.obj b))).obj d :=
  match s, t, hs, ht with
  | 0, 0, _, _ => constSimplex ((P.frameFunctor σ).map
      (c.map (homOfLE ((S.obj 0).left_le _ (S.obj 0).right : a ≤ b)))) d
  | 0, 1, hs, ht => P.value σ (mixHom c S hs ht)
  | 1, 0, hs, ht => absurd
      (g.monotone ((S.obj 0).left_le _ (S.obj 0).right : a ≤ b)) (by rw [hs, ht]; decide)
  | 1, 1, _, _ => (σ.map ⟨⟨(c.obj a).index⟩⟩ ⟨⟨(c.obj b).index⟩⟩).app d
      (frameChain (pushHom c S))

/-- The values commute with the simplicial operators. -/
theorem mixApp_map {a b : Fin (l + 1)} {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (S : (Chains (ULift.up.{v} a) (ULift.up b)).obj d) (s t : Fin 2) (hs : g a = s)
    (ht : g b = t) :
    P.mixApp c g σ ((Chains _ _).map θ S) s t hs ht =
      (sHom _ _).map θ (P.mixApp c g σ S s t hs ht) := by
  fin_cases s <;> fin_cases t
  · exact (map_constSimplex _ θ).symm
  · change P.value σ (mixHom c ((Chains _ _).map θ S) hs ht) =
      (sHom _ _).map θ (P.value σ (mixHom c S hs ht))
    rw [mixHom_map, value_comp_eq]
    refine (congrArg (sComp _) ((congrArg _ (Chains.ext fun _ => Set.ext fun z =>
      ⟨fun h => ULift.down_injective h, fun h => congrArg ULift.down h⟩ :
        frameChain (restrictHom (c.obj b).index θ) = Chains.id _ _)).trans
      (map_app_id σ _ _))).trans (sComp_id _)
  · exact absurd
      (g.monotone ((S.obj 0).left_le _ (S.obj 0).right : a ≤ b)) (by rw [hs, ht]; decide)
  · exact NatTrans.naturality_apply (σ.map ⟨⟨(c.obj a).index⟩⟩ ⟨⟨(c.obj b).index⟩⟩) θ
      (frameChain (pushHom c S))

/-- The values preserve identities. -/
theorem mixApp_id (a : Fin (l + 1)) (d : SimplexCategoryᵒᵖ) (s : Fin 2) (hs : g a = s) :
    P.mixApp c g σ (Chains.id (ULift.up.{v} a) d) s s hs hs = sId (P.endObj σ s (c.obj a)) d := by
  fin_cases s
  · refine (congrArg (fun φ => constSimplex φ d) ?_).trans
      (constSimplex_id ((P.frameFunctor σ).obj (c.obj a)) d)
    exact (congrArg (P.frameFunctor σ).map (c.map_id a)).trans ((P.frameFunctor σ).map_id _)
  · exact (congrArg _ (frameChain_pushHom_id c a d)).trans (map_app_id σ _ _)

/-- The values preserve composition. -/
theorem mixApp_comp {a m b : Fin (l + 1)} {d : SimplexCategoryᵒᵖ}
    (S : (Chains (ULift.up.{v} a) (ULift.up m)).obj d)
    (T : (Chains (ULift.up.{v} m) (ULift.up b)).obj d) (r s t : Fin 2) (hr : g a = r)
    (hs : g m = s) (ht : g b = t) :
    P.mixApp c g σ (Chains.comp S T) r t hr ht =
      sComp (P.mixApp c g σ S r s hr hs) (P.mixApp c g σ T s t hs ht) := by
  have ham : a ≤ m := (S.obj 0).left_le _ (S.obj 0).right
  have hmb : m ≤ b := (T.obj 0).left_le _ (T.obj 0).right
  have h₁ := g.monotone ham
  have h₂ := g.monotone hmb
  rw [hr, hs] at h₁
  rw [hs, ht] at h₂
  fin_cases r <;> fin_cases s <;> fin_cases t <;>
    first
    | exact absurd h₁ (by decide)
    | exact absurd h₂ (by decide)
    | skip
  · refine Eq.trans ?_ (sHomComp_constSimplex _ _ _).symm
    refine congrArg (fun φ => constSimplex φ d) ?_
    exact (congrArg (P.frameFunctor σ).map
      ((congrArg c.map rfl).trans (c.map_comp (homOfLE ham) (homOfLE hmb)))).trans
      ((P.frameFunctor σ).map_comp _ _)
  · change P.value σ (mixHom c (Chains.comp S T) hr ht) =
      sComp (constSimplex ((P.frameFunctor σ).map (c.map (homOfLE ham))) d)
        (P.value σ (mixHom c T hs ht))
    rw [mixHom_comp_zero c S T hr hs ht ham, value_comp]
    rfl
  · change P.value σ (mixHom c (Chains.comp S T) hr ht) =
      sComp (P.value σ (mixHom c S hr hs)) _
    rw [mixHom_comp_one c S T hr hs ht, value_comp_eq]
    refine congrArg (fun z => sComp z _) ?_
    exact Functor.map_id_apply _ _ _
  · exact (congrArg _ (frameChain_pushHom_comp c (d := d.unop) S T)).trans (map_app_comp σ _ _)

/-- The mixed diagram. -/
noncomputable def mixDiagram :
    Diagram fun a : ULift.{v} (Fin (l + 1)) => P.endObj σ (g a.down) (c.obj a.down) where
  app a b _ S := P.mixApp c g σ (a := a.down) (b := b.down) S (g a.down) (g b.down) rfl rfl
  app_map a b _ _ θ S := P.mixApp_map c g σ θ (a := a.down) (b := b.down) S _ _ rfl rfl
  app_id a _ := P.mixApp_id c g σ a.down _ _ rfl
  app_comp a m b _ S T :=
    P.mixApp_comp c g σ (a := a.down) (m := m.down) (b := b.down) S T _ _ _ rfl rfl rfl

end Powers

end CoherentNerve
