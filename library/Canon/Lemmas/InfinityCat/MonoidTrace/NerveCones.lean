import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion

/-!
# Colimit cones in categories over a category

A cone in a category `D` that is a colimit cone relative to a functor `π : D ⥤ E`, in the sense of
ordinary categories, is one in the nerves.

## Main definitions and results

* `InfinityCat.NerveCone.IsColimitConeOver π γ`: colimit cones relative to a functor.
* `InfinityCat.NerveCone.isColimitOver_nerveMap`: they are colimit cones in the nerves.
-/

universe v u

open CategoryTheory SSet Simplicial Opposite

noncomputable section

namespace InfinityCat.NerveCone

section Edges

variable {J D : Type u} [Category.{v} J] [Category.{v} D] {A : (nerve J).Subcomplex}
  (f : (A : SSet.{max u v}) ⟶ nerve D) (h₀ : ∀ x : J, nerveEquiv.symm x ∈ A.obj (op ⦋0⦌))

/-- An object as a vertex of a part of a nerve. -/
def partVertex (x : J) : (A : SSet.{max u v}) _⦋0⦌ :=
  ⟨nerveEquiv.symm x, h₀ x⟩

/-- The value at an object of a map out of a part of a nerve. -/
def partObj (x : J) : D :=
  nerveEquiv (f.app (op ⦋0⦌) (partVertex h₀ x))

/-- A morphism as an edge of a part of a nerve. -/
def partEdge {x y : J} (a : x ⟶ y) (ha : ComposableArrows.mk₁ a ∈ A.obj (op ⦋1⦌)) :
    (A : SSet.{max u v}).Edge (partVertex h₀ x) (partVertex h₀ y) :=
  Edge.mk (⟨ComposableArrows.mk₁ a, ha⟩ : (A : SSet.{max u v}) _⦋1⦌)
    (Subtype.ext (nerve.edgeMk a).src_eq) (Subtype.ext (nerve.edgeMk a).tgt_eq)

/-- The value at a morphism of a map out of a part of a nerve. -/
def partMap {x y : J} (a : x ⟶ y) (ha : ComposableArrows.mk₁ a ∈ A.obj (op ⦋1⦌)) :
    partObj f h₀ x ⟶ partObj f h₀ y :=
  nerve.homEquiv ((partEdge h₀ a ha).map f)

theorem mk₁_partMap {x y : J} (a : x ⟶ y) (ha : ComposableArrows.mk₁ a ∈ A.obj (op ⦋1⦌)) :
    ComposableArrows.mk₁ (partMap f h₀ a ha) =
      f.app (op ⦋1⦌) (⟨ComposableArrows.mk₁ a, ha⟩ : (A : SSet.{max u v}) _⦋1⦌) :=
  (nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)

theorem partMap_comp {x y z : J} (a : x ⟶ y) (b : y ⟶ z)
    (h : ComposableArrows.mk₂ a b ∈ A.obj (op ⦋2⦌)) (ha hb hab) :
    partMap f h₀ a ha ≫ partMap f h₀ b hb = partMap f h₀ (a ≫ b) hab :=
  nerve.homEquiv_comp (Edge.CompStruct.map (e₀₁ := partEdge h₀ a ha) (e₁₂ := partEdge h₀ b hb)
    (e₀₂ := partEdge h₀ (a ≫ b) hab) (Edge.CompStruct.mk
      (⟨ComposableArrows.mk₂ a b, h⟩ : (A : SSet.{max u v}) _⦋2⦌)
      (Subtype.ext (nerve.δ₂_mk₂_eq a b)) (Subtype.ext (nerve.δ₀_mk₂_eq a b))
      (Subtype.ext (nerve.δ₁_mk₂_eq a b))) f)

theorem partMap_id (x : J) (hx) : partMap f h₀ (𝟙 x) hx = 𝟙 _ := by
  have h : (partEdge h₀ (𝟙 x) hx) = Edge.id _ :=
    Edge.ext (Subtype.ext (congrArg Edge.edge (nerve.edgeMk_id x)))
  exact (congrArg nerve.homEquiv ((congrArg (Edge.map · f) h).trans (Edge.map_id _ _))).trans
    (nerve.homEquiv_id _)

theorem partMap_congr {x y : J} {a b : x ⟶ y} (h : a = b) (ha) :
    partMap f h₀ a ha = partMap f h₀ b (h ▸ ha) := by
  subst h
  rfl

variable {L : Type u} [Category.{v} L]

/-- A map out of a part of a nerve, restricted along a functor into this part. -/
def partFunctor (I : L ⥤ J)
    (h₁ : ∀ {x y : L} (a : x ⟶ y), ComposableArrows.mk₁ (I.map a) ∈ A.obj (op ⦋1⦌))
    (h₂ : ∀ {x y z : L} (a : x ⟶ y) (b : y ⟶ z),
      ComposableArrows.mk₂ (I.map a) (I.map b) ∈ A.obj (op ⦋2⦌)) : L ⥤ D where
  obj l := partObj f h₀ (I.obj l)
  map a := partMap f h₀ (I.map a) (h₁ a)
  map_id l := (partMap_congr f h₀ (I.map_id l) _).trans (partMap_id f h₀ _ _)
  map_comp a b := (partMap_congr f h₀ (I.map_comp a b) _).trans
    (partMap_comp f h₀ _ _ (h₂ a b) _ _ _).symm

end Edges

variable {K D E : Type u} [Category.{v} K] [Category.{v} D] [Category.{v} E] {π : D ⥤ E}
  {γ : Join K (Fin 1) ⥤ D}

/-- A cone is a colimit cone relative to a functor `π` in the sense of ordinary categories. -/
def IsColimitConeOver (π : D ⥤ E) (γ : Join K (Fin 1) ⥤ D) : Prop :=
  ∀ (Z : D) (g : ∀ k, γ.obj (.left k) ⟶ Z) (u : π.obj (γ.obj (.right 0)) ⟶ π.obj Z),
    (∀ {k l : K} (f : k ⟶ l), γ.map ((Join.inclLeft K (Fin 1)).map f) ≫ g l = g k) →
    (∀ k, π.map (γ.map (Join.edge k 0)) ≫ u = π.map (g k)) →
      ∃! a, π.map a = u ∧ ∀ k, γ.map (Join.edge k 0) ≫ a = g k

/-- The legs of a cone are natural. -/
theorem map_inclLeft_comp_edge (γ : Join K (Fin 1) ⥤ D) {k l : K} (f : k ⟶ l) :
    γ.map ((Join.inclLeft K (Fin 1)).map f) ≫ γ.map (Join.edge l 0) = γ.map (Join.edge k 0) :=
  (γ.map_comp _ _).symm.trans (congrArg γ.map (Subsingleton.elim (α := PUnit) _ _))

/-- A map out of a colimit cone is determined by its image and its composites with the legs. -/
theorem IsColimitConeOver.hom_ext (h : IsColimitConeOver π γ) {Z : D}
    {a b : γ.obj (.right 0) ⟶ Z} (hπ : π.map a = π.map b)
    (hab : ∀ k, γ.map (Join.edge k 0) ≫ a = γ.map (Join.edge k 0) ≫ b) : a = b := by
  obtain ⟨c, -, hc⟩ := h Z (fun k ↦ γ.map (Join.edge k 0) ≫ b) (π.map b)
    (fun f ↦ (Category.assoc _ _ _).symm.trans (congrArg (· ≫ b) (map_inclLeft_comp_edge γ f)))
    fun k ↦ (π.map_comp _ _).symm
  exact (hc a ⟨hπ, hab⟩).trans (hc b ⟨rfl, fun _ ↦ rfl⟩).symm

/-- A chain lies in the rim if it misses a vertex. -/
theorem mk₁_mem_rim {r : ℕ} {x y : Join K (Fin (r + 1))} (a : x ⟶ y) (l : Fin (r + 1))
    (hx : x ≠ .right l) (hy : y ≠ .right l) : ComposableArrows.mk₁ a ∈ (rim K r).obj (op ⦋1⦌) :=
  ⟨l, fun i ↦ match i with
    | 0 => hx
    | 1 => hy⟩

/-- A chain lies in the rim if it misses a vertex. -/
theorem mk₂_mem_rim {r : ℕ} {x y z : Join K (Fin (r + 1))} (a : x ⟶ y) (b : y ⟶ z)
    (l : Fin (r + 1)) (hx : x ≠ .right l) (hy : y ≠ .right l) (hz : z ≠ .right l) :
    ComposableArrows.mk₂ a b ∈ (rim K r).obj (op ⦋2⦌) :=
  ⟨l, fun i ↦ match i with
    | 0 => hx
    | 1 => hy
    | 2 => hz⟩

/-- Every object misses a vertex. -/
theorem exists_ne_right {r : ℕ} (x : Join K (Fin (r + 2))) : ∃ l, x ≠ .right l := by
  rcases x with k | i
  · exact ⟨0, nofun⟩
  · obtain ⟨l, hl⟩ := exists_ne i
    exact ⟨l, fun e ↦ hl (Join.right.inj e).symm⟩

/-- Any two objects miss a vertex of a triangle or of a larger simplex. -/
theorem exists_ne_right_of_two {r : ℕ} (x y : Join K (Fin (r + 3))) :
    ∃ l, x ≠ .right l ∧ y ≠ .right l := by
  have h (z : Join K (Fin (r + 3))) : ∃ i, ∀ l, l ≠ i → z ≠ .right l := by
    rcases z with k | i
    · exact ⟨0, nofun⟩
    · exact ⟨i, fun l hl e ↦ hl (Join.right.inj e).symm⟩
  obtain ⟨i, hi⟩ := h x
  obtain ⟨j, hj⟩ := h y
  obtain ⟨l, hl, hl'⟩ := Fin.exists_ne_and_ne_of_two_lt i j (by lia)
  exact ⟨l, hi l hl, hj l hl'⟩

/-- A map of nerves of categories is compatible with composition. -/
theorem comp_eq_of_mk₁_eq {J : Type u} [Category.{v} J] (w : nerve J ⟶ nerve E) {x y z : J}
    (a : x ⟶ y) (b : y ⟶ z) {X Y Z : E} {p : X ⟶ Y} {q : Y ⟶ Z} {s : X ⟶ Z}
    (hp : ComposableArrows.mk₁ p = w.app (op ⦋1⦌) (ComposableArrows.mk₁ a))
    (hq : ComposableArrows.mk₁ q = w.app (op ⦋1⦌) (ComposableArrows.mk₁ b))
    (hs : ComposableArrows.mk₁ s = w.app (op ⦋1⦌) (ComposableArrows.mk₁ (a ≫ b))) :
    p ≫ q = s :=
  (nerve.nonempty_compStruct_iff p q s).1 ⟨Edge.CompStruct.mk
    (w.app (op ⦋2⦌) (ComposableArrows.mk₂ a b))
    ((SSet.δ_naturality_apply w 2 _).symm.trans
      ((congrArg (w.app _) (nerve.δ₂_mk₂_eq a b)).trans hp.symm))
    ((SSet.δ_naturality_apply w 0 _).symm.trans
      ((congrArg (w.app _) (nerve.δ₀_mk₂_eq a b)).trans hq.symm))
    ((SSet.δ_naturality_apply w 1 _).symm.trans
      ((congrArg (w.app _) (nerve.δ₁_mk₂_eq a b)).trans hs.symm))⟩

/-- The image of a morphism under a map of nerves, with given source and target. -/
theorem exists_mk₁_eq {J : Type u} [Category.{v} J] (w : nerve J ⟶ nerve E) {x y : J} (a : x ⟶ y)
    {X Y : E} (hX : nerveEquiv.symm X = w.app (op ⦋0⦌) (nerveEquiv.symm x))
    (hY : nerveEquiv.symm Y = w.app (op ⦋0⦌) (nerveEquiv.symm y)) :
    ∃ u : X ⟶ Y, ComposableArrows.mk₁ u = w.app (op ⦋1⦌) (ComposableArrows.mk₁ a) := by
  obtain ⟨X', Y', u, hu⟩ := ComposableArrows.mk₁_surjective
    (w.app (op ⦋1⦌) (ComposableArrows.mk₁ a) : ComposableArrows E 1)
  obtain rfl : X' = X := nerveEquiv.symm.injective <|
    (nerve.edgeMk u).src_eq.symm.trans ((congrArg ((nerve E).δ 1) hu).symm.trans
      ((SSet.δ_naturality_apply w 1 _).symm.trans
        ((congrArg (w.app _) (nerve.edgeMk a).src_eq).trans hX.symm)))
  obtain rfl : Y' = Y := nerveEquiv.symm.injective <|
    (nerve.edgeMk u).tgt_eq.symm.trans ((congrArg ((nerve E).δ 0) hu).symm.trans
      ((SSet.δ_naturality_apply w 0 _).symm.trans
        ((congrArg (w.app _) (nerve.edgeMk a).tgt_eq).trans hY.symm)))
  exact ⟨u, hu.symm⟩

/-- **A colimit cone in the sense of ordinary categories is one in the nerves.** -/
theorem isColimitOver_nerveMap (h : IsColimitConeOver π γ) :
    IsColimitOver (nerveMap π) (nerveMap γ) := by
  intro r f w hfw hf
  have h₀ : ∀ x : Join K (Fin (r + 2)), nerveEquiv.symm x ∈ (rim K (r + 1)).obj (op ⦋0⦌) :=
    fun x ↦ vertex_mem_rim _
  have hI : ∀ x, (inclZero K (r + 1)).obj x ≠ .right (Fin.last _) := by
    rintro (x | x) e
    · exact nomatch e
    · exact absurd (Join.right.inj e) (Fin.last_pos).ne
  obtain rfl : partFunctor f h₀ (inclZero K (r + 1))
      (fun a ↦ mk₁_mem_rim _ _ (hI _) (hI _))
      (fun a b ↦ mk₂_mem_rim _ _ _ (hI _) (hI _) (hI _)) = γ := by
    refine nerveMap_injective (.trans (hom_ext_of_app_one fun e ↦ ?_) hf)
    obtain ⟨x, y, a, rfl⟩ := ComposableArrows.mk₁_surjective e
    refine (nerveMap_app_mk₁ _ a).trans ((mk₁_partMap f h₀ _ _).trans ?_)
    exact congrArg (f.app _) (Subtype.ext (nerveMap_app_mk₁ _ a).symm)
  have hw : ∀ {x y : Join K (Fin (r + 2))} (a : x ⟶ y) ha,
      ComposableArrows.mk₁ (π.map (partMap f h₀ a ha)) =
        w.app (op ⦋1⦌) (ComposableArrows.mk₁ a) := by
    intro x y a ha
    refine (nerveMap_app_mk₁ π _).symm.trans ?_
    rw [mk₁_partMap]
    exact congrArg (fun φ ↦ φ.app _ (⟨_, ha⟩ : (rim K (r + 1) : SSet.{max u v}) _⦋1⦌)) hfw
  have finish : ∀ m : (∀ {x y : Join K (Fin (r + 2))}, (x ⟶ y) →
      (partObj f h₀ x ⟶ partObj f h₀ y)), (∀ {x y} (a : x ⟶ y) ha, m a = partMap f h₀ a ha) →
      (∀ {x y} (a : x ⟶ y), ComposableArrows.mk₁ (π.map (m a)) =
        w.app (op ⦋1⦌) (ComposableArrows.mk₁ a)) →
      (∀ {x y z} (a : x ⟶ y) (b : y ⟶ z), m a ≫ m b = m (a ≫ b)) →
      ∃ G : nerve (Join K (Fin (r + 2))) ⟶ nerve D,
        (rim K (r + 1)).ι ≫ G = f ∧ G ≫ nerveMap π = w := by
    intro m hm hmw hc
    let Φ : Join K (Fin (r + 2)) ⥤ D :=
      { obj := partObj f h₀
        map := m
        map_id := fun x ↦ by
          obtain ⟨l, hl⟩ := exists_ne_right x
          exact (hm _ (mk₁_mem_rim _ l hl hl)).trans (partMap_id f h₀ x _)
        map_comp := fun a b ↦ (hc a b).symm }
    refine ⟨nerveMap Φ, hom_ext_of_app_one fun ⟨e, he⟩ ↦ ?_, hom_ext_of_app_one fun e ↦ ?_⟩
    · obtain ⟨x, y, a, rfl⟩ := ComposableArrows.mk₁_surjective e
      exact (nerveMap_app_mk₁ Φ a).trans ((congrArg _ (hm a he)).trans (mk₁_partMap f h₀ a he))
    · obtain ⟨x, y, a, rfl⟩ := ComposableArrows.mk₁_surjective e
      exact (congrArg _ (nerveMap_app_mk₁ Φ a)).trans ((nerveMap_app_mk₁ π _).trans (hmw a))
  obtain _ | r := r
  · have hv : ∀ x : Join K (Fin 2), nerveEquiv.symm (π.obj (partObj f h₀ x)) =
        w.app (op ⦋0⦌) (nerveEquiv.symm x) := fun x ↦
      (nerveEquiv.symm_apply_eq.2 rfl).trans
        (congrArg (fun φ ↦ φ.app (op ⦋0⦌) (partVertex h₀ x)) hfw)
    let e : (Join.right 0 : Join K (Fin 2)) ⟶ .right 1 :=
      (Join.inclRight K (Fin 2)).map (homOfLE (Fin.zero_le 1))
    obtain ⟨u, hu⟩ := exists_mk₁_eq w e (hv _) (hv _)
    have hk : ∀ {k} {y : Join K (Fin 2)} (a : .left k ⟶ y),
        ComposableArrows.mk₁ a ∈ (rim K 1).obj (op ⦋1⦌) := fun {k y} a ↦ by
      obtain ⟨l, hl⟩ := exists_ne_right (r := 0) y
      exact mk₁_mem_rim _ l nofun hl
    obtain ⟨a, ⟨hau, hka⟩, -⟩ := h (partObj f h₀ (.right 1))
      (fun k ↦ partMap f h₀ (Join.edge k 1) (hk _)) u
      (fun {k l} g ↦ partMap_comp f h₀ ((Join.inclLeft K (Fin 2)).map g) (Join.edge l 1)
        (mk₂_mem_rim _ _ 0 nofun nofun (fun h ↦ absurd (Join.right.inj h) (by decide))) _ _ _)
      fun k ↦ comp_eq_of_mk₁_eq w (Join.edge k 0) e (hw _ _) hu (hw _ (hk _))
    have hm : ∀ {x y : Join K (Fin 2)} (b : x ⟶ y), ∃ c : partObj f h₀ x ⟶ partObj f h₀ y,
        (∀ hb, c = partMap f h₀ b hb) ∧
        ComposableArrows.mk₁ (π.map c) = w.app (op ⦋1⦌) (ComposableArrows.mk₁ b) ∧
        ∀ {k} (g : .left k ⟶ x), partMap f h₀ g (hk _) ≫ c = partMap f h₀ (g ≫ b) (hk _) := by
      intro x y b
      by_cases hb : ComposableArrows.mk₁ b ∈ (rim K 1).obj (op ⦋1⦌)
      · obtain ⟨l, hl⟩ := id hb
        exact ⟨_, fun _ ↦ rfl, hw b hb, fun g ↦
          partMap_comp f h₀ g b (mk₂_mem_rim g b l nofun (hl 0) (hl 1)) _ _ _⟩
      · obtain rfl : y = .right 1 := obj_last_of_not_mem_rim hb
        rcases x with k | j
        · exact absurd (hk b) hb
        obtain rfl := eq_zero_of_not_mem_rim hb j rfl
        exact ⟨a, fun h ↦ absurd h hb, (congrArg _ hau).trans hu, fun g ↦ hka _⟩
    choose m hm hmw hmk using @hm
    refine finish m hm hmw ?_
    have hid : ∀ x, m (𝟙 x) = 𝟙 _ := fun x ↦ by
      obtain ⟨l, hl⟩ := exists_ne_right (r := 0) x
      exact (hm _ (mk₁_mem_rim _ l hl hl)).trans (partMap_id f h₀ x _)
    rintro (k | i) y z b c
    · exact (congrArg (· ≫ m c) (hm b (hk b))).trans ((hmk c b).trans (hm _ (hk _)).symm)
    rcases y with l | j
    · exact (Join.false_of_right_to_left b).elim
    rcases z with l | j'
    · exact (Join.false_of_right_to_left c).elim
    have hs {i j : Fin 2} (b c : (.right i : Join K (Fin 2)) ⟶ .right j) : b = c :=
      (Join.inclRightFullyFaithful K (Fin 2)).homEquiv.symm.injective (Subsingleton.elim _ _)
    have hij := leOfHom ((Join.inclRightFullyFaithful K (Fin 2)).preimage b)
    have hjj := leOfHom ((Join.inclRightFullyFaithful K (Fin 2)).preimage c)
    obtain rfl | rfl : i = j ∨ j = j' := by lia
    · obtain rfl : b = 𝟙 _ := hs _ _
      rw [hid, Category.id_comp, Category.id_comp]
    · obtain rfl : c = 𝟙 _ := hs _ _
      rw [hid, Category.comp_id, Category.comp_id]
  · have h₁ : ∀ {x y : Join K (Fin (r + 3))} (a : x ⟶ y),
        ComposableArrows.mk₁ a ∈ (rim K (r + 2)).obj (op ⦋1⦌) := fun {x y} a ↦ by
      obtain ⟨l, hx, hy⟩ := exists_ne_right_of_two x y
      exact mk₁_mem_rim a l hx hy
    have hl : ∀ {k : K} {y z : Join K (Fin (r + 3))} (a : .left k ⟶ y) (b : y ⟶ z),
        partMap f h₀ a (h₁ a) ≫ partMap f h₀ b (h₁ b) = partMap f h₀ (a ≫ b) (h₁ _) := by
      intro k y z a b
      obtain ⟨l, hy, hz⟩ := exists_ne_right_of_two y z
      exact partMap_comp f h₀ a b (mk₂_mem_rim a b l nofun hy hz) _ _ _
    refine finish (fun a ↦ partMap f h₀ a (h₁ a)) (fun a ha ↦ rfl) (fun a ↦ hw a _) ?_
    intro x y z a b
    by_cases hab : ComposableArrows.mk₂ a b ∈ (rim K (r + 2)).obj (op ⦋2⦌)
    · exact partMap_comp f h₀ a b hab _ _ _
    rcases x with k | j
    · exact hl a b
    obtain rfl := eq_zero_of_not_mem_rim hab j rfl
    refine h.hom_ext ?_ fun k ↦ ?_
    · exact (π.map_comp _ _).trans (comp_eq_of_mk₁_eq w a b (hw a _) (hw b _) (hw (a ≫ b) _))
    · refine (Category.assoc _ _ _).symm.trans ?_
      exact ((congrArg (· ≫ _) (hl (Join.edge k 0) a)).trans (hl _ b)).trans
        ((partMap_congr f h₀ (Category.assoc _ _ _) _).trans (hl (Join.edge k 0) (a ≫ b)).symm)

end InfinityCat.NerveCone
