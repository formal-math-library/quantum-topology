import Canon.Lemmas.FactorizationHomology.SurfaceSymMon
import Canon.Lemmas.FurtherTheory.DefectTriples.CoCartesianPairs
import Canon.Lemmas.FurtherTheory.IntervalModules.Edges
import Canon.Lemmas.FurtherTheory.IntervalModules.Placement
import Canon.Lemmas.FurtherTheory.SetCentres.Segal

/-!
# Unions of intervals times a point

The product of a family of unions of intervals with one `0`-cube is that family, and the same holds
for morphisms.  So a map to the nerve of a category does not see this product.

## Main results

* `FurtherTheory.SetCentres.cubesProduct_point_comp`
-/

universe w

open CategoryTheory SSet Simplicial Opposite InfinityCat FactorizationHomology ChainFactorization
  MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace FurtherTheory.SetCentres

open CubePairs LittleIntervals

/-- Two rectilinear morphisms of unions of intervals that agree up to the numbers of members and
intervals are equal. -/
theorem mk₁_eq_of_images {A B A' B' : RectFam.{w} 1} {F : A ⟶ B} {F' : A' ⟶ B'} (hA : A' = A)
    (hB : B' = B)
    (h : ∀ (p' : Cubes A'.1) (p : Cubes A.1), (p'.1 : ℕ) = p.1 → (p'.2 : ℕ) = p.2 → ∀ y,
      (pointImage F'.1 (p', y)).map (fun u => ((u.1.1 : ℕ), (u.1.2 : ℕ), u.2)) =
        (pointImage F.1 (p, y)).map fun u => ((u.1.1 : ℕ), (u.1.2 : ℕ), u.2))
    (hi : ∀ (i' : Fin A'.1.card) (i : Fin A.1.card), (i' : ℕ) = i →
      (F'.1.1 i').index.map Fin.val = (F.1.1 i).index.map Fin.val) :
    ComposableArrows.mk₁ F' = ComposableArrows.mk₁ F := by
  subst hA hB
  obtain ⟨m, c, rfl⟩ := RectFam.exists_eq_cubes A'
  obtain ⟨l, r, rfl⟩ := RectFam.exists_eq_cubes B'
  refine congrArg ComposableArrows.mk₁ (hom_ext_imageOf
    (fun i => Option.map_injective Fin.val_injective (hi i i rfl)) fun p y =>
      Option.map_injective (fun u v huv => ?_) (h p p rfl rfl y))
  obtain ⟨h₁, h₂, h₃⟩ : (u.1.1 : ℕ) = v.1.1 ∧ (u.1.2 : ℕ) = v.1.2 ∧ u.2 = v.2 := by
    simpa using huv
  obtain ⟨⟨i, c⟩, y⟩ := u
  obtain ⟨⟨i', c'⟩, y'⟩ := v
  obtain rfl : i = i' := Fin.ext h₁
  obtain rfl : c = c' := Fin.ext h₂
  obtain rfl : y = y' := h₃
  rfl

/-- The product of an embedding of unions of intervals with one of a point in a point is that
embedding, up to the numbers of the intervals. -/
theorem pieceImage_pairPieceEmb {P Q : Piece 1} (h : 1 + 0 = 1) (e : Emb1 P Q) (he : e.IsRect)
    (e' : Emb1 (Sum.inl 1 : Piece 0) (Sum.inl 1)) (he' : e'.IsRect)
    {c' : Fin (cubeCount P * 1)} {c : Fin (cubeCount P)} (hc : (c' : ℕ) = c) (y : Cube 1) :
    (pieceImage (pairPieceEmb h e he e' he') (c', y)).map (fun r => ((r.1 : ℕ), r.2)) =
      (pieceImage e (c, y)).map fun r => ((r.1 : ℕ), r.2) := by
  match P, Q, e, he, c', c, hc with
  | Sum.inr _, _, _, he, _, _, _ => exact he.elim
  | Sum.inl _, Sum.inr _, _, he, _, _, _ => exact he.elim
  | Sum.inl a, Sum.inl b, e, he, c', c, hc =>
    have hs : (finProdFinEquiv.symm c').1 = c := Fin.ext ((Nat.div_one _).trans hc)
    have hl : ∀ z : Cube 1, leftPt h z = z := fun z =>
      Subtype.ext (funext fun i => congrArg z.1 (Subsingleton.elim _ _))
    refine congrArg some (Prod.ext ?_ ((hl _).symm.trans ((leftPt_joinRect h _ _ y).trans ?_)))
    · refine Eq.trans ?_ (congrArg (fun p : Fin b × Cube 1 => (p.1 : ℕ))
        (map_eq_rectPart e he c y)).symm
      refine (finProdFinEquiv_apply_val _).trans ?_
      change (rectTarget e' _ : ℕ) + 1 * (rectTarget e (finProdFinEquiv.symm c').1 : ℕ) = _
      rw [Fin.val_eq_zero, zero_add, one_mul]
      exact congrArg (fun d : Fin a => (rectTarget e d : ℕ)) hs
    · refine Eq.trans ?_ (congrArg Prod.snd (map_eq_rectPart e he c y)).symm
      exact congrArg₂ (fun (d : Fin a) z => (rectPart e he d).apply z) hs (hl y)

/-- The family of unions of `0`-cubes with one member, one cube. -/
abbrev onePoint : RectFam.{w} 0 :=
  RectFam.cubes fun _ : Fin 1 => 1

/-- The product of a family of unions of intervals with one `0`-cube. -/
def timesPoint (A : RectFam.{w} 1) : RectFam.{w} 1 :=
  ⟨pairFam 1 A.1 onePoint.{w}.1, fun _ => IsRectPair.id _⟩

/-- The product with one `0`-cube has the same members with the same numbers of intervals. -/
theorem timesPoint_eq (A : RectFam.{w} 1) : timesPoint A = A := by
  obtain ⟨⟨⟨m⟩, P⟩, hA⟩ := A
  have hP : ∀ Q : Piece 1, (Emb1.id Q).IsRect → Sum.inl (cubeCount Q * 1) = Q := by
    rintro (a | M) h
    · exact congrArg Sum.inl (mul_one a)
    · exact h.elim
  have key : ∀ {a b : ℕ} (hab : a = b) {P : Fin a → Piece 1} {Q : Fin b → Piece 1},
      (∀ i, P i = Q (i.cast hab)) → (FrFam.of P : FrFam.{w} 1) = FrFam.of Q := by
    rintro a _ rfl P Q h
    exact congrArg _ (funext h)
  exact Subtype.ext (key (mul_one m) fun z => (hP _ (hA _)).trans
    (congrArg P (Fin.ext (Nat.div_one _))))

variable {A B : RectFam.{w} 1}

/-- The product of a morphism of families of unions of intervals with one `0`-cube. -/
def timesPointHom (h : 1 + 0 = 1) (F : A ⟶ B) : timesPoint A ⟶ timesPoint B :=
  ⟨pairHom h F.1 F.2 (𝟙 onePoint.{w}.1) onePoint.{w}.2, isRectilinear_pairHom h _ _ _ _⟩

/-- The number of the image of a member under a product with one `0`-cube. -/
theorem map_pairIndex_point (F : A ⟶ B) {z : Fin (A.1.card * 1)} {i : Fin A.1.card}
    (hz : (z : ℕ) = i) :
    (pairIndex F.1 (𝟙 onePoint.{w}.1) z).map Fin.val = (F.1.1 i).index.map Fin.val := by
  obtain rfl : (finProdFinEquiv.symm z).1 = i := Fin.ext ((Nat.div_one _).trans hz)
  change Option.map _ (Option.bind (F.1.1 (finProdFinEquiv.symm z).1).index fun i =>
    Option.map (fun j : Fin 1 => finProdFinEquiv (i, j)) (some _)) = _
  rcases (F.1.1 (finProdFinEquiv.symm z).1).index with _ | j
  · rfl
  · refine congrArg some ((finProdFinEquiv_apply_val _).trans ?_)
    rw [Fin.val_eq_zero, zero_add, one_mul]

/-- The product of a morphism with one `0`-cube is that morphism. -/
theorem mk₁_timesPointHom (h : 1 + 0 = 1) (F : A ⟶ B) :
    ComposableArrows.mk₁ (timesPointHom h F) = ComposableArrows.mk₁ F := by
  have hi : ∀ (z : Fin (A.1.card * 1)) (i : Fin A.1.card), (z : ℕ) = i →
      ((timesPointHom h F).1.1 z).index.map Fin.val = (F.1.1 i).index.map Fin.val := fun z i hz =>
    (congrArg (Option.map Fin.val) (congrFun (index_pairHom h F.1 F.2
      (𝟙 onePoint.{w}.1) onePoint.{w}.2) z)).trans
      (map_pairIndex_point F hz)
  refine mk₁_eq_of_images (timesPoint_eq A) (timesPoint_eq B) (fun p' p h₁ h₂ y => ?_) hi
  obtain ⟨z, c'⟩ := p'
  obtain ⟨i, c⟩ := p
  obtain rfl : (finProdFinEquiv.symm z).1 = i := Fin.ext ((Nat.div_one _).trans h₁)
  change Option.map _ (slotImage (Y := (timesPoint B).1) (FrFam.Slot.ofOption
    (Y := (timesPoint B).1) (pairIndex F.1 (𝟙 onePoint.{w}.1) z)
      (pairData h F.1 F.2 (𝟙 onePoint.{w}.1) onePoint.{w}.2 z)) (c', y)) =
    Option.map _ (slotImage (F.1.1 (finProdFinEquiv.symm z).1) (c, y))
  rcases hz : pairIndex F.1 (𝟙 onePoint.{w}.1) z with _ | z'
  · have h0 := map_pairIndex_point F h₁
    rw [hz] at h0
    rcases hs : F.1.1 (finProdFinEquiv.symm z).1 with u | s
    · rfl
    · rw [hs] at h0
      exact (Option.some_ne_none _ h0.symm).elim
  · obtain ⟨hx, hy⟩ := pairIndex_eq_some hz
    have hv : (z' : ℕ) = (finProdFinEquiv.symm z').1 := (Nat.div_one _).symm
    refine (congrArg (fun s => Option.map _ (slotImage s (c', y)))
      (FrFam.Slot.ofOption_some_of_eq_some (Y := (timesPoint B).1)
        (pairData_eq h F.2 onePoint.{w}.2 hx hy))).trans (Eq.trans ?_
      (congrArg (fun s => Option.map _ (slotImage s (c, y))) (eq_slotEmb _ hx)).symm)
    have himg : ∀ {P : Piece 1} {Y : FrFam.{w} 1} (j : Fin Y.card) (e : Emb1 P (Y.piece j))
        (x : Fin (cubeCount P) × Cube 1),
        (slotImage (Sum.inr ⟨j, e⟩ : FrFam.Slot P Y) x).map
          (fun u => ((u.1.1 : ℕ), (u.1.2 : ℕ), u.2)) =
            (pieceImage e x).map fun r => ((j : ℕ), (r.1 : ℕ), r.2) := fun j e x =>
      Option.map_map _ _ _
    refine (himg (Y := (timesPoint B).1) _ _ _).trans (Eq.trans ?_ (himg _ _ _).symm)
    have key := congrArg (Option.map (Prod.mk (z' : ℕ))) (pieceImage_pairPieceEmb h _
      (isRect_slotEmb (F.2 _) hx) _ (isRect_slotEmb (onePoint.{w}.2 _) hy) h₂ y)
    refine ((Option.map_map _ _ _).symm.trans key).trans ((Option.map_map _ _ _).trans ?_)
    exact Option.map_congr fun r _ => Prod.ext hv rfl

/-- On edges the product of unions of intervals with one `0`-cube is the identity. -/
theorem cubesProduct_point_app_edge (e : (cubeFamilies.{w} 1 : SSet.{w}) _⦋1⦌) :
    (lift (𝟙 (cubeFamilies.{w} 1 : SSet.{w})) (SSet.const (cubesVertex fun _ : Fin 1 => 1)) ≫
      cubesProduct (Nat.add_comm 1 0)).app (op ⦋1⦌) e = e := by
  obtain ⟨A, B, F, hm, rfl⟩ := exists_eq_edge e
  have hm' : (FrOp.ofNerve 0).app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 onePoint.{w}.1)) ∈
      (cubeFamilies.{w} 0).obj (op ⦋1⦌) :=
    edge_mem_cubeFamilies _ (fun i => ⟨1, rfl⟩) (fun i => ⟨1, rfl⟩) onePoint.{w}.2
  have hσ : (cubeFamilies.{w} 0 : SSet.{w}).σ 0 (cubesVertex fun _ : Fin 1 => 1) =
      edgeOf (𝟙 onePoint.{w}.1) hm' :=
    Subtype.ext ((σ_naturality_apply (FrOp.ofNerve.{w} 0) 0
      (ComposableArrows.mk₀ onePoint.{w}.1)).symm.trans (congrArg _ (nerve.σ₀_mk₀_eq _)))
  have hc : (SSet.const (cubesVertex fun _ : Fin 1 => 1) :
      (cubeFamilies.{w} 1 : SSet.{w}) ⟶ (cubeFamilies.{w} 0 : SSet.{w})).app (op ⦋1⦌)
        (edgeOf F.1 hm) = edgeOf _ hm' :=
    (congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => (cubeFamilies.{w} 0 : SSet.{w}).map θ.op _)
      (Subsingleton.elim _ _)).trans hσ
  refine Subtype.ext ((congrArg (fun v => ((cubesProduct (Nat.add_comm 1 0)).app (op ⦋1⦌)
    (edgeOf F.1 hm, v)).1) hc).trans ((cubesProduct_app_edge (Nat.add_comm 1 0) F.1 F.2 hm
      (𝟙 onePoint.{w}.1) onePoint.{w}.2 hm').trans ?_))
  have key := congrArg (fun x => ((rectNerve.{w} 1).app (op ⦋1⦌) x).1)
    (mk₁_timesPointHom (Nat.add_comm 1 0) F)
  exact (RectFam.nerveMap_app_edge (timesPointHom (Nat.add_comm 1 0) F)).symm.trans
    (key.trans (RectFam.nerveMap_app_edge F))

/-- **A map from the unions of intervals to the nerve of a category does not see the product with
one `0`-cube.** -/
theorem cubesProduct_point_comp {D : Type w} [Category.{0} D]
    (G : (cubeFamilies.{w} 1 : SSet.{w}) ⟶ nerve D) :
    lift (𝟙 (cubeFamilies.{w} 1 : SSet.{w})) (SSet.const (cubesVertex fun _ : Fin 1 => 1)) ≫
      cubesProduct (Nat.add_comm 1 0) ≫ G = G :=
  eq_of_edges fun e => congrArg (G.app (op ⦋1⦌)) (cubesProduct_point_app_edge e)

end FurtherTheory.SetCentres

end
