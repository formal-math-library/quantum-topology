import Canon.Lemmas.InfinityCat.DerivedCategory.Edges
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.DiagramLegs
import Canon.Lemmas.InfinityCat.RightComplete.Telescope

/-!
# The telescope of a diagram on the adjacent integers

A diagram in the differential graded nerve of chain complexes on the chains of adjacent integers
is a sequence of chain maps.  Its telescope, with the legs of the vertices and the homotopies of
the edges, is a cocone universal for every class of objects.

## Main definitions and results

* `InfinityCat.RightCompleteness.sequenceStep`, `InfinityCat.RightCompleteness.apexComplex`,
  `InfinityCat.RightCompleteness.vertexLeg`.
* `InfinityCat.RightCompleteness.exists_telescopeCocone`: the universal cocone.
-/

universe w v u

open CategoryTheory Limits Simplicial Opposite SSet CochainComplex.HomComplex

noncomputable section

namespace InfinityCat.RightCompleteness

open EnrichedDGCategory DGNerve DerivedRectification

/-- The term of a chain at a position, as an integer. -/
def levelOf {a : ℕ} (κ : (adjacentChains.{w} : SSet.{w}) _⦋a⦌) (i : Fin (a + 1)) : ℤ :=
  ((κ.1 : ComposableArrows Level.{w} a).obj i).down

/-- An integer as a chain. -/
def levelVertex (k : ℤ) : (adjacentChains.{w} : SSet.{w}) _⦋0⦌ :=
  ⟨nerveEquiv.symm ⟨k⟩, (by omega : k ≤ k + 1)⟩

/-- Two adjacent integers as a chain. -/
def levelEdge (k : ℤ) : (adjacentChains.{w} : SSet.{w}) _⦋1⦌ :=
  ⟨ComposableArrows.mk₁ (homOfLE (show (⟨k⟩ : Level.{w}) ≤ ⟨k + 1⟩ from
    ULift.up_le.2 (by omega : k ≤ k + 1))), le_refl (k + 1)⟩

/-- Every vertex is that of its integer. -/
theorem eq_levelVertex (κ : (adjacentChains.{w} : SSet.{w}) _⦋0⦌) :
    κ = levelVertex (levelOf κ 0) :=
  Subtype.ext (ComposableArrows.ext₀ rfl)

/-- An edge between two integers joins one to the next. -/
theorem eq_levelEdge (κ : (adjacentChains.{w} : SSet.{w}) _⦋1⦌)
    (h : levelOf κ 0 ≠ levelOf κ 1) : κ = levelEdge (levelOf κ 0) := by
  have hle : levelOf κ 0 ≤ levelOf κ 1 :=
    ULift.down_le.2 ((κ.1 : ComposableArrows Level.{w} 1).monotone (Fin.zero_le _))
  have hub : levelOf κ 1 ≤ levelOf κ 0 + 1 := κ.2
  exact Subtype.ext (ComposableArrows.ext₁ rfl (ULift.ext _ _ (show levelOf κ 1 = levelOf κ 0 + 1
    by omega)) (Subsingleton.elim _ _))

/-- An edge is degenerate exactly if its ends agree. -/
theorem mem_degenerate_one_iff (κ : (adjacentChains.{w} : SSet.{w}) _⦋1⦌) :
    κ ∈ (adjacentChains.{w} : SSet.{w}).degenerate 1 ↔ levelOf κ 0 = levelOf κ 1 := by
  refine (Subcomplex.mem_degenerate_iff (A := adjacentChains) κ).trans ?_
  rw [SSet.mem_degenerate_iff_notMem_nonDegenerate,
    PartialOrder.mem_nerve_nonDegenerate_iff_strictMono, Fin.strictMono_iff_lt_succ]
  have hle : levelOf κ 0 ≤ levelOf κ 1 :=
    ULift.down_le.2 ((κ.1 : ComposableArrows Level.{w} 1).monotone (Fin.zero_le _))
  constructor
  · intro h
    by_contra hne
    refine h fun i ↦ ?_
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact ULift.down_lt.1 (lt_of_le_of_ne hle hne)
  · exact fun h hs ↦ (ULift.down_lt.2 (hs 0)).ne h

/-- The simplices of dimension at least two are degenerate. -/
theorem mem_degenerate_add_two {a : ℕ} (κ : (adjacentChains.{w} : SSet.{w}) _⦋a + 2⦌) :
    κ ∈ (adjacentChains.{w} : SSet.{w}).degenerate (a + 2) := by
  refine (Subcomplex.mem_degenerate_iff (A := adjacentChains) κ).2 ?_
  rw [SSet.mem_degenerate_iff_notMem_nonDegenerate,
    PartialOrder.mem_nerve_nonDegenerate_iff_strictMono]
  intro hs
  have h₁ := ULift.down_lt.2 (hs (show (0 : Fin (a + 3)) < 1 by simp))
  have h₂ := ULift.down_lt.2 (hs (show (1 : Fin (a + 3)) < Fin.last _ by simp [Fin.lt_def]))
  have h₃ : ((κ.1 : ComposableArrows Level.{w} (a + 2)).obj (Fin.last (a + 2))).down ≤
    ((κ.1 : ComposableArrows Level.{w} (a + 2)).obj 0).down + 1 := κ.2
  omega

variable {A : Type u} [Category.{v} A] [Abelian A]
  (q : (adjacentChains.{max u v} : SSet.{max u v}) ⟶ dgNerve ℤ (ChainComplex A ℤ))

/-- The complex at an integer. -/
def termAt (k : ℤ) : ChainComplex A ℤ :=
  Simplex.obj (q.app (op ⦋0⦌) (levelVertex k)) 0

/-- The vertices of the values of the diagram are the complexes at the integers. -/
theorem obj_app {a : ℕ} (κ : (adjacentChains.{max u v} : SSet.{max u v}) _⦋a⦌) (i : Fin (a + 1)) :
    Simplex.obj (q.app (op ⦋a⦌) κ) i = termAt q (levelOf κ i) := by
  have e : (adjacentChains.{max u v} : SSet.{max u v}).map
      (SimplexCategory.const ⦋0⦌ ⦋a⦌ i).op κ = levelVertex (levelOf κ i) :=
    eq_levelVertex _
  rw [termAt, ← e, NatTrans.naturality_apply]
  rfl

/-- The chain map of an edge of the nerve. -/
def edgeChainMap (x : Simplex ℤ (ChainComplex A ℤ) 1) :
    reindexUp A (x.obj 0) ⟶ reindexUp A (x.obj 1) :=
  Cocycle.homOf (Cocycle.mk (x.edgeCycle 0 1 (Fin.zero_le _)).1 1 (by omega)
    (LinearMap.mem_ker.1 (x.edgeCycle 0 1 (Fin.zero_le _)).2))

/-- The value of an edge is its chain map. -/
theorem rawValue_eq_ofHom_edgeChainMap (x : Simplex ℤ (ChainComplex A ℤ) 1) :
    x.rawValue 0 0 1 Fin.elim0 = (Cochain.ofHom (edgeChainMap x) : Cochain _ _ 0) := by
  rw [edgeChainMap, Cocycle.cochain_ofHom_homOf_eq_coe]
  exact Simplex.rawValue_eq _ isChain_zero_one

/-- The chain map from one term to the next. -/
def sequenceStep (k : ℤ) : reindexUp A (termAt q k) ⟶ reindexUp A (termAt q (k + 1)) :=
  eqToHom (congrArg (reindexUp A) (obj_app q (levelEdge k) 0).symm) ≫
    edgeChainMap (q.app (op ⦋1⦌) (levelEdge k)) ≫
      eqToHom (congrArg (reindexUp A) (obj_app q (levelEdge k) 1))

/-- A chain map moved along equal objects is the same cochain. -/
theorem ofHom_heq {M M' N N' : ChainComplex A ℤ} (h : M = M') (h' : N = N')
    (φ : reindexUp A M ⟶ reindexUp A N) : HEq (Cochain.ofHom φ) (Cochain.ofHom
      (eqToHom (congrArg (reindexUp A) h.symm) ≫ φ ≫ eqToHom (congrArg (reindexUp A) h'))) := by
  subst h h'
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

variable [Limits.HasColimitsOfShape (Discrete Level.{w}) A]

/-- The telescope as a chain complex. -/
def apexComplex : ChainComplex A ℤ :=
  (ChainComplex.cochainComplexEquivalence A).inverse.obj (telescope.{w} (sequenceStep q))

/-- Reindexed, it is the telescope. -/
def apexIso : reindexUp A (apexComplex.{w} q) ≅ telescope.{w} (sequenceStep q) :=
  (ChainComplex.cochainComplexEquivalence A).counitIso.app _

/-- The leg of an integer. -/
def vertexLeg (k : ℤ) : reindexUp A (termAt q k) ⟶ reindexUp A (apexComplex.{w} q) :=
  toTelescope (sequenceStep q) k ≫ (apexIso q).inv

/-- The leg of two adjacent integers. -/
def edgeLeg (k : ℤ) : Cochain (reindexUp A (termAt q k)) (reindexUp A (apexComplex.{w} q)) (-1) :=
  -(betweenLeg (sequenceStep q) k).comp (Cochain.ofHom (apexIso q).inv) (add_zero _)

/-- The legs of adjacent integers differ by the differential of the leg between them. -/
theorem δ_edgeLeg (k : ℤ) : δ (-1) 0 (edgeLeg.{w} q k) =
    -(Cochain.ofHom (vertexLeg q k) - (Cochain.ofHom (sequenceStep q k)).comp
      (Cochain.ofHom (vertexLeg q (k + 1))) (zero_add 0)) := by
  rw [edgeLeg, δ_neg, δ_comp_ofHom, δ_betweenLeg, Cochain.sub_comp, ← Cochain.ofHom_comp,
    ← Cochain.ofHom_comp, ← Cochain.ofHom_comp, Category.assoc]
  rfl

/-- The legs at all simplices. -/
def legs : ∀ (a : ℕ) (κ : (adjacentChains.{max u v} : SSet.{max u v}) _⦋a⦌),
    (hom (k := ℤ) (Simplex.obj (q.app (op ⦋a⦌) κ) 0) (apexComplex.{w} q)).X (a : ℤ) :=
  fun a ↦ match a with
  | 0 => fun κ ↦
    cast (congrArg (fun M ↦ ((hom (k := ℤ) M (apexComplex.{w} q)).X ((0 : ℕ) : ℤ) : Type v))
      (obj_app q κ 0).symm) (Cochain.ofHom (vertexLeg q (levelOf κ 0)) : Cochain _ _ 0)
  | 1 => fun κ ↦ if levelOf κ 0 = levelOf κ 1 then 0 else
    cast (congrArg (fun M ↦ ((hom (k := ℤ) M (apexComplex.{w} q)).X ((1 : ℕ) : ℤ) : Type v))
      (obj_app q κ 0).symm) (edgeLeg q (levelOf κ 0))
  | _ + 2 => fun _ ↦ 0

/-- The leg at a vertex is that of its integer. -/
theorem legs_zero_heq (κ : (adjacentChains.{max u v} : SSet.{max u v}) _⦋0⦌) :
    HEq (legs.{w} q 0 κ) (Cochain.ofHom (vertexLeg.{w} q (levelOf κ 0)) : Cochain _ _ 0) := by
  unfold legs
  exact cast_heq _ _

/-- The legs vanish on the degenerate simplices. -/
theorem legs_degenerate (a : ℕ) (κ : (adjacentChains.{max u v} : SSet.{max u v}) _⦋a⦌)
    (h : κ ∈ (adjacentChains.{max u v} : SSet.{max u v}).degenerate a) : legs.{w} q a κ = 0 := by
  match a, κ with
  | 0, κ => simp [SSet.degenerate_zero] at h
  | 1, κ => exact if_pos ((mem_degenerate_one_iff κ).1 h)
  | a + 2, _ => rfl

/-- The equation of a leg at a vertex, from representatives. -/
theorem boundaryEq_zero_of_heq {k : Type} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]
    {X : Fin (0 + 1 + 1) → C}
    {g : ∀ (m : ℕ) (i j : Fin (0 + 1 + 1)), (Fin m → Fin (0 + 1 + 1)) →
      (hom (k := k) (X i) (X j)).X (m : ℤ)}
    {U V : C} (hU : X 0 = U) (hV : X (Fin.last _) = V)
    {l : (hom (k := k) U V).X ((0 : ℕ) : ℤ)} (hl : HEq (g 0 0 (Fin.last _) (midChain 0)) l)
    (hd : ((hom (k := k) U V).d ((0 : ℕ) : ℤ) (-1)).hom l = 0) :
    BoundaryEq g 0 0 (Fin.last _) (midChain 0) := by
  subst hU hV
  obtain rfl := eq_of_heq hl
  exact hd

/-- The equation of a leg at an edge, from representatives. -/
theorem boundaryEq_one_of_heq {k : Type} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]
    {X : Fin (1 + 1 + 1) → C}
    {g : ∀ (m : ℕ) (i j : Fin (1 + 1 + 1)), (Fin m → Fin (1 + 1 + 1)) →
      (hom (k := k) (X i) (X j)).X (m : ℤ)}
    {U V W : C} (hU : X 0 = U) (hV : X 1 = V) (hW : X (Fin.last _) = W)
    {h : (hom (k := k) U W).X ((1 : ℕ) : ℤ)} {a : (hom (k := k) U W).X ((0 : ℕ) : ℤ)}
    {b : (hom (k := k) V W).X ((0 : ℕ) : ℤ)} {s : (hom (k := k) U V).X ((0 : ℕ) : ℤ)}
    (hh : HEq (g 1 0 (Fin.last _) (midChain 1)) h) (ha : HEq (g 0 0 (Fin.last _) Fin.elim0) a)
    (hb : HEq (g 0 1 (Fin.last _) Fin.elim0) b) (hs : HEq (g 0 0 1 Fin.elim0) s)
    (hd : ((hom (k := k) U W).d ((1 : ℕ) : ℤ) ((0 : ℕ) : ℤ)).hom h =
      -(a - comp (k := k) ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) rfl b s)) :
    BoundaryEq g 1 0 (Fin.last _) (midChain 1) := by
  subst hU hV hW
  obtain rfl := eq_of_heq hh
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  obtain rfl := eq_of_heq hs
  refine hd.trans ?_
  rw [rhs, Fin.sum_univ_one]
  change _ = (((1 : ℕ) : ℤ).negOnePow) • _
  rw [Nat.cast_one, Int.negOnePow_one, Units.neg_smul, one_smul]
  refine congrArg (- ·) (congrArg₂ (· - ·)
    (congrArg (g 0 0 (Fin.last _)) (funext fun t ↦ t.elim0)) ?_)
  exact congrArg₂ (fun u l ↦ comp (k := k) ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) rfl u l)
    (congrArg (g 0 1 (Fin.last _)) (funext fun t ↦ t.elim0))
    (congrArg (g 0 0 1) (funext fun t ↦ t.elim0))

/-- Composites of corresponding morphisms correspond. -/
theorem comp_heq {k : Type} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]
    {U U' V W : C} (hU : U = U') {p r n : ℤ} (h : p + r = n) (ψ : (hom (k := k) V W).X p)
    {x : (hom (k := k) U V).X r} {x' : (hom (k := k) U' V).X r} (hx : HEq x x') :
    HEq (comp (k := k) p r n h ψ x) (comp (k := k) p r n h ψ x') := by
  subst hU
  obtain rfl := eq_of_heq hx
  rfl

/-- A morphism corresponding to zero is zero. -/
theorem eq_zero_of_heq {k : Type} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]
    {U U' V V' : C} (hU : U = U') (hV : V = V') {n : ℤ} {x : (hom (k := k) U V).X n}
    {x' : (hom (k := k) U' V').X n} (hx : HEq x x') (h : x' = 0) : x = 0 := by
  subst hU hV
  exact (eq_of_heq hx).trans h

/-- A vanishing composite vanishes on a corresponding morphism. -/
theorem comp_eq_zero_of_heq {k : Type} [CommRing k] {C : Type u} [EnrichedDGCategory.{v} k C]
    {U U' V W : C} (hU : U = U') {p r n : ℤ} (h : p + r = n) (ψ : (hom (k := k) V W).X p)
    {x : (hom (k := k) U V).X r} {x' : (hom (k := k) U' V).X r} (hx : HEq x x')
    (h₀ : comp (k := k) p r n h ψ x = 0) : comp (k := k) p r n h ψ x' = 0 := by
  subst hU
  obtain rfl := eq_of_heq hx
  exact h₀

/-- The values of the legs satisfy their equations. -/
theorem boundaryEq_legs : ∀ (a : ℕ) (κ : (adjacentChains.{max u v} : SSet.{max u v}) _⦋a⦌),
    BoundaryEq (coneValue q (legs.{w} q) κ) a 0 (Fin.last _) (midChain a) := by
  have hdeg := legs_degenerate.{w} q
  rintro (_ | a) κ
  · refine boundaryEq_zero_of_heq ((topObj_castSucc _ _ 0).trans (obj_app q κ 0)) (topObj_last _ _)
      ((coneValue_midChain κ).trans (cast_heq _ _)) ?_
    exact δ_ofHom _
  by_cases hκ : κ ∈ (adjacentChains.{max u v} : SSet.{max u v}).degenerate (a + 1)
  · show _ = rhs _ a _ _ _
    rw [rhs_coneValue_eq_zero hdeg κ hκ, eq_zero_of_heq (topObj_castSucc _ _ 0) (topObj_last _ _)
      (coneValue_midChain κ) (hdeg _ κ hκ)]
    exact map_zero _
  obtain _ | a := a
  swap
  · exact absurd (mem_degenerate_add_two κ) hκ
  rw [mem_degenerate_one_iff] at hκ
  obtain ⟨k, rfl⟩ : ∃ k, κ = levelEdge k := ⟨_, eq_levelEdge κ hκ⟩
  have hf : ∀ i : Fin 2, tupleFace (levelEdge.{max u v} k) i Fin.elim0 (fun t ↦ t.elim0)
      (fun t ↦ t.elim0) = levelVertex (levelOf (levelEdge.{max u v} k) i) := fun i ↦ eq_levelVertex _
  have hv : ∀ i : Fin 2, HEq (coneValue q (legs.{w} q) (levelEdge k) 0 i.castSucc (Fin.last _)
      Fin.elim0) (Cochain.ofHom (vertexLeg q (levelOf (levelEdge.{max u v} k) i)) :
        Cochain _ _ 0) := fun i ↦ by
    rw [show (Fin.elim0 : Fin 0 → Fin (1 + 1 + 1)) = Fin.castSucc ∘ Fin.elim0 from
      funext fun t ↦ t.elim0]
    refine (coneValue_last _ i Fin.elim0 (fun t ↦ t.elim0) fun t ↦ t.elim0).trans ?_
    rw [hf]
    exact legs_zero_heq q _
  refine boundaryEq_one_of_heq ((topObj_castSucc _ _ 0).trans (obj_app q _ 0))
    ((topObj_castSucc _ _ 1).trans (obj_app q _ 1)) (topObj_last _ _)
    (h := edgeLeg q k) (s := (Cochain.ofHom (sequenceStep q k) : Cochain _ _ 0))
    ((coneValue_midChain _).trans ?_) (hv 0) (hv 1) ?_ ?_
  · exact (heq_of_eq (if_neg hκ)).trans (cast_heq _ _)
  · rw [show (Fin.elim0 : Fin 0 → Fin (1 + 1 + 1)) = Fin.castSucc ∘ Fin.elim0 from
      funext fun t ↦ t.elim0]
    refine (coneValue_castSucc _ 0 1 Fin.elim0).trans ?_
    refine (heq_of_eq (rawValue_eq_ofHom_edgeChainMap _)).trans ?_
    exact ofHom_heq (obj_app q (levelEdge k) 0) (obj_app q (levelEdge k) 1) _
  · exact δ_edgeLeg q k

/-- **The telescope is a universal cocone.** -/
theorem exists_telescopeCocone (P : Set (ChainComplex A ℤ)) :
    ∃ c : TopCocone q (apexComplex.{w} q), c.IsUniversal P ∧
      ∀ k, HEq (c.leg (levelVertex k)) (Cochain.ofHom (vertexLeg.{w} q k) : Cochain _ _ 0) := by
  obtain ⟨c, hc⟩ := exists_topCocone (legs_degenerate.{w} q) (boundaryEq_legs q)
  have hobj : ∀ {a : ℕ} (κ : (adjacentChains.{max u v} : SSet.{max u v}) _⦋a⦌),
      (c.simplex κ).obj 0 = termAt q (levelOf κ 0) := fun κ ↦
    (congrArg (fun x ↦ Simplex.obj x 0) (c.map_castSucc κ)).trans (obj_app q κ 0)
  have hc₀ : ∀ k, HEq (c.leg (levelVertex k))
      (Cochain.ofHom (vertexLeg.{w} q k) : Cochain _ _ 0) := fun k ↦
    (hc 0 _).trans (legs_zero_heq q _)
  have hc₁ : ∀ k, HEq (c.leg (levelEdge k)) (edgeLeg.{w} q k) := fun k ↦
    (hc 1 _).trans ((heq_of_eq (if_neg fun h ↦ absurd h (show k ≠ k + 1 by omega))).trans
      (cast_heq _ _))
  have hid : (Cochain.ofHom (apexIso.{w} q).hom).comp
      (Cochain.ofHom (apexIso q).inv) (zero_add 0) = Cochain.ofHom (𝟙 _) := by
    rw [← Cochain.ofHom_comp, Iso.hom_inv_id]
  refine ⟨c, ⟨fun {V} _ r ψ h ↦ ?_, fun {V} _ r φ hφ ↦ ?_⟩, hc₀⟩
  · obtain ⟨ψ, rfl⟩ : ∃ ψc : Cochain (reindexUp A (apexComplex.{w} q)) (reindexUp A V) (-r),
      ψc = ψ := ⟨ψ, rfl⟩
    let ψ' : Cochain (telescope.{w} (sequenceStep q)) (reindexUp A V) (-r) :=
      (Cochain.ofHom (apexIso q).inv).comp ψ (zero_add _)
    have hψ' : ψ' = 0 := by
      refine telescope_ext (sequenceStep q) (n' := -(r + 1)) (by omega) (fun k ↦ ?_) fun k ↦ ?_
      · dsimp only [ψ']
        rw [← Cochain.comp_assoc_of_first_is_zero_cochain, ← Cochain.ofHom_comp]
        exact comp_eq_zero_of_heq (hobj (levelVertex k)) _ _ (hc₀ k)
          (h 0 (levelVertex k) r (add_zero r))
      · dsimp only [ψ']
        rw [← Cochain.comp_assoc _ _ _ (add_zero (-1)) (zero_add (-r)) (by omega)]
        have h' := comp_eq_zero_of_heq (hobj (levelEdge k)) _ _ (hc₁ k)
          (h 1 (levelEdge k) (r + 1) rfl)
        change (edgeLeg q k).comp ψ (show -1 + -r = -(r + 1) by omega) = 0 at h'
        rw [edgeLeg, Cochain.neg_comp, neg_eq_zero] at h'
        exact h'
    rw [← Cochain.id_comp ψ, ← hid]
    refine (Cochain.comp_assoc_of_first_is_zero_cochain _ _ _ _).trans ?_
    exact (congrArg ((Cochain.ofHom (apexIso q).hom).comp · (zero_add (-r))) hψ').trans
      (Cochain.comp_zero _ _)
  · let φ₀ : ∀ k, Cochain (reindexUp A (termAt q k)) (reindexUp A V) (-(r : ℤ)) := fun k ↦
      cast (congrArg (fun M ↦ ((hom (k := ℤ) M V).X ((r + 0 : ℕ) : ℤ) : Type v))
        (hobj (levelVertex k))) (φ 0 (levelVertex k))
    let φ₁ : ∀ k, Cochain (reindexUp A (termAt q k)) (reindexUp A V) (-((r + 1 : ℕ) : ℤ)) :=
      fun k ↦ -cast (congrArg (fun M ↦ ((hom (k := ℤ) M V).X ((r + 1 : ℕ) : ℤ) : Type v))
        (hobj (levelEdge k))) (φ 1 (levelEdge k))
    obtain ⟨ψ', hψ₀, hψ₁⟩ := exists_telescope_desc (sequenceStep q) (V := reindexUp A V)
      (n := -(r : ℤ)) (n' := -((r + 1 : ℕ) : ℤ)) (by omega) φ₀ φ₁
    refine ⟨(Cochain.ofHom (apexIso q).hom).comp ψ' (zero_add _), fun a κ ↦ ?_⟩
    by_cases hκ : κ ∈ (adjacentChains.{max u v} : SSet.{max u v}).degenerate a
    · rw [hφ a κ hκ]
      have : c.leg κ = 0 := eq_zero_of_heq (congrArg (fun x ↦ Simplex.obj x 0) (c.map_castSucc κ)) rfl
        (hc a κ) (legs_degenerate q a κ hκ)
      rw [this, map_zero]
    match a, κ, hκ with
    | 0, κ, _ =>
      obtain ⟨k, rfl⟩ : ∃ k, κ = levelVertex k := ⟨_, eq_levelVertex κ⟩
      refine eq_of_heq ((comp_heq (hobj (levelVertex k)) _ _ (hc₀ k)).trans ?_)
      refine HEq.trans (b := φ₀ k) (heq_of_eq ?_) (cast_heq _ _)
      change (Cochain.ofHom (vertexLeg q k)).comp
        ((Cochain.ofHom (apexIso q).hom).comp ψ' (zero_add (-(r : ℤ)))) (zero_add (-(r : ℤ))) = φ₀ k
      rw [← Cochain.comp_assoc_of_first_is_zero_cochain, ← Cochain.ofHom_comp, vertexLeg,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact hψ₀ k
    | 1, κ, hκ =>
      rw [mem_degenerate_one_iff] at hκ
      obtain ⟨k, rfl⟩ : ∃ k, κ = levelEdge k := ⟨_, eq_levelEdge κ hκ⟩
      refine eq_of_heq ((comp_heq (hobj (levelEdge k)) _ _ (hc₁ k)).trans ?_)
      refine HEq.trans (b := -φ₁ k) (heq_of_eq ?_) ((heq_of_eq (neg_neg _)).trans (cast_heq _ _))
      change (edgeLeg q k).comp ((Cochain.ofHom (apexIso q).hom).comp ψ' (zero_add (-(r : ℤ))))
        (show -1 + -(r : ℤ) = -((r + 1 : ℕ) : ℤ) by omega) = _
      rw [edgeLeg, Cochain.neg_comp, ← Cochain.comp_assoc _ _ _ (add_zero (-1)) (zero_add (-(r : ℤ)))
          (by omega), Cochain.comp_assoc _ _ _ (add_zero (-1)) (zero_add 0) (by omega),
        ← Cochain.ofHom_comp, Iso.inv_hom_id, Cochain.comp_id, hψ₁ k]
    | a + 2, κ, hκ => exact absurd (mem_degenerate_add_two κ) hκ

end InfinityCat.RightCompleteness
