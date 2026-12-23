/-
The cylinder state sum of a pointed category and the classes on which it does not vanish.
-/
import Canon.Lemmas.CraneYetter.TrivialBraidingCylinder
import Canon.Lemmas.FurtherTheory.CraneYetter.CrossingGauge
import Canon.Lemmas.FurtherTheory.CraneYetter.CycleAlternation

/-!
# The image of the cylinder of a pointed category as classes of cocycles

For a bicharacter `b` on the additive group of a finite field the states of a triangulation are
its 2-cocycles.  A state is unseen by the gauge changes when every closed labelling of the edges
has the factor `1` at it.  The image of the state sum of every oriented cylinder has one dimension
for every class of such states.

## Main definitions

* `FurtherTheory.CraneYetter.IsGaugeTrivial`: the states unseen by closed labellings of edges.
* `FurtherTheory.CraneYetter.classOf`: the class of a state modulo coboundaries.

## Main results

* `FurtherTheory.CraneYetter.rank_cylinderOperator_pointed`: the dimension of the image.
* `FurtherTheory.CraneYetter.natCard_classes`: there are `|F| ^ b₂` classes.
* `FurtherTheory.CraneYetter.endFactor_eq_symmetrised`: at a closed labelling the factor depends
  on the symmetrised bicharacter alone.
* `FurtherTheory.CraneYetter.rank_cylinderOperator_pointed_of_symmetric`: a symmetric braiding
  gives the dimension `|F| ^ b₂`.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex AlgebraicTopology
open Module CraneYetter CraneYetter.TrivialBraiding TriangulationB

noncomputable section

namespace FurtherTheory.CraneYetter

section Cochains

variable {F : Type} [Field F] {X : Type} [TopologicalSpace X] (T : TriangulationB X)

/-- The cochain of degree one of labels of pairs of vertices. -/
def edgeCochain (m : Fin T.numVertices → Fin T.numVertices → F) : T.Simplex 1 → F :=
  fun e => m (e.vertex 0) (e.vertex 1)

/-- Every cochain of degree one comes from labels of pairs of vertices. -/
theorem edgeCochain_surjective :
    Function.Surjective (edgeCochain (F := F) T) := fun x => by
  refine ⟨fun u v => Function.extend (fun e : T.Simplex 1 => (e.vertex 0, e.vertex 1)) x 0 (u, v),
    funext fun e => Function.Injective.extend_apply (fun e e' h => ?_) _ _ _⟩
  refine simplex_eq_of_vertex_eq fun i => ?_
  fin_cases i
  exacts [congrArg Prod.fst h, congrArg Prod.snd h]

/-- The coboundary of the cochain of labels of pairs of vertices. -/
theorem coboundary_edgeCochain (m : Fin T.numVertices → Fin T.numVertices → F)
    (q : T.Simplex 2) :
    simplicialCoboundaryOne F T (edgeCochain T m) q =
      edgeSum m (q.vertex 0) (q.vertex 1) (q.vertex 2) := by
  have h : ∀ i : Fin 3, edgeCochain T m (q.face i) =
      m (q.vertex (i.succAbove 0)) (q.vertex (i.succAbove 1)) := fun i => by
    rw [edgeCochain, vertex_face, vertex_face]
  rw [simplicialCoboundaryOne_apply, Fin.sum_univ_three, h, h, h]
  simp only [show (0 : Fin 3).succAbove 0 = 1 from rfl, show (0 : Fin 3).succAbove 1 = 2 from rfl,
    show (1 : Fin 3).succAbove 0 = 0 from rfl, show (1 : Fin 3).succAbove 1 = 2 from rfl,
    show (2 : Fin 3).succAbove 0 = 0 from rfl, show (2 : Fin 3).succAbove 1 = 1 from rfl,
    edgeSum, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_one_sq,
    neg_smul]
  abel

end Cochains

section States

variable {F : Type} [Field F] {k : Type} [Field k] (b : Bicharacter F k) {X : Type}
  [TopologicalSpace X] {T : TriangulationB X}

/-- A state is balanced. -/
theorem balanced (γ : State T (Index b))
    (τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) :
    γ.1 τ.face3 + γ.1 τ.face1 = γ.1 τ.face2 + γ.1 τ.face0 :=
  (γ.2 τ).down

/-- The state with the coboundary of labels of pairs of vertices added. -/
def shift (γ : State T (Index b)) (m : Fin T.numVertices → Fin T.numVertices → F) :
    State T (Index b) :=
  ⟨addCoboundary γ.1 m, fun τ => ⟨addCoboundary_balanced m (balanced b γ τ)⟩⟩

/-- The cocycle of a shifted state. -/
theorem stateEquiv_shift (γ : State T (Index b))
    (m : Fin T.numVertices → Fin T.numVertices → F) :
    (stateEquiv b T (shift b γ m)).1 =
      (stateEquiv b T γ).1 + simplicialCoboundaryOne F T (edgeCochain T m) :=
  funext fun q => congrArg (γ.1 (ordTriangleEquivSimplex q) + ·) (coboundary_edgeCochain T m q).symm

/-- Shifting by the zero labels changes nothing. -/
theorem shift_zero (γ : State T (Index b)) : shift b γ 0 = γ :=
  state_ext b (funext fun t => by simp [shift, addCoboundary, edgeSum])

/-- States whose cocycles differ by a coboundary differ by a shift. -/
theorem exists_shift_eq {γ β : State T (Index b)}
    (h : (stateEquiv b T γ).1 - (stateEquiv b T β).1 ∈
      LinearMap.range (simplicialCoboundaryOne F T)) :
    ∃ m, shift b β m = γ := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨m, rfl⟩ := edgeCochain_surjective T x
  refine ⟨m, (stateEquiv b T).injective (Subtype.ext ?_)⟩
  rw [stateEquiv_shift, hx, add_sub_cancel]

/-- The labels of the pairs of vertices are closed on every triangle. -/
def IsClosedLabelling (T : TriangulationB X)
    (m : Fin T.numVertices → Fin T.numVertices → F) : Prop :=
  ∀ t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
    edgeSum m t.1.1 t.1.2.1 t.1.2.2 = 0

/-- A state is unseen by the gauge changes when the factor of every closed labelling of the edges
at it is `1`. -/
def IsGaugeTrivial (o : T.Orientation 3) (γ : State T (Index b)) : Prop :=
  ∀ a, IsClosedLabelling T a → endFactor b o γ.1 a = 1

/-- The 2-cocycles modulo the coboundaries. -/
abbrev Classes (F : Type) [Field F] (T : TriangulationB X) : Type :=
  LinearMap.ker (simplicialCoboundaryTwo F T) ⧸
    (LinearMap.range (simplicialCoboundaryOne F T)).comap
      (LinearMap.ker (simplicialCoboundaryTwo F T)).subtype

/-- The class of a state. -/
def classOf (γ : State T (Index b)) : Classes F T :=
  Submodule.Quotient.mk (stateEquiv b T γ)

/-- Every class is the class of a state. -/
theorem classOf_surjective : Function.Surjective (classOf (T := T) b) := fun x => by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨(stateEquiv b T).symm a, congrArg _ (Equiv.apply_symm_apply _ a)⟩

/-- States have one class exactly when their cocycles differ by a coboundary. -/
theorem classOf_eq_iff {γ β : State T (Index b)} :
    classOf b γ = classOf b β ↔ (stateEquiv b T γ).1 - (stateEquiv b T β).1 ∈
      LinearMap.range (simplicialCoboundaryOne F T) :=
  Submodule.Quotient.eq _

/-- The classes are finite in number for a finite field, as many as `|F| ^ b₂`. -/
theorem natCard_classes (T : TriangulationB X) :
    Nat.card (Classes F T) = Nat.card F ^ finrank F
      (((singularHomologyFunctor (ModuleCat.{0} F) 2).obj (ModuleCat.of F F)).obj
        (TopCat.of X)) := by
  rw [Module.natCard_eq_pow_finrank (K := F) (V := Classes F T)]
  congr 1
  have h1 := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range (simplicialCoboundaryOne F T)).comap
      (LinearMap.ker (simplicialCoboundaryTwo F T)).subtype)
  have hle : LinearMap.range (simplicialCoboundaryOne F T) ≤
      LinearMap.ker (simplicialCoboundaryTwo F T) := by
    rintro _ ⟨m, rfl⟩
    exact LinearMap.mem_ker.2 (simplicialCoboundaryTwo_comp_one F T m)
  have h2 := (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have h3 := finrank_simplicialCocycles_two_eq F T
  change finrank F (Classes F T) + _ = _ at h1
  change finrank F (LinearMap.ker (simplicialCoboundaryTwo F T)) = _ at h3
  omega

variable (Z : T.Cylinder)

/-- The ends of a cylinder have no vertex in common. -/
theorem top_ne_bottom (x y : Fin T.numVertices) : Z.top x ≠ Z.bottom y := by
  intro h
  have hx : ({x} : Finset (Fin T.numVertices)) ∈ T.complex.faces :=
    (T.complex.singleton_mem x : _)
  have hy : ({y} : Finset (Fin T.numVertices)) ∈ T.complex.faces :=
    (T.complex.singleton_mem y : _)
  let s : T.Simplex 0 := ⟨{x}, hx, rfl⟩
  let s' : T.Simplex 0 := ⟨{y}, hy, rfl⟩
  have he : s.map Z.top Z.top_mem = s'.map Z.bottom Z.bottom_mem := Subtype.ext (by
    change ({x} : Finset _).map Z.top.toEmbedding = ({y} : Finset _).map Z.bottom.toEmbedding
    rw [Finset.map_singleton, Finset.map_singleton]
    exact congrArg _ h)
  let p : stdSimplex ℝ (Fin (0 + 1)) := stdSimplex.vertex 0
  have h' := congrArg (fun z => (Simplex.toSingular z p).2) he
  simp only [Z.toSingular_top, Z.toSingular_bottom] at h'
  exact zero_ne_one h'.symm

/-- Labels on the pairs of vertices of the two ends extend to the cylinder. -/
theorem exists_extension (p q : Fin T.numVertices → Fin T.numVertices → F) :
    ∃ m : Fin Z.toTriangulationB.numVertices → Fin Z.toTriangulationB.numVertices → F,
      (fun x y => m (Z.top x) (Z.top y)) = p ∧ (fun x y => m (Z.bottom x) (Z.bottom y)) = q := by
  let g := Function.extend (fun z : Fin T.numVertices × Fin T.numVertices =>
    (Z.bottom z.1, Z.bottom z.2)) (Function.uncurry q) 0
  have hinj : ∀ φ : Fin T.numVertices ↪o Fin Z.toTriangulationB.numVertices,
      Function.Injective fun z : Fin T.numVertices × Fin T.numVertices => (φ z.1, φ z.2) :=
    fun φ z w h => Prod.ext (φ.injective (congrArg Prod.fst h)) (φ.injective (congrArg Prod.snd h))
  refine ⟨fun u v => Function.extend (fun z : Fin T.numVertices × Fin T.numVertices =>
    (Z.top z.1, Z.top z.2)) (Function.uncurry p) g (u, v), ?_, ?_⟩
  · funext x y
    exact (hinj Z.top).extend_apply _ g (x, y)
  · funext x y
    exact (Function.extend_apply' _ g (Z.bottom x, Z.bottom y) fun ⟨z, hz⟩ =>
      top_ne_bottom Z z.1 x (congrArg Prod.fst hz)).trans
      ((hinj Z.bottom).extend_apply _ 0 (x, y))

variable {o : T.Orientation 3} (ε : Z.Orientation o)

/-- The state sum of the cylinder for the morphisms of scalar `1`. -/
abbrev pointedOperator : Matrix (State T (Index b)) (State T (Index b)) k :=
  cylinderOperator k (TensorCat.Pointed.quadraticTwist b)
    (TensorCat.Pointed.mk : F → TensorCat.Pointed b)
    (fun p q r s => TensorCat.Pointed.homBasis
      ((TensorCat.Pointed.mk p : TensorCat.Pointed b) ⊗ TensorCat.Pointed.mk q)
      (TensorCat.Pointed.mk r ⊗ TensorCat.Pointed.mk s)) Z ε

open Classical in
/-- An entry of the state sum adds up the products of the crossings. -/
theorem exists_pointedOperator_eq [Finite F] [CharZero k] :
    ∃ c : k, c ≠ 0 ∧ ∀ γ β, pointedOperator b Z ε γ β =
      c * ∑ s : State Z.toTriangulationB (Index b),
        if restrictState Z.top Z.top_mem s = γ ∧ restrictState Z.bottom Z.bottom_mem s = β
          then (crossingWeight b Z ε s.1 : k) else 0 := by
  let _ := Fintype.ofFinite F
  refine ⟨(Fintype.card F : k) ^ (((Z.toTriangulationB.numVertices : ℤ) - T.numVertices) -
      ((Nat.card Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdEdge : ℤ) -
        Nat.card T.complex.toPreAbstractSimplicialComplex.OrdEdge)),
    zpow_ne_zero _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), fun γ β => ?_⟩
  simp only [pointedOperator, cylinderOperator, Matrix.of_apply,
    TensorCat.Pointed.ribbonScalarDim_quadraticTwist, ite_self, finprod_one, one_mul, one_pow]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
  split_ifs
  swap
  · rfl
  have : Finite Z.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdFourSimplex :=
    Finite.of_equiv _ ordFourSimplexEquiv
  rw [crossingWeight, ← Units.coeHom_apply, MonoidHom.map_finprod _ (Set.toFinite _)]
  refine finprod_congr fun ξ => ?_
  have hps : ∀ τ, IsInvariantValue.pointedScalar (ι := fun l τ =>
        Index b (l τ.face3) (l τ.face1) (l τ.face2) (l τ.face0))
      (fun l τ => TensorCat.Pointed.homBasis
        ((TensorCat.Pointed.mk (l τ.face3) : TensorCat.Pointed b) ⊗
          TensorCat.Pointed.mk (l τ.face1))
        (TensorCat.Pointed.mk (l τ.face2) ⊗ TensorCat.Pointed.mk (l τ.face0)))
      s.1 s.2 τ = 1 := fun τ =>
    Units.ext (TensorCat.Pointed.scalar_homBasis _ _ _)
  rw [IsInvariantValue.symbol_pointed (ι := fun l τ =>
      Index b (l τ.face3) (l τ.face1) (l τ.face2) (l τ.face0)) _ s.1 s.2
      (TensorCat.Pointed.isRibbon_quadraticTwist b)
      (TensorCat.Pointed.ribbonScalarDim_quadraticTwist b)]
  simp only [hps, inv_one, one_mul, mul_one, ite_self, Units.val_one, Units.coeHom_apply]

variable [Finite F] [CharZero k]

/-- Adding coboundaries at the two ends multiplies an entry by their factors. -/
theorem pointedOperator_shift (γ β : State T (Index b))
    (p q : Fin T.numVertices → Fin T.numVertices → F) :
    pointedOperator b Z ε (shift b γ p) (shift b β q) = pointedOperator b Z ε γ β *
      ((endFactor b o γ.1 p * (endFactor b o β.1 q)⁻¹ : kˣ) : k) := by
  classical
  obtain ⟨c, -, hc⟩ := exists_pointedOperator_eq b Z ε
  obtain ⟨m, hp, hq⟩ := exists_extension Z p q
  rw [hc, hc, mul_assoc, Finset.sum_mul]
  refine congrArg (c * ·) ?_
  have hshift : ∀ {Y : Type} [TopologicalSpace Y] {W : TriangulationB Y} (s : State W (Index b))
      (m m' : Fin W.numVertices → Fin W.numVertices → F),
      shift b (shift b s m) m' = shift b s (m + m') := fun s m m' =>
    state_ext b (funext fun t => by
      simp only [shift, addCoboundary, edgeSum, Pi.add_apply]
      abel)
  let e : State Z.toTriangulationB (Index b) ≃ State Z.toTriangulationB (Index b) :=
    { toFun := fun s => shift b s m
      invFun := fun s => shift b s (-m)
      left_inv := fun s => by simp only [hshift, add_neg_cancel, shift_zero]
      right_inv := fun s => by simp only [hshift, neg_add_cancel, shift_zero] }
  refine (e.sum_comp _).symm.trans (Finset.sum_congr rfl fun s _ => ?_)
  have hres : ∀ (φ : Fin T.numVertices ↪o Fin Z.toTriangulationB.numVertices)
      (hφ : ∀ f ∈ T.faces, f.map φ.toEmbedding ∈ Z.toTriangulationB.faces),
      restrictState φ hφ (e s) = shift b (restrictState φ hφ s) (fun x y => m (φ x) (φ y)) :=
    fun φ hφ => state_ext b rfl
  have hcancel : ∀ (s s' : State T (Index b)) (r : Fin T.numVertices → Fin T.numVertices → F),
      shift b s r = shift b s' r ↔ s = s' := fun s s' r => by
    refine ⟨fun h => ?_, congrArg (shift b · r)⟩
    have h' := congrArg (shift b · (-r)) h
    simpa only [hshift, add_neg_cancel, shift_zero] using h'
  simp only [hres, hp, hq, hcancel]
  split_ifs with h
  swap
  · rw [zero_mul]
  change ((crossingWeight b Z ε (addCoboundary s.1 m) : kˣ) : k) = _
  rw [crossingWeight_addCoboundary b Z ε (balanced b s) m, Units.val_mul, hp, hq, ← h.1, ← h.2]
  rfl

/-- A non-zero entry relates states of one class. -/
theorem classOf_eq_of_ne_zero {γ β : State T (Index b)} (h : pointedOperator b Z ε γ β ≠ 0) :
    classOf b γ = classOf b β := by
  classical
  obtain ⟨c, -, hc⟩ := exists_pointedOperator_eq b Z ε
  rw [hc] at h
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  obtain ⟨rfl, rfl⟩ : restrictState Z.top Z.top_mem s = γ ∧
      restrictState Z.bottom Z.bottom_mem s = β := by
    by_contra hne
    exact hs (if_neg hne)
  rw [classOf_eq_iff]
  have key : ∀ (φ : Fin T.numVertices ↪o Fin Z.toTriangulationB.numVertices)
      (hφ : ∀ f ∈ T.faces, f.map φ.toEmbedding ∈ Z.toTriangulationB.faces),
      (stateEquiv b T (restrictState φ hφ s)).1 =
        fun q => (stateEquiv b Z.toTriangulationB s).1 (q.map φ hφ) := fun φ hφ =>
    funext fun q => congrArg s.1 (mapTriangle_ordTriangleEquivSimplex φ hφ q)
  rw [key, key]
  exact Z.sub_mem_range_simplicialCoboundaryOne
    (LinearMap.mem_ker.1 (stateEquiv b Z.toTriangulationB s).2)

/-- A non-zero entry ends at states that are unseen by the gauge changes. -/
theorem isGaugeTrivial_of_ne_zero {γ β : State T (Index b)}
    (h : pointedOperator b Z ε γ β ≠ 0) :
    IsGaugeTrivial b o γ ∧ IsGaugeTrivial b o β := by
  have hfix : ∀ (δ : State T (Index b)) a, IsClosedLabelling T a → shift b δ a = δ :=
    fun δ a ha => state_ext b (funext fun t => by simp [shift, addCoboundary, ha t])
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have h' := pointedOperator_shift b Z ε γ β a 0
    rw [hfix γ a ha, shift_zero, endFactor_zero, inv_one, mul_one] at h'
    exact Units.ext (mul_left_cancel₀ h (h'.symm.trans (mul_one _).symm))
  · have h' := pointedOperator_shift b Z ε γ β 0 a
    rw [hfix β a ha, shift_zero, endFactor_zero, one_mul] at h'
    exact inv_eq_one.1 (Units.ext (mul_left_cancel₀ h (h'.symm.trans (mul_one _).symm)))

/-- At a state that is unseen by the gauge changes the diagonal entry is not zero. -/
theorem pointedOperator_self_ne_zero {β : State T (Index b)} (hβ : IsGaugeTrivial b o β) :
    pointedOperator b Z ε β β ≠ 0 := by
  classical
  obtain ⟨c, hc0, hc⟩ := exists_pointedOperator_eq b Z ε
  obtain ⟨l, hl, hlt, hlb⟩ := Z.exists_cocycle_of_ends (γ := (stateEquiv b T β).1)
    (LinearMap.mem_ker.1 (stateEquiv b T β).2) (by rw [sub_self]; exact Submodule.zero_mem _)
  have hfib : ∀ (φ : Fin T.numVertices ↪o Fin Z.toTriangulationB.numVertices)
      (hφ : ∀ f ∈ T.faces, f.map φ.toEmbedding ∈ Z.toTriangulationB.faces)
      (s : State Z.toTriangulationB (Index b)),
      restrictState φ hφ s = β ↔
        (fun q => (stateEquiv b Z.toTriangulationB s).1 (q.map φ hφ)) = (stateEquiv b T β).1 := by
    intro φ hφ s
    rw [← (stateEquiv b T).apply_eq_iff_eq, ← Subtype.val_inj]
    refine Iff.of_eq (congrArg (· = _) (funext fun q => ?_))
    exact congrArg s.1 (mapTriangle_ordTriangleEquivSimplex φ hφ q)
  let s₀ : State Z.toTriangulationB (Index b) :=
    (stateEquiv b Z.toTriangulationB).symm ⟨l, LinearMap.mem_ker.2 hl⟩
  have hs₀ : restrictState Z.top Z.top_mem s₀ = β ∧
      restrictState Z.bottom Z.bottom_mem s₀ = β := by
    constructor <;> rw [hfib, Equiv.apply_symm_apply]
    exacts [hlt, hlb]
  have hconst : ∀ s : State Z.toTriangulationB (Index b),
      restrictState Z.top Z.top_mem s = β ∧ restrictState Z.bottom Z.bottom_mem s = β →
        crossingWeight b Z ε s.1 = crossingWeight b Z ε s₀.1 := by
    intro s hs
    have hd : (stateEquiv b Z.toTriangulationB s).1 - (stateEquiv b Z.toTriangulationB s₀).1 ∈
        LinearMap.range (simplicialCoboundaryOne F Z.toTriangulationB) := by
      refine mem_range_coboundary_of_bottom Z ?_ ?_
      · rw [map_sub, LinearMap.mem_ker.1 (stateEquiv b _ s).2,
          LinearMap.mem_ker.1 (stateEquiv b _ s₀).2, sub_zero]
      · rw [map_sub]
        have h0 : Z.bottomCochain 2 (stateEquiv b Z.toTriangulationB s).1 =
            Z.bottomCochain 2 (stateEquiv b Z.toTriangulationB s₀).1 :=
          ((hfib _ _ s).1 hs.2).trans ((hfib _ _ s₀).1 hs₀.2).symm
        rw [h0, sub_self]
        exact Submodule.zero_mem _
    obtain ⟨m, rfl⟩ := exists_shift_eq b hd
    have hend : ∀ (φ : Fin T.numVertices ↪o Fin Z.toTriangulationB.numVertices)
        (hφ : ∀ f ∈ T.faces, f.map φ.toEmbedding ∈ Z.toTriangulationB.faces),
        restrictState φ hφ s₀ = β → restrictState φ hφ (shift b s₀ m) = β →
          endFactor b o (fun t => s₀.1 (mapTriangle φ hφ t)) (fun x y => m (φ x) (φ y)) = 1 := by
      intro φ hφ h₀ h₁
      have hl0 : (fun t => s₀.1 (mapTriangle φ hφ t)) = β.1 := congrArg Sigma.fst h₀
      rw [hl0]
      refine hβ _ fun t => ?_
      have h := congrFun (congrArg Sigma.fst h₁) t
      change s₀.1 (mapTriangle φ hφ t) + edgeSum m (φ t.1.1) (φ t.1.2.1) (φ t.1.2.2) = β.1 t at h
      rw [congrFun hl0 t] at h
      exact add_eq_left.1 h
    change crossingWeight b Z ε (addCoboundary s₀.1 m) = _
    rw [crossingWeight_addCoboundary b Z ε (balanced b s₀) m,
      hend _ _ hs₀.1 hs.1, hend _ _ hs₀.2 hs.2]
    simp
  have hterm : ∀ s : State Z.toTriangulationB (Index b),
      (if restrictState Z.top Z.top_mem s = β ∧ restrictState Z.bottom Z.bottom_mem s = β
        then (crossingWeight b Z ε s.1 : k) else 0) =
      (crossingWeight b Z ε s₀.1 : k) *
        if restrictState Z.top Z.top_mem s = β ∧ restrictState Z.bottom Z.bottom_mem s = β
          then 1 else 0 := fun s => by
    split_ifs with h
    · rw [hconst s h, mul_one]
    · rw [mul_zero]
  rw [hc]
  simp only [hterm]
  rw [← Finset.mul_sum, Finset.sum_boole]
  exact mul_ne_zero hc0 (mul_ne_zero (Units.ne_zero _)
    (Nat.cast_ne_zero.2 (Finset.card_pos.2 ⟨s₀, by simpa using hs₀⟩).ne'))

/-- **The cylinder of a pointed category.** The image of the state sum of every oriented cylinder
has one dimension for each class of states that are unseen by the gauge changes. -/
theorem rank_cylinderOperator_pointed :
    (cylinderOperator k (TensorCat.Pointed.quadraticTwist b) TensorCat.Pointed.mk
        (fun p q r s => TensorCat.Pointed.homBasis
          ((TensorCat.Pointed.mk p : TensorCat.Pointed b) ⊗ TensorCat.Pointed.mk q)
          (TensorCat.Pointed.mk r ⊗ TensorCat.Pointed.mk s)) Z ε).rank =
      Nat.card {x : Classes F T // ∃ γ, classOf b γ = x ∧ IsGaugeTrivial b o γ} := by
  classical
  have : Finite (Classes F T) := Quotient.finite _
  let Q := {x : Classes F T // ∃ γ, classOf b γ = x ∧ IsGaugeTrivial b o γ}
  let _ : Fintype Q := Fintype.ofFinite _
  let M := pointedOperator b Z ε
  choose r hr hrgood using fun x : Q => x.2
  have hrow : ∀ γ δ : State T (Index b), classOf b γ = classOf b δ →
      ∃ u : kˣ, ∀ β, M γ β = M δ β * u := by
    intro γ δ h
    obtain ⟨p, rfl⟩ := exists_shift_eq b (classOf_eq_iff b |>.1 h)
    refine ⟨endFactor b o δ.1 p, fun β => ?_⟩
    have h' := pointedOperator_shift b Z ε δ β p 0
    rwa [shift_zero, endFactor_zero, inv_one, mul_one] at h'
  choose u hu using fun (x : Q) (γ : State T (Index b)) (h : classOf b γ = x.1) =>
    hrow γ (r x) (h.trans (hr x).symm)
  let L : (Q → k) →ₗ[k] (State T (Index b) → k) := LinearMap.pi fun γ =>
    if h : ∃ x : Q, classOf b γ = x.1 then
      (u h.choose γ h.choose_spec : k) • LinearMap.proj h.choose else 0
  have hL : ∀ (g : Q → k) γ (x : Q) (h : classOf b γ = x.1), L g γ = (u x γ h : k) * g x := by
    intro g γ x h
    have hx : ∃ x : Q, classOf b γ = x.1 := ⟨x, h⟩
    obtain rfl : hx.choose = x := Subtype.ext (hx.choose_spec.symm.trans h)
    simp only [L, LinearMap.pi_apply, dif_pos hx, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul]
  have hinj : Function.Injective L := fun g g' h => funext fun x => by
    have h' := congrFun h (r x)
    rw [hL g (r x) x (hr x), hL g' (r x) x (hr x)] at h'
    exact mul_left_cancel₀ (Units.ne_zero _) h'
  have hrange : LinearMap.range M.mulVecLin = LinearMap.range L := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      refine ⟨fun x => M.mulVec v (r x), funext fun γ => ?_⟩
      by_cases hx : ∃ x : Q, classOf b γ = x.1
      · obtain ⟨x, hx⟩ := hx
        rw [hL _ γ x hx]
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, hu x γ hx]
        exact Finset.sum_congr rfl fun β _ => by ring
      · have h0 : ∀ β, M γ β = 0 := fun β => by
          by_contra h
          exact hx ⟨⟨classOf b γ, γ, rfl, (isGaugeTrivial_of_ne_zero b Z ε h).1⟩, rfl⟩
        simp only [L, LinearMap.pi_apply, dif_neg hx, LinearMap.zero_apply, Matrix.mulVecLin_apply,
          Matrix.mulVec, dotProduct, h0, zero_mul, Finset.sum_const_zero]
    · rintro _ ⟨g, rfl⟩
      refine ⟨∑ x : Q, Pi.single (r x) (g x / M (r x) (r x)), funext fun γ => ?_⟩
      rw [map_sum, Finset.sum_apply]
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single, Pi.smul_apply,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, Matrix.col_apply]
      by_cases hx : ∃ x : Q, classOf b γ = x.1
      · obtain ⟨x, hx⟩ := hx
        rw [hL _ γ x hx, Finset.sum_eq_single x, hu x γ hx]
        · have hM : M (r x) (r x) ≠ 0 := pointedOperator_self_ne_zero b Z ε (hrgood x)
          field_simp [hM]
        · intro y _ hy
          by_cases h : M γ (r y) = 0
          · rw [h, zero_mul]
          · exact absurd (Subtype.ext (((hr y).symm.trans
              (classOf_eq_of_ne_zero b Z ε h).symm).trans hx)) hy
        · simp
      · simp only [L, LinearMap.pi_apply, dif_neg hx, LinearMap.zero_apply]
        refine Finset.sum_eq_zero fun y _ => ?_
        by_cases h : M γ (r y) = 0
        · rw [h, zero_mul]
        · exact absurd ⟨y, (classOf_eq_of_ne_zero b Z ε h).trans (hr y)⟩ hx
  rw [Matrix.rank]
  change finrank k (LinearMap.range M.mulVecLin) = _
  rw [hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

end States

section Symmetrised

variable {F : Type} [Field F] {k : Type} [Field k] (b : Bicharacter F k) {X : Type}
  [TopologicalSpace X] {T : TriangulationB X}

/-- At a closed labelling of the edges the factor of a state depends on the symmetrised
bicharacter alone: it is the product of `b(g(abc), a(cd)) b(a(cd), g(abc))` to the signs. -/
theorem endFactor_eq_symmetrised (o : T.Orientation 3) (γ : State T (Index b))
    {a : Fin T.numVertices → Fin T.numVertices → F} (ha : IsClosedLabelling T a) :
    endFactor b o γ.1 a = ∏ᶠ s : T.Simplex 3,
      (b.toFun (γ.1 (ordTetrahedronEquiv s).face3) (a (s.vertex 2) (s.vertex 3)) *
        b.toFun (a (s.vertex 2) (s.vertex 3)) (γ.1 (ordTetrahedronEquiv s).face3)) ^
          ((o.sign s : ℤˣ) : ℤ) := by
  let β : F →+ F →+ Additive kˣ := AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk' (fun y => Additive.ofMul (b.toFun x y))
      fun y y' => congrArg Additive.ofMul (b.map_add_right x y y'))
    fun x x' => AddMonoidHom.ext fun y => congrArg Additive.ofMul (b.map_add_left x x' y)
  have hβ : ∀ x y, Additive.ofMul (b.toFun x y) = β x y := fun _ _ => rfl
  let κ : T.Simplex 2 → Additive kˣ := fun q =>
    β (a (q.vertex 0) (q.vertex 2)) (γ.1 (ordTriangleEquivSimplex q))
  have key := sum_sign_alternating_faces o κ
  have hedge : ∀ t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle,
      a t.1.1 t.1.2.2 = a t.1.1 t.1.2.1 + a t.1.2.1 t.1.2.2 := fun t =>
    (sub_eq_zero.1 (ha t)).symm
  -- the two products differ by the alternating sum of `κ` on each tetrahedron
  have hterm : ∀ s : T.Simplex 3,
      Additive.ofMul (gaugeTerm b γ.1 a (ordTetrahedronEquiv s)) =
        Additive.ofMul (b.toFun (γ.1 (ordTetrahedronEquiv s).face3) (a (s.vertex 2) (s.vertex 3)) *
          b.toFun (a (s.vertex 2) (s.vertex 3)) (γ.1 (ordTetrahedronEquiv s).face3)) -
          ∑ i : Fin (2 + 2), (-1 : ℤ) ^ (i : ℕ) • κ (s.face i) := by
    intro s
    obtain ⟨h0, h1, h2, h3⟩ := face_ordTetrahedronEquiv s
    set τ := ordTetrahedronEquiv s
    have e3 := hedge τ.face3
    have e2 := hedge τ.face2
    have e0 := hedge τ.face0
    have hc : edgeSum a τ.1.1 τ.1.2.1 τ.1.2.2.1 = 0 := ha τ.face3
    simp only [OrdTetrahedron.face0, OrdTetrahedron.face2, OrdTetrahedron.face3] at e3 e2 e0
    have hv : τ.1 = (s.vertex 0, s.vertex 1, s.vertex 2, s.vertex 3) := rfl
    rw [hv] at e3 e2 e0 hc
    rw [Fin.sum_univ_four]
    simp only [κ, ← h0, ← h1, ← h2, ← h3, vertex_face, gaugeTerm, hc, add_zero, ofMul_mul,
      ofMul_inv, hβ, map_zero, AddMonoidHom.zero_apply, hv]
    simp only [show (0 : Fin 4).succAbove 0 = 1 from rfl, show (0 : Fin 4).succAbove 2 = 3 from rfl,
      show (1 : Fin 4).succAbove 0 = 0 from rfl, show (1 : Fin 4).succAbove 2 = 3 from rfl,
      show (2 : Fin 4).succAbove 0 = 0 from rfl, show (2 : Fin 4).succAbove 2 = 3 from rfl,
      show (3 : Fin 4).succAbove 0 = 0 from rfl, show (3 : Fin 4).succAbove 2 = 2 from rfl,
      Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_one_sq, neg_smul,
      show ((3 : Fin 4) : ℕ) = 3 from rfl, show (-1 : ℤ) ^ 3 = -1 from rfl]
    have hb' : γ.1 τ.face2 = γ.1 τ.face3 + γ.1 τ.face1 - γ.1 τ.face0 :=
      eq_sub_of_add_eq (balanced b γ τ).symm
    simp only [hb', e2, e0, e3, map_add, map_sub, AddMonoidHom.add_apply]
    abel
  apply Additive.ofMul.injective
  rw [endFactor, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, ofMul_prod, ofMul_prod]
  simp only [ofMul_zpow, hterm, zsmul_sub, Finset.sum_sub_distrib]
  exact sub_eq_self.2 key

/-- **A symmetric braiding sees every class.** If `b(x, y) b(y, x) = 1` for all `x`, `y`, every
oriented cylinder gives the dimension `|F| ^ b₂`. -/
theorem rank_cylinderOperator_pointed_of_symmetric [Finite F] [CharZero k]
    (hb : ∀ x y, b.toFun x y * b.toFun y x = 1) (Z : T.Cylinder) {o : T.Orientation 3}
    (ε : Z.Orientation o) :
    (cylinderOperator k (TensorCat.Pointed.quadraticTwist b) TensorCat.Pointed.mk
        (fun p q r s => TensorCat.Pointed.homBasis
          ((TensorCat.Pointed.mk p : TensorCat.Pointed b) ⊗ TensorCat.Pointed.mk q)
          (TensorCat.Pointed.mk r ⊗ TensorCat.Pointed.mk s)) Z ε).rank =
      Nat.card F ^ finrank F (((singularHomologyFunctor (ModuleCat.{0} F) 2).obj
        (ModuleCat.of F F)).obj (TopCat.of X)) := by
  rw [rank_cylinderOperator_pointed b Z ε, ← natCard_classes T]
  refine Nat.card_congr (Equiv.subtypeUnivEquiv fun x => ?_)
  obtain ⟨γ, rfl⟩ := classOf_surjective b x
  exact ⟨γ, rfl, fun a ha => by simp [endFactor_eq_symmetrised b o γ ha, hb]⟩

end Symmetrised

end FurtherTheory.CraneYetter
