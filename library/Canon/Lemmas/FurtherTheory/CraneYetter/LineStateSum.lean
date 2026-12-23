/-
The Crane–Yetter state sum of graded lines whose braiding is a bicharacter.
-/
import Canon.Lemmas.CraneYetter.Pointed
import Canon.Lemmas.CraneYetter.VecGTrivialBetti
import Canon.Lemmas.FurtherTheory.CraneYetter.LineSymbol

/-!
# The state sum of graded lines with a bicharacter as braiding

For the graded vector spaces of a finite abelian group `G` whose braiding is a bicharacter `c`, the
colourings of a triangulation are the 2-cocycles `g` on its triangles with values in `G`, and the
15j symbols multiply to the product of the `c(g₀₁₂, g₂₃₄)` over the 4-simplices
`0 < 1 < 2 < 3 < 4`, inverted on the negative ones: the cup square of `g`, read through `c`, on the
fundamental cycle.

## Main definitions

* `FurtherTheory.LineStateSum.Cocycle T G`: the 2-cocycles on the triangles.
* `FurtherTheory.LineStateSum.cupValue ζ oT g`: the value of the cup square.

## Main results

* `FurtherTheory.LineStateSum.stateSum_line`: the state sum.
-/

universe u v

open CategoryTheory MonoidalCategory Module groupCohomology groupCohomology.mulAbelianCocycles₃
open TensorCat TensorCat.VecG PreAbstractSimplicialComplex CraneYetter CraneYetter.fifteenJ
open scoped Manifold

namespace FurtherTheory.LineStateSum

section Cocycles

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X) (G : Type v) [CommGroup G]

/-- The 2-cocycles on the triangles of a triangulation with values in an abelian group. -/
def Cocycle : Type v :=
  {g : T.Simplex 2 → G // ∀ τ : T.Simplex 3,
    g (τ.face 0) * g (τ.face 2) = g (τ.face 1) * g (τ.face 3)}

variable {T G} {k : Type u} [Field k]

/-- The cup square of a 2-cocycle `g`, read through the braiding `c` of an abelian 3-cocycle, on
the signed 4-simplices of an oriented triangulation: the product of `c(g₀₁₂, g₂₃₄)` over the
4-simplices `0 < 1 < 2 < 3 < 4`, inverted on the negative ones. -/
noncomputable def cupValue (ζ : mulAbelianCocycles₃ G kˣ) (oT : T.Orientation 4)
    (g : Cocycle T G) : kˣ :=
  ∏ s : T.Simplex 4,
    ζ.1.2 (g.1 ((s.face 4).face 3)) (g.1 ((s.face 0).face 0)) ^ ((oT.sign s : ℤˣ) : ℤ)

end Cocycles

section Crossing

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] {ζ : mulAbelianCocycles₃ G kˣ}

/-- With trivial associator the braiding is multiplicative in the first degree. -/
theorem braid_mul_left (hζ : ∀ a b c, ζ.1.1 a b c = 1) (a b d : G) :
    ζ.1.2 (a * b) d = ζ.1.2 a d * ζ.1.2 b d := by
  have h := ζ.2.2.2 a b d
  simpa [hζ] using h

/-- With trivial associator the braiding is multiplicative in the second degree. -/
theorem braid_mul_right (hζ : ∀ a b c, ζ.1.1 a b c = 1) (a b d : G) :
    ζ.1.2 a (b * d) = ζ.1.2 a b * ζ.1.2 a d := by
  have h := ζ.2.2.1 a b d
  simpa [hζ, mul_comm] using h

variable {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} {g : K.OrdTriangle → G}

/-- The braiding of an element with an inverse. -/
theorem braid_inv_right (hζ : ∀ a b c, ζ.1.1 a b c = 1) (a b : G) :
    ζ.1.2 a b⁻¹ = (ζ.1.2 a b)⁻¹ :=
  map_inv (MonoidHom.mk' (ζ.1.2 a) (braid_mul_right hζ a)) b

/-- The braiding of an inverse with an element. -/
theorem braid_inv_left (hζ : ∀ a b c, ζ.1.1 a b c = 1) (a b : G) :
    ζ.1.2 a⁻¹ b = (ζ.1.2 a b)⁻¹ :=
  map_inv (MonoidHom.mk' (fun x => ζ.1.2 x b) fun x y => braid_mul_left hζ x y b) a

/-- The crossing `c(g₀₁₂, g₂₃₄)` of a 2-cocycle `g` on a 4-simplex `0 < 1 < 2 < 3 < 4` is the
product of the crossings of the strand of the triangle `123` and of the crossings
`c(g_{abc}, g_{acd})` of the tetrahedra `0123`, `0134`, `1234`, divided by those of `0124` and
`0234`. -/
theorem braid_front_back_eq (hζ : ∀ a b c, ζ.1.1 a b c = 1)
    (hg : ∀ τ : K.OrdTetrahedron, g τ.face0 * g τ.face2 = g τ.face1 * g τ.face3)
    (ξ : K.OrdFourSimplex) :
    ζ.1.2 (g ξ.face4.face3) (g ξ.face0.face0) =
      ζ.1.2 (g ξ.face4.face3) (g ξ.face4.face1) * ζ.1.2 (g ξ.face2.face3) (g ξ.face2.face1) *
        ζ.1.2 (g ξ.face0.face3) (g ξ.face0.face1) *
        (ζ.1.2 (g ξ.face3.face3) (g ξ.face3.face1))⁻¹ *
        (ζ.1.2 (g ξ.face1.face3) (g ξ.face1.face1))⁻¹ * strandCrossing ζ g ξ := by
  have h1 : g ξ.face0.face0 * g ξ.face3.face1 = g ξ.face2.face1 * g ξ.face4.face1 := hg ξ.face1
  have h4 : g ξ.face0.face3 * g ξ.face2.face3 = g ξ.face4.face1 * g ξ.face4.face3 := hg ξ.face4
  have e234 : g ξ.face0.face0 = g ξ.face2.face1 * g ξ.face4.face1 * (g ξ.face3.face1)⁻¹ :=
    eq_mul_inv_of_mul_eq h1
  have e012 : g ξ.face4.face3 = g ξ.face0.face3 * g ξ.face2.face3 * (g ξ.face4.face1)⁻¹ :=
    eq_mul_inv_of_mul_eq ((mul_comm _ _).trans h4.symm)
  have key : ζ.1.2 (g ξ.face4.face3) (g ξ.face2.face1) =
      ζ.1.2 (g ξ.face0.face3) (g ξ.face2.face1) * ζ.1.2 (g ξ.face2.face3) (g ξ.face2.face1) *
        (ζ.1.2 (g ξ.face4.face1) (g ξ.face2.face1))⁻¹ := by
    conv_lhs => rw [e012]
    rw [braid_mul_left hζ, braid_mul_left hζ, braid_inv_left hζ]
  conv_lhs => rw [e234]
  rw [braid_mul_right hζ, braid_mul_right hζ, braid_inv_right hζ, key, mul_assoc]
  exact mul_rearrange_six _ _ _ _ _ _

end Crossing

section Product

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] {ζ : mulAbelianCocycles₃ G kˣ}
  {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

/-- The degrees on the ordered triangles satisfy the cocycle equation when they come from a
cocycle. -/
theorem Cocycle.mul_eq (g : Cocycle T G)
    (τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) :
    g.1 (ordTriangleEquivSimplex.symm τ.face0) * g.1 (ordTriangleEquivSimplex.symm τ.face2) =
      g.1 (ordTriangleEquivSimplex.symm τ.face1) *
        g.1 (ordTriangleEquivSimplex.symm τ.face3) := by
  obtain ⟨s, rfl⟩ := ordTetrahedronEquiv.surjective τ
  obtain ⟨h0, h1, h2, h3⟩ := face_ordTetrahedronEquiv s
  rw [h0, h1, h2, h3]
  simpa only [Equiv.symm_apply_apply] using g.2 s

open Classical in
/-- The crossings of the strands of the triangles `123` of the 4-simplices of an oriented
triangulation multiply to the value of the cup square. -/
theorem finprod_strandCrossing (hζ : ∀ a b c, ζ.1.1 a b c = 1) (oT : T.Orientation 4)
    (g : Cocycle T G) :
    ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
      (if ∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ oT.sign s = 1 then
          strandCrossing ζ (fun σ => g.1 (ordTriangleEquivSimplex.symm σ)) ξ
        else (strandCrossing ζ (fun σ => g.1 (ordTriangleEquivSimplex.symm σ)) ξ)⁻¹) =
      cupValue ζ oT g := by
  set f : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → G :=
    fun σ => g.1 (ordTriangleEquivSimplex.symm σ) with hf
  have : Finite T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex :=
    Finite.of_equiv _ ordFourSimplexEquiv
  have h := finprod_dumbbell_eq_one oT
    {ξ | ∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ oT.sign s = 1} (fun _ => Iff.rfl)
    fun τ => ζ.1.2 (f τ.face3) (f τ.face1)
  rw [← one_mul (finprod _), ← h, ← finprod_mul_distrib (Set.toFinite _) (Set.toFinite _),
    cupValue, ← finprod_eq_prod_of_fintype, ← finprod_comp_equiv ordFourSimplexEquiv]
  refine finprod_congr fun s => ?_
  have hs : (∃ s' : T.Simplex 4, (∀ i, s'.vertex i = (ordFourSimplexEquiv s).toFun i) ∧
      oT.sign s' = 1) ↔ oT.sign s = 1 :=
    ordFourSimplexEquiv_mem_iff oT
      {ξ | ∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ oT.sign s = 1} (fun _ => Iff.rfl) s
  have hb := braid_front_back_eq (g := f) hζ g.mul_eq (ordFourSimplexEquiv s)
  obtain ⟨h0, -, -, -, h4⟩ := face_ordFourSimplexEquiv s
  have e : ζ.1.2 (g.1 ((s.face 4).face 3)) (g.1 ((s.face 0).face 0)) =
      ζ.1.2 (f (ordFourSimplexEquiv s).face4.face3) (f (ordFourSimplexEquiv s).face0.face0) := by
    rw [h4, h0, (face_ordTetrahedronEquiv (s.face 4)).2.2.2,
      (face_ordTetrahedronEquiv (s.face 0)).1, hf]
    simp only [Equiv.symm_apply_apply]
  rw [e]
  rcases Int.units_eq_one_or (oT.sign s) with h1 | h1
  · rw [Set.mem_ofPred, if_pos (hs.2 h1), if_pos (hs.2 h1), h1, Units.val_one, zpow_one]
    exact hb.symm
  · have hn : ¬ oT.sign s = 1 := by rw [h1]; decide
    rw [Set.mem_ofPred, if_neg fun h' => hn (hs.1 h'), if_neg fun h' => hn (hs.1 h'), h1,
      Units.val_neg, Units.val_one, zpow_neg, zpow_one, ← mul_inv]
    exact congrArg (·⁻¹) hb.symm

end Product

section StateSum

attribute [local instance] uniqueLineTensor

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] {ζ : mulAbelianCocycles₃ G kˣ}

/-- A simple object is a line. -/
theorem nonempty_unique_of_simple {X : VecG k (toCocycle ζ)} (hX : Simple X) :
    Nonempty (Unique X.ι) := by
  obtain ⟨i, hi⟩ := exists_iso_single_of_simple X
  refine ⟨{ default := i, uniq := fun j => ?_ }⟩
  by_contra hne
  have h0 : proj X j = 0 := (cancel_epi (incl X i)).1 (by
    rw [incl_proj_of_ne X (Ne.symm hne), Limits.comp_zero])
  have h1 := incl_proj X j
  rw [h0, Limits.comp_zero] at h1
  exact id_single_ne_zero (X.deg j) h1.symm

/-- A line isomorphic to the one-dimensional object of degree `g` has degree `g`. -/
theorem deg_eq_of_iso_single {X : VecG k (toCocycle ζ)} [Unique X.ι] {g : G}
    (e : X ≅ single k _ g) : X.deg default = g := by
  refine deg_eq_of_mat_ne_zero e.hom (i := default) (j := PUnit.unit) fun h0 => ?_
  have h1 := congrArg lineScalar e.hom_inv_id
  rw [lineScalar_comp, lineScalar_id] at h1
  refine one_ne_zero (h1.symm.trans ?_)
  rw [show lineScalar e.hom = 0 from h0, zero_mul]

/-- A coupling space of lines has a basis vector exactly when the degrees multiply to the degree
of the target. -/
theorem nonempty_index_line_iff {L : Type*} (S : L → VecG k (toCocycle ζ)) [∀ a, Unique (S a).ι]
    {ι : L → L → L → Type*} (B : ∀ a b c : L, Basis (ι a b c) k (S a ⊗ S b ⟶ S c)) (a b d : L) :
    Nonempty (ι a b d) ↔ (S a).deg default * (S b).deg default = (S d).deg default := by
  constructor
  · rintro ⟨i⟩
    by_contra hne
    exact (B a b d).ne_zero i (hom_ext fun p q => by
      rw [mat_zero, Matrix.zero_apply, Subsingleton.elim q default]
      refine mat_eq_zero _ ?_
      rw [tensor_deg, Subsingleton.elim p.1 default, Subsingleton.elim p.2 default]
      exact hne)
  · intro hdeg
    let e : (S a ⊗ S b).ι ≃ (S d).ι := Equiv.ofUnique _ _
    have he : Obj.DegPreserving (S a ⊗ S b) (S d) e := fun p => by
      rw [tensor_deg, Subsingleton.elim (e p) default, Subsingleton.elim p.1 default,
        Subsingleton.elim p.2 default, hdeg]
    have : Nontrivial (S a ⊗ S b ⟶ S d) := ⟨⟨mono e he fun _ => 1, 0, fun h => by
      have h' := congrArg (fun f => mat f default default) h
      simp only [mat_mono_apply, mat_zero, Matrix.zero_apply] at h'
      rw [if_pos (Subsingleton.elim _ _)] at h'
      exact one_ne_zero h'⟩⟩
    exact (B a b d).index_nonempty

/-- The squares of the dimensions of any representatives of the simple objects add up to the order
of the group. -/
theorem finsum_ribbonScalarDim_sq_line [Finite G]
    {S : SimpleClass (VecG k (toCocycle ζ)) → VecG k (toCocycle ζ)}
    (hS : ∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a) :
    ∑ᶠ a, ribbonScalarDim k (twist ζ) (S a) ^ 2 = (Nat.card G : k) := by
  let _ : ∀ a, Unique (S a).ι := fun a => (nonempty_unique_of_simple (hS a).choose).some
  have hdim : ∀ a, ribbonScalarDim k (twist ζ) (S a) = 1 := fun a => ribbonScalarDim_line
  have := Finite.of_equiv _ (simpleClassEquiv k (toCocycle ζ))
  have := Fintype.ofFinite (SimpleClass (VecG k (toCocycle ζ)))
  rw [finsum_eq_sum_of_fintype]
  simp only [hdim, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (simpleClassEquiv k (toCocycle ζ)).symm]

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X}

open Classical in
/-- **The state sum of graded lines.**  For a finite abelian group `G` with a bicharacter as
braiding, the state sum of an oriented triangulation is the order of `G` to the power `n₀ - n₁`
times the sum over the 2-cocycles with values in `G` of the values of their cup squares. -/
theorem stateSum_line [Finite G] (hζ : ∀ a b c, ζ.1.1 a b c = 1)
    (S : SimpleClass (VecG k (toCocycle ζ)) → VecG k (toCocycle ζ))
    (B : ∀ a b c, Basis (Fin (finrank k (S a ⊗ S b ⟶ S c))) k (S a ⊗ S b ⟶ S c))
    (hS : ∀ a, ∃ _ : Simple (S a), SimpleClass.mk (S a) = a) (oT : T.Orientation 4) :
    IsStateSum.stateSum k (twist ζ) S B oT =
      (Nat.card G : k) ^ ((Nat.card (T.Simplex 0) : ℤ) - Nat.card (T.Simplex 1)) *
        ∑ᶠ g : Cocycle T G, (cupValue ζ oT g : k) := by
  have hL : ∀ a, Nonempty (Unique (S a).ι) := fun a => nonempty_unique_of_simple (hS a).choose
  let _ : ∀ a, Unique (S a).ι := fun a => (hL a).some
  have hdim : ∀ a, ribbonScalarDim k (twist ζ) (S a) = 1 := fun a => ribbonScalarDim_line
  let e := (simpleClassEquiv k (toCocycle ζ)).symm
  have hdeg : ∀ a, (S a).deg default = e a := by
    intro a
    obtain ⟨i⟩ := SimpleClass.nonempty_iso_out_of_mk_eq hS a
    obtain ⟨j⟩ := nonempty_out_simpleClassEquiv_iso k (toCocycle ζ) (e a)
    exact deg_eq_of_iso_single (i ≪≫ eqToIso (congrArg SimpleClass.out
      (e.symm_apply_apply a).symm) ≪≫ j :)
  have := Finite.of_equiv _ e.symm
  have := fun a b d => subsingleton_index_line (B a b d)
  -- the colourings are the cocycles
  let toCoc : Colouring T.complex.toPreAbstractSimplicialComplex
      (SimpleClass (VecG k (toCocycle ζ)))
      (fun a b d => Fin (finrank k (S a ⊗ S b ⟶ S d))) → Cocycle T G := fun c =>
    ⟨fun s => e (c.face (ordTriangleEquivSimplex s)), fun τ => by
      obtain ⟨h0, h1, h2, h3⟩ := face_ordTetrahedronEquiv τ
      beta_reduce
      rw [← h0, ← h1, ← h2, ← h3, ← hdeg, ← hdeg, ← hdeg, ← hdeg]
      exact ((nonempty_index_line_iff S B _ _ _).1 ⟨c.plus (ordTetrahedronEquiv τ)⟩).trans
        ((nonempty_index_line_iff S B _ _ _).1 ⟨c.minus (ordTetrahedronEquiv τ)⟩).symm⟩
  have hbij : Function.Bijective toCoc := by
    refine ⟨fun c c' hcc => ?_, fun f => ?_⟩
    · obtain ⟨f₁, t₁, p₁, m₁⟩ := c
      obtain ⟨f₂, t₂, p₂, m₂⟩ := c'
      obtain rfl : f₁ = f₂ := funext fun σ => by
        obtain ⟨s, rfl⟩ := ordTriangleEquivSimplex.surjective σ
        exact e.injective (congrFun (congrArg Subtype.val hcc) s)
      obtain rfl : t₁ = t₂ := funext fun τ => e.injective (by
        rw [← hdeg, ← hdeg, ← (nonempty_index_line_iff S B _ _ _).1 ⟨p₁ τ⟩,
          ← (nonempty_index_line_iff S B _ _ _).1 ⟨p₂ τ⟩])
      congr <;> funext τ <;> exact Subsingleton.elim _ _
    · let g := fun σ => e.symm (f.1 (ordTriangleEquivSimplex.symm σ))
      let t := fun τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron =>
        e.symm (e (g τ.face0) * e (g τ.face2))
      have hp : ∀ τ, Nonempty (Fin (finrank k (S (g τ.face0) ⊗ S (g τ.face2) ⟶ S (t τ)))) :=
        fun τ => (nonempty_index_line_iff S B _ _ _).2 (by
          simp only [hdeg, t, Equiv.apply_symm_apply])
      have hm : ∀ τ, Nonempty (Fin (finrank k (S (g τ.face1) ⊗ S (g τ.face3) ⟶ S (t τ)))) :=
        fun τ => (nonempty_index_line_iff S B _ _ _).2 (by
          simp only [hdeg, t, g, Equiv.apply_symm_apply]
          exact (f.mul_eq τ).symm)
      exact ⟨⟨g, t, fun τ => (hp τ).some, fun τ => (hm τ).some⟩,
        Subtype.ext (funext fun s => (e.apply_symm_apply _).trans
          (congrArg f.1 (ordTriangleEquivSimplex.symm_apply_apply s)))⟩
  have hprod : ∀ c, ∏ᶠ ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex,
      fifteenJ k (twist ζ) S B oT c ξ = (cupValue ζ oT (toCoc c) : k) := by
    intro c
    have : Finite T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex :=
      Finite.of_equiv _ ordFourSimplexEquiv
    have hF : IsFusion k (VecG k (toCocycle ζ)) := inferInstance
    simp_rw [fifteenJ_eq_symbol S B (isRibbon_twist _) oT c, symbol_line S B c hζ]
    have h := congrArg (Units.coeHom k) (finprod_dumbbell_eq_one oT
      {ξ | ∃ s : T.Simplex 4, (∀ i, s.vertex i = ξ.toFun i) ∧ oT.sign s = 1} (fun _ => Iff.rfl)
      (lineRatio S B c))
    have h' := congrArg (Units.coeHom k) (finprod_strandCrossing hζ oT (toCoc c))
    rw [MonoidHom.map_finprod _ (Set.toFinite _)] at h h'
    rw [map_one] at h
    rw [finprod_mul_distrib (Set.toFinite _) (Set.toFinite _)]
    refine (congrArg₂ (· * ·) ((finprod_congr fun ξ => ?_).trans h)
      ((finprod_congr fun ξ => ?_).trans h')).trans (one_mul _)
    · simp only [Units.coeHom_apply, Set.mem_ofPred]
    · have hc : (fun σ => (S (c.face σ)).deg default) =
          fun σ => (toCoc c).1 (ordTriangleEquivSimplex.symm σ) := funext fun σ => by
        simp [toCoc, hdeg]
      rw [hc]
      rfl
  unfold IsStateSum.stateSum
  rw [finsum_ribbonScalarDim_sq_line hS]
  simp only [hdim, inv_one, finprod_one, mul_one, hprod]
  have hv : Set.ncard {v : Fin T.numVertices | ({v} : Finset _) ∈ T.complex.faces} =
      Nat.card (T.Simplex 0) := by
    rw [← Nat.card_coe_set_eq]
    refine Nat.card_congr (Equiv.ofBijective (fun v => ⟨{v.1}, v.2, Finset.card_singleton _⟩)
      ⟨fun v w hvw => Subtype.ext (Finset.singleton_inj.1 (congrArg Subtype.val hvw)),
        fun s => ?_⟩)
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 s.2.2
    exact ⟨⟨v, (hv ▸ s.2.1 : ({v} : Finset _) ∈ T.complex.faces)⟩, Subtype.ext hv.symm⟩
  have : Finite (Cocycle T G) := inferInstanceAs (Finite {g : T.Simplex 2 → G // _})
  have := Finite.of_injective toCoc hbij.1
  rw [hv, Nat.card_congr T.ordEdgeEquiv, ← finsum_comp_equiv (Equiv.ofBijective toCoc hbij)]
  exact (mul_finsum _ _).symm

end StateSum

end FurtherTheory.LineStateSum
