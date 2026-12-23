/-
The cylinders of pointed categories over the three-torus.
-/
import Canon.Lemmas.FurtherTheory.CraneYetter.PointedClasses
import Canon.Lemmas.SingularHomology.TorusBetti
import Canon.Lemmas.Triangulation.TorusKuhnCellSimplices

/-!
# Pointed categories on the three-torus

On the torus `ℝ³ / ℤ³` cut into cubes and simplices the edges that cross a wall `xⱼ = 0` give
three closed labellings of the edges, and their products in pairs three 2-cocycles whose pairings
with them form a triangular matrix: on the diagonal only one tetrahedron, in the cube at the
corner, contributes.

## Main definitions

* `FurtherTheory.CraneYetter.wrap`: the signed crossing of a wall by an edge.
* `FurtherTheory.CraneYetter.wallCocycle`: the combinations of the products of two crossings.
* `FurtherTheory.CraneYetter.wallPairing`: the pairing of a 2-cochain with the crossings.

## Main results

* `FurtherTheory.CraneYetter.rank_cylinderOperator_pointed_torus`: the image of the state sum of a
  cylinder has for its dimension the cube of the number of transparent elements.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex AlgebraicTopology
open Module CraneYetter CraneYetter.TrivialBraiding TriangulationB TorusKuhn TorusKuhn.LiftedCell

noncomputable section

namespace FurtherTheory.CraneYetter

/-- The crossing of the wall of the coordinate `j` by the edge from `u` to `v`. -/
def wrap (j : Fin 3) (u v : Fin (3 ^ 3)) : ℤ :=
  if (u : ℕ) / 3 ^ (j : ℕ) % 3 = 2 ∧ (v : ℕ) / 3 ^ (j : ℕ) % 3 = 0 then 1
  else if (u : ℕ) / 3 ^ (j : ℕ) % 3 = 0 ∧ (v : ℕ) / 3 ^ (j : ℕ) % 3 = 2 then -1 else 0

/-- The tetrahedron in the corner cube that crosses the walls of `l + 1`, `l + 2` and `l` in the
order of its vertices. -/
def cornerVertices (l : Fin 3) : Finset (Fin (3 ^ 3)) :=
  {0, Fin.ofNat _ (2 * 3 ^ ((l + 1 : Fin 3) : ℕ)),
    Fin.ofNat _ (2 * 3 ^ ((l + 1 : Fin 3) : ℕ) + 2 * 3 ^ ((l + 2 : Fin 3) : ℕ)),
    Fin.ofNat _ 26}

set_option maxRecDepth 100000 in
/-- On a triangle the crossings add up. -/
theorem wrap_add : ∀ c ∈ cells 2, ∀ u ∈ vertices c, ∀ v ∈ vertices c, u < v →
    ∀ w ∈ vertices c, v < w → ∀ j, wrap j u v + wrap j v w = wrap j u w := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The products of two crossings add up to zero on the faces of a tetrahedron, and below the
diagonal no tetrahedron, on it only that of the corner, crosses all three walls. -/
theorem wrap_tetrahedron : ∀ c ∈ cells 3, ∀ u ∈ vertices c, ∀ v ∈ vertices c, u < v →
    ∀ w ∈ vertices c, v < w → ∀ x ∈ vertices c, w < x → ∀ l : Fin 3,
      wrap (l + 1) v w * wrap (l + 2) w x - wrap (l + 1) u w * wrap (l + 2) w x +
          wrap (l + 1) u v * wrap (l + 2) v x - wrap (l + 1) u v * wrap (l + 2) v w = 0 ∧
        ∀ l', l ≤ l' → wrap (l + 1) u v * wrap (l + 2) v w * wrap l' w x =
          if l' = l ∧ vertices c = cornerVertices l then -1 else 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The tetrahedra of the corner belong to the torus. -/
theorem exists_corner_cell : ∀ l, ∃ c ∈ cells 3, vertices c = cornerVertices l := by
  decide +kernel

/-- The tetrahedron of the corner as a simplex of the torus. -/
theorem exists_cornerSimplex (l : Fin 3) :
    ∃ s : (triangulation 3).Simplex 3, s.1 = cornerVertices l := by
  obtain ⟨c, hc, hv⟩ := exists_corner_cell l
  exact ⟨⟨vertices c, vertices_mem_faces (by norm_num) hc,
    (card_vertices 3 (by norm_num) c hc).1⟩, hv⟩

/-- The lifted cell below a simplex contains its vertices. -/
theorem exists_cell_vertices {n : ℕ} (s : (triangulation 3).Simplex n) :
    ∃ c ∈ cells n, vertices c = s.1 ∧ ∀ i, s.vertex i ∈ vertices c := by
  obtain ⟨-, c, hc, hs⟩ := exists_cell_of_simplex s
  exact ⟨c, hc, hs, fun i => hs ▸ Finset.orderEmbOfFin_mem _ _ _⟩

/-- The crossings of one wall are closed, with any multiple. -/
theorem isClosedLabelling_wrap {F : Type} [Field F] (j : Fin 3) (y : F) :
    IsClosedLabelling (triangulation 3) fun u v => (wrap j u v : F) * y := by
  intro t
  obtain ⟨s, rfl⟩ := (ordTriangleEquivSimplex (T := triangulation 3)).surjective t
  obtain ⟨c, hc, -, hm⟩ := exists_cell_vertices s
  have h := wrap_add c hc _ (hm 0) _ (hm 1) (s.vertex.strictMono (by decide)) _ (hm 2)
    (s.vertex.strictMono (by decide)) j
  change (wrap j (s.vertex 0) (s.vertex 1) : F) * y + (wrap j (s.vertex 1) (s.vertex 2) : F) * y -
    (wrap j (s.vertex 0) (s.vertex 2) : F) * y = 0
  rw [← h, Int.cast_add]
  ring

variable (F : Type) [Field F]

/-- The combination with coefficients `x` of the products of the crossings of two walls. -/
def wallCocycle : (Fin 3 → F) →ₗ[F] ((triangulation 3).Simplex 2 → F) where
  toFun x q := ∑ l : Fin 3,
    (wrap (l + 1) (q.vertex 0) (q.vertex 1) * wrap (l + 2) (q.vertex 1) (q.vertex 2) : ℤ) • x l
  map_add' x y := funext fun q => by simp [Finset.sum_add_distrib]
  map_smul' r x := funext fun q => by simp [Finset.mul_sum, mul_left_comm]

/-- The products of two crossings are cocycles. -/
theorem coboundary_wallCocycle (x : Fin 3 → F) :
    simplicialCoboundaryTwo F (triangulation 3) (wallCocycle F x) = 0 := by
  funext s
  obtain ⟨c, hc, -, hm⟩ := exists_cell_vertices s
  have h := fun l => (wrap_tetrahedron c hc _ (hm 0) _ (hm 1) (s.vertex.strictMono (by decide))
    _ (hm 2) (s.vertex.strictMono (by decide)) _ (hm 3) (s.vertex.strictMono (by decide)) l).1
  rw [simplicialCoboundaryTwo_apply, Fin.sum_univ_four, Pi.zero_apply]
  simp only [wallCocycle, LinearMap.coe_mk, AddHom.coe_mk, vertex_face,
    show (0 : Fin 4).succAbove 0 = 1 from rfl, show (0 : Fin 4).succAbove 1 = 2 from rfl,
    show (0 : Fin 4).succAbove 2 = 3 from rfl,
    show (1 : Fin 4).succAbove 0 = 0 from rfl, show (1 : Fin 4).succAbove 1 = 2 from rfl,
    show (1 : Fin 4).succAbove 2 = 3 from rfl,
    show (2 : Fin 4).succAbove 0 = 0 from rfl, show (2 : Fin 4).succAbove 1 = 1 from rfl,
    show (2 : Fin 4).succAbove 2 = 3 from rfl,
    show (3 : Fin 4).succAbove 0 = 0 from rfl, show (3 : Fin 4).succAbove 1 = 1 from rfl,
    show (3 : Fin 4).succAbove 2 = 2 from rfl,
    Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_one_sq,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, show (-1 : ℤ) ^ 3 = -1 from rfl, neg_smul,
    ← sub_eq_add_neg, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun l _ => ?_
  simp only [← sub_smul, ← add_smul, h l, zero_smul]

variable (o : (triangulation 3).Orientation 3)

/-- The pairing of a 2-cochain with the crossings of the walls. -/
def wallPairing : ((triangulation 3).Simplex 2 → F) →ₗ[F] Fin 3 → F where
  toFun f l := ∑ s : (triangulation 3).Simplex 3,
    (((o.sign s : ℤˣ) : ℤ) * wrap l (s.vertex 2) (s.vertex 3)) • f (s.face 3)
  map_add' f g := funext fun l => by simp [Finset.sum_add_distrib]
  map_smul' r f := funext fun l => by simp [Finset.mul_sum, mul_left_comm]

/-- The pairing kills the coboundaries. -/
theorem wallPairing_coboundary (e : (triangulation 3).Simplex 1 → F) :
    wallPairing F o (simplicialCoboundaryOne F (triangulation 3) e) = 0 := by
  obtain ⟨p, rfl⟩ := edgeCochain_surjective (triangulation 3) e
  funext l
  refine Eq.trans ?_ (sum_sign_alternating_faces o fun q : (triangulation 3).Simplex 2 =>
    wrap l (q.vertex 1) (q.vertex 2) • p (q.vertex 0) (q.vertex 1))
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_smul]
  refine congrArg _ ?_
  obtain ⟨c, hc, -, hm⟩ := exists_cell_vertices (s.face 0)
  have h := wrap_add c hc _ (hm 0) _ (hm 1) ((s.face 0).vertex.strictMono (by decide)) _ (hm 2)
    ((s.face 0).vertex.strictMono (by decide)) l
  simp only [coboundary_edgeCochain, edgeSum, vertex_face,
    show (0 : Fin 4).succAbove 0 = 1 from rfl, show (0 : Fin 4).succAbove 1 = 2 from rfl,
    show (0 : Fin 4).succAbove 2 = 3 from rfl, show (3 : Fin 4).succAbove 0 = 0 from rfl,
    show (3 : Fin 4).succAbove 1 = 1 from rfl, show (3 : Fin 4).succAbove 2 = 2 from rfl] at h ⊢
  rw [Fin.sum_univ_four]
  simp only [zsmul_eq_mul, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, show (0 : Fin 4).succAbove 0 = 1 from rfl,
    show (0 : Fin 4).succAbove 1 = 2 from rfl, show (0 : Fin 4).succAbove 2 = 3 from rfl,
    show (1 : Fin 4).succAbove 0 = 0 from rfl, show (1 : Fin 4).succAbove 1 = 2 from rfl,
    show (1 : Fin 4).succAbove 2 = 3 from rfl,
    show (2 : Fin 4).succAbove 0 = 0 from rfl, show (2 : Fin 4).succAbove 1 = 1 from rfl,
    show (2 : Fin 4).succAbove 2 = 3 from rfl,
    show (3 : Fin 4).succAbove 0 = 0 from rfl, show (3 : Fin 4).succAbove 1 = 1 from rfl,
    show (3 : Fin 4).succAbove 2 = 2 from rfl, ← h]
  push_cast
  ring

/-- The pairing of the products of two crossings is triangular with signs on the diagonal. -/
theorem exists_wallPairing_wallCocycle :
    ∃ σ : Fin 3 → ℤˣ, ∀ {A : Type} [AddCommGroup A] (φ : F →+ A) (x : Fin 3 → F) l,
      (∀ l', l < l' → φ (x l') = 0) →
        φ (wallPairing F o (wallCocycle F x) l) = (σ l : ℤ) • φ (x l) := by
  choose t ht using exists_cornerSimplex
  refine ⟨fun l => -o.sign (t l), fun {A} _ φ x l hx => ?_⟩
  simp only [wallPairing, wallCocycle, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum, smul_smul,
    map_sum, map_zsmul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  rw [Finset.sum_eq_single l]
  rotate_left
  · intro l' _ hl'
    rcases lt_or_gt_of_ne hl' with h | h
    · refine smul_eq_zero_of_left (Finset.sum_eq_zero fun s _ => ?_) _
      obtain ⟨c, hc, -, hm⟩ := exists_cell_vertices s
      have h' := (wrap_tetrahedron c hc _ (hm 0) _ (hm 1) (s.vertex.strictMono (by decide))
        _ (hm 2) (s.vertex.strictMono (by decide)) _ (hm 3) (s.vertex.strictMono (by decide))
        l').2 l h.le
      simp only [vertex_face, show (3 : Fin 4).succAbove 0 = 0 from rfl,
        show (3 : Fin 4).succAbove 1 = 1 from rfl, show (3 : Fin 4).succAbove 2 = 2 from rfl]
      rw [mul_assoc]
      exact mul_eq_zero_of_right _ (((mul_comm _ _).trans h').trans
        (if_neg fun h'' => hl' h''.1.symm))
    · rw [hx l' h, smul_zero]
  · simp
  refine congrArg (· • φ (x l)) ?_
  rw [Finset.sum_eq_single (t l)]
  rotate_left
  · intro s _ hs
    obtain ⟨c, hc, hcs, hm⟩ := exists_cell_vertices s
    have h' := (wrap_tetrahedron c hc _ (hm 0) _ (hm 1) (s.vertex.strictMono (by decide))
      _ (hm 2) (s.vertex.strictMono (by decide)) _ (hm 3) (s.vertex.strictMono (by decide))
      l).2 l le_rfl
    simp only [vertex_face, show (3 : Fin 4).succAbove 0 = 0 from rfl,
      show (3 : Fin 4).succAbove 1 = 1 from rfl, show (3 : Fin 4).succAbove 2 = 2 from rfl]
    rw [mul_assoc]
    exact mul_eq_zero_of_right _ (((mul_comm _ _).trans h').trans
      (if_neg fun h'' => hs (Subtype.ext (hcs.symm.trans (h''.2.trans (ht l).symm)))))
  · simp
  obtain ⟨c, hc, hcs, hm⟩ := exists_cell_vertices (t l)
  have h' := (wrap_tetrahedron c hc _ (hm 0) _ (hm 1) ((t l).vertex.strictMono (by decide))
    _ (hm 2) ((t l).vertex.strictMono (by decide)) _ (hm 3) ((t l).vertex.strictMono (by decide))
    l).2 l le_rfl
  simp only [vertex_face, show (3 : Fin 4).succAbove 0 = 0 from rfl,
    show (3 : Fin 4).succAbove 1 = 1 from rfl, show (3 : Fin 4).succAbove 2 = 2 from rfl]
  rw [mul_assoc]
  refine (congrArg (_ * ·) (((mul_comm _ _).trans h').trans
    (if_pos ⟨rfl, hcs.trans (ht l)⟩))).trans ?_
  rw [mul_neg_one, Units.val_neg]

variable {F} {k : Type} [Field k] (b : Bicharacter F k)

/-- The elements that braid trivially with every element both ways round. -/
def transparent : AddSubgroup F where
  carrier := {x | ∀ y, b.toFun x y * b.toFun y x = 1}
  zero_mem' y := by
    have h := b.map_add_left 0 0 y
    have h' := b.map_add_right y 0 0
    rw [add_zero] at h h'
    rw [left_eq_mul.1 h, left_eq_mul.1 h', mul_one]
  add_mem' hx hx' y := by
    rw [b.map_add_left, b.map_add_right, mul_mul_mul_comm, hx y, hx' y, mul_one]
  neg_mem' {x} hx y := by
    have h := b.map_add_left x (-x) y
    have h' := b.map_add_right y x (-x)
    have h₀ := b.map_add_left 0 0 y
    have h₀' := b.map_add_right y 0 0
    rw [add_zero] at h₀ h₀'
    rw [add_neg_cancel, left_eq_mul.1 h₀] at h
    rw [add_neg_cancel, left_eq_mul.1 h₀'] at h'
    rw [eq_inv_of_mul_eq_one_right h.symm, eq_inv_of_mul_eq_one_right h'.symm, ← mul_inv, hx y,
      inv_one]

variable [Finite F] [CharZero k]

/-- **The three-torus.** The state sum of every oriented cylinder over the triangulated three-torus
has the rank `|R| ^ 3`, for the elements `R` that braid trivially with every element. -/
theorem rank_cylinderOperator_pointed_torus (Z : (triangulation 3).Cylinder)
    {o : (triangulation 3).Orientation 3} (ε : Z.Orientation o) :
    (cylinderOperator k (TensorCat.Pointed.quadraticTwist b) TensorCat.Pointed.mk
        (fun p q r s => TensorCat.Pointed.homBasis
          ((TensorCat.Pointed.mk p : TensorCat.Pointed b) ⊗ TensorCat.Pointed.mk q)
          (TensorCat.Pointed.mk r ⊗ TensorCat.Pointed.mk s)) Z ε).rank =
      Nat.card {x : F // ∀ y, b.toFun x y * b.toFun y x = 1} ^ 3 := by
  classical
  rw [rank_cylinderOperator_pointed b Z ε]
  obtain ⟨σ, hσ⟩ := exists_wallPairing_wallCocycle F o
  let Ψ : (Fin 3 → F) →ₗ[F] Classes F (triangulation 3) :=
    Submodule.mkQ _ ∘ₗ (wallCocycle F).codRestrict _ fun x =>
      LinearMap.mem_ker.2 (coboundary_wallCocycle F x)
  have hinj : Function.Injective Ψ := by
    refine (injective_iff_map_eq_zero Ψ).2 fun x hx =>
      funext fun l => ?_
    induction l using WellFoundedGT.induction with | ind l hl => ?_
    obtain ⟨e, he⟩ := (Submodule.Quotient.mk_eq_zero _).1 hx
    have h := congrFun (congrArg (wallPairing F o) he) l
    rw [wallPairing_coboundary] at h
    change (0 : F) = AddMonoidHom.id F (wallPairing F o (wallCocycle F x) l) at h
    rw [hσ _ x l hl, AddMonoidHom.id_apply] at h
    rcases Int.units_eq_one_or (σ l) with hl | hl <;> simpa [hl] using h.symm
  have : Finite (Classes F (triangulation 3)) := Quotient.finite _
  have hbij : Function.Bijective Ψ := hinj.bijective_of_nat_card_le (le_of_eq (by
    rw [natCard_classes, Nat.card_fun, Nat.card_fin,
      (Manifold.FlatTorus.finite_and_finrank_homology F 3 2).2]
    rfl))
  let R := {x : F // ∀ y, b.toFun x y * b.toFun y x = 1}
  have hcard : Nat.card {x : Fin 3 → F // ∀ l, ∀ y, b.toFun (x l) y * b.toFun y (x l) = 1} =
      Nat.card R ^ 3 := by
    rw [Nat.card_congr (Equiv.subtypePiEquivPi
      (p := fun (_ : Fin 3) (x : F) => ∀ y, b.toFun x y * b.toFun y x = 1)), Nat.card_fun,
      Nat.card_fin]
  rw [← hcard]
  refine (Nat.card_congr ((Equiv.ofBijective Ψ hbij).subtypeEquiv fun x => ?_)).symm
  constructor
  · intro hx
    refine ⟨(stateEquiv b (triangulation 3)).symm ⟨wallCocycle F x,
      LinearMap.mem_ker.2 (coboundary_wallCocycle F x)⟩,
      congrArg Submodule.Quotient.mk (Equiv.apply_symm_apply _ _), fun a ha => ?_⟩
    rw [endFactor_eq_symmetrised b o _ ha]
    refine finprod_eq_one_of_forall_eq_one fun s => ?_
    have hmem : ∀ q, wallCocycle F x q ∈ transparent b := fun q => by
      simp only [wallCocycle, LinearMap.coe_mk, AddHom.coe_mk]
      exact AddSubgroup.sum_mem _ fun l _ => AddSubgroup.zsmul_mem (transparent b) (hx l) _
    exact (congrArg (· ^ ((o.sign s : ℤˣ) : ℤ)) (hmem _ _)).trans (one_zpow _)
  · rintro ⟨γ, hγ, hgood⟩
    intro l
    induction l using WellFoundedGT.induction with | ind l hl => ?_
    intro y
    obtain ⟨e, he⟩ := (classOf_eq_iff b
      (β := (stateEquiv b (triangulation 3)).symm ⟨wallCocycle F x,
        LinearMap.mem_ker.2 (coboundary_wallCocycle F x)⟩)).1
      (hγ.trans (congrArg Submodule.Quotient.mk (Equiv.apply_symm_apply _ _)).symm)
    rw [Equiv.apply_symm_apply] at he
    have hpair := congrFun (congrArg (wallPairing F o) he) l
    rw [wallPairing_coboundary, map_sub, Pi.sub_apply, Pi.zero_apply, eq_comm,
      sub_eq_zero] at hpair
    let β : F →+ F →+ Additive kˣ := AddMonoidHom.mk'
      (fun x => AddMonoidHom.mk' (fun y => Additive.ofMul (b.toFun x y * b.toFun y x))
        fun y y' => congrArg Additive.ofMul (by
          rw [b.map_add_right, b.map_add_left, mul_mul_mul_comm]
          rfl))
      fun x x' => AddMonoidHom.ext fun y => congrArg Additive.ofMul (by
        rw [b.map_add_right, b.map_add_left, mul_mul_mul_comm]
        rfl)
    have h0 := congrArg Additive.ofMul (hgood _ (isClosedLabelling_wrap l y))
    rw [endFactor_eq_symmetrised b o γ (isClosedLabelling_wrap l y), finprod_eq_prod_of_fintype,
      ofMul_prod, ofMul_one] at h0
    simp only [ofMul_zpow] at h0
    have hsum : β (wallPairing F o (stateEquiv b (triangulation 3) γ).1 l) y = 0 := by
      simp only [wallPairing, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
        AddMonoidHom.finsetSum_apply]
      refine (Finset.sum_congr rfl fun s _ => ?_).trans h0
      rw [map_zsmul, AddMonoidHom.zsmul_apply, mul_smul, ← map_zsmul, zsmul_eq_mul,
        (face_ordTetrahedronEquiv s).2.2.2]
      rfl
    rw [hpair] at hsum
    change (β.flip y) (wallPairing F o (wallCocycle F x) l) = 0 at hsum
    rw [hσ _ x l fun l' hl' => congrArg Additive.ofMul (hl l' hl' y)] at hsum
    change ((σ l : ℤˣ) : ℤ) • β (x l) y = 0 at hsum
    have hσl : β (x l) y = 0 := by
      rcases Int.units_eq_one_or (σ l) with hl | hl <;> simpa [hl] using hsum
    exact Additive.ofMul.injective hσl

end FurtherTheory.CraneYetter
