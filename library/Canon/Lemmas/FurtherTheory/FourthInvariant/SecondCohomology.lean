/-
The second cohomology of the classifying space of a categorical group with one object.
-/
import Canon.Lemmas.CategoricalGroup.CarryCocycle
import Canon.Lemmas.FurtherTheory.FourthInvariant.PullbackFunctoriality

/-!
# `H²(BK, A)` for a categorical group `K` with one class of objects

The nerve of such a `K` is an Eilenberg-MacLane space: a triangle with all edges the unit is an
automorphism of the unit, and these multiply on tetrahedra.  So the second cohomology of the nerve
is the group of homomorphisms from the automorphisms of the unit.

* `FurtherTheory.FourthInvariant.Simplex.normalise`: a simplex with its edges carried to the unit.
* `FurtherTheory.FourthInvariant.exists_coboundary_normalise`: a cocycle is cohomologous to its
  restriction to such simplices.
* `FurtherTheory.FourthInvariant.secondCohomologyEquiv`: `H²(BK, A) = Hom(Aut 1, A)`.
* `FurtherTheory.FourthInvariant.secondCohomologyOneObject`: `H²(K(B, 2), A) = Hom(B, A)`.
-/

noncomputable section

namespace FurtherTheory.FourthInvariant

open CategoryTheory MonoidalCategory IsCategoricalGroup Simplicial

universe v u

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [IsCategoricalGroup K]

attribute [local instance] commGroupAutUnit

omit [IsCategoricalGroup K] in
/-- The associativity of a tetrahedron with all edges the unit, in terms of the scalars of its
triangles. -/
theorem unit_assoc_iff (a b c d : Aut (𝟙_ K)) :
    ((λ_ (𝟙_ K)).hom ≫ a.hom) ▷ 𝟙_ K ≫ (λ_ (𝟙_ K)).hom ≫ b.hom =
      (α_ (𝟙_ K) (𝟙_ K) (𝟙_ K)).hom ≫ 𝟙_ K ◁ ((λ_ (𝟙_ K)).hom ≫ c.hom) ≫ (λ_ (𝟙_ K)).hom ≫ d.hom ↔
    a * b = c * d := by
  have hl : ((λ_ (𝟙_ K)).hom ≫ a.hom) ▷ 𝟙_ K ≫ (λ_ (𝟙_ K)).hom ≫ b.hom =
      ((λ_ (𝟙_ K)).hom ▷ 𝟙_ K ≫ (λ_ (𝟙_ K)).hom) ≫ a.hom ≫ b.hom := by
    simp only [unitors_equal, comp_whiskerRight, Category.assoc]
    rw [rightUnitor_naturality_assoc]
  have hr : (α_ (𝟙_ K) (𝟙_ K) (𝟙_ K)).hom ≫ 𝟙_ K ◁ ((λ_ (𝟙_ K)).hom ≫ c.hom) ≫
      (λ_ (𝟙_ K)).hom ≫ d.hom = ((λ_ (𝟙_ K)).hom ▷ 𝟙_ K ≫ (λ_ (𝟙_ K)).hom) ≫ c.hom ≫ d.hom := by
    simp only [whiskerLeft_comp, Category.assoc]
    rw [leftUnitor_naturality_assoc]
    simp [unitors_equal]
  rw [hl, hr, cancel_epi, mul_comm a b, mul_comm c d]
  exact ⟨fun h => Iso.ext h, fun h => congrArg Iso.hom h⟩

namespace Simplex

variable {ι : Type} [Preorder ι]

/-- The isomorphism of a degenerate edge with the unit. -/
def unitEdge (x : Simplex K ι) (i : ι) : x.edge i i le_rfl ≅ 𝟙_ K :=
  (x.exists_unit i).choose

/-- It carries the degenerate triangle to the unitor. -/
theorem unitEdge_spec (x : Simplex K ι) (i : ι) :
    x.triangle (le_refl i) (le_refl i) ≫ (x.unitEdge i).hom =
      ((x.unitEdge i).hom ⊗ₘ (x.unitEdge i).hom) ≫ (λ_ (𝟙_ K)).hom :=
  (x.exists_unit i).choose_spec

section Normalise

variable (ψ : ∀ X : K, 𝟙_ K ≅ X)

/-- The isomorphisms of the unit with the edges of a simplex, inverse to that of `unitEdge` on the
degenerate ones. -/
def normalIso (x : Simplex K ι) (i j : ι) (p : i ≤ j) : 𝟙_ K ≅ x.edge i j p :=
  (x.unitEdge i).symm ≪≫ (ψ (x.edge i i le_rfl)).symm ≪≫ ψ (x.edge i j p)

/-- On a degenerate edge it is the inverse of `unitEdge`. -/
theorem normalIso_self (x : Simplex K ι) (i : ι) :
    x.normalIso ψ i i le_rfl = (x.unitEdge i).symm := by
  simp [normalIso]

/-- A simplex carried to one with all edges the unit. -/
def normalise (x : Simplex K ι) : Simplex K ι :=
  x.transport (fun _ _ _ => 𝟙_ K) (x.normalIso ψ)

/-- Normalising commutes with the faces and degeneracies. -/
theorem normalise_pullback {κ : Type} [Preorder κ] (x : Simplex K κ) (f : ι →o κ) :
    (x.pullback f).normalise ψ = (x.normalise ψ).pullback f :=
  rfl

/-- The edge of `x` for the label `0` and the unit for `1`. -/
def halfEdge (x : Simplex K ι) (a : Fin 2) (i j : ι) (p : i ≤ j) : K :=
  match a with
  | 0 => x.edge i j p
  | 1 => 𝟙_ K

/-- They are isomorphic to the edges of `x`. -/
def halfIso (x : Simplex K ι) (a : Fin 2) (i j : ι) (p : i ≤ j) :
    x.halfEdge a i j p ≅ x.edge i j p :=
  match a with
  | 0 => Iso.refl _
  | 1 => x.normalIso ψ i j p

/-- A simplex with the edges that start in a vertex with label `1` carried to the unit. -/
def halfNormalise (s : ι → Fin 2) (x : Simplex K ι) : Simplex K ι :=
  x.transport (fun i j p => x.halfEdge (s i) i j p) fun i j p => x.halfIso ψ (s i) i j p

/-- With all labels `0` nothing changes. -/
theorem halfNormalise_zero (x : Simplex K ι) : x.halfNormalise ψ (fun _ => 0) = x := by
  refine ext_triangle rfl fun {i j l} p q => heq_of_eq ?_
  change ((𝟙 _) ⊗ₘ (𝟙 _)) ≫ x.triangle p q ≫ 𝟙 _ = _
  rw [id_tensorHom_id, Category.id_comp, Category.comp_id]

/-- With all labels `1` the simplex is normalised. -/
theorem halfNormalise_one (x : Simplex K ι) : x.halfNormalise ψ (fun _ => 1) = x.normalise ψ :=
  rfl

/-- The scalar of a triangle, once the edges are carried to the unit. -/
def scalar (x : Simplex K ι) {i j l : ι} (p : i ≤ j) (q : j ≤ l) : Aut (𝟙_ K) :=
  haveI := IsGroupoid.all_isIso (x.triangle p q)
  (λ_ (𝟙_ K)).symm ≪≫ (x.normalIso ψ i j p ⊗ᵢ x.normalIso ψ j l q) ≪≫ asIso (x.triangle p q) ≪≫
    (x.normalIso ψ i l (p.trans q)).symm

/-- The triangles of a normalised simplex are its scalars times the unitor. -/
theorem normalise_triangle (x : Simplex K ι) {i j l : ι} (p : i ≤ j) (q : j ≤ l) :
    (x.normalise ψ).triangle p q = (λ_ (𝟙_ K)).hom ≫ (x.scalar ψ p q).hom := by
  simp [normalise, transport, scalar]

/-- The scalars of the triangles multiply on each tetrahedron. -/
theorem scalar_assoc (x : Simplex K ι) {i j l m : ι} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) :
    x.scalar ψ p q * x.scalar ψ (p.trans q) r = x.scalar ψ q r * x.scalar ψ p (q.trans r) := by
  refine (unit_assoc_iff _ _ _ _).1 ?_
  simp only [← normalise_triangle]
  exact (x.normalise ψ).triangle_assoc p q r

/-- The scalar of a triangle with one vertex is `1`. -/
theorem scalar_self (x : Simplex K ι) (i : ι) :
    x.scalar ψ (le_refl i) (le_refl i) = 1 := by
  refine Iso.ext ?_
  simp only [scalar, normalIso_self, Iso.trans_hom, Iso.symm_hom, asIso_hom, tensorIso_hom,
    Iso.symm_inv, unitEdge_spec]
  simp
  rfl

/-- The scalar of a triangle with its first edge degenerate is `1`. -/
theorem scalar_self_left (x : Simplex K ι) {i j : ι} (p : i ≤ j) :
    x.scalar ψ (le_refl i) p = 1 := by
  have h := x.scalar_assoc ψ (le_refl i) (le_refl i) p
  rw [scalar_self, one_mul] at h
  exact (mul_eq_left.1 h.symm)

/-- The scalar of a triangle with its second edge degenerate is `1`. -/
theorem scalar_self_right (x : Simplex K ι) {i j : ι} (p : i ≤ j) :
    x.scalar ψ p (le_refl j) = 1 := by
  have h := x.scalar_assoc ψ p (le_refl j) (le_refl j)
  rw [scalar_self, one_mul] at h
  exact (mul_eq_left.1 h)

/-- A normalised triangle is fixed by its scalar. -/
theorem normalise_eq_of_scalar {x y : Simplex K (Fin 3)}
    (h : x.scalar ψ (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide) =
      y.scalar ψ (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide)) :
    x.normalise ψ = y.normalise ψ := by
  refine ext_triangle rfl fun {i j l} p q => heq_of_eq ?_
  rw [normalise_triangle, normalise_triangle]
  refine congrArg (fun a : Aut (𝟙_ K) => (λ_ (𝟙_ K)).hom ≫ a.hom) ?_
  rcases eq_or_lt_of_le p with rfl | hp
  · rw [scalar_self_left, scalar_self_left]
  rcases eq_or_lt_of_le q with rfl | hq
  · rw [scalar_self_right, scalar_self_right]
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 1 := by omega
  obtain rfl : l = 2 := by omega
  exact h

end Normalise

variable (K ι) in
/-- The simplex with all edges the unit and all triangles the unitor. -/
def unitSimplex : Simplex K ι where
  edge _ _ _ := 𝟙_ K
  triangle _ _ := (λ_ (𝟙_ K)).hom
  triangle_assoc _ _ _ := by simp [unitors_equal]
  exists_unit _ := ⟨Iso.refl _, by simp⟩

/-- The simplex with all edges the unit that an automorphism of the unit on each edge carries to
the unit simplex. -/
def ofPotential (q : ι → ι → Aut (𝟙_ K)) : Simplex K ι :=
  (unitSimplex K ι).transport (fun _ _ _ => 𝟙_ K) fun i j _ => q i j

/-- The triangles are the coboundary of the automorphisms on the edges. -/
theorem ofPotential_triangle (q : ι → ι → Aut (𝟙_ K)) {i j l : ι} (p : i ≤ j) (p' : j ≤ l) :
    (ofPotential q).triangle p p' = (λ_ (𝟙_ K)).hom ≫ (q i j * q j l * (q i l)⁻¹).hom := by
  have h : q i j * q j l * (q i l)⁻¹ = (q i l)⁻¹ * (q j l * q i j) := by
    rw [mul_comm, mul_comm (q i j)]
  rw [h]
  change ((q i j).hom ⊗ₘ (q j l).hom) ≫ (λ_ (𝟙_ K)).hom ≫ (q i l).inv =
    (λ_ (𝟙_ K)).hom ≫ ((q i j).hom ≫ (q j l).hom) ≫ (q i l).inv
  rw [MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality_assoc, unitors_equal,
    rightUnitor_naturality_assoc]
  simp

omit [IsCategoricalGroup K] in
/-- The identity is the only automorphism of the unit compatible with the unitor. -/
theorem eq_refl_of_unitor {U : 𝟙_ K ≅ 𝟙_ K}
    (h : (λ_ (𝟙_ K)).hom ≫ U.hom = (U.hom ⊗ₘ U.hom) ≫ (λ_ (𝟙_ K)).hom) : U = Iso.refl _ := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality, unitors_equal,
    rightUnitor_naturality_assoc, cancel_epi] at h
  exact Iso.ext ((cancel_mono U.hom).1 (h.symm.trans (Category.id_comp _).symm))

/-- Its degenerate edges are the unit by the identity. -/
theorem unitEdge_ofPotential {q : ι → ι → Aut (𝟙_ K)} (hq : ∀ i, q i i = 1) (i : ι) :
    (ofPotential q).unitEdge i = Iso.refl (𝟙_ K) := by
  have h := (ofPotential q).unitEdge_spec i
  rw [ofPotential_triangle, hq, mul_one, inv_one, mul_one] at h
  exact eq_refl_of_unitor ((congrArg (· ≫ _) (Category.comp_id _)).symm.trans h)

/-- The scalars of its triangles are the coboundary of the automorphisms on the edges. -/
theorem scalar_ofPotential (ψ : ∀ X : K, 𝟙_ K ≅ X) {q : ι → ι → Aut (𝟙_ K)}
    (hq : ∀ i, q i i = 1) {i j l : ι} (p : i ≤ j) (p' : j ≤ l) :
    (ofPotential q).scalar ψ p p' = q i j * q j l * (q i l)⁻¹ := by
  have h (i j : ι) (p : i ≤ j) : (ofPotential q).normalIso ψ i j p = Iso.refl (𝟙_ K) := by
    rw [normalIso, unitEdge_ofPotential hq]
    exact (Iso.refl_trans _).trans (Iso.symm_self_id _)
  refine Iso.ext ((cancel_epi (λ_ (𝟙_ K)).hom).1 ?_)
  rw [← ofPotential_triangle q p p', ← normalise_triangle]
  change ((normalIso ψ _ i j p).hom ⊗ₘ (normalIso ψ _ j l p').hom) ≫ _ ≫
    (normalIso ψ _ i l _).inv = _
  rw [h, h, h]
  exact (congrArg (· ≫ _ ≫ 𝟙 (𝟙_ K)) (id_tensorHom_id (𝟙_ K) (𝟙_ K))).trans
    ((Category.id_comp _).trans (Category.comp_id _))

end Simplex

section Cochains

variable {A : Type (max u v)} [AddCommGroup A] (ψ : ∀ X : K, 𝟙_ K ≅ X)

/-- A cochain on the prism between the simplices and the normalised ones. -/
def prismNormalise {n : ℕ} (c : (classifyingSSet K) _⦋n⦌ → A) :
    (classifyingSSet K ⊗ Δ[1] : SSet) _⦋n⦌ → A :=
  fun p => c (Simplex.halfNormalise ψ (fun i => p.2 i) p.1)

/-- The coboundary on the prism is that of the nerve. -/
theorem coboundary_prismNormalise {n : ℕ} (c : (classifyingSSet K) _⦋n⦌ → A) :
    SSet.coboundary (prismNormalise ψ c) =
      prismNormalise ψ (coboundary K A n c) :=
  rfl

/-- A cocycle and its restriction to normalised simplices differ by a coboundary. -/
theorem exists_coboundary_normalise {n : ℕ}
    (c : (coboundary K A (n + 1)).ker) :
    ∃ b : (classifyingSSet K) _⦋n⦌ → A, coboundary K A n b =
      (fun x : (classifyingSSet K) _⦋n + 1⦌ => c.1 (Simplex.normalise ψ x)) - c.1 := by
  have hc : SSet.coboundary (prismNormalise ψ c.1) = 0 := by
    rw [coboundary_prismNormalise, AddMonoidHom.mem_ker.1 c.2]
    rfl
  have key := SSet.coboundary_prismCochain (prismNormalise ψ c.1)
  rw [hc, SSet.prismCochain_zero, sub_zero] at key
  exact ⟨_, key.trans (funext fun x => congrArg (fun y => c.1 (Simplex.normalise ψ x) - c.1 y)
    (Simplex.halfNormalise_zero ψ x))⟩

/-- The cochain that takes a homomorphism on the scalar of a triangle. -/
def scalarCochain (f : Additive (Aut (𝟙_ K)) →+ A) : (classifyingSSet K) _⦋2⦌ → A := fun x =>
  f (.ofMul (Simplex.scalar ψ x (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide)))

/-- This cochain is a cocycle. -/
theorem coboundary_scalarCochain (f : Additive (Aut (𝟙_ K)) →+ A) :
    coboundary K A 2 (scalarCochain ψ f) = 0 := by
  funext x
  let s (i j l : Fin 4) (p : i ≤ j) (q : j ≤ l) : A := f (.ofMul (Simplex.scalar ψ x p q))
  have h : s 0 1 2 (by decide) (by decide) + s 0 2 3 (by decide) (by decide) =
      s 1 2 3 (by decide) (by decide) + s 0 1 3 (by decide) (by decide) :=
    (map_add f _ _).symm.trans ((congrArg (fun a => f (.ofMul a)) (Simplex.scalar_assoc ψ x
      (i := 0) (j := 1) (l := 2) (m := 3) (by decide) (by decide) (by decide))).trans
        (map_add f _ _))
  have h' : coboundary K A 2 (scalarCochain ψ f) x =
      (-1 : ℤ) ^ 0 • s 1 2 3 (by decide) (by decide) +
        (-1 : ℤ) ^ 1 • s 0 2 3 (by decide) (by decide) +
        (-1 : ℤ) ^ 2 • s 0 1 3 (by decide) (by decide) +
        (-1 : ℤ) ^ 3 • s 0 1 2 (by decide) (by decide) :=
    Fin.sum_univ_four fun i => (-1 : ℤ) ^ (i : ℕ) • scalarCochain ψ f ((classifyingSSet K).δ i x)
  rw [h', Pi.zero_apply, ← sub_self (s 0 1 2 (by decide) (by decide) +
    s 0 2 3 (by decide) (by decide))]
  nth_rewrite 1 [h]
  norm_num
  abel

variable (A) in
/-- The class of the cocycle of a homomorphism. -/
def scalarClass : (Additive (Aut (𝟙_ K)) →+ A) →+ classifyingCohomology K A 2 :=
  classifyingCohomology.mk.comp (AddMonoidHom.mk'
    (fun f => ⟨scalarCochain ψ f, AddMonoidHom.mem_ker.2 (coboundary_scalarCochain ψ f)⟩)
    fun _ _ => rfl)

/-- The triangle with all edges the unit and scalar `g`. -/
def scalarTriangle (g : Aut (𝟙_ K)) : Simplex K (Fin 3) :=
  Simplex.ofPotential fun i j => if i = 0 ∧ j = 2 then g⁻¹ else 1

/-- Its scalar is `g`. -/
theorem scalar_scalarTriangle (g : Aut (𝟙_ K)) :
    (scalarTriangle g).scalar ψ (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide) =
      g := by
  refine (Simplex.scalar_ofPotential ψ (fun i => ?_) _ _).trans ?_
  · rw [if_neg]
    omega
  · simp

/-- An edge with all its edges the unit is the degenerate one. -/
theorem Simplex.ofPotential_two {q : Fin 2 → Fin 2 → Aut (𝟙_ K)} (hq : ∀ i, q i i = 1) :
    Simplex.ofPotential q = Simplex.unitSimplex K (Fin 2) := by
  refine Simplex.ext_triangle rfl fun {i j l} p p' => heq_of_eq ?_
  rw [Simplex.ofPotential_triangle]
  have h : q i j * q j l * (q i l)⁻¹ = 1 := by
    rcases eq_or_lt_of_le p with rfl | hp
    · rw [hq, one_mul, mul_inv_cancel]
    obtain rfl : j = l := by omega
    rw [hq, mul_one, mul_inv_cancel]
  rw [h]
  exact Category.comp_id _

/-- A homomorphism whose cocycle is a coboundary is zero. -/
theorem scalarClass_injective : Function.Injective (scalarClass A ψ) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => AddMonoidHom.ext fun g => ?_
  obtain ⟨b, hb⟩ := AddMonoidHom.mem_range.1 (AddSubgroup.mem_addSubgroupOf.1
    ((QuotientAddGroup.eq_zero_iff _).1 hf))
  have h (g : Aut (𝟙_ K)) : f (.ofMul g) =
      ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • b (Simplex.unitSimplex K (Fin 2)) := by
    refine (congrArg (fun a => f (.ofMul a)) (scalar_scalarTriangle ψ g)).symm.trans ?_
    refine (congrFun hb (scalarTriangle g)).symm.trans ?_
    change ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • b ((classifyingSSet K).δ i (scalarTriangle g)) = _
    refine Finset.sum_congr rfl fun i _ => congrArg (fun x => (-1 : ℤ) ^ (i : ℕ) • b x)
      (Simplex.ofPotential_two fun j => ?_)
    refine if_neg fun hj => ?_
    have h := hj.1.symm.trans hj.2
    exact absurd h (by decide)
  exact (h g.toMul).trans ((h 1).symm.trans (map_zero f))

/-- The tetrahedron with all edges the unit and scalars `g`, `h`, `g * h` and `1`. -/
def scalarTetrahedron (g h : Aut (𝟙_ K)) : Simplex K (Fin 4) :=
  Simplex.ofPotential fun i j =>
    if i = 0 ∧ j = 2 then g⁻¹ else if i ≤ 1 ∧ j = 3 then (g * h)⁻¹ else 1

/-- The scalars of its four triangles. -/
theorem scalar_scalarTetrahedron (g h : Aut (𝟙_ K)) :
    (scalarTetrahedron g h).scalar ψ (show (0 : Fin 4) ≤ 1 by decide)
        (show (1 : Fin 4) ≤ 2 by decide) = g ∧
      (scalarTetrahedron g h).scalar ψ (show (0 : Fin 4) ≤ 2 by decide)
        (show (2 : Fin 4) ≤ 3 by decide) = h ∧
      (scalarTetrahedron g h).scalar ψ (show (1 : Fin 4) ≤ 2 by decide)
        (show (2 : Fin 4) ≤ 3 by decide) = g * h ∧
      (scalarTetrahedron g h).scalar ψ (show (0 : Fin 4) ≤ 1 by decide)
        (show (1 : Fin 4) ≤ 3 by decide) = 1 := by
  have hq (i : Fin 4) : (if i = 0 ∧ i = 2 then g⁻¹ else if i ≤ 1 ∧ i = 3 then (g * h)⁻¹ else 1) =
      1 := by
    rw [if_neg (by omega), if_neg (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine (Simplex.scalar_ofPotential ψ hq _ _).trans ?_ <;> simp

/-- The value of a cocycle on normalised triangles is a homomorphism of the scalar, up to a
constant. -/
theorem exists_hom_of_cocycle (c : (coboundary K A 2).ker) :
    ∃ f : Additive (Aut (𝟙_ K)) →+ A, ∀ g : Aut (𝟙_ K), f (.ofMul g) =
      c.1 (Simplex.normalise ψ (scalarTriangle g)) -
        c.1 (Simplex.normalise ψ (scalarTriangle 1)) := by
  let F (g : Aut (𝟙_ K)) : A := c.1 (Simplex.normalise ψ (scalarTriangle g))
  have hF (g h : Aut (𝟙_ K)) : F (g * h) + F 1 = F g + F h := by
    have hx (x : Simplex K (Fin 3)) : c.1 (x.normalise ψ) = F (x.scalar ψ
        (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide)) :=
      congrArg c.1 (Simplex.normalise_eq_of_scalar ψ (scalar_scalarTriangle ψ _).symm)
    obtain ⟨h₁, h₂, h₃, h₄⟩ := scalar_scalarTetrahedron ψ g h
    let W : (classifyingSSet K) _⦋3⦌ := scalarTetrahedron g h
    have e₀ : c.1 ((classifyingSSet K).δ 0 (Simplex.normalise ψ W)) = F (g * h) :=
      (hx ((classifyingSSet K).δ 0 W)).trans (congrArg F h₃)
    have e₁ : c.1 ((classifyingSSet K).δ 1 (Simplex.normalise ψ W)) = F h :=
      (hx ((classifyingSSet K).δ 1 W)).trans (congrArg F h₂)
    have e₂ : c.1 ((classifyingSSet K).δ 2 (Simplex.normalise ψ W)) = F 1 :=
      (hx ((classifyingSSet K).δ 2 W)).trans (congrArg F h₄)
    have e₃ : c.1 ((classifyingSSet K).δ 3 (Simplex.normalise ψ W)) = F g :=
      (hx ((classifyingSSet K).δ 3 W)).trans (congrArg F h₁)
    have key := (Fin.sum_univ_four fun i => (-1 : ℤ) ^ (i : ℕ) •
      c.1 ((classifyingSSet K).δ i (Simplex.normalise ψ W))).symm.trans
        (congrFun (AddMonoidHom.mem_ker.1 c.2) (Simplex.normalise ψ W))
    rw [e₀, e₁, e₂, e₃] at key
    norm_num at key
    refine sub_eq_zero.1 (Eq.trans ?_ key)
    abel
  refine ⟨AddMonoidHom.mk' (fun g => F g.toMul - F 1) fun g h => ?_, fun g => rfl⟩
  have := hF g.toMul h.toMul
  rw [toMul_add, eq_sub_of_add_eq this]
  abel

/-- Every class is that of a homomorphism. -/
theorem scalarClass_surjective : Function.Surjective (scalarClass A ψ) := by
  intro κ
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective _ κ
  obtain ⟨f, hf⟩ := exists_hom_of_cocycle ψ c
  obtain ⟨b, hb⟩ := exists_coboundary_normalise ψ c
  refine ⟨f, QuotientAddGroup.eq.2 (AddSubgroup.mem_addSubgroupOf.2 (AddMonoidHom.mem_range.2
    ⟨(fun _ => c.1 (Simplex.normalise ψ (scalarTriangle 1))) - b, ?_⟩))⟩
  rw [map_sub, hb]
  funext x
  have hx : c.1 (Simplex.normalise ψ x) = scalarCochain ψ f x +
      c.1 (Simplex.normalise ψ (scalarTriangle 1)) := by
    refine (congrArg c.1 (Simplex.normalise_eq_of_scalar ψ
      (scalar_scalarTriangle ψ _).symm)).trans ?_
    exact (sub_eq_iff_eq_add.1 (hf _).symm)
  have h₁ : coboundary K A 1
      (fun _ => c.1 (Simplex.normalise ψ (scalarTriangle 1))) x =
        c.1 (Simplex.normalise ψ (scalarTriangle 1)) := by
    refine (Fin.sum_univ_three fun i => (-1 : ℤ) ^ (i : ℕ) •
      c.1 (Simplex.normalise ψ (scalarTriangle 1))).trans ?_
    simp
  change _ - (c.1 (Simplex.normalise ψ x) - c.1 x) = - scalarCochain ψ f x + c.1 x
  rw [h₁, hx]
  abel

variable (A) in
/-- **`H²(BK, A) = Hom(Aut 1, A)`** for a categorical group `K` with one class of objects. -/
def secondCohomologyEquiv :
    (Additive (Aut (𝟙_ K)) →+ A) ≃+ classifyingCohomology K A 2 :=
  AddEquiv.ofBijective (scalarClass A ψ) ⟨scalarClass_injective ψ, scalarClass_surjective ψ⟩

end Cochains

section OneObject

open GrCategoryModel TensorCat TensorCat.DeltaCategory

variable (B : Type) [CommGroup B]

/-- The constant cocycle is one. -/
instance fact_one : Fact (@groupCohomology.IsMulActionCocycle₃ Unit B _ _
    (MulAction.compHom B (1 : Unit →* MulAut B)).toSMul (1 : Unit × Unit × Unit → B)) :=
  (groupCohomology.isMulCocycle₃OnProd_iff (ω := (1 : Unit × Unit × Unit → B)).2
    fun _ _ _ _ => by simp).fact_isMulActionCocycle₃

/-- The categorical group with one object and the automorphisms `B`, a model of `K(B, 2)`. -/
abbrev OneObject : Type := GrCategory (1 : Unit →* MulAut B) (1 : Unit × Unit × Unit → B)

/-- The automorphisms of its object. -/
def autOneObject : Aut (𝟙_ (OneObject B)) ≃* B where
  toFun a := scalar a.hom
  invFun b := autScalar _ _ b
  left_inv _ := Iso.ext (hom_ext rfl)
  right_inv _ := rfl
  map_mul' _ _ := mul_comm _ _

/-- **`H²(K(B, 2), A) = Hom(B, A)`.** -/
def secondCohomologyOneObject (A : Type) [AddCommGroup A] :
    classifyingCohomology (OneObject B) A 2 ≃+ (Additive B →+ A) :=
  (secondCohomologyEquiv A fun _ : OneObject B =>
      unitIsoOfEq _ _ (Subsingleton.elim (α := Unit) _ _)).symm.trans
    (autOneObject B).toAdditive.addMonoidHomCongrLeft

end OneObject

end FurtherTheory.FourthInvariant

end
