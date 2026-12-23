import Canon.Lemmas.Checks.DouglasReutter.WeightsNonzero
import Canon.Lemmas.DouglasReutter.Moves.TwoFour
import Canon.Lemmas.Links2.Proofs.DouglasReutter.FamilyChoice

/-!
# The identity of the (1,5) move from the local identity

The identity of the bistellar move of one 4-simplex for five, with arbitrary simple labels and
vectors on the common boundary and arbitrary complete families inside, gives the local identity of
the state sum of Douglas and Reutter.  In characteristic zero the converse holds as well: both
sides are linear in the vectors at the tetrahedra, and the given labels and families are part of a
complete choice of representatives.

## Main result

* `Published2.Links.BistellarMove.identityOneFive_of_isLocalIdentity`.
-/

open CategoryTheory Bicategory SemistrictMonoidal DouglasReutter DouglasReutter.Locality
open Function Set
open DouglasReutter.Moves

universe w' w v u

namespace Published2.Links.BistellarMove

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)]
  {M : SemistrictMonoidal B} {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)

section Linear

/-- A contraction of linear functions is linear. -/
theorem isLinearMap_contraction {A X : B} {f g : A ⟶ X} {V : Type*} [AddCommGroup V] [Module k V]
    {φ : (f ⟶ g) → (g ⟶ f) → V → k} (hφ : ∀ x y, IsLinearMap k (φ x y)) :
    IsLinearMap k fun v => contraction h S f g fun x y => φ x y v := by
  constructor <;> intros <;>
    simp only [contraction, (hφ _ _).map_add, (hφ _ _).map_smul, Finset.sum_add_distrib,
      Finset.smul_sum]

omit [IsAlgClosed k] in
/-- A linear function times a number is linear. -/
theorem isLinearMap_mul_const {V : Type*} [AddCommGroup V] [Module k V] {φ : V → k} (c : k)
    (hφ : IsLinearMap k φ) : IsLinearMap k fun v => φ v * c := by
  constructor <;> intros <;> simp only [hφ.map_add, hφ.map_smul, add_mul, smul_mul_assoc]

omit [IsAlgClosed k] in
/-- A number times a linear function is linear. -/
theorem isLinearMap_const_mul {V : Type*} [AddCommGroup V] [Module k V] {φ : V → k} (c : k)
    (hφ : IsLinearMap k φ) : IsLinearMap k fun v => c * φ v := by
  constructor <;> intros <;> simp only [hφ.map_add, hφ.map_smul, mul_add, mul_smul_comm]

omit [IsAlgClosed k] in
/-- Two linear functions that agree on the basis are equal. -/
theorem eq_of_homBasis {A X : B} {f g : A ⟶ X} {φ ψ : (f ⟶ g) → k} (hφ : IsLinearMap k φ)
    (hψ : IsLinearMap k ψ) (H : ∀ i, φ (homBasis h f g i) = ψ (homBasis h f g i)) :
    ∀ a, φ a = ψ a :=
  LinearMap.congr_fun ((homBasis h f g).ext (f₁ := hφ.mk' φ) (f₂ := hψ.mk' ψ) H)

/-- Two linear functions that agree on the dual family are equal. -/
theorem eq_of_homDual {A X : B} {f g : A ⟶ X} {φ ψ : (g ⟶ f) → k} (hφ : IsLinearMap k φ)
    (hψ : IsLinearMap k ψ) (H : ∀ i, φ (homDual h S f g i) = ψ (homDual h S f g i)) :
    ∀ a, φ a = ψ a := by
  have := h.isPerfPair_tracePairing S g f
  refine LinearMap.congr_fun (((homBasis h f g).dualBasis.map
    (h.tracePairing S g f).toPerfPair.symm).ext (f₁ := hφ.mk' φ) (f₂ := hψ.mk' ψ) fun i => ?_)
  rw [Module.Basis.map_apply, Module.Basis.coe_dualBasis]
  exact H i

end Linear

section Weights

variable {V : Type*} [LinearOrder V] {ρ : Palette M} {R : Choice ρ V} {σ : Finset V → ℤˣ}
  {f : Finset V → Label ρ k}

/-- In characteristic zero a vertex has a weight that is not zero. -/
theorem weight_vertex_ne_zero [CharZero k] (x : V) : weight h S R σ f {x} ≠ 0 := by
  rw [weight, if_pos (Finset.card_singleton x)]
  exact inv_ne_zero (Checks.DouglasReutterWeights.dim_ne_zero (P := P) h)

/-- In characteristic zero an edge with an object of the choice has a weight that is not zero. -/
theorem weight_edge_ne_zero [CharZero k] {e : Finset V} (he : e.card = 2) {A : B} {hA : A ∈ R.obj e}
    (hf : f e = Label.ofObj R hA) : weight h S R σ f e ≠ 0 := by
  rw [weight, if_neg (by omega), if_pos he, hf, edgeWeight]
  exact (if_pos hA).trans_ne (inv_ne_zero (Checks.DouglasReutterWeights.simpleDim_ne_zero h S _))

/-- A triangle with a 1-morphism of the choice between the objects of its edges has a weight that
is not zero. -/
theorem weight_tri_ne_zero {x y z : V} (hxy : x < y) (hyz : y < z) {A X Y : B}
    {hA : A ∈ R.obj {x, y}} {hX : X ∈ R.obj {y, z}} {hY : Y ∈ R.obj {x, z}}
    (ha : f {x, y} = Label.ofObj R hA) (hb : f {y, z} = Label.ofObj R hX)
    (hc : f {x, z} = Label.ofObj R hY) {g : ρ.hom A X Y}
    (hf : f {x, y, z} = Label.ofTri g) (hg : g.1 ∈ R.hom {x, y, z} A X Y) :
    weight h S R σ f {x, y, z} ≠ 0 := by
  have := ρ.simple_of_mem g.2
  rw [weight_triple h S R σ f hxy hyz, ha, hb, hc, hf, triWeight]
  exact (if_pos ⟨rfl, rfl, rfl, hg⟩).trans_ne (h.dim_ne_zero S g.1)

/-- A tetrahedron with the labels of its triangles and an index has a weight that is not zero. -/
theorem weight_tet_ne_zero {x y z u : V} (hxy : x < y) (hyz : y < z) (hzu : z < u)
    {τ : TetLabel ρ} {i : Fin (Module.finrank k (τ.left ⟶ τ.right))}
    (h₀ : f {y, z, u} = Label.ofTri τ.t₁₂₃) (h₁ : f {x, z, u} = Label.ofTri τ.t₀₂₃)
    (h₂ : f {x, y, u} = Label.ofTri τ.t₀₁₃) (h₃ : f {x, y, z} = Label.ofTri τ.t₀₁₂)
    (hf : f {x, y, z, u} = Label.ofTet τ i) : weight h S R σ f {x, y, z, u} ≠ 0 := by
  rw [weight_quad h S R σ f hxy hyz hzu, h₀, h₁, h₂, h₃, hf, tetWeight]
  exact (if_pos ⟨rfl, rfl, rfl, rfl⟩).trans_ne one_ne_zero

end Weights

section Sums

variable {ρ : Palette M} {R : Choice ρ (Fin 6)} {σ : Finset (Fin 6) → ℤˣ}
  {D : Finset (Finset (Fin 6))} {f : Finset (Fin 6) → Label ρ k}

omit [IsAlgClosed k] in
/-- A member of a family that lists the 1-morphisms of a triangle, as one of the palette. -/
def member {t : Finset (Fin 6)} {A X Y : B} {F : HomFamily (M.tensorObj A X) Y}
    (hF : R.hom t A X Y = range F.hom) (i : Fin F.card) : ρ.hom A X Y :=
  ⟨F.hom i, R.hom_subset t A X Y (hF ▸ mem_range_self i)⟩

/-- One step of the iterated sum at an edge. -/
theorem edge_sum (hR : R.IsComplete) {x y : Fin 6} {E : ObjectFamily B}
    (hE : R.obj {x, y} = range E.obj) {F : Fin E.card → k}
    (H : ∀ i, complexSum h S R σ D
      (update f {x, y} (Label.ofObj R (A := E.obj i) (hE ▸ mem_range_self i))) = F i)
    (he : ({x, y} : Finset (Fin 6)).card = 2 := by decide)
    (hD : ∀ t ∈ D, ¬t ⊆ {x, y} := by decide) :
    complexSum h S R σ (insert {x, y} D) f =
      ∑ i : Fin E.card, (h.simpleDim S ⟨E.obj i, E.isSimple i⟩)⁻¹ * F i := by
  rw [complexSum_insert_edge h S hR he hE hD]
  exact Finset.sum_congr rfl fun i _ => by rw [H]

/-- One step of the iterated sum at a triangle. -/
theorem tri_sum (hR : R.IsComplete) (x y z : Fin 6) {A X Y : B} (hA : A ∈ R.obj {x, y})
    (hX : X ∈ R.obj {y, z}) (hY : Y ∈ R.obj {x, z}) {F : HomFamily (M.tensorObj A X) Y}
    (hF : R.hom {x, y, z} A X Y = range F.hom) {G : Fin F.card → k}
    (H : ∀ i, complexSum h S R σ D (update f {x, y, z} (Label.ofTri (member hF i))) = G i)
    (hxy : x < y := by decide) (hyz : y < z := by decide)
    (hD : ∀ t ∈ D, ¬t ⊆ {x, y, z} := by decide)
    (ha : f {x, y} = Label.ofObj R hA :=
      by simp (disch := decide) only [Function.update_self, Function.update_of_ne, *])
    (hb : f {y, z} = Label.ofObj R hX :=
      by simp (disch := decide) only [Function.update_self, Function.update_of_ne, *])
    (hc : f {x, z} = Label.ofObj R hY :=
      by simp (disch := decide) only [Function.update_self, Function.update_of_ne, *]) :
    complexSum h S R σ (insert {x, y, z} D) f = ∑ i : Fin F.card, h.dim S (F.hom i) * G i := by
  rw [complexSum_insert_tri h S hR hxy hyz ha hb hc hF hD]
  exact Finset.sum_congr rfl fun i _ => by rw [← H]; rfl

/-- One step of the iterated sum at a tetrahedron: a contraction. -/
theorem tet_sum (x y z u : Fin 6) {o₀₁ o₁₂ o₂₃ o₀₂ o₁₃ o₀₃ : B}
    (t₁₂₃ : ρ.hom o₁₂ o₂₃ o₁₃) (t₀₂₃ : ρ.hom o₀₂ o₂₃ o₀₃)
    (t₀₁₃ : ρ.hom o₀₁ o₁₃ o₀₃) (t₀₁₂ : ρ.hom o₀₁ o₁₂ o₀₂)
    {Φ : (assocLeft M t₀₁₂.1 t₀₂₃.1 ⟶ assocRight M t₁₂₃.1 t₀₁₃.1) →
      (assocRight M t₁₂₃.1 t₀₁₃.1 ⟶ assocLeft M t₀₁₂.1 t₀₂₃.1) → k}
    (H : ∀ i, complexSum h S R σ D (update f {x, y, z, u}
        (Label.ofTet ⟨o₀₁, o₁₂, o₂₃, o₀₂, o₁₃, o₀₃, t₀₁₂, t₀₂₃, t₁₂₃, t₀₁₃⟩ i)) =
      Φ (homBasis h _ _ i) (homDual h S _ _ i))
    (hxy : x < y := by decide) (hyz : y < z := by decide) (hzu : z < u := by decide)
    (hD : ∀ t ∈ D, ¬t ⊆ {x, y, z, u} := by decide)
    (h₀ : f {y, z, u} = Label.ofTri t₁₂₃ :=
      by simp (disch := decide) only [Function.update_self, Function.update_of_ne, *])
    (h₁ : f {x, z, u} = Label.ofTri t₀₂₃ :=
      by simp (disch := decide) only [Function.update_self, Function.update_of_ne, *])
    (h₂ : f {x, y, u} = Label.ofTri t₀₁₃ :=
      by simp (disch := decide) only [Function.update_self, Function.update_of_ne, *])
    (h₃ : f {x, y, z} = Label.ofTri t₀₁₂ :=
      by simp (disch := decide) only [Function.update_self, Function.update_of_ne, *]) :
    complexSum h S R σ (insert {x, y, z, u} D) f =
      contraction h S (assocLeft M t₀₁₂.1 t₀₂₃.1) (assocRight M t₁₂₃.1 t₀₁₃.1) Φ :=
  (complexSum_insert_tet h S hxy hyz hzu h₀ h₁ h₂ h₃ hD).trans (Finset.sum_congr rfl fun i _ => H i)

end Sums

set_option maxHeartbeats 400000 in
-- The identity has twenty-five nested sums.
/-- **The (1,5) move**: in characteristic zero the local identity at the vertices of the common
boundary implies the identity of the proof. -/
theorem identityOneFive_of_isLocalIdentity [CharZero k]
    (H : IsLocalIdentity h S {0, 1, 2, 3, 5}) : IdentityOneFive h S := by
  intro o01 o02 o03 o05 o12 o13 o15 o23 o25 o35 s01 s02 s03 s05 s12 s13 s15 s23 s25 s35
    t012 h012 t013 h013 t015 h015 t023 h023 t025 h025 t035 h035 t123 h123 t125 h125 t135 h135
    t235 h235 a0123 b0125 a0135 b0235 a1235 E04 E14 E24 E34 E45 R014 R024 R034 R045 R124 R134 R145
    R234 R245 R345
  revert a0123
  refine eq_of_homBasis h (isLinearMap_endUnitEquiv_backTrace h S
    (pentagonPos_isLinearMap₄ h _ _ _ _ _ _ _ _ _ _ _ _ _ _)) ?_ fun i0123 => ?_
  · refine isLinearMap_const_mul _ ?_
    iterate 15 refine isLinearMap_sum_mul fun _ => ?_
    iterate 10 refine isLinearMap_contraction h S fun _ _ => ?_
    exact isLinearMap_const_mul _ (isLinearMap_endUnitEquiv_backTrace h S
      (pentagonPos_isLinearMap₄ h _ _ _ _ _ _ _ _ _ _ _ _ _ _))
  revert a0135
  refine eq_of_homBasis h (isLinearMap_endUnitEquiv_backTrace h S
    (pentagonPos_isLinearMap₂ h _ _ _ _ _ _ _ _ _ _ _ _ _ _)) ?_ fun i0135 => ?_
  · refine isLinearMap_const_mul _ ?_
    iterate 15 refine isLinearMap_sum_mul fun _ => ?_
    iterate 10 refine isLinearMap_contraction h S fun _ _ => ?_
    refine isLinearMap_mul_const _ (isLinearMap_mul_const _ (isLinearMap_const_mul _ ?_))
    exact isLinearMap_endUnitEquiv_backTrace h S
      (pentagonNeg_isLinearMap₃ h _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  revert a1235
  refine eq_of_homBasis h (isLinearMap_endUnitEquiv_backTrace h S
    (pentagonPos_isLinearMap₀ h _ _ _ _ _ _ _ _ _ _ _ _ _ _)) ?_ fun i1235 => ?_
  · refine isLinearMap_const_mul _ ?_
    iterate 15 refine isLinearMap_sum_mul fun _ => ?_
    iterate 10 refine isLinearMap_contraction h S fun _ _ => ?_
    refine isLinearMap_mul_const _ (isLinearMap_mul_const _ (isLinearMap_mul_const _
      (isLinearMap_mul_const _ ?_)))
    exact isLinearMap_endUnitEquiv_backTrace h S
      (pentagonNeg_isLinearMap₃ h _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  revert b0125
  refine eq_of_homDual h S (isLinearMap_endUnitEquiv_backTrace h S
    (pentagonPos_isLinearMap₃ h _ _ _ _ _ _ _ _ _ _ _ _ _ _)) ?_ fun i0125 => ?_
  · refine isLinearMap_const_mul _ ?_
    iterate 15 refine isLinearMap_sum_mul fun _ => ?_
    iterate 10 refine isLinearMap_contraction h S fun _ _ => ?_
    refine isLinearMap_mul_const _ (isLinearMap_const_mul _ ?_)
    exact isLinearMap_endUnitEquiv_backTrace h S
      (pentagonPos_isLinearMap₃ h _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  revert b0235
  refine eq_of_homDual h S (isLinearMap_endUnitEquiv_backTrace h S
    (pentagonPos_isLinearMap₁ h _ _ _ _ _ _ _ _ _ _ _ _ _ _)) ?_ fun i0235 => ?_
  · refine isLinearMap_const_mul _ ?_
    iterate 15 refine isLinearMap_sum_mul fun _ => ?_
    iterate 10 refine isLinearMap_contraction h S fun _ _ => ?_
    refine isLinearMap_mul_const _ (isLinearMap_mul_const _ (isLinearMap_mul_const _
      (isLinearMap_const_mul _ ?_)))
    exact isLinearMap_endUnitEquiv_backTrace h S
      (pentagonPos_isLinearMap₃ h _ _ _ _ _ _ _ _ _ _ _ _ _ _)
  -- complete families with the given labels of the common boundary
  obtain ⟨E01, m01⟩ := exists_objectFamily_obj_eq h s01
  obtain ⟨E02, m02⟩ := exists_objectFamily_obj_eq h s02
  obtain ⟨E03, m03⟩ := exists_objectFamily_obj_eq h s03
  obtain ⟨E05, m05⟩ := exists_objectFamily_obj_eq h s05
  obtain ⟨E12, m12⟩ := exists_objectFamily_obj_eq h s12
  obtain ⟨E13, m13⟩ := exists_objectFamily_obj_eq h s13
  obtain ⟨E15, m15⟩ := exists_objectFamily_obj_eq h s15
  obtain ⟨E23, m23⟩ := exists_objectFamily_obj_eq h s23
  obtain ⟨E25, m25⟩ := exists_objectFamily_obj_eq h s25
  obtain ⟨E35, m35⟩ := exists_objectFamily_obj_eq h s35
  obtain ⟨F012, m012⟩ := exists_homFamilies_mem h t012 h012
  obtain ⟨F013, m013⟩ := exists_homFamilies_mem h t013 h013
  obtain ⟨F015, m015⟩ := exists_homFamilies_mem h t015 h015
  obtain ⟨F023, m023⟩ := exists_homFamilies_mem h t023 h023
  obtain ⟨F025, m025⟩ := exists_homFamilies_mem h t025 h025
  obtain ⟨F035, m035⟩ := exists_homFamilies_mem h t035 h035
  obtain ⟨F123, m123⟩ := exists_homFamilies_mem h t123 h123
  obtain ⟨F125, m125⟩ := exists_homFamilies_mem h t125 h125
  obtain ⟨F135, m135⟩ := exists_homFamilies_mem h t135 h135
  obtain ⟨F235, m235⟩ := exists_homFamilies_mem h t235 h235
  obtain ⟨F014, r014⟩ := exists_homFamilies h R014 (by simp [(injective_obj _).eq_iff])
  obtain ⟨F024, r024⟩ := exists_homFamilies h R024 (by simp [(injective_obj _).eq_iff])
  obtain ⟨F034, r034⟩ := exists_homFamilies h R034 (by simp [(injective_obj _).eq_iff])
  obtain ⟨F045, r045⟩ := exists_homFamilies h R045 (by simp [(injective_obj _).eq_iff])
  obtain ⟨F124, r124⟩ := exists_homFamilies h R124 (by simp [(injective_obj _).eq_iff])
  obtain ⟨F134, r134⟩ := exists_homFamilies h R134 (by simp [(injective_obj _).eq_iff])
  obtain ⟨F145, r145⟩ := exists_homFamilies h R145 (by simp [(injective_obj _).eq_iff])
  obtain ⟨F234, r234⟩ := exists_homFamilies h R234 (by simp [(injective_obj _).eq_iff])
  obtain ⟨F245, r245⟩ := exists_homFamilies h R245 (by simp [(injective_obj _).eq_iff])
  obtain ⟨F345, r345⟩ := exists_homFamilies h R345 (by simp [(injective_obj _).eq_iff])
  -- a complete choice of representatives with these families
  have := nonempty_objectFamily h
  have (A X : B) := nonempty_homFamily h A X
  obtain ⟨E, hE⟩ := exists_forall_eq (P := fun _ => ObjectFamily B)
    (φ := (![{0, 1}, {0, 2}, {0, 3}, {0, 5}, {1, 2}, {1, 3}, {1, 5}, {2, 3}, {2, 5}, {3, 5}, {0, 4},
      {1, 4}, {2, 4}, {3, 4}, {4, 5}] :
      Fin 15 → Finset (Fin 6))) (by decide +kernel)
    ![E01, E02, E03, E05, E12, E13, E15, E23, E25, E35, E04, E14, E24, E34, E45]
  obtain ⟨F, hF⟩ := exists_forall_eq (P := fun _ => ∀ A X Y : B, HomFamily (M.tensorObj A X) Y)
    (φ := (![{0, 1, 2}, {0, 1, 3}, {0, 1, 5}, {0, 2, 3}, {0, 2, 5}, {0, 3, 5}, {1, 2, 3}, {1, 2, 5},
      {1, 3, 5}, {2, 3, 5}, {0, 1, 4}, {0, 2, 4}, {0, 3, 4}, {0, 4, 5}, {1, 2, 4}, {1, 3, 4},
      {1, 4, 5}, {2, 3, 4}, {2, 4, 5}, {3, 4, 5}] :
      Fin 20 → Finset (Fin 6))) (by decide +kernel)
    ![F012, F013, F015, F023, F025, F035, F123, F125, F135, F235, F014, F024, F034, F045, F124,
      F134, F145, F234, F245, F345]
  obtain ⟨ρ, R, hR, hobj, hhom⟩ := exists_choice E F
  have hobj' {e} {O : ObjectFamily B} (he : E e = O) : R.obj e = range O.obj := he ▸ hobj e
  have hhom' {t e₀ e₁ e₂ A X Y} {G : ∀ A X Y : B, HomFamily (M.tensorObj A X) Y}
      (hA : A ∈ R.obj e₀) (hX : X ∈ R.obj e₁) (hY : Y ∈ R.obj e₂) (ht : F t = G) :
      R.hom t A X Y = range (G A X Y).hom :=
    ht ▸ hhom t A (R.obj_subset _ hA) X (R.obj_subset _ hX) Y (R.obj_subset _ hY)
  have q01 : R.obj {0, 1} = range E01.obj := hobj' (hE 0)
  have q02 : R.obj {0, 2} = range E02.obj := hobj' (hE 1)
  have q03 : R.obj {0, 3} = range E03.obj := hobj' (hE 2)
  have q05 : R.obj {0, 5} = range E05.obj := hobj' (hE 3)
  have q12 : R.obj {1, 2} = range E12.obj := hobj' (hE 4)
  have q13 : R.obj {1, 3} = range E13.obj := hobj' (hE 5)
  have q15 : R.obj {1, 5} = range E15.obj := hobj' (hE 6)
  have q23 : R.obj {2, 3} = range E23.obj := hobj' (hE 7)
  have q25 : R.obj {2, 5} = range E25.obj := hobj' (hE 8)
  have q35 : R.obj {3, 5} = range E35.obj := hobj' (hE 9)
  have q04 : R.obj {0, 4} = range E04.obj := hobj' (hE 10)
  have q14 : R.obj {1, 4} = range E14.obj := hobj' (hE 11)
  have q24 : R.obj {2, 4} = range E24.obj := hobj' (hE 12)
  have q34 : R.obj {3, 4} = range E34.obj := hobj' (hE 13)
  have q45 : R.obj {4, 5} = range E45.obj := hobj' (hE 14)
  have n01 : o01 ∈ R.obj {0, 1} := q01 ▸ m01
  have n02 : o02 ∈ R.obj {0, 2} := q02 ▸ m02
  have n03 : o03 ∈ R.obj {0, 3} := q03 ▸ m03
  have n05 : o05 ∈ R.obj {0, 5} := q05 ▸ m05
  have n12 : o12 ∈ R.obj {1, 2} := q12 ▸ m12
  have n13 : o13 ∈ R.obj {1, 3} := q13 ▸ m13
  have n15 : o15 ∈ R.obj {1, 5} := q15 ▸ m15
  have n23 : o23 ∈ R.obj {2, 3} := q23 ▸ m23
  have n25 : o25 ∈ R.obj {2, 5} := q25 ▸ m25
  have n35 : o35 ∈ R.obj {3, 5} := q35 ▸ m35
  have n04 i : E04.obj i ∈ R.obj {0, 4} := q04 ▸ mem_range_self i
  have n14 i : E14.obj i ∈ R.obj {1, 4} := q14 ▸ mem_range_self i
  have n24 i : E24.obj i ∈ R.obj {2, 4} := q24 ▸ mem_range_self i
  have n34 i : E34.obj i ∈ R.obj {3, 4} := q34 ▸ mem_range_self i
  have n45 i : E45.obj i ∈ R.obj {4, 5} := q45 ▸ mem_range_self i
  have w012 : t012 ∈ R.hom {0, 1, 2} o01 o12 o02 :=
    hhom' n01 n12 n02 (hF 0) ▸ m012
  have w013 : t013 ∈ R.hom {0, 1, 3} o01 o13 o03 :=
    hhom' n01 n13 n03 (hF 1) ▸ m013
  have w015 : t015 ∈ R.hom {0, 1, 5} o01 o15 o05 :=
    hhom' n01 n15 n05 (hF 2) ▸ m015
  have w023 : t023 ∈ R.hom {0, 2, 3} o02 o23 o03 :=
    hhom' n02 n23 n03 (hF 3) ▸ m023
  have w025 : t025 ∈ R.hom {0, 2, 5} o02 o25 o05 :=
    hhom' n02 n25 n05 (hF 4) ▸ m025
  have w035 : t035 ∈ R.hom {0, 3, 5} o03 o35 o05 :=
    hhom' n03 n35 n05 (hF 5) ▸ m035
  have w123 : t123 ∈ R.hom {1, 2, 3} o12 o23 o13 :=
    hhom' n12 n23 n13 (hF 6) ▸ m123
  have w125 : t125 ∈ R.hom {1, 2, 5} o12 o25 o15 :=
    hhom' n12 n25 n15 (hF 7) ▸ m125
  have w135 : t135 ∈ R.hom {1, 3, 5} o13 o35 o15 :=
    hhom' n13 n35 n15 (hF 8) ▸ m135
  have w235 : t235 ∈ R.hom {2, 3, 5} o23 o35 o25 :=
    hhom' n23 n35 n25 (hF 9) ▸ m235
  have q014 i j : R.hom {0, 1, 4} o01 (E14.obj j) (E04.obj i) = range (R014 i j).hom :=
    r014 i j ▸ hhom' n01 (n14 j) (n04 i) (hF 10)
  have q024 i j : R.hom {0, 2, 4} o02 (E24.obj j) (E04.obj i) = range (R024 i j).hom :=
    r024 i j ▸ hhom' n02 (n24 j) (n04 i) (hF 11)
  have q034 i j : R.hom {0, 3, 4} o03 (E34.obj j) (E04.obj i) = range (R034 i j).hom :=
    r034 i j ▸ hhom' n03 (n34 j) (n04 i) (hF 12)
  have q045 i j : R.hom {0, 4, 5} (E04.obj i) (E45.obj j) o05 = range (R045 i j).hom :=
    r045 i j ▸ hhom' (n04 i) (n45 j) n05 (hF 13)
  have q124 i j : R.hom {1, 2, 4} o12 (E24.obj j) (E14.obj i) = range (R124 i j).hom :=
    r124 i j ▸ hhom' n12 (n24 j) (n14 i) (hF 14)
  have q134 i j : R.hom {1, 3, 4} o13 (E34.obj j) (E14.obj i) = range (R134 i j).hom :=
    r134 i j ▸ hhom' n13 (n34 j) (n14 i) (hF 15)
  have q145 i j : R.hom {1, 4, 5} (E14.obj i) (E45.obj j) o15 = range (R145 i j).hom :=
    r145 i j ▸ hhom' (n14 i) (n45 j) n15 (hF 16)
  have q234 i j : R.hom {2, 3, 4} o23 (E34.obj j) (E24.obj i) = range (R234 i j).hom :=
    r234 i j ▸ hhom' n23 (n34 j) (n24 i) (hF 17)
  have q245 i j : R.hom {2, 4, 5} (E24.obj i) (E45.obj j) o25 = range (R245 i j).hom :=
    r245 i j ▸ hhom' (n24 i) (n45 j) n25 (hF 18)
  have q345 i j : R.hom {3, 4, 5} (E34.obj i) (E45.obj j) o35 = range (R345 i j).hom :=
    r345 i j ▸ hhom' (n34 i) (n45 j) n35 (hF 19)
  let g012 : ρ.hom o01 o12 o02 := ⟨t012, R.hom_subset _ _ _ _ w012⟩
  let g013 : ρ.hom o01 o13 o03 := ⟨t013, R.hom_subset _ _ _ _ w013⟩
  let g015 : ρ.hom o01 o15 o05 := ⟨t015, R.hom_subset _ _ _ _ w015⟩
  let g023 : ρ.hom o02 o23 o03 := ⟨t023, R.hom_subset _ _ _ _ w023⟩
  let g025 : ρ.hom o02 o25 o05 := ⟨t025, R.hom_subset _ _ _ _ w025⟩
  let g035 : ρ.hom o03 o35 o05 := ⟨t035, R.hom_subset _ _ _ _ w035⟩
  let g123 : ρ.hom o12 o23 o13 := ⟨t123, R.hom_subset _ _ _ _ w123⟩
  let g125 : ρ.hom o12 o25 o15 := ⟨t125, R.hom_subset _ _ _ _ w125⟩
  let g135 : ρ.hom o13 o35 o15 := ⟨t135, R.hom_subset _ _ _ _ w135⟩
  let g235 : ρ.hom o23 o35 o25 := ⟨t235, R.hom_subset _ _ _ _ w235⟩
  -- the labelling of the common boundary
  have : Nonempty (Label ρ k) := ⟨.ofObj R n01⟩
  obtain ⟨f, hf⟩ := exists_forall_eq (P := fun _ => Label ρ k)
    (φ := (![{0, 1}, {0, 2}, {0, 3}, {0, 5}, {1, 2}, {1, 3}, {1, 5}, {2, 3}, {2, 5}, {3, 5},
      {0, 1, 2}, {0, 1, 3}, {0, 1, 5}, {0, 2, 3}, {0, 2, 5}, {0, 3, 5}, {1, 2, 3}, {1, 2, 5},
      {1, 3, 5}, {2, 3, 5}, {0, 1, 2, 3}, {0, 1, 2, 5}, {0, 1, 3, 5}, {0, 2, 3, 5}, {1, 2, 3, 5}] :
      Fin 25 → Finset (Fin 6))) (by decide +kernel)
    ![.ofObj R n01, .ofObj R n02, .ofObj R n03, .ofObj R n05, .ofObj R n12, .ofObj R n13,
      .ofObj R n15, .ofObj R n23, .ofObj R n25, .ofObj R n35, .ofTri g012, .ofTri g013, .ofTri g015,
      .ofTri g023, .ofTri g025, .ofTri g035, .ofTri g123, .ofTri g125, .ofTri g135, .ofTri g235,
      .ofTet ⟨_, _, _, _, _, _, g012, g023, g123, g013⟩ i0123,
      .ofTet ⟨_, _, _, _, _, _, g012, g025, g125, g015⟩ i0125,
      .ofTet ⟨_, _, _, _, _, _, g013, g035, g135, g015⟩ i0135,
      .ofTet ⟨_, _, _, _, _, _, g023, g035, g235, g025⟩ i0235,
      .ofTet ⟨_, _, _, _, _, _, g123, g135, g235, g125⟩ i1235]
  have e01 : f {0, 1} = .ofObj R n01 := hf 0
  have e02 : f {0, 2} = .ofObj R n02 := hf 1
  have e03 : f {0, 3} = .ofObj R n03 := hf 2
  have e05 : f {0, 5} = .ofObj R n05 := hf 3
  have e12 : f {1, 2} = .ofObj R n12 := hf 4
  have e13 : f {1, 3} = .ofObj R n13 := hf 5
  have e15 : f {1, 5} = .ofObj R n15 := hf 6
  have e23 : f {2, 3} = .ofObj R n23 := hf 7
  have e25 : f {2, 5} = .ofObj R n25 := hf 8
  have e35 : f {3, 5} = .ofObj R n35 := hf 9
  have e012 : f {0, 1, 2} = .ofTri g012 := hf 10
  have e013 : f {0, 1, 3} = .ofTri g013 := hf 11
  have e015 : f {0, 1, 5} = .ofTri g015 := hf 12
  have e023 : f {0, 2, 3} = .ofTri g023 := hf 13
  have e025 : f {0, 2, 5} = .ofTri g025 := hf 14
  have e035 : f {0, 3, 5} = .ofTri g035 := hf 15
  have e123 : f {1, 2, 3} = .ofTri g123 := hf 16
  have e125 : f {1, 2, 5} = .ofTri g125 := hf 17
  have e135 : f {1, 3, 5} = .ofTri g135 := hf 18
  have e235 : f {2, 3, 5} = .ofTri g235 := hf 19
  have e0123 : f {0, 1, 2, 3} = .ofTet ⟨_, _, _, _, _, _, g012, g023, g123, g013⟩ i0123 := hf 20
  have e0125 : f {0, 1, 2, 5} = .ofTet ⟨_, _, _, _, _, _, g012, g025, g125, g015⟩ i0125 := hf 21
  have e0135 : f {0, 1, 3, 5} = .ofTet ⟨_, _, _, _, _, _, g013, g035, g135, g015⟩ i0135 := hf 22
  have e0235 : f {0, 2, 3, 5} = .ofTet ⟨_, _, _, _, _, _, g023, g035, g235, g025⟩ i0235 := hf 23
  have e1235 : f {1, 2, 3, 5} = .ofTet ⟨_, _, _, _, _, _, g123, g135, g235, g125⟩ i1235 := hf 24
  have hw : ∀ s ∈ boundaryFaces {0, 1, 2, 3, 5} {0, 1, 2, 3, 5}ᶜ, s.card ≤ 4 →
      weight h S R 1 f s ≠ 0 := by
    intro s hs _
    have hs' : s ∈ ([∅, {0}, {1}, {2}, {3}, {5}, {0, 1}, {0, 2}, {0, 3}, {0, 5}, {1, 2}, {1, 3},
        {1, 5}, {2, 3}, {2, 5}, {3, 5}, {0, 1, 2}, {0, 1, 3}, {0, 1, 5}, {0, 2, 3}, {0, 2, 5},
        {0, 3, 5}, {1, 2, 3}, {1, 2, 5}, {1, 3, 5}, {2, 3, 5}, {0, 1, 2, 3}, {0, 1, 2, 5},
        {0, 1, 3, 5}, {0, 2, 3, 5}, {1, 2, 3, 5}] : List (Finset (Fin 6))) := by
      revert s
      decide +kernel
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl
    · exact one_ne_zero
    iterate 5 exact weight_vertex_ne_zero h S _
    iterate 10 exact weight_edge_ne_zero h S rfl (by assumption)
    · exact weight_tri_ne_zero h S (by decide) (by decide) e01 e12 e02 e012 w012
    · exact weight_tri_ne_zero h S (by decide) (by decide) e01 e13 e03 e013 w013
    · exact weight_tri_ne_zero h S (by decide) (by decide) e01 e15 e05 e015 w015
    · exact weight_tri_ne_zero h S (by decide) (by decide) e02 e23 e03 e023 w023
    · exact weight_tri_ne_zero h S (by decide) (by decide) e02 e25 e05 e025 w025
    · exact weight_tri_ne_zero h S (by decide) (by decide) e03 e35 e05 e035 w035
    · exact weight_tri_ne_zero h S (by decide) (by decide) e12 e23 e13 e123 w123
    · exact weight_tri_ne_zero h S (by decide) (by decide) e12 e25 e15 e125 w125
    · exact weight_tri_ne_zero h S (by decide) (by decide) e13 e35 e15 e135 w135
    · exact weight_tri_ne_zero h S (by decide) (by decide) e23 e35 e25 e235 w235
    · exact weight_tet_ne_zero h S (by decide) (by decide) (by decide) e123 e023 e013 e012 e0123
    · exact weight_tet_ne_zero h S (by decide) (by decide) (by decide) e125 e025 e015 e012 e0125
    · exact weight_tet_ne_zero h S (by decide) (by decide) (by decide) e135 e035 e015 e013 e0135
    · exact weight_tet_ne_zero h S (by decide) (by decide) (by decide) e235 e035 e025 e023 e0235
    · exact weight_tet_ne_zero h S (by decide) (by decide) (by decide) e235 e135 e125 e123 e1235
  -- both sides of the local identity as iterated sums
  have key := H ρ R hR f hw
  rw [show interiorFaces ({0, 1, 2, 3, 5} : Finset (Fin 6)) {0, 1, 2, 3, 5}ᶜ =
      [{0, 1, 2, 3, 5}].foldr insert ∅ by decide +kernel,
    show interiorFaces ({0, 1, 2, 3, 5} : Finset (Fin 6))ᶜ {0, 1, 2, 3, 5} =
      [{4}, {0, 4}, {1, 4}, {2, 4}, {3, 4}, {4, 5}, {0, 1, 4}, {0, 2, 4}, {0, 3, 4}, {0, 4, 5},
      {1, 2, 4}, {1, 3, 4}, {1, 4, 5}, {2, 3, 4}, {2, 4, 5}, {3, 4, 5}, {0, 1, 2, 4},
      {0, 1, 3, 4}, {0, 1, 4, 5}, {0, 2, 3, 4}, {0, 2, 4, 5}, {0, 3, 4, 5}, {1, 2, 3, 4},
      {1, 2, 4, 5}, {1, 3, 4, 5}, {2, 3, 4, 5}, {1, 2, 3, 4, 5}, {0, 2, 3, 4, 5}, {0, 1, 3, 4, 5},
      {0, 1, 2, 4, 5}, {0, 1, 2, 3, 4}].foldr insert ∅ by decide +kernel] at key
  simp only [List.foldr] at key
  refine Eq.trans ?_ (key.trans ?_)
  · symm
    simp (disch := decide) only [complexSum_insert_pent, complexSum_empty, mul_one]
    simp (disch := decide) only [decide_eq_true, e0123, e0125, e0135, e0235, e1235]
    simp only [pentWeight_pos]
    rfl
  · rw [complexSum_insert_vertex h S 4 (by decide)]
    refine congrArg (HMul.hMul _) ?_
    clear * - h S hR e01 e02 e03 e05 e12 e13 e15 e23 e25 e35 e012 e013 e015 e023 e025 e035 e123 e125
        e135 e235 e0123 e0125 e0135 e0235 e1235 n01 n02 n03 n05 n12 n13 n15 n23 n25 n35 n04 n14 n24
        n34 n45 q04 q14 q24 q34 q45 q014 q024 q034 q045 q124 q134 q145 q234 q245 q345
    refine edge_sum h S hR q04 fun i04 => ?_
    refine edge_sum h S hR q14 fun i14 => ?_
    refine edge_sum h S hR q24 fun i24 => ?_
    refine edge_sum h S hR q34 fun i34 => ?_
    refine edge_sum h S hR q45 fun i45 => ?_
    refine tri_sum h S hR 0 1 4 n01 (n14 i14) (n04 i04) (q014 i04 i14) fun j014 => ?_
    refine tri_sum h S hR 0 2 4 n02 (n24 i24) (n04 i04) (q024 i04 i24) fun j024 => ?_
    refine tri_sum h S hR 0 3 4 n03 (n34 i34) (n04 i04) (q034 i04 i34) fun j034 => ?_
    refine tri_sum h S hR 0 4 5 (n04 i04) (n45 i45) n05 (q045 i04 i45) fun j045 => ?_
    refine tri_sum h S hR 1 2 4 n12 (n24 i24) (n14 i14) (q124 i14 i24) fun j124 => ?_
    refine tri_sum h S hR 1 3 4 n13 (n34 i34) (n14 i14) (q134 i14 i34) fun j134 => ?_
    refine tri_sum h S hR 1 4 5 (n14 i14) (n45 i45) n15 (q145 i14 i45) fun j145 => ?_
    refine tri_sum h S hR 2 3 4 n23 (n34 i34) (n24 i24) (q234 i24 i34) fun j234 => ?_
    refine tri_sum h S hR 2 4 5 (n24 i24) (n45 i45) n25 (q245 i24 i45) fun j245 => ?_
    refine tri_sum h S hR 3 4 5 (n34 i34) (n45 i45) n35 (q345 i34 i45) fun j345 => ?_
    refine tet_sum h S 0 1 2 4 (member (q124 i14 i24) j124) (member (q024 i04 i24) j024) (member
        (q014 i04 i14) j014) g012 fun i0124 => ?_
    refine tet_sum h S 0 1 3 4 (member (q134 i14 i34) j134) (member (q034 i04 i34) j034) (member
        (q014 i04 i14) j014) g013 fun i0134 => ?_
    refine tet_sum h S 0 1 4 5 (member (q145 i14 i45) j145) (member (q045 i04 i45) j045) g015
        (member (q014 i04 i14) j014) fun i0145 => ?_
    refine tet_sum h S 0 2 3 4 (member (q234 i24 i34) j234) (member (q034 i04 i34) j034) (member
        (q024 i04 i24) j024) g023 fun i0234 => ?_
    refine tet_sum h S 0 2 4 5 (member (q245 i24 i45) j245) (member (q045 i04 i45) j045) g025
        (member (q024 i04 i24) j024) fun i0245 => ?_
    refine tet_sum h S 0 3 4 5 (member (q345 i34 i45) j345) (member (q045 i04 i45) j045) g035
        (member (q034 i04 i34) j034) fun i0345 => ?_
    refine tet_sum h S 1 2 3 4 (member (q234 i24 i34) j234) (member (q134 i14 i34) j134) (member
        (q124 i14 i24) j124) g123 fun i1234 => ?_
    refine tet_sum h S 1 2 4 5 (member (q245 i24 i45) j245) (member (q145 i14 i45) j145) g125
        (member (q124 i14 i24) j124) fun i1245 => ?_
    refine tet_sum h S 1 3 4 5 (member (q345 i34 i45) j345) (member (q145 i14 i45) j145) g135
        (member (q134 i14 i34) j134) fun i1345 => ?_
    refine tet_sum h S 2 3 4 5 (member (q345 i34 i45) j345) (member (q245 i24 i45) j245) g235
        (member (q234 i24 i34) j234) fun i2345 => ?_
    simp (disch := decide) only [complexSum_insert_pent, complexSum_empty, mul_one, ← mul_assoc]
    simp (disch := decide) only [update_self, update_of_ne, decide_eq_true, decide_eq_false, e0123,
      e0125, e0135, e0235, e1235]
    simp only [pentWeight_pos, pentWeight_neg]
    rfl

end Published2.Links.BistellarMove
