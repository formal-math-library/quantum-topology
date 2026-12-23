import Canon.Lemmas.DouglasReutter.StateSumIndependence
import Canon.Lemmas.LinearAlgebra.DualContraction
import Canon.Lemmas.Links2.DouglasReutter.FaceRoles
import Canon.Published2.DouglasReutter.RelativeStateSum

/-!
# The state sum with boundary does not depend on the bases

The two vectors of an interior tetrahedron enter the weights of two 4-simplices, each in one of them
and linearly, or no weight at all.  So the sum over a basis and its dual family is the same for all
bases.

* `Published2.DouglasReutter.finsum_finprod_weight_eq`: this independence, for a fixed state.
-/

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex
open DouglasReutter CraneYetter
open Function (update)
open scoped Classical

namespace Published2.DouglasReutter

universe w' w v u u₁

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)]
  {M : SemistrictMonoidal B} {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)
  {V : Type u₁} [LinearOrder V] {K L : PreAbstractSimplicialComplex V}
  (oK : K.realization.Orientation 4) (Γ : State M K) {κ₀ : K.OrdTetrahedron} {μ : K.OrdFourSimplex}
  (x : ∀ κ, Γ.AssocSpace true κ) (y : ∀ κ, Γ.AssocSpace false κ)

/-- A weight does not depend on the vectors of a tetrahedron that is no face. -/
theorem weight_update_of_not_isFaceOf {s : OrdSimplex K}
    (hs : ∀ μ, s = .fourSimplex μ → ¬ IsFaceOf κ₀ μ) (v : Γ.AssocSpace true κ₀)
    (w : Γ.AssocSpace false κ₀) :
    weight h S oK Γ (update x κ₀ v) (update y κ₀ w) s = weight h S oK Γ x y s := by
  cases s with
  | fourSimplex μ =>
    have := hs μ rfl
    simp only [IsFaceOf, not_or] at this
    obtain ⟨h0, h1, h2, h3, h4⟩ := this
    simp only [weight, Function.update_of_ne h0, Function.update_of_ne h1,
      Function.update_of_ne h2, Function.update_of_ne h3, Function.update_of_ne h4]
  | _ => rfl

/-- The weight of a 4-simplex is linear in the vector of `V⁺` at a face on which it induces the
orientation of the vertex order, and does not see the vector of `V⁻` there. -/
theorem exists_linearMap_weight_of_isBasisFace
    (hμ : IsBasisFace (orderSign oK μ = 1) κ₀ μ) :
    ∃ A : Γ.AssocSpace true κ₀ →ₗ[k] k, ∀ v w,
      weight h S oK Γ (update x κ₀ v) (update y κ₀ w) (.fourSimplex μ) = A v := by
  obtain ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩ := face_ne_face μ
  rcases hμ with ⟨hp, rfl | rfl | rfl⟩ | ⟨hp, rfl | rfl⟩ <;> rw [orderSign] at hp
  · refine ⟨Γ.tenJOfSign h S μ true (x μ.face0) (y μ.face1) (x μ.face2) (y μ.face3), fun v w => ?_⟩
    simp [weight, Function.update_of_ne, *]
  · refine ⟨((Γ.tenJOfSign h S μ true (x μ.face0) (y μ.face1)).flip (y μ.face3)).flip (x μ.face4),
      fun v w => ?_⟩
    simp [weight, Function.update_of_ne, Ne.symm, *]
  · refine ⟨((((Γ.tenJOfSign h S μ true).flip (y μ.face1)).flip (x μ.face2)).flip (y μ.face3)).flip
      (x μ.face4), fun v w => ?_⟩
    simp [weight, Function.update_of_ne, Ne.symm, *]
  · refine ⟨(((Γ.tenJOfSign h S μ false (y μ.face0)).flip (y μ.face2)).flip (x μ.face3)).flip
      (y μ.face4), fun v w => ?_⟩
    simp [weight, Function.update_of_ne, Ne.symm, *]
  · refine ⟨(Γ.tenJOfSign h S μ false (y μ.face0) (x μ.face1) (y μ.face2)).flip (y μ.face4),
      fun v w => ?_⟩
    simp [weight, Function.update_of_ne, Ne.symm, *]

/-- The weight of a 4-simplex is linear in the vector of `V⁻` at a face on which it induces the
orientation opposite to the vertex order, and does not see the vector of `V⁺` there. -/
theorem exists_linearMap_weight_of_isDualFace (hμ : IsDualFace (orderSign oK μ = 1) κ₀ μ) :
    ∃ A : Γ.AssocSpace false κ₀ →ₗ[k] k, ∀ v w,
      weight h S oK Γ (update x κ₀ v) (update y κ₀ w) (.fourSimplex μ) = A w := by
  obtain ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩ := face_ne_face μ
  rcases hμ with ⟨hp, rfl | rfl⟩ | ⟨hp, rfl | rfl | rfl⟩ <;> rw [orderSign] at hp
  · refine ⟨(Γ.tenJOfSign h S μ true (x μ.face0) (y μ.face1) (x μ.face2)).flip (x μ.face4),
      fun v w => ?_⟩
    simp [weight, Function.update_of_ne, Ne.symm, *]
  · refine ⟨(((Γ.tenJOfSign h S μ true (x μ.face0)).flip (x μ.face2)).flip (y μ.face3)).flip
      (x μ.face4), fun v w => ?_⟩
    simp [weight, Function.update_of_ne, Ne.symm, *]
  · refine ⟨((((Γ.tenJOfSign h S μ false).flip (x μ.face1)).flip (y μ.face2)).flip (x μ.face3)).flip
      (y μ.face4), fun v w => ?_⟩
    simp [weight, Function.update_of_ne, Ne.symm, *]
  · refine ⟨((Γ.tenJOfSign h S μ false (y μ.face0) (x μ.face1)).flip (x μ.face3)).flip (y μ.face4),
      fun v w => ?_⟩
    simp [weight, Function.update_of_ne, Ne.symm, *]
  · refine ⟨Γ.tenJOfSign h S μ false (y μ.face0) (x μ.face1) (y μ.face2) (x μ.face3), fun v w => ?_⟩
    simp [weight, Function.update_of_ne, *]

/-- The product of the weights outside `L`, on the vectors of one tetrahedron outside `L`, those of
the others held fixed, has the same sum over all bases and their dual families. -/
theorem sum_finprod_weight_update_eq
    (hK : IsBoundaryPair K L)
    (hκ₀ : (OrdSimplex.tetrahedron κ₀).support ∉ L.faces) {m : ℕ}
    (e f : Module.Basis (Fin m) k (Γ.AssocSpace true κ₀)) (e' f' : Fin m → Γ.AssocSpace false κ₀)
    (he : ∀ i j, Γ.pairing h S κ₀ (e' i) (e j) = if i = j then 1 else 0)
    (hf : ∀ i j, Γ.pairing h S κ₀ (f' i) (f j) = if i = j then 1 else 0) :
    ∑ i, ∏ᶠ s : {s : OrdSimplex K // s.support ∉ L.faces},
        weight h S oK Γ (update x κ₀ (e i)) (update y κ₀ (e' i)) s.1 =
      ∑ i, ∏ᶠ s : {s : OrdSimplex K // s.support ∉ L.faces},
        weight h S oK Γ (update x κ₀ (f i)) (update y κ₀ (f' i)) s.1 := by
  rcases not_isFaceOf_or_exists oK hK hκ₀ with hnone | ⟨μ₁, μ₂, hne, hb, hd, hothers⟩
  · refine Finset.sum_congr rfl fun i _ => finprod_congr fun s => ?_
    rw [weight_update_of_not_isFaceOf h S oK Γ x y fun μ _ => hnone μ,
      weight_update_of_not_isFaceOf h S oK Γ x y fun μ _ => hnone μ]
  · have hout : ∀ μ, IsFaceOf κ₀ μ → (OrdSimplex.fourSimplex μ).support ∉ L.faces := fun μ hμ hμL =>
      hκ₀ ((L.isRelLowerSet_faces hμL).2 (isFaceOf_iff.1 hμ)
        (K.isRelLowerSet_faces (OrdSimplex.support_mem (.tetrahedron κ₀))).1)
    have h1 := hout μ₁ (by rcases hb with ⟨-, h | h | h⟩ | ⟨-, h | h⟩ <;> simp [IsFaceOf, h])
    have h2 := hout μ₂ (by rcases hd with ⟨-, h | h⟩ | ⟨-, h | h | h⟩ <;> simp [IsFaceOf, h])
    obtain ⟨A₁, hA₁⟩ := exists_linearMap_weight_of_isBasisFace h S oK Γ x y hb
    obtain ⟨A₂, hA₂⟩ := exists_linearMap_weight_of_isDualFace h S oK Γ x y hd
    have := hK.finite.to_subtype
    have := Fintype.ofFinite {s : OrdSimplex K // s.support ∉ L.faces}
    let s₁ : {s : OrdSimplex K // s.support ∉ L.faces} := ⟨_, h1⟩
    let s₂ : {s : OrdSimplex K // s.support ∉ L.faces} := ⟨_, h2⟩
    have hs : s₂ ≠ s₁ := fun h => hne (by simpa [s₁, s₂] using (congrArg Subtype.val h).symm)
    let r : k := ∏ s ∈ (Finset.univ.erase s₁).erase s₂, weight h S oK Γ x y s.1
    have key : ∀ v w, ∏ᶠ s : {s : OrdSimplex K // s.support ∉ L.faces},
        weight h S oK Γ (update x κ₀ v) (update y κ₀ w) s.1 = A₁ v * (r • A₂) w := fun v w => by
      rw [finprod_eq_prod_of_fintype, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₁),
        ← Finset.mul_prod_erase (Finset.univ.erase s₁) _
          (Finset.mem_erase.2 ⟨hs, Finset.mem_univ s₂⟩), hA₁, hA₂, LinearMap.smul_apply, smul_eq_mul,
        mul_comm r]
      refine congrArg (fun z => A₁ v * (A₂ w * z)) (Finset.prod_congr rfl fun s hs => ?_)
      refine weight_update_of_not_isFaceOf h S oK Γ x y (fun μ hμ => hothers μ ?_ ?_) v w
      · rintro rfl
        exact (Finset.mem_erase.1 (Finset.mem_erase.1 hs).2).1 (Subtype.ext hμ)
      · rintro rfl
        exact (Finset.mem_erase.1 hs).1 (Subtype.ext hμ)
    simp only [key]
    refine LinearMap.sum_basis_dual_eq (Γ.pairing h S κ₀).flip
      (LinearMap.mk₂ k (fun v w => A₁ v * (r • A₂) w)
        (fun v v' w => by rw [map_add, add_mul])
        (fun a v w => by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_assoc])
        (fun v w w' => by rw [map_add, mul_add])
        (fun a v w => by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]))
      (fun w hw => ?_) e e' (fun i j => ?_) f f' (fun i j => ?_)
    · have := isPerfPair_pairing h S Γ κ₀
      exact (Γ.pairing h S κ₀).toPerfPair.injective (LinearMap.ext fun v => by
        rw [map_zero]; exact hw v)
    · exact (he i j).trans (by simp [eq_comm])
    · exact (hf i j).trans (by simp [eq_comm])

/-- For a fixed state the sum over the vectors of bases at the tetrahedra outside `L` is the same
for all bases and their dual families. -/
theorem finsum_finprod_weight_eq
    (hK : IsBoundaryPair K L)
    (x : ∀ κ, (restrict Γ hK.le).AssocSpace true κ)
    (y : ∀ κ, (restrict Γ hK.le).AssocSpace false κ)
    {n : {κ : K.OrdTetrahedron // (OrdSimplex.tetrahedron κ).support ∉ L.faces} → ℕ}
    (e f : ∀ κ, Module.Basis (Fin (n κ)) k (Γ.AssocSpace true κ.1))
    (e' f' : ∀ κ, Fin (n κ) → Γ.AssocSpace false κ.1)
    (he : ∀ κ i j, Γ.pairing h S κ.1 (e' κ i) (e κ j) = if i = j then 1 else 0)
    (hf : ∀ κ i j, Γ.pairing h S κ.1 (f' κ i) (f κ j) = if i = j then 1 else 0) :
    ∑ᶠ c : ∀ κ, Fin (n κ), ∏ᶠ s : {s : OrdSimplex K // s.support ∉ L.faces},
        weight h S oK Γ (glue hK.le x fun κ => e κ (c κ)) (glue hK.le y fun κ => e' κ (c κ)) s.1 =
      ∑ᶠ c : ∀ κ, Fin (n κ), ∏ᶠ s : {s : OrdSimplex K // s.support ∉ L.faces},
        weight h S oK Γ (glue hK.le x fun κ => f κ (c κ)) (glue hK.le y fun κ => f' κ (c κ)) s.1 := by
  have := hK.finite.to_subtype
  have := Finite.of_injective (OrdSimplex.tetrahedron (K := K)) fun _ _ => by simp
  have := Fintype.ofFinite {κ : K.OrdTetrahedron // (OrdSimplex.tetrahedron κ).support ∉ L.faces}
  -- the bases with those on the tetrahedra of `s` exchanged
  let g (s : Finset {κ : K.OrdTetrahedron // (OrdSimplex.tetrahedron κ).support ∉ L.faces}) (κ) :=
    if κ ∈ s then f κ else e κ
  let g' (s : Finset {κ : K.OrdTetrahedron // (OrdSimplex.tetrahedron κ).support ∉ L.faces}) (κ) :=
    if κ ∈ s then f' κ else e' κ
  have main : ∀ s, ∑ᶠ c : ∀ κ, Fin (n κ), ∏ᶠ t : {s : OrdSimplex K // s.support ∉ L.faces},
        weight h S oK Γ (glue hK.le x fun κ => g s κ (c κ)) (glue hK.le y fun κ => g' s κ (c κ)) t.1 =
      ∑ᶠ c : ∀ κ, Fin (n κ), ∏ᶠ t : {s : OrdSimplex K // s.support ∉ L.faces},
        weight h S oK Γ (glue hK.le x fun κ => e κ (c κ)) (glue hK.le y fun κ => e' κ (c κ)) t.1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [g, g']
    | insert κ₁ s hκ₁ ih =>
      rw [← ih, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
        ← (Equiv.piSplitAt κ₁ fun κ => Fin (n κ)).symm.sum_comp,
        ← (Equiv.piSplitAt κ₁ fun κ => Fin (n κ)).symm.sum_comp,
        Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun c _ => ?_
      -- the vectors away from `κ₁`
      let x₀ : ∀ κ : {κ : K.OrdTetrahedron // (OrdSimplex.tetrahedron κ).support ∉ L.faces},
          Γ.AssocSpace true κ.1 := fun κ => if hκ : κ = κ₁ then 0 else g s κ (c ⟨κ, hκ⟩)
      let y₀ : ∀ κ : {κ : K.OrdTetrahedron // (OrdSimplex.tetrahedron κ).support ∉ L.faces},
          Γ.AssocSpace false κ.1 := fun κ => if hκ : κ = κ₁ then 0 else g' s κ (c ⟨κ, hκ⟩)
      have hx : ∀ t i, t = s ∨ t = insert κ₁ s →
          (fun κ => g t κ ((Equiv.piSplitAt κ₁ fun κ => Fin (n κ)).symm (i, c) κ)) =
            update x₀ κ₁ (g t κ₁ i) := by
        intro t i ht
        funext κ
        rcases eq_or_ne κ κ₁ with rfl | hκ
        · simp [Equiv.piSplitAt]
        · rw [Function.update_of_ne hκ]
          rcases ht with rfl | rfl <;> simp [x₀, hκ, Equiv.piSplitAt, g, Finset.mem_insert]
      have hy : ∀ t i, t = s ∨ t = insert κ₁ s →
          (fun κ => g' t κ ((Equiv.piSplitAt κ₁ fun κ => Fin (n κ)).symm (i, c) κ)) =
            update y₀ κ₁ (g' t κ₁ i) := by
        intro t i ht
        funext κ
        rcases eq_or_ne κ κ₁ with rfl | hκ
        · simp [Equiv.piSplitAt]
        · rw [Function.update_of_ne hκ]
          rcases ht with rfl | rfl <;> simp [y₀, hκ, Equiv.piSplitAt, g', Finset.mem_insert]
      have key := sum_finprod_weight_update_eq h S oK Γ (glue hK.le x x₀) (glue hK.le y y₀) hK κ₁.2
        (f κ₁) (e κ₁) (f' κ₁) (e' κ₁) (hf κ₁) (he κ₁)
      refine (Finset.sum_congr rfl fun i _ => ?_).trans (key.trans (Finset.sum_congr rfl fun i _ => ?_))
      · rw [hx _ i (Or.inr rfl), hy _ i (Or.inr rfl), glue_update, glue_update]
        simp [g, g']
      · rw [hx _ i (Or.inl rfl), hy _ i (Or.inl rfl), glue_update, glue_update]
        simp [g, g', hκ₁]
  have huniv := main Finset.univ
  simp only [g, g', Finset.mem_univ, if_true] at huniv
  exact huniv.symm

end Published2.DouglasReutter
