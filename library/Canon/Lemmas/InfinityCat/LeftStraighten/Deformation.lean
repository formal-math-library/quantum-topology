import Canon.Lemmas.InfinityCat.LeftStraighten.Lifting
import Mathlib.AlgebraicTopology.SimplicialSet.Horn

/-!
# Deforming a left fibration onto its last fibre

A homotopy from the identity of the base of a left fibration onto a simplicial subset lifts to
one of the total object, stationary over the subset.  If it is vertical over a further base, maps
into a left fibration over that base extend from every invariant subobject that receives its end,
as homotopies over a constant homotopy lift from the end `1`.  For `S ⊗ Δ[m]` this retracts a
left fibration onto its fibre over the last vertex, keeping the part over the horn `Λ[m, m]`.

## Main results

* `SSet.leftFibrations.exists_extension_of_verticalDeformation`
* `SSet.leftFibrations.exists_lift_deformation`
* `SSet.toLastVertex`: the contraction of a simplex onto its last vertex.
* `SSet.leftFibrations.exists_deformation_lastVertex`, `exists_extension_lastVertex`: the
  deformation of a left fibration over `S ⊗ Δ[m]` and the extension of maps along it.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet

namespace leftFibrations

variable {X S T : SSet.{u}} {q : X ⟶ S}

/-- Maps over `S` into a left fibration extend along a monomorphism `i` when a homotopy over `S`
from the identity preserves the source of `i` and ends in it. -/
theorem exists_extension_of_verticalDeformation (hq : leftFibrations q) {A : SSet.{u}} (π : T ⟶ S)
    (i : A ⟶ T) [Mono i] (H : T ⊗ Δ[1] ⟶ T) (hπ : H ≫ π = fst T Δ[1] ≫ π) (h₀ : ι₀ ≫ H = 𝟙 T)
    (HA : A ⊗ Δ[1] ⟶ A) (hHA : HA ≫ i = (i ▷ Δ[1]) ≫ H) (r : T ⟶ A) (hr : r ≫ i = ι₁ ≫ H)
    (a : A ⟶ X) (ha : a ≫ q = i ≫ π) : ∃ b : T ⟶ X, b ≫ q = π ∧ i ≫ b = a := by
  have hA₀ : ι₀ ≫ HA = 𝟙 A := by
    rw [← cancel_mono i, Category.assoc, hHA, ← Category.assoc, ι₀_comp, Category.assoc, h₀,
      Category.comp_id, Category.id_comp]
  have hA₁ : ι₁ ≫ HA = i ≫ r := by
    rw [← cancel_mono i, Category.assoc, hHA, ← Category.assoc, ι₁_comp, Category.assoc,
      Category.assoc, hr]
  obtain ⟨L, hL, hLu, -⟩ := hq.exists_homotopy_lift_one_of_const i π (HA ≫ a) (r ≫ a)
    (by rw [Category.assoc, ha, reassoc_of% hHA, hπ, whiskerRight_fst_assoc])
    (by rw [Category.assoc, ha, reassoc_of% hr, hπ, ι₁_fst_assoc])
    (by rw [← Category.assoc, ← hA₁, Category.assoc])
  refine ⟨ι₀ ≫ L, by rw [Category.assoc, hL, ι₀_fst_assoc], ?_⟩
  rw [← Category.assoc, ← ι₀_comp, Category.assoc, hLu, ← Category.assoc, hA₀, Category.id_comp]

/-- A left fibration lifts a homotopy from the identity of its base that is stationary on a
simplicial subset and ends in it. -/
theorem exists_lift_deformation {E B : SSet.{u}} {p : E ⟶ B} (hp : leftFibrations p)
    (K : B ⊗ Δ[1] ⟶ B) (k₀ : ι₀ ≫ K = 𝟙 B) (B₀ : B.Subcomplex)
    (hB₀ : (B₀.ι ▷ Δ[1]) ≫ K = fst _ _ ≫ B₀.ι) (k₁ : Subcomplex.range (ι₁ ≫ K) ≤ B₀) :
    ∃ H : E ⊗ Δ[1] ⟶ E, H ≫ p = (p ▷ Δ[1]) ≫ K ∧ ι₀ ≫ H = 𝟙 E ∧
      ((B₀.preimage p).ι ▷ Δ[1]) ≫ H = fst _ _ ≫ (B₀.preimage p).ι ∧
      Subcomplex.range (ι₁ ≫ H) ≤ B₀.preimage p := by
  let E₀ := B₀.preimage p
  have e : E₀.ι ≫ p = Subcomplex.lift (E₀.ι ≫ p) (by rintro n _ ⟨x, rfl⟩; exact x.2) ≫ B₀.ι :=
    rfl
  obtain ⟨H, hH, hHu, hH₀⟩ := hp.exists_homotopy_lift E₀.ι ((p ▷ Δ[1]) ≫ K)
    (fst _ _ ≫ E₀.ι) (𝟙 E)
    (by
      rw [← comp_whiskerRight_assoc, e, comp_whiskerRight_assoc, hB₀, whiskerRight_fst_assoc,
        ← e, Category.assoc])
    (by rw [Category.id_comp, ← Category.assoc, ι₀_comp, Category.assoc, k₀, Category.comp_id])
    (by rw [Category.comp_id, ι₀_fst_assoc])
  refine ⟨H, hH, hH₀, hHu, ?_⟩
  rintro n _ ⟨x, rfl⟩
  refine k₁ n ⟨p.app n x, ?_⟩
  have h : (ι₁ ≫ H) ≫ p = p ≫ ι₁ ≫ K := by
    rw [Category.assoc, hH, ← Category.assoc, ι₁_comp, Category.assoc]
  exact (congrArg (fun φ : E ⟶ B ↦ φ.app n x) h).symm

end leftFibrations

/-- The contraction of a simplex onto its last vertex. -/
noncomputable def toLastVertex (m : ℕ) : (Δ[m] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[m] where
  app n := ↾fun z ↦ stdSimplex.objMk
    ⟨fun l ↦ if stdSimplex.asOrderHom z.2 l = 0 then stdSimplex.asOrderHom z.1 l else Fin.last m,
      fun a b hab ↦ by
        have h := (stdSimplex.asOrderHom z.2).monotone hab
        dsimp only
        split_ifs with ha hb hb
        · exact (stdSimplex.asOrderHom z.1).monotone hab
        · exact Fin.le_last _
        · exact absurd (le_antisymm (hb ▸ h) (Fin.zero_le _)) ha
        · exact le_rfl⟩
  naturality n n' φ := rfl

/-- The contraction starts at the identity. -/
lemma ι₀_toLastVertex (m : ℕ) : ι₀ ≫ toLastVertex.{u} m = 𝟙 _ := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦
    stdSimplex.objEquiv.injective ?_
  ext l : 3
  rfl

/-- The simplices at the last vertex. -/
noncomputable def lastVertex (m : ℕ) : (Δ[m] : SSet.{u}).Subcomplex where
  obj _ := {x | ∀ l, stdSimplex.asOrderHom x l = Fin.last m}
  map _ _ hx _ := hx _

/-- The contraction is stationary at the last vertex. -/
lemma toLastVertex_of_mem {m : ℕ} {n : SimplexCategoryᵒᵖ} (x : (Δ[m] : SSet.{u}).obj n)
    (hx : x ∈ (lastVertex m).obj n) (τ : (Δ[1] : SSet.{u}).obj n) :
    (toLastVertex m).app n (x, τ) = x := by
  refine stdSimplex.objEquiv.injective ?_
  ext l : 3
  change (if stdSimplex.asOrderHom τ l = 0 then stdSimplex.asOrderHom x l else Fin.last m) =
    stdSimplex.asOrderHom x l
  rw [hx l, ite_self]

/-- The contraction keeps the horn `Λ[m, m]`. -/
lemma toLastVertex_mem_horn {m : ℕ} {n : SimplexCategoryᵒᵖ} (x : (Δ[m] : SSet.{u}).obj n)
    (hx : x ∈ (Λ[m, Fin.last m] : (Δ[m] : SSet.{u}).Subcomplex).obj n)
    (τ : (Δ[1] : SSet.{u}).obj n) :
    (toLastVertex m).app n (x, τ) ∈ (Λ[m, Fin.last m] : (Δ[m] : SSet.{u}).Subcomplex).obj n := by
  rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem] at hx ⊢
  obtain ⟨j, hj⟩ := hx
  simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, not_or, not_exists] at hj
  refine ⟨j, ?_⟩
  simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, not_or, not_exists]
  refine ⟨fun l ↦ ?_, hj.2⟩
  change ¬(if stdSimplex.asOrderHom τ l = 0 then stdSimplex.asOrderHom x l else Fin.last m) = j
  split_ifs
  · exact hj.1 l
  · exact fun h ↦ hj.2 h.symm

namespace leftFibrations

variable {E S X : SSet.{u}} {m : ℕ} {p : E ⟶ S ⊗ Δ[m]}

/-- **Deformation of a left fibration over `S ⊗ Δ[m]` onto its last fibre**: a homotopy over `S`
from the identity, stationary on the fibre over the last vertex, ending in it and keeping the
part over the horn `Λ[m, m]`. -/
theorem exists_deformation_lastVertex (hp : leftFibrations p) :
    ∃ H : E ⊗ Δ[1] ⟶ E, H ≫ p ≫ fst S Δ[m] = fst _ _ ≫ p ≫ fst S Δ[m] ∧ ι₀ ≫ H = 𝟙 E ∧
      (∀ {n} (x : E.obj n), (p.app n x).2 ∈ (lastVertex m).obj n →
        ∀ τ, H.app n (x, τ) = x) ∧
      (∀ {n} (x : E.obj n), (p.app n ((ι₁ ≫ H).app n x)).2 ∈ (lastVertex m).obj n) ∧
      ∀ {n} (x : E.obj n) (τ : (Δ[1] : SSet.{u}).obj n),
        (p.app n x).2 ∈ (Λ[m, Fin.last m] : (Δ[m] : SSet.{u}).Subcomplex).obj n →
        (p.app n (H.app n (x, τ))).2 ∈
          (Λ[m, Fin.last m] : (Δ[m] : SSet.{u}).Subcomplex).obj n := by
  let K : (S ⊗ Δ[m]) ⊗ Δ[1] ⟶ S ⊗ Δ[m] :=
    lift (fst _ _ ≫ fst S Δ[m]) ((snd S Δ[m] ▷ Δ[1]) ≫ toLastVertex m)
  let B₀ : (S ⊗ (Δ[m] : SSet.{u})).Subcomplex := (lastVertex m).preimage (snd S Δ[m])
  have k₀ : ι₀ ≫ K = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ι₀_fst_assoc, Category.id_comp]
    · rw [Category.assoc, lift_snd, ← Category.assoc, ι₀_comp, Category.assoc, ι₀_toLastVertex,
        Category.comp_id, Category.id_comp]
  have hB₀ : (B₀.ι ▷ Δ[1]) ≫ K = fst _ _ ≫ B₀.ι := by
    refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    exact Prod.ext rfl (toLastVertex_of_mem _ z.1.2 _)
  have k₁ : Subcomplex.range (ι₁ ≫ K) ≤ B₀ := by
    rintro n _ ⟨x, rfl⟩ l
    exact if_neg (t := stdSimplex.asOrderHom x.2 l) (show ¬((1 : Fin 2) = 0) by decide)
  obtain ⟨H, hH, hH₀, hHu, hH₁⟩ := hp.exists_lift_deformation K k₀ B₀ hB₀ k₁
  refine ⟨H, ?_, hH₀, fun {n} x hx τ ↦ ?_, fun {n} x ↦ hH₁ n ⟨x, rfl⟩, fun {n} x τ hx ↦ ?_⟩
  · rw [reassoc_of% hH, lift_fst, whiskerRight_fst_assoc]
  · exact congrArg (fun φ : ((B₀.preimage p : E.Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ E ↦
      φ.app n (⟨x, hx⟩, τ)) hHu
  · rw [show p.app n (H.app n (x, τ)) = K.app n (p.app n x, τ) from
      congrArg (fun φ : E ⊗ Δ[1] ⟶ S ⊗ Δ[m] ↦ φ.app n (x, τ)) hH]
    exact toLastVertex_mem_horn _ hx τ

/-- Maps over `S` into a left fibration extend to a left fibration over `S ⊗ Δ[m]` with
parameters from its part over `A` and a subobject of the parameters, for `A` the fibre over the
last vertex or the part over the horn `Λ[m, m]`. -/
theorem exists_extension_lastVertex {q : X ⟶ S} (hq : leftFibrations q) (hp : leftFibrations p)
    {Z : SSet.{u}} (Z₀ : Z.Subcomplex) (A : (Δ[m] : SSet.{u}).Subcomplex)
    (hA : A = lastVertex m ∨ 0 < m ∧ A = Λ[m, Fin.last m])
    (a : ((A.preimage (p ≫ snd S Δ[m])).unionProd Z₀ : SSet.{u}) ⟶ X)
    (ha : a ≫ q = ((A.preimage (p ≫ snd S Δ[m])).unionProd Z₀).ι ≫ fst E Z ≫ p ≫ fst S Δ[m]) :
    ∃ b : E ⊗ Z ⟶ X, b ≫ q = fst E Z ≫ p ≫ fst S Δ[m] ∧
      ((A.preimage (p ≫ snd S Δ[m])).unionProd Z₀).ι ≫ b = a := by
  obtain ⟨H, hH, hH₀, hfix, hend, hhorn⟩ := hp.exists_deformation_lastVertex
  let E₀ := A.preimage (p ≫ snd S Δ[m])
  have hinv : ∀ {n} (x : E.obj n) (τ : (Δ[1] : SSet.{u}).obj n),
      x ∈ E₀.obj n → H.app n (x, τ) ∈ E₀.obj n := fun {n} x τ hx ↦ by
    obtain rfl | ⟨-, rfl⟩ := hA
    · rwa [hfix x hx τ]
    · exact hhorn x τ hx
  have hE₁ : ∀ {n} (x : E.obj n), (ι₁ ≫ H).app n x ∈ E₀.obj n := fun {n} x ↦ by
    obtain rfl | ⟨hm, rfl⟩ := hA
    · exact hend x
    · change (p.app n ((ι₁ ≫ H).app n x)).2 ∈ (Λ[m, Fin.last m] : Subcomplex.{u} _).obj n
      rw [mem_horn_iff, Set.ne_univ_iff_exists_notMem]
      refine ⟨⟨0, Nat.succ_pos m⟩, ?_⟩
      simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff, not_or, not_exists]
      refine ⟨fun l h ↦ ?_, fun h ↦ ?_⟩
      · have := congrArg Fin.val ((hend x l).symm.trans h)
        simp at this
        omega
      · have := congrArg Fin.val h
        simp at this
        omega
  let U := E₀.unionProd Z₀
  let G : (E ⊗ Z) ⊗ Δ[1] ⟶ E ⊗ Z := lift ((fst E Z ▷ Δ[1]) ≫ H) (fst _ _ ≫ snd E Z)
  have hGU : Subcomplex.range ((U.ι ▷ Δ[1]) ≫ G) ≤ U := by
    rintro n _ ⟨⟨⟨⟨x, z⟩, hxz⟩, τ⟩, rfl⟩
    obtain h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 hxz
    · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h)
    · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (hinv x τ h))
  have hG₁ : Subcomplex.range (ι₁ ≫ G) ≤ U := by
    rintro n _ ⟨⟨x, z⟩, rfl⟩
    exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (hE₁ x))
  exact hq.exists_extension_of_verticalDeformation (fst E Z ≫ p ≫ fst S Δ[m]) U.ι G
    (by rw [lift_fst_assoc, Category.assoc, hH, whiskerRight_fst_assoc])
    (CartesianMonoidalCategory.hom_ext _ _
      (by rw [Category.assoc, lift_fst, ← Category.assoc, ι₀_comp, Category.assoc, hH₀,
        Category.comp_id, Category.id_comp])
      (by rw [Category.assoc, lift_snd, ι₀_fst_assoc, Category.id_comp]))
    (Subcomplex.lift _ hGU) (Subcomplex.lift_ι _ _) (Subcomplex.lift _ hG₁)
    (Subcomplex.lift_ι _ _) a ha

end leftFibrations

end SSet
