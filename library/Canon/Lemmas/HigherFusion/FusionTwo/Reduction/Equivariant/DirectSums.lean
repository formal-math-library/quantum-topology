/-
Zero objects and direct sums of equivariant objects.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.HomCategory
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Equivariant.SumProjection

/-!
# Direct sums of equivariant objects

For a weak action by linear pseudofunctors on a linear 2-category with a zero object and direct
sums of objects, equivariant objects have both.

* `HigherFusion.Reduction.MergeData.Equivariant.hasFiniteDirectSums`: zero object and direct sums.
-/

universe w w' v u

open CategoryTheory Bicategory Limits
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction.MergeData.Equivariant

variable (k : Type w) [Field k] {M : Type u} [Bicategory.{w', v} M]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, CategoryTheory.Linear k (a ⟶ b)]
  [LocallyLinear k M] {K : Type} [Mul K] {D : MergeData K M} [∀ g, (D.T g).IsLinear k]

include k in
/-- An equivariant 1-morphism is zero when the underlying one is. -/
theorem isZero_of_hom {a b : D.Equivariant} {f : a ⟶ b}
    (hf : IsZero f.1.hom) : IsZero f := by
  let := homPreadditive k a b
  exact (IsZero.iff_id_eq_zero f).2 (Pointed.hom₂_ext (hf.eq_of_src _ _))

include k in
/-- A zero object gives an equivariant one. -/
theorem exists_isZero [∀ a b : M, HasFiniteBiproducts (a ⟶ b)] {Z : M} (hZ : IsZero (𝟙 Z)) :
    ∃ z : D.Equivariant, IsZero (𝟙 z) := by
  have hs : ∀ {Y : M} (f : Z ⟶ Y), IsZero f := fun f ↦
    (isZero_comp_left k hZ f).of_iso (λ_ f).symm
  have ht : ∀ {Y : M} (f : Y ⟶ Z), IsZero f := fun f ↦
    (isZero_comp_right k f hZ).of_iso (ρ_ f).symm
  have h0 (g : K) : IsZero (𝟙 ((D.T g).obj Z)) :=
    (isZero_map k (D.T g) hZ).of_iso ((D.T g).mapId Z).symm
  let pt (g : K) : Z ⟶ (D.T g).obj Z := ⨁ fun i : Fin 0 ↦ i.elim0
  let back (g : K) : (D.T g).obj Z ⟶ Z := ⨁ fun i : Fin 0 ↦ i.elim0
  let z : D.Equivariant :=
    { toPointed := ⟨Z, pt⟩
      pt_isEquivalence := fun g ↦
        ⟨back g, ⟨hZ.iso (hs _)⟩, ⟨((isZero_comp_left k (ht (back g)) (pt g))).iso (h0 g)⟩⟩
      μ := fun _ ↦ (hs _).iso (hs _)
      coherence := fun _ _ _ _ ↦ Iso.ext ((hs _).eq_of_src _ _) }
  exact ⟨z, isZero_of_hom k hZ⟩

/-- The family of two equivariant objects. -/
abbrev pair (a b : D.Equivariant) : Fin 2 → D.Equivariant := pairOf a b

include k in
/-- Two equivariant objects have a direct sum when the underlying objects have one. -/
theorem nonempty_binaryDirectSum [∀ a b : M, HasFiniteBiproducts (a ⟶ b)] (a b : D.Equivariant)
    (S : BinaryDirectSum a.obj b.obj) :
    letI := fun x y : D.Equivariant ↦ homPreadditive k x y
    Nonempty (BinaryDirectSum a b) := by
  let := fun x y : D.Equivariant ↦ homPreadditive k x y
  obtain ⟨E₀⟩ := nonempty_sumData (k := k) S
  let c := pair a b
  have hc : (fun i ↦ (c i).obj) = pairOf a.obj b.obj := by
    funext i; fin_cases i <;> rfl
  let E : SumData (fun i ↦ (c i).obj) S.pt := hc ▸ E₀
  let s : D.Equivariant := sumObject (k := k) c E
  choose τ hτ hu using exists_sumProj (k := k) c E
  let P (i : Fin 2) : s ⟶ c i := ⟨⟨E.π i, τ i⟩, hτ i⟩
  let I (i : Fin 2) : c i ⟶ s := sumIncl (k := k) c E i
  let U (i : Fin 2) : I i ≫ P i ≅ 𝟙 (c i) := isoMk (Pointed.isoMk (E.unit i) (hu i))
  have hzero {i j : Fin 2} (h : i ≠ j) : IsZero (I i ≫ P j) := isZero_of_hom k (E.orth h)
  have hfaith : ∀ {d : M} {x y : S.pt ⟶ d} {σ σ' : x ⟶ y},
      (∀ i, (I i).1.hom ◁ σ = (I i).1.hom ◁ σ') → σ = σ' := E.whiskerLeft_injective (k := k)
  have hz {i j : Fin 2} (h : j ≠ i) (g : K) :
      IsZero ((c j).pt g ≫ (D.T g).map ((I j).1.hom ≫ E.π i ≫ E.ι i)) :=
    isZero_comp_right k _ (isZero_map k (D.T g) (E.isZero_ι_summand (k := k) h))
  have hinc (i : Fin 2) : Pointed.IsCompat (𝟙 s.toPointed) ((P i).1 ≫ (I i).1) (E.inc i) :=
    Pointed.isCompat_of_whiskerLeft (fun j ↦ (I j).1) hfaith fun j ↦ by
      by_cases h : j = i
      · subst h
        let Θ : (I j).1 ≫ 𝟙 s.toPointed ⟶ (I j).1 ≫ (P j).1 ≫ (I j).1 :=
          (ρ_ (I j).1).hom ≫ (λ_ (I j).1).inv ≫
            (Pointed.isoMk (E.unit j) (hu j)).inv ▷ (I j).1 ≫ (α_ _ _ _).hom
        have e : Θ.1 = E.ι j ◁ E.inc j := (E.normal j).symm
        exact e ▸ Θ.2
      · exact fun g ↦ (hz h g).eq_of_tgt _ _
  have hproj (i : Fin 2) : Pointed.IsCompat ((P i).1 ≫ (I i).1) (𝟙 s.toPointed) (E.proj i) :=
    Pointed.isCompat_of_whiskerLeft (fun j ↦ (I j).1) hfaith fun j ↦ by
      by_cases h : j = i
      · subst h
        let Θ : (I j).1 ≫ (P j).1 ≫ (I j).1 ⟶ (I j).1 ≫ 𝟙 s.toPointed :=
          (α_ _ _ _).inv ≫ (Pointed.isoMk (E.unit j) (hu j)).hom ▷ (I j).1 ≫
            (λ_ (I j).1).hom ≫ (ρ_ (I j).1).inv
        have e : Θ.1 = E.ι j ◁ E.proj j := (E.whiskerLeft_proj (k := k) j).symm
        exact e ▸ Θ.2
      · exact fun g ↦ (isZero_comp_left k (E.isZero_ι_summand (k := k) h) _).eq_of_src _ _
  let inc (i : Fin 2) : 𝟙 s ⟶ P i ≫ I i :=
    (⟨E.inc i, hinc i⟩ : 𝟙 s.toPointed ⟶ (P i).1 ≫ (I i).1)
  let proj (i : Fin 2) : P i ≫ I i ⟶ 𝟙 s :=
    (⟨E.proj i, hproj i⟩ : (P i).1 ≫ (I i).1 ⟶ 𝟙 s.toPointed)
  let β : BinaryBicone (P 0 ≫ I 0) (P 1 ≫ I 1) :=
    { pt := 𝟙 s
      fst := inc 0
      snd := inc 1
      inl := proj 0
      inr := proj 1
      inl_fst := Pointed.hom₂_ext (E.proj_inc_self (k := k) 0)
      inl_snd := Pointed.hom₂_ext (E.proj_inc (k := k) (by decide))
      inr_fst := Pointed.hom₂_ext (E.proj_inc (k := k) (by decide))
      inr_snd := Pointed.hom₂_ext (E.proj_inc_self (k := k) 1) }
  exact ⟨{
    pt := s, ι₁ := I 0, ι₂ := I 1, π₁ := P 0, π₂ := P 1, ιπ₁ := U 0, ιπ₂ := U 1
    isZero_ι₁_π₂ := hzero (by decide), isZero_ι₂_π₁ := hzero (by decide)
    bicone := β
    isBilimit := isBinaryBilimitOfTotal β
      (Pointed.hom₂_ext ((Fin.sum_univ_two _).symm.trans E.total))
    biconeIso := Iso.refl _ }⟩

variable (D) in
/-- **Equivariant objects have a zero object and direct sums** when the underlying ones do. -/
theorem hasFiniteDirectSums [HasFiniteDirectSums M] :
    letI := fun a b : D.Equivariant ↦ homPreadditive k a b
    HasFiniteDirectSums D.Equivariant := by
  let := fun a b : D.Equivariant ↦ homPreadditive k a b
  obtain ⟨Z, hZ⟩ := HasFiniteDirectSums.exists_isZero (B := M)
  exact
    { homBiproducts := fun a b ↦ hasFiniteBiproducts_hom k a b
      whiskerLeft_add := fun _ _ _ _ _ ↦
        Pointed.hom₂_ext (LocallyLinear.whiskerLeft_add (k := k) _ _ _)
      add_whiskerRight := fun _ _ _ ↦
        Pointed.hom₂_ext (LocallyLinear.add_whiskerRight (k := k) _ _ _)
      exists_isZero := exists_isZero k hZ
      nonempty_binaryDirectSum := fun a b ↦ nonempty_binaryDirectSum k a b
        (HasFiniteDirectSums.nonempty_binaryDirectSum a.obj b.obj).some }

end HigherFusion.Reduction.MergeData.Equivariant
