import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Retract
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Direct sums and isomorphisms lift along functors

Let `F` be an additive functor such that the endomorphisms of `F Q` lift to endomorphisms of `Q` and
such that the endomorphisms of `Q` that become zero are nilpotent. Then the decompositions of `F Q`
into direct sums lift to decompositions of `Q`. Isomorphisms between such objects lift as well.

## Main results

* `exists_retract_of_isNilpotent`, `exists_iso_biproduct_of_isNilpotent`: direct summands and direct
  sums lift.
* `nonempty_iso_of_isNilpotent`: isomorphisms lift.
* `nonempty_iso_biproduct_of_isNilpotent`: the same for direct sums of objects of different degrees,
  if the morphisms of degree zero lift.
* `exists_iso_of_retract_biproduct_of_injective`: a retract of a direct sum that is one of the
  summands, since its image is indecomposable.
-/

open CategoryTheory Limits

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D] {F : C ⥤ D}
  [F.Additive]

/-- An additive functor, as a homomorphism between rings of endomorphisms. -/
def endRingHom (F : C ⥤ D) [F.Additive] (Q : C) : End Q →+* End (F.obj Q) :=
  { F.mapEnd Q with
    map_zero' := F.map_zero _ _
    map_add' := fun _ _ => F.map_add }

/-- An endomorphism is an isomorphism if the identity lifts its image and the endomorphisms that
become zero are nilpotent. -/
theorem isIso_of_isNilpotent {Q : C} (h : ∀ g : End Q, F.map g = 0 → IsNilpotent g) {g : Q ⟶ Q}
    (hg : F.map g = 𝟙 _) : IsIso g := by
  let g' : End Q := g
  have : IsNilpotent (1 - g') := h _ (F.map_sub.trans (sub_eq_zero.2 ((F.map_id Q).trans hg.symm)))
  exact (isUnit_iff_isIso g').1 (by simpa using IsNilpotent.isUnit_one_sub this)

/-- Isomorphisms lift if the morphisms lift and the endomorphisms that become zero are nilpotent. -/
theorem nonempty_iso_of_isNilpotent {Q Q' : C} (h : ∀ g : End Q, F.map g = 0 → IsNilpotent g)
    (h' : ∀ g : End Q', F.map g = 0 → IsNilpotent g) {a : Q ⟶ Q'} {b : Q' ⟶ Q}
    (hab : F.map a ≫ F.map b = 𝟙 _) (hba : F.map b ≫ F.map a = 𝟙 _) : Nonempty (Q ≅ Q') := by
  have h₁ : IsIso (a ≫ b) := isIso_of_isNilpotent h (by rw [F.map_comp, hab])
  have h₂ : IsIso (b ≫ a) := isIso_of_isNilpotent h' (by rw [F.map_comp, hba])
  have : Mono a := mono_of_mono a b
  have : IsSplitEpi a := ⟨⟨⟨inv (b ≫ a) ≫ b, by simp⟩⟩⟩
  exact ⟨@asIso _ _ _ _ a (isIso_of_mono_of_isSplitEpi a)⟩

variable [IsIdempotentComplete C]

/-- Direct summands lift if the endomorphisms lift and those that become zero are nilpotent. -/
theorem exists_retract_of_isNilpotent {Q : C} {X : D} (r : Retract X (F.obj Q))
    (h : ∀ g : End Q, F.map g = 0 → IsNilpotent g)
    (hs : Function.Surjective (F.map : (Q ⟶ Q) → _)) :
    ∃ N : C, Nonempty (Retract N Q) ∧ Nonempty (F.obj N ≅ X) := by
  obtain ⟨ε, hε, hF⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent (endRingHom F Q)
    (fun g hg => h g hg) (r.r ≫ r.i) (hs _) (show (r.r ≫ r.i) ≫ r.r ≫ r.i = r.r ≫ r.i by simp)
  obtain ⟨N, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split Q ε hε
  have hF : F.map p ≫ F.map i = r.r ≫ r.i := by
    rw [← F.map_comp, hpi]
    exact hF
  refine ⟨N, ⟨⟨i, p, hip⟩⟩, ⟨⟨F.map i ≫ r.r, r.i ≫ F.map p, ?_, ?_⟩⟩⟩
  · have h₁ : F.map i ≫ (r.r ≫ r.i) ≫ F.map p = 𝟙 _ := by
      rw [← hF, Category.assoc, ← F.map_comp_assoc, hip, ← F.map_comp, hip]
      simp
    simpa using h₁
  · have h₁ : r.i ≫ (F.map p ≫ F.map i) ≫ r.r = 𝟙 _ := by simp [hF]
    simpa using h₁

variable [HasFiniteBiproducts C] [HasFiniteBiproducts D]

/-- **Direct sums lift along functors** if the endomorphisms lift and those that become zero are
nilpotent. -/
theorem exists_iso_biproduct_of_isNilpotent {Q : C} {n : ℕ} {X : Fin n → D}
    (e : F.obj Q ≅ ⨁ X) (h : ∀ g : End Q, F.map g = 0 → IsNilpotent g)
    (hs : Function.Surjective (F.map : (Q ⟶ Q) → _)) :
    ∃ N : Fin n → C, Nonempty (Q ≅ ⨁ N) ∧ ∀ c, Nonempty (F.obj (N c) ≅ X c) := by
  classical
  let ε (c : Fin n) : End (F.obj Q) := e.hom ≫ biproduct.π X c ≫ biproduct.ι X c ≫ e.inv
  have hε : CompleteOrthogonalIdempotents ε :=
    { idem c := show ε c ≫ ε c = ε c by simp [ε]
      ortho c c' hc := show ε c' ≫ ε c = 0 by simp [ε, biproduct.ι_π_ne_assoc _ hc.symm]
      complete := by
        have h : e.hom ≫ (∑ c, biproduct.π X c ≫ biproduct.ι X c) ≫ e.inv = 𝟙 _ := by
          rw [biproduct.total, Category.id_comp, e.hom_inv_id]
        rw [Preadditive.sum_comp, Preadditive.comp_sum] at h
        simp only [Category.assoc] at h
        exact h }
  obtain ⟨ε', hε', hF⟩ := CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker (endRingHom F Q)
    (fun g hg => h g hg) hε fun c => hs (ε c)
  choose N i p hip hpi using fun c => IsIdempotentComplete.idempotents_split Q (ε' c) (hε'.idem c)
  have hF (c) : F.map (p c) ≫ F.map (i c) = ε c := by
    rw [← F.map_comp, hpi]
    exact congr_fun hF c
  refine ⟨N, ⟨⟨biproduct.lift p, biproduct.desc i, ?_, ?_⟩⟩, fun c =>
    ⟨⟨F.map (i c) ≫ e.hom ≫ biproduct.π X c, biproduct.ι X c ≫ e.inv ≫ F.map (p c), ?_, ?_⟩⟩⟩
  · rw [biproduct.lift_desc]
    exact (Finset.sum_congr rfl fun c _ => hpi c).trans hε'.complete
  · ext c c'
    rw [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.id_comp]
    obtain rfl | hc := eq_or_ne c' c
    · rw [hip, biproduct.ι_π_self]
    · have h₀ : (p c' ≫ i c') ≫ p c ≫ i c = 0 := by
        rw [hpi, hpi]
        exact hε'.ortho hc.symm
      rw [biproduct.ι_π_ne _ hc]
      simpa [reassoc_of% hip, hip] using congrArg (i c' ≫ · ≫ p c) h₀
  · have h₁ : F.map (i c) ≫ ε c ≫ F.map (p c) = 𝟙 _ := by
      rw [← hF, Category.assoc, ← F.map_comp_assoc, hip, ← F.map_comp, hip]
      simp
    simpa [ε] using h₁
  · have h₁ : biproduct.ι X c ≫ e.inv ≫ (F.map (p c) ≫ F.map (i c)) ≫ e.hom ≫ biproduct.π X c =
        𝟙 _ := by
      rw [hF]
      simp [ε]
    simpa using h₁

section Graded

omit [IsIdempotentComplete C] [HasFiniteBiproducts D]

variable {m m' : ℕ} {A : Fin m → C} {B : Fin m' → C}

/-- Morphisms from `F (⨁ A)` are determined by their components. -/
theorem map_biproduct_hom_ext' {Z : D} {f g : F.obj (⨁ A) ⟶ Z}
    (h : ∀ r, F.map (biproduct.ι A r) ≫ f = F.map (biproduct.ι A r) ≫ g) : f = g := by
  have key (f : F.obj (⨁ A) ⟶ Z) :
      ∑ r, F.map (biproduct.π A r) ≫ F.map (biproduct.ι A r) ≫ f = f := by
    have := congrArg (F.map · ≫ f) (biproduct.total (f := A))
    simpa only [F.map_sum, F.map_comp, Preadditive.sum_comp, Category.assoc, F.map_id,
      Category.id_comp] using this
  rw [← key f, ← key g]
  simp only [h]

/-- Morphisms to `F (⨁ B)` are determined by their components. -/
theorem map_biproduct_hom_ext {Z : D} {f g : Z ⟶ F.obj (⨁ B)}
    (h : ∀ s, f ≫ F.map (biproduct.π B s) = g ≫ F.map (biproduct.π B s)) : f = g := by
  have key (f : Z ⟶ F.obj (⨁ B)) :
      ∑ s, (f ≫ F.map (biproduct.π B s)) ≫ F.map (biproduct.ι B s) = f := by
    have := congrArg (f ≫ F.map ·) (biproduct.total (f := B))
    simpa only [F.map_sum, F.map_comp, Preadditive.comp_sum, Category.assoc, F.map_id,
      Category.comp_id] using this
  rw [← key f, ← key g]
  simp only [h]

/-- Let the objects `A r` and `B s` have degrees such that no nonzero morphism between `F (A r)` and
`F (B s)` lowers the degree. The part of degree zero of an isomorphism between `F (⨁ A)` and
`F (⨁ B)` is an isomorphism. -/
theorem comp_eq_id_of_graded (n : Fin m → ℤ) (n' : Fin m' → ℤ)
    {e : F.obj (⨁ A) ⟶ F.obj (⨁ B)} {e' : F.obj (⨁ B) ⟶ F.obj (⨁ A)} (he : e ≫ e' = 𝟙 _)
    (h₁ : ∀ r s (f : F.obj (A r) ⟶ F.obj (B s)), n' s < n r → f = 0)
    (h₂ : ∀ s r (f : F.obj (B s) ⟶ F.obj (A r)), n r < n' s → f = 0)
    {a : ∀ r s, A r ⟶ B s} {b : ∀ s r, B s ⟶ A r}
    (ha : ∀ r s, F.map (a r s) =
      if n r = n' s then F.map (biproduct.ι A r) ≫ e ≫ F.map (biproduct.π B s) else 0)
    (hb : ∀ s r, F.map (b s r) =
      if n r = n' s then F.map (biproduct.ι B s) ≫ e' ≫ F.map (biproduct.π A r) else 0) :
    F.map (biproduct.matrix a) ≫ F.map (biproduct.matrix b) = 𝟙 _ := by
  refine map_biproduct_hom_ext' fun r => map_biproduct_hom_ext fun r' => ?_
  have h₃ : F.map (biproduct.ι A r) ≫ F.map (biproduct.matrix a) ≫ F.map (biproduct.matrix b) ≫
      F.map (biproduct.π A r') = ∑ s, F.map (a r s) ≫ F.map (b s r') := by
    simp only [← F.map_comp, ← F.map_sum]
    congr 1
    simp [biproduct.lift_desc]
  have h₄ : F.map (biproduct.ι A r) ≫ F.map (biproduct.π A r') =
      ∑ s, (F.map (biproduct.ι A r) ≫ e ≫ F.map (biproduct.π B s)) ≫
        F.map (biproduct.ι B s) ≫ e' ≫ F.map (biproduct.π A r') := by
    have := congrArg (fun f => (F.map (biproduct.ι A r) ≫ e) ≫ F.map f ≫
      e' ≫ F.map (biproduct.π A r')) (biproduct.total (f := B))
    simp only [F.map_sum, F.map_comp, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc,
      F.map_id, Category.id_comp, reassoc_of% he] at this ⊢
    exact this.symm
  rw [Category.assoc, Category.assoc, h₃, Category.comp_id]
  obtain hn | hn := eq_or_ne (n r) (n r')
  · refine (Finset.sum_congr rfl fun s _ => ?_).trans h₄.symm
    rw [ha, hb, ← hn]
    split_ifs with hs
    · rfl
    · obtain hs | hs := lt_or_gt_of_ne hs
      · rw [h₂ s r' (F.map (biproduct.ι B s) ≫ e' ≫ F.map (biproduct.π A r')) (hn ▸ hs)]
        simp
      · rw [h₁ r s (F.map (biproduct.ι A r) ≫ e ≫ F.map (biproduct.π B s)) hs]
        simp
  · rw [← F.map_comp, biproduct.ι_π_ne _ (ne_of_apply_ne n hn), F.map_zero]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [ha, hb]
    split_ifs with h₁ h₂
    · exact absurd (h₁.trans h₂.symm) hn
    all_goals simp

/-- Let the objects `A r` and `B s` have degrees such that no nonzero morphism between `F (A r)` and
`F (B s)` lowers the degree. If `F` is full on the morphisms of degree zero and if the endomorphisms
of the direct sums that become zero are nilpotent, then the direct sums are isomorphic if their
images are. -/
theorem nonempty_iso_biproduct_of_isNilpotent (n : Fin m → ℤ) (n' : Fin m' → ℤ)
    (e : F.obj (⨁ A) ≅ F.obj (⨁ B))
    (h₁ : ∀ r s (f : F.obj (A r) ⟶ F.obj (B s)), n' s < n r → f = 0)
    (h₂ : ∀ s r (f : F.obj (B s) ⟶ F.obj (A r)), n r < n' s → f = 0)
    (h₃ : ∀ r s, n r = n' s → Function.Surjective (F.map : (A r ⟶ B s) → _))
    (h₄ : ∀ s r, n r = n' s → Function.Surjective (F.map : (B s ⟶ A r) → _))
    (h₅ : ∀ g : End (⨁ A), F.map g = 0 → IsNilpotent g)
    (h₆ : ∀ g : End (⨁ B), F.map g = 0 → IsNilpotent g) : Nonempty (⨁ A ≅ ⨁ B) := by
  have h₃ (r s) : ∃ a : A r ⟶ B s, F.map a =
      if n r = n' s then F.map (biproduct.ι A r) ≫ e.hom ≫ F.map (biproduct.π B s) else 0 := by
    split_ifs with h
    exacts [h₃ r s h _, ⟨0, F.map_zero _ _⟩]
  have h₄ (s r) : ∃ b : B s ⟶ A r, F.map b =
      if n r = n' s then F.map (biproduct.ι B s) ≫ e.inv ≫ F.map (biproduct.π A r) else 0 := by
    split_ifs with h
    exacts [h₄ s r h _, ⟨0, F.map_zero _ _⟩]
  choose a ha using h₃
  choose b hb using h₄
  exact nonempty_iso_of_isNilpotent h₅ h₆ (comp_eq_id_of_graded n n' e.hom_inv_id h₁ h₂ ha hb)
    (comp_eq_id_of_graded n' n e.inv_hom_id h₂ h₁ (by simpa only [eq_comm] using hb)
      (by simpa only [eq_comm] using ha))

end Graded

omit [IsIdempotentComplete C] [HasFiniteBiproducts D] in
/-- Let the nonzero endomorphisms of the summands of a direct sum be isomorphisms, and let the
additive functor `G` be injective on the endomorphisms of a retract `R` of the direct sum. If the
nonzero endomorphisms of `G R` are isomorphisms, then `R` is one of the summands. -/
theorem exists_iso_of_retract_biproduct_of_injective (G : C ⥤ D) [G.Additive] {R : C} {n : ℕ}
    {S : Fin n → C} (r : Retract R (⨁ S)) (hS : ∀ c, ∀ g : S c ⟶ S c, g = 0 ∨ IsIso g)
    (hR : ∀ g : G.obj R ⟶ G.obj R, g = 0 ∨ IsIso g) (h₀ : ¬ IsZero (G.obj R))
    (hG : Function.Injective (G.map : (R ⟶ R) → _)) : ∃ c, Nonempty (R ≅ S c) := by
  obtain ⟨c, hc⟩ : ∃ c, G.map ((r.i ≫ biproduct.π S c) ≫ biproduct.ι S c ≫ r.r) ≠ 0 := by
    by_contra! h
    refine h₀ ((IsZero.iff_id_eq_zero _).2 ?_)
    rw [← G.map_id, ← r.retract, ← Category.id_comp r.r, ← biproduct.total, Preadditive.sum_comp,
      Preadditive.comp_sum, G.map_sum]
    exact Finset.sum_eq_zero fun c _ => by simpa using h c
  set u := r.i ≫ biproduct.π S c
  set v := biproduct.ι S c ≫ r.r
  have h₁ : IsIso (G.map (u ≫ v)) := (hR _).resolve_left hc
  have h₂ : IsIso (v ≫ u) := (hS c _).resolve_left fun h => hc <| by
    rw [← cancel_epi (G.map (u ≫ v)), ← G.map_comp, Category.assoc, reassoc_of% h]
    simp
  have h₃ : u ≫ inv (v ≫ u) ≫ v ≫ u ≫ v = u ≫ v := by
    rw [← Category.assoc v u v, IsIso.inv_hom_id_assoc]
  have h₄ : IsIso (G.map (u ≫ inv (v ≫ u) ≫ v)) := (hR _).resolve_left fun h => hc <| by
    rw [← h₃]
    simpa using congrArg (· ≫ G.map (u ≫ v)) h
  have h₅ : u ≫ inv (v ≫ u) ≫ v = 𝟙 R := by
    refine hG ((cancel_epi (G.map (u ≫ inv (v ≫ u) ≫ v))).1 ?_)
    have h₆ : inv (v ≫ u) ≫ v ≫ u ≫ inv (v ≫ u) ≫ v = inv (v ≫ u) ≫ v := by
      rw [← Category.assoc v u, IsIso.inv_hom_id_assoc]
    rw [← G.map_comp, ← G.map_comp, Category.comp_id]
    simp [h₆]
  exact ⟨c, ⟨⟨u, inv (v ≫ u) ≫ v, h₅, by simp⟩⟩⟩

end ComparisonTheorems.GeometricCanonicalBasis
