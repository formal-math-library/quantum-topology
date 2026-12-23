/-
Schemes glued along open parts.
-/
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Schemes glued along open parts

Schemes with open parts and maps between them that compose are glued to one scheme.

## Main results

* `AlgebraicGeometry.Scheme.exists_glued`: the scheme with its charts and universal property.
-/

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme

/-- The inclusion of the whole scheme is an isomorphism. -/
theorem isIso_ι_of_eq_top {X : Scheme.{u}} {U : X.Opens} (h : U = ⊤) : IsIso U.ι := by
  subst h
  exact inferInstanceAs (IsIso X.topIso.hom)

/-- Maps from the pieces that agree on the overlaps come from a map from the glued scheme. -/
theorem GlueData.exists_desc (D : GlueData.{u}) {Z : Scheme.{u}} (n : ∀ i, D.U i ⟶ Z)
    (hn : ∀ i j, D.f i j ≫ n i = D.t i j ≫ D.f j i ≫ n j) :
    ∃ g : D.glued ⟶ Z, ∀ i, D.ι i ≫ g = n i :=
  ⟨Multicoequalizer.desc D.diagram Z n fun p => (hn p.1 p.2).trans (Category.assoc _ _ _).symm,
    fun i => Multicoequalizer.π_desc D.diagram Z n _ i⟩

/-- **Schemes glued along open parts.** -/
theorem exists_glued {ι : Type u} {X : ι → Scheme.{u}} {U : ∀ i, ι → (X i).Opens}
    {m : ∀ i j, (U i j).toScheme ⟶ X j} (hU : ∀ i, U i i = ⊤) (hm : ∀ i, m i i = (U i i).ι)
    (h : ∀ i j k (x : U i j), x.1 ∈ U i k → m i j x ∈ U j k)
    (h' : ∀ i j k {P : Scheme.{u}} (a : P ⟶ (U i j).toScheme) (b : P ⟶ (U i k).toScheme)
      (c : P ⟶ (U j k).toScheme), a ≫ (U i j).ι = b ≫ (U i k).ι →
        a ≫ m i j = c ≫ (U j k).ι → c ≫ m j k = b ≫ m i k) :
    ∃ (G : Scheme.{u}) (c : ∀ i, X i ⟶ G), (∀ i, IsOpenImmersion (c i)) ∧
      (∀ x, ∃ i, x ∈ Set.range (c i)) ∧ (∀ i j, (U i j).ι ≫ c i = m i j ≫ c j) ∧
        (∀ i j (x : X i), c i x ∈ Set.range (c j) ↔ x ∈ U i j) ∧
          ∀ {Z : Scheme.{u}} (n : ∀ i, X i ⟶ Z), (∀ i j, (U i j).ι ≫ n i = m i j ≫ n j) →
            ∃ g : G ⟶ Z, ∀ i, c i ≫ g = n i := by
  have hr (i j) : Set.range (m i j) ⊆ Set.range (U j i).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact h i j i x (hU i ▸ trivial)
  let t (i j) : (U i j).toScheme ⟶ (U j i).toScheme :=
    IsOpenImmersion.lift (U j i).ι (m i j) (hr i j)
  have ht (i j) : t i j ≫ (U j i).ι = m i j := IsOpenImmersion.lift_fac _ _ _
  have hr' (i j k) : Set.range (pullback.fst (U i j).ι (U i k).ι ≫ m i j) ⊆
      Set.range (U j k).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    refine h i j k _ ?_
    have e : (pullback.fst (U i j).ι (U i k).ι x).1 = (pullback.snd (U i j).ι (U i k).ι x).1 :=
      congrArg (fun f : pullback (U i j).ι (U i k).ι ⟶ X i => f x) pullback.condition
    exact (congrArg (· ∈ U i k) e).mpr (pullback.snd (U i j).ι (U i k).ι x).2
  let s (i j k) : pullback (U i j).ι (U i k).ι ⟶ (U j k).toScheme :=
    IsOpenImmersion.lift (U j k).ι _ (hr' i j k)
  have hs (i j k) : s i j k ≫ (U j k).ι = pullback.fst _ _ ≫ m i j := IsOpenImmersion.lift_fac _ _ _
  have hs' (i j k) : s i j k ≫ m j k = pullback.snd _ _ ≫ m i k :=
    h' i j k _ _ _ pullback.condition (hs i j k).symm
  have hi (i) : IsIso (U i i).ι := isIso_ι_of_eq_top (hU i)
  have ht' (i j) : t i j ≫ m j i = (U i j).ι := by
    rw [h' i j i (𝟙 _) ((U i j).ι ≫ inv (U i i).ι) (t i j) (by simp) (by rw [ht, Category.id_comp]),
      hm]
    simp
  let D : GlueData.{u} :=
    { J := ι
      U := X
      V := fun p => (U p.1 p.2).toScheme
      f := fun i j => (U i j).ι
      t := t
      t_id := fun i => by
        rw [← cancel_mono (U i i).ι, ht, hm]
        exact (Category.id_comp _).symm
      t' := fun i j k => pullback.lift (s i j k) (pullback.fst _ _ ≫ t i j) (by
        rw [hs, Category.assoc, ht])
      t_fac := fun i j k => pullback.lift_snd _ _ _
      cocycle := fun i j k => by
        rw [← cancel_mono (pullback.fst (U i j).ι (U i k).ι ≫ (U i j).ι)]
        simp only [Category.assoc, Category.id_comp, pullback.lift_fst_assoc, hs, hs',
          pullback.lift_snd_assoc, ht']
      f_open := fun i j => inferInstance }
  refine ⟨D.glued, D.ι, D.ι_isOpenImmersion, fun x => ?_, fun i j => ?_, fun i j x => ?_,
    fun {Z} n hn => D.exists_desc n fun i j => ?_⟩
  · obtain ⟨i, y, hy⟩ := D.ι_jointly_surjective x
    exact ⟨i, y, hy⟩
  · refine (D.glue_condition i j).symm.trans ?_
    rw [← ht, Category.assoc]
  · constructor
    · rintro ⟨y, hy⟩
      obtain ⟨z, hz, -⟩ := (D.ι_eq_iff i j x y).1 hy.symm
      exact (congrArg (· ∈ U i j) hz).mp z.2
    · intro hx
      exact ⟨_, ((D.ι_eq_iff i j x (m i j ⟨x, hx⟩)).2 ⟨⟨x, hx⟩, rfl, by rw [← ht]⟩).symm⟩
  · refine (hn i j).trans ?_
    rw [← ht, Category.assoc]

end AlgebraicGeometry.Scheme

end
