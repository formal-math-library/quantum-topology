/-
Chain complexes of vector spaces up to homotopy.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Chain complexes of vector spaces up to homotopy

In a complex of vector spaces every differential `d` has a partial inverse `s` with `d s d = d`.
Then `1 - ds - sd` is homotopic to the identity, kills boundaries and lands in cycles.  So a chain
map is null-homotopic if it is zero on homology, and a quasi-isomorphism is a homotopy
equivalence.

* `HomologicalComplex.nonempty_homotopy_zero`: zero on homology gives null-homotopic.
* `HomologicalComplex.nonempty_homotopyEquiv_of_quasiIso`: quasi-isomorphic gives homotopy
  equivalent.
-/

open CategoryTheory CategoryTheory.Limits

universe w v

noncomputable section

namespace HomologicalComplex

variable {k : Type w} [Field k] {ι : Type*} {c : ComplexShape ι}
  {C D : HomologicalComplex (ModuleCat.{v} k) c}

/-- Every linear map of vector spaces has a partial inverse `s`, with `d s d = d`. -/
theorem exists_partialInverse {X Y : ModuleCat.{v} k} (d : X ⟶ Y) :
    ∃ s : Y ⟶ X, d ≫ s ≫ d = d := by
  obtain ⟨r, hr⟩ := d.hom.rangeRestrict.exists_rightInverse_of_surjective
    d.hom.range_rangeRestrict
  obtain ⟨r', hr'⟩ := r.exists_extend
  refine ⟨ModuleCat.ofHom r', ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
  have h := LinearMap.congr_fun hr' (d.hom.rangeRestrict x)
  have h₂ := congrArg Subtype.val (LinearMap.congr_fun hr (d.hom.rangeRestrict x))
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h₂
  show d.hom (r' (d.hom x)) = d.hom x
  rw [show d.hom x = ((d.hom.rangeRestrict x : LinearMap.range d.hom) : Y) from rfl, h]
  exact h₂

/-- There is an endomorphism homotopic to the identity that kills boundaries and lands in cycles,
and partial inverses of the differentials. -/
theorem exists_homotopy_id (C : HomologicalComplex (ModuleCat.{v} k) c) :
    ∃ (s : ∀ i j, C.X i ⟶ C.X j) (p : C ⟶ C), Nonempty (Homotopy p (𝟙 C)) ∧
      (∀ i j, c.Rel j i → C.d j i ≫ s i j ≫ C.d j i = C.d j i) ∧
      (∀ i j, p.f i ≫ C.d i j = 0) ∧ ∀ i j, C.d i j ≫ p.f j = 0 := by
  classical
  choose t ht using fun i j => exists_partialInverse (C.d j i)
  let s : ∀ i j, C.X i ⟶ C.X j := fun i j => if c.Rel j i then t i j else 0
  have hs0 : ∀ i j, ¬c.Rel j i → s i j = 0 := fun i j h => if_neg h
  have hs : ∀ i j, c.Rel j i → C.d j i ≫ s i j ≫ C.d j i = C.d j i := fun i j h => by
    simp only [s, if_pos h]
    exact ht i j
  let p : C ⟶ C := 𝟙 C - Homotopy.nullHomotopicMap s
  have hd : ∀ i j, p.f i ≫ C.d i j = 0 := fun i j => by
    by_cases hij : c.Rel i j
    · have hn : dNext i s ≫ C.d i j = C.d i j := by
        rw [dNext_eq s hij, Category.assoc]
        exact hs j i hij
      have hp : prevD i s ≫ C.d i j = 0 := by
        show (s i (c.prev i) ≫ C.d (c.prev i) i) ≫ C.d i j = 0
        simp
      simp only [p, HomologicalComplex.sub_f_apply, HomologicalComplex.id_f,
        Homotopy.nullHomotopicMap, Preadditive.sub_comp, Preadditive.add_comp, hn, hp,
        Category.id_comp, add_zero, sub_self]
    · simp [C.shape i j hij]
  have h0 : Homotopy (Homotopy.nullHomotopicMap s) 0 := Homotopy.nullHomotopy s hs0
  exact ⟨s, p, ⟨(Homotopy.ofEq (add_zero p).symm).trans
    (((Homotopy.refl p).add h0.symm).trans (Homotopy.ofEq (sub_add_cancel _ _)))⟩, hs, hd,
    fun i j => (p.comm i j).symm.trans (hd i j)⟩

/-- A chain map of complexes of vector spaces that is zero on homology is null-homotopic. -/
theorem nonempty_homotopy_zero (f : C ⟶ D) (hf : ∀ i, homologyMap f i = 0) :
    Nonempty (Homotopy f 0) := by
  obtain ⟨-, p, ⟨hp⟩, -, hpd, hdp⟩ := exists_homotopy_id C
  obtain ⟨s, -, -, hs, -, -⟩ := exists_homotopy_id D
  classical
  let τ : ∀ i j, C.X i ⟶ D.X j := fun i j => if c.Rel j i then (p ≫ f).f i ≫ s i j else 0
  have key : p ≫ f = Homotopy.nullHomotopicMap τ := by
    ext1 i
    have hn : dNext i τ = 0 := by
      by_cases h : c.Rel i (c.next i)
      · show C.d i (c.next i) ≫ τ (c.next i) i = 0
        simp only [τ, if_pos h, HomologicalComplex.comp_f, Category.assoc]
        rw [reassoc_of% hdp i (c.next i)]
        simp
      · show C.d i (c.next i) ≫ τ (c.next i) i = 0
        rw [C.shape _ _ h, zero_comp]
    -- the value is a cycle whose class vanishes, hence a boundary
    have hz : C.liftCycles (p.f i) (c.next i) rfl (hpd i _) ≫ cyclesMap f i ≫ D.homologyπ i = 0 := by
      rw [← homologyπ_naturality, hf i, comp_zero, comp_zero]
    have hlift : C.liftCycles (p.f i) (c.next i) rfl (hpd i _) ≫ cyclesMap f i ≫ D.iCycles i =
        (p ≫ f).f i := by
      rw [cyclesMap_i, liftCycles_i_assoc, comp_f]
    have hΔ : D.toCycles (c.prev i) i ≫
        (D.iCycles i ≫ s i (c.prev i) ≫ D.d (c.prev i) i - D.iCycles i) = 0 := by
      rw [Preadditive.comp_sub, toCycles_i, ← Category.assoc, toCycles_i]
      by_cases h : c.Rel (c.prev i) i
      · simp only [hs i (c.prev i) h, sub_self]
      · simp [D.shape _ _ h]
    have hsol : (p ≫ f).f i = (p ≫ f).f i ≫ s i (c.prev i) ≫ D.d (c.prev i) i := by
      obtain ⟨u, hu⟩ := CokernelCofork.IsColimit.desc' (D.homologyIsCokernel (c.prev i) i rfl) _ hΔ
      replace hu : D.homologyπ i ≫ u = D.iCycles i ≫ s i (c.prev i) ≫ D.d (c.prev i) i - D.iCycles i := hu
      have := congrArg (fun φ => C.liftCycles (p.f i) (c.next i) rfl (hpd i _) ≫
        cyclesMap f i ≫ φ) hu
      simp only [reassoc_of% hz, zero_comp, Preadditive.comp_sub, reassoc_of% hlift, hlift] at this
      exact (sub_eq_zero.1 this.symm).symm
    have hprev : prevD i τ = (p ≫ f).f i := by
      show τ i (c.prev i) ≫ D.d (c.prev i) i = _
      by_cases h : c.Rel (c.prev i) i
      · simp only [τ, if_pos h, Category.assoc]
        exact hsol.symm
      · rw [hsol, D.shape _ _ h]
        simp
    show (p ≫ f).f i = dNext i τ + prevD i τ
    rw [hn, hprev, zero_add]
  exact ⟨((Homotopy.ofEq (Category.id_comp f).symm).trans ((hp.compRight f).symm.trans
    (Homotopy.ofEq key))).trans (Homotopy.nullHomotopy τ fun i j h => if_neg h)⟩

/-- A quasi-isomorphism of complexes of vector spaces is a homotopy equivalence. -/
theorem nonempty_homotopyEquiv_of_quasiIso (f : C ⟶ D) [QuasiIso f] :
    ∃ e : HomotopyEquiv C D, e.hom = f := by
  obtain ⟨-, p, ⟨hp⟩, -, hpd, hdp⟩ := exists_homotopy_id C
  obtain ⟨-, q, ⟨hq⟩, -, hqd, hdq⟩ := exists_homotopy_id D
  have hu : ∀ i, ∃ w : C.homology i ⟶ C.cycles i, C.homologyπ i ≫ w = cyclesMap p i := fun i => by
    obtain ⟨w, hw⟩ := CokernelCofork.IsColimit.desc' (C.homologyIsCokernel (c.prev i) i rfl)
      (cyclesMap p i) (by
        rw [← cancel_mono (C.iCycles i), Category.assoc, cyclesMap_i, toCycles_i_assoc, hdp,
          zero_comp])
    exact ⟨w, hw⟩
  choose w hw using hu
  have hwπ : ∀ i, w i ≫ C.homologyπ i = 𝟙 _ := fun i => by
    rw [← cancel_epi (C.homologyπ i), ← Category.assoc, hw i, ← homologyπ_naturality,
      hp.homologyMap_eq i, homologyMap_id]
  let g : D ⟶ C :=
    { f := fun i => D.liftCycles (q.f i) (c.next i) rfl (hqd i _) ≫ D.homologyπ i ≫
        inv (homologyMap f i) ≫ w i ≫ C.iCycles i
      comm' := fun i j _ => by
        have hz : D.d i j ≫ D.liftCycles (q.f j) (c.next j) rfl (hqd j _) = 0 := by
          rw [← cancel_mono (D.iCycles j), Category.assoc, liftCycles_i, hdq, zero_comp]
        simp [reassoc_of% hz] }
  have hg : ∀ i, homologyMap g i = inv (homologyMap f i) := fun i => by
    have hc : cyclesMap g i = D.homologyπ i ≫ inv (homologyMap f i) ≫ w i := by
      have hl : D.iCycles i ≫ D.liftCycles (q.f i) (c.next i) rfl (hqd i _) = cyclesMap q i := by
        rw [← cancel_mono (D.iCycles i), Category.assoc, liftCycles_i, cyclesMap_i]
      rw [← cancel_mono (C.iCycles i), cyclesMap_i]
      simp only [g, reassoc_of% hl, Category.assoc]
      rw [← homologyπ_naturality_assoc, hq.homologyMap_eq i, homologyMap_id, Category.id_comp]
    rw [← cancel_epi (D.homologyπ i), homologyπ_naturality, hc]
    simp [hwπ]
  obtain ⟨h₁⟩ := nonempty_homotopy_zero (f ≫ g - 𝟙 C) fun i => by
    simp [homologyMap_sub, homologyMap_comp, hg]
  obtain ⟨h₂⟩ := nonempty_homotopy_zero (g ≫ f - 𝟙 D) fun i => by
    simp [homologyMap_sub, homologyMap_comp, hg]
  exact ⟨⟨f, g, Homotopy.equivSubZero.symm h₁, Homotopy.equivSubZero.symm h₂⟩, rfl⟩

end HomologicalComplex

end
