/-
Closed surfaces on which a class modulo two does not vanish.
-/
import Canon.Lemmas.InstantonFloer.Admissible.GluedTriangles
import Canon.Lemmas.InstantonFloer.Admissible.ModTwoCycle
import Canon.Lemmas.Port.Manifold.Surface.Smoothable
import Canon.Lemmas.SingularCohomology.Simplex

/-!
# Surfaces detect classes modulo two

A class of degree two with coefficients in `ℤ/2` that is not zero pulls back to a class that is not
zero on some closed connected surface: the triangles of a cycle modulo two, glued along their sides.

## Main result

* `RefinedNotions.exists_surface_map_ne_zero`
-/

open AlgebraicTopology CategoryTheory Simplicial Set SingularSimplex
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions

/-- Values modulo two that agree in pairs have the sum zero. -/
theorem sum_eq_zero_of_pairing {T : Type*} {p : T → T} (hp : ∀ x, p (p x) = x)
    (hne : ∀ x, p x ≠ x) {g : T → ZMod 2} (hg : ∀ x, g (p x) = g x) {t : Finset T}
    (ht : ∀ x ∈ t, p x ∈ t) : ∑ x ∈ t, g x = 0 :=
  Finset.sum_involution (fun x _ => p x) (fun x _ => by rw [hg]; exact CharTwo.add_self_eq_zero _)
    (fun x _ _ => hne x) ht fun x _ => hp x

theorem toMap_δ {X : Type*} [TopologicalSpace X] {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) (a : Fin (n + 2))
    (u : stdSimplex ℝ (Fin (n + 1))) :
    toMap ((TopCat.toSSet.obj (TopCat.of X)).δ a σ) u = toMap σ (stdSimplex.map a.succAbove u) :=
  rfl

/-- **A class of degree two modulo two that is not zero** does not vanish on some closed connected
surface. -/
theorem exists_surface_map_ne_zero {X : Type} [TopologicalSpace X]
    {d : singularCohomologyB (ZMod 2) X (ZMod 2) 2} (hd : d ≠ 0) :
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) F)
      (_ : IsManifold (𝓡 2) ∞ F) (_ : CompactSpace F) (_ : T2Space F) (_ : ConnectedSpace F)
      (f : C(F, X)), singularCohomologyB.map (ZMod 2) (ZMod 2) 2 f d ≠ 0 := by
  classical
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ d
  have hφ : ∀ ψ, singularCoboundary (ZMod 2) X (ZMod 2) 1 ψ ≠ φ.1 := fun ψ hψ =>
    hd ((Submodule.Quotient.mk_eq_zero _).2 ⟨ψ, hψ⟩)
  -- a cycle with the least number of triangles
  obtain ⟨s, ⟨hs, hsφ⟩, hmin⟩ : ∃ s : Finset ((TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌),
      (IsModTwoCycle s ∧ ∑ σ ∈ s, φ.1 σ ≠ 0) ∧
        ∀ t, IsModTwoCycle t ∧ ∑ σ ∈ t, φ.1 σ ≠ 0 → s.card ≤ t.card := by
    let S : Set (Finset ((TopCat.toSSet.obj (TopCat.of X)) _⦋2⦌)) :=
      {t | IsModTwoCycle t ∧ ∑ σ ∈ t, φ.1 σ ≠ 0}
    have hS : S.Nonempty := exists_isModTwoCycle hφ
    exact ⟨_, Function.argminOn_mem Finset.card S hS, fun t ht =>
      Function.argminOn_le Finset.card S ht⟩
  obtain ⟨p, hp, hne, hpδ⟩ := hs.exists_pairing
  have hcyc (t : Finset s) (ht : ∀ x : Σ _ : s, Fin 3, x.1 ∈ t → (p x).1 ∈ t)
      (g : (Σ _ : s, Fin 3) → ZMod 2) (hg : ∀ x, g (p x) = g x) :
      ∑ i ∈ t, ∑ a, g ⟨i, a⟩ = 0 :=
    (Finset.sum_sigma t (fun _ => Finset.univ) g).symm.trans
      (sum_eq_zero_of_pairing hp hne hg fun x hx => Finset.mem_sigma.2
        ⟨ht x (Finset.mem_sigma.1 hx).1, Finset.mem_univ _⟩)
  -- it does not contain a smaller one
  have hfull (t : Finset s) (ht : ∀ x : Σ _ : s, Fin 3, x.1 ∈ t → (p x).1 ∈ t)
      (h : ∑ i ∈ t, φ.1 i ≠ 0) : t = Finset.univ := by
    refine Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) ?_)
    rw [Fintype.card_coe]
    refine (hmin (t.map (Function.Embedding.subtype _)) ⟨fun ψ => ?_, ?_⟩).trans_eq
      (Finset.card_map _)
    · rw [Finset.sum_map]
      simp only [singularCoboundary_zmod_two]
      exact hcyc t ht (fun x => ψ ((TopCat.toSSet.obj (TopCat.of X)).δ x.2 x.1.1)) fun x => by
        rw [hpδ]
    · rwa [Finset.sum_map]
  let P := GluedTriangles.presentation hp hne
  have := P.compactSpace
  have := P.t2Space
  obtain ⟨cs, hcs⟩ := Port.exists_chartedSpace_isManifold_of_surface (X := GluedTriangles p)
    (eq_univ_of_forall fun x => P.exists_planeChart x)
  let f : C(GluedTriangles p, X) := GluedTriangles.lift (fun i => toMap i.1) fun x u => by
    rw [← toMap_δ, ← toMap_δ, hpδ]
  refine ⟨GluedTriangles p, inferInstance, cs, hcs, inferInstance, inferInstance, ?_, f,
    fun h => ?_⟩
  · obtain ⟨c⟩ : Nonempty (stdSimplex ℝ (Fin 3)) := inferInstance
    obtain ⟨i, hi⟩ : s.Nonempty := Finset.nonempty_of_sum_ne_zero hsφ
    have : Nonempty (GluedTriangles p) := ⟨GluedTriangles.triangle p ⟨i, hi⟩ c⟩
    have : PreconnectedSpace (GluedTriangles p) := by
      refine preconnectedSpace_iff_clopen.2 fun A hA => ?_
      have hc (i : s) (x y : stdSimplex ℝ (Fin 3)) (hx : GluedTriangles.triangle p i x ∈ A) :
          GluedTriangles.triangle p i y ∈ A := by
        have h1 := (isClopen_iff.1
          (hA.preimage (GluedTriangles.triangle p i).continuous)).resolve_left
            (nonempty_iff_ne_empty.1 ⟨x, hx⟩)
        exact h1.superset (mem_univ y)
      let t : Finset s := {i | GluedTriangles.triangle p i c ∈ A}
      have hmt (i : s) : i ∈ t ↔ GluedTriangles.triangle p i c ∈ A := by simp [t]
      have ht (x : Σ _ : s, Fin 3) (hx : x.1 ∈ t) : (p x).1 ∈ t := by
        obtain ⟨u⟩ : Nonempty (stdSimplex ℝ (Fin 2)) := inferInstance
        refine (hmt _).2 (hc _ (stdSimplex.map (p x).2.succAbove u) _ ?_)
        rw [← GluedTriangles.triangle_face]
        exact hc _ c _ ((hmt _).1 hx)
      by_cases h : ∑ i ∈ t, φ.1 i = 0
      · left
        have h1 : tᶜ = Finset.univ := hfull _ (fun x hx => Finset.mem_compl.2 fun h2 =>
          Finset.mem_compl.1 hx (hp x ▸ ht _ h2)) fun h2 => hsφ (by
            rw [← Finset.sum_coe_sort, ← Finset.sum_add_sum_compl t, h, h2, add_zero])
        refine eq_empty_of_forall_notMem fun y hy => ?_
        obtain ⟨i, x, rfl⟩ := GluedTriangles.exists_triangle_eq y
        exact Finset.mem_compl.1 (h1 ▸ Finset.mem_univ i) ((hmt i).2 (hc i x c hy))
      · right
        refine eq_univ_of_forall fun y => ?_
        obtain ⟨i, x, rfl⟩ := GluedTriangles.exists_triangle_eq y
        exact hc i c x ((hmt i).1 (hfull t ht h ▸ Finset.mem_univ i))
    exact ⟨inferInstance⟩
  · obtain ⟨ψ, hψ⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
    refine hsφ ?_
    rw [← Finset.sum_coe_sort]
    have h1 (i : s) : φ.1 i = singularCoboundary (ZMod 2) (GluedTriangles p) (ZMod 2) 1 ψ
        (ofMap (GluedTriangles.triangle p i)) := by
      refine Eq.trans ?_ (congrFun hψ _).symm
      refine congrArg φ.1 (ext_toMap (X := X) fun x => ?_)
      show toMap i.1 x = f (GluedTriangles.triangle p i x)
      exact (GluedTriangles.lift_triangle (p := p) (fun i : s => toMap i.1) _ i x).symm
    simp only [h1, singularCoboundary_zmod_two]
    refine hcyc Finset.univ (fun _ _ => Finset.mem_univ _) (fun x => ψ
      ((TopCat.toSSet.obj (TopCat.of (GluedTriangles p))).δ x.2
        (ofMap (GluedTriangles.triangle p x.1)))) fun x => congrArg ψ ?_
    exact ext_toMap (X := GluedTriangles p) fun u => (GluedTriangles.triangle_face x u).symm

end RefinedNotions
