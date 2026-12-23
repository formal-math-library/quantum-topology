import Canon.InfinityCat.Simplices
import Canon.Lemmas.InfinityCat.NerveFibration
import Canon.Lemmas.SSet.NerveCocartesianEdge

/-!
# Maps into nerves that agree over a horn

For a functor `P : E ⥤ B`, two maps from `K ⊗ Δ[n + 2]` to the nerve of `E` that lie over the
same map and agree on `K ⊗ Λ[n + 2, 0]` are equal as soon as the morphisms over the first edge
at the objects of `K` cancel on the left among morphisms with equal images
(`FoundationalLemmas.OverAlgebra.hom_ext_horn`).
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

attribute [local instance] uliftCategory

namespace FoundationalLemmas.OverAlgebra

open SSet

variable {E B : Type} [Category.{0} E] [Category.{0} B]

/-- The map of nerves of a functor, in any universe, is an inner fibration. -/
theorem innerFibration_uliftFunctor_nerveMap (P : E ⥤ B) :
    InnerFibration (SSet.uliftFunctor.{u}.map (nerveMap P)) := by
  let P' : ULift.{u} E ⥤ ULift.{u} B := ULift.downFunctor ⋙ P ⋙ ULift.upFunctor
  have hP : InnerFibration (nerveMap P') := InfinityCat.innerFibration_nerveMap P'
  exact ⟨(MorphismProperty.arrow_mk_iso_iff innerFibrations (Arrow.isoMk
    ⟨nerveULiftInv E, nerveULiftHom E, nerveULiftInv_hom E, rfl⟩
    ⟨nerveULiftInv B, nerveULiftHom B, nerveULiftInv_hom B, rfl⟩
    (nerveULiftInv_nerveMap P))).2 hP.mem⟩

/-- A nerve in any universe is a quasicategory. -/
instance quasicategory_uliftFunctor_nerve :
    Quasicategory (SSet.uliftFunctor.{u}.obj (nerve E)) where
  hornFilling' n i σ₀ h0 hn := by
    obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling' (σ₀ ≫ nerveULiftInv E) h0 hn
    exact ⟨σ ≫ nerveULiftHom E, by
      rw [← Category.assoc, ← hσ, Category.assoc, nerveULiftInv_hom, Category.comp_id]⟩

/-- Maps into a nerve are determined by their edges. -/
theorem hom_ext_edges {X : SSet.{u}} {F G : X ⟶ SSet.uliftFunctor.{u}.obj (nerve E)}
    (h : ∀ e : X _⦋1⦌, F.app _ e = G.app _ e) : F = G := by
  rw [← Category.comp_id F, ← Category.comp_id G, ← nerveULiftInv_hom E, ← Category.assoc,
    ← Category.assoc]
  refine congrArg (· ≫ nerveULiftHom E)
    (SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun s => ?_)
  induction k using Opposite.rec with | op k => ?_
  induction k using SimplexCategory.rec with | _ k => ?_
  rcases k with _ | k
  · have h0 : X.δ 1 (X.σ 0 s) = s := SSet.δ_comp_σ_succ_apply (i := 0) s
    rw [← h0, SSet.δ_naturality_apply, SSet.δ_naturality_apply]
    exact congrArg _ (congrArg ((nerveULiftInv E).app _) (h _))
  · refine (StrictSegal.ofIsStrictSegal _).spineInjective ?_
    change (nerve (ULift.{u} E)).spine _ _ = (nerve (ULift.{u} E)).spine _ _
    rw [← InfinityCat.spine_map_app, ← InfinityCat.spine_map_app]
    exact Path.ext' fun i => congrArg ((nerveULiftInv E).app _) (h _)

/-- The morphism of an edge of a nerve cancels on the left among morphisms with equal images. -/
def CancelsOver (P : E ⥤ B) (e : (SSet.uliftFunctor.{u}.obj (nerve E)) _⦋1⦌) : Prop :=
  ∀ ⦃z : E⦄ (g g' : e.down.right ⟶ z), P.map g = P.map g' → e.down.hom ≫ g = e.down.hom ≫ g' →
    g = g'

/-- Triangles with equal first edge, equal long edge and equal images are equal when the first
edge cancels. -/
theorem eq_of_cancelsOver {P : E ⥤ B}
    {s t : (SSet.uliftFunctor.{u}.obj (nerve E)) _⦋2⦌}
    (h2 : (SSet.uliftFunctor.{u}.obj (nerve E)).δ 2 s =
      (SSet.uliftFunctor.{u}.obj (nerve E)).δ 2 t)
    (h1 : (SSet.uliftFunctor.{u}.obj (nerve E)).δ 1 s =
      (SSet.uliftFunctor.{u}.obj (nerve E)).δ 1 t)
    (hP : (SSet.uliftFunctor.{u}.map (nerveMap P)).app _ s =
      (SSet.uliftFunctor.{u}.map (nerveMap P)).app _ t)
    (hc : CancelsOver P ((SSet.uliftFunctor.{u}.obj (nerve E)).δ 2 s)) : s = t := by
  obtain ⟨s⟩ := s
  obtain ⟨t⟩ := t
  obtain ⟨x, y, z, f, g, rfl⟩ := ComposableArrows.mk₂_surjective s
  obtain ⟨x', y', z', f', g', rfl⟩ := ComposableArrows.mk₂_surjective t
  have e2 : ComposableArrows.mk₁ f = ComposableArrows.mk₁ f' := by
    have h := congrArg ULift.down h2
    change (nerve E).δ 2 _ = (nerve E).δ 2 _ at h
    rwa [nerve.δ₂_mk₂_eq, nerve.δ₂_mk₂_eq] at h
  have e1 : ComposableArrows.mk₁ (f ≫ g) = ComposableArrows.mk₁ (f' ≫ g') := by
    have h := congrArg ULift.down h1
    change (nerve E).δ 1 _ = (nerve E).δ 1 _ at h
    rwa [nerve.δ₁_mk₂_eq, nerve.δ₁_mk₂_eq] at h
  have hc' : ∀ F : ComposableArrows E 1, F = ComposableArrows.mk₁ f →
      ∀ ⦃w : E⦄ (a b : F.right ⟶ w), P.map a = P.map b → F.hom ≫ a = F.hom ≫ b → a = b := by
    have hd : ((SSet.uliftFunctor.{u}.obj (nerve E)).δ 2
        (ULift.up (ComposableArrows.mk₂ f g))).down = ComposableArrows.mk₁ f :=
      nerve.δ₂_mk₂_eq f g
    rintro F rfl
    unfold CancelsOver at hc
    rw [hd] at hc
    exact hc
  have e2' : Arrow.mk f = Arrow.mk f' :=
    congrArg (fun F : ComposableArrows E 1 => Arrow.mk F.hom) e2
  have e1' : Arrow.mk (f ≫ g) = Arrow.mk (f' ≫ g') :=
    congrArg (fun F : ComposableArrows E 1 => Arrow.mk F.hom) e1
  obtain ⟨rfl, rfl, hf⟩ := (Arrow.mk_eq_mk_iff _ _).1 e2'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf
  subst hf
  obtain ⟨hx, hz, hg⟩ := (Arrow.mk_eq_mk_iff _ _).1 e1'
  subst hz
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hg
  have hPg : Arrow.mk (P.map g) = Arrow.mk (P.map g') :=
    congrArg (fun F : ComposableArrows B 2 => Arrow.mk (F.map' 1 2)) (congrArg ULift.down hP)
  rw [hc' _ rfl g g' ((Arrow.mk_inj _ _).1 hPg) hg]

/-- An edge of the simplex that misses a vertex other than `0` lies in the horn. -/
theorem mem_horn_of_edge {n : ℕ} (d : (Δ[n + 2] : SSet.{u}) _⦋1⦌)
    (H : ({0, d 0, d 1} : Finset (Fin (n + 3))).card ≤ n + 2) :
    d ∈ (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) := by
  have h := (horn.edge.{u} (n + 2) 0 (d 0) (d 1) (stdSimplex.monotone_apply d (Fin.zero_le _)) H).2
  convert h using 1
  refine stdSimplex.ext _ _ fun t => ?_
  fin_cases t <;> rfl

variable {P : E ⥤ B} {K : SSet.{u}} {n : ℕ}

/-- Maps from a product with a simplex to a nerve over the same map agree when they agree over a
horn and their values over the first edge cancel at every vertex. -/
theorem hom_ext_horn {F G : K ⊗ Δ[n + 2] ⟶ SSet.uliftFunctor.{u}.obj (nerve E)}
    (h : F ≫ SSet.uliftFunctor.{u}.map (nerveMap P) = G ≫ SSet.uliftFunctor.{u}.map (nerveMap P))
    (h' : K ◁ Λ[n + 2, 0].ι ≫ F = K ◁ Λ[n + 2, 0].ι ≫ G)
    (hc : ∀ k : K _⦋0⦌, CancelsOver P
      (F.app _ (K.σ 0 k, Λ[n + 2, 0].ι.app _ (InfinityCat.hornInitialEdge n)))) : F = G := by
  have hmem : ∀ (a : K _⦋1⦌) (b : (Δ[n + 2] : SSet.{u}) _⦋1⦌),
      b ∈ (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) →
        F.app _ (a, b) = G.app _ (a, b) := fun a b hb =>
    congrArg (fun φ : K ⊗ (Λ[n + 2, 0] : SSet.{u}) ⟶ _ => φ.app (op ⦋1⦌) (a, ⟨b, hb⟩)) h'
  refine hom_ext_edges ?_
  rintro ⟨el, ed⟩
  by_cases hH : ({0, ed 0, ed 1} : Finset (Fin (n + 3))).card ≤ n + 2
  · exact hmem el ed (mem_horn_of_edge ed hH)
  obtain ⟨x, rfl⟩ := stdSimplex.objEquiv.symm.surjective ed
  set a' := x.toOrderHom 0 with ha'
  set b' := x.toOrderHom 1 with hb'
  have hab : a' ≤ b' := x.toOrderHom.monotone (Fin.zero_le _)
  have hn : n = 0 := by
    by_contra hn
    refine hH (Finset.card_le_three.trans ?_)
    omega
  subst hn
  have h1 : a' = 1 ∧ b' = 2 := by
    have key : ∀ a b : Fin 3, a ≤ b → ¬ ({0, a, b} : Finset (Fin 3)).card ≤ 2 → a = 1 ∧ b = 2 := by
      decide
    exact key a' b' hab hH
  let tri : ⦋2⦌ ⟶ ⦋2⦌ :=
    SimplexCategory.Hom.mk ⟨![0, a', b'], Fin.monotone_iff_le_succ.2 fun t => by
    fin_cases t
    · exact Fin.zero_le _
    · exact hab⟩
  let s : (K ⊗ Δ[2] : SSet.{u}) _⦋2⦌ := (K.σ 0 el, stdSimplex.objEquiv.symm tri)
  have hδ : (K ⊗ Δ[2] : SSet.{u}).δ 0 s = (el, stdSimplex.objEquiv.symm x) := by
    refine Prod.ext (SSet.δ_comp_σ_self_apply (i := 0) el) (stdSimplex.ext _ _ fun t => ?_)
    fin_cases t <;> rfl
  have hs1 : ((K ⊗ Δ[2] : SSet.{u}).δ 1 s).2 ∈
      (Λ[2, 0] : (Δ[2] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) := by
    refine mem_horn_of_edge _ ?_
    change ({0, 0, b'} : Finset (Fin 3)).card ≤ 2
    rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
    exact Finset.card_le_two
  have hs2 : (K ⊗ Δ[2] : SSet.{u}).δ 2 s =
      (K.σ 0 (K.δ 1 el), Λ[2, 0].ι.app _ (InfinityCat.hornInitialEdge 0)) := by
    refine Prod.ext (SSet.δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1))
      (by decide) el) (stdSimplex.ext _ _ fun t => ?_)
    fin_cases t
    · rfl
    · exact h1.1
  have key : F.app _ s = G.app _ s := by
    refine eq_of_cancelsOver (P := P) ?_ ?_ ?_ ?_
    · rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, hs2]
      exact hmem _ _ (InfinityCat.hornInitialEdge 0).2
    · rw [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply]
      exact hmem _ _ hs1
    · exact congrArg (fun φ => φ.app (op ⦋2⦌) s) h
    · rw [← SSet.δ_naturality_apply, hs2]
      exact hc _
  rw [← hδ, SSet.δ_naturality_apply, SSet.δ_naturality_apply, key]

end FoundationalLemmas.OverAlgebra
