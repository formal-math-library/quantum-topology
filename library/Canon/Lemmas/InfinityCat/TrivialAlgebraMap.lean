import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.FinalOverZero
import Canon.Lemmas.InfinityCat.InitialExtension
import Canon.Lemmas.InfinityCat.InitialSectionMap
import Canon.Lemmas.InfinityCat.RelativeAdjoint.FinalUnique

/-!
# The map from a trivial algebra

In a symmetric monoidal infinity-category an algebra is trivial if it carries all maps of pointed
finite sets to coCartesian edges.  There is a trivial algebra, and every algebra receives a map from
a given trivial one (Lurie, *Higher algebra*, Proposition 3.2.1.8).

## Main results

* `InfinityCat.exists_isTrivial`
* `InfinityCat.exists_map_of_isTrivial`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} [hq : IsSymmetricMonoidal q]

/-- The pointed set without other points is initial. -/
def isInitialZero : IsInitial (FinPtd.of.{u} 0) :=
  IsInitial.ofUniqueHom (fun _ (i : Fin 0) => i.elim0) fun _ _ => funext fun i : Fin 0 => i.elim0

variable (q) in
/-- **There is a trivial algebra**: it starts at the object over the pointed set without other
points and is pushed along the maps from there. -/
theorem exists_isTrivial :
    ∃ O : NFin.{u} ⟶ C, O ≫ q = 𝟙 _ ∧ ∀ e, IsCoCartesianEdge q (O.app _ e) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have hp := hq.isCoCartesianFibration
  have := hp.1
  obtain ⟨z, -⟩ := Operators.exists_extension_fibre_zero ⟨_, q, hq⟩
    (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (Subcomplex.isInitialBot.to _)
  let x : C _⦋0⦌ := (SSet.yonedaEquiv z).1
  have hx : q.app _ x = NFin.pt 0 := (vertex_mem_fibre_iff _ _ _).1 (SSet.yonedaEquiv z).2
  let v : NFin.{u} ⊗ Δ[1] ⟶ NFin.{u} := initialContraction isInitialZero
  have hv₀ : SSet.const x ≫ q = ι₀ ≫ v :=
    (SSet.const_comp x q).trans ((congrArg SSet.const hx).trans
      (ι₀_initialContraction isInitialZero).symm)
  obtain ⟨G, -, hG₀, hG, hGc⟩ := exists_coCartesian_homotopy_extension (p := q)
    (⊥ : NFin.{u}.Subcomplex) (fst _ _ ≫ Subcomplex.isInitialBot.to C) (SSet.const x) v
    (by ext _ y; exact y.2.elim) (by ext _ y; exact y.1.2.elim) hv₀ (fun k => k.2.elim) fun b _ =>
      hp.2 _ _ ((δ_one_component v b).trans
        (congrArg (fun φ : NFin.{u} ⟶ NFin.{u} => φ.app _ b) hv₀.symm))
  refine ⟨ι₁ ≫ G, ?_, fun e => isCoCartesianEdge_app_end hp.1 G e ?_ hGc⟩
  · rw [Category.assoc, hG]
    exact ι₁_initialContraction isInitialZero
  · rw [hG₀, const_app_edge]
    exact isCoCartesianEdge_σ hp.1 x

/-- **Every algebra receives a map from a trivial one.** -/
theorem exists_map_of_isTrivial {O s : NFin.{u} ⟶ C} (hO : O ≫ q = 𝟙 _)
    (hOc : ∀ e, IsCoCartesianEdge q (O.app _ e)) (hs : s ≫ q = 𝟙 _) :
    ∃ G : NFin.{u} ⊗ Δ[1] ⟶ C, G ≫ q = fst _ _ ∧ ι₀ ≫ G = O ∧ ι₁ ≫ G = s := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have hp := hq.isCoCartesianFibration
  have := hp.1
  let H : NFin.{u} ⊗ Δ[1] ⟶ NFin.{u} := initialContraction isInitialZero
  have hH₀ : ι₀ ≫ H = SSet.const (NFin.pt 0) := ι₀_initialContraction isInitialZero
  have hH₁ : ι₁ ≫ H = 𝟙 _ := ι₁_initialContraction isInitialZero
  have hv : ∀ {t : NFin.{u} ⟶ C}, t ≫ q = 𝟙 _ → q.app _ (t.app _ (NFin.pt 0)) = NFin.pt 0 :=
    fun ht => congrArg (fun φ : NFin.{u} ⟶ NFin.{u} => φ.app _ (NFin.pt 0)) ht
  obtain ⟨e, he⟩ :=
    (hq.isFinalOver_of_app_eq_zero (hv hs)).exists_edge_over ((hv hO).trans (hv hs).symm)
  obtain ⟨hσ₀, hσ₁, hσ₂, hτ₀, hτ₁, hτ₂⟩ := δ_σ_two.{u}
  have hb : ∀ (a : (Δ[2] : SSet.{u}) ⟶ Δ[1]) (i : Fin 3), stdSimplex.δ i ≫ a = 𝟙 _ →
      NFin.{u} ◁ stdSimplex.δ i ≫ NFin.{u} ◁ a ≫ H = H := fun a i h => by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, h, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  have hdeg : SSet.yonedaEquiv.symm e.edge ≫ q = SSet.const (NFin.pt 0) := by
    rw [SSet.yonedaEquiv_symm_comp, he, hv hs]
    exact SSet.yonedaEquiv.symm_apply_eq.2 (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => NFin.{u}.map φ.op _)
      (Subsingleton.elim _ _))
  obtain ⟨κ, hκ₂, hκ₀, hκ⟩ := exists_prism_over (q := q) (K := NFin.{u})
    (snd _ _ ≫ SSet.yonedaEquiv.symm e.edge) (H ≫ s)
    (by rw [ι₁_snd_yonedaEquiv_symm, e.tgt_eq, ← Category.assoc, hH₀, SSet.const_comp])
    (_ ◁ stdSimplex.σ 0 ≫ H)
    (by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, hτ₂, whiskerLeft_const_comp, Category.assoc,
        hdeg]
      exact congrArg (fst _ _ ≫ ·) hH₀)
    (by rw [hb _ _ hτ₀, Category.assoc, hs, Category.comp_id])
  obtain ⟨σ, hσ₂', hσ₁', hσ'⟩ := exists_prism_factor hp.1 (H ≫ O) (_ ◁ stdSimplex.δ 1 ≫ κ)
    (fun k => by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact hOc _)
    (by
      rw [← Category.assoc, hH₀, SSet.const_comp, ← Category.assoc, ← ι₀_whiskerLeft_δ_two,
        Category.assoc, hκ₂, ι₀_snd_yonedaEquiv_symm, e.src_eq])
    (_ ◁ stdSimplex.σ 1 ≫ H) (by rw [hb _ _ hσ₂, Category.assoc, hO, Category.comp_id])
    (by rw [hb _ _ hσ₁, Category.assoc, hκ, hb _ _ hτ₁])
  refine ⟨_ ◁ stdSimplex.δ 0 ≫ σ, ?_, ?_, ?_⟩
  · rw [Category.assoc, hσ', ← MonoidalCategory.whiskerLeft_comp_assoc, hσ₀, whiskerLeft_const_comp]
    exact (congrArg (fst _ _ ≫ ·) hH₁).trans (Category.comp_id _)
  · rw [← Category.assoc, ι₀_whiskerLeft_δ_zero, Category.assoc, hσ₂', ← Category.assoc, hH₁,
      Category.id_comp]
  · rw [← Category.assoc, ι₁_whiskerLeft_δ_zero, Category.assoc, hσ₁', ← Category.assoc,
      ← ι₁_whiskerLeft_δ_zero, Category.assoc, hκ₀, ← Category.assoc, hH₁, Category.id_comp]

end InfinityCat
