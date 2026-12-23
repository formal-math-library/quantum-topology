import Canon.Lemmas.InfinityCat.CoherentCoproduct
import Canon.Lemmas.InfinityCat.CoherentSlicePushout

/-!
# Slices under a strict coproduct

Let `m` be a strict coproduct of the objects `σ i` of a simplicial category with a strictly initial
object.  A map to the slice of the coherent nerve under `m` is a family of maps to the slices under
the `σ i` with the same projection to the nerve.

## Main results

* `CoherentNerve.ext_underSlice_of_subsingleton`: the slice under an initial object;
* `CoherentNerve.existsUnique_lift_restrictSlice_coproduct`: the slice under a coproduct.
-/

universe w v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {r m : C} {Z : SSet.{max u v}}

open BottomTransfer in
/-- Maps to the slice under an object with at most one map to each object are determined by their
projection. -/
theorem ext_underSlice_of_subsingleton
    (hr : ∀ (y : C) (d : SimplexCategoryᵒᵖ), Subsingleton ((sHom r y).obj d))
    {z z' : Z ⟶ underSlice r} (h : z ≫ altSlice.forget _ = z' ≫ altSlice.forget _) : z = z' := by
  obtain ⟨G, v, h₀, h₁, rfl⟩ := altSlice.exists_lift_eq z
  obtain ⟨G', v', h₀', h₁', rfl⟩ := altSlice.exists_lift_eq z'
  rw [altSlice.lift_forget', altSlice.lift_forget'] at h
  subst h
  congr 1
  ext d x
  have hb := @Coproduct.app_zero _ _ _ _ _ _ h₀
  have hb' := @Coproduct.app_zero _ _ _ _ _ _ h₀'
  have ht : ∀ (d : SimplexCategoryᵒᵖ) (x : (((Δ[0] : SSet.{max u v}) ⊗ Z) ⊗ Δ[1]).obj d),
      (∀ a, thr.{v, max u v} (snd _ _) x a = 1) → G.app d x = G'.app d x := fun d x hx =>
    (Coproduct.app_one h₁ x hx).trans (Coproduct.app_one h₁' x hx).symm
  refine enrichedFunctor_ext_of_sigma fun ⟨a⟩ ⟨b⟩ d' v => ?_
  rcases Fin.exists_fin_two.1 ⟨thr (snd _ _) x b, rfl⟩ with hb₁ | hb₁
  · exact (sigma_of_bot (fun _ => hb) x a b d' v hb₁).trans
      (sigma_of_bot (fun _ => hb') x a b d' v hb₁).symm
  rcases Fin.exists_fin_two.1 ⟨thr (snd _ _) x a, rfl⟩ with ha₁ | ha₁
  · have key : ∀ {c c' y y' : C} (_ : c = r) (_ : c' = r) (_ : y = y') (s : (sHom c y).obj d')
        (s' : (sHom c' y').obj d'), (⟨c, y, s⟩ : Σ A B : C, (sHom A B).obj d') = ⟨c', y', s'⟩ := by
      rintro _ _ y _ rfl rfl rfl s s'
      rw [(hr y d').elim s s']
    exact key (congrArg Sigma.fst (sigma_of_bot (fun _ => hb) x a a d' (Chains.id a d') ha₁))
      (congrArg Sigma.fst (sigma_of_bot (fun _ => hb') x a a d' (Chains.id a d') ha₁))
      (congrArg Sigma.fst (sigma_of_top ht x b b d' (Chains.id b d') hb₁)) _ _
  · exact sigma_of_top ht x a b d' v ha₁

/-- **A map to the slice under a strict coproduct** is a family of maps to the slices under its
members with one projection. -/
theorem existsUnique_lift_restrictSlice_coproduct {ι : Type w} [Nonempty ι] {σ : ι → C}
    (f : ∀ i, r ⟶ σ i) (hr : ∀ (y : C) (d : SimplexCategoryᵒᵖ), Subsingleton ((sHom r y).obj d))
    (p : ∀ i, σ i ⟶ m)
    (hp : ∀ (y : C) (d : SimplexCategoryᵒᵖ),
      Function.Bijective fun (x : (sHom m y).obj d) i => sComp (constSimplex (p i) d) x)
    {v : Z ⟶ SimplicialNerve C} (ws : ∀ i, Z ⟶ underSlice (σ i))
    (hw : ∀ i, ws i ≫ altSlice.forget _ = v) :
    ∃! e : Z ⟶ underSlice m, ∀ i, e ≫ restrictSlice (p i) = ws i := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h : ∀ i, ws i ≫ restrictSlice (f i) = ws i₀ ≫ restrictSlice (f i₀) := fun i =>
    ext_underSlice_of_subsingleton hr (by
      simp only [Category.assoc, restrictSlice_forget, hw])
  obtain ⟨e, ⟨-, he⟩, hu⟩ := existsUnique_lift_restrictSlice (g := f i₀ ≫ p i₀) (fun y d z w _ => by
    obtain ⟨x, hx⟩ := (hp y d).2 w
    exact ⟨x, ⟨(hr y d).elim _ _, fun i => congrFun hx i⟩, fun x' hx' =>
      (hp y d).1 ((funext hx'.2).trans hx.symm)⟩) _ ws h
  refine ⟨e, he, fun e' he' => hu e' ⟨?_, he'⟩⟩
  rw [← restrictSlice_comp, ← Category.assoc, he']

end CoherentNerve
